"""
Zero-float AST-audited exact symbolic verifier (Layer 2) for:

  "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and
   Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum
   Markov Semigroups"

Author: Lluis Eriksson (MIT License)

Every computation in this module uses exact rational / cyclotomic / polynomial
arithmetic in SymPy (zero floating-point literals, zero Float(), zero NumPy/SciPy).
"""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path

import sympy as sp


# ---------------------------------------------------------------------------
# 0. Self-AST Zero-Float Audit
# ---------------------------------------------------------------------------

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "decimal", "math", "cmath"}
FORBIDDEN_CALLS = {"float", "Float", "evalf", "N"}


def audit_zero_float_ast(source_path: Path) -> dict:
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"Line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"Line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                violations.append(f"Line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            fn = node.func
            name = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else "")
            if name in FORBIDDEN_CALLS:
                violations.append(f"Line {node.lineno}: forbidden call {name}()")
    assert not violations, f"Zero-float AST violations found: {violations}"
    return {"status": "ZERO_FLOAT_AST_CLEAN", "violations": 0}


# ---------------------------------------------------------------------------
# 1. Weyl-Heisenberg Basis Helpers (Exact Q[i, omega])
# ---------------------------------------------------------------------------

def pauli_1q_matrices() -> dict[tuple[int, int], sp.Matrix]:
    I2 = sp.eye(2)
    X = sp.Matrix([[0, 1], [1, 0]])
    Z = sp.Matrix([[1, 0], [0, -1]])
    Y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    # Indexing by F_2^2: (0,0)->I, (1,0)->X, (0,1)->Z, (1,1)->Y
    return {(0, 0): I2, (1, 0): X, (0, 1): Z, (1, 1): Y}


def kron_mat(A: sp.Matrix, B: sp.Matrix) -> sp.Matrix:
    return sp.kronecker_product(A, B)


def weyl_qutrit_matrices() -> tuple[sp.Symbol, dict[tuple[int, int], sp.Matrix]]:
    # Exact cyclotomic reduction via w^2 + w + 1 = 0
    w = sp.Symbol("omega")
    X = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    Z = sp.Matrix([[1, 0, 0], [0, w, 0], [0, 0, w**2]])
    mats: dict[tuple[int, int], sp.Matrix] = {}
    for a in range(3):
        Xa = sp.eye(3)
        for _ in range(a):
            Xa = Xa * X
        for b in range(3):
            Zb = sp.eye(3)
            for _ in range(b):
                Zb = Zb * Z
            mats[(a, b)] = reduce_cyclotomic_3(Xa * Zb, w)
    return w, mats


def reduce_cyclotomic_3_expr(expr: sp.Expr, w: sp.Symbol) -> sp.Expr:
    # Reduce polynomial in w modulo w^2 + w + 1 = 0
    expr = sp.expand(expr)
    if not expr.has(w):
        return expr
    expr = expr.subs(sp.conjugate(w), w**2)
    _, rem = sp.div(expr, w**2 + w + 1, w, domain="EX")
    return sp.expand(rem)


def reduce_cyclotomic_3(M: sp.Matrix, w: sp.Symbol) -> sp.Matrix:
    return M.applyfunc(lambda e: reduce_cyclotomic_3_expr(e, w))


def dagger_cyclotomic_3(M: sp.Matrix, w: sp.Symbol) -> sp.Matrix:
    # For real-coefficient polynomials in w, conj(w) = w^2
    return M.T.applyfunc(lambda e: reduce_cyclotomic_3_expr(e.subs(w, w**2), w))


# ---------------------------------------------------------------------------
# 2. Theorem 1: Exact Dual Transference (1-qubit, 2-qubit, 1-qutrit)
# ---------------------------------------------------------------------------

def verify_theorem_1_dual_transference() -> dict:
    # --- Case 1A: 1-qubit (q=2, n=1) with arbitrary symbolic weights (w1, w2, w3) ---
    P1 = pauli_1q_matrices()
    w1, w2, w3 = sp.symbols("w1 w2 w3")
    weights_1q = {(1, 0): w1, (1, 1): w2, (0, 1): w3}
    elems_1q = [(0, 0), (1, 0), (0, 1), (1, 1)]

    def add_f2_2(u, v):
        return ((u[0] + v[0]) % 2, (u[1] + v[1]) % 2)

    x00, x01, x10, x11 = sp.symbols("x00 x01 x10 x11")
    y00, y01, y10, y11 = sp.symbols("y00 y01 y10 y11")
    X = sp.Matrix([[x00, x01], [x10, x11]])
    Y = sp.Matrix([[y00, y01], [y10, y11]])

    # Weyl comultiplication Delta_WH(X)(u) = W_u^* X W_u
    def delta_wh_1q(M):
        return {u: sp.expand(P1[u].H * M * P1[u]) for u in elems_1q}

    # Verify *-homomorphism (multiplicativity + unitality + trace preservation)
    dX = delta_wh_1q(X)
    dY = delta_wh_1q(Y)
    dXY = delta_wh_1q(X * Y)
    for u in elems_1q:
        assert sp.simplify(dXY[u] - dX[u] * dY[u]) == sp.zeros(2, 2)
    dI = delta_wh_1q(sp.eye(2))
    for u in elems_1q:
        assert dI[u] == sp.eye(2)
    tau_comp = sp.Rational(1, 4) * sum(sp.Rational(1, 2) * dX[u].trace() for u in elems_1q)
    assert sp.simplify(tau_comp - sp.Rational(1, 2) * X.trace()) == 0

    # Verify exact intertwining Delta_WH(L_w(X)) = (Delta_{G_w} x id)(Delta_WH(X))
    LX = sp.zeros(2, 2)
    for s, ws in weights_1q.items():
        LX += ws * (P1[s].H * X * P1[s] - X)
    dLX = delta_wh_1q(LX)
    for u in elems_1q:
        rhs_u = sp.zeros(2, 2)
        for s, ws in weights_1q.items():
            rhs_u += ws * (dX[add_f2_2(u, s)] - dX[u])
        assert sp.simplify(dLX[u] - rhs_u) == sp.zeros(2, 2)

    # Verify exact Step 1 unitary-cancellation identity for two-point Omega(rho_u, rho_{u+s}):
    # nabla_s(Delta_WH(X))(u) = W_u^* [W_s^*, X] W_s W_u, and for arbitrary symbolic 2x2 matrices R_a, R_b
    # (representing rho^{1-t} and rho^t):
    # tr((nabla_s dX(u))^* (W_u^* R_a W_u) (nabla_s dX(u)) (W_{u+s}^* R_b W_{u+s}))
    #   == tr([W_s^*, X]^* R_a [W_s^*, X] R_b) !
    ra00, ra01, ra10, ra11 = sp.symbols("ra00 ra01 ra10 ra11")
    rb00, rb01, rb10, rb11 = sp.symbols("rb00 rb01 rb10 rb11")
    Ra = sp.Matrix([[ra00, ra01], [ra10, ra11]])
    Rb = sp.Matrix([[rb00, rb01], [rb10, rb11]])
    for u in elems_1q:
        for s in weights_1q:
            grad_us = sp.expand(dX[add_f2_2(u, s)] - dX[u])
            comm_s = sp.expand(P1[s].H * X - X * P1[s].H)
            assert sp.simplify(grad_us - P1[u].H * comm_s * P1[s] * P1[u]) == sp.zeros(2, 2)
            # Check exact trace equality (using transpose-free symbolic adjoint X_adj = Y for real/complex generality)
            grad_us_adj = sp.expand(dY[add_f2_2(u, s)] - dY[u])
            comm_s_adj = sp.expand(Y * P1[s] - P1[s] * Y)
            Ra_u = P1[u].H * Ra * P1[u]
            Rb_us = P1[add_f2_2(u, s)].H * Rb * P1[add_f2_2(u, s)]
            tr_lhs = sp.expand((grad_us_adj * Ra_u * grad_us * Rb_us).trace())
            tr_rhs = sp.expand((comm_s_adj * Ra * comm_s * Rb).trace())
            assert sp.simplify(tr_lhs - tr_rhs) == 0

    # Bell-basis maximal abelian embedding iota_Bell: l^infty(F_2^2) -> M_2 x M_2
    Omega0 = sp.Matrix([1, 0, 0, 1])  # unnormalized; divide projector by 2
    bell_proj: dict[tuple[int, int], sp.Matrix] = {}
    for u in elems_1q:
        vec = kron_mat(P1[u], sp.eye(2)) * Omega0
        bell_proj[u] = sp.Rational(1, 2) * (vec * vec.H)
    # Check P_u P_v = delta_{uv} P_u and sum P_u = I_4
    sum_P = sp.zeros(4, 4)
    for u in elems_1q:
        sum_P += bell_proj[u]
        assert sp.Rational(1, 4) * bell_proj[u].trace() == sp.Rational(1, 4)
        for v in elems_1q:
            expected = bell_proj[u] if u == v else sp.zeros(4, 4)
            assert sp.simplify(bell_proj[u] * bell_proj[v] - expected) == sp.zeros(4, 4)
    assert sum_P == sp.eye(4)

    f_syms = {u: sp.Symbol(f"f_{u[0]}{u[1]}") for u in elems_1q}
    iota_f = sp.zeros(4, 4)
    for u in elems_1q:
        iota_f += f_syms[u] * bell_proj[u]
    # Check (L_w x id)(iota_Bell(f)) = iota_Bell(Delta_{G_w}(f))
    lhs_bell = sp.zeros(4, 4)
    for s, ws in weights_1q.items():
        Ws = kron_mat(P1[s], sp.eye(2))
        lhs_bell += ws * (Ws.H * iota_f * Ws - iota_f)
    rhs_bell = sp.zeros(4, 4)
    for u in elems_1q:
        df_u = sum(ws * (f_syms[add_f2_2(u, s)] - f_syms[u]) for s, ws in weights_1q.items())
        rhs_bell += df_u * bell_proj[u]
    assert sp.simplify(lhs_bell - rhs_bell) == sp.zeros(4, 4)

    # --- Case 1B: 2-qubit (q=2, n=2, d=4) exact Bell & Weyl intertwining ---
    elems_2q = [(a, b, c, d) for a in range(2) for b in range(2) for c in range(2) for d in range(2)]
    P2 = {
        (a, b, c, d): kron_mat(P1[(a, b)], P1[(c, d)])
        for (a, b, c, d) in elems_2q
    }
    S_1local_2q = [(1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1)]
    S_dep_2q = [u for u in elems_2q if u != (0, 0, 0, 0)]

    def add_f2_4(u, v):
        return tuple((u[i] + v[i]) % 2 for i in range(4))

    # Verify Weyl projective composition W_u^* W_s^* X W_s W_u = W_{u+s}^* X W_{u+s}
    # Equivalently, W_u W_s = phase * W_{u+s} for all u, s in F_2^4 (implies exact Delta_WH and iota_Bell intertwining!)
    for u in elems_2q:
        for s in S_dep_2q:
            prod = P2[u] * P2[s]
            target = P2[add_f2_4(u, s)]
            # Find nonzero entry of target to extract phase
            phase = None
            for i in range(4):
                for j in range(4):
                    if target[i, j] != 0:
                        phase = sp.simplify(prod[i, j] / target[i, j])
                        break
                if phase is not None:
                    break
            assert phase is not None
            assert sp.simplify(phase * sp.conjugate(phase) - 1) == 0
            assert sp.simplify(prod - phase * target) == sp.zeros(4, 4)

    # Verify exact Bell-basis orthonormality on C^4 x C^4 (16 projectors) and 1-local intertwining
    Omega2 = sp.zeros(16, 1)
    for k in range(4):
        Omega2[k * 4 + k, 0] = 1
    bell_2q = {}
    for u in elems_2q:
        vec = kron_mat(P2[u], sp.eye(4)) * Omega2
        bell_2q[u] = sp.Rational(1, 4) * (vec * vec.H)
    for u in elems_2q:
        assert sp.Rational(1, 16) * bell_2q[u].trace() == sp.Rational(1, 16)
        for s in S_1local_2q:
            Ws = kron_mat(P2[s], sp.eye(4))
            assert sp.simplify(Ws.H * bell_2q[u] * Ws - bell_2q[add_f2_4(u, s)]) == sp.zeros(16, 16)

    # --- Case 1C: 1-qutrit (q=3, n=1, d=3) over exact cyclotomic field Q(omega) ---
    w, W3 = weyl_qutrit_matrices()
    elems_q3 = [(a, b) for a in range(3) for b in range(3)]

    def add_f3_2(u, v):
        return ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3)

    def sub_f3_2(u, v):
        return ((u[0] - v[0]) % 3, (u[1] - v[1]) % 3)

    # Verify W_u^* W_u = I_3, tr(W_u^* W_v) = 3 delta_{uv}, and W_u W_s = omega^{...} W_{u+s}
    for u in elems_q3:
        Wu_dag = dagger_cyclotomic_3(W3[u], w)
        assert reduce_cyclotomic_3(Wu_dag * W3[u], w) == sp.eye(3)
        for v in elems_q3:
            tr_uv = reduce_cyclotomic_3_expr((Wu_dag * W3[v]).trace(), w)
            assert tr_uv == (3 if u == v else 0)
        for s in elems_q3:
            # Explicit phase from Z^b X^a = omega^{ab} X^a Z^b:
            # W_{(u0,u1)} W_{(s0,s1)} = X^{u0} Z^{u1} X^{s0} Z^{s1} = omega^{u1*s0} W_{u+s}
            phase = w ** ((u[1] * s[0]) % 3)
            lhs = reduce_cyclotomic_3(W3[u] * W3[s], w)
            rhs = reduce_cyclotomic_3(phase * W3[add_f3_2(u, s)], w)
            assert lhs == rhs

    # Verify exact 1-qutrit Bell-projector intertwining: (W_s^* x I) P_u (W_s x I) = P_{u-s}
    Omega3 = sp.zeros(9, 1)
    for k in range(3):
        Omega3[k * 3 + k, 0] = 1
    bell_q3 = {}
    for u in elems_q3:
        vec = reduce_cyclotomic_3(kron_mat(W3[u], sp.eye(3)) * Omega3, w)
        vec_dag = dagger_cyclotomic_3(vec, w)
        bell_q3[u] = reduce_cyclotomic_3(sp.Rational(1, 3) * (vec * vec_dag), w)
    sum_P3 = sp.zeros(9, 9)
    for u in elems_q3:
        sum_P3 = reduce_cyclotomic_3(sum_P3 + bell_q3[u], w)
        for s in elems_q3:
            if s == (0, 0):
                continue
            Ws = kron_mat(W3[s], sp.eye(3))
            Ws_dag = dagger_cyclotomic_3(Ws, w)
            conj_P = reduce_cyclotomic_3(Ws_dag * bell_q3[u] * Ws, w)
            assert conj_P == bell_q3[sub_f3_2(u, s)]
    assert sum_P3 == sp.eye(9)

    return {
        "1q_weyl_intertwining": "EXACT_SYMBOLIC",
        "1q_bell_intertwining": "EXACT_SYMBOLIC",
        "2q_weyl_projective_group_pairs": 16 * 15,
        "2q_bell_1local_intertwining_pairs": 16 * 6,
        "1qutrit_cyclotomic_weyl_pairs": 9 * 9,
        "1qutrit_cyclotomic_bell_intertwining_pairs": 9 * 8,
    }


# ---------------------------------------------------------------------------
# 3. Theorem 2: 1-Qubit Bloch-Ball 6-Square SOS & Ancilla Coherence Dichotomy
# ---------------------------------------------------------------------------

def verify_theorem_2_1qubit_dichotomy() -> dict:
    # --- Part 2A: Hyperbolic series up to x^20 ---
    x = sp.Symbol("x")
    expr_hyp = 4 * (sp.sinh(x) ** 2 * sp.cosh(x) + x * sp.sinh(x) - 2 * x**2 * sp.cosh(x))
    ser_hyp = sp.series(expr_hyp, x, 0, 22).removeO()
    for k in range(11):
        coeff = sp.expand(ser_hyp.coeff(x, 2 * k))
        expected = (9**k - 32 * k**2 + 24 * k - 1) / sp.factorial(2 * k)
        assert sp.simplify(coeff - expected) == 0
        if k <= 2:
            assert coeff == 0
        else:
            assert coeff > 0

    # --- Part 2B: Exact 3D Bloch-Ball 6-Square SOS Identity ---
    d1, d2, w3 = sp.symbols("d1 d2 w3")
    w2 = w3 + d2
    w1 = w2 + d1
    g1 = 2 * (w2 + w3)
    g2 = 2 * (w1 + w3)
    g3 = 2 * (w1 + w2)
    r1, r2, r3, v1, v2, v3 = sp.symbols("r1 r2 r3 v1 v2 v3")
    r = sp.Matrix([r1, r2, r3])
    v = sp.Matrix([v1, v2, v3])
    G = sp.diag(g1, g2, g3)
    e1, e2, e3 = sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, 1])

    def cross(a, b):
        return sp.Matrix([a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]])

    M_iso = sp.diag(w2 + w3, w1 + w3, w1 + w2)
    M_par = sp.zeros(3, 3)
    dM_G = sp.zeros(3, 3)
    for wk, ek in zip([w1, w2, w3], [e1, e2, e3]):
        c = cross(ek, r)
        M_par += wk * (c * c.T)
        cG = cross(ek, G * r)
        dM_G += wk * (cG * c.T + c * cG.T)
    rGr = (r.T * G * r)[0]
    D0 = sp.Rational(1, 2) * (M_par * G + G * M_par) - g1 * M_par + rGr * M_iso - sp.Rational(1, 2) * dM_G
    q0 = sp.expand((v.T * D0 * v)[0])

    sos3 = g1 * (
        w3 * (r1 * v1 + r2 * v2) ** 2
        + w2 * (r1 * v1 + r3 * v3) ** 2
        + w1 * (r2 * v2 + r3 * v3) ** 2
    )
    rem = sp.expand(q0 - sos3)
    pv = sp.Poly(rem, v1, v2, v3)
    assert pv.coeff_monomial(v1 * v2) == 0
    assert pv.coeff_monomial(v1 * v3) == 0
    assert pv.coeff_monomial(v2 * v3) == 0

    c_stats = {}
    for idx, vi in enumerate([v1, v2, v3], 1):
        ci = sp.expand(pv.coeff_monomial(vi**2))
        pci = sp.Poly(ci, d1, d2, w3, r1, r2, r3)
        coeffs = pci.coeffs()
        assert all(c > 0 and c % 2 == 0 for c in coeffs)
        # Verify every monomial has even degree in r1, r2, r3
        for monom in pci.monoms():
            assert monom[3] % 2 == 0 and monom[4] % 2 == 0 and monom[5] % 2 == 0
        c_stats[f"c{idx}_terms"] = len(coeffs)
        c_stats[f"c{idx}_min_coeff"] = int(min(coeffs))

    # --- Part 2C: Exact 1-Qubit Ancilla Coherence Witness Pencil (M_A, M_B) ---
    W1, W2, W3, b, c, p_sym = sp.symbols("W1 W2 W3 b c p")
    P1 = pauli_1q_matrices()
    sigmas = [P1[(1, 0)], P1[(1, 1)], P1[(0, 1)]]
    weights = [W1, W2, W3]
    rho1 = sp.diag(p_sym, 1 - p_sym)
    Lrho1 = sp.zeros(2, 2)
    for wk, sk in zip(weights, sigmas):
        Lrho1 += wk * (sk * rho1 * sk - rho1)
    assert Lrho1[0, 1] == 0 and Lrho1[1, 0] == 0
    lam_vec = [p_sym, 1 - p_sym]
    dlam_vec = [sp.expand(Lrho1[0, 0]), sp.expand(Lrho1[1, 1])]

    X_off = sp.Matrix([[0, b], [c, 0]])
    LX_off = sp.zeros(2, 2)
    for wk, sk in zip(weights, sigmas):
        LX_off += wk * (sk * X_off * sk - X_off)

    # Exact rescaled A_p and B_p as eps -> 0+ (rescaled by log(1/eps))
    A_p = sp.Integer(0)
    B_p = sp.Integer(0)
    for wk, sk in zip(weights, sigmas):
        Y = sk * X_off - X_off * sk
        LY = sk * LX_off - LX_off * sk
        for i in range(2):
            for j in range(2):
                # Since b, c are real symbols, conj(i) = -i
                Y_ij_conj = Y[i, j].subs(sp.I, -sp.I)
                A_p += wk * lam_vec[i] * sp.expand(Y_ij_conj * Y[i, j])
                B_p += -wk * lam_vec[i] * sp.expand(Y_ij_conj * LY[i, j]) + sp.Rational(1, 2) * wk * dlam_vec[i] * sp.expand(Y_ij_conj * Y[i, j])

    A_1 = sp.expand(A_p.subs(p_sym, 1))
    B_1 = sp.expand(B_p.subs(p_sym, 1))
    assert sp.expand(A_1 - (W1 * (b - c) ** 2 + W2 * (b + c) ** 2 + 4 * W3 * b**2)) == 0
    assert sp.expand(
        B_1 - (2 * W1 * (W1 + 2 * W3) * (b - c) ** 2 + 2 * W2 * (W2 + 2 * W3) * (b + c) ** 2 + 8 * W3**2 * b**2)
    ) == 0

    lam1 = 2 * (W2 + W3)
    diff_bc = sp.expand(B_1 - lam1 * A_1)
    assert sp.expand(diff_bc - (2 * W1 * (W1 - W2 + W3) * (b - c) ** 2 - 2 * W2 * W3 * (3 * b + c) * (b - c))) == 0

    # Matrix pencil check
    pA = sp.Poly(A_1, b, c)
    pB = sp.Poly(B_1, b, c)
    MA = sp.Matrix([[pA.coeff_monomial(b**2), pA.coeff_monomial(b * c) / 2],
                    [pA.coeff_monomial(b * c) / 2, pA.coeff_monomial(c**2)]])
    MB = sp.Matrix([[pB.coeff_monomial(b**2), pB.coeff_monomial(b * c) / 2],
                    [pB.coeff_monomial(b * c) / 2, pB.coeff_monomial(c**2)]])
    D_mat = sp.simplify(MB - lam1 * MA)
    assert sp.expand(D_mat.det() + 16 * W2**2 * W3**2) == 0
    assert sp.expand((sp.Matrix([1, 1]).T * D_mat * sp.Matrix([1, 1]))[0]) == 0

    # Explicit denominator-free polynomial witness
    K = W1 * (W1 - W2 + W3)
    witness_val = sp.expand(diff_bc.subs({b: K + 2 * W2 * W3, c: K}))
    assert sp.expand(witness_val + 8 * W2**2 * W3**2 * (K + 3 * W2 * W3)) == 0

    # Isotropic (1,1,1) check
    iso_ratio = sp.Rational(B_1.subs({W1: 1, W2: 1, W3: 1, b: 1, c: 0}), A_1.subs({W1: 1, W2: 1, W3: 1, b: 1, c: 0}))
    assert iso_ratio == sp.Rational(10, 3)

    return {
        "hyperbolic_series_verified_order": 20,
        "bloch_6square_offdiag": [0, 0, 0],
        **c_stats,
        "ancilla_pencil_det": "-16*W2^2*W3^2",
        "ancilla_isotropic_upper_bound": str(iso_ratio),
    }


# ---------------------------------------------------------------------------
# 4. Theorem 3: Universal d-Dim Depolarizing Bound & Rigorous K_4 Separation
# ---------------------------------------------------------------------------

def verify_theorem_3_depolarizing_and_k4() -> dict:
    # --- Part 3A: Exact unitary-basis trace identity for d = 2, 3, 4 ---
    # For any orthonormal unitary basis {W_s} of M_d (tr(W_s^* W_t) = d delta_{st}),
    # sum_s [W_s, A]^* D [W_s, A] = d tr(D) A^* A - d tr(D A) A^* - d tr(A^* D) A + d tr(A^* D A) I_d
    # Wait: let's verify BOTH the identity AND the exact ratio (d + 3)/(2*(d + 1)) * d^2 for d = 2, 3, 4!
    P1 = pauli_1q_matrices()
    P2 = {
        (a, b, c, d): kron_mat(P1[(a, b)], P1[(c, d)])
        for a in range(2) for b in range(2) for c in range(2) for d in range(2)
    }
    w3_sym, W3 = weyl_qutrit_matrices()

    dep_ratios = {}
    for d in [2, 3, 4]:
        # Build symbolic diagonal D = diag(lam_0, ..., lam_{d-1}) and A = |0><1|
        lams = [sp.Symbol(f"lam_{d}_{i}") for i in range(d)]
        D_diag = sp.diag(*lams)
        A_mat = sp.zeros(d, d)
        A_mat[0, 1] = 1
        A_dag = A_mat.H

        if d == 2:
            basis = list(P1.values())
            red = lambda M: sp.expand(M)
            dag = lambda M: M.H
        elif d == 3:
            basis = list(W3.values())
            red = lambda M: reduce_cyclotomic_3(M, w3_sym)
            dag = lambda M: dagger_cyclotomic_3(M, w3_sym)
        else:
            basis = list(P2.values())
            red = lambda M: sp.expand(M)
            dag = lambda M: M.H

        # Compute sum_{s} [W_s, A]^* D [W_s, A] over ALL d^2 basis elements (W_0 = I commutes with A!)
        lhs = sp.zeros(d, d)
        for Ws in basis:
            comm = red(Ws * A_mat - A_mat * Ws)
            lhs = red(lhs + dag(comm) * D_diag * comm)

        # Wait: check exact unitary-basis formula:
        # sum_s (W_s^* A^* W_s - A^*) D (W_s^* A W_s - A) ? No: [W_s, A] = W_s A - A W_s!
        # [W_s, A]^* D [W_s, A] = (A^* W_s^* - W_s^* A^*) D (W_s A - A W_s)
        #   = A^* (W_s^* D W_s) A - A^* (W_s^* D A W_s) - (W_s^* A^* D W_s) A + W_s^* (A^* D A) W_s
        # Using twirling identity sum_s W_s^* M W_s = d * tr(M) * I_d:
        rhs = (
            d * D_diag.trace() * (A_dag * A_mat)
            - d * (D_diag * A_mat).trace() * A_dag
            - d * (A_dag * D_diag).trace() * A_mat
            + d * (A_dag * D_diag * A_mat).trace() * sp.eye(d)
        )
        assert red(lhs - rhs) == sp.zeros(d, d)

        # Evaluate exact rescaled A and B for rho_1 = diag(p, (1-p)/(d-1), ..., (1-p)/(d-1)) as eps -> 0+, then p -> 1-!
        # Recall: L_dep(X) = sum_{s != 0} (W_s^* X W_s - X) = d * tr(X) I_d - d^2 X!
        # So L_dep(A) = -d^2 A (since tr(A) = 0), hence -A(psi, L psi) = d^2 * A_rescaled!
        # And L_dep(rho_1) = d * I_d - d^2 * rho_1!
        # Wait: A_rescaled(D) = tr( sum_s [W_s, A]^* D [W_s, A] )
        #                     = d * tr(D) * tr(A^* A) + d^2 * tr(A^* D A)   [since tr(DA)=tr(A^*D)=0 for A=|0><1| and diag D!]
        # For A = |0><1|: tr(A^* A) = 1, A^* D A = lam_0 |1><1| => tr(A^* D A) = lam_0!
        # Wait: CHECK A^* D A! A = |0><1|, A^* = |1><0|, so A^* D A = |1><0| D |0><1| = D_{00} |1><1| = lam_0 |1><1|!
        # Let's verify tr(lhs) directly!
        tr_lhs = sp.expand(lhs.trace())
        expected_tr = d * sum(lams) + (d**2) * lams[0]
        assert sp.expand(tr_lhs - expected_tr) == 0

        # At rho_1 -> diag(1, 0, ..., 0): tr(rho_1) = 1, (rho_1)_{00} = 1 => A_1 = d + d^2 = d(d + 1)!
        # For d_rho_1 = L_dep(rho_1) = d * I_d - d^2 * diag(1, 0, ..., 0):
        #   tr(d_rho_1) = 0, (d_rho_1)_{00} = d - d^2!
        #   So (1/2) * tr( sum_s [W_s, A]^* d_rho_1 [W_s, A] ) = (1/2) * [ d * 0 + d^2 * (d - d^2) ] = -d^3(d - 1)/2!
        # Therefore:
        #   B_1 = d^2 * A_1 - d^3(d - 1)/2 = d^3(d + 1) - d^3(d - 1)/2 = d^3 * (d + 3) / 2!
        #   B_1 / A_1 = [ d^3 * (d + 3) / 2 ] / [ d(d + 1) ] = d^2 * (d + 3) / (2*(d + 1)) !!
        p_sym = sp.Symbol("p")
        sub_rho1 = {lams[0]: p_sym}
        for i in range(1, d):
            sub_rho1[lams[i]] = (1 - p_sym) / (d - 1)
        sub_Lrho1 = {lams[i]: d - d**2 * sub_rho1[lams[i]] for i in range(d)}
        A_p = sp.simplify(tr_lhs.subs(sub_rho1))
        B_p = sp.simplify(d**2 * A_p + sp.Rational(1, 2) * tr_lhs.subs(sub_Lrho1))
        ratio_1 = sp.simplify((B_p / A_p).subs(p_sym, 1))
        expected_ratio = sp.Rational(d**2 * (d + 3), 2 * (d + 1))
        assert ratio_1 == expected_ratio
        dep_ratios[f"d={d}"] = str(ratio_1)

    # --- Part 3B: Hyperbolic Cusa-Huygens series up to u^19 ---
    u = sp.Symbol("u")
    ser_ch = sp.series(u * (sp.cosh(u) + 2) - 3 * sp.sinh(u), u, 0, 20).removeO()
    for k in range(10):
        c_ch = sp.expand(ser_ch.coeff(u, 2 * k + 1))
        expected_ch = sp.Integer(0) if k == 0 else sp.Rational(2 * k - 2, sp.factorial(2 * k + 1))
        assert c_ch == expected_ch
        assert c_ch >= 0

    # --- Part 3C: Exact K_4 Algebraic Matrix M(x) & Bernstein Quartic Certificate ---
    x1, x2, x3, x4 = sp.symbols("x1 x2 x3 x4")
    p1, p2, p3, p4 = sp.symbols("p1 p2 p3 p4")
    xs = [x1, x2, x3, x4]
    ps = [p1, p2, p3, p4]
    S = sum(xs)
    # Verify exact Laplacian expansion:
    # sum_{i<j} (x_i^2 + x_j^2 + 4 x_i x_j) (p_j - p_i)^2 = p^T M(x) p
    # ONLY when sum x_i^2 = 1 and sum p_i = 0!
    # More generally, without imposing sum x_i^2 = 1 or sum p_i = 0:
    # sum_{i<j} (x_i^2 + x_j^2)(p_j - p_i)^2 = (sum x_i^2)(sum p_j^2) + 4 sum x_i^2 p_i^2 - 2 (sum p_j)(sum x_i^2 p_i)
    # sum_{i<j} 4 x_i x_j (p_j - p_i)^2 = 4 S (sum x_i p_i^2) - 4 (sum x_i p_i)^2
    edge_sum = sp.Integer(0)
    for i in range(4):
        for j in range(i + 1, 4):
            edge_sum += (xs[i] ** 2 + xs[j] ** 2 + 4 * xs[i] * xs[j]) * (ps[j] - ps[i]) ** 2
    norm_x2 = sum(xi**2 for xi in xs)
    norm_p2 = sum(pi**2 for pi in ps)
    # Substitute p4 = -(p1 + p2 + p3) so sum p_i = 0
    sub_p0 = {p4: -(p1 + p2 + p3)}
    quad_M = (
        norm_x2 * norm_p2
        + 4 * sum(xs[i] ** 2 * ps[i] ** 2 for i in range(4))
        + 4 * S * sum(xs[i] * ps[i] ** 2 for i in range(4))
        - 4 * (sum(xs[i] * ps[i] for i in range(4))) ** 2
    )
    assert sp.expand((edge_sum - quad_M).subs(sub_p0)) == 0

    # Verify x2 SOS identity, A1 factorization, Bernstein quartic, and rational chain
    assert sp.expand(
        18 * (x2**2 + x3**2 + x4**2) - 8 * (2 * x2**2 + x2 * x3 + x2 * x4)
        - ((x2 - 4 * x3) ** 2 + (x2 - 4 * x4) ** 2 + 2 * (x3**2 + x4**2))
    ) == 0

    t = sp.Symbol("t")
    P_Lu1 = 15 * t**2 - 14 * t + 7
    P_Lu2 = 15 - 8 * t - 3 * t**2
    P_A1 = 1 + 14 * t - 15 * t**2
    assert sp.expand(P_A1 - (1 - t) * (15 * t + 1)) == 0
    Q = sp.expand(P_Lu1 * P_Lu2 - 8 * t**2 * P_A1)
    Q_bern = sp.expand(
        105 * (1 - t) ** 4
        + 154 * t * (1 - t) ** 3
        + 140 * t**2 * (1 - t) ** 2
        + 48 * t**3 * (1 - t)
        + 32 * t**4
    )
    assert sp.expand(Q - Q_bern) == 0

    # Strict rational chain 3 < 10/3 < 58/17 < 4
    assert sp.Rational(3, 1) < sp.Rational(10, 3) < sp.Rational(58, 17) < sp.Rational(4, 1)

    # Exact K_4 upper-bound witness kappa_EM(K_4) < 4 at rho = (3/8, 3/8, 1/8, 1/8), psi = (1, -1, 0, 0)
    # Using exact symbol L3 = log(3):
    L3 = sp.Symbol("L3", positive=True)
    # Edges of K_4 with nonzero (psi_j - psi_i)^2:
    # (0,1): rho = (3/8, 3/8), theta = 3/8, (psi_1 - psi_0)^2 = 4, w = 2 + (3/8)/(2*9/64) = 2 + 4/3 = 10/3
    # (0,2), (0,3), (1,2), (1,3): 4 edges, rho = (3/8, 1/8), theta = (1/4)/L3, (psi_j - psi_i)^2 = 1,
    #   w = 2 + (1/(4*L3)) / (2 * 3/64) = 2 + 8/(3*L3)
    A_k4_w = sp.Rational(3, 8) * 4 + 4 * (sp.Rational(1, 4) / L3) * 1
    B_k4_w = (2 + sp.Rational(4, 3)) * sp.Rational(3, 8) * 4 + 4 * (2 + sp.Rational(8, 3) / L3) * (sp.Rational(1, 4) / L3)
    diff_4A_B = sp.together(4 * A_k4_w - B_k4_w)
    assert sp.simplify(diff_4A_B - (3 * L3**2 + 6 * L3 - 8) / (3 * L3**2)) == 0

    return {
        "depolarizing_upper_bounds": dep_ratios,
        "cusa_huygens_verified_order": 19,
        "k4_laplacian_M_identity": "EXACT_SYMBOLIC",
        "k4_schur_bernstein_coeffs": [105, 154, 140, 48, 32],
        "k4_rational_chain": "3 < 10/3 < 58/17 < 4",
        "k4_lt4_witness_numerator": "3*L3^2 + 6*L3 - 8",
    }


# ---------------------------------------------------------------------------
# 5. Theorem 4: Exact Bijection sigma_s & Non-Commutative Bochner 4-Cycle Lift
# ---------------------------------------------------------------------------

def verify_sigma_bijection(S_list: list[tuple[int, ...]], q: int) -> dict:
    S_set = set(S_list)
    dim = len(S_list[0])
    zero = (0,) * dim
    assert zero not in S_set

    def add_v(u, v):
        return tuple((u[i] + v[i]) % q for i in range(dim))

    def neg_v(u):
        return tuple((-u[i]) % q for i in range(dim))

    def sub_v(u, v):
        return tuple((u[i] - v[i]) % q for i in range(dim))

    # Check symmetry -S = S
    for s in S_set:
        assert neg_v(s) in S_set

    a1_values = set()
    for s in S_set:
        ms = neg_v(s)
        Ts = {t for t in S_set if t != s and sub_v(t, s) in S_set}
        Tms = {u for u in S_set if u != ms and add_v(u, s) in S_set}
        # Exact bijection condition: {s} U T_s == {-s} U T_{-s}
        assert ({s} | Ts) == ({ms} | Tms), f"Condition failed at s={s}"
        # Construct explicit bijection sigma_s: S -> S
        sigma = {}
        sigma[s] = ms
        for t in Ts:
            sigma[t] = sub_v(t, s)
        for t in S_set:
            if t not in sigma:
                sigma[t] = t
        # Verify sigma is a bijection S -> S
        assert set(sigma.keys()) == S_set
        assert set(sigma.values()) == S_set
        a1_values.add(len(Ts))

    a1_min = min(a1_values)
    a1_max = max(a1_values)
    return {
        "size_S": len(S_set),
        "a1_min": a1_min,
        "a1_max": a1_max,
        "kappa_cb_lb": str(sp.Rational(4 + a1_min, 2)),
        "cmlsi_lb": int(4 + a1_min),
    }


def verify_theorem_4_lieb_bochner() -> dict:
    # 1. Exact non-commutative 4-cycle quadratic-form identity on symbolic complex 2x2 vectors U, V
    # and general complex Hermitian 4x4 Gram matrices G1, G2 representing <., Omega_1(.)>_HS, <., Omega_2(.)>_HS
    # (note Re<U, G V> = (1/2)(U^* G V + V^* G U) because G is Hermitian!).
    ur = sp.symbols("ur0:4", real=True)
    ui = sp.symbols("ui0:4", real=True)
    vr = sp.symbols("vr0:4", real=True)
    vi = sp.symbols("vi0:4", real=True)
    U = sp.Matrix([ur[k] + sp.I * ui[k] for k in range(4)])
    V = sp.Matrix([vr[k] + sp.I * vi[k] for k in range(4)])

    def sym_hermitian(prefix: str) -> sp.Matrix:
        M = sp.zeros(4, 4)
        for i in range(4):
            M[i, i] = sp.Symbol(f"{prefix}r_{i}{i}", real=True)
            for j in range(i + 1, 4):
                re = sp.Symbol(f"{prefix}r_{i}{j}", real=True)
                im = sp.Symbol(f"{prefix}i_{i}{j}", real=True)
                M[i, j] = re + sp.I * im
                M[j, i] = re - sp.I * im
        return M

    G1 = sym_hermitian("g1")
    G2 = sym_hermitian("g2")

    def re_ip(A: sp.Matrix, G: sp.Matrix, B: sp.Matrix) -> sp.Expr:
        return sp.Rational(1, 2) * ((A.H * G * B)[0] + (B.H * G * A)[0])

    lhs_4cyc = (
        re_ip(U, G1, U - V)
        + re_ip(V, G2, V - U)
        + sp.Rational(1, 2) * (re_ip(U, G2 - G1, U) + re_ip(V, G1 - G2, V))
    )
    rhs_4cyc = sp.Rational(1, 2) * (re_ip(U - V, G1, U - V) + re_ip(U - V, G2, U - V))
    assert sp.expand(lhs_4cyc - rhs_4cyc) == 0

    # 2. Verify exact sigma_s bijections across all key Pauli / Weyl-Heisenberg families
    results = {}

    # (a) Depolarizing F_2^2 (K_4)
    S_k4 = [(a, b) for a in range(2) for b in range(2) if (a, b) != (0, 0)]
    results["dep_q2_n1_K4"] = verify_sigma_bijection(S_k4, 2)
    assert results["dep_q2_n1_K4"]["a1_min"] == 2

    # (b) Depolarizing F_3^2 (K_9) -- note: q=3 tests the {s} U T_s = {-s} U T_{-s} condition!
    S_k9 = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    results["dep_q3_n1_K9"] = verify_sigma_bijection(S_k9, 3)
    assert results["dep_q3_n1_K9"]["a1_min"] == 7

    # (c) Depolarizing F_2^4 (K_16)
    S_k16 = [(a, b, c, d) for a in range(2) for b in range(2) for c in range(2) for d in range(2) if (a, b, c, d) != (0, 0, 0, 0)]
    results["dep_q2_n2_K16"] = verify_sigma_bijection(S_k16, 2)
    assert results["dep_q2_n2_K16"]["a1_min"] == 14

    # (d) 1-local 2-qubit noise (F_2^4)
    S_1loc_q2 = [(1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1)]
    results["1local_q2_n2"] = verify_sigma_bijection(S_1loc_q2, 2)
    assert results["1local_q2_n2"]["a1_min"] == 2

    # (e) 1-local 2-qutrit noise (F_3^4)
    S_1loc_q3 = (
        [(a, b, 0, 0) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
        + [(0, 0, a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    )
    results["1local_q3_n2"] = verify_sigma_bijection(S_1loc_q3, 3)
    assert results["1local_q3_n2"]["a1_min"] == 7

    # (f) Symplectic q-deformed Bil_2(2, 2) Pauli QMS (rank-1 matrices in F_2^{2x2} = F_2^4)
    S_bil22 = [
        (a, b, c, d)
        for a in range(2) for b in range(2) for c in range(2) for d in range(2)
        if (a, b, c, d) != (0, 0, 0, 0) and (a * d - b * c) % 2 == 0
    ]
    results["symplectic_Bil2_2x2"] = verify_sigma_bijection(S_bil22, 2)
    assert results["symplectic_Bil2_2x2"]["size_S"] == 9
    assert results["symplectic_Bil2_2x2"]["a1_min"] == 4

    # (g) Symplectic q-deformed Alt_2(4) Pauli QMS (rank-2 alternating 4x4 over F_2 = F_2^6)
    # Alternating 4x4 over F_2 parameterized by 6 upper-triangular bits (m01, m02, m03, m12, m13, m23).
    # Pfaffian = m01*m23 + m02*m13 + m03*m12 (mod 2); rank-2 <=> nonzero and Pfaffian = 0!
    S_alt24 = [
        (m01, m02, m03, m12, m13, m23)
        for m01 in range(2) for m02 in range(2) for m03 in range(2)
        for m12 in range(2) for m13 in range(2) for m23 in range(2)
        if (m01, m02, m03, m12, m13, m23) != (0, 0, 0, 0, 0, 0)
        and (m01 * m23 + m02 * m13 + m03 * m12) % 2 == 0
    ]
    results["symplectic_Alt2_4"] = verify_sigma_bijection(S_alt24, 2)
    assert results["symplectic_Alt2_4"]["size_S"] == 35
    assert results["symplectic_Alt2_4"]["a1_min"] == 18

    return {
        "nc_4cycle_gram_identity": "EXACT_SYMBOLIC",
        "sigma_bijections": results,
    }


def run_all_verifications() -> dict:
    ast_res = audit_zero_float_ast(Path(__file__).resolve())
    t1 = verify_theorem_1_dual_transference()
    t2 = verify_theorem_2_1qubit_dichotomy()
    t3 = verify_theorem_3_depolarizing_and_k4()
    t4 = verify_theorem_4_lieb_bochner()
    payload = {
        "ast_audit": ast_res,
        "theorem_1_dual_transference": t1,
        "theorem_2_1qubit_dichotomy": t2,
        "theorem_3_depolarizing_and_k4": t3,
        "theorem_4_lieb_bochner": t4,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["master_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


if __name__ == "__main__":
    cert = run_all_verifications()
    print(json.dumps(cert, indent=2, sort_keys=True))
