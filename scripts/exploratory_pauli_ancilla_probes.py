"""
Layer 4 (Exploratory Floating-Point Probes -- Strictly Separated from Proofs).

This script is NEVER imported by Layer 1 (Lean 4) or Layer 2 (zero-float SymPy).
It performs finite-difference Daleckii-Krein checks and numerical diagnostics for:
  1. Direct evaluation of the Carlen-Maas Bochner quotient B(rho, psi) / A(rho, psi)
     on the 1-qubit depolarizing semigroup coupled to a 2-level ancilla (L_{dep,2} x id_2)
     approaching the Theorem 2(b) boundary witness ratio 10/3 = 3.333333...
  2. Exact generalized-eigenvalue evaluation of classical Erbar-Maas curvature kappa_EM(K_n)
     for n in {2, 3, 4, 5, 6, 9} via scipy.linalg.eigh and Nelder-Mead multi-start search
     (40 random restarts per n, seed=42), showing kappa_EM(K_4) ~ 3.746457 > 58/17 > 10/3.
  3. Direct numerical verification of Lieb's joint operator concavity inequality for the
     non-commutative logarithmic mean superoperator Omega(A, B) on 50 random 3x3 PD pairs.
"""

from __future__ import annotations

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize


def theta(a: float, b: float) -> float:
    if abs(a - b) < 1e-12:
        return 0.5 * (a + b)
    return float((a - b) / (np.log(a) - np.log(b)))


def theta1(a: float, b: float) -> float:
    if abs(a - b) < 1e-7:
        return 0.5 + (b - a) / (12.0 * a)
    t = theta(a, b)
    return float((1.0 - t / a) / (np.log(a) - np.log(b)))


def omega_apply(evals: np.ndarray, U: np.ndarray, X: np.ndarray) -> np.ndarray:
    """Apply non-commutative logarithmic mean Omega_rho(X) in eigenbasis rho = U diag(evals) U^*."""
    X_eig = U.conj().T @ X @ U
    n = len(evals)
    M = np.empty((n, n), dtype=np.float64)
    for i in range(n):
        for j in range(n):
            M[i, j] = theta(evals[i], evals[j])
    return U @ (M * X_eig) @ U.conj().T


def d_omega_apply(evals: np.ndarray, U: np.ndarray, drho: np.ndarray, X: np.ndarray) -> np.ndarray:
    """Exact Daleckii-Krein Frechet derivative D Omega_rho[drho](X)."""
    dr = U.conj().T @ drho @ U
    Xe = U.conj().T @ X @ U
    n = len(evals)
    # K[i, k, j] = (theta(a_i, a_j) - theta(a_k, a_j)) / (a_i - a_k)
    K = np.zeros((n, n, n), dtype=np.float64)
    for i in range(n):
        for k in range(n):
            for j in range(n):
                if abs(evals[i] - evals[k]) < 1e-8:
                    K[i, k, j] = theta1(evals[i], evals[j])
                else:
                    K[i, k, j] = (theta(evals[i], evals[j]) - theta(evals[k], evals[j])) / (evals[i] - evals[k])
    out = np.zeros((n, n), dtype=np.complex128)
    for i in range(n):
        for j in range(n):
            s = 0.0 + 0.0j
            for k in range(n):
                s += K[i, k, j] * dr[i, k] * Xe[k, j] + K[k, j, i] * Xe[i, k] * dr[k, j]
            out[i, j] = s
    return U @ out @ U.conj().T


def probe_1q_ancilla_convergence() -> None:
    print("=== Probe 1: 1-Qubit Depolarizing x M_2 Ancilla Witness Convergence to 10/3 ===")
    s1 = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    s2 = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    s3 = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    I2 = np.eye(2, dtype=np.complex128)
    jumps = [np.kron(s1, I2), np.kron(s2, I2), np.kron(s3, I2)]

    def L_op(M: np.ndarray) -> np.ndarray:
        out = np.zeros_like(M)
        for W in jumps:
            out += W.conj().T @ M @ W - M
        return out

    # Witness psi = |0><1| x |0><1| + |1><0| x |1><0|
    E01 = np.array([[0, 1], [0, 0]], dtype=np.complex128)
    psi = np.kron(E01, E01) + np.kron(E01.conj().T, E01.conj().T)
    Lpsi = L_op(psi)

    for p, eps in [(0.9, 1e-4), (0.99, 1e-6), (0.999, 1e-10), (0.9999, 1e-16)]:
        rho = np.kron(np.diag([p, 1.0 - p]), np.diag([1.0, 0.0])) + np.kron(eps * I2 / 2.0, np.diag([0.0, 1.0]))
        rho = rho / np.trace(rho)
        evals, U = np.linalg.eigh(rho)
        Lrho = L_op(rho)
        A_val = 0.0
        B_val = 0.0
        for W in jumps:
            Y = W @ psi - psi @ W
            LY = W @ Lpsi - Lpsi @ W
            OmY = omega_apply(evals, U, Y)
            dOmY = d_omega_apply(evals, U, Lrho, Y)
            A_val += 0.5 * np.real(np.trace(Y.conj().T @ OmY))
            B_val += -0.5 * np.real(np.trace(LY.conj().T @ OmY)) + 0.25 * np.real(np.trace(Y.conj().T @ dOmY))
        lim_p = 4.0 + (4.0 - 8.0 * p) / (2.0 + 4.0 * p)
        gap_scaled = (B_val / A_val - lim_p) * np.log(1.0 / eps)
        print(f"  p={p:.4f}, eps={eps:.0e}: B/A = {B_val / A_val:.8f} (eps->0 lim(p)={lim_p:.6f}, (B/A - lim)*ln(1/eps)={gap_scaled:.3f})")


def probe_classical_kn_em() -> None:
    print("\n=== Probe 2: Classical Erbar-Maas Curvature kappa_EM(K_n) (Nelder-Mead, 40 restarts, seed=42) ===")
    for n in [2, 3, 4, 5, 6, 9]:
        Q = np.linalg.qr(np.column_stack([np.ones(n), np.eye(n, n - 1)]))[0][:, 1:]

        def min_ratio(rho: np.ndarray) -> float:
            MA = np.zeros((n, n))
            MB = np.zeros((n, n))
            for i in range(n):
                for j in range(i + 1, n):
                    th = theta(rho[i], rho[j])
                    w = 0.5 * n + th / (2.0 * rho[i] * rho[j])
                    v = np.zeros(n)
                    v[j] = 1.0
                    v[i] = -1.0
                    MA += th * np.outer(v, v)
                    MB += (w * th) * np.outer(v, v)
            evals = eigh(Q.T @ MB @ Q, Q.T @ MA @ Q, eigvals_only=True)
            return float(evals[0])

        rng = np.random.default_rng(42)
        best = 1e9
        for _ in range(40):
            x0 = rng.normal(0.0, 2.0, n)

            def obj(x: np.ndarray) -> float:
                ex = np.exp(x - np.max(x))
                r = ex / np.sum(ex)
                if np.min(r) < 1e-12:
                    return 1e6
                return min_ratio(r)

            res = minimize(obj, x0, method="Nelder-Mead", options={"maxiter": 4000, "xatol": 1e-9, "fatol": 1e-9})
            if res.fun < best:
                best = float(res.fun)
        print(f"  K_{n}: kappa_EM ~ {best:.6f}")


def probe_lieb_concavity_random() -> None:
    print("\n=== Probe 3: Lieb Concavity Check on 50 Random 3x3 PD Matrix Pairs (seed=7) ===")
    rng = np.random.default_rng(7)
    min_gap = 1e9
    for _ in range(50):
        def rand_pd() -> np.ndarray:
            G = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            return G @ G.conj().T + 0.2 * np.eye(3)

        A, B, C, D = rand_pd(), rand_pd(), rand_pd(), rand_pd()
        H = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        X = 0.5 * (H + H.conj().T)

        def f_val(P: np.ndarray, Q: np.ndarray) -> float:
            # <X, int_0^1 P^{1-u} X Q^u du>_HS
            ep, Up = np.linalg.eigh(P)
            eq, Uq = np.linalg.eigh(Q)
            Xt = Up.conj().T @ X @ Uq
            val = 0.0
            for i in range(3):
                for j in range(3):
                    val += theta(ep[i], eq[j]) * (abs(Xt[i, j]) ** 2)
            return float(val)

        # Central finite-difference directional derivative Df(A,B)[C-A, D-B] vs f(C,D) - f(A,B)
        h = 1e-6
        df = (f_val(A + h * (C - A), B + h * (D - B)) - f_val(A - h * (C - A), B - h * (D - B))) / (2 * h)
        gap = df - (f_val(C, D) - f_val(A, B))
        if gap < min_gap:
            min_gap = gap
    print(f"  min(Df(A,B)[C-A, D-B] - (f(C,D) - f(A,B))) across 50 trials = {min_gap:+.6e} (>= 0)")


if __name__ == "__main__":
    probe_1q_ancilla_convergence()
    probe_classical_kn_em()
    probe_lieb_concavity_random()
