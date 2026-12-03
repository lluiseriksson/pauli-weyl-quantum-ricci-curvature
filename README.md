# Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl–Heisenberg Quantum Markov Semigroups

[![Verify Pauli-Weyl Quantum Ricci Curvature](https://github.com/lluiseriksson/pauli-weyl-quantum-ricci-curvature/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/pauli-weyl-quantum-ricci-curvature/actions/workflows/ci.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Licenses:** Manuscript `CC-BY-4.0`, Verification Code & Lean 4 Formalization `MIT`

---

## Overview

This repository accompanies the paper *"Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl–Heisenberg Quantum Markov Semigroups"*, which resolves the non-commutative lifting problem left open in our companion study of $q$-deformed classical association schemes (`ARR-2026-2FM5E5PEK29KRRG5`) and establishes the first fully analytical, machine-checked strict separation between classical Erbar–Maas entropic curvature and complete (ancilla-stabilized) Carlen–Maas entropic curvature on a finite Markov chain ($K_4$).

### Main Theorems

1. **Theorem 1 (Exact Dual Transference):** For every symmetric Pauli / Weyl–Heisenberg quantum Markov semigroup $\mathcal{L}_S(X) = \sum_{s \in S} w_s (W_s^* X W_s - X)$ on $M_d(\mathbb{C})$ ($d \ge 2$, finite abelian phase-space group $\Gamma$ of order $d^2$, $w_s = w_{-s} > 0$, $S = -S \subset \Gamma\setminus\{0\}$) and its classical phase-space Cayley graph $G_S = \mathrm{Cay}(\Gamma, S, w)$, pairing the Weyl comultiplication $\Delta_{\mathrm{WH}}$ with the Bell-basis maximal abelian embedding $\iota_{\mathrm{Bell}}$ yields exact two-way identities:
   $$\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_S) = \kappa_{\mathrm{CM}}^{\mathrm{cb}}(G_S) \le \kappa_{\mathrm{EM}}(G_S), \qquad \alpha_{\mathrm{CMLSI}}(\mathcal{L}_S) = \alpha_{\mathrm{CMLSI}}(G_S), \qquad \kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_S) = \kappa_{\mathrm{BE}}^{\mathrm{cb}}(G_S).$$
2. **Theorem 2 (Exact If-and-Only-If 1-Qubit Ancilla Curvature-Drop Dichotomy):** For every ergodic 1-qubit Pauli semigroup $\mathcal{L}_w$ (ordered WLOG as $w_1 \ge w_2 \ge w_3 \ge 0$ with $w_2 > 0$, spectral gap $\lambda_1 = 2(w_2+w_3)$):
   - **No ancilla:** $\kappa_{\mathrm{CM}}(\mathcal{L}_w) = \lambda_1$ universally (proved via a hyperbolic power-series positivity lemma $9^k > 32k^2 - 24k + 1$ for $k \ge 3$ and an exact **6-square Sum-of-Squares** identity on the 3D Bloch ball).
   - **With ancilla:** $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_w) < \kappa_{\mathrm{CM}}(\mathcal{L}_w) \iff w_3 > 0$, established via an $M_2$-ancilla coherence witness with universal pencil determinant $\det(M_B - \lambda_1 M_A) = -16 w_2^2 w_3^2$ and denominator-free negative witness $b = K + 2w_2w_3$, $c = K$.
3. **Theorem 3 (Universal $d$-Dimensional Depolarizing Bound & Rigorous Quadruple Separation on $K_4$):**
   - For every integer $d \ge 2$, $\frac{1}{2} + \frac{1}{d^2} \le \frac{\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_{\mathrm{dep}, d})}{\lambda_1} \le \frac{1}{2} + \frac{1}{d+1}$, pinning the asymptotic complete-curvature-to-gap ratio to $\frac{1}{2} + O(1/d)$.
   - At $d = 2$ ($K_4$), combining the hyperbolic Cusa–Huygens inequality $\theta(a,b) \le \frac{a+b+4\sqrt{ab}}{6}$ with a Schur-complement Bernstein quartic $Q(t) = 105(1-t)^4 + 154t(1-t)^3 + 140t^2(1-t)^2 + 48t^3(1-t) + 32t^4 > 0$ yields the fully analytical strict chain:
     $$3 \;\le\; \kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_{\mathrm{dep}, 2}) \;=\; \kappa_{\mathrm{CM}}^{\mathrm{cb}}(K_4) \;\le\; \frac{10}{3} \;<\; \frac{58}{17} \;\le\; \kappa_{\mathrm{EM}}(K_4) \;<\; 4 \;=\; \kappa_{\mathrm{CM}}(\mathcal{L}_{\mathrm{dep}, 2}) \;=\; \lambda_1.$$
4. **Theorem 4 (Non-Commutative Lieb-Concavity Bochner Lift & Dimension-Free CMLSI):** Lifting the $\sigma_s$-bijection Bochner decomposition via Lieb's Concavity Theorem (1973) for $\Theta(A, B) = \int_0^1 A^{1-u} \otimes (B^\top)^u\,du$ proves unconditionally for every symmetric $S \subset \Gamma\setminus\{0\}$ satisfying $\{s\}\cup T_s = \{-s\}\cup T_{-s}$ (automatically satisfied for every $n$-qubit Pauli QMS, $d$-dimensional depolarizing channels, unit-weight $1$-local $n$-qudit depolarizing noise, and symplectic $q$-deformed matrix-space channels $\mathrm{Bil}_q, \mathrm{Alt}_q, \mathrm{Her}_{q^2}$):
   $$\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_S) = \kappa_{\mathrm{CM}}^{\mathrm{cb}}(G_S) \;\ge\; 2 + \frac{a_1(S)}{2}, \qquad \alpha_{\mathrm{CMLSI}}(\mathcal{L}_S) \;\ge\; 4 + a_1(S).$$

---

## Verification Architecture

| Layer | Files | Scope & Audit Status |
| :--- | :--- | :--- |
| **Layer 1 (Lean 4.36.0)** | [`lean/PauliWeylQuantumRicci.lean`](lean/PauliWeylQuantumRicci.lean), [`lean/AuditAxioms.lean`](lean/AuditAxioms.lean) | **32 standalone theorems** (zero Mathlib, `-DwarningAsError=true`, `0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`; axioms strictly within standard Lean 4 core `[propext, Classical.choice, Quot.sound]`). Formalizes all algebraic identities, SOS decompositions, Bernstein quartic positivity, rational bounds, and hyperbolic series coefficient positivity. |
| **Layer 2 (Zero-Float SymPy)** | [`scripts/verify_pauli_weyl_ricci.py`](scripts/verify_pauli_weyl_ricci.py), [`tests/test_pauli_weyl_ricci.py`](tests/test_pauli_weyl_ricci.py) | **`ZERO_FLOAT_AST_CLEAN`** (`0` float violations), **6/6 pytest passing**, exact symbolic verification over $\mathbb{Q}[i, \omega]$ (1-qubit, 2-qubit, 1-qutrit cyclotomic field, $\mathrm{Bil}_2(2,2)$, $\mathrm{Alt}_2(4)$), deterministic `master_sha256 = 29939da79e518bb47530e12d83b6e4f02059e72a483c61bc2423d7ab2238b3a0`. |
| **Layer 4 (Exploratory Probes)** | [`scripts/exploratory_pauli_ancilla_probes.py`](scripts/exploratory_pauli_ancilla_probes.py) | Strictly separated floating-point diagnostics (Daleckii–Krein convergence on $\mathcal{L}_{\mathrm{dep},2}\otimes\mathrm{id}_2$, Nelder–Mead multi-start $\kappa_{\mathrm{EM}}(K_n)$ estimates, random $3\times 3$ Lieb concavity check). Never imported by proof layers. |

---

## Reproducing All Checks

```bash
# 1. Layer 2: AST-audited zero-float SymPy verifier + pytest
python scripts/verify_pauli_weyl_ricci.py
pytest -v tests/test_pauli_weyl_ricci.py

# 2. Layer 1: Standalone Lean 4.36.0 compilation & axiom audit
lean -DwarningAsError=true -o lean/PauliWeylQuantumRicci.olean lean/PauliWeylQuantumRicci.lean
LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean

# 3. Layer 4 (optional exploratory numerical diagnostics)
python scripts/exploratory_pauli_ancilla_probes.py
```
