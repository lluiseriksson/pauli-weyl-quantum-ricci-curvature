"""
Pytest verification suite for Layer 2 (zero-float AST-audited symbolic verifier).
"""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_pauli_weyl_ricci as ver  # noqa: E402


def test_zero_float_ast_clean():
    res = ver.audit_zero_float_ast(ROOT / "scripts" / "verify_pauli_weyl_ricci.py")
    assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res["violations"] == 0


def test_theorem_1_dual_transference():
    res = ver.verify_theorem_1_dual_transference()
    assert res["1q_weyl_intertwining"] == "EXACT_SYMBOLIC"
    assert res["1q_bell_intertwining"] == "EXACT_SYMBOLIC"
    assert res["2q_weyl_projective_group_pairs"] == 240
    assert res["1qutrit_cyclotomic_bell_intertwining_pairs"] == 72


def test_theorem_2_1qubit_dichotomy():
    res = ver.verify_theorem_2_1qubit_dichotomy()
    assert res["bloch_6square_offdiag"] == [0, 0, 0]
    assert res["c1_min_coeff"] == 2
    assert res["c2_min_coeff"] == 2
    assert res["c3_min_coeff"] == 2
    assert res["ancilla_pencil_det"] == "-16*W2^2*W3^2"
    assert res["ancilla_isotropic_upper_bound"] == "10/3"


def test_theorem_3_depolarizing_and_k4():
    res = ver.verify_theorem_3_depolarizing_and_k4()
    assert res["depolarizing_upper_bounds"] == {"d=2": "10/3", "d=3": "27/4", "d=4": "56/5"}
    assert res["k4_schur_bernstein_coeffs"] == [105, 154, 140, 48, 32]
    assert res["k4_rational_chain"] == "3 < 10/3 < 58/17 < 4"


def test_theorem_4_lieb_bochner():
    res = ver.verify_theorem_4_lieb_bochner()
    assert res["nc_4cycle_gram_identity"] == "EXACT_SYMBOLIC"
    sb = res["sigma_bijections"]
    assert sb["dep_q2_n1_K4"]["cmlsi_lb"] == 6
    assert sb["dep_q3_n1_K9"]["cmlsi_lb"] == 11
    assert sb["dep_q2_n2_K16"]["cmlsi_lb"] == 18
    assert sb["1local_q2_n2"]["cmlsi_lb"] == 6
    assert sb["1local_q3_n2"]["cmlsi_lb"] == 11
    assert sb["symplectic_Bil2_2x2"]["cmlsi_lb"] == 8
    assert sb["symplectic_Alt2_4"]["cmlsi_lb"] == 22


def test_deterministic_master_certificate():
    c1 = ver.run_all_verifications()
    c2 = ver.run_all_verifications()
    assert c1["master_sha256"] == c2["master_sha256"]
    assert len(c1["master_sha256"]) == 64
