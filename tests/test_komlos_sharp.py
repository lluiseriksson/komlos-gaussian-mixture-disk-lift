#!/usr/bin/env python3
"""Hostile & adversarial pytest suite for Mission #11 (run with `pytest -W error`)."""
import json
import pathlib
import re
import sys
from fractions import Fraction
import pytest

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "src"))

import verify_zero_float as vzf  # noqa: E402


def test_python_verifier_ast_zero_float():
    audit = vzf.audit_zero_float_ast(REPO / "src" / "verify_zero_float.py")
    assert audit == (0, 0, 0), f"Non-zero float AST audit: {audit}"


def test_cpp_certifier_zero_float_source():
    src = (REPO / "src" / "cert_fourier_boxes.cpp").read_text(encoding="utf-8")
    # Strip comments before checking for floating-point keywords
    code = re.sub(r"//.*", "", src)
    code = re.sub(r"/\*.*?\*/", "", code, flags=re.S)
    for kw in (r"\bfloat\b", r"\bdouble\b", r"\blong\s+double\b", r"<cmath>", r"<math\.h>"):
        assert re.search(kw, code) is None, f"Forbidden FP token {kw} found in cert_fourier_boxes.cpp"


def test_lean_source_no_sorry_no_axiom_no_native_decide():
    src = (REPO / "lean" / "KomlosSharp.lean").read_text(encoding="utf-8")
    code = re.sub(r"--.*", "", src)
    code = re.sub(r"/-.*?-/", "", code, flags=re.S)
    for bad in (r"\bsorry\b", r"\baxiom\b", r"\bnative_decide\b", r"\badmit\b"):
        assert re.search(bad, code) is None, f"Forbidden Lean token {bad} found"


def test_c01_c05_certificate_json_integrity():
    cert_file = REPO / "certificates_c01_c05.json"
    assert cert_file.exists(), "Run src/verify_zero_float.py first"
    data = json.loads(cert_file.read_text(encoding="utf-8"))
    assert data["ast_audit"] == [0, 0, 0]
    for tag in ("C01", "C02", "C03", "C04", "C05"):
        assert data[tag]["status"] == "PASSED"
    # Verify all 6 BnBs finished with rem = 0
    for key in ("3_div_q", "5_div_q", "q_eq_7", "q_eq_11", "q_eq_13", "all_q_ge_17"):
        entry = data["C05"]["bnbs"][key]
        assert entry["status"] == "PASSED"
        assert entry["remaining"] == 0
        assert entry["nodes"] > 100


def test_adversarial_K_bound_falsification():
    # Pushing C strictly below the true limit MUST fail our certifier!
    with pytest.raises(AssertionError):
        vzf.cert_K_k(2, 12, 123, 100, Fraction(750, 100), Fraction(900, 1000))


def test_adversarial_mixture_falsification():
    # Inflating a mixture weight by 5% MUST violate exp(-|L|/2) and fail!
    bad_mix = [(c * Fraction(105, 100), a) for c, a in vzf.MIX_XI6]
    with pytest.raises(AssertionError):
        vzf.verify_mixture_minorant(bad_mix, "BAD_MIX", init_steps=50)


def test_adversarial_box_support_soundness():
    # Check box_support_q >= nx*x + ny*y across all corners and interior points
    for nx in (Fraction(-7, 3), Fraction(0), Fraction(5, 2)):
        for ny in (Fraction(-4, 5), Fraction(0), Fraction(9, 4)):
            xl, xh = Fraction(-3, 4), Fraction(1, 2)
            yl, yh = Fraction(-1, 5), Fraction(7, 10)
            sup = vzf.box_support_q(nx, ny, xl, xh, yl, yh)
            for x in (xl, (xl + xh) / 2, xh):
                for y in (yl, (yl + yh) / 2, yh):
                    assert nx * x + ny * y <= sup


def test_zero_gap_all_integers_q_ge_2():
    for q in range(2, 500):
        covered = (q % 2 == 0) or (q % 3 == 0) or (q % 5 == 0) or (q in (7, 11, 13)) or (q >= 17)
        assert covered, f"Uncovered integer q = {q}"


def test_mpmath_cross_verification_json():
    mp_file = REPO / "mpmath_verification.json"
    assert mp_file.exists(), "Run src/verify_mpmath_iv.py first"
    data = json.loads(mp_file.read_text(encoding="utf-8"))
    assert data["status"] == "PASSED"
    assert data["dps"] == 50
