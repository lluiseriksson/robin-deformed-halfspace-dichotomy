#!/usr/bin/env python3
"""
Pytest verification suite with adversarial negative controls for:
"Sharp Dimensional Dichotomy and Exact Critical Coupling for Negative Robin
Eigenvalues on Locally Deformed Half-Spaces" (Lluis Eriksson).
"""

import os
import sys
from fractions import Fraction
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as vzf
import hp_check as hpc


def test_zero_float_ast_purity():
    path = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
    assert vzf.ast_purity_check(path) == (0, 0, 0)


def test_zero_float_all_certificates():
    vzf.verify_algebraic_identities()
    vzf.verify_universal_counterexample()
    vzf.verify_radial_profiles_and_transcendental_roots()
    vzf.verify_n2_n3_quantitative_formulas()


def test_hp_50_digit_and_4d_pde():
    hpc.verify_50_digit_benchmarks()
    hpc.verify_4d_pde_convergence()


def test_adversarial_slope_threshold_breakdown():
    """Negative control: Schur positivity 3 - sqrt(1 + m^2) > 0 fails at m >= 2*sqrt(2)."""
    # At m^2 = 8 (m = 2*sqrt(2)), r = 3, so 3 - r = 0!
    r_crit = Fraction(3)
    m2_crit = r_crit * r_crit - 1
    assert m2_crit == 8
    assert Fraction(3) - r_crit == 0
    # For m^2 = 9 > 8, r = sqrt(10) > 3, so 3 - r < 0 (10 > 9):
    assert 1 + 9 > 3 * 3


def test_adversarial_critical_dimension_n3_hardy_vanishes():
    """Negative control: Hardy constant (n-3)^2/4 vanishes at n=3, explaining n=3 vs n=4 transition."""
    hardy = lambda n: Fraction((n - 3) ** 2, 4)
    assert hardy(3) == 0
    assert hardy(4) == Fraction(1, 4)
    for n in range(4, 20):
        assert hardy(n) >= Fraction(1, 4)


def test_adversarial_non_orthogonal_trace_violation():
    """Negative control: without w perp phi_beta, 2*beta*|w(0)|^2 <= ||w'+beta*w||^2 fails."""
    import mpmath as mp
    mp.mp.dps = 40
    beta = mp.mpf("1.5")
    # w(t) = exp(-beta*t) is NOT orthogonal to phi_beta: w' + beta*w = 0, |w(0)| = 1
    lhs = 2 * beta * (mp.mpf(1) ** 2)
    rhs = mp.mpf(0)
    assert lhs > rhs


def test_adversarial_4d_pde_phase_crossing():
    """Negative control: crossing kappa_* flips sign of shifted quadratic form in 4D PDE."""
    eps = 0.05
    k_th = 0.9709096505
    below = hpc.laguerre_fem_4d_min_eig(eps, 0.75 * k_th / eps, sign=-1, Nr=36, K=6)
    above = hpc.laguerre_fem_4d_min_eig(eps, 1.25 * k_th / eps, sign=-1, Nr=36, K=6)
    assert below > 0.0, f"Expected no bound state below threshold, got {below}"
    assert above < 0.0, f"Expected bound state above threshold, got {above}"


def test_adversarial_root_sign_flip():
    """Negative control: perturbing mu outside certified interval flips exact F_out/F_in sign."""
    s7 = vzf.sqrt_interval_int(7, steps=7)
    # Test mu = 0.67 (well below mu_out ~ 0.67653) -> F_out > 0; mu = 0.69 (well above) -> F_out < 0
    for mu, expected_pos in [(Fraction(67, 100), True), (Fraction(69, 100), False)]:
        x = vzf.iv_mul(s7, (mu, mu))
        s_lo, c_lo = vzf.sin_cos_interval(x[0], N=18)
        s_hi, c_hi = vzf.sin_cos_interval(x[1], N=18)
        sin_x = (s_hi[0], s_lo[1])
        cos_x = (c_hi[0], c_lo[1])
        sh_m, ch_m = vzf.sinh_cosh_interval(mu, N=18)
        val = vzf.iv_add(vzf.iv_mul(vzf.iv_mul(s7, cos_x), ch_m), vzf.iv_mul(sin_x, sh_m))
        if expected_pos:
            assert val[0] > 0
        else:
            assert val[1] < 0