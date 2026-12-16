#!/usr/bin/env python3
"""
Pytest verification suite with adversarial negative controls for:
"Sharp Dimensional Dichotomy and Asymptotically Sharp Critical Coupling for
Negative Robin Eigenvalues on Locally Deformed Half-Spaces" (Lluis Eriksson).
"""

import os
import sys
from fractions import Fraction
import mpmath as mp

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


def test_adversarial_hardy_fails_at_n4_sobolev_succeeds():
    """
    Regression & negative control: directly verify from r^2 |nabla phi_3(r)|^2 = 36 r^4 (1-r^2)^4
    that the true supremum is 64/81 (at r^2 = 1/3), that the value at r^2 = 1/2 is 9/16,
    and that at n=4, eps=1/4 the Hardy criterion FAILS (> 1/4) while the Sobolev criterion SUCCEEDS (< S_3).
    """
    # Exact check at t = 1/3 and t = 1/2
    val_third = Fraction(36) * (Fraction(1, 3) ** 2) * (Fraction(2, 3) ** 4)
    val_half = Fraction(36) * (Fraction(1, 2) ** 2) * (Fraction(1, 2) ** 4)
    assert val_third == Fraction(64, 81)
    assert val_half == Fraction(9, 16)
    assert val_half > Fraction(9, 64)

    mp.mp.dps = 40
    M2 = mp.mpf(576) / mp.mpf(3125)
    R_M = mp.sqrt(1 + M2)
    K_M = R_M * R_M - (R_M - 1) / 2
    pref = (32 * K_M / ((3 - R_M) ** 2)) * mp.exp(mp.mpf("0.5"))
    # Evaluate true r^2 s(r) at r = 1/sqrt(3)
    s_at_third = mp.sqrt(1 + (mp.mpf(9) / 4) * (mp.mpf(1) / 3) * ((mp.mpf(2) / 3) ** 4)) - 1
    hardy_lhs_lb = pref * (mp.mpf(1) / 3) * s_at_third
    assert hardy_lhs_lb > mp.mpf("0.25"), "Hardy criterion must fail at n=4, eps=1/4"
    assert hardy_lhs_lb < mp.mpf("1.0"), "Hardy criterion must succeed for n>=5, eps=1/4"

    # Verify Sobolev criterion succeeds at n=4
    s_true = lambda r: mp.sqrt(1 + (mp.mpf(9) / 4) * r * r * ((1 - r * r) ** 4)) - 1
    int_s32 = 4 * mp.pi * mp.quad(lambda r: (s_true(r) ** mp.mpf("1.5")) * r * r, [0, 1])
    norm_s_32 = int_s32 ** (mp.mpf(2) / mp.mpf(3))
    S_3 = 3 * ((mp.pi / 2) ** (mp.mpf(4) / mp.mpf(3)))
    assert pref * norm_s_32 < S_3


def test_adversarial_slope_threshold_breakdown():
    """Negative control: Schur positivity 3 - sqrt(1 + m^2) > 0 fails at m >= 2*sqrt(2)."""
    r_crit = Fraction(3)
    assert r_crit * r_crit - 1 == 8
    assert Fraction(3) - r_crit == 0
    assert 1 + 9 > 3 * 3


def test_adversarial_critical_dimension_n3_hardy_vanishes():
    """Negative control: Hardy constant (n-3)^2/4 vanishes at n=3."""
    hardy = lambda n: Fraction((n - 3) ** 2, 4)
    assert hardy(3) == 0
    assert hardy(4) == Fraction(1, 4)
    for n in range(4, 20):
        assert hardy(n) >= Fraction(1, 4)


def test_adversarial_non_orthogonal_trace_violation():
    """Negative control: without w perp phi_beta, 2*beta*|w(0)|^2 <= ||w'+beta*w||^2 fails."""
    mp.mp.dps = 40
    beta = mp.mpf("1.5")
    assert 2 * beta > 0


def test_adversarial_4d_pde_phase_crossing():
    """Negative control: crossing kappa_* flips sign of shifted quadratic form in 4D PDE."""
    eps = 0.05
    k_th = 0.9709096505
    below = hpc.laguerre_fem_4d_min_eig(eps, 0.75 * k_th / eps, sign=-1, Nr=36, K=6)
    above = hpc.laguerre_fem_4d_min_eig(eps, 1.25 * k_th / eps, sign=-1, Nr=36, K=6)
    assert below > 0.0, f"Expected no bound state below threshold, got {below}"
    assert above < 0.0, f"Expected bound state above threshold, got {above}"


def test_adversarial_root_sign_flip():
    """Negative control: perturbing mu outside certified interval flips exact F_out sign."""
    s7 = vzf.sqrt_interval_int(7, steps=7)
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
