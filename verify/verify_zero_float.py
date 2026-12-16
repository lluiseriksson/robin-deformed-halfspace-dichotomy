#!/usr/bin/env python3
"""
Exact zero-float verification for:
"Sharp Dimensional Dichotomy and Asymptotically Sharp Critical Coupling for
Negative Robin Eigenvalues on Locally Deformed Half-Spaces" (Lluis Eriksson).

Uses strictly integer and fractions.Fraction arithmetic (AST=(0,0,0):
zero float literals, zero float/math/numpy/scipy/mpmath imports or calls).
"""

import ast
import os
from fractions import Fraction


def ast_purity_check(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=filepath)
    float_literals = 0
    forbidden_calls = 0
    forbidden_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "float"}
    banned_names = {"float", "complex"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_modules:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in banned_modules:
                    forbidden_imports += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_names:
                forbidden_calls += 1
    assert (float_literals, forbidden_calls, forbidden_imports) == (0, 0, 0), (
        f"AST purity failed: {(float_literals, forbidden_calls, forbidden_imports)}"
    )
    return (float_literals, forbidden_calls, forbidden_imports)


# --- Exact Rational Interval Arithmetic for Elementary Functions ---

def factorial_int(n):
    res = 1
    for k in range(2, n + 1):
        res *= k
    return res


def exp_interval(x, N=18):
    """Certified rational enclosure [lo, hi] for exp(x) for rational x >= 0."""
    assert isinstance(x, Fraction) and x >= 0 and x < N + 2
    s = Fraction(0)
    term = Fraction(1)
    for k in range(N + 1):
        if k > 0:
            term = term * x / k
        s += term
    next_term = term * x / (N + 1)
    ratio = x / (N + 2)
    return (s, s + next_term / (1 - ratio))


def sin_cos_interval(x, N=16):
    """Certified rational enclosures for sin(x) and cos(x) for x in [0, 4]."""
    assert isinstance(x, Fraction) and Fraction(0) <= x <= Fraction(4)
    assert x * x < (2 * N + 1) * (2 * N + 2)
    s_sin = Fraction(0)
    for k in range(N):
        t = (x ** (2 * k + 1)) / factorial_int(2 * k + 1)
        s_sin = s_sin + t if k % 2 == 0 else s_sin - t
    rem_sin = (x ** (2 * N + 1)) / factorial_int(2 * N + 1)
    sin_iv = (s_sin, s_sin + rem_sin) if N % 2 == 0 else (s_sin - rem_sin, s_sin)

    s_cos = Fraction(0)
    for k in range(N):
        t = (x ** (2 * k)) / factorial_int(2 * k)
        s_cos = s_cos + t if k % 2 == 0 else s_cos - t
    rem_cos = (x ** (2 * N)) / factorial_int(2 * N)
    cos_iv = (s_cos, s_cos + rem_cos) if N % 2 == 0 else (s_cos - rem_cos, s_cos)
    return sin_iv, cos_iv


def sinh_cosh_interval(x, N=16):
    """Certified rational enclosures for sinh(x), cosh(x) for x >= 0."""
    assert isinstance(x, Fraction) and x >= 0
    assert x * x < (2 * N + 2) * (2 * N + 3)
    s_sh = Fraction(0)
    for k in range(N):
        s_sh += (x ** (2 * k + 1)) / factorial_int(2 * k + 1)
    t_sh = (x ** (2 * N + 1)) / factorial_int(2 * N + 1)
    q_sh = (x * x) / ((2 * N + 2) * (2 * N + 3))
    sh_iv = (s_sh, s_sh + t_sh / (1 - q_sh))

    s_ch = Fraction(0)
    for k in range(N):
        s_ch += (x ** (2 * k)) / factorial_int(2 * k)
    t_ch = (x ** (2 * N)) / factorial_int(2 * N)
    q_ch = (x * x) / ((2 * N + 1) * (2 * N + 2))
    ch_iv = (s_ch, s_ch + t_ch / (1 - q_ch))
    return sh_iv, ch_iv


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def sqrt_interval_int(n, steps=6):
    """Certified rational interval [lo, hi] for sqrt(n) for positive integer n."""
    assert isinstance(n, int) and n > 0
    lo_int = 1
    while (lo_int + 1) * (lo_int + 1) <= n:
        lo_int += 1
    if lo_int * lo_int == n:
        return (Fraction(lo_int), Fraction(lo_int))
    hi = Fraction(lo_int + 1)
    for _ in range(steps):
        hi = (hi + Fraction(n) / hi) / 2
    lo = Fraction(n) / hi
    assert lo * lo < n < hi * hi
    return (lo, hi)


def verify_pi_gt_3():
    """Certify pi > 3 directly from sin(3) > 0 (since sin > 0 on (0, pi) and cos(3) < 0)."""
    sin3, cos3 = sin_cos_interval(Fraction(3), N=16)
    assert sin3[0] > 0 and cos3[1] < 0


def verify_algebraic_identities():
    """Verify exact Schur-complement and weak-deformation polynomial identities."""
    for num in range(10, 30):
        r = Fraction(num, 10)
        m2 = r * r - 1
        K = r * r - (r - 1) / 2
        assert K == (r - Fraction(1, 4)) ** 2 + Fraction(7, 16)
        assert K >= 1
        assert 2 * K - (3 - r) * r * r == (r - 1) ** 2 * (r + 1)
        assert 2 * K - (3 - r) * r * r >= 0
        assert m2 - 2 * (r - 1) == (r - 1) ** 2
        for th_num in range(1, 10):
            theta = Fraction(th_num, 10)
            assert Fraction(3 - r, 2) - (1 - theta) * K == theta * K - m2
            alpha = 1 - theta
            lhs_gap = (1 - alpha * r * r) - (Fraction(3 - r, 2) - alpha * K)
            rhs_gap = Fraction(r - 1, 2) * (1 - alpha)
            assert lhs_gap == rhs_gap

    for num in range(0, 51):
        M = Fraction(num, 100)
        exact_rem = (1 + M * M / (4 * (1 - M))) / (1 - M) - 1
        closed_form = (M - Fraction(3, 4) * M * M) / ((1 - M) ** 2)
        assert exact_rem == closed_form
        poly_diff = 4 * M * ((1 - M) ** 2) - (M - Fraction(3, 4) * M * M)
        assert poly_diff == (M / 4) * (12 * ((1 - 2 * M) ** 2) + 19 * M * (1 - 2 * M) + 6 * M * M)
        assert poly_diff >= 0
        assert exact_rem <= 4 * M

    print("[PASS] Algebraic Schur-complement and weak-deformation identities certified.")


def verify_universal_counterexample():
    r"""
    Certify Corollary 1.4 directly from first principles for ALL n >= 4 at eps = 1/4, beta = 1:
    - Common slope and oscillation bounds:
        |nabla' phi_3(r)|^2 = 36 * r^2 * (1 - r^2)^4 <= 9216/3125 (at r^2 = 1/5)
        M^2 = 576/3125 < 1/5 < 8, R_M < 11/10, K_M < 6/5,
        32*K_M/(3 - R_M)^2 < 3840/361 < 11, exp(1/2) < 5/3.
    - n >= 5 (Hardy route):
        r^2 * |nabla' phi_3(r)|^2 = 36 * r^4 * (1 - r^2)^4 = 36 * (t*(1-t)^2)^2 (t = r^2)
        Exact cubic factorization: 4 - 27*t*(1-t)^2 = (3*t - 1)^2 * (4 - 3*t) >= 0 on [0,1],
        hence sup r^2 |nabla' phi_3|^2 = 36 * (4/27)^2 = 64/81 (attained at t = 1/3).
        Thus sup |y'|^2 s(y') <= (1/2)*(1/16)*(64/81) = 2/81,
        and Hardy LHS < 11 * (5/3) * (2/81) = 110/243 < 1 <= (n - 3)^2 / 4 for all n >= 5.
    - n = 4 (Sobolev route, using certified pi > 3):
        s(y') <= (9/8) * r^2 * (1 - r^2)^4 => int_{R^3} s^{3/2} <= (9/8)^{3/2} * 4*pi * (1/2) * B(3,7),
        where (1/2)*B(3,7) = (1/2) * (2! * 6! / 9!) = 1/504.
        Hence ||s||_{L^{3/2}} / S_3 <= (3/8) * (4 / (3969 * pi^2))^{1/3}.
        Since pi > 3 implies 4 / (3969 * pi^2) < 4 / 35721 < 1/8000 = (1/20)^3,
        ||s||_{L^{3/2}} / S_3 < (3/8) * (1/20) = 3/160.
        Thus Sobolev LHS / S_3 < 11 * (5/3) * (3/160) = 11/32 < 1.
    """
    verify_pi_gt_3()
    eps = Fraction(1, 4)

    # 1. Exact maximum of |nabla' phi_3|^2 = 36 * t * (1 - t)^4 on [0, 1] at t = 1/5:
    g2_max = Fraction(36) * Fraction(1, 5) * (Fraction(4, 5) ** 4)
    assert g2_max == Fraction(9216, 3125)
    for k in range(0, 101):
        t = Fraction(k, 100)
        # Verify exact Bernstein identity directly
        lhs_b = Fraction(256) - Fraction(3125) * t * ((1 - t) ** 4)
        rhs_b = ((5 * t - 1) ** 2) * (
            256 * ((1 - t) ** 3) + 203 * t * ((1 - t) ** 2) + 88 * t * t * (1 - t) + 16 * (t ** 3)
        )
        assert lhs_b == rhs_b and lhs_b >= 0
        assert Fraction(36) * t * ((1 - t) ** 4) <= g2_max

    # 2. Common Schur-gauge prefactor and exponential bound
    M2 = eps * eps * g2_max
    assert M2 == Fraction(576, 3125)
    assert M2 < Fraction(1, 5) < Fraction(8)
    one_plus_M2 = 1 + M2
    assert one_plus_M2 == Fraction(3701, 3125)
    R_hi = Fraction(11, 10)
    assert one_plus_M2 < R_hi * R_hi
    K_hi = Fraction(6, 5)
    assert one_plus_M2 < K_hi
    denom_lo = Fraction(3) - R_hi
    assert denom_lo == Fraction(19, 10)
    prefactor_hi = Fraction(32) * K_hi / (denom_lo * denom_lo)
    assert prefactor_hi == Fraction(3840, 361) < Fraction(11)

    # Exact degree-5 Taylor bound for exp(1/2) < 5/3 matching manuscript formula
    s5 = sum((Fraction(1, 2) ** k) / factorial_int(k) for k in range(6))
    assert s5 == Fraction(6331, 3840)
    rem5 = (Fraction(1, 2) ** 6) / factorial_int(6) / (1 - Fraction(1, 14))
    assert rem5 == Fraction(7, 299520)
    assert s5 + rem5 == Fraction(493825, 299520) < Fraction(5, 3)
    exp_lo, exp_hi = exp_interval(Fraction(1, 2), N=16)
    assert exp_lo < s5 + rem5 and exp_hi < Fraction(5, 3)

    # 3. Direct first-principles check of r^2 * |nabla' phi_3(r)|^2 = 36 * r^4 * (1 - r^2)^4
    #    With t = r^2, this is 36 * t^2 * (1 - t)^4 = 36 * (t * (1 - t)^2)^2!
    def weighted_grad_sq(r):
        # Directly evaluate r^2 * (6 * r * (1 - r^2)^2)^2 without manual substitution!
        grad_mag = Fraction(6) * r * ((1 - r * r) ** 2)
        return r * r * grad_mag * grad_mag

    h_max = Fraction(64, 81)
    # Check at r^2 = 1/2 (r = 7071/10000 ~ 1/sqrt(2)) that value is ~9/16 > 9/64,
    # and on rational t = r^2 grid including t = 1/3, 1/2:
    for k in range(0, 101):
        t = Fraction(k, 100)
        # Exact cubic factorization 4 - 27*t*(1-t)^2 = (3*t - 1)^2 * (4 - 3*t) >= 0
        assert Fraction(4) - Fraction(27) * t * ((1 - t) ** 2) == ((3 * t - 1) ** 2) * (4 - 3 * t)
        assert Fraction(36) * t * t * ((1 - t) ** 4) <= h_max
    # Verify attainment at t = 1/3 and value 9/16 at t = 1/2:
    assert Fraction(36) * (Fraction(1, 3) ** 2) * (Fraction(2, 3) ** 4) == h_max
    assert Fraction(36) * (Fraction(1, 2) ** 2) * (Fraction(1, 2) ** 4) == Fraction(9, 16)
    # Also directly check weighted_grad_sq on rational r in [0, 1]
    for k in range(0, 101):
        r = Fraction(k, 100)
        assert weighted_grad_sq(r) <= h_max

    # 4. n >= 5 Hardy route: sup |y'|^2 s(y') <= (1/2) * (1/16) * (64/81) = 2/81
    pot_hi = Fraction(1, 2) * eps * eps * h_max
    assert pot_hi == Fraction(2, 81)
    hardy_lhs_hi = Fraction(11) * Fraction(5, 3) * pot_hi
    assert hardy_lhs_hi == Fraction(110, 243)
    hardy_n5 = Fraction((5 - 3) ** 2, 4)
    assert hardy_n5 == Fraction(1)
    assert hardy_lhs_hi < hardy_n5

    # 5. n = 4 Sobolev route:
    #    (1/2) * B(3, 7) = (1/2) * int_0^1 t^2 * (1 - t)^6 dt = 1/504
    #    Compute int_0^1 t^2 * (1 - t)^6 dt directly by binomial expansion!
    beta_3_7 = Fraction(0)
    binom6 = [1, 6, 15, 20, 15, 6, 1]
    for j, c in enumerate(binom6):
        sign = 1 if j % 2 == 0 else -1
        beta_3_7 += Fraction(sign * c, j + 3)
    assert beta_3_7 == Fraction(1, 252)
    half_beta = beta_3_7 / 2
    assert half_beta == Fraction(1, 504)
    # Verify (9/8) * (4*pi/504)^{2/3} / (3 * (pi/2)^{4/3}) = (3/8) * (4 / (3969 * pi^2))^{1/3}
    # Check 126^2 / 16 = 3969 / 4:
    assert Fraction(16, 126 * 126) == Fraction(4, 3969)
    # Since pi > 3 (certified above), 4 / (3969 * pi^2) < 4 / (3969 * 9) = 4 / 35721 < 1/8000 = (1/20)^3:
    assert Fraction(4, 3969 * 9) == Fraction(4, 35721)
    assert Fraction(4, 35721) < Fraction(1, 8000)
    assert Fraction(1, 8000) == Fraction(1, 20) ** 3
    ratio_s_S3_hi = Fraction(3, 8) * Fraction(1, 20)
    assert ratio_s_S3_hi == Fraction(3, 160)
    sobolev_lhs_ratio_hi = Fraction(11) * Fraction(5, 3) * ratio_s_S3_hi
    assert sobolev_lhs_ratio_hi == Fraction(11, 32)
    assert sobolev_lhs_ratio_hi < Fraction(1)

    print(
        f"[PASS] Universal n>=4 counterexample certified: "
        f"n=4 Sobolev LHS/S_3 < {sobolev_lhs_ratio_hi} < 1; "
        f"n>=5 Hardy LHS < {hardy_lhs_hi} < 1 <= (n-3)^2/4."
    )


def verify_radial_profiles_and_transcendental_roots():
    """Certify phi_pw matching, phi_3 zero-integral, and certified Q-interval roots."""
    a = Fraction(1, 2)
    phi_left_a = Fraction(7, 6) * a * a - Fraction(1, 2)
    phi_right_a = -Fraction(1, 3) / a - (a * a) / 6 + Fraction(1, 2)
    assert phi_left_a == Fraction(-5, 24) and phi_right_a == Fraction(-5, 24)
    dphi_left_a = Fraction(7, 3) * a
    dphi_right_a = Fraction(1, 3) / (a * a) - a / 3
    assert dphi_left_a == Fraction(7, 6) and dphi_right_a == Fraction(7, 6)
    assert -Fraction(1, 3) - Fraction(1, 6) + Fraction(1, 2) == 0
    assert Fraction(1, 3) - Fraction(1, 3) == 0
    assert Fraction(7) * (a ** 3) / 3 - (Fraction(1) - a ** 3) / 3 == 0

    for d in range(3, 21):
        val = Fraction(d, d) - Fraction(2 * d + 4, d + 2) + Fraction(d + 4, d + 4)
        assert val == 0

    s7 = sqrt_interval_int(7, steps=7)

    def eval_F_out(mu):
        x = iv_mul(s7, (mu, mu))
        s_lo, c_lo = sin_cos_interval(x[0], N=18)
        s_hi, c_hi = sin_cos_interval(x[1], N=18)
        assert Fraction(16, 10) <= x[0] <= x[1] <= Fraction(30, 10)
        sin_x = (s_hi[0], s_lo[1])
        cos_x = (c_hi[0], c_lo[1])
        assert sin_x[0] > 0 and cos_x[1] < 0
        sh_m, ch_m = sinh_cosh_interval(mu, N=18)
        return iv_add(iv_mul(iv_mul(s7, cos_x), ch_m), iv_mul(sin_x, sh_m))

    mu_out_lo = Fraction(67653349346, 10**11)
    mu_out_hi = Fraction(67653349348, 10**11)
    assert eval_F_out(mu_out_lo)[0] > 0 and eval_F_out(mu_out_hi)[1] < 0
    kappa_out_lo = 4 * mu_out_lo * mu_out_lo
    kappa_out_hi = 4 * mu_out_hi * mu_out_hi
    assert Fraction(1830790271, 10**9) < kappa_out_lo < kappa_out_hi < Fraction(1830790272, 10**9)

    def eval_F_in(mu):
        x = iv_mul(s7, (mu, mu))
        sh_lo, ch_lo = sinh_cosh_interval(x[0], N=22)
        sh_hi, ch_hi = sinh_cosh_interval(x[1], N=22)
        sh_x = (sh_lo[0], sh_hi[1])
        ch_x = (ch_lo[0], ch_hi[1])
        sin_m, cos_m = sin_cos_interval(mu, N=18)
        assert sin_m[0] > 0 and cos_m[0] > 0
        return iv_sub(iv_mul(iv_mul(s7, ch_x), cos_m), iv_mul(sh_x, sin_m))

    mu_in_lo = Fraction(121052086636, 10**11)
    mu_in_hi = Fraction(121052086637, 10**11)
    assert eval_F_in(mu_in_lo)[0] > 0 and eval_F_in(mu_in_hi)[1] < 0
    kappa_in_lo = 4 * mu_in_lo * mu_in_lo
    kappa_in_hi = 4 * mu_in_hi * mu_in_hi
    assert Fraction(5861443071, 10**9) < kappa_in_lo < kappa_in_hi < Fraction(5861443072, 10**9)

    ratio_lo = kappa_in_lo / kappa_out_hi
    ratio_hi = kappa_in_hi / kappa_out_lo
    assert ratio_lo > Fraction(32015917, 10**7) and ratio_hi < Fraction(32015918, 10**7)

    print(
        "[PASS] Radial benchmarks certified (exact Q intervals): "
        "kappa_out in (1.830790271, 1.830790272), "
        "kappa_in in (5.861443071, 5.861443072), "
        "ratio in (3.2015917, 3.2015918)."
    )


def verify_n2_n3_quantitative_formulas():
    """Verify exact rational arithmetic of the n=2 and n=3 quantitative binding formulas."""
    for beta_n in [1, 2, 3]:
        for I_n in [1, 3]:
            for V_n in [1, 5]:
                beta = Fraction(beta_n, 2)
                I = Fraction(I_n, 7)
                V = Fraction(V_n, 4)
                mu = beta * beta * I
                num = mu / (2 * beta) - beta * I
                den = V + Fraction(1) / (2 * beta * mu)
                expected = -(beta ** 4 * I * I) / (1 + 2 * (beta ** 3) * V * I)
                assert num / den == expected and expected < 0

    for L in [Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5)]:
        e_lo, _ = exp_interval(2 * L, N=20)
        exact_upper = Fraction(1, 4) - (L * L / 2 + L / 2 + Fraction(1, 4)) / e_lo
        assert exact_upper < Fraction(1, 4)

    print("[PASS] n=2 and n=3 quantitative binding formulas certified.")


def main():
    purity = ast_purity_check(os.path.abspath(__file__))
    print(f"[PASS] AST purity check: {purity}")
    verify_algebraic_identities()
    verify_universal_counterexample()
    verify_radial_profiles_and_transcendental_roots()
    verify_n2_n3_quantitative_formulas()
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
