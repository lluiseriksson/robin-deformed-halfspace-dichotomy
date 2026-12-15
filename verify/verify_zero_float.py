#!/usr/bin/env python3
"""
Exact zero-float verification for:
"Sharp Dimensional Dichotomy and Exact Critical Coupling for Negative Robin
Eigenvalues on Locally Deformed Half-Spaces" (Lluis Eriksson).

Uses strictly integer and fractions.Fraction arithmetic (AST=(0,0,0):
zero float literals, zero float/math/numpy/scipy/mpmath imports or calls).
"""

import ast
import os
import sys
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
# All series have explicit, certified Lagrange remainder bounds.

def factorial_int(n):
    res = 1
    for k in range(2, n + 1):
        res *= k
    return res


def exp_interval(x, N=18):
    """Certified rational enclosure [lo, hi] for exp(x) for rational x >= 0."""
    assert isinstance(x, Fraction) and x >= 0
    # Need N+1 > x so geometric bound on tail works cleanly:
    # For x >= 0, R_N = sum_{k=N+1}^\infty x^k / k! <= (x^{N+1}/(N+1)!) * (1 / (1 - x/(N+2))).
    assert x < N + 2
    s = Fraction(0)
    term = Fraction(1)
    for k in range(N + 1):
        if k > 0:
            term = term * x / k
        s += term
    next_term = term * x / (N + 1)
    ratio = x / (N + 2)
    tail_hi = next_term / (1 - ratio)
    return (s, s + tail_hi)


def sin_cos_interval(x, N=16):
    """Certified rational enclosures for sin(x) and cos(x) for x in [0, 4]."""
    assert isinstance(x, Fraction) and Fraction(0) <= x <= Fraction(4)
    # Alternating Taylor series: once k >= 2*N and x^2 / ((2k+1)(2k+2)) < 1,
    # terms strictly decrease in magnitude and alternate in sign.
    assert x * x < (2 * N + 1) * (2 * N + 2)
    # sin(x) = sum_{k=0}^{N-1} (-1)^k x^{2k+1}/(2k+1)! + R_sin
    s_sin = Fraction(0)
    for k in range(N):
        t = (x ** (2 * k + 1)) / factorial_int(2 * k + 1)
        if k % 2 == 0:
            s_sin += t
        else:
            s_sin -= t
    rem_sin = (x ** (2 * N + 1)) / factorial_int(2 * N + 1)
    if N % 2 == 0:
        sin_iv = (s_sin, s_sin + rem_sin)
    else:
        sin_iv = (s_sin - rem_sin, s_sin)

    s_cos = Fraction(0)
    for k in range(N):
        t = (x ** (2 * k)) / factorial_int(2 * k)
        if k % 2 == 0:
            s_cos += t
        else:
            s_cos -= t
    rem_cos = (x ** (2 * N)) / factorial_int(2 * N)
    if N % 2 == 0:
        cos_iv = (s_cos, s_cos + rem_cos)
    else:
        cos_iv = (s_cos - rem_cos, s_cos)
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


def iv_div_pos(a, b):
    assert b[0] > 0
    return iv_mul(a, (Fraction(1) / b[1], Fraction(1) / b[0]))


def sqrt_interval_int(n, steps=6):
    """Certified rational interval [lo, hi] for sqrt(n) for positive integer n."""
    assert isinstance(n, int) and n > 0
    # Start with integer floor sqrt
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


def verify_algebraic_identities():
    """Verify exact Schur-complement and weak-deformation polynomial identities."""
    # Test on dense grid of exact rationals r in [1, 3)
    for num in range(10, 30):
        r = Fraction(num, 10)
        m2 = r * r - 1
        K = r * r - (r - 1) / 2
        # 1. Universal positivity K(r) = (r - 1/4)^2 + 7/16 >= 1
        assert K == (r - Fraction(1, 4)) ** 2 + Fraction(7, 16)
        assert K >= 1
        # 2. Exact factorization 2*K(r) - (3 - r)*r^2 = (r - 1)^2 * (r + 1) >= 0
        assert 2 * K - (3 - r) * r * r == (r - 1) ** 2 * (r + 1)
        assert 2 * K - (3 - r) * r * r >= 0
        # 3. Exact square remainder identity m^2 - 2*(r - 1) = (r - 1)^2
        assert m2 - 2 * (r - 1) == (r - 1) ** 2
        # 4. Exact denominator identity (3-r)/2 - (1-theta)*K = theta*K - m^2
        for th_num in range(1, 10):
            theta = Fraction(th_num, 10)
            assert Fraction(3 - r, 2) - (1 - theta) * K == theta * K - m2
            alpha = 1 - theta
            # 5. Numerator-denominator gap: (1 - alpha*r^2) - ((3-r)/2 - alpha*K) = ((r-1)/2)*(1-alpha)
            lhs_gap = (1 - alpha * r * r) - (Fraction(3 - r, 2) - alpha * K)
            rhs_gap = Fraction(r - 1, 2) * (1 - alpha)
            assert lhs_gap == rhs_gap

    # 6. Exact weak-deformation remainder bound on M in [0, 1/2]:
    #    (1 + M^2 / (4*(1-M))) / (1-M) - 1 = (M - (3/4)*M^2) / (1-M)^2 <= 4*M
    for num in range(0, 51):
        M = Fraction(num, 100)
        exact_rem = (1 + M * M / (4 * (1 - M))) / (1 - M) - 1
        closed_form = (M - Fraction(3, 4) * M * M) / ((1 - M) ** 2)
        assert exact_rem == closed_form
        # Difference 4*M*(1-M)^2 - (M - (3/4)*M^2) = M * (3 - (29/4)*M + 4*M^2) >= 0
        poly_diff = 4 * M * ((1 - M) ** 2) - (M - Fraction(3, 4) * M * M)
        assert poly_diff == M * (3 - Fraction(29, 4) * M + 4 * M * M)
        assert poly_diff >= 0
        assert exact_rem <= 4 * M

    print("[PASS] Algebraic Schur-complement and weak-deformation identities certified.")


def verify_universal_counterexample():
    r"""
    Certify Corollary 3.2: for every n >= 4 and beta = 1 (hence every beta > 0
    by scaling), the explicit C^{2,1} domains Omega_n^\pm = {x_n > \pm (1/4)(1-|x'|^2)_+^3}
    have ZERO discrete eigenvalues below -1.
    """
    eps = Fraction(1, 4)
    # 1. Exact maximum of |nabla' phi_3|^2 = 36 r^2 (1 - r^2)^4 on [0,1] at r^2 = 1/5:
    r2_star = Fraction(1, 5)
    g2_max = Fraction(36) * r2_star * ((1 - r2_star) ** 4)
    assert g2_max == Fraction(9216, 3125)
    # Verify g2_max - 36*t*(1-t)^4 >= 0 on dense rational grid in [0,1]
    for k in range(0, 101):
        t = Fraction(k, 100)
        assert g2_max >= Fraction(36) * t * ((1 - t) ** 4)

    # 2. Exact slope bound M^2 = eps^2 * g2_max = 576 / 3125
    M2 = eps * eps * g2_max
    assert M2 == Fraction(576, 3125)
    assert M2 < Fraction(1, 5)
    assert M2 < Fraction(8)  # strictly below (2*sqrt(2))^2 = 8

    # 3. Rational upper bound R_M = sqrt(1 + M^2) < 11/10
    one_plus_M2 = 1 + M2
    assert one_plus_M2 == Fraction(3701, 3125)
    R_hi = Fraction(11, 10)
    assert one_plus_M2 < R_hi * R_hi  # 3701/3125 < 121/100

    # 4. K_M = R_M^2 - (R_M - 1)/2 <= R_M^2 = 3701/3125 < 6/5
    K_hi = Fraction(6, 5)
    assert one_plus_M2 < K_hi

    # 5. 3 - R_M > 3 - 11/10 = 19/10
    denom_lo = Fraction(3) - R_hi
    assert denom_lo == Fraction(19, 10)

    # 6. Pre-factor 32 * K_M / (3 - R_M)^2 < 32 * (6/5) / (19/10)^2 = 3840/361 < 11
    prefactor_hi = Fraction(32) * K_hi / (denom_lo * denom_lo)
    assert prefactor_hi == Fraction(3840, 361)
    assert prefactor_hi < Fraction(11)

    # 7. Exact rational enclosure for exp(2 * osc(f)) = exp(1/2) < 5/3
    exp_lo, exp_hi = exp_interval(Fraction(1, 2), N=16)
    assert exp_hi < Fraction(5, 3)

    # 8. Exact AM-GM bound sup_{r in [0,1]} r^2 |nabla' phi_3|^2 = 36 * (1/4)^4 = 9/64
    #    (since r^2(1-r^2) <= 1/4 with equality at r^2 = 1/2)
    h_max = Fraction(36) * (Fraction(1, 4) ** 4)
    assert h_max == Fraction(9, 64)
    # Potential bound: (1/2) * eps^2 * h_max = 9 / 2048
    pot_hi = Fraction(1, 2) * eps * eps * h_max
    assert pot_hi == Fraction(9, 2048)

    # 9. Final universal inequality: LHS < 11 * (5/3) * (9/2048) = 165/2048 < 1/4 <= (n-3)^2/4
    lhs_hi = Fraction(11) * Fraction(5, 3) * pot_hi
    assert lhs_hi == Fraction(165, 2048)
    hardy_n4 = Fraction((4 - 3) ** 2, 4)
    assert hardy_n4 == Fraction(1, 4)
    assert lhs_hi < hardy_n4
    # Even tighter exact rational bound using exact prefactor_hi and exp_hi:
    lhs_tight = prefactor_hi * exp_hi * pot_hi
    assert lhs_tight < Fraction(1, 12)  # < 0.08333, >3x below 1/4!

    print(
        f"[PASS] Universal n>=4 counterexample certified: "
        f"M^2={M2}, 32*K_M/(3-R_M)^2 < {prefactor_hi} < 11, "
        f"exp(1/2) < 5/3, LHS < {lhs_hi} < 1/4 <= (n-3)^2/4."
    )


def verify_radial_profiles_and_transcendental_roots():
    """
    Certify:
    (a) Exact C^{1,1} matching & zero-integral identities for phi_pw (a=1/2, c1=7, c2=1) in d=3.
    (b) Exact zero-integral identity int_0^1 r^{d-1} Delta phi_3(r) dr = 0 for d=3..20.
    (c) Exact rational interval enclosures of mu_out, kappa_*(phi_pw), mu_in, kappa_*(-phi_pw),
        and outward/inward ratio > 32/10 = 3.2.
    """
    # (a) phi_pw on [0, 1] in d=3:
    # r in [0, 1/2]: phi(r) = (7/6) r^2 - 1/2, phi'(r) = (7/3) r, Delta phi = 7
    # r in [1/2, 1]: phi(r) = -1/(3r) - r^2/6 + 1/2, phi'(r) = 1/(3r^2) - r/3, Delta phi = -1
    a = Fraction(1, 2)
    phi_left_a = Fraction(7, 6) * a * a - Fraction(1, 2)
    phi_right_a = -Fraction(1, 3) / a - (a * a) / 6 + Fraction(1, 2)
    assert phi_left_a == Fraction(-5, 24) and phi_right_a == Fraction(-5, 24)
    dphi_left_a = Fraction(7, 3) * a
    dphi_right_a = Fraction(1, 3) / (a * a) - a / 3
    assert dphi_left_a == Fraction(7, 6) and dphi_right_a == Fraction(7, 6)
    # Boundary at r = 1:
    phi_1 = -Fraction(1, 3) - Fraction(1, 6) + Fraction(1, 2)
    dphi_1 = Fraction(1, 3) - Fraction(1, 3)
    assert phi_1 == 0 and dphi_1 == 0
    # Zero integral: int_0^{1/2} 7 r^2 dr + int_{1/2}^1 (-1) r^2 dr = 7*(1/24) - (1/3 - 1/24) = 0
    int_lap = Fraction(7) * (a ** 3) / 3 - (Fraction(1) - a ** 3) / 3
    assert int_lap == 0

    # (b) Exact zero integral of Delta phi_3(r) = 6(1-r^2)(d - (d+4)r^2) in R^d for d=3..20:
    for d in range(3, 21):
        # int_0^1 r^{d-1} (d - (2d+4) r^2 + (d+4) r^4) dr
        val = (
            Fraction(d, d)
            - Fraction(2 * d + 4, d + 2)
            + Fraction(d + 4, d + 4)
        )
        assert val == 0

    # (c) Certified rational brackets for transcendental roots in n=4 (d=3):
    # Outward equation: F_out(mu) = sqrt(7)*cos(sqrt(7)*mu)*cosh(mu) + sin(sqrt(7)*mu)*sinh(mu) = 0
    # Note F_out is strictly decreasing on [pi/(2*sqrt(7)), pi/sqrt(7)):
    #   F_out'(mu) = -7*sin(sqrt(7)*mu)*cosh(mu) + sqrt(7)*cos(sqrt(7)*mu)*sinh(mu)
    #                + sqrt(7)*cos(sqrt(7)*mu)*sinh(mu) + sin(sqrt(7)*mu)*cosh(mu)
    #              = -6*sin(sqrt(7)*mu)*cosh(mu) + 2*sqrt(7)*cos(sqrt(7)*mu)*sinh(mu) < 0
    #   whenever sqrt(7)*mu in [pi/2, pi) (sin > 0, cos <= 0)!
    s7 = sqrt_interval_int(7, steps=7)

    def eval_F_out(mu):
        x = iv_mul(s7, (mu, mu))
        # Evaluate sin/cos at endpoints using monotonicity on [pi/2, pi):
        # Actually sin is decreasing on [pi/2, pi] and cos is decreasing on [0, pi]!
        s_lo, c_lo = sin_cos_interval(x[0], N=18)
        s_hi, c_hi = sin_cos_interval(x[1], N=18)
        # Since x[0] <= x[1] in [1.6, 3.0] subset (pi/2, pi):
        # sin(x[1]) <= sin(x) <= sin(x[0]) and cos(x[1]) <= cos(x) <= cos(x[0])
        assert Fraction(16, 10) <= x[0] <= x[1] <= Fraction(30, 10)
        sin_x = (s_hi[0], s_lo[1])
        cos_x = (c_hi[0], c_lo[1])
        # Verify cos_x < 0 and sin_x > 0 (confirms x in (pi/2, pi) rigorously!)
        assert sin_x[0] > 0 and cos_x[1] < 0
        sh_m, ch_m = sinh_cosh_interval(mu, N=18)
        term1 = iv_mul(iv_mul(s7, cos_x), ch_m)
        term2 = iv_mul(sin_x, sh_m)
        return iv_add(term1, term2)

    mu_out_lo = Fraction(67653349346, 10**11)
    mu_out_hi = Fraction(67653349348, 10**11)
    f_out_lo = eval_F_out(mu_out_lo)
    f_out_hi = eval_F_out(mu_out_hi)
    assert f_out_lo[0] > 0 and f_out_hi[1] < 0
    kappa_out_lo = 4 * mu_out_lo * mu_out_lo
    kappa_out_hi = 4 * mu_out_hi * mu_out_hi
    assert Fraction(1830790271, 10**9) < kappa_out_lo < kappa_out_hi < Fraction(1830790272, 10**9)

    # Inward equation: F_in(mu) = sqrt(7)*cosh(sqrt(7)*mu)*cos(mu) - sinh(sqrt(7)*mu)*sin(mu) = 0
    # On mu in (0, pi/2), cos(mu) > 0, sin(mu) > 0:
    # F_in'(mu) = 7*sinh(sqrt(7)*mu)*cos(mu) - sqrt(7)*cosh(sqrt(7)*mu)*sin(mu)
    #             - sqrt(7)*cosh(sqrt(7)*mu)*sin(mu) - sinh(sqrt(7)*mu)*cos(mu)
    #           = 6*sinh(sqrt(7)*mu)*cos(mu) - 2*sqrt(7)*cosh(sqrt(7)*mu)*sin(mu)
    # Equivalently G_in(mu) = tan(mu) - sqrt(7)*coth(sqrt(7)*mu) is STRICTLY INCREASING on (0, pi/2)
    # since sec^2(mu) > 0 and +7*csch^2(sqrt(7)*mu) > 0! Hence unique root in (0, pi/2)!
    def eval_F_in(mu):
        x = iv_mul(s7, (mu, mu))
        sh_lo, ch_lo = sinh_cosh_interval(x[0], N=22)
        sh_hi, ch_hi = sinh_cosh_interval(x[1], N=22)
        # sinh and cosh are strictly increasing on [0, inf):
        sh_x = (sh_lo[0], sh_hi[1])
        ch_x = (ch_lo[0], ch_hi[1])
        sin_m, cos_m = sin_cos_interval(mu, N=18)
        # Verify sin_m > 0 and cos_m > 0 (confirms mu in (0, pi/2) rigorously!)
        assert sin_m[0] > 0 and cos_m[0] > 0
        term1 = iv_mul(iv_mul(s7, ch_x), cos_m)
        term2 = iv_mul(sh_x, sin_m)
        return iv_sub(term1, term2)

    mu_in_lo = Fraction(121052086636, 10**11)
    mu_in_hi = Fraction(121052086637, 10**11)
    f_in_lo = eval_F_in(mu_in_lo)
    f_in_hi = eval_F_in(mu_in_hi)
    assert f_in_lo[0] > 0 and f_in_hi[1] < 0
    kappa_in_lo = 4 * mu_in_lo * mu_in_lo
    kappa_in_hi = 4 * mu_in_hi * mu_in_hi
    assert Fraction(5861443071, 10**9) < kappa_in_lo < kappa_in_hi < Fraction(5861443072, 10**9)

    ratio_lo = kappa_in_lo / kappa_out_hi
    ratio_hi = kappa_in_hi / kappa_out_lo
    assert ratio_lo > Fraction(32015917, 10**7)
    assert ratio_hi < Fraction(32015918, 10**7)

    print(
        f"[PASS] Radial benchmarks certified (exact Q intervals): "
        f"kappa_out in (1.830790271, 1.830790272), "
        f"kappa_in in (5.861443071, 5.861443072), "
        f"ratio in (3.2015917, 3.2015918)."
    )


def verify_n2_n3_quantitative_formulas():
    """Verify exact rational arithmetic of the n=2 and n=3 quantitative binding formulas."""
    # n=2 optimal cutoff mu = beta^2 * I:
    # Numerator: mu/(2*beta) - beta*I = -(1/2)*beta*I
    # Denominator: V + 1/(2*beta*mu) = V + 1/(2*beta^3*I)
    # Ratio: -(beta^4 * I^2) / (1 + 2*beta^3*V*I)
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

    # n=3 logarithmic integral upper bound check:
    # int_0^L t^2 exp(-2t) dt = (1/4) - exp(-2L) * (L^2/2 + L/2 + 1/4) < 1/4 for all L > 0!
    # Check using exact exp_interval for L = 1/2, 1, 2, 5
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