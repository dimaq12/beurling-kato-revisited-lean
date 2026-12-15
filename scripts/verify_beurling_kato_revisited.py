#!/usr/bin/env python3
"""Deterministic numerical verification of the continuous-time Beurling--Kato
characterisations without regularising factors.

Tested statements (finite-dimensional instances, Euclidean operator norm):

  A. Sector image K_psi = {e^{-s} : |arg s| <= psi} u {0} and the strict
     separation alpha_psi(w) := max_{K_psi} |w| < ||w||_inf for polynomials
     with |w(1)| < ||w||_inf.
  B. Scalar two-point regulariser
         H_N(s) = w(e^{-s})^N - w(0)^N - (w(1)^N - w(0)^N)/(1+s)
     satisfies, for |phi| <= psi, with the explicit constant 1/cos(psi):
         int_0^1 |H_N(x e^{i phi})|/x dx <= N L alpha^{N-1} + 2 alpha^N,
         int_1^oo |H_N(x e^{i phi})|/x dx <= N L alpha^{N-1}/cos psi + 2 alpha^N,
     with L = max_{K_psi} |w'|.  The integrals are enclosed from above by a
     certified quadrature: trapezoid value + per-cell Lipschitz remainder
     (|d/du H_N(e^u e^{i phi})| <= b x e^{-x cos psi} + 2 a x/(1+x^2),
     b = N L alpha^{N-1}, a = alpha^N) + analytic tails
     (|H_N| <= (b+2a) x near 0 and |H_N| <= b e^{-x cos psi} + 2a/x at infinity).
  C. Operator bound for sectorial A (resolvent bound M_psi on the boundary
     rays of the sector of half-angle psi, M_0 = sup_t ||(I+tA)^{-1}||):
         ||w(e^{-tA})^N|| <= (1+2 M_0) alpha^N
                 + (M_psi/pi) [N L alpha^{N-1} (1 + 1/cos psi) + 4 alpha^N]
     for every t > 0, without any factor e^{-ktA}; the contour majorant
     (1/2pi) int_{dSigma_psi} |H_N(t lam)| ||(lam-A)^{-1}|| |d lam| is enclosed
     by certified quadrature; and the two-point Cauchy representation
         w(e^{-tA})^N = w(0)^N I + (w(1)^N - w(0)^N)(I+tA)^{-1}
                        + (1/2 pi i) int_{dSigma_psi} H_N(t lam)(lam-A)^{-1} d lam
     is checked by quadrature, including for the degenerate generator
     A_deg = diag(0, A_0) whose resolvent has a pole at lam = 0 on the
     contour (cancelled by H_N(t lam) = O(|lam|)).
  D. Hitting trick: e^{i xi t(xi)} = zeta, 0 < t(xi) <= 2 pi/|xi|, and
         ||(i xi + A)^{-1}|| <= 2 pi M K / |xi|,
     with R = Q_{t}(xi) (zeta - T(t))^{-1} a two-sided inverse of i xi + A.
  E. Divided-difference transfer: for P = w^N with rho = sup_t ||P(T(t))||
     < |P(zeta0)|, ||(zeta0 - T(t))^{-1}|| <= M (sum_k k|p_k|)/(|P(zeta0)| - rho).
  K. One-point Kato necessity: for zeta = e^{i phi} the linear polynomial
     w_zeta(z) = (1 + conj(zeta) z)/2 has |w_zeta(1)| = |cos(phi/2)| < 1
     = ||w_zeta||_inf; for the first N with sup_t ||w_zeta(T(t))^N|| < 1 the
     transfer E gives sup_t ||(zeta - T(t))^{-1}|| <= M (N/2)/(1 - rho).
  F. Equivalent renorming on C^2 (A = diag(0,1), ||x||' = ||Sx||,
     S = [[1,c],[0,1]]): sup_t ||I - e^{-tA}||' = sqrt(1+c^2) > 2, the
     N-th roots of sup_t ||(I - e^{-tA})^N||' tend to 1 < 2, and
     ||I - e^{-tA}||' -> 0 as t -> 0 (a bounded generator gives no small-time
     obstruction in finite dimension).
  G. Infinite-dimensional local renorming example: the orthogonal sum of the
     blocks U_n(t) = S diag(1, e^{-nt}) S^{-1}, S = [[1,3],[0,1]], n = 1..200,
     has ||I - U(log 4/n)|| >= (3/4) sqrt(10) > 2 at times log 4/n -> 0, while
     sup_t ||(I - U(t))^N|| <= sqrt(10) for every N.

Certified enclosures of sampled suprema.  Every supremum over t or over a
boundary ray that enters a check on the "wrong" side (left-hand sides, and
quantities subtracted in a denominator) is replaced by a certified upper
bound: grid maximum + Lipschitz/differential-inequality mesh correction on a
logarithmic grid + analytic tails outside the grid.  The differential
inequalities used (u = log of the grid variable):
    g(u) = ||lam (lam - A)^{-1}||, ||(I + tA)^{-1}||:   |g'| <= g (1 + g),
    ||T(t)||, ||P(T(t))||:      |g'| <= C_1 sum_{k>=1}|p_k|,
    ||(zeta - T(t))^{-1}||:     |g'| <= C_1 g^2,
with C_1 = M_psi/(pi cos psi) >= sup_t ||t A e^{-tA}|| (Cauchy integral over
dSigma_psi; valid also for A_deg since t lam e^{-t lam} vanishes at 0).
Quantities that enter a bound with a positive sign (alpha, L, M, M_0, M_psi,
K) are taken as grid samples, i.e. lower estimates, which makes every gated
inequality a strengthening of the stated one.  All checks are gated on
margin = bound - (value + certified error) >= 0.
"""

import json
import pathlib
import sys
import time
import warnings

import numpy as np
from numpy.polynomial import polynomial as npoly
from scipy.linalg import expm

SEED = 20261215
SLACK = 1e-6
LN10 = float(np.log(10.0))
T0 = time.time()
rng = np.random.default_rng(SEED)
warnings.filterwarnings("ignore")

checks = {}
values = {}


def record(name, ok, **vals):
    checks[name] = bool(ok)
    if vals:
        values[name] = {k: (float(v) if isinstance(v, (float, np.floating, int, np.integer)) else v)
                        for k, v in vals.items()}


def opnorm(B):
    return float(np.linalg.norm(B, 2))


def norms_stack(B):
    return np.linalg.svd(B, compute_uv=False)[..., 0]


def sigma_min(B):
    return np.linalg.svd(B, compute_uv=False)[..., -1]


def ode_riccati(y0, d):
    """Upper solution of |y'| <= y (1 + y) after distance d."""
    e = np.exp(d)
    den = 1.0 + y0 - y0 * e
    return float(y0 * e / den) if den > 0 else float("inf")


def ode_square(y0, c, d):
    """Upper solution of |y'| <= c y^2 after distance d."""
    den = 1.0 - c * y0 * d
    return float(y0 / den) if den > 0 else float("inf")


# --------------------------------------------------------------------------
# polynomials (coefficients, lowest degree first)
# --------------------------------------------------------------------------
POLYS = {
    "1-z": np.array([1.0, -1.0], dtype=complex),
    "(1-z)^2": np.array([1.0, -2.0, 1.0], dtype=complex),
    "z-z^2": np.array([0.0, 1.0, -1.0], dtype=complex),
    "1-z+z^2/2": np.array([1.0, -1.0, 0.5], dtype=complex),
    "(1-z)^3/8+z/4": np.array([1 / 8, -3 / 8 + 1 / 4, 3 / 8, -1 / 8], dtype=complex),
}
NLIST = [1, 2, 3, 4, 8, 16, 32]

THETA_CIRCLE = np.linspace(0.0, 2 * np.pi, 2 ** 17, endpoint=False)
Z_CIRCLE = np.exp(1j * THETA_CIRCLE)


def sup_circle(c):
    vals = np.abs(npoly.polyval(Z_CIRCLE, c))
    k = int(np.argmax(vals))
    return float(vals[k]), complex(Z_CIRCLE[k])


def disc_lipschitz(c):
    """max_{|z|<=1} |c'(z)| via circle sampling plus a mesh correction."""
    d1 = npoly.polyder(c)
    d2 = npoly.polyder(d1) if len(d1) > 1 else np.zeros(1, dtype=complex)
    m1 = np.max(np.abs(npoly.polyval(Z_CIRCLE, d1)))
    m2 = np.sum(np.abs(d2) * np.arange(1, len(d2) + 1)) if len(d2) else 0.0
    return float(m1 + m2 * np.pi / len(Z_CIRCLE))


def sector_data(c, psi, nr=200001):
    """alpha_psi(w), L_psi = max_{K_psi}|w'| from both boundary rays (maximum
    principle / Phragmen--Lindeloef on the sector): certified upper values
    (mesh + truncation corrections) and raw grid maxima (lower values)."""
    cpsi = np.cos(psi)
    rmax = 60.0 / cpsi
    r = np.linspace(0.0, rmax, nr)
    dr = r[1] - r[0]
    u = np.concatenate([np.exp(-r * np.exp(1j * psi)), np.exp(-r * np.exp(-1j * psi)), [0.0]])
    d1 = npoly.polyder(c)
    wv = np.abs(npoly.polyval(u, c))
    dv = np.abs(npoly.polyval(u, d1))
    Ldisc = disc_lipschitz(c)
    d2 = npoly.polyder(d1) if len(d1) > 1 else np.zeros(1, dtype=complex)
    L2 = float(np.sum(np.abs(d2)))
    alpha = float(wv.max()) + Ldisc * dr / 2 + Ldisc * np.exp(-60.0)
    L = float(dv.max()) + L2 * dr / 2 + L2 * np.exp(-60.0)
    return alpha, L, float(wv.max()), float(dv.max())


def interior_max(c, psi):
    cpsi = np.cos(psi)
    r = np.linspace(0.0, 60.0 / cpsi, 20001)
    ph = np.linspace(-psi, psi, 61)
    s = r[None, :] * np.exp(1j * ph[:, None])
    return float(np.abs(npoly.polyval(np.exp(-s), c)).max())


# --------------------------------------------------------------------------
# A. sector image and strict separation
# --------------------------------------------------------------------------
PSIS = [np.pi / 4, np.pi / 3, 5 * np.pi / 12]
SEC = {}
okA = True
okA_int = True
okA_K = True
valsA = {}
for name, c in POLYS.items():
    winf, z0 = sup_circle(c)
    w1 = abs(npoly.polyval(1.0, c))
    for psi in PSIS:
        alpha, L, alpha_raw, L_raw = sector_data(c, psi)
        imax = interior_max(c, psi)
        SEC[(name, psi)] = dict(a=alpha, L=L, a_lo=alpha_raw, L_lo=L_raw)
        okA &= (w1 < winf) and (alpha < winf)
        okA_int &= imax <= alpha * (1 + SLACK)
        valsA[f"{name}|psi={psi:.4f}"] = dict(w1=w1, w_inf=winf, alpha_psi=alpha,
                                              alpha_psi_grid=alpha_raw,
                                              L_psi=L, interior_sample_max=imax,
                                              gap=winf - alpha)
# |e^{-s}| = e^{-r cos phi} < 1 off s = 0, and -> 0 at infinity
for psi in PSIS:
    r = np.logspace(-6, 3, 2001)
    for ph in np.linspace(-psi, psi, 21):
        m = np.abs(np.exp(-r * np.exp(1j * ph)))
        okA_K &= bool(np.all(m < 1.0)) and np.allclose(m, np.exp(-r * np.cos(ph)), rtol=1e-12, atol=1e-280)  # atol only for subnormal underflow
record("sector_image_modulus_below_one", okA_K)
record("alpha_psi_strictly_below_sup_norm", okA, **{k: json.dumps(v) for k, v in valsA.items()})
record("alpha_psi_attained_on_boundary_rays", okA_int)


# --------------------------------------------------------------------------
# B. scalar ray-integral bound for H_N with the explicit constant 1/cos(psi)
# --------------------------------------------------------------------------
def H(c, N, s):
    w0 = npoly.polyval(0.0, c) ** N
    w1 = npoly.polyval(1.0, c) ** N
    return npoly.polyval(np.exp(-s), c) ** N - w0 - (w1 - w0) / (1 + s)


LDISC = {name: disc_lipschitz(c) for name, c in POLYS.items()}


def lip_H_cells(name, N, s, h, L_up, alpha_up, cps):
    """Per-cell bound for |d/du H_N(s)|, s = e^u e^{i phi}, |phi| <= psi, on the
    cells of a logarithmic grid with step h:
        |dH_N/du| <= N |w(e^{-s})|^{N-1} L x e^{-x cos psi} + |w(1)^N - w(0)^N| x/(1+x^2),
    where |w(e^{-s})| on a cell is bounded by the larger endpoint value plus
    Ldisc * sup|d e^{-s}/du| * h/2 (capped by alpha_psi)."""
    c = POLYS[name]
    x = np.abs(s)
    xl, xr = x[:-1], x[1:]
    ex = np.minimum(xr * np.exp(-xl * cps), 1.0 / (np.e * cps))
    wv = np.abs(npoly.polyval(np.exp(-s), c))
    wcell = np.minimum(np.maximum(wv[:-1], wv[1:]) + LDISC[name] * ex * h / 2, alpha_up)
    jump = abs(npoly.polyval(1.0, c) ** N - npoly.polyval(0.0, c) ** N)
    return N * wcell ** (N - 1) * L_up * ex + jump * np.minimum(xr / (1 + xl ** 2), 0.5)


def trap_cert(f, h, lip, const=0.25):
    """Trapezoid value and certified remainder for int f du on a uniform grid;
    lip: per-cell Lipschitz constants (scalar: h^2/4 per cell)."""
    q = h * float(np.sum(f[:-1] + f[1:])) / 2
    err = float(np.sum(lip)) * h * h * const + 1e-10 * abs(q) + 1e-300
    return q, err


def tail_small(b, a, x0):
    return (b + 2 * a) * x0


def tail_large(b, a, X, cps):
    return b * np.exp(-X * cps) / (X * cps) + 2 * a / X


X_CUT_LO = 1e-7
DEC_B = 1000
HB = LN10 / DEC_B
XB_LO = np.exp(np.linspace(-7 * LN10, 0.0, 7 * DEC_B + 1))
XB_HI = np.exp(np.linspace(0.0, 8 * LN10, 8 * DEC_B + 1))
okB = True
worstB = 0.0
worstB_cert = 0.0
worstB_old = 0.0
minB_margin_rel = np.inf
maxB_err = 0.0
for name, c in POLYS.items():
    for psi in [np.pi / 4, np.pi / 3, 5 * np.pi / 12]:
        sd = SEC[(name, psi)]
        cps = np.cos(psi)
        for N in NLIST:
            b_up, a_up = N * sd["L"] * sd["a"] ** (N - 1), sd["a"] ** N
            b_lo, a_lo = N * sd["L_lo"] * sd["a_lo"] ** (N - 1), sd["a_lo"] ** N
            bound_lo = b_lo + 2 * a_lo
            bound_hi = b_lo / cps + 2 * a_lo
            for ph in np.linspace(-psi, psi, 7):
                e = np.exp(1j * ph)
                lipL = lip_H_cells(name, N, XB_LO * e, HB, sd["L"], sd["a"], cps)
                lipH = lip_H_cells(name, N, XB_HI * e, HB, sd["L"], sd["a"], cps)
                qlo, elo = trap_cert(np.abs(H(c, N, XB_LO * e)), HB, lipL)
                qhi, ehi = trap_cert(np.abs(H(c, N, XB_HI * e)), HB, lipH)
                elo += tail_small(b_up, a_up, XB_LO[0])
                ehi += tail_large(b_up, a_up, XB_HI[-1], cps)
                m_lo = bound_lo - (qlo + elo)
                m_hi = bound_hi - (qhi + ehi)
                okB &= m_lo >= 0 and m_hi >= 0
                worstB = max(worstB, qlo / bound_lo, qhi / bound_hi,
                             (qlo + qhi) / (bound_lo + bound_hi))
                worstB_cert = max(worstB_cert, (qlo + elo) / bound_lo, (qhi + ehi) / bound_hi)
                worstB_old = max(worstB_old, (qlo + qhi) / (b_lo * (1 + 1 / cps ** 2) + 4 * a_lo))
                minB_margin_rel = min(minB_margin_rel, m_lo / bound_lo, m_hi / bound_hi)
                maxB_err = max(maxB_err, elo / bound_lo, ehi / bound_hi)
record("ray_integral_bound_H_N", okB, max_ratio_integral_over_bound=worstB,
       max_ratio_certified_enclosure_over_bound=worstB_cert,
       max_ratio_over_weaker_constant_1_plus_1_over_cos2=worstB_old,
       min_relative_margin=minB_margin_rel,
       max_certified_error_relative_to_bound=maxB_err,
       constant="1 + 1/cos(psi)", x_lower_cut=X_CUT_LO, x_upper_cut=float(XB_HI[-1]),
       log_step=HB)


# --------------------------------------------------------------------------
# test generators
# --------------------------------------------------------------------------
def gen_triangular(n=12):
    d = np.logspace(-3, 3, n)
    G = np.triu(rng.standard_normal((n, n)), 1)
    return (np.diag(d) + G * np.sqrt(np.outer(d, d))).astype(complex)


def gen_advdiff(n=30, nu=1.0, peclet=0.25, shift=1.0):
    h = 1.0 / (n + 1)
    c = 2 * nu * peclet / h
    main = 2 * nu / h ** 2 * np.ones(n)
    sub = (-nu / h ** 2 - c / (2 * h)) * np.ones(n - 1)
    sup = (-nu / h ** 2 + c / (2 * h)) * np.ones(n - 1)
    A = np.diag(main) + np.diag(sub, -1) + np.diag(sup, 1) + shift * np.eye(n)
    return A.astype(complex)


def gen_rotated_blocks(nb=4, theta=np.pi / 6):
    mags = np.logspace(-2, 2, nb)
    D = np.zeros((2 * nb, 2 * nb))
    for k, m in enumerate(mags):
        a, b = m * np.cos(theta), m * np.sin(theta)
        D[2 * k:2 * k + 2, 2 * k:2 * k + 2] = [[a, b], [-b, a]]
    V = np.eye(2 * nb) + 0.5 * np.triu(rng.standard_normal((2 * nb, 2 * nb)), 1)
    return (V @ D @ np.linalg.inv(V)).astype(complex)


def blockdiag_zero(A0, k=1):
    n0 = A0.shape[0]
    A = np.zeros((n0 + k, n0 + k), dtype=complex)
    A[k:, k:] = A0
    return A


A_TRI = gen_triangular()
A_ADV = gen_advdiff()
A_ROT = gen_rotated_blocks()
DEG = "degenerate_diag0_triangular_n13"
GENS = {  # name: (A, sector half-angles, dimension of the kernel block)
    "upper_triangular_n12": (A_TRI, [np.pi / 4, np.pi / 3], 0),
    "advection_diffusion_n30": (A_ADV, [np.pi / 3], 0),
    "rotated_blocks_n8": (A_ROT, [np.pi / 3, 5 * np.pi / 12], 0),
    DEG: (blockdiag_zero(A_TRI), [np.pi / 4, np.pi / 3], 1),
}

TGRID = np.logspace(-6, 6, 241)                 # pointwise checks
DEC_F = 250
HF = LN10 / DEC_F
TF = np.logspace(-7, 7, 14 * DEC_F + 1)         # certified suprema in t
DEC_R = 400
HR = LN10 / DEC_R
RGRID = np.logspace(-12, 12, 24 * DEC_R + 1)    # boundary rays, M_0


def poly_matrix(c, E):
    n = E.shape[-1]
    I = np.eye(n, dtype=complex)
    R = c[-1] * I + np.zeros_like(E)
    for ck in c[-2::-1]:
        R = R @ E + ck * I
    return R


GD = {}
for gname, (A, psis, k) in GENS.items():
    n = A.shape[0]
    A0 = A[k:, k:]
    I0 = np.eye(n - k)
    nA0 = opnorm(A0)
    qinv = opnorm(np.linalg.inv(A0))
    E = expm(-TGRID[:, None, None] * A[None])
    EF0 = expm(-TF[:, None, None] * A0[None])
    # boundary rays of Sigma_psi: g = ||lam (lam - A)^{-1}|| (blockwise)
    gray, Mpsi_lo, Mpsi_up = {}, {}, {}
    for psi in psis:
        best = 0.0
        for sgn in (1, -1):
            lam = RGRID * np.exp(1j * sgn * psi)
            gv = RGRID / sigma_min(lam[:, None, None] * I0[None] - A0[None])
            if k:
                gv = np.maximum(gv, 1.0)
            gray[(psi, sgn)] = gv
            best = max(best, float(gv.max()))
        r0, r1 = RGRID[0], RGRID[-1]
        Mpsi_lo[psi] = best
        Mpsi_up[psi] = max(ode_riccati(best, HR / 2), r0 * qinv / (1 - r0 * qinv),
                           1 / (1 - nA0 / r1), 1.0 if k else 0.0)
    m0 = 1.0 / sigma_min(I0[None] + RGRID[:, None, None] * A0[None])
    M0_lo = float(max(1.0, m0.max()))
    M0_up = max(ode_riccati(M0_lo, HR / 2), 1 / (1 - RGRID[0] * nA0),
                (qinv / RGRID[-1]) / (1 - qinv / RGRID[-1]), 1.0)
    psi0 = min(psis)
    C1 = Mpsi_up[psi0] / (np.pi * np.cos(psi0))
    Tn = norms_stack(EF0)
    eps_inf = float(Tn[-1])
    M_lo = float(max(1.0, Tn.max(), max(opnorm(X) for X in E)))
    M_up = max(float(max(1.0, Tn.max())) + C1 * HF / 2, float(np.exp(TF[0] * nA0)))
    P0 = np.zeros((n, n), dtype=complex)
    P0[:k, :k] = np.eye(k)
    GD[gname] = dict(A=A, A0=A0, k=k, psis=psis, E=E, EF0=EF0, I0=I0, nA0=nA0,
                     qinv=qinv, gray=gray, Mpsi=Mpsi_lo, Mpsi_up=Mpsi_up, M0=M0_lo,
                     M0_up=M0_up, C1=C1, M=M_lo, M_up=M_up, eps_inf=eps_inf, P0=P0,
                     eigs=np.linalg.eigvals(A))


def cert_resolvent_sup(g, zeta):
    """grid max and certified upper bound of sup_t ||(zeta - T(t))^{-1}||, |zeta| = 1."""
    gv = 1.0 / sigma_min(zeta * g["I0"][None] - g["EF0"])
    G = float(gv.max())
    d1 = abs(zeta - 1)
    if g["k"]:
        G = max(G, 1 / d1)
    eps0 = float(np.expm1(TF[0] * g["nA0"]))
    small = 1 / (d1 - eps0)
    large = max(1 / d1 if g["k"] else 0.0, 1 / (1 - g["M_up"] * g["eps_inf"]))
    return G, max(ode_square(G, g["C1"], HF / 2), small, large)


def cert_poly_sup(g, p, WN0):
    """grid max and certified upper bound of sup_t ||P(T(t))||, given the
    stack WN0 = P(e^{-tA_0}) on the fine grid."""
    G = float(norms_stack(WN0).max())
    P1 = abs(np.sum(p))
    if g["k"]:
        G = max(G, P1)
    ap = np.abs(p)
    s1 = float(np.sum(ap[1:]))
    j = np.arange(len(p))
    small = P1 + float(np.sum(ap * np.expm1(j * TF[0] * g["nA0"])))
    large = max(P1 if g["k"] else 0.0, float(ap[0]) + s1 * g["M_up"] * g["eps_inf"])
    return G, max(G + g["C1"] * s1 * HF / 2, small, large)


# spectra inside the sectors used (0 allowed only as a semisimple eigenvalue
# carried by the kernel block)
okEig = True
for gname, g in GD.items():
    ev = g["eigs"]
    nz = ev[np.abs(ev) > 1e-12]
    ang = float(np.max(np.abs(np.angle(nz))))
    nzero = int(np.sum(np.abs(ev) <= 1e-12))
    rank_def = g["A"].shape[0] - int(np.linalg.matrix_rank(g["A"]))
    okEig &= all(ang < psi for psi in g["psis"]) and np.min(nz.real) > 0
    okEig &= nzero == g["k"] and rank_def == g["k"] and g["eps_inf"] < 1e-6
    values.setdefault("generators", {})[gname] = dict(
        n=int(g["A"].shape[0]), kernel_dimension=g["k"], zero_eigenvalues=nzero,
        max_abs_arg_nonzero_eigenvalues=ang,
        min_abs_nonzero_eig=float(np.min(np.abs(nz))), max_abs_eig=float(np.max(np.abs(ev))),
        henrici_departure=float(np.sqrt(max(0.0, np.linalg.norm(g["A"], "fro") ** 2
                                            - np.sum(np.abs(ev) ** 2)))
                                / np.linalg.norm(g["A"], "fro")),
        sup_t_norm_semigroup_grid=g["M"], sup_t_norm_semigroup_certified=g["M_up"],
        M0_grid=g["M0"], M0_certified=g["M0_up"],
        M_psi_grid={f"{p:.4f}": v for p, v in g["Mpsi"].items()},
        M_psi_certified={f"{p:.4f}": v for p, v in g["Mpsi_up"].items()},
        C1_bound_sup_t_tAe_minus_tA=g["C1"], norm_T_at_t_max_on_range=g["eps_inf"])
record("generators_sectorial_with_spectrum_inside_sector", okEig)

# --------------------------------------------------------------------------
# C. operator bound without regulariser (explicit constant 1 + 1/cos psi)
# --------------------------------------------------------------------------
okC = True
okC_ends = True
okC_roots = True
valsC = {}
worstC = 0.0
worstC_deg = 0.0
for gname, g in GD.items():
    n = g["A"].shape[0]
    I = np.eye(n)
    for name, c in POLYS.items():
        W = poly_matrix(c, g["E"])
        w0 = npoly.polyval(0.0, c)
        w1 = npoly.polyval(1.0, c)
        winf, _ = sup_circle(c)
        for psi in g["psis"]:
            sd = SEC[(name, psi)]
            alpha, L = sd["a_lo"], sd["L_lo"]
            cps = np.cos(psi)
            Mp, M0 = g["Mpsi"][psi], g["M0"]
            worst = 0.0
            sup_by_N = {}
            WN = np.repeat(I[None], len(TGRID), axis=0).astype(complex)
            Ncur = 0
            for N in NLIST:
                WN = WN @ np.linalg.matrix_power(W, N - Ncur)
                Ncur = N
                norms = norms_stack(WN)
                bound = (1 + 2 * M0) * alpha ** N + Mp / np.pi * (
                    N * L * alpha ** (N - 1) * (1 + 1 / cps) + 4 * alpha ** N)
                okC &= bool(np.all(bound - norms >= 0))
                worst = max(worst, float(norms.max() / bound))
                sup_by_N[N] = (float(norms.max()), float(bound))
                lim_inf = w1 ** N * g["P0"] + w0 ** N * (I - g["P0"])
                e0 = opnorm(WN[0] - w1 ** N * I) / max(1.0, winf ** N)
                einf = opnorm(WN[-1] - lim_inf) / max(1.0, winf ** N)
                okC_ends &= e0 < 1e-2 and einf < 1e-8
            worstC = max(worstC, worst)
            if g["k"]:
                worstC_deg = max(worstC_deg, worst)
            Nmax = NLIST[-1]
            root_exact = sup_by_N[Nmax][0] ** (1 / Nmax)
            root_bound = sup_by_N[Nmax][1] ** (1 / Nmax)
            okC_roots &= root_exact < winf
            valsC[f"{gname}|{name}|psi={psi:.4f}"] = json.dumps(dict(
                max_ratio_exact_over_bound=worst,
                sup_t_norm_by_N={str(k): v[0] for k, v in sup_by_N.items()},
                bound_by_N={str(k): v[1] for k, v in sup_by_N.items()},
                root_exact_N32=root_exact, root_bound_N32=root_bound, alpha=alpha, w_inf=winf))
record("operator_bound_without_regulariser", okC, max_ratio_all=worstC,
       max_ratio_degenerate_generator=worstC_deg, constant="1 + 1/cos(psi)", **valsC)
record("limits_t_to_0_and_t_to_infinity", okC_ends)
record("Nth_root_of_sup_below_sup_norm_N32", okC_roots)

# contour majorant J(t) = (1/2pi) int_{dSigma_psi} |H_N(t lam)| ||(lam - A)^{-1}|| |dlam|
# (certified enclosure) against (M_psi/pi)[N L alpha^{N-1}(1+1/cos psi) + 4 alpha^N],
# and the regulariser triangle inequality
#   ||w(T(t))^N|| <= |w(0)|^N + |w(1)^N - w(0)^N| ||(I+tA)^{-1}|| + J(t).
TJ = [1e-4, 1e-2, 1.0, 1e2, 1e4]
okJ = True
okTri = True
worstJ = 0.0
worstJ_cert = 0.0
maxJ_err = 0.0
minTri_margin = np.inf
maxTri_ratio = 0.0
nTri = 0
nTri_clipped = 0
valsJ = {}
for gname, g in GD.items():
    A = g["A"]
    n = A.shape[0]
    I = np.eye(n)
    ET = {t: expm(-t * A) for t in TJ}
    RT = {t: opnorm(np.linalg.inv(I + t * A)) for t in TJ}
    gw = 0.0
    for psi in g["psis"]:
        cps = np.cos(psi)
        gh = {}
        for sgn in (1, -1):
            gv = g["gray"][(psi, sgn)]
            gh[sgn] = np.array([ode_riccati(v, HR / 2) for v in np.maximum(gv[:-1], gv[1:])])
        for name, c in POLYS.items():
            sd = SEC[(name, psi)]
            w0 = npoly.polyval(0.0, c)
            w1 = npoly.polyval(1.0, c)
            for N in NLIST:
                b_up, a_up = N * sd["L"] * sd["a"] ** (N - 1), sd["a"] ** N
                b_lo, a_lo = N * sd["L_lo"] * sd["a_lo"] ** (N - 1), sd["a_lo"] ** N
                bound = g["Mpsi"][psi] / np.pi * (b_lo * (1 + 1 / cps) + 4 * a_lo)
                for t in TJ:
                    x = t * RGRID
                    sel = x >= X_CUT_LO
                    xs = x[sel]
                    Jq, Je = 0.0, 0.0
                    for sgn in (1, -1):
                        gv = g["gray"][(psi, sgn)][sel]
                        ghs = gh[sgn][sel[1:] & sel[:-1]]
                        hv = np.abs(H(c, N, xs * np.exp(1j * sgn * psi)))
                        LH = lip_H_cells(name, N, xs * np.exp(1j * sgn * psi), HR, sd["L"], sd["a"], cps)
                        Hh = np.maximum(hv[:-1], hv[1:]) + LH * HR / 2
                        lip = (LH * ghs + Hh * ghs * (ghs + 1)) / (2 * np.pi)
                        q, e = trap_cert(hv * gv / (2 * np.pi), HR, lip)
                        Jq += q
                        Je += e
                    Je += g["Mpsi_up"][psi] / np.pi * (tail_small(b_up, a_up, xs[0])
                                                       + tail_large(b_up, a_up, xs[-1], cps))
                    okJ &= bound - (Jq + Je) >= 0
                    worstJ = max(worstJ, Jq / bound)
                    worstJ_cert = max(worstJ_cert, (Jq + Je) / bound)
                    maxJ_err = max(maxJ_err, Je / bound)
                    gw = max(gw, (Jq + Je) / bound)
                    lhs = opnorm(np.linalg.matrix_power(poly_matrix(c, ET[t]), N))
                    rhs = abs(w0) ** N + abs(w1 ** N - w0 ** N) * RT[t] + max(Jq - Je, 0.0)
                    okTri &= rhs - lhs >= 0
                    nTri += 1
                    nTri_clipped += int(Jq - Je < 0)
                    if rhs > 0:
                        maxTri_ratio = max(maxTri_ratio, lhs / rhs)
                    minTri_margin = min(minTri_margin, (rhs - lhs) / max(1.0, rhs))
    valsJ[gname] = gw
record("contour_majorant_certified_quadrature", okJ, max_ratio_quadrature_over_bound=worstJ,
       max_ratio_certified_enclosure_over_bound=worstJ_cert,
       max_certified_error_relative_to_bound=maxJ_err,
       per_generator_max_certified_ratio=json.dumps(valsJ))
record("regulariser_triangle_inequality_certified", okTri,
       min_relative_margin=minTri_margin, max_ratio_lhs_over_rhs=maxTri_ratio,
       cases=nTri, cases_with_lower_enclosure_clipped_to_zero=nTri_clipped)

# two-point Cauchy representation by quadrature (log grid in lam, both rays)
DEC_Q = 200
HQ = LN10 / DEC_Q
LQ = np.logspace(-13, 13, 26 * DEC_Q + 1)
XQ_LO, XQ_HI = 1e-10, 1e10
okRep = True
rep_err = 0.0
valsRep = {}
okDegRep = True
deg_info = {}
for gname in ["upper_triangular_n12", "rotated_blocks_n8", DEG]:
    g = GD[gname]
    A = g["A"]
    n = A.shape[0]
    I = np.eye(n)
    psi = g["psis"][-1]
    cps = np.cos(psi)
    Rs = {}
    for sgn in (1, -1):
        lam = LQ * np.exp(1j * sgn * psi)
        Rs[sgn] = np.linalg.inv(lam[:, None, None] * I[None] - A[None])
    gQ = {sgn: LQ * norms_stack(Rs[sgn]) for sgn in (1, -1)}
    gerr = 0.0
    gtail = 0.0
    gdisc = 0.0
    for name in ["(1-z)^2", "1-z+z^2/2", "z-z^2"]:
        c = POLYS[name]
        sd = SEC[(name, psi)]
        w0 = npoly.polyval(0.0, c)
        w1 = npoly.polyval(1.0, c)
        for t in [1e-3, 1.0, 1e3]:
            m = int(round(np.log10(t)))
            j0 = (13 - 10 - m) * DEC_Q
            j1 = (13 + 10 - m) * DEC_Q + 1
            for N in [1, 3]:
                b_up, a_up = N * sd["L"] * sd["a"] ** (N - 1), sd["a"] ** N
                exact = np.linalg.matrix_power(poly_matrix(c, expm(-t * A)), N)
                total = np.zeros((n, n), dtype=complex)
                disc = 0.0
                for sgn, orient in ((-1, 1.0), (1, -1.0)):  # lower ray outward, upper ray inward
                    e = np.exp(1j * sgn * psi)
                    lam = LQ[j0:j1] * e
                    hv = H(c, N, t * lam)
                    f = hv * lam  # dlam = lam du
                    total += orient * np.trapezoid(f[:, None, None] * Rs[sgn][j0:j1], dx=HQ, axis=0)
                    # crude certified discretisation bound (vector trapezoid, h^2/3 per cell)
                    gq = gQ[sgn][j0:j1]
                    gq = np.array([ode_riccati(v, HQ / 2) for v in np.maximum(gq[:-1], gq[1:])])
                    LH = lip_H_cells(name, N, t * lam, HQ, sd["L"], sd["a"], cps)
                    Hh = np.maximum(np.abs(hv[:-1]), np.abs(hv[1:])) + LH * HQ / 2
                    disc += float(np.sum(LH * gq + Hh * gq * (gq + 1))) * HQ * HQ / 3 / (2 * np.pi)
                rep = w0 ** N * I + (w1 ** N - w0 ** N) * np.linalg.inv(I + t * A) + total / (2j * np.pi)
                scale = max(1.0, opnorm(exact))
                err = opnorm(rep - exact) / scale
                tail = g["Mpsi_up"][psi] / np.pi * (tail_small(b_up, a_up, XQ_LO)
                                                    + tail_large(b_up, a_up, XQ_HI, cps)) / scale
                disc /= scale
                rep_err = max(rep_err, err)
                gerr, gtail, gdisc = max(gerr, err), max(gtail, tail), max(gdisc, disc)
                okRep &= err < 1e-6 and tail < 1e-7 and err <= tail + disc
                if g["k"]:
                    okDegRep &= err < 1e-6 and tail < 1e-7
    valsRep[gname] = json.dumps(dict(max_relative_residual=gerr,
                                     certified_truncation_tail_relative=gtail,
                                     certified_discretisation_bound_relative=gdisc))
    if g["k"]:
        # the resolvent has a pole at lam = 0 on the contour; H_N(t lam) lam (lam - A)^{-1}
        # stays bounded because H_N(t lam) = O(|lam|)
        rsmall = float(LQ[0])
        res_norm = opnorm(Rs[1][0])
        c = POLYS["(1-z)^2"]
        hv0 = abs(H(c, 3, 1.0 * LQ[0] * np.exp(1j * psi)))
        integrand = hv0 * opnorm(LQ[0] * Rs[1][0])
        deg_info = dict(lam_abs_min=rsmall, resolvent_norm_at_lam_min=res_norm,
                        lam_times_resolvent_norm=rsmall * res_norm,
                        H_N_over_lam_abs_at_lam_min=hv0 / rsmall,
                        integrand_norm_at_lam_min=integrand,
                        max_relative_residual=gerr, certified_truncation_tail_relative=gtail)
        okDegRep &= rsmall * res_norm > 0.999 and integrand < 1e-8
record("two_point_cauchy_representation", okRep, max_relative_error=rep_err, **valsRep)
record("two_point_representation_through_resolvent_pole_at_zero", okDegRep, **deg_info)

# --------------------------------------------------------------------------
# D. hitting trick
# --------------------------------------------------------------------------
okD_hit = True
okD_inv = True
okD_bnd = True
worstD = 0.0
inv_err = 0.0
XI = np.concatenate([np.logspace(-4, 4, 41), -np.logspace(-4, 4, 41)])
for gname in ["upper_triangular_n12", "rotated_blocks_n8", "advection_diffusion_n30", DEG]:
    g = GD[gname]
    A = g["A"]
    n = A.shape[0]
    I = np.eye(n)
    for phi0 in [np.pi / 2, np.pi, 4.0]:
        zeta = np.exp(1j * phi0)
        thit = np.where(XI > 0, phi0 / XI, (2 * np.pi - phi0) / np.abs(XI))
        okD_hit &= bool(np.allclose(np.exp(1j * XI * thit), zeta, atol=1e-9))
        okD_hit &= bool(np.all((thit > 0) & (thit <= 2 * np.pi / np.abs(XI) * (1 + 1e-15))))
        Th = expm(-thit[:, None, None] * A[None])
        Kgrid = 1.0 / sigma_min(zeta * I[None] - g["E"])
        Khit = 1.0 / sigma_min(zeta * I[None] - Th)
        K = float(max(Kgrid.max(), Khit.max(), 1.0 / abs(zeta - 1)))
        M = float(max(g["M"], norms_stack(Th).max()))
        for xi, t, E in zip(XI, thit, Th):
            B = np.zeros((2 * n, 2 * n), dtype=complex)
            B[:n, :n] = -(A + 1j * xi * I)
            B[:n, n:] = I
            Q = np.exp(1j * xi * t) * expm(t * B)[:n, n:]
            R = Q @ np.linalg.inv(zeta * I - E)
            Gx = 1j * xi * I + A
            e1 = opnorm(R @ Gx - I)
            e2 = opnorm(Gx @ R - I)
            inv_err = max(inv_err, e1, e2)
            okD_inv &= e1 < 1e-6 and e2 < 1e-6
            res = opnorm(np.linalg.inv(Gx))
            b = 2 * np.pi * M * K / abs(xi)
            okD_bnd &= res <= b * (1 + SLACK)
            worstD = max(worstD, res / b)
record("hitting_time_identity", okD_hit)
record("hitting_inverse_two_sided", okD_inv, max_residual=inv_err)
record("imaginary_axis_resolvent_bound", okD_bnd, max_ratio_resolvent_over_bound=worstD)

# --------------------------------------------------------------------------
# E. divided-difference transfer (certified rho and resolvent suprema)
# --------------------------------------------------------------------------
okE = True
okE_lb = True
valsE = {}
for gname, g in GD.items():
    n = g["A"].shape[0]
    I = np.eye(n)
    k = g["k"]
    for name, c in POLYS.items():
        W = poly_matrix(c, g["E"])
        Wf = poly_matrix(c, g["EF0"])
        w1 = abs(npoly.polyval(1.0, c))
        found = 0
        for N in NLIST:
            P = npoly.polypow(c, N)
            Pinf, zeta0 = sup_circle(P)
            Pz = abs(npoly.polyval(zeta0, P))
            norms = norms_stack(np.linalg.matrix_power(W, N))
            okE_lb &= w1 ** N <= norms[0] * (1 + 1e-2) + 1e-12  # |w(1)|^N <= ||w(T(t))^N|| at small t
            if norms.max() >= Pz or found >= 2:
                continue
            rho_grid, rho_up = cert_poly_sup(g, P, np.linalg.matrix_power(Wf, N))
            if rho_up >= Pz:
                continue
            found += 1
            S1 = float(np.sum(np.arange(len(P)) * np.abs(P)))
            bound = g["M"] * S1 / (Pz - rho_up)
            lhs_grid, lhs_up = cert_resolvent_sup(g, zeta0)
            margin = bound - lhs_up
            okE &= margin >= 0 and abs(zeta0 - 1) > 1e-9
            valsE.setdefault(f"{gname}|{name}", json.dumps(dict(
                N=N, zeta0_arg=float(np.angle(zeta0)), P_inf=Pinf, rho_grid=rho_grid,
                rho_certified=rho_up, resolvent_sup_grid=lhs_grid,
                resolvent_sup_certified=lhs_up, bound=float(bound), margin=float(margin))))
record("divided_difference_resolvent_transfer",
       okE and len(valsE) == len(GD) * len(POLYS), **valsE)
record("w1_power_below_small_time_norm", okE_lb)

# --------------------------------------------------------------------------
# K. one-point Kato necessity test with w_zeta(z) = (1 + conj(zeta) z)/2
# --------------------------------------------------------------------------
PHIS = {"pi/2": np.pi / 2, "pi": np.pi, "3pi/2": 3 * np.pi / 2, "0.3": 0.3}
NK_MAX = 600
okK = True
okK_w = True
valsK = {}
worstK = 0.0
for gname, g in GD.items():
    k = g["k"]
    I0 = g["I0"]
    E0c = g["E"][:, k:, k:]
    for pname, phi in PHIS.items():
        zeta = np.exp(1j * phi)
        cw = np.array([0.5, 0.5 * np.conj(zeta)])
        w1 = abs(npoly.polyval(1.0, cw))
        winf, _ = sup_circle(cw)
        okK_w &= (abs(w1 - abs(np.cos(phi / 2))) < 1e-14 and abs(abs(npoly.polyval(zeta, cw)) - 1) < 1e-14
                  and winf <= 1 + 1e-14 and w1 < 1)
        # coarse search for the first N with sup_t ||w_zeta(T(t))^N|| < 1
        Wc = 0.5 * (I0[None] + np.conj(zeta) * E0c)
        X = Wc.copy()
        Ncoarse = None
        sup1 = None
        for N in range(1, NK_MAX + 1):
            s = float(norms_stack(X).max())
            if k:
                s = max(s, w1 ** N)
            if N == 1:
                sup1 = s
            if s < 1:
                Ncoarse = N
                break
            X = X @ Wc
        if Ncoarse is None:
            okK = False
            valsK[f"{gname}|phi={pname}"] = json.dumps(dict(first_N=None, sup_N1=sup1))
            continue
        # certification on the fine grid
        Wf = 0.5 * (I0[None] + np.conj(zeta) * g["EF0"])
        XF = np.linalg.matrix_power(Wf, Ncoarse)
        N = Ncoarse
        while True:
            p = npoly.polypow(cw, N)
            rho_grid, rho_up = cert_poly_sup(g, p, XF)
            if rho_up < 1 or N >= Ncoarse + 200:
                break
            XF = XF @ Wf
            N += 1
        lhs_grid, lhs_up = cert_resolvent_sup(g, zeta)
        S1 = float(np.sum(np.arange(len(p)) * np.abs(p)))
        bound = g["M"] * S1 / (1 - rho_up) if rho_up < 1 else np.inf
        margin = bound - lhs_up
        ok = rho_up < 1 and margin >= 0 and abs(S1 - N / 2) < 1e-9 * N
        okK &= ok
        worstK = max(worstK, lhs_up / bound)
        valsK[f"{gname}|phi={pname}"] = json.dumps(dict(
            w_zeta_at_1=w1, cos_half_phi=abs(np.cos(phi / 2)), w_zeta_sup_norm=winf,
            sup_t_norm_w_zeta_T_N1=sup1, first_N_grid=Ncoarse, first_N_certified=N,
            rho_grid=rho_grid, rho_certified=rho_up, sum_k_abs_pk=S1, M=g["M"],
            resolvent_sup_grid=lhs_grid, resolvent_sup_certified=lhs_up,
            kernel_block_resolvent=(1 / abs(zeta - 1)) if k else None,
            transfer_bound=float(bound), margin=float(margin)))
record("kato_one_point_linear_test_polynomial", okK_w)
record("kato_one_point_resolvent_bound_via_transfer", okK, max_ratio_resolvent_over_bound=worstK,
       **valsK)

# --------------------------------------------------------------------------
# F. renorming example on C^2
# --------------------------------------------------------------------------
okF = True
valsF = {}
tF = np.logspace(-10, 4, 1401)
for cc in [3.0, 10.0]:
    S = np.array([[1.0, cc], [0.0, 1.0]])
    Si = np.linalg.inv(S)

    def pnorm(B):
        return opnorm(S @ B @ Si)

    D = [np.diag([0.0, 1.0 - np.exp(-t)]) for t in tF]
    n1 = np.array([pnorm(B) for B in D])
    sup1 = float(n1.max())
    roots = {}
    for N in [1, 2, 4, 8, 16, 32, 64, 128, 256]:
        sN = max(pnorm(np.linalg.matrix_power(B, N)) for B in D)
        roots[N] = sN ** (1 / N)
    small = float(n1[0])
    eu = max(opnorm(B) for B in D)  # Euclidean norm: <= 1
    cond = opnorm(S) * opnorm(Si)
    alpha13 = SEC[("1-z", np.pi / 3)]["a"]
    ok = (sup1 > 2.0 and abs(sup1 - np.sqrt(1 + cc ** 2)) < 1e-6 and small < 1e-8
          and all(roots[N] >= roots[2 * N] - 1e-12 for N in [1, 2, 4, 8, 16, 32, 64, 128])
          and roots[256] < 2.0 and abs(roots[256] - 1.0) < 0.01
          and sup1 <= cond * eu * (1 + 1e-12))
    okF &= ok
    valsF[f"c={cc:g}"] = json.dumps(dict(
        sup_t_norm_N1=sup1, sqrt_1_plus_c2=float(np.sqrt(1 + cc ** 2)),
        norm_at_smallest_t=small, euclidean_sup=float(eu), condition_of_S=float(cond),
        Nth_roots={str(k): float(v) for k, v in roots.items()},
        alpha_pi_over_3_of_1_minus_z=alpha13))
record("renorming_example_N1_exceeds_two_roots_tend_to_one", okF, **valsF)

# --------------------------------------------------------------------------
# G. infinite-dimensional local renorming example (orthogonal sum of blocks)
# --------------------------------------------------------------------------
S = np.array([[1.0, 3.0], [0.0, 1.0]])
Si = np.linalg.inv(S)
NB = np.arange(1, 201)
tG = np.logspace(-8, 4, 1201)
NG = [1, 2, 4, 8, 16, 32, 64]
target = 0.75 * np.sqrt(10.0)
okG = True
min_hit = np.inf
max_hit_t = 0.0
supN = {N: 0.0 for N in NG}
supU = 0.0
for nb in NB:
    th = np.log(4.0) / nb
    tt = np.concatenate([tG, [th]])
    ex = np.exp(-nb * tt)
    U = np.einsum("ij,tjk,kl->til", S, np.stack([np.diag([1.0, e]) for e in ex]), Si)
    IU = np.eye(2)[None] - U
    hit = opnorm(IU[-1])
    min_hit = min(min_hit, hit)
    max_hit_t = max(max_hit_t, th)
    okG &= hit >= target * (1 - 1e-12)
    supU = max(supU, float(norms_stack(U).max()))
    X = IU.copy()
    Ncur = 1
    for N in NG:
        X = X @ np.linalg.matrix_power(IU, N - Ncur) if N > Ncur else X
        Ncur = N
        nv = norms_stack(X)
        exact = (1 - ex) ** N * np.sqrt(10.0)
        okG &= bool(np.all(nv <= np.sqrt(10.0) * (1 + 1e-12)))
        okG &= bool(np.allclose(nv, exact, rtol=1e-10, atol=1e-14))
        supN[N] = max(supN[N], float(nv.max()))
okG &= target > 2.0 and min(np.log(4.0) / NB) < 0.01
condS = opnorm(S) * opnorm(Si)
okG &= supU <= condS * (1 + 1e-12)
record("infinite_dimensional_renorming_small_time_obstruction", okG,
       three_quarters_sqrt10=target, min_over_blocks_norm_I_minus_U_at_log4_over_n=min_hit,
       smallest_hitting_time=float(np.log(4.0) / NB[-1]),
       sup_t_n_norm_U=supU, condition_of_S=condS,
       sup_t_n_norm_I_minus_U_power=json.dumps({str(N): v for N, v in supN.items()}),
       Nth_roots_of_sqrt10=json.dumps({str(N): float(np.sqrt(10.0) ** (1 / N)) for N in NG}))

# --------------------------------------------------------------------------
elapsed = time.time() - T0
all_passed = all(checks.values())
out = dict(seed=SEED, slack=SLACK, runtime_seconds=elapsed, checks=checks,
           all_passed=all_passed, values=values)
path = pathlib.Path(__file__).resolve().parent / "beurling_kato_verification.json"
path.write_text(json.dumps(out, indent=2, sort_keys=True))
for k, v in checks.items():
    print(f"{'PASS' if v else 'FAIL'}  {k}")
print(f"all_passed={all_passed}  runtime={elapsed:.1f}s")
sys.exit(0 if all_passed else 1)
