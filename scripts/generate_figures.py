#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate 300-DPI publication figures for erdos-142-arithmetic-tensor-geometry (Campaign 20)."""
from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.5), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Panel A: Regular k-gon spectral multiplier for r = 1, 2 (C_{kAP}), 3
    ks = np.arange(3, 17)
    # Exact multiplier for r-MDS on regular k-gon with 2r <= k:
    # sum_{j=0}^{r-1} 2*sin((2j+1)pi/k)? Wait: for C_{kAP} (r=2, k>=4): 2*cos(pi/k)!
    # General r <= k/2: chord sum of symmetric extremes = sin(r*pi/k) / sin(pi/k) * 2? Let's verify exact formula!
    # At u = 0, sorted projections of e^{i*(2pi*m/k)} (even k): top r are cos(0), cos(2pi/k)...
    # For unit circumradius regular k-gon, average width over S^1 of sum_{j=0}^{r-1} (s_{k-1-j} - s_j) / width(P_k):
    # At r=1: ratio = 1 (for all k >= 3).
    # At r=2 (C_{kAP}, k>=4): sum of 2 extreme vertices = midpoint chord of length 2*cos(pi/k) -> ratio = 2*cos(pi/k)!
    # At r=3 (k>=6): sum of 3 adjacent vertices of regular k-gon has radius 1 + 2*cos(2*pi/k) = sin(3*pi/k)/sin(pi/k)!
    # In general for any 1 <= r <= k/2: exact radius ratio = sin(r*pi/k) / sin(pi/k)!
    # Check r=1: sin(pi/k)/sin(pi/k) = 1. Check r=2: sin(2pi/k)/sin(pi/k) = 2*cos(pi/k)! Check r=3, k=6: sin(pi/2)/sin(pi/6) = 2.0!
    r1 = np.ones_like(ks, dtype=float)
    r2_kap = np.array([1.0 if k == 3 else 2.0 * math.cos(math.pi / k) for k in ks])
    ks3 = np.arange(6, 17)
    r3 = np.array([math.sin(3 * math.pi / k) / math.sin(math.pi / k) for k in ks3])

    ax1.plot(ks, r1, color="#7F8C8D", lw=1.5, ls="--", marker="s", ms=4, label=r"$r=1$ ($1$-MDS / parity code: $\equiv 1$)")
    ax1.plot(ks, r2_kap, color="#1F618D", lw=2.3, marker="o", ms=6, label=r"$C_{k\mathrm{AP}}(m)$ ($r=2$ for $k\geq 4$: $2\cos(\pi/k)$)")
    ax1.plot(ks3, r3, color="#D35400", lw=1.7, ls="-.", marker="^", ms=5, label=r"$r=3$ MDS ($\sin(3\pi/k)/\sin(\pi/k)$)")
    ax1.axhline(2.0, color="#1F618D", lw=1.0, ls=":", alpha=0.65)
    ax1.text(15.8, 2.04, r"asymptote $2$", ha="right", fontsize=8.2, color="#1F618D")

    # Annotate exact algebraic phase transition values k=3,4,5,6
    ann = [
        (3, 1.0, (3.2, 0.72), r"$k=3$: $1$"),
        (4, math.sqrt(2), (4.6, 1.15), r"$k=4$: $\sqrt{2}$"),
        (5, (1 + math.sqrt(5)) / 2, (5.5, 1.38), r"$k=5$: $\varphi$"),
        (6, math.sqrt(3), (7.6, 1.54), r"$k=6$: $\sqrt{3}$"),
    ]
    for kv, yv, (tx, ty), lbl in ann:
        ax1.scatter([kv], [yv], color="#C0392B", s=65, zorder=6)
        ax1.annotate(lbl, xy=(kv, yv), xytext=(tx, ty), fontsize=8.5, color="#922B21", fontweight="bold",
                     arrowprops=dict(arrowstyle="->", color="#922B21", lw=0.8))

    ax1.set_xlim(2.5, 16.5)
    ax1.set_ylim(0.6, 3.15)
    ax1.set_xticks(ks)
    ax1.set_xlabel(r"Progression length $k$")
    ax1.set_ylabel(r"Normalized spectral multiplier $H(T_C; P_k) / (\Delta(P_k)\log_2 m)$")
    ax1.set_title(r"(a) Exact Regular $k$-Gon Spectral Law & $k=4$ Phase Transition")
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel B: Adelic Smith CRT Multi-Prime Dominance
    labels = [
        r"$p=3$" "\n" r"$(9/7)$",
        r"$p=5$" "\n" r"$(15/11)$",
        r"$p=7$" "\n" r"$(21/15)$",
        r"$p=11$" "\n" r"$(33/23)$",
        r"$M=15$" "\n" r"$(135/77)$",
        r"$M=105$" "\n" r"$(27/11)$",
        r"$M=1155$" "\n" r"$(81/23)$",
    ]
    vals = [
        float(Fraction(9, 7)),
        float(Fraction(15, 11)),
        float(Fraction(21, 15)),
        float(Fraction(33, 23)),
        float(Fraction(135, 77)),
        float(Fraction(27, 11)),
        float(Fraction(81, 23)),
    ]
    cols = ["#7FB3D5"] * 4 + ["#2874A6", "#1F618D", "#154360"]
    xs = np.arange(len(labels))
    bars = ax2.bar(xs, vals, color=cols, width=0.62, edgecolor="#222222", lw=0.7)
    ax2.axhline(1.0, color="#7F8C8D", lw=1.0, ls=":")
    ax2.axvline(3.5, color="#C0392B", lw=1.2, ls="--", alpha=0.75)
    ax2.text(1.5, 4.02, "Single-prime places", ha="center", fontsize=8.5, color="#2E86C1", fontweight="bold")
    ax2.text(5.0, 4.02, "Multi-prime CRT", ha="center", fontsize=8.5, color="#154360", fontweight="bold")
    for b, v in zip(bars, vals):
        ax2.text(b.get_x() + b.get_width() / 2.0, v + 0.08, f"{v:.3f}", ha="center", va="bottom", fontsize=8.0)

    ax2.set_xticks(xs)
    ax2.set_xticklabels(labels, fontsize=8.0)
    ax2.set_ylim(0, 4.38)
    ax2.set_ylabel(r"Exact adelic rank-drop factor ($q=3, k=2, \lambda=1$)")
    ax2.set_title(r"(b) Adelic Smith Multi-Prime CRT Placewise Dominance")
    ax2.grid(True, axis="y", alpha=0.25, ls="--")

    fig.tight_layout(pad=1.3)
    out = FIG_DIR / "fig1_kgon_phase_transition_and_crt.png"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.5), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Panel A: Powerful 3-AP step census up to N = 1,000,000
    limit = 1_000_000
    res = set()
    b = 1
    while b * b * b <= limit:
        b3 = b * b * b
        a = 1
        while a * a * b3 <= limit:
            res.add(a * a * b3)
            a += 1
        b += 1
    pows = sorted(res)
    # Find all powerful 3-APs with step d <= 200 and a + 2d <= 1,000,000
    step_counts: dict[int, list[tuple[int, int, int]]] = {}
    for x in pows:
        for d in range(1, 201):
            y = x + d
            z = x + 2 * d
            if z > limit:
                break
            if y in res and z in res:
                step_counts.setdefault(d, []).append((x, y, z))

    ds = sorted(step_counts.keys())
    cnts = [len(step_counts[d]) for d in ds]
    ax1.axvspan(0.5, 23.5, color="#E74C3C", alpha=0.14, label=r"Certified zero gap $1 \leq d \leq 23$")
    ax1.axvline(24, color="#1E8449", lw=1.2, ls="--")
    for d, c in zip(ds, cnts):
        col = "#1E8449" if d % 4 == 0 else ("#2E86C1" if d % 2 == 0 else "#D35400")
        ax1.vlines(d, 0, c, color=col, lw=2.0)
        ax1.scatter([d], [c], color=col, s=28, zorder=5)

    # Legend proxies
    ax1.scatter([], [], color="#1E8449", label=r"$d \equiv 0\;(\mathrm{mod}\;4)$")
    ax1.scatter([], [], color="#2E86C1", label=r"$d \equiv 2\;(\mathrm{mod}\;4)$ (forces $n$ odd)")
    ax1.scatter([], [], color="#D35400", label=r"Odd $d$ (forces $4 \mid n$)")

    ax1.annotate(r"Min. witness $(1,25,49)$ ($d=24$)", xy=(24, len(step_counts[24])),
                 xytext=(31, 4.32), fontsize=8.2, color="#145A32", fontweight="bold", ha="left",
                 arrowprops=dict(arrowstyle="->", color="#145A32", lw=0.9, connectionstyle="arc3,rad=0.14"))
    ax1.annotate(r"$(8,36,64)$ & $(72,100,128)$ ($d=28$)", xy=(28, len(step_counts[28])),
                 xytext=(42, 3.55), fontsize=8.1, color="#145A32", ha="left",
                 arrowprops=dict(arrowstyle="->", color="#145A32", lw=0.85, connectionstyle="arc3,rad=0.08"))
    ax1.text(12, 2.2, "ZERO\n3-APs", ha="center", va="center",
             fontsize=8.5, color="#922B21", fontweight="bold")

    ax1.set_xlim(0, 205)
    ax1.set_ylim(0, 4.95)
    ax1.set_xlabel(r"Common difference $d$ ($1 \leq d \leq 200$, $n+d \leq 10^6$)")
    ax1.set_ylabel(r"Number of powerful 3-APs $(n-d, n, n+d)$")
    ax1.set_title(r"(a) Powerful 3-AP Step Spectrum ($n+d \leq 10^6$) & Zero Gap")
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.9)

    # Panel B: Finite-n Bose-Einstein vs Fermi-Dirac dimensions at n = 6
    n_val = 6
    ks = np.arange(0, 11)
    fermi = [math.comb(n_val, int(k)) for k in ks]
    bose = [math.comb(n_val + int(k) - 1, int(k)) for k in ks]
    # Plot log10(val) for positive values and mark fermi=0 cleanly
    ax2.plot(ks, bose, color="#C0392B", lw=2.2, marker="o", ms=6,
             label=r"Bose $\dim\,\mathrm{Sym}^k(\mathbb{C}^6) = \binom{6+k-1}{k}$")
    ks_f = ks[: n_val + 1]
    ax2.plot(ks_f, fermi[: n_val + 1], color="#1F618D", lw=2.2, ls="--", marker="s", ms=6,
             label=r"Fermi $\dim\,\Lambda^k(\mathbb{C}^6) = \binom{6}{k}$")
    ax2.scatter(ks[n_val + 1:], [0.7] * (len(ks) - n_val - 1), color="#1F618D", marker="x", s=45,
                label=r"Fermi vanishes ($k > 6$: $\binom{6}{k}=0$)")
    ax2.fill_between(ks_f, fermi[: n_val + 1], bose[: n_val + 1], color="#E67E22", alpha=0.14,
                     label=r"Strict Bose dominance ($k \geq 2$)")
    ax2.annotate(r"Exact equality ($k=0,1$)", xy=(1, 6), xytext=(2.2, 2.0),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=0.8), fontsize=8.3)
    ax2.annotate(r"$\binom{11}{6}=462$ vs $\binom{6}{6}=1$", xy=(6, 462), xytext=(6.2, 120),
                 arrowprops=dict(arrowstyle="->", color="#C0392B", lw=0.8), fontsize=8.3, color="#922B21")

    ax2.set_yscale("log")
    ax2.set_xlim(-0.4, 10.4)
    ax2.set_ylim(0.5, 5500)
    ax2.set_xticks(ks)
    ax2.set_xlabel(r"Tensor degree $k$")
    ax2.set_ylabel(r"Sector dimension (log scale; $\times$ marks $0$)")
    ax2.set_title(r"(b) Finite-$n$ Bose–Einstein vs. Fermi–Dirac Duality ($n=6$)")
    ax2.grid(True, which="major", alpha=0.25, ls="--")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.9)

    fig.tight_layout(pad=1.3)
    out = FIG_DIR / "fig2_powerful_3ap_and_bose_fermi.png"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
