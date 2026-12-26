"""Draw the three figures. Floating point is used for plotting only; every claim shown
is proved in the paper or checked exactly by the two verify scripts."""
import sys
from math import comb, factorial, gamma, pi
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import convolve_modes, dirichlet_modes, unpack  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "figures"
BLUE, ORANGE, GREEN, GREY = "#0072B2", "#D55E00", "#009E73", "#555555"
plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 9.5,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "legend.frameon": False, "pdf.fonttype": 42})


def save(fig, name):
    for ext in ("pdf", "png"):
        meta = {"CreationDate": None} if ext == "pdf" else {}
        fig.savefig(OUT / f"{name}.{ext}", dpi=220, bbox_inches="tight", metadata=meta)
    plt.close(fig)


def weyl(d, n, L):
    p = d / 2
    return (gamma(p + 1) / factorial(d)) ** n * L ** (n * p) / gamma(n * p + 1)


def counts(d, n, top):
    modes, packed = dirichlet_modes(d, top), 1
    for _ in range(n):
        packed = convolve_modes(packed, modes, top)
    return np.cumsum(np.array(unpack(packed, top), dtype=float))


def phase():
    least = {2: 1, 3: 2, 4: 2, 5: 3, 6: 11}
    fig, ax = plt.subplots(figsize=(7.0, 3.3))
    good = [(n, d) for d in range(2, 11) for n in range(1, 15) if n >= least.get(d, 99)]
    bad = [(n, d) for d in range(2, 11) for n in range(1, 15) if n < least.get(d, 99)]
    ax.scatter(*zip(*good), s=62, marker="o", color=BLUE, label="Pólya holds")
    ax.scatter(*zip(*bad), s=46, marker="x", color=ORANGE, linewidths=1.7, label="Pólya fails")
    for d in range(2, 11):
        text = rf"$n_0={least[d]}$" if d in least else "no power"
        ax.text(14.8, d, text, va="center", color=BLUE if d in least else ORANGE)
    ax.axhline(6.5, color=GREY, lw=0.9, ls="--", xmax=0.985)
    ax.set(xlabel=r"number of factors $n$", ylabel=r"dimension $d$ of $S^d_+$",
           xticks=range(1, 15), yticks=range(2, 11), xlim=(0.4, 14.6), ylim=(10.6, 1.4))
    ax.legend(loc="lower center", bbox_to_anchor=(0.5, 1.0), ncol=2)
    save(fig, "fig1_hemisphere_phase_diagram")


def staircase(d, n, top):
    """Points tracing N/W between consecutive integers, with vertical jumps at integers."""
    c = counts(d, n, top)
    xs, ys = [], []
    for k in range(max(1, n * d - 2), top):
        for x in np.linspace(k, k + 1, 6):
            xs.append(x)
            ys.append(c[k] / weyl(d, n, x))
    return np.array(xs), np.array(ys)


def healing():
    fig, (a, b) = plt.subplots(1, 2, figsize=(7.0, 3.0))
    for n, color in ((1, ORANGE), (2, BLUE)):
        x, y = staircase(3, n, 260)
        a.plot(x, y, color=color, lw=1.1, label=rf"$n={n}$")
    a.axhline(1, color=GREY, lw=0.9, ls="--")
    a.set(xlabel=r"energy $\Lambda$", ylabel=r"$N_n(\Lambda)/W_n(\Lambda)$", ylim=(0, 1.75), xlim=(0, 260))
    a.set_title(r"$S^3_+$: two copies heal the failure", fontsize=9.5)
    a.legend(loc="upper right", ncol=2)
    for n, color in ((1, ORANGE), (2, GREEN), (3, BLUE)):
        x, y = staircase(7, n, 24 * n)
        b.plot(x / n, y, color=color, lw=1.1, label=rf"$n={n}$")
    b.axhline(1, color=GREY, lw=0.9, ls="--")
    b.set(xlabel=r"energy per factor $\Lambda/n$", xlim=(5, 24), ylim=(0, 7.2))
    b.set_title(r"$S^7_+$: every power fails", fontsize=9.5)
    b.legend(loc="upper right")
    fig.tight_layout(w_pad=2.0)
    save(fig, "fig2_s3_healing_vs_s7_breakdown")


def heat_ratio(d, t, dirichlet):
    vol = pi ** ((d + 1) / 2) / gamma((d + 1) / 2)
    ls = np.arange(1 if dirichlet else 0, 400)
    mult = np.array([comb(int(l) + d - 2, d - 1) if dirichlet else comb(int(l) + d - 1, d - 1) for l in ls], float)
    theta = np.exp(-np.outer(t, ls * (ls + d - 1.0))) @ mult
    return theta * (4 * pi * t) ** (d / 2) / vol


def criterion():
    fig, (a, b) = plt.subplots(1, 2, figsize=(7.0, 3.1))
    t = np.linspace(0.0015, 1.3, 700)
    styles = {3: (BLUE, "-"), 6: (GREEN, "-"), 7: (ORANGE, "-"), 8: (ORANGE, "--")}
    for d, (color, ls) in styles.items():
        a.plot(t, heat_ratio(d, t, True), color=color, ls=ls, lw=1.5, label=rf"$d={d}$")
    a.axhline(1, color=GREY, lw=0.9, ls=":")
    a.set(xlabel=r"time $t$", ylabel=r"$\Theta(t)\,/\,[(4\pi t)^{-d/2}|M|]$", ylim=(0, 2.75), xlim=(0, 1.3))
    a.set_title("Dirichlet: good powers need a ratio below 1", fontsize=9.5)
    a.legend(loc="upper right", ncol=2)
    t = np.linspace(0.0015, 0.6, 500)
    for d, (color, ls) in {2: (BLUE, "-"), 3: (GREEN, "-"), 4: (ORANGE, "-")}.items():
        b.plot(t, heat_ratio(d, t, False), color=color, ls=ls, lw=1.5, label=rf"$d={d}$")
    b.axhline(1, color=GREY, lw=0.9, ls=":")
    b.set(xlabel=r"time $t$", xlim=(0, 0.6), ylim=(0.5, 7))
    b.set_title("Neumann: always above 1", fontsize=9.5)
    b.legend(loc="upper left")
    fig.tight_layout(w_pad=2.0)
    save(fig, "fig3_curved_heat_trace_criterion")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    phase()
    healing()
    criterion()
