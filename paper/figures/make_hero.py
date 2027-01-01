"""Wide banner: the cycle, its birth, and the order at denominator 13."""
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from compute import representatives, threshold  # noqa: E402

INK, MUTED, GRID = "#191919", "#666666", "#bbbbbb"
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"


def step(z, eta, q):
    return z+eta*(q-1/(1+np.exp(-z)))


def clean(ax):
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_color(GRID)
    ax.tick_params(colors=MUTED, labelsize=8.5)


def cycle(ax):
    eta, q = 45.0, 2/5
    z = np.arccosh(eta/2-1)
    for _ in range(4000):
        z = step(z, eta, q)
    orbit = [z]
    for _ in range(10):
        orbit.append(step(orbit[-1], eta, q))
    n = np.arange(len(orbit))
    orbit = np.array(orbit)
    ax.axhline(0, color=GRID, lw=0.8)
    ax.plot(n, orbit, color=GRID, lw=1.2, zorder=1)
    up = orbit > 0
    ax.plot(n[up], orbit[up], "o", color=BLUE, ms=6)
    ax.plot(n[~up], orbit[~up], "o", color=ORANGE, ms=6)
    ax.text(10.2, 26, "2 of 5 points positive", ha="right", fontsize=8.5)
    ax.text(10.2, -27, "3 of 5 points negative", ha="right", fontsize=8.5)
    ax.set_ylim(-30, 32)
    ax.set_xticks([0, 5, 10])
    ax.set_xlabel("training step", fontsize=9, color=INK)
    ax.set_ylabel(r"logit $z$", fontsize=9, color=INK)
    ax.set_title("Label 2/5: a cycle of length 5", fontsize=9.5, color=INK)
    clean(ax)


def birth(ax):
    last = float(threshold(5, 2, 30)[0])
    turn = np.arccosh(last/4-1)
    z = np.linspace(turn-0.42, turn+0.5, 400)
    for shift, color, name in ((-0.8, MUTED, "below"), (0, ORANGE, "at $E$"),
                               (0.8, BLUE, "above")):
        x = z.copy()
        for _ in range(5):
            x = step(x, last+shift, 2/5)
        ax.plot(z, x-z, color=color, lw=2)
        top = np.argmax(x-z)
        ax.annotate(name, (z[top], (x-z)[top]), xytext=(0, 3),
                    textcoords="offset points", ha="center", fontsize=8.5)
    ax.axhline(0, color=INK, lw=0.8)
    ax.set_ylim(-0.42, 0.3)
    ax.set_xlabel(r"logit $z$", fontsize=9, color=INK)
    ax.set_ylabel("change after 5 steps", fontsize=9, color=INK)
    ax.set_title("The cycle is born in a fold", fontsize=9.5, color=INK)
    clean(ax)


def order(ax):
    values = sorted((threshold(13, a, 60)[0], a)
                    for _, a in representatives(13))
    ax.axis("off")
    ax.set_xlim(-0.5, 5.5)
    ax.set_ylim(-1.25, 1.35)
    ax.plot([0, 5], [0, 0], color=GRID, lw=1.5, zorder=1)
    for i, (value, a) in enumerate(values):
        low = min(a, 13-a)
        ax.plot(i, 0, "o", color=AQUA, ms=9, zorder=2)
        ax.text(i, -0.22, f"{low}/13\n{13-low}/13", ha="center", va="top",
                fontsize=8.5)
        if i:
            gap = value-values[i-1][0]
            ax.text(i-0.5, 0.2, rf"$10^{{{gap.adjusted()}}}$", ha="center",
                    fontsize=8.5, color=INK)
    ax.text(2.5, 0.72, "order of magnitude of the gaps", ha="center",
            fontsize=8.5, color=MUTED)
    ax.text(2.5, -1.2, "last threshold increases to the right", ha="center",
            fontsize=8.5, color=MUTED)
    ax.set_title("Labels with denominator 13", fontsize=9.5, color=INK)


def main():
    plt.rcParams.update({"font.family": "DejaVu Sans", "text.color": INK})
    fig, axes = plt.subplots(1, 3, figsize=(11.4, 2.95), dpi=300,
                             width_ratios=[1, 1, 1.2])
    cycle(axes[0])
    birth(axes[1])
    order(axes[2])
    fig.tight_layout(pad=0.6, w_pad=2.0)
    fig.savefig(HERE/"hero.png", metadata={"Software": None})


if __name__ == "__main__":
    main()
