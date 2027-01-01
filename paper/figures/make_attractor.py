"""Long-run iterates of one training rule against the step size (label 2/5)."""
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from compute import threshold  # noqa: E402

INK, MUTED, BLUE, ORANGE = "#191919", "#666666", "#257de0", "#f47230"
A, N = 2, 5


def main():
    last = float(threshold(N, A, 30)[0])
    eta = np.linspace(4.5, 56, 1500)
    critical = np.arccosh(eta/2-1)
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8.5,
                         "text.color": INK, "axes.labelcolor": INK,
                         "xtick.color": MUTED, "ytick.color": MUTED})
    fig, ax = plt.subplots(figsize=(3.5, 2.5), dpi=300)
    for start in (critical, -critical):
        z = start.copy()
        for step in range(3120):
            z = z+eta*(A/N-1/(1+np.exp(-z)))
            if step >= 3000:
                low = eta <= last
                ax.plot(eta[low], z[low], ",", color=MUTED, alpha=0.35)
                if step >= 3110:
                    ax.plot(eta[~low], z[~low], ".", color=BLUE, ms=1.6,
                            mew=0)
    ax.axvline(last, color=ORANGE, lw=1.2)
    ax.annotate(f"$E(2,5)\\approx{last:.2f}$", (last, -29), xytext=(-5, 0),
                textcoords="offset points", ha="right", va="bottom")
    ax.annotate("five-cycle for every\nlarger step size", (last, 31),
                xytext=(4, 0), textcoords="offset points", ha="left",
                va="top", fontsize=8)
    ax.set_xlim(4.5, 56)
    ax.set_ylim(-31, 32)
    ax.set_xlabel(r"step size $\eta$")
    ax.set_ylabel(r"logit $z$ after 3000 steps")
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    for side in ("left", "bottom"):
        ax.spines[side].set_color("#bbbbbb")
    fig.tight_layout(pad=0.4)
    fig.savefig(HERE/"attractor.png", metadata={"Software": None})


if __name__ == "__main__":
    main()
