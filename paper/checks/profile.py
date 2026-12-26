"""Render the asymptotic rate, not a trajectory or a finite-epsilon simulation.

We take the maximum on 0<=u<=16 with stride 1/500 and use 8192
equal subintervals of phase.  For a positive interior maximizer, keep the
winning signed cosine branch (smoother than the absolute value) to bound
the sampling loss. Its second derivative has size <=5+omega**2. The
tail is at most exp(-16).  The phase profile is 1-Lipschitz.  These
analytic sampling estimates are independent of floating-point rounding.
"""
from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from model import G, OMEGA

GAMMA = float(G)
FREQ = float(OMEGA)
HALF = np.pi/2
PEAK = np.pi - FREQ * np.log(2)
N_PHASE = 8192
LIMIT = 16
STRIDE = 500


def response(u, phase):
    r = np.exp(-u)
    return r * (np.abs(np.cos(phase + FREQ * u)) - r)


def sample(phase, stride=STRIDE, limit=LIMIT):
    u = np.arange(limit * stride + 1, dtype=float) / stride
    values = np.empty_like(phase)
    locations = np.empty_like(phase)
    # Array size is bounded independently of the total number of phases.
    for start in range(0, len(phase), 16):
        batch = slice(start, start + 16)
        val = response(u[None, :], phase[batch, None])
        idx = np.argmax(val, axis=1)
        values[batch] = np.maximum(0, val[np.arange(len(idx)), idx])
        locations[batch] = u[idx]
    return values, locations


def main(figure: Path, data: Path):
    phase = np.linspace(0, np.pi, N_PHASE+1)
    peaks, locations = sample(phase)
    rates = peaks - GAMMA
    checks = np.unique(np.r_[np.arange(0, len(phase), 64),
                              np.argsort(peaks)[:10], np.argsort(-peaks)[:10]])
    fine, _ = sample(phase[checks], 2*STRIDE, LIMIT+4)
    error = float(np.max(np.abs(fine-peaks[checks])))
    budget = max(np.exp(-LIMIT), (5 + FREQ**2)/(8*STRIDE**2))
    assert error <= budget + 1e-12
    assert abs(rates[0]-rates[-1]) < 1e-14
    assert abs(response(np.log(2), PEAK) - 0.25) < 2e-15
    assert rates[N_PHASE//2] <= FREQ/np.e-GAMMA+1e-12
    assert rates.min() < 0 < rates.max() <= 1/4-GAMMA+1e-12
    assert np.count_nonzero(np.diff(rates > 0)) == 2
    print(f"phase intervals={N_PHASE}, u step={1/STRIDE}, tail start={LIMIT}")
    print(f"maximum pointwise sampling bound before rounding={budget:.9g}")
    print(f"largest check difference at {len(checks)} refined phases={error:.9g}")
    print(f"linear interpolation estimate in phase before rounding={np.pi/(2*N_PHASE):.8g}")
    print(f"sampled rate range=[{rates.min():.9g}, {rates.max():.9g}]")
    print(f"sampled rate at pi/2={rates[N_PHASE//2]:.9g}")
    data.parent.mkdir(parents=True, exist_ok=True)
    np.savetxt(data, np.column_stack((phase/np.pi, locations, rates)),
               comments="", header="phase_over_pi,u_grid,rate", fmt="%.12g", delimiter=",")
    mpl.rcParams.update({
        "font.family":"STIXGeneral", "mathtext.fontset":"stix",
        "font.size":10, "axes.labelsize":11, "pdf.fonttype":42,
        "axes.linewidth":0.65, "xtick.major.width":0.65, "ytick.major.width":0.65,
        "xtick.direction":"out", "ytick.direction":"out",
        "path.simplify":False,
    })
    fig, ax = plt.subplots(figsize=(5.05, 2.32), layout="constrained")
    ax.axhline(0, ls=(0,(4,3)), color="0.39", lw=0.8)
    ax.plot(phase/np.pi, rates, color="#126697", lw=1.45)
    ax.plot([0.5], [rates[N_PHASE//2]], marker="s", ms=4.6, color="#ac4600")
    ax.plot([PEAK/np.pi], [0.25-GAMMA], marker="o", ms=5, color="#ac4600")
    ax.spines[["top","right"]].set_visible(False)
    ax.set(xlim=(-0.005,1.005), ylim=(-0.14,0.146), xlabel=r"$\phi/\pi$",
           ylabel=r"$P(\phi)-1/8$")
    ax.set_xticks([0, 0.25, 0.5, 0.75, 1.0],
                  [r"$0$", r"$1/4$", r"$1/2$", r"$3/4$", r"$1$"])
    ax.set_yticks([-0.125,-0.0625,0,0.0625,0.125],
                  [r"$-1/8$",r"$-1/16$",r"$0$",r"$1/16$",r"$1/8$"])
    figure.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(figure, metadata={"CreationDate":None, "ModDate":None,
                                "Title":"Asymptotic exponent over one phase period"})
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("figure", type=Path)
    parser.add_argument("data", type=Path)
    args = parser.parse_args()
    main(args.figure, args.data)
