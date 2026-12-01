#!/usr/bin/env python3
"""Plot sort_bench JSON results.

Usage (from tools/sort_bench/):
  uv run plot.py bm_merge.json bm_merge.html                 # interactive (zoom, hover values)
  uv run plot.py bm_merge.json bm_merge.svg                  # static (matplotlib)
  uv run plot.py counts.json counts.html                     # counts, metric chosen in the page
  uv run plot.py counts.json counts.svg --metric=swap        # counts, one metric

Two kinds of JSON are read, both with Google Benchmark's layout:
- timing: written by Google Benchmark (--benchmark_out=... or --benchmark_format=json); the
  cpu_time of each benchmark is plotted.
- counts: written by `sort_bench --count-ops --out=...` (context.count_ops is true); each entry
  has the counts cmp, swap, move and moves_eq (= move + 3*swap). The HTML page has a dropdown to
  switch metric; the static plot shows the one given by --metric (default: cmp).

The output extension selects the backend: .html -> Plotly, anything else -> matplotlib.
In the HTML page: drag to zoom, scroll to zoom, double-click to reset, click a legend
entry to hide/show a curve (double-click to isolate it), buttons switch log/linear axes.
"""

import sys, json, collections
from pathlib import Path

METRICS = ["cmp", "swap", "move", "moves_eq"]


def load(path):
  data = json.load(open(path))
  return data["benchmarks"], data.get("context", {})


def series_of(benchmarks, field):
  """Return {name: [(n, b[field]), ...] sorted by n}."""
  series = collections.defaultdict(list)
  for b in benchmarks:
    if b.get("run_type") != "iteration":
      continue
    tokens = b["name"].split("/")
    series[tokens[0]].append((int(tokens[1]), b[field]))
  for pts in series.values():
    pts.sort()
  return series


def title_of(src, context):
  parts = [f"{key}: {context[key]}" for key in ("input", "seed", "value_type") if key in context]
  return Path(src).stem + (f" ({', '.join(parts)})" if parts else "")


def plot_matplotlib(series, ylabel, out, title):
  import matplotlib.pyplot as plt
  for name, pts in series.items():
    counts, ys = tuple(zip(*pts))
    plt.plot(counts, ys, marker=".", fillstyle="none", linestyle="-", label=name)
  plt.xlabel("n")
  plt.ylabel(ylabel)
  plt.title(title)
  plt.legend()
  plt.savefig(out, dpi=150)


def plot_plotly(metrics, out, title, hover_unit):
  """metrics: [(label, ylabel, series)]; with several, a dropdown switches between them."""
  import plotly.graph_objects as go
  fig = go.Figure()
  visible_sets = []
  for i, (label, _, series) in enumerate(metrics):
    first = len(fig.data)
    for name, pts in series.items():
      counts, ys = zip(*pts)
      fig.add_trace(go.Scatter(
        x=counts, y=ys, mode="lines+markers", name=name, visible=(i == 0),
        hovertemplate=f"%{{y:.4g}}{hover_unit}<extra>%{{fullData.name}}</extra>",
      ))
    visible_sets.append(range(first, len(fig.data)))

  def scale_buttons(axis, x):
    return dict(
      type="buttons", direction="left", x=x, y=1.12, xanchor="left", showactive=True,
      buttons=[
        dict(label=f"{axis}: linear", method="relayout", args=[{f"{axis}axis.type": "linear"}]),
        dict(label=f"{axis}: log", method="relayout", args=[{f"{axis}axis.type": "log"}]),
      ],
    )

  menus = [scale_buttons("x", 0.0), scale_buttons("y", 0.3)]
  if len(metrics) > 1:
    n = len(fig.data)
    menus.append(dict(
      type="dropdown", x=0.6, y=1.12, xanchor="left", showactive=True,
      buttons=[
        dict(label=label, method="update",
             args=[{"visible": [k in visible_sets[i] for k in range(n)]},
                   {"yaxis.title.text": ylabel}])
        for i, (label, ylabel, _) in enumerate(metrics)
      ],
    ))

  fig.update_layout(
    title=title,
    xaxis_title="n",
    yaxis_title=metrics[0][1],
    hovermode="x unified",
    updatemenus=menus,
    margin=dict(t=110),
  )
  fig.write_html(out, include_plotlyjs="cdn", config={"scrollZoom": True})


def main():
  args = sys.argv[1:]
  metric = "cmp"
  for a in [a for a in args if a.startswith("--metric=")]:
    metric = a.removeprefix("--metric=")
    args.remove(a)
  if len(args) != 2 or metric not in METRICS:
    print(f"usage: {sys.argv[0]} <json-data> <output-image|output.html> [--metric={'|'.join(METRICS)}]\n"
          "  (--metric: count JSON, static output only; default: cmp)", file=sys.stderr)
    sys.exit(1)
  src, out = args
  benchmarks, context = load(src)
  title = title_of(src, context)
  html = Path(out).suffix.lower() == ".html"

  if context.get("count_ops"):
    if html:
      plot_plotly([(m, f"count ({m})", series_of(benchmarks, m)) for m in METRICS], out, title, "")
    else:
      plot_matplotlib(series_of(benchmarks, metric), f"count ({metric})", out, title)
  else:
    unit = next((b["time_unit"] for b in benchmarks if "time_unit" in b), "ns")
    series = series_of(benchmarks, "cpu_time")
    if html:
      plot_plotly([("time", f"time ({unit})", series)], out, title, f" {unit}")
    else:
      plot_matplotlib(series, f"time ({unit})", out, title)


if __name__ == "__main__":
  main()
