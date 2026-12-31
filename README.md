# Projecting quadratic witnesses for weak epsilon-nets

[中文](README.zh.md) · [Paper](paper/paper.pdf) · [Lean statements and audit](lean/Audit.lean) · [Verification guide](VERIFICATION.md) · [Source](paper/paper.tex)

How many points are needed to meet every convex set containing at least one percent of a finite input? The points may lie anywhere. In six dimensions there are inputs for which even 566 points do not suffice. This follows from the bound $r^2/15-r$ at $r=100$, rounded up. It is a worst-case guarantee about a deliberately chosen input.

[Bhore, Browne and Zheng](https://arxiv.org/pdf/2610.40982v3#page=10) obtain a quadratic lower bound in dimension seven and an exponent of $3/2$ in dimension six. Each of their witness hulls fits inside a five-dimensional affine flat in the seven-dimensional construction. After a suitable projection into six dimensions, one piercing point represents at most six distinct original points. Many flats can pass through any of those points.

## Results

- For every fixed integer $s\ge1$, with $D=(s+1)(s+2)/2$, the worst-case size of a weak $1/r$-net in dimension $D$ is $\Omega_s(r^{(s+2)/2})$. Compared with the cited construction, the exponent increases by $1/2$ in dimensions $D$ through $D+s-2$ for every $s\ge2$.
- A self-contained integer construction uses full second moments, a count of labelled incidences and a projection that accounts for different flat dimensions. In dimension six it gives $f_6(r)\ge r^2/15-r$ for every real $r\ge2$. The constant becomes informative at large scales.
- In dimension six, with fractional piercing budget $R\ge1$ and at most $m$ compact convex sets, the worst integral cost is $\Theta(R(1+\log(m/R)))$ for $R\le m\le R e^R$. The paper also treats bounded support, higher dimensions and a necessary condition for exact Hadwiger–Debrunner numbers.

The generic projection principle has classical antecedents. The exponent is a short application to the earlier finite witnesses. We make no claim of priority for projection theory, of optimality of the exponent or constant, or of a minimum possible dimension. This is a preprint without external peer review.

## Verification

Run `python3 -B checks/verify.py` for independent finite diagnostics. The [guide](VERIFICATION.md) gives the exact Lean 4.33.1 and mathlib versions and replay commands. Both the general exponent and the six-dimensional numerical bound are proved in Lean, with real piercing points and no added mathematical hypotheses. The explicit polynomial height estimate and the full asymptotic applications are paper proofs. [Build the PDF](paper/BUILD.md) using the pinned official JMLR style.

Version `v1.0.0`. See [contributions and disclosure](CONTRIBUTIONS.md) for antecedents and the role of OpenAI Codex. Original proof and program sources use MIT. Original text and the paper use CC BY 4.0. See [license details and exceptions](LICENSE).
