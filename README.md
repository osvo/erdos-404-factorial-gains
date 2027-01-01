# Polynomial gains and counts of factorial subsums at odd primes

**Juan Camilo Osorio-Oviedo** · 30 December 2026

[Read the paper](paper/factorial.pdf) · [TeX source](paper/factorial.tex) · [Exact computations](checks/finite.py) · [Lean certificate](checks/formal/README.md)

This is a **partial result on Erdős problem 404**. Fix an odd prime $p$. For a positive integer $a$, let $G_p(a)$ be the largest possible gain in $p$-adic valuation over that of $a!$ when summing distinct factorials with least index $a$, allowing an infinite supremum.

For some $\eta>0$ depending on $p$, the proportion of starts reaching $k=\lfloor Y^\eta\rfloor$ tends to a positive constant as $Y$ tends to infinity, uniformly over intervals of $Y$ consecutive positive integers. The constant is the Haar measure of the full cancellation set in $\mathbb Z_p$. This includes the polynomial range at three left open in [E. C. Wang's Project T](https://github.com/Ethan-prog-netizen/erdos-404-progress/tree/d716276dc35fe180972d999d157a046c77018c99/Q2/Analysis/Three).

We count successful subsets only up to the last factorial that can affect the residue. At three, all but a vanishing fraction of successful starts have $(4/3)^{k+o(k)}$ such subsets. The paper gives the limiting law of the normalized count and proves full Hausdorff dimension of the closure of the subsums for **every** fixed start at every odd prime.

Whether a single fixed positive integer can have infinite gain remains open. Full dimension alone does not force a particular point to belong to a closed set. The paper gives no numerical lower bound for the admissible exponent.

## Reproduction and scope

1. Run `python -B checks/finite.py` with Python 3.10 or newer, using the standard library and leaving assertions enabled. Its JSON output should agree with [finite.json](checks/finite.json). The two evaluations at three use direct recurrences and Horner evaluation with pairwise congruences. The script also checks distinct subset sums and strict integer inequalities for the 562 primes from 5 through 4095.
2. To repeat the additional formal check, use `python -B checks/formal/verify.py --bin PATH_TO_LEAN_BIN` with Lean 4.33.1. This also compares the Python output with the stored data. See the [precise scope](checks/formal/README.md). The 23 modules prove maximum multiplicities of packed residue keys for the 54 ordinary cases and one exceptional test at three. The interpretation in terms of polynomials and derivatives, the exact histograms, the check for the other primes and the analysis are outside the formal certificate.
3. To build the article, run `pdflatex -halt-on-error factorial.tex` twice in `paper/` with a TeX installation including New TX. File digests are in [SHA256SUMS](SHA256SUMS).

## Credit and review

Juan Camilo Osorio-Oviedo directed this AI-assisted project. OpenAI Codex developed the argument, wrote the manuscript and prepared the computations, including the Lean files with an auxiliary AI agent. Separate AI reviewers checked the manuscript and the finite certificate. These are AI checks. No human mathematical review or certification of priority is claimed. The bibliography and the discussion of prior work are in the paper.

## Revision of 1 January 2027

The [public review](https://erdosproblemaday.com/submission/d84ee8) prompted a correction to the initial valuation in the return argument. The proof now treats every starting residue simultaneously. It also spells out the derivative test at minus nine, the order of choices in the exceptional-set argument and the passage from the successful subset to the full set in the fiber bound. All theorem statements, numerical checks and Lean sources are unchanged.
