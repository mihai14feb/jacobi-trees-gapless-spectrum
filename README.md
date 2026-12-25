# Gapless periodic Jacobi operators on trees

An answer to Problem 16.4 of Yusuke Watanabe, *Gaussian Belief Propagation and Periodic Jacobi Matrices on Trees*
([arXiv 2611.29381](https://arxiv.org/abs/2611.29381)).

**Proof:** [PROOF.md](PROOF.md).

**Status (2026-12-25).** The proof is complete on paper. An AI review by Gemini found no gap and asked for some clarifications, which
are in the text. No human expert has reviewed it. The formalization in Lean 4 has started and is **not finished**; until it is, please
treat the result as not verified by machine. A search of arXiv, Zenodo, GitHub and the web on 2026-12-25 found no earlier answer to
the problem.

## The statement

Let G be a finite connected loopless multigraph with n vertices, a number D_v at each vertex and a positive weight w_e on each edge.
These coefficients lift to the universal cover of G, which is a tree, and define a bounded self-adjoint operator

    (H psi)(x) = D_x psi(x) + sum of w_xy psi(y) over the neighbours y of x

on the square summable functions on this tree. Its spectrum has at most n - 1 bounded gaps.

Watanabe proved that for a nonbipartite regular graph of degree at least three there is a nonempty open set of coefficients for which
the spectrum is an interval. Problem 16.4 asks whether this holds for every connected nonbipartite graph of minimum degree at least
three.

**Theorem.** Let G be connected.

- **(A)** If some vertex h lies on every cycle of G, then the coefficients for which all n - 1 gaps are open form a dense open set. So no
  open set of coefficients gives an interval.
- **(B)** If G is nonbipartite, has minimum degree at least three, and no vertex lies on every cycle, then there is a nonempty open set
  of coefficients for which the spectrum is an interval.

For simple graphs the answer to Problem 16.4 is therefore yes. For multigraphs it is no: the triangle with two doubled edges is a
counterexample. Part (A) also shows that Conjecture 10.4 of Avni, Breuer and Simon
([arXiv 1911.02612](https://arxiv.org/abs/1911.02612)), which is false in general, is true for every graph with a vertex on all cycles.

## Earlier work

- Regular graphs: Watanabe, Theorem 12.8 of the paper above; independently S. Kang, [Zenodo 23919706](https://doi.org/10.5281/zenodo.23919706).
- Graphs with two vertices: A. Figà-Talamanca and T. Steger; J. Garza-Vargas and A. Kulkarni, [arXiv 1912.10137](https://arxiv.org/abs/1912.10137).
- Gap labelling: T. Sunada; N. Avni, J. Breuer and B. Simon.
- Graphs without two disjoint cycles: L. Lovász, Mat. Lapok 16 (1965), 289–299.

## Files

- `PROOF.md`: the proof.
- `numerics/`: the scripts behind Section 5 of the proof. They are numerical checks, not part of the proof. They need NumPy, SciPy and,
  for `classify.py`, NetworkX.

The mathematics was developed with AI assistance. The repository is licensed under the [Apache License 2.0](LICENSE). Corrections are
welcome as issues.
