# Gapless periodic Jacobi operators on trees: an answer to Problem 16.4 of arXiv 2611.29381

This is the first proof, on paper, 25 December 2026. Not refereed and not formalized. It uses gap labelling and the theorem of Lovász on graphs
without two disjoint cycles. The proof that is verified in Lean 4 is self-contained: see [PROOF.md](PROOF.md) and the
[paper](paper/jacobi-trees-gapless-spectrum.pdf).

## 0. The question and the answer

Let $`G`$ be a finite connected loopless multigraph with vertex set $`V`$, $`|V|=n\ge 2`$, and edge set $`\mathcal E`$ (parallel edges are distinct edges). Coefficients are $`\theta=(D,w)\in\Theta:=ℝ^V\times(0,\infty)^{\mathcal E}`$. Let $`\widetilde H=\widetilde H_\theta`$ be the lifted Jacobi operator on the universal cover $`\mathcal T`$ of $`G`$:

```math
(\widetilde H\psi)(x)=D_x\psi(x)+\sum_{y\sim x}w_{xy}\,\psi(y).
```

Call $`G`$ **good** if there is a nonempty open set of $`\theta\in\Theta`$ for which $`\sigma(\widetilde H_\theta)`$ is an interval.

**Problem 16.4** (Watanabe, arXiv 2611.29381). Is every connected nonbipartite graph of minimum degree at least three good?

> **Theorem.** Let $`G`$ be connected.
>
> **(A)** If some vertex $`h`$ lies on every cycle of $`G`$ (that is, $`G-h`$ is a forest), then the set of $`\theta`$ for which $`\sigma(\widetilde H_\theta)`$ has $`n-1`$ bounded gaps is open and dense in $`\Theta`$. In particular $`G`$ is not good.
>
> **(B)** If $`G`$ is nonbipartite, has minimum degree at least three, and no vertex lies on every cycle, then $`G`$ is good.

So for connected nonbipartite graphs of minimum degree $`\ge3`$: *good* $`\iff`$ *no vertex lies on every cycle*.

- For **simple** graphs the answer to 16.4 is **yes**: $`G-h`$ has minimum degree $`\ge 2`$, so it contains a cycle.
- For **multigraphs** the answer is **no**. Example: the triangle with two doubled edges (Section 2.9).
- By (A), Conjecture 10.4 of Avni–Breuer–Simon (all gaps are open for a dense open set of coefficients), which is false in general, is true for every $`G`$ that has a vertex lying on every cycle.

Section 1 collects standard facts with proofs. Section 2 proves (A), Section 3 proves (B). The two detailed calculations are 2.4–2.6 and 3.4.

---

## 1. Preliminaries

### 1.1 Half-tree functions

It is convenient to allow zero weights: $`\overline\Theta=ℝ^V\times[0,\infty)^{\mathcal E}`$. The cover $`\mathcal T`$ and all definitions stay the same.

For an oriented edge $`\gamma=(u\to v)`$ let $`\bar\gamma=(v\to u)`$. Remove a lift of the edge from $`\mathcal T`$ and let $`m_\gamma(z)`$, $`\operatorname{Im}z>0`$, be the diagonal entry at the lift of $`v`$ of the resolvent of $`\widetilde H`$ restricted to the component containing that lift. Let $`G_v(z)`$ be the diagonal entry of $`(\widetilde H-z)^{-1}`$ at a lift of $`v`$, with spectral measure $`\mu_v`$. By Schur complements,

```math
m_\gamma=\frac1{D_v-z-\sum_{\gamma':\,o(\gamma')=v,\ \gamma'\ne\bar\gamma}w_{\gamma'}^2m_{\gamma'}},\qquad G_v=\frac1{\zeta_v},\quad \zeta_v=D_v-z-\sum_{\gamma':\,o(\gamma')=v}w_{\gamma'}^2m_{\gamma'}, \qquad\qquad (1.1)
```

where $`o(\gamma')`$ is the origin of $`\gamma'`$. If a graph is not connected, $`\mathcal T`$ denotes the disjoint union of the universal covers of its components; everything in this section holds for such graphs too. Write the first system as $`m=F_{z,\theta}(m)`$, $`m\in ℂ^N`$, $`N=2|\mathcal E|`$. Let $`ℍ`$ be the open upper half-plane.

**Fact 1 (uniqueness).** For $`\operatorname{Im}z>0`$ the vector $`m(z)`$ is the only solution of $`m=F_{z,\theta}(m)`$ in $`ℍ^N`$.

*Proof.* If $`m\in ℍ^N`$, each denominator has imaginary part $`\le-\operatorname{Im}z`$, so $`|F(m)|\le1/\operatorname{Im}z`$. Hence denominators at the second step are bounded, and $`F\circ F`$ maps $`ℍ^N`$ into a compact subset of $`ℍ^N`$. By the Earle–Hamilton theorem (after the Cayley transform, which maps $`ℍ^N`$ to a polydisc) it has a unique fixed point. Every fixed point of $`F`$ is one of $`F\circ F`$, and $`m(z)`$ is a fixed point of $`F`$ in $`ℍ^N`$. $`\square`$

### 1.2 The counting function and a determinant formula

Let $`N(E)=\sum_{v\in V}\mu_v((-\infty,E])\in[0,n]`$; this is $`n`$ times the integrated density of states. The support of $`\sum_v\mu_v`$ is $`\sigma(\widetilde H)`$. Put

```math
\Lambda(z)=\sum_v\int\log(x-z)\,d\mu_v(x),\qquad \arg(x-z)\in(-\pi,0),\ \operatorname{Im}z>0 .
```

If $`E`$ is not an atom of $`\sum_v\mu_v`$, then $`\operatorname{Im}\Lambda(E+iy)\to-\pi N(E)`$ as $`y\downarrow0`$.

For an edge $`e`$ with orientations $`\gamma,\bar\gamma`$ put $`\kappa_e=1-w_e^2m_\gamma m_{\bar\gamma}`$. For $`\gamma=(u\to v)`$, (1.1) gives $`1/G_u=1/m_{\bar\gamma}-w_e^2m_\gamma`$, that is

```math
G_u=m_{\bar\gamma}/\kappa_e,\qquad G_v=m_\gamma/\kappa_e. \qquad\qquad (1.2)
```

**Fact 2.** For $`\operatorname{Im}z>0`$: $`\displaystyle e^{\Lambda(z)}=\prod_v\zeta_v\prod_e\kappa_e^{-1}`$, and

```math
\frac{\partial\Lambda}{\partial D_v}=G_v,\qquad \frac{\partial\Lambda}{\partial(w_e^2)}=-\frac{m_\gamma m_{\bar\gamma}}{\kappa_e}. \qquad\qquad (1.3)
```

*Proof.* Let $`\mathcal L(m,z,\theta)=\sum_v\log\zeta_v-\sum_e\log\kappa_e`$, with $`m`$ as independent variables. For $`\operatorname{Im}z>0`$ the functions $`m_\gamma`$ depend smoothly on $`z`$, $`D_v`$ and $`w_e^2`$, because $`\widetilde H`$ depends analytically on the coefficients and the signs of the $`w_e`$ can be gauged away. For $`\gamma=(u\to v)`$, by (1.2), $`\partial\mathcal L/\partial m_\gamma=-w_e^2G_u+w_e^2m_{\bar\gamma}/\kappa_e=0`$ at the solution. So only explicit derivatives count: $`\partial_z\mathcal L=-\sum_vG_v=\Lambda'(z)`$, $`\partial_{D_v}\mathcal L=G_v`$, and

```math
\partial_{w_e^2}\mathcal L=-m_\gamma G_u-m_{\bar\gamma}G_v+\frac{m_\gamma m_{\bar\gamma}}{\kappa_e}=-\frac{m_\gamma m_{\bar\gamma}}{\kappa_e}.
```

Thus $`e^{\Lambda}`$ and $`\prod\zeta_v\prod\kappa_e^{-1}`$ have the same logarithmic derivative in $`z`$, and both are $`(-z)^n(1+o(1))`$ at $`z=iy`$, $`y\to\infty`$. $`\square`$

**Fact 3 (gap labelling; Sunada, Avni–Breuer–Simon).** $`N(E)`$ is an integer in every gap.

*Proof.* Let $`I`$ be a component of $`ℝ\setminus\sigma(\widetilde H)`$. Deleting one edge of $`\mathcal T`$ is a finite rank perturbation, so the half-tree operators have only isolated eigenvalues in $`I`$. Hence all $`m_\gamma`$ and $`G_v`$ are meromorphic near $`I`$ and real on $`I`$, and so is $`\prod\zeta_v\prod\kappa_e^{-1}`$. On $`I`$ the boundary value of $`e^{\Lambda}`$ is finite and nonzero, since $`|e^\Lambda|=\exp\sum_v\int\log|x-E|d\mu_v`$. So it is real and nonzero, $`\operatorname{Im}\Lambda\in\pi ℤ`$ and $`N\in ℤ`$. $`\square`$

In a **bounded** gap there is spectrum on both sides, so $`0<N<n`$ and $`N\in\{1,\dots,n-1\}`$. Different gaps have different labels.

**Fact 4 (continuity and monotonicity).**

(a) If $`\theta_k\to\theta`$ in $`\overline\Theta`$, $`E_k\to E`$ and $`E`$ is not an atom of $`\sum_v\mu_v^\theta`$, then $`N_{\theta_k}(E_k)\to N_\theta(E)`$.

(b) $`N^\ast_\theta(E):=N_\theta(E)-\frac12\sum_v\mu_v(\{E\})`$ is nonincreasing in every $`D_v`$. It equals $`N_\theta(E)`$ when $`E`$ is not an atom.

(c) Let $`v\in V`$ and let $`N'`$ be the counting function of $`G-v`$ with the restricted coefficients. If $`E`$ is not an atom for $`G-v`$, then $`N(E)\to N'(E)`$ as $`D_v\to+\infty`$ and $`N(E)\to N'(E)+1`$ as $`D_v\to-\infty`$. The same holds for $`N^\ast(E)`$.

*Proof.* (a) $`\widetilde H_\theta`$ depends norm-continuously on $`\theta`$, so each $`\mu_v^{\theta_k}`$ converges weakly to $`\mu_v^\theta`$. (b) By (1.3), $`-\frac1\pi\operatorname{Im}\Lambda(E+iy)`$ is nonincreasing in $`D_v`$, and it tends to $`N^\ast_\theta(E)`$ as $`y\downarrow0`$. (c) Fix $`z`$ with $`\operatorname{Im}z>0`$. All $`w^2m`$ are bounded by $`w^2/\operatorname{Im}z`$, so the half-tree functions at $`v`$ and $`G_v`$ tend to $`0`$ as $`|D_v|\to\infty`$. The remaining functions satisfy the equations of $`G-v`$ up to an error tending to 0. Their denominators are bounded, with imaginary part $`\le-\operatorname{Im}z`$, so they stay in a compact subset of the upper half-plane. By compactness and Fact 1 they converge to those of $`G-v`$. Hence $`\mu_x\to\mu'_x`$ weakly for $`x\ne v`$, and $`\mu_v\to0`$ vaguely. For $`D_v\to+\infty`$ the operators are bounded below uniformly, so $`\mu_v((-\infty,E])\to0`$. For $`D_v\to-\infty`$ they are bounded above uniformly, so $`\mu_v((-\infty,E])\to1`$. $`\square`$

---

## 2. Proof of (A)

Let $`F=G-h`$ be a forest, with finite Jacobi matrix $`H_F`$. In this section weights may be any **nonzero real numbers**; formulas (1.1)–(1.3) contain only $`w^2`$, and the spectrum does not depend on the signs, since signs can be gauged away on a tree.

### 2.1 Structure of the cover

Each component $`T`$ of $`F`$ is a tree, so the preimage of $`T`$ in $`\mathcal T`$ is a disjoint union of isomorphic copies ("$`T`$-lifts"). For an edge $`\gamma`$ from $`h`$ to $`T`$ let $`v_\gamma\in T`$ be its end. Every lift of $`h`$ has exactly one edge of each type $`\gamma`$, and every $`T`$-lift has exactly one edge of each type $`\gamma`$ ending in $`T`$. $`T`$-lifts are joined only through lifts of $`h`$.

### 2.2 Generic coefficients

Fix an eigenvalue $`\lambda`$ of $`H_F`$, belonging to the tree $`T`$, with real unit eigenvector $`\varphi`$ on $`T`$. Let $`P`$ be the set of edges from $`h`$ to $`T`$, $`k=|P|\ge1`$, and $`P'`$ the set of the other edges at $`h`$. Put

```math
c_\gamma=w_\gamma\varphi(v_\gamma)\quad(\gamma\in P).
```

Consider these conditions on $`\theta`$:

- (g1) the $`n-1`$ eigenvalues of $`H_F`$ are distinct;
- (g2) for each tree $`T`$ of $`F`$, no eigenvector of $`H_T`$ vanishes at any vertex of $`T`$;
- (g3) for each $`\lambda`$: $`2\max_\gamma c_\gamma^2\ne\sum_{\gamma\in P}c_\gamma^2`$;
- (g4) for each $`\lambda`$ with $`2\max c_\gamma^2<\sum c_\gamma^2`$: $`D_h\ne t_c`$, where $`t_c`$ is the number defined in (2.7), which does not depend on $`D_h`$.

**These hold on a dense set.** (g1) and (g2) say that certain polynomials in the coefficients of $`F`$ do not vanish: the discriminant of $`\chi_{H_F}`$, and the resultants of $`\chi_T`$ and $`\chi_{T-x}`$ (recall $`\varphi(x)^2=\chi_{T-x}(\lambda)/\chi_T'(\lambda)`$). They are not the zero polynomials: for distinct $`D_x`$ and all weights of $`F`$ equal to a small $`\epsilon`$, the eigenvalues are distinct, and the eigenvector for the eigenvalue near $`D_y`$ has $`\varphi(x)=\epsilon^{d(x,y)}(\text{nonzero}+O(\epsilon))`$. Given the coefficients of $`F`$, a failure of (g3) means $`w_q^2\varphi(v_q)^2=\sum_{\gamma\ne q}w_\gamma^2\varphi(v_\gamma)^2`$ for some $`q`$, which is a nowhere dense closed condition on the weights at $`h`$ (impossible if $`k=1`$). Given everything except $`D_h`$, (g4) excludes finitely many values of $`D_h`$.

We prove: **if (g1)–(g4) hold and $`\lambda=\lambda_i`$ is the $`i`$-th eigenvalue of $`H_F`$, then there is a gap with label $`i`$ whose closure contains $`\lambda_i`$.** This gives $`n-1`$ gaps with labels $`1,\dots,n-1`$. Gaps are stable under small norm perturbations, so the set of $`\theta`$ with $`n-1`$ bounded gaps is open; it is dense by the above. Since $`n-1\ge1`$, $`G`$ is then not good, and (A) follows.

### 2.3 Case 1: $`2\max c_\gamma^2>\sum c_\gamma^2`$

**$`\lambda\notin\sigma(\widetilde H)`$ for every $`D_h\in ℝ`$.** Let $`Y=\ell^2(\text{lifts of }h)`$ and $`Z=\ell^2(T\text{-lifts})`$, embedded in $`\ell^2(\mathcal T)`$ by $`z\mapsto\sum z(\widetilde T)\varphi_{\widetilde T}`$. Let $`\mathcal Q=(Y\oplus Z)^\perp`$. On $`\mathcal Q`$ the operator $`\widetilde H-\lambda`$ is a direct sum of copies of finitely many finite matrices, invertible by (g1). It has no matrix elements between $`Z`$ and $`\mathcal Q`$, because $`\varphi`$ is an eigenvector. So $`\widetilde H-\lambda`$ is invertible iff its Schur complement on $`Y\oplus Z`$ is, and this has the form

```math
\begin{pmatrix}X&C\\C^*&0\end{pmatrix},\qquad C=\sum_{\gamma\in P}c_\gamma S_\gamma:\ Z\to Y,\qquad (S_\gamma z)(\tilde h)=z(\text{the }T\text{-lift joined to }\tilde h\text{ by type }\gamma),
```

with $`X`$ bounded. If $`C`$ is invertible, so is this matrix, with inverse $`\begin{pmatrix}0&C^{*-1}\\C^{-1}&-C^{-1}XC^{*-1}\end{pmatrix}`$.

Each $`S_\gamma`$ is unitary by 2.1. Let $`c_q^2`$ be the largest $`c_\gamma^2`$. Then $`C=c_qS_q(1+\mathcal V)`$ with $`\mathcal V=\sum_{\gamma\ne q}b_\gamma U_\gamma`$, $`b_\gamma=c_\gamma/c_q`$, $`U_\gamma=S_q^{-1}S_\gamma`$, and $`\rho:=\sum_{\gamma\neq q} b_\gamma^2<1`$. Here $`(U_\gamma z)(\widetilde T)=z(\pi_\gamma\widetilde T)`$, where $`\pi_\gamma\widetilde T`$ is reached from $`\widetilde T`$ by leaving through the edge of type $`q`$ and entering the next $`T`$-lift through type $`\gamma`$.

*The permutations $`\pi_\gamma`$, $`\gamma\in P\setminus\{q\}`$, generate a free group acting freely.* Encode $`\pi_\gamma`$ as (exit $`q`$, enter $`\gamma`$) and $`\pi_\gamma^{-1}`$ as (exit $`\gamma`$, enter $`q`$). In a reduced word the walk can backtrack at a $`T`$-lift only if a letter entering through $`q`$ is followed by one leaving through $`q`$, i.e. for $`\pi_\gamma^{-1}`$ followed by $`\pi_\delta`$ with $`\delta\ne\gamma`$. Cancelling this backtrack leaves the step (exit $`\gamma`$, enter $`\delta`$) through a single lift of $`h`$, which does not backtrack, nor does it with the neighbouring letters. So a nonempty reduced word gives a nonbacktracking path of positive length in a tree, and moves every $`T`$-lift.

Hence $`\mathcal V^m`$ acts, on each orbit, as convolution on a free group by a function supported on words of length $`m`$ with $`\ell^2`$-norm $`\rho^{m/2}`$: only the generators occur in $`\mathcal V`$, not their inverses, so different products of $`m`$ letters are different reduced words. By Haagerup's inequality (Invent. Math. 50, 1979, Lemma 1.4; stated there for two generators, the proof is the same for any number), $`\|\mathcal V^m\|\le(m+1)\rho^{m/2}`$. The spectral radius of $`\mathcal V`$ is at most $`\sqrt\rho<1`$, so $`C`$ is invertible.

**The label is $`i`$.** By Fact 3, $`N(\lambda;D_h)`$ is an integer for every $`D_h`$, and by Fact 4(a) it is continuous in $`D_h`$, so it is a constant $`\nu`$. Choose $`\epsilon'>0`$ so small that $`H_F`$ has no eigenvalue other than $`\lambda`$ in $`[\lambda-\epsilon',\lambda+\epsilon']`$. Then $`N(\lambda-\epsilon')\le\nu\le N(\lambda+\epsilon')`$. Letting $`D_h\to+\infty`$, Fact 4(c) gives $`i-1\le\nu\le i`$. Letting $`D_h\to-\infty`$ gives $`i\le\nu\le i+1`$. So $`\nu=i`$. $`\square`$

### 2.4 Case 2, first step: the system near $`\lambda`$

Now $`2\max c_\gamma^2<\sum c_\gamma^2`$. This forces $`k\ge3`$. We show:

> **Proposition 2.1.** If $`D_h>t_c`$, there is $`r>0`$ with $`(\lambda,\lambda+r)\cap\sigma(\widetilde H)=\emptyset`$, and $`r`$ can be chosen locally uniformly in $`D_h`$.

For $`\gamma\in P\cup P'`$ let $`A_\gamma`$ be the half-tree function at $`h`$ for the orientation of $`\gamma`$ towards $`h`$, and $`s_\gamma=w_\gamma^2m_\gamma`$ for the orientation away from $`h`$. Then

```math
A_\gamma=\frac{1}{D_h-z-\sum_{\gamma'\ne\gamma}s_{\gamma'}},\qquad s_\gamma=w_\gamma^2\Big[\Big(H_{T}-z-\sum_{\gamma'\in P\setminus\gamma}w_{\gamma'}^2A_{\gamma'}\mathsf E_{v_{\gamma'}}\Big)^{-1}\Big]_{v_\gamma v_\gamma}\quad(\gamma\in P), \qquad\qquad (2.1)
```

where $`\mathsf E_v`$ is the projection onto $`\delta_v`$; for $`\gamma\in P'`$ the same formula holds with the tree $`T'`$ containing $`v_\gamma`$ and the edges ending in $`T'`$. As in Fact 1, for $`\operatorname{Im}z>0`$ the system (2.1) has exactly one solution with all $`A_\gamma\in ℍ`$: if $`A\in ℍ^{P\cup P'}`$, the matrices in (2.1) have imaginary part $`\le-\operatorname{Im}z`$, so $`s_\gamma\in ℍ`$ and $`|s_\gamma|\le w_\gamma^2/\operatorname{Im}z`$, and the map $`A\mapsto A`$ sends $`ℍ^{P\cup P'}`$ into a compact subset of itself.

**Scaling.** Put $`z=\lambda+\eta^2`$ and $`A_\gamma=\eta a_\gamma`$. Let

```math
R=\sum_{\mu\ne\lambda}\frac{\varphi_\mu\varphi_\mu^{T}}{\mu-\lambda}\ (\text{over the other eigenvalues of }H_T),\qquad K_{\gamma\gamma'}=w_\gamma w_{\gamma'}R(v_\gamma,v_{\gamma'})\quad(\gamma,\gamma'\in P),
```

and for $`\gamma\in P`$

```math
\sigma_\gamma=\sum_{\gamma'\in P\setminus\gamma}c_{\gamma'}^2a_{\gamma'},\qquad k_\gamma=\sum_{\gamma'\in P\setminus\gamma}K_{\gamma\gamma'}c_{\gamma'}a_{\gamma'},\qquad q_\gamma=1+\sum_{\delta,\delta'\in P\setminus\gamma}c_\delta a_\delta K_{\delta\delta'}a_{\delta'}c_{\delta'} .
```

**Lemma 2.2.** Where $`\sigma_\gamma\ne0`$, $`\eta s_\gamma`$ is analytic in $`(a,\eta)`$ near $`\eta=0`$, and for $`\gamma\in P`$

```math
\eta s_\gamma=-\frac{c_\gamma^2}{\sigma_\gamma}+\eta\Big[K_{\gamma\gamma}-\frac{2c_\gamma k_\gamma}{\sigma_\gamma}+\frac{c_\gamma^2q_\gamma}{\sigma_\gamma^2}\Big]+O(\eta^2). \qquad\qquad (2.2)
```

For $`\gamma\in P'`$, $`s_\gamma`$ is analytic and $`s_\gamma=s^0_\gamma+O(\eta)`$ with $`s_\gamma^0=w_\gamma^2[(H_{T'}-\lambda)^{-1}]_{v_\gamma v_\gamma}\in ℝ`$.

*Proof.* The statement for $`P'`$ is clear, since $`\lambda\notin\sigma(H_{T'})`$. Let $`\gamma\in P`$, $`u=\sum_{\gamma'\in P\setminus\gamma}w_{\gamma'}^2a_{\gamma'}\mathsf E_{v_{\gamma'}}`$ and $`\mathcal M=H_T-\lambda-\eta^2-\eta u`$. Decompose along $`\varphi`$ and $`Q=1-\varphi\varphi^T`$. The block $`Q\mathcal MQ`$ is invertible on $`\operatorname{ran}Q`$ for small $`\eta`$, with inverse $`R(\eta)=R+O(\eta)`$. The Schur complement on $`\varphi`$ is

```math
\mathcal S=-\eta^2-\eta\langle\varphi,u\varphi\rangle-\eta^2\langle\varphi,uR(\eta)u\varphi\rangle=-\eta\big(\sigma_\gamma+\eta q_\gamma+O(\eta^2)\big),
```

because $`\langle\varphi,u\varphi\rangle=\sigma_\gamma`$ and $`1+\langle\varphi,uRu\varphi\rangle=q_\gamma`$. The block inverse formula gives $`\mathcal M^{-1}=R(\eta)+\mathcal S^{-1}\psi\psi^T`$ with $`\psi=\varphi+\eta R(\eta)u\varphi`$, and $`w_\gamma\psi(v_\gamma)=c_\gamma+\eta k_\gamma+O(\eta^2)`$. Hence

```math
\eta s_\gamma=\eta K_{\gamma\gamma}-\frac{(c_\gamma+\eta k_\gamma)^2}{\sigma_\gamma+\eta q_\gamma}+O(\eta^2),
```

and (2.2) follows by expanding. $`\square`$

Multiplying the first equation of (2.1) by $`\eta`$ gives, for $`\gamma\in P`$,

```math
f_\gamma(a)+\eta\,g_\gamma(a)+O(\eta^2)=0, \qquad\qquad (2.3)
```

```math
f_\gamma=\frac1{a_\gamma}-\sum_{\gamma'\in P\setminus\gamma}\frac{c_{\gamma'}^2}{\sigma_{\gamma'}},\qquad g_\gamma=\sum_{\gamma'\in P\setminus\gamma}\Big[K_{\gamma'\gamma'}-\frac{2c_{\gamma'}k_{\gamma'}}{\sigma_{\gamma'}}+\frac{c_{\gamma'}^2q_{\gamma'}}{\sigma_{\gamma'}^2}\Big]+\sum_{\gamma'\in P'}s^0_{\gamma'}-(D_h-\lambda).
```

For $`\gamma\in P'`$ it gives $`\dfrac1{a_\gamma}=\sum_{\gamma'\in P}\dfrac{c_{\gamma'}^2}{\sigma_{\gamma'}}+O(\eta)`$. By the implicit function theorem this determines $`a_\gamma`$ ($`\gamma\in P'`$) as an analytic function of $`(a_P,\eta)`$ whenever the right side is nonzero at $`\eta=0`$. These $`a_\gamma`$ enter (2.3) only in the $`O(\eta^2)`$ term. So (2.3) is a closed analytic system for $`a_P`$, with real coefficients.

### 2.5 The leading system $`f=0`$

**Lemma 2.3.** There is $`\alpha\in(0,\infty)^P`$ with $`f(\alpha)=0`$. For every such $`\alpha`$ and every $`\varkappa>0`$ also $`f(\varkappa\alpha)=0`$; $`\ker Df(\varkappa\alpha)=ℂ\alpha`$, and the range of $`Df(\varkappa\alpha)`$ is $`\{v:\sum_\gamma\ell_\gamma v_\gamma=0\}`$ with $`\ell_\gamma=c_\gamma^2\alpha_\gamma`$.

*Proof.* *Existence.* Look for $`M\ge4\max c^2`$ and $`y_\gamma>1`$ with

```math
c_\gamma^2y_\gamma^2-My_\gamma+M=0,\qquad\sum_\gamma c_\gamma^2y_\gamma=M. \qquad\qquad (2.4)
```

Given these, put $`\alpha=y`$ and $`\beta_\gamma=c_\gamma^2y_\gamma/M`$. Then $`\sum_\gamma\beta_\gamma=1`$ and $`\sum_\gamma c_\gamma^2\alpha_\gamma=M`$, and

```math
\alpha_\gamma(1-\beta_\gamma)=y_\gamma-\frac{c_\gamma^2y_\gamma^2}{M}=1,\qquad \beta_\gamma(M-c_\gamma^2\alpha_\gamma)=c_\gamma^2\Big(y_\gamma-\frac{c_\gamma^2y_\gamma^2}M\Big)=c_\gamma^2 .
```

The second identity says $`\beta_\gamma=c_\gamma^2/\sigma_\gamma(\alpha)`$, and the first then says $`f_\gamma(\alpha)=0`$.

The quadratic in (2.4) has the roots $`y=\frac{M}{2c^2}\big(1\mp\sqrt{1-4c^2/M}\big)`$, both $`>1`$ (its value at $`1`$ is $`c^2>0`$ and its vertex is at $`M/2c^2\ge2`$). The sum condition becomes

```math
\sum_\gamma\pm\sqrt{1-4c_\gamma^2/M}=k-2 . \qquad\qquad (2.5)
```

Let $`c_q^2`$ be the largest, $`M_0=4c_q^2`$ and $`S(M)=\sum_{\gamma\ne q}\sqrt{1-4c_\gamma^2/M}`$. If $`S(M_0)\le k-2`$, take all signs $`+`$: the left side of (2.5) goes from $`S(M_0)\le k-2`$ to $`k`$ as $`M\to\infty`$, so (2.5) has a solution. If $`S(M_0)>k-2`$, take the sign $`-`$ at $`q`$ only: the left side is $`S(M_0)>k-2`$ at $`M_0`$, and for $`M\to\infty`$ it is $`k-2-\frac2M\big(\sum_{\gamma\ne q}c_\gamma^2-c_q^2\big)+O(M^{-2})<k-2`$, by the assumption of case 2. So again there is a solution.

*Kernel and range.* $`f`$ is homogeneous of degree $`-1`$, so $`f(\varkappa\alpha)=0`$, $`Df(\varkappa\alpha)=\varkappa^{-2}Df(\alpha)`$ and $`Df(\alpha)\alpha=0`$. Further

```math
\frac{\partial f_\gamma}{\partial a_\delta}=\mathsf S_{\gamma\delta}\,c_\delta^2,\qquad \mathsf S_{\gamma\delta}=-\frac{\mathbf 1_{\gamma=\delta}}{c_\gamma^2\alpha_\gamma^2}+\sum_{\gamma'\notin\{\gamma,\delta\}}\frac{c_{\gamma'}^2}{\sigma_{\gamma'}^2}.
```

$`\mathsf S`$ is symmetric, its off-diagonal entries are positive because $`k\ge3`$, and $`\mathsf S\ell=0`$ with $`\ell=(c_\gamma^2\alpha_\gamma)>0`$. By Perron–Frobenius applied to $`\mathsf S+\text{const}\cdot1`$, the eigenvalue $`0`$ of $`\mathsf S`$ is simple. So $`\ker Df(\alpha)`$ is one-dimensional, and $`\ell^TDf(\alpha)=(\mathsf S\ell)^T\operatorname{diag}(c^2)=0`$ identifies the range. $`\square`$

Fix the solution found in the proof, with a fixed rule for choosing $`M`$ (say the smallest one for the sign pattern used). For it, with $`\beta_\gamma=c_\gamma^2/\sigma_\gamma(\alpha)`$,

```math
\sum_\gamma\beta_\gamma=1,\qquad\sum_\gamma c_\gamma^2\alpha_\gamma=M,\qquad \alpha_\gamma(1-\beta_\gamma)=1. \qquad\qquad (2.6)
```

### 2.6 The solvability condition

**Lemma 2.4.** $`\displaystyle\sum_{\gamma\in P}\ell_\gamma\,g_\gamma(\varkappa\alpha)=M\,(t_c-D_h)+\varkappa^{-2}`$ for all $`\varkappa>0`$, where

```math
t_c=\lambda+\sum_{\gamma\in P}K_{\gamma\gamma}+\sum_{\gamma\in P'}s^0_\gamma-\frac1M\sum_{\substack{\delta,\delta'\in P\\ \delta\ne\delta'}}K_{\delta\delta'}\,c_\delta c_{\delta'}\,\alpha_\delta\alpha_{\delta'} . \qquad\qquad (2.7)
```

*Proof.* All terms of $`g(\varkappa\alpha)`$ are homogeneous of degree $`0`$ in $`\varkappa`$ except the one coming from the summand $`1`$ of $`q_{\gamma'}`$, which has degree $`-2`$. We use $`\sum_\gamma\ell_\gamma\sum_{\gamma'\ne\gamma}X_{\gamma'}=\sum_{\gamma'}\sigma_{\gamma'}X_{\gamma'}`$, with $`\sigma=\sigma(\alpha)`$.

*Degree $`-2`$:* $`\sum_{\gamma'}\sigma_{\gamma'}c_{\gamma'}^2/\sigma_{\gamma'}^2=\sum\beta_{\gamma'}=1`$.

*Constants:* $`M\big(\sum_{P'}s^0_\gamma-(D_h-\lambda)\big)`$.

*Terms with $`K`$:* they are, with $`k_{\gamma'}`$ evaluated at $`\alpha`$,

```math
\sum_{\gamma'}\Big[\sigma_{\gamma'}K_{\gamma'\gamma'}-2c_{\gamma'}k_{\gamma'}+\beta_{\gamma'}\sum_{\delta,\delta'\ne\gamma'}c_\delta\alpha_\delta K_{\delta\delta'}\alpha_{\delta'}c_{\delta'}\Big].
```

The coefficient of $`K_{\delta\delta}`$ is $`\sigma_\delta+c_\delta^2\alpha_\delta^2(1-\beta_\delta)=\sigma_\delta+c_\delta^2\alpha_\delta=M`$, by (2.6). For an ordered pair $`\delta\ne\delta'`$ the symmetrized coefficient of $`K_{\delta\delta'}`$ is

```math
-c_\delta c_{\delta'}(\alpha_\delta+\alpha_{\delta'})+c_\delta c_{\delta'}\alpha_\delta\alpha_{\delta'}(1-\beta_\delta-\beta_{\delta'}).
```

By (2.6), $`\alpha_\delta\alpha_{\delta'}(1-\beta_\delta)=\alpha_{\delta'}`$ and $`\alpha_\delta\alpha_{\delta'}(1-\beta_{\delta'})=\alpha_\delta`$, so $`\alpha_\delta\alpha_{\delta'}(1-\beta_\delta-\beta_{\delta'})=\alpha_\delta+\alpha_{\delta'}-\alpha_\delta\alpha_{\delta'}`$, and the coefficient equals $`-c_\delta c_{\delta'}\alpha_\delta\alpha_{\delta'}`$. Adding up gives the claim. $`\square`$

Assume $`D_h>t_c`$ and put $`\varkappa_0=(M(D_h-t_c))^{-1/2}>0`$.

**Lemma 2.5.** For $`\eta`$ in a complex neighbourhood of $`0`$ the full scaled system has a solution $`a(\eta)`$, analytic in $`\eta`$, real for real $`\eta`$, with $`a_\gamma(0)=\varkappa_0\alpha_\gamma>0`$ for $`\gamma\in P`$ and $`a_\gamma(0)=\varkappa_0>0`$ for $`\gamma\in P'`$. The neighbourhood can be chosen locally uniformly in $`D_h`$.

*Proof (Lyapunov–Schmidt).* Write $`a_P=\varkappa\alpha+y`$ with $`y\perp\alpha`$. Let $`\Pi`$ be the projection onto $`\{v:\ell\cdot v=0\}`$ along $`\ell`$. By Lemma 2.3, $`\Pi Df(\varkappa_0\alpha)`$ is an isomorphism from $`\alpha^\perp`$ onto $`\operatorname{ran}\Pi`$. So the $`\Pi`$-part of (2.3) has a unique small analytic solution $`y=y(\varkappa,\eta)=O(\eta)`$ for $`\varkappa`$ near $`\varkappa_0`$. Insert it into the $`\ell`$-component. Since $`f(\varkappa\alpha)=0`$ and $`\ell^TDf(\varkappa\alpha)=0`$, we have $`\ell\cdot f(\varkappa\alpha+y)=O(|y|^2)=O(\eta^2)`$. The $`\ell`$-component is therefore, by Lemma 2.4,

```math
\eta\big[\varkappa^{-2}-M(D_h-t_c)+O(\eta)\big]=0 .
```

After division by $`\eta`$ the left side is analytic, vanishes at $`(\varkappa_0,0)`$ and has $`\varkappa`$-derivative $`-2\varkappa_0^{-3}\ne0`$ there. The implicit function theorem gives $`\varkappa(\eta)`$. For $`\gamma\in P'`$, $`1/a_\gamma(0)=\sum_{\gamma'} c_{\gamma'}^2/\sigma_{\gamma'}(\varkappa_0\alpha)=1/\varkappa_0`$. All equations have real coefficients, so $`a(\eta)`$ is real for real $`\eta`$. The number $`D_h`$ enters all equations analytically and can be carried as a parameter in both applications of the implicit function theorem. This gives the local uniformity, also for the $`O(\cdot)`$ terms below. $`\square`$

### 2.7 End of the proof of Proposition 2.1

*The solution is the physical one.* On the ray $`\eta=\sqrt s\,e^{i\pi/4}`$, $`s\downarrow0`$, we have $`z-\lambda=\eta^2=is`$, so $`\operatorname{Im}z>0`$, and $`\operatorname{Im}(\eta a_\gamma(\eta))=\sqrt{s/2}\,a_\gamma(0)+O(s)>0`$ for small $`s`$. Thus $`A=\eta a(\eta)`$ lies in $`ℍ^{P\cup P'}`$ and solves (2.1), so by uniqueness it is the vector of physical half-tree functions. Both sides are analytic in $`z`$ on the half-disc $`\{\operatorname{Im}z>0,\ |z-\lambda|<r\}`$ with $`\eta=\sqrt{z-\lambda}`$, $`\arg\eta\in(0,\pi/2)`$, for small $`r`$. By the identity theorem they agree on the whole half-disc.

*No spectrum in $`(\lambda,\lambda+r)`$.* All Green functions $`G_x(z)`$ are rational expressions, with real coefficients, in $`z`$ and the $`A_\gamma`$: $`G_h=(D_h-z-\sum_\gamma s_\gamma)^{-1}`$, and for $`x`$ in a tree $`T''`$ of $`F`$, $`G_x=[(H_{T''}-z-\sum_\gamma w_\gamma^2A_\gamma\mathsf E_{v_\gamma})^{-1}]_{xx}`$, the sum being over all edges from $`h`$ to $`T''`$. We claim that $`\eta\,G_x(\lambda+\eta^2)`$ is analytic in $`\eta`$ in a neighbourhood of $`0`$ that is locally uniform in $`D_h`$. All $`O(\cdot)`$ below are analytic and locally uniform in $`D_h`$.

- $`x=h`$: by (2.2), $`\eta\sum_{\gamma\in P}s_\gamma=-\varkappa_0^{-1}\sum_\gamma\beta_\gamma+O(\eta)=-\varkappa_0^{-1}+O(\eta)`$, so $`G_h=\eta\,\big(\varkappa_0^{-1}+O(\eta)\big)^{-1}`$.
- $`x\in T`$: the computation in the proof of Lemma 2.2, with all ports $`\gamma\in P`$ included in $`u`$, gives $`G_x=R(\eta)_{xx}-\dfrac{\psi(x)^2}{\eta\,(\varkappa_0M+O(\eta))}`$, because $`\sum_{\gamma\in P}c_\gamma^2a_\gamma(0)=\varkappa_0M>0`$.
- $`x`$ in another tree $`T'`$: $`G_x=[(H_{T'}-\lambda)^{-1}]_{xx}+O(\eta)`$, by (g1).

So, for a suitable $`r>0`$ that is locally uniform in $`D_h`$, $`G_x(\lambda+\eta^2)`$ has no pole with $`0<|\eta|^2<r`$, and it is real for real $`\eta`$. Hence $`G_x(E+i0)`$ is finite, continuous and real for $`E\in(\lambda,\lambda+r)`$, and by Stieltjes inversion $`\mu_x((\lambda,\lambda+r))=0`$. This holds for every vertex of $`\mathcal T`$, so the spectral projection of $`(\lambda,\lambda+r)`$ is $`0`$. $`\square`$

### 2.8 Labels, and the gap below $`\lambda`$

*Label for $`D_h>t_c`$.* Let $`\nu`$ be the integer value of $`N`$ on $`(\lambda,\lambda+r)`$. Since $`r`$ is locally uniform in $`D_h`$ and $`N`$ is continuous in $`D_h`$ at points outside the spectrum, $`\nu`$ is the same for all $`D_h>t_c`$. Let $`\epsilon'`$ be as in 2.3 and $`E\in(\lambda,\lambda+\epsilon')`$. Take $`E`$ also in $`(\lambda,\lambda+r)`$, so that $`E`$ is not an atom. By Fact 4(b),(c), $`\nu=N^\ast(E;D_h)\ge\lim_{D\to\infty}N^\ast(E;D)=i`$. Since $`\nu`$ does not depend on $`D_h`$, also $`\nu\le N(\lambda+\epsilon';D)`$ for every $`D>t_c`$, and the right side tends to $`i`$ as $`D\to\infty`$. So $`\nu\le i`$. Thus $`\nu=i`$.

*The case $`D_h<t_c`$.* Apply the result to $`-\widetilde H`$, which is the operator with coefficients $`(-D,-w)`$. Its forest matrix is $`-H_F`$, and $`-\lambda_i`$ is its $`(n-i)`$-th eigenvalue, with the same $`\varphi`$. Under $`(D,w)\to(-D,-w)`$: $`c_\gamma\to-c_\gamma`$, $`R\to-R`$, $`K\to-K`$, $`s^0\to-s^0`$, while $`c_\gamma^2`$, $`c_\delta c_{\delta'}`$, $`M`$ and $`\alpha`$ do not change. So $`t_c\to-t_c`$, and $`-D_h>-t_c`$ holds. We get a gap $`(-\lambda,-\lambda+r)`$ of $`-\widetilde H`$ with label $`n-i`$, that is, a gap $`(\lambda-r,\lambda)`$ of $`\widetilde H`$ with label $`n-(n-i)=i`$.

So in all cases a gap with label $`i`$ touches or contains $`\lambda_i`$. This proves (A). $`\blacksquare`$

### 2.9 Example: the counterexample to 16.4

Let $`G`$ have vertices $`h,a,b`$, two edges $`ha`$, two edges $`hb`$ and one edge $`ab`$. It is connected and nonbipartite, with degrees $`4,3,3`$, and $`G-h`$ is a single edge. By (A) it is not good.

With $`D=0`$, all weights $`1`$ except $`w_{ab}=\omega`$: the eigenvalues of $`H_F`$ are $`\pm\omega`$, all four $`c_\gamma^2=\frac12`$, $`M=\frac83`$, $`\alpha_\gamma=\frac43`$, and (2.7) gives $`t_c=\mp\big(\tfrac{4}{3\omega}-\omega\big)`$ at $`\lambda=\pm\omega`$. For $`\omega=1`$ these are $`\mp\frac13`$, so with $`D_h=0`$ there are gaps just below $`-1`$ and just above $`1`$; they are $`(-E_\ast,-1)`$ and $`(1,E_\ast)`$ with $`E_\ast=1.0111936\ldots`$, a zero of the discriminant of the cubic equation for the symmetric half-tree functions. For $`\omega^2=\frac43`$ both critical values are $`0`$. This agrees with a direct computation: for symmetric half-tree functions the equations at $`E=-\omega`$ reduce to $`A\,(2\omega A+4-3\omega^2)=0`$, whose roots merge exactly at $`\omega^2=\frac43`$.

---

## 3. Proof of (B)

### 3.1 Conducting energies and certificates

In this section $`G`$ need not be connected and weights may be zero.

**Definition.** Let $`\theta\in\overline\Theta`$, $`E\in ℝ`$. $`E`$ is **conducting** for $`\theta`$ if

1. $`m(z)`$ has a finite limit $`m^0`$ as $`z\to E`$, $`\operatorname{Im}z>0`$;
2. $`1-DF_{E,\theta}(m^0)`$ is invertible;
3. $`\zeta_v(m^0)\ne0`$ and $`\operatorname{Im}G_v(E)>0`$ for every $`v\in V`$.

$`\theta`$ is a **certificate** for $`G`$ if for every $`j\in\{1,\dots,n-1\}`$ there is a conducting energy $`E_j`$ with $`N(E_j)=j`$.

**Lemma 3.1.**

(a) *(Stability)* If $`E_0`$ is conducting for $`\theta_0`$, there are $`r>0`$ and a neighbourhood $`U`$ of $`\theta_0`$ in $`\overline\Theta`$ such that every $`E\in(E_0-r,E_0+r)`$ is conducting for every $`\theta\in U`$, and $`m`$ is continuous in $`(E,\theta)`$ there.

(b) *(Recognition)* Let $`E`$ be real, let $`m^0\in ℍ^N`$ solve $`m^0=F_{E,\theta}(m^0)`$ with $`1-DF_{E,\theta}(m^0)`$ invertible, and let every vertex have an edge of positive weight. Then $`E`$ is conducting, with limit $`m^0`$.

(c) If $`\theta`$ is a certificate for $`G`$, it is also one for $`G`$ with additional edges of weight $`0`$ between its vertices.

*Proof.* (a) By the holomorphic implicit function theorem there is a unique solution $`M(z,\theta)`$ near $`m^0`$ for $`(z,\theta)`$ near $`(E_0,\theta_0)`$, analytic in $`z`$ and continuous in $`\theta`$. Choose $`z_*`$ with $`\operatorname{Im}z_*>0`$ close to $`E_0`$. The physical $`m(z;\theta)`$ is close to $`m^0`$ for $`(z,\theta)`$ near $`(z_*,\theta_0)`$, so it equals $`M(z,\theta)`$ there, and by the identity theorem on the whole half-disc. Hence $`M(E,\theta)`$ is the limit required in 1; conditions 2 and 3 are open. (b) The solution $`M(z)`$ near $`m^0`$ stays in $`ℍ^N`$ for $`z`$ near $`E`$, so for $`\operatorname{Im}z>0`$ it is the physical one by Fact 1. Moreover $`\operatorname{Im}\zeta_v=-\sum w^2\operatorname{Im}m<0`$. (c) For a new oriented edge $`u\to u'`$, $`m_{u\to u'}=G_{u'}`$, which has a finite limit by 3. The new variables do not influence the old ones, and $`1-DF`$ is block triangular with an identity block. $`\square`$

**Lemma 3.2.** The set of certificates is open in $`\overline\Theta`$. If a connected $`G`$ has a certificate, then $`G`$ is good.

*Proof.* Let $`\theta_0`$ be a certificate. By Lemma 3.1(a) take $`r`$ and $`U`$ that work for all $`E_j`$ simultaneously. For $`\theta\in U`$ and $`|E-E_j|<r`$ the density of $`\sum_v\mu_v`$ is $`\frac1\pi\sum_v\operatorname{Im}G_v(E)>0`$. So $`N_{\theta_0}(E_j-\frac r2)<j<N_{\theta_0}(E_j+\frac r2)`$, and by Fact 4(a) the same holds for $`\theta`$ in a smaller neighbourhood $`U'`$. By continuity $`N_\theta=j`$ at a conducting energy in $`(E_j-\frac r2,E_j+\frac r2)`$. Thus every $`\theta\in U'`$ is a certificate. If $`\theta\in U'\cap\Theta`$, a bounded gap would have a label $`j\in\{1,\dots,n-1\}`$ and, $`N_\theta`$ being monotone, would lie in $`(E_j-\frac r2,E_j+\frac r2)`$, where the density is positive. This is impossible, so $`\sigma(\widetilde H_\theta)`$ is an interval on the set $`U'\cap\Theta`$. We may take $`U'`$ open in $`\overline\Theta`$, and then $`U'\cap\Theta`$ is open and nonempty. $`\square`$

### 3.2 Adding vertices

**Lemma 3.3.** Let $`H`$ be a multigraph with $`n'\ge2`$ vertices that has a certificate $`\theta_0`$. Let $`G`$ arise from $`H`$ by adding a vertex $`v`$ and $`d\ge1`$ edges $`e_1,\dots,e_d`$ from $`v`$ to vertices $`u_1,\dots,u_d`$ of $`H`$ (repetitions allowed). Then $`G`$ has a certificate.

*Proof.* Keep $`\theta_0`$ on $`H`$, give all $`e_i`$ the weight $`\epsilon>0`$ and $`v`$ the potential $`D_v`$.

**Step 1 (a uniform description).** Fix $`i`$ and the conducting energy $`E_i`$ of $`H`$. Let $`n_l`$ be the half-tree function for $`v\to u_l`$ and $`\tau_l=\epsilon^2m_{u_l\to v}`$. With $`q=\epsilon^2/(D_v-z)`$,

```math
\tau_l=\frac{\epsilon^2}{D_v-z-\epsilon^2\sum_{l'\ne l}n_{l'}}=\frac{q}{1-q\sum_{l'\ne l}n_{l'}} . \qquad\qquad (3.1)
```

So the system for (half-tree functions inside $`H`$, $`n`$, $`\tau`$) depends on $`\epsilon,D_v`$ only through $`q`$, and is analytic in $`(z,q)`$ near $`(E_i,0)`$. At $`q=0`$ it is solved by $`\tau=0`$, $`n_l=G^H_{u_l}(E_i)`$ and the functions of $`H`$, with invertible Jacobian (as in Lemma 3.1(c)). So there are $`r,q_0>0`$ and an analytic solution $`\mathcal M(z,q)`$ for $`|z-E_i|<r`$, $`|q|<q_0`$. After shrinking, for real $`(z,q)`$ the values $`\operatorname{Im}n_l`$ and $`\operatorname{Im}G_u`$ ($`u\in V(H)`$) are positive and bounded below, $`|1-q\sum_ln_l|\ge\frac12`$, $`1-q\sum_{l'\ne l}n_{l'}\ne0`$, and the Jacobian of the system stays invertible.

*Claim.* There is $`\epsilon_1>0`$ such that for $`0<\epsilon<\epsilon_1`$, all $`D_v\in ℝ`$ and all real $`E`$ with $`|E-E_i|<r`$ and $`|\epsilon^2/(D_v-E)|<q_0`$, the energy $`E`$ is conducting for $`G`$, with half-tree functions given by $`\mathcal M(E,\epsilon^2/(D_v-E))`$.

Fix $`z_*=E_i+iy_*`$ with $`0<y_*<r`$ so small that the functions of $`H`$ at $`z_*`$ lie in the uniqueness neighbourhood of the implicit function theorem. Since $`|m_{u_l\to v}(z_*)|\le1/y_*`$, we have $`\tau_l(z_*)=O(\epsilon^2)`$ uniformly in $`D_v`$. So the denominators of the other physical functions of $`G`$ at $`z_*`$ are bounded uniformly in $`D_v`$, with imaginary part $`\le-y_*`$, and these functions stay in a fixed compact subset of the upper half-plane. By compactness and Fact 1 they converge to those of $`H`$ as $`\epsilon\to0`$, uniformly in $`D_v`$. So for small $`\epsilon`$ and every $`D_v`$ the physical solution at $`z_*`$ lies in the open uniqueness neighbourhood, and by continuity it stays there for $`z`$ in a small disc around $`z_*`$. In this disc it equals $`\mathcal M(z,\epsilon^2/(D_v-z))`$. The set $`\{\operatorname{Im}z>0,\ |z-E_i|<r,\ |\epsilon^2/(D_v-z)|<q_0\}`$ is a half-disc minus a half-disc, both centred on the real line, hence connected (it is an intersection of two half-planes of the hyperbolic plane $`ℍ`$, so it is geodesically convex), and it contains $`z_*`$ if $`\epsilon^2<q_0y_*`$, because $`|D_v-z_*|\ge y_*`$. By the identity theorem the physical solution is $`\mathcal M(z,\epsilon^2/(D_v-z))`$ on it, and this extends to the real points in the claim. The Jacobian is invertible (passing from $`m_{u_l\to v}`$ to $`\tau_l`$ is a linear rescaling), and $`\operatorname{Im}G_v>0`$ since $`G_v=(D_v-E-\epsilon^2\sum_ln_l)^{-1}`$.

**Step 2 (counting).** Let $`N_H,N_G`$ be the counting functions, $`S=\sum_ln_l`$, and for real $`E`$ near $`E_i`$

```math
T_\pm(E,Q)=\frac1\pi\int_0^Q\frac{\operatorname{Im}S(E,\mp Q')}{|1\pm Q'S(E,\mp Q')|^2}\,dQ'\qquad(0\le Q<q_0).
```

These are continuous, $`T_\pm(E,0)=0`$ and $`T_\pm(E,Q)>0`$ for $`Q>0`$. Then

```math
N_G(E)=N_H(E)+1-T_+\Big(E,\frac{\epsilon^2}{E-D_v}\Big)\ (D_v<E),\qquad N_G(E)=N_H(E)+T_-\Big(E,\frac{\epsilon^2}{D_v-E}\Big)\ (D_v>E), \qquad\qquad (3.2)
```

as long as the arguments are $`<q_0`$. Indeed, fix $`E`$ and vary $`D_v`$ from $`-\infty`$. By Fact 4(c), $`N_G\to N_H(E)+1`$ as $`D_v\to-\infty`$; by (1.3), $`\partial N_G/\partial D_v=-\frac1\pi\operatorname{Im}G_v`$. (Integrate (1.3) at $`E+iy`$ over a compact interval of values $`D'`$, let $`y\downarrow0`$, where $`G_v(E+iy;D')`$ converges uniformly by step 1, and then let the lower end tend to $`-\infty`$.) With $`D'=E-\epsilon^2/Q'`$ we have $`G_v=-\frac{Q'}{\epsilon^2}\frac1{1+Q'S}`$, so $`\operatorname{Im}G_v=\frac{Q'^2}{\epsilon^2}\frac{\operatorname{Im}S}{|1+Q'S|^2}`$, and $`dD'=\epsilon^2dQ'/Q'^2`$. This gives the first formula. The second follows in the same way from $`D_v\to+\infty`$.

**Step 3 (choice of parameters).** Fix one $`j\in\{1,\dots,n'-1\}`$, with $`r,q_0`$ from step 1 for $`E_j`$. $`N_H`$ is strictly increasing near $`E_j`$ and $`N_H(E_j)=j`$. Let $`t_0=\min_{|E-E_j|\le r/2}T_+(E,\frac{q_0}2)>0`$. Choose $`\delta\in(0,\frac r8)`$ with $`N_H(E_j+2\delta)<j+t_0`$ and, if $`j+1\le n'-1`$, $`E_j+\delta<E_{j+1}`$. Put $`D_v=E_j+\delta`$ and let $`\epsilon\to0`$; from now on $`\epsilon`$ is smaller than the numbers $`\epsilon_1`$ of step 1 for all $`E_1,\dots,E_{n'-1}`$.

- *Labels from old energies.* For each $`i`$, near $`E_i`$ the arguments in (3.2) tend to $`0`$ uniformly, because $`D_v\ne E_i`$. So $`N_G\to N_H`$ for $`i\le j`$ and $`N_G\to N_H+1`$ for $`i>j`$, uniformly near $`E_i`$. For small $`\epsilon`$ the labels $`1,\dots,j`$ and $`j+2,\dots,n'`$ are attained at conducting energies.
- *Label $`j+1`$.* At $`E_a=D_v+2\epsilon^2/q_0`$, which is $`<E_j+2\delta`$ for small $`\epsilon`$, (3.2) gives $`N_G(E_a)=N_H(E_a)+1-T_+(E_a,\frac{q_0}2)<(j+t_0)+1-t_0=j+1`$. At $`E_b=E_j+3\delta`$, $`N_G(E_b)\to N_H(E_b)+1>j+1`$. All energies in $`[E_a,E_b]`$ are conducting for $`G`$ by the claim, so $`N_G`$ is continuous there and takes the value $`j+1`$ at a conducting energy.

So all labels $`1,\dots,n'`$ of $`G`$ are attained at conducting energies. $`\square`$

**Corollary 3.4.** If a connected multigraph $`G`$ contains, as a subgraph (not necessarily induced, spanning or connected), a multigraph $`H`$ with $`\ge2`$ vertices that has a certificate, then $`G`$ is good.

*Proof.* Order $`V(G)\setminus V(H)`$ so that each vertex is adjacent to $`V(H)`$ or to an earlier vertex; this is possible as $`G`$ is connected. Add the vertices one at a time, each with all its edges to the vertices already present, by Lemma 3.3. Add the remaining edges of $`G`$, which join vertices of $`H`$, with weight $`0`$ by Lemma 3.1(c). Now apply Lemma 3.2. $`\square`$

### 3.3 Two disjoint cycles

**Lemma 3.5.** The disjoint union of two cycles (of lengths $`\ell_1,\ell_2\ge2`$; length 2 is a double edge) has a certificate.

*Proof.* On one cycle of length $`\ell`$ with weights $`1`$ and constant potential $`s`$, write $`E-s=-2\cos\vartheta`$, $`\vartheta\in(0,\pi)`$. Then $`m_\gamma=e^{i\vartheta}`$ solves the equations, $`G_v=i/(2\sin\vartheta)`$, $`N=\ell\vartheta/\pi`$, and $`DF`$ is $`e^{2i\vartheta}`$ times the permutation matrix of two $`\ell`$-cycles. So $`1-DF`$ is invertible iff $`\ell\vartheta/\pi\notin ℤ`$, and then $`E`$ is conducting by Lemma 3.1(b).

Give the first cycle potential $`0`$ and the second a small $`s>0`$. On the common band $`(-2+s,2)`$ the total count is $`N=\ell_1\vartheta_1/\pi+\ell_2\vartheta_2/\pi`$. At $`E\le-2+s`$ it is $`\le\ell_1\vartheta_1(-2+s)/\pi<1`$, and at $`E\ge2`$ it is $`>\ell_1+\ell_2-1`$, if $`s`$ is small. So each label is attained in the common band. It remains to avoid that $`\ell_1\vartheta_1/\pi=p`$ and $`\ell_2\vartheta_2/\pi=p'`$ are both integers at such an energy (if the sum is an integer, both are integers or neither is). This would mean $`s=2\cos(\pi p'/\ell_2)-2\cos(\pi p/\ell_1)`$, which holds for finitely many $`s`$ only. Choose $`s`$ outside this set. $`\square`$

### 3.4 A cycle with chords

Let $`\ell\ge3`$, let $`C`$ be the cycle on $`ℤ/\ell`$ with edges $`\{x,x+1\}`$, and let $`\mathcal C\neq\emptyset`$ be a finite set of additional edges ("chords") $`e=\{a_e,b_e\}`$, $`a_e\ne b_e`$; chords may be parallel to each other or to edges of $`C`$.

> **Proposition 3.6.** Suppose that for every $`j\in\{1,\dots,\ell-1\}`$

> ```math
> (*)\qquad\text{for every residue }\rho\bmod\ell\text{ there is a chord }e\text{ with }ja_e\not\equiv\rho\text{ and }jb_e\not\equiv\rho\pmod\ell .
> ```

> Then $`C\cup\mathcal C`$ has a certificate: $`D=0`$, weight $`1`$ on $`C`$, and $`w_e^2=c`$ on all chords, with $`c>0`$ small.

Fix $`j`$, put $`\vartheta=\pi j/\ell\in(0,\pi)`$, $`E_j=-2\cos\vartheta`$ and $`E=E_j+c\,\xi`$ with $`\xi`$ real or complex, near $`0`$.

**Step 1: equations.** Let $`R_x`$ be the half-tree function at $`x`$ entered from $`x-1`$ along $`C`$, $`L_x`$ the one at $`x`$ entered from $`x+1`$ along $`C`$, and for a chord $`e\ni x`$ let $`Q_{x,e}`$ be the one at the other end $`e(x)`$ entered from $`x`$ along $`e`$. Put $`V_x=\sum_{e\ni x}Q_{x,e}`$. Then

```math
\frac1{R_x}=-E-R_{x+1}-cV_x,\quad \frac1{L_x}=-E-L_{x-1}-cV_x,\quad \frac1{Q_{x,e}}=-E-R_{y+1}-L_{y-1}-c(V_y-Q_{y,e}),\ \ y=e(x). \qquad\qquad (3.3)
```

**Step 2: solutions at $`c=0`$.** For $`\zeta,\zeta'`$ in the open unit disc $`𝔻`$ put

```math
f_x=e^{i\vartheta x}+\zeta e^{-i\vartheta x},\qquad f'_x=e^{-i\vartheta x}+\zeta'e^{i\vartheta x}.
```

Both satisfy $`f_{x+1}+f_{x-1}=2\cos\vartheta\,f_x`$, and $`f_{x+\ell}=(-1)^jf_x`$, likewise for $`f'`$. So

```math
R_x=\frac{f_x}{f_{x-1}},\qquad L_x=\frac{f'_x}{f'_{x+1}} \qquad\qquad (3.4)
```

are $`\ell`$-periodic and solve the first two equations at $`c=0`$: $`1/R_x=f_{x-1}/f_x=2\cos\vartheta-R_{x+1}`$, and similarly for $`L`$. From $`\operatorname{Im}(f_x\overline{f_{x-1}})=\sin\vartheta\,(1-|\zeta|^2)`$ we get $`R_x\in ℍ`$, and likewise $`L_x\in ℍ`$. The third equation at $`c=0`$ gives $`Q_{x,e}=g_{e(x)}`$ with

```math
g_y=\frac1{2\cos\vartheta-R_{y+1}-L_{y-1}}=\frac{f_yf'_y}{f_{y-1}f'_y-f_yf'_{y-1}}=\frac{i\,\tau\,f_yf'_y}{1-\zeta\zeta'},\qquad\tau=\frac1{2\sin\vartheta}>0, \qquad\qquad (3.5)
```

because a direct expansion gives $`f_yf'_{y-1}-f_{y-1}f'_y=2i\sin\vartheta\,(1-\zeta\zeta')`$.

**Step 3: reduction.** Use as unknowns $`u=R_0`$, $`u'=L_0`$ and the $`Q`$'s. Starting from $`R_\ell:=u`$, compute $`R_{\ell-1},\dots,R_1`$ and then $`\widehat R_0`$ successively from the first equation in (3.3), with $`V_x`$ expressed by the $`Q`$'s. Do the same for $`L`$, starting from $`L_{-\ell}:=u'`$ (indices mod $`\ell`$) and ending with $`\widehat L_0`$. Then (3.3) is equivalent to $`\widehat R_0=u`$, $`\widehat L_0=u'`$ and the equations for $`Q`$. At $`c=0`$ the first two hold identically near our points, by step 2: $`\zeta\mapsto u=(1+\zeta)/(e^{-i\vartheta}+\zeta e^{i\vartheta})`$ is a Möbius map, with determinant $`-2i\sin\vartheta\ne0`$, and similarly for $`u'`$. So for $`c\ne0`$ the system is equivalent to

```math
\Xi(u,u',Q;c,\xi):=\Big(\frac{\widehat R_0-u}c,\ \frac{\widehat L_0-u'}c,\ \text{equations for }Q\Big)=0, \qquad\qquad (3.6)
```

and $`\Xi`$ is analytic also at $`c=0`$.

*First order term.* Put $`W_x=\xi+V_x`$. Differentiating $`1/R_x=-E_j-R_{x+1}-cW_x`$ in $`c`$ gives $`\dot R_x=R_x^2(\dot R_{x+1}+W_x)`$ with $`\dot R_\ell=0`$. Hence

```math
\frac{\partial\widehat R_0}{\partial c}\Big|_{c=0}=\sum_{x=0}^{\ell-1}\Big(\prod_{i=0}^{x}R_i^2\Big)W_x=\frac1{f_{-1}^2}\sum_{x=0}^{\ell-1}f_x^2\,W_x ,
```

since $`\prod_{i=0}^xR_i=f_x/f_{-1}`$. Likewise $`\partial_c\widehat L_0|_{c=0}=f_1'^{-2}\sum_xf_x'^2W_x`$. So at $`c=0`$, after inserting $`Q_{x,e}=g_{e(x)}`$, the first two components of (3.6) vanish iff

```math
\sum_xf_x^2\,W_x=0,\qquad\sum_xf_x'^2\,W_x=0,\qquad W_x=\xi+\sum_{e\ni x}g_{e(x)} . \qquad\qquad (3.7)
```

*These are the equations of a critical point.* Regard $`g_x`$ from (3.5) as a function of $`(\zeta,\zeta')\in 𝔻^2`$ and put

```math
\mathcal W(\zeta,\zeta')=\xi\sum_xg_x+\sum_{e\in\mathcal C}g_{a_e}g_{b_e}.
```

We compute

```math
\frac{\partial g_x}{\partial\zeta'}=i\tau f_x\,\frac{e^{i\vartheta x}(1-\zeta\zeta')+\zeta(e^{-i\vartheta x}+\zeta'e^{i\vartheta x})}{(1-\zeta\zeta')^2}=\frac{i\tau f_x^2}{(1-\zeta\zeta')^2},\qquad \frac{\partial g_x}{\partial\zeta}=\frac{i\tau f_x'^2}{(1-\zeta\zeta')^2}.
```

Therefore $`\partial_{\zeta'}\mathcal W=\frac{i\tau}{(1-\zeta\zeta')^2}\sum_xf_x^2W_x`$ and $`\partial_\zeta\mathcal W=\frac{i\tau}{(1-\zeta\zeta')^2}\sum_xf_x'^2W_x`$. So (3.7) $`\iff d\mathcal W=0`$. At $`c=0`$ the equations for $`Q`$ have invertible $`Q`$-derivative (the diagonal matrix $`-Q^{-2}`$). Eliminating $`Q=Q(u,u')`$ (Schur complement), the Jacobian of $`\Xi`$ at such a point is invertible iff the Jacobian of the two functions in (3.7) with respect to $`(\zeta,\zeta')`$ is. These functions are $`\partial_{\zeta'}\mathcal W`$ and $`\partial_\zeta\mathcal W`$ times nonvanishing factors, and at a zero the derivatives of the factors do not contribute. So the Jacobian of $`\Xi`$ is invertible iff the critical point of $`\mathcal W`$ is nondegenerate.

**Step 4: a nondegenerate critical point at $`\xi=0`$.** On $`\{\zeta'=\bar\zeta\}`$ we have $`f'_x=\overline{f_x}`$ and $`g_x=i\tau h_x`$ with

```math
h_x(\zeta)=\frac{|f_x|^2}{1-|\zeta|^2}=\frac{|\omega_x-\zeta|^2}{1-|\zeta|^2}>0,\qquad\omega_x=-e^{2\pi ijx/\ell}\in\partial 𝔻 .
```

So for $`\xi=0`$, $`\mathcal W(\zeta,\bar\zeta)=-\tau^2\,\Phi(\zeta)`$ with $`\Phi=\sum_eh_{a_e}h_{b_e}`$ on $`𝔻`$. The partial derivatives of $`\mathcal W`$ at $`(\zeta,\bar\zeta)`$ are the Wirtinger derivatives of $`-\tau^2\Phi`$. So a nondegenerate critical point $`\zeta_0`$ of the real function $`\Phi`$ gives a nondegenerate critical point $`(\zeta_0,\bar\zeta_0)`$ of $`\mathcal W`$.

*$`\Phi`$ has a minimum in $`𝔻`$.* Let $`\omega\in\partial 𝔻`$. Since $`\omega_x=\omega_{x'}`$ iff $`jx\equiv jx'`$, condition $`(*)`$ gives a chord with $`\omega_{a_e}\ne\omega\ne\omega_{b_e}`$ (if $`\omega`$ is none of the $`\omega_x`$, any chord will do). Near $`\omega`$ both factors are $`\ge\text{const}/(1-|\zeta|^2)`$, so $`\Phi\to\infty`$ as $`\zeta\to\omega`$. By compactness $`\Phi\to\infty`$ at $`\partial 𝔻`$, and $`\Phi`$ attains its minimum at some $`\zeta_0\in 𝔻`$.

*The minimum is nondegenerate.* Let $`\zeta(t)`$ be a unit speed geodesic of the hyperbolic plane $`𝔻`$, with end points $`\omega_\pm\in\partial 𝔻`$ for $`t\to\pm\infty`$. Then

```math
h_x(\zeta(t))=p_xe^{t}+q_xe^{-t},\qquad p_x,q_x\ge0,\qquad p_x=0\iff\omega_x=\omega_+,\qquad q_x=0\iff\omega_x=\omega_- .
```

Indeed, for a disc automorphism $`\phi`$ the function $`|\omega-\phi(\zeta)|^2/(1-|\phi(\zeta)|^2)`$ is a positive constant times $`|\phi^{-1}(\omega)-\zeta|^2/(1-|\zeta|^2)`$ (reciprocal Poisson kernel), so we may take $`\zeta(t)=\tanh(t/2)`$, $`\omega_\pm=\pm1`$. Then $`\frac{|\omega-\zeta(t)|^2}{1-\zeta(t)^2}=\cosh t-\operatorname{Re}\omega\,\sinh t`$. Consequently

```math
\frac{d^2}{dt^2}\Phi(\zeta(t))=4\sum_e\big(p_{a_e}p_{b_e}e^{2t}+q_{a_e}q_{b_e}e^{-2t}\big)\ge0 .
```

If this vanished, every chord would have an end $`x`$ with $`\omega_x=\omega_+`$, contradicting $`(*)`$ (if no $`\omega_x`$ equals $`\omega_+`$, all $`p_x>0`$ and the sum is positive anyway). So the second derivative of $`\Phi`$ along every geodesic through $`\zeta_0`$ is positive. As $`d\Phi(\zeta_0)=0`$, it equals the Hessian of $`\Phi`$ at $`\zeta_0`$ evaluated on the tangent vector of the geodesic. So the Hessian is positive definite.

**Step 5: conducting energies.** By step 4 and the implicit function theorem, (3.6) has a solution depending analytically on $`(c,\xi)`$ near $`(0,0)`$. At $`c=0`$, $`\xi=0`$ its components $`R_x,L_x`$ and $`Q_{x,e}=i\tau h_{e(x)}`$ lie in $`ℍ`$, so they do for small $`(c,\xi)`$. For $`c>0`$ and real $`\xi`$ this is a solution of $`m=F_{E,\theta}(m)`$ in $`ℍ^N`$. Its Jacobian is invertible: (3.3) has the form $`1/m_\gamma-(\text{denominator})_\gamma=0`$, with Jacobian $`-\operatorname{diag}(m_\gamma^{-2})(1-DF)`$, and eliminating $`R_{\ell-1},\dots,R_1`$ and the corresponding $`L`$'s (one equation for one variable at a time, with nonzero pivots) leaves the system $`\big(\frac{c}{u\widehat R_0}\Xi_1,\frac{c}{u'\widehat L_0}\Xi_2,\Xi_3\big)`$, because $`\frac1u-\frac1{\widehat R_0}=\frac{\widehat R_0-u}{u\widehat R_0}`$. At a solution $`\widehat R_0=u`$ and $`\widehat L_0=u'`$, so its Jacobian determinant is $`\frac{c^2}{u^2u'^2}\det D\Xi\ne0`$. By Lemma 3.1(b), there are $`c_0,\xi_0>0`$ such that **$`E_j+c\xi`$ is conducting for $`0<c<c_0`$, $`|\xi|\le\xi_0`$.** Moreover, the density $`\frac1\pi\sum_x\operatorname{Im}G_x`$ at these energies is at least some $`\varrho_0>0`$, uniformly, because at $`c=0`$ we have $`G_x=g_x`$, and $`g_x=i\tau h_x`$ at $`\xi=0`$.

**Step 6: the label.** Let $`N(E;c)`$ be the counting function. At $`c=0`$ it is $`\ell\vartheta(E)/\pi`$ with $`E=-2\cos\vartheta(E)`$, so $`N(E_j;0)=j`$, and by Fact 4(a) $`N(E_j;c)\to j`$ as $`c\to0`$. For $`0<c<c_0`$, by (1.3),

```math
\frac{\partial}{\partial c}N(E_j;c)=\frac1\pi\sum_{e\in\mathcal C}\operatorname{Im}\frac{Q_{a_e,e}\,Q_{b_e,e}}{1-c\,Q_{a_e,e}Q_{b_e,e}}\ \xrightarrow[c\to0]{}\ \frac1\pi\sum_e\operatorname{Im}(g_{b_e}g_{a_e})=\frac1\pi\sum_e\operatorname{Im}(-\tau^2h_{a_e}h_{b_e})=0 .
```

Here (1.3) may be used at the real energy $`E_j`$: at $`E_j+iy=E_j+c\cdot(iy/c)`$ the physical solution is the solution of step 5 with $`\xi=iy/c`$, which converges uniformly for $`c`$ in compact subsets of $`(0,c_0)`$ as $`y\downarrow0`$. The function $`N(E_j;c)`$ is continuous at $`c=0`$ by Fact 4(a), so the mean value theorem gives $`N(E_j;c)=j+o(c)`$. By step 5, $`N(E_j+c\xi_0;c)\ge j+o(c)+\varrho_0c\xi_0>j`$ and $`N(E_j-c\xi_0;c)<j`$ for small $`c`$. By continuity $`N=j`$ at a conducting energy in $`(E_j-c\xi_0,E_j+c\xi_0)`$.

For $`c`$ small enough this holds for all $`j=1,\dots,\ell-1`$ at once. This proves Proposition 3.6. $`\square`$

### 3.5 The three base families

**Lemma 3.7.** The following have certificates:

1. every wheel $`W_k`$, $`k\ge3`$ (hub $`0`$, rim $`1,\dots,k`$);
2. $`K_{3,2}^+`$: the graph $`K_{3,2}`$ plus one edge joining two vertices of the 3-side;
3. $`2K_3`$: the triangle with all edges doubled.

*Proof.* We check $`(*)`$ for a Hamiltonian cycle; $`j\not\equiv0\pmod\ell`$ throughout.

1. $`\ell=k+1`$, cycle $`0,1,\dots,k`$, chords $`\{0,i\}`$ for $`2\le i\le k-1`$ and $`\{1,k\}`$. Suppose every chord has an end $`x`$ with $`jx\equiv\rho`$. From $`\{1,k\}`$ and $`k\equiv-1`$: $`\rho\equiv\pm j`$. Chord $`\{0,2\}`$ needs $`\rho\equiv0`$ or $`\rho\equiv2j`$. If $`\rho\equiv j`$, both are impossible. If $`\rho\equiv-j`$, then $`3j\equiv0`$. For $`k=3`$, $`\ell=4`$, this forces $`j\equiv0`$. For $`k\ge4`$ the chord $`\{0,3\}`$ exists and needs $`-j\equiv3j`$, i.e. $`4j\equiv0`$; with $`3j\equiv0`$ this gives $`j\equiv0`$. Contradiction.
2. Let $`h_1,h_2,h_3`$ be the 3-side, $`l_1,l_2`$ the other side, and $`h_1h_2`$ the extra edge. The cycle $`h_1,h_2,l_1,h_3,l_2`$ has $`\ell=5`$, and the chords are $`h_1l_1=\{0,2\}`$ and $`h_2l_2=\{1,4\}`$. As $`5`$ is prime, $`x\mapsto jx`$ is injective, and the chords are disjoint, so $`(*)`$ holds.
3. $`\ell=3`$, chords $`\{0,1\},\{1,2\},\{2,0\}`$. As $`3`$ is prime, $`jx\equiv\rho`$ has one solution $`x`$, and one chord avoids it. $`\square`$

### 3.6 End of the proof of (B)

**Theorem (L. Lovász, *On graphs not containing independent circuits*, Mat. Lapok 16 (1965), 289–299; stated in English as Theorem 3.1 of Kierstead–Kostochka–Yeager, arXiv 1601.03791).** Let $`G`$ be a loopless multigraph of minimum degree $`\ge3`$ without two disjoint cycles. Then one of the following holds: (i) $`G-h`$ is a forest for some vertex $`h`$; (ii) $`G`$ is a wheel $`W_k`$, $`k\ge3`$, whose spokes may be multiple; (iii) $`G=K_5`$; (iv) $`G`$ is $`K_{3,m}`$, $`m\ge0`$, together with any edges (possibly multiple) between the three vertices of the 3-side.

Let $`G`$ be as in (B). If $`G`$ has two disjoint cycles, it is good by Lemma 3.5 and Corollary 3.4. Otherwise (i) is excluded by assumption. In case (ii) $`G`$ contains a wheel. In case (iii) $`G`$ contains $`K_4=W_3`$. In case (iv) let $`h_1,h_2,h_3`$ be the 3-side.

- $`m=0`$: for each $`h_i`$, $`G-h_i`$ contains a cycle, so the other two vertices are joined by at least two edges. Hence $`G\supseteq2K_3`$.
- $`m=1`$: with $`l`$ the vertex on the other side, $`G-h_i`$ contains a cycle, so the other two $`h`$'s are adjacent. Hence $`G\supseteq K_4=W_3`$.
- $`m=2`$: each $`h_i`$ has degree $`\ge3`$ but only two neighbours $`l`$, so there is an edge on the 3-side. Hence $`G\supseteq K_{3,2}^+`$.
- $`m\ge3`$: $`G`$ is nonbipartite, so there is an edge on the 3-side. Hence $`G\supseteq K_{3,2}^+`$.

In each case $`G`$ is good by Lemma 3.7 and Corollary 3.4. $`\blacksquare`$

*Remark.* Nonbipartiteness is used only to exclude $`K_{3,m}`$ with $`m\ge3`$. So a connected bipartite graph of minimum degree $`\ge3`$ in which no vertex lies on every cycle is also good, except possibly $`K_{3,m}`$, $`m\ge3`$, which is not decided here.

---

## 4. Results used without proof

1. The Earle–Hamilton fixed point theorem (Fact 1 and 2.4).
2. Haagerup's inequality for free groups (2.3).
3. Lovász's theorem on multigraphs without two disjoint cycles (3.6).

## 5. Numerical checks

These are not part of the proof. The scripts are in [numerics](numerics).

- `chkA.py`: the identity of Lemma 2.4 holds to $`10^{-13}`$ on random data. In 73 random cases $`A_\gamma/\eta`$ converges to $`\varkappa_0\alpha_\gamma`$ with error proportional to $`\eta`$. Case 1: in 113 of 113 cases $`\lambda`$ lies outside the spectrum. Section 2.9: $`M=\frac83`$, $`\alpha=\frac43`$, $`t_c=\pm\frac13`$, and the two gaps.
- `chkG.py`: the asymptotics of $`G_x`$ in Section 2.7, in 62 random cases, with error proportional to $`\eta`$.
- `chkB.py`: for $`W_3,W_4,W_5,W_7,K_{3,2}^+,2K_3`$ and all $`j`$, $`G_x(E_j)`$ converges to $`i\tau h_x(\zeta_0)`$ with error proportional to $`c`$. Formula (3.2) holds to 5 decimals in two cases.
- `bad.py`, `t32.py`: 520 random eigenvalues of $`H_F`$ on four graphs; a gap touches each of them.
- `regime.py`, `good3.py`: Lemmas 3.3 and 3.5 on examples.
- `classify.py`: for 1693 small multigraphs of minimum degree $`\ge3`$ (connected, nonbipartite, up to 6 vertices), each has a vertex on all cycles, two disjoint cycles, or a subgraph from Lemma 3.7.

## 6. Earlier work

- Regular graphs: Y. Watanabe, arXiv 2611.29381, Theorem 12.8; independently S. Kang, Zenodo 23919706 (3 November 2026).
- Two vertices: A. Figà-Talamanca and T. Steger; J. Garza-Vargas and A. Kulkarni, arXiv 1912.10137, who also ask for a characterization of connected spectrum (Problem 7.2).
- Conjecture 10.4: N. Avni, J. Breuer, B. Simon, arXiv 1911.02612.
- A gap labelling proof without $`C^*`$-algebras: J. Banks, J. Breuer, J. Garza-Vargas, E. Seelig, B. Simon, PNAS 121 (2024), e2315218121.
- No answer to Problem 16.4 was found in a search on 25 December 2026 (Exa, GitHub code search).
