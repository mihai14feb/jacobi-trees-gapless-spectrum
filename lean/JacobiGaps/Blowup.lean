import JacobiGaps.CycleSol
import JacobiGaps.Half
import JacobiGaps.Branch

/-!
# A cycle with chords of small weight: the rescaled equations

The chords have the weights `c * b e`, and the energy is `E + c * ξ`, where `E` is an energy at which the cycle alone has a family of solutions.
We write a solution as a member of this family plus `c * ρ` and divide the equations by `c`. The new equations `F = 0` are smooth at `c = 0`.
-/

open Complex Finset
open scoped ComplexConjugate

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E} {ι : Type*}

namespace CycleIn

variable (C : G.CycleIn ι)

/-- The index of a vertex of the cycle. -/
noncomputable def idx [Nonempty ι] (w : V) : ι := Function.invFun C.c w

@[simp] theorem idx_c [Nonempty ι] (i : ι) : C.idx (C.c i) = i := Function.leftInverse_invFun C.c_inj i

open Classical in
/-- The values `R` and `L` on the darts of the cycle and `Q` on all other darts. -/
noncomputable def glue (R L : ι → ℂ) (Q : Darts E) (γ : E × Bool) : ℂ :=
  if h : ∃ i, γ = C.r i then R h.choose else if h : ∃ i, γ = C.l i then L h.choose else Q γ

theorem glue_r (R L : ι → ℂ) (Q : Darts E) (i : ι) : C.glue R L Q (C.r i) = R i := by
  have h : ∃ k, C.r i = C.r k := ⟨i, rfl⟩
  rw [glue, dite_eq_left h, ← C.r_inj h.choose_spec]

theorem glue_l (R L : ι → ℂ) (Q : Darts E) (i : ι) : C.glue R L Q (C.l i) = L i := by
  have h : ∃ k, C.l i = C.l k := ⟨i, rfl⟩
  have h' : ¬ ∃ k, C.l i = C.r k := fun ⟨k, hk⟩ => C.r_ne_l k i hk.symm
  rw [glue, dite_eq_right h', dite_eq_left h, ← C.l_inj h.choose_spec]

theorem glue_off (R L : ι → ℂ) (Q : Darts E) {γ : E × Bool} (h1 : ¬ C.On γ.1) : C.glue R L Q γ = Q γ := by
  have h3 : ¬ ∃ k, γ = C.r k := fun ⟨k, hk⟩ => h1 (hk ▸ C.on_r k)
  have h4 : ¬ ∃ k, γ = C.l k := fun ⟨k, hk⟩ => h1 (hk ▸ C.on_l k)
  rw [glue, dite_eq_right h3, dite_eq_right h4]

theorem dart_cases' (γ : E × Bool) : (∃ i, γ = C.r i) ∨ (∃ i, γ = C.l i) ∨ ¬ C.On γ.1 := by
  by_cases h : C.On γ.1
  · exact (C.on_cases h).imp id Or.inl
  · exact Or.inr (Or.inr h)

end CycleIn

/-- The unknowns: for each direction of the cycle a number `ζ` and the correction `ρ`, and the values on the other darts. -/
abbrev Unk (ι E : Type*) := (ℂ × (ι → ℂ)) × (ℂ × (ι → ℂ)) × Darts E

/-- The base point: a cycle with chords, an energy, and a critical point of the function of the chords. -/
structure ChordData [Fintype E] [Nonempty ι] (C : G.CycleIn ι) (x₀ : ι) where
  u : ℂ
  v : ℂ
  ω : ι → ℂ
  p : ι → ℂ
  s : ℝ
  b : E → ℝ
  huv : u * v = 1
  hv : conj u = v
  hω : ∀ x, ω x * conj (ω x) = 1
  hωσ : ∀ x, ω (C.σ x) = u ^ 2 * ω x
  hs : 0 < s
  hp : Rec C.σ u p
  hw : ∀ x, u * p x * conj (p (C.σ.symm x)) - v * (conj (p x) * p (C.σ.symm x)) = 2 * I * s
  hb0 : ∀ e, 0 ≤ b e
  hb1 : ∀ e, C.On e → b e = 0
  hb2 : ∀ e, b e ≠ 0 → (∃ i, C.c i = G.fst e) ∧ ∃ i, C.c i = G.snd e
  single : Single C.σ x₀
  crit : ∑ e, (b e : ℂ) * (ω (C.idx (G.fst e)) * p (C.idx (G.fst e)) ^ 2 * normSq (p (C.idx (G.snd e))) +
    ω (C.idx (G.snd e)) * p (C.idx (G.snd e)) ^ 2 * normSq (p (C.idx (G.fst e)))) = 0
  nondeg : ‖2 * ∑ e, (b e : ℂ) * (ω (C.idx (G.fst e)) * p (C.idx (G.fst e)) ^ 2 * (ω (C.idx (G.snd e)) * p (C.idx (G.snd e)) ^ 2))‖ <
    ∑ e, b e * (4 * (‖ω (C.idx (G.fst e)) * p (C.idx (G.fst e)) ^ 2‖ * ‖ω (C.idx (G.snd e)) * p (C.idx (G.snd e)) ^ 2‖) +
      2 * (ω (C.idx (G.fst e)) * p (C.idx (G.fst e)) ^ 2 * conj (ω (C.idx (G.snd e)) * p (C.idx (G.snd e)) ^ 2)).re)

namespace ChordData

variable [Fintype E] [Nonempty ι] {C : G.CycleIn ι} {x₀ : ι} (T : ChordData C x₀)

/-- The second solution of the recurrence. -/
noncomputable def B (x : ι) : ℂ := conj (T.ω x) * conj (T.p x)

/-- The solutions of the recurrence for the other direction. -/
noncomputable def A' (x : ι) : ℂ := conj (T.p x)

/-- The solutions of the recurrence for the other direction. -/
noncomputable def B' (x : ι) : ℂ := T.ω x * T.p x

theorem hu0 : T.u ≠ 0 := left_ne_zero_of_mul_eq_one T.huv

theorem hv' : conj T.v = T.u := by rw [← T.hv, conj_conj]

theorem hω0 (x : ι) : T.ω x ≠ 0 := left_ne_zero_of_mul_eq_one (T.hω x)

theorem hωσ' (x : ι) : conj (T.ω (C.σ x)) = T.v ^ 2 * conj (T.ω x) := by rw [T.hωσ, map_mul, map_pow, T.hv]

theorem hωσs (x : ι) : T.ω x = T.u ^ 2 * T.ω (C.σ.symm x) := by rw [← T.hωσ, Equiv.apply_symm_apply]

theorem hωσs' (x : ι) : conj (T.ω (C.σ.symm x)) = T.u ^ 2 * conj (T.ω x) := by
  have h1 := T.hωσ' (C.σ.symm x)
  rw [Equiv.apply_symm_apply] at h1
  rw [h1]; linear_combination -(T.u * T.v + 1) * conj (T.ω (C.σ.symm x)) * T.huv

theorem hpc (x : ι) : (T.v ^ 2 + 1) * conj (T.p x) = conj (T.p (C.σ.symm x)) + T.v ^ 2 * conj (T.p (C.σ x)) := by
  have := congrArg conj (T.hp x)
  simpa only [map_mul, map_add, map_pow, map_one, T.hv] using this

theorem recB : Rec C.σ T.u T.B := by
  intro x
  simp only [B, T.hωσs', T.hωσ']
  linear_combination T.u ^ 2 * conj (T.ω x) * T.hpc x - (T.u * T.v + 1) * conj (T.ω x) * conj (T.p x) * T.huv

theorem recA' : Rec C.σ.symm T.u T.A' := by
  intro x
  simp only [A', Equiv.symm_symm]
  linear_combination T.u ^ 2 * T.hpc x - (T.u * T.v + 1) * (conj (T.p x) - conj (T.p (C.σ x))) * T.huv

theorem recB' : Rec C.σ.symm T.u T.B' := by
  intro x
  simp only [B', Equiv.symm_symm, T.hωσ]
  have h1 := T.hωσs x
  linear_combination T.ω x * T.hp x + T.p (C.σ.symm x) * h1

theorem p_ne_zero (x : ι) : T.p x ≠ 0 := by
  intro h
  have h1 := T.hw x
  rw [h, map_zero, mul_zero, zero_mul, zero_mul, mul_zero, sub_zero] at h1
  have h2 : (2 * I * T.s : ℂ) ≠ 0 := by simp [T.hs.ne', I_ne_zero]
  exact h2 h1.symm

theorem wrB (x : ι) : T.p x * T.B (C.σ.symm x) - T.p (C.σ.symm x) * T.B x = 2 * I * T.s * T.u * conj (T.ω x) := by
  simp only [B, T.hωσs']
  linear_combination T.u * conj (T.ω x) * T.hw x + conj (T.ω x) * conj (T.p x) * T.p (C.σ.symm x) * T.huv

theorem wrB' (x : ι) : T.A' x * T.B' (C.σ.symm.symm x) - T.A' (C.σ.symm.symm x) * T.B' x = 2 * I * T.s * T.u * T.ω x := by
  simp only [B', A', Equiv.symm_symm, T.hωσ]
  have h1 := T.hw (C.σ x)
  rw [Equiv.symm_apply_apply] at h1
  linear_combination T.u * T.ω x * h1 + T.ω x * conj (T.p (C.σ x)) * T.p x * T.huv

theorem wrB_ne (x : ι) : T.p x * T.B (C.σ.symm x) - T.p (C.σ.symm x) * T.B x ≠ 0 := by
  rw [wrB]
  have h1 : conj (T.ω x) ≠ 0 := right_ne_zero_of_mul_eq_one (T.hω x)
  have h2 : (T.s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 T.hs.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h2) T.hu0) h1

theorem wrB'_ne (x : ι) : T.A' x * T.B' (C.σ.symm.symm x) - T.A' (C.σ.symm.symm x) * T.B' x ≠ 0 := by
  rw [wrB']
  have h2 : (T.s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 T.hs.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h2) T.hu0) (T.hω0 x)

/-- The values on the darts `r x`. -/
noncomputable def R (c : ℂ) (X : ℂ × (ι → ℂ)) (x : ι) : ℂ := rat C.σ T.u T.p T.B X.1 x + c * X.2 x

/-- The values on the darts `l x`. -/
noncomputable def L (c : ℂ) (X : ℂ × (ι → ℂ)) (x : ι) : ℂ := rat C.σ.symm T.u T.A' T.B' X.1 x + c * X.2 x

/-- The values on all darts. -/
noncomputable def mx (c : ℂ) (X : Unk ι E) : Darts E := C.glue (T.R c X.1) (T.L c X.2.1) X.2.2

/-- The denominators do not vanish. -/
def Ok (X : Unk ι E) : Prop := (∀ x, T.p x + X.1.1 * T.B x ≠ 0) ∧ ∀ x, T.A' x + X.2.1.1 * T.B' x ≠ 0

variable [DecidableEq V] [Fintype ι]

/-- The parameters. -/
noncomputable def pr (q : ℂ × ℂ) : Par V E :=
  (fun w => if w ∈ C.supp then T.u + T.v - q.1 * q.2 else 1, fun w => if w ∈ C.supp then 1 else 0, fun e => C.wt e + q.1 * T.b e)

/-- The sum over the chords at the vertex `c x`. -/
noncomputable def W (Q : Darts E) (x : ι) : ℂ := G.outSum (fun e => (T.b e : ℂ)) Q (C.c x)

open Classical in
/-- The rescaled equations. -/
noncomputable def F (q : (ℂ × ℂ) × Unk ι E) : Unk ι E :=
  ((q.2.1.2 x₀, half C.σ T.u T.p T.B q.1.1 q.1.2 q.2.1.1 q.2.1.2 (T.W q.2.2.2)),
    (q.2.2.1.2 x₀, half C.σ.symm T.u T.A' T.B' q.1.1 q.1.2 q.2.2.1.1 q.2.2.1.2 (T.W q.2.2.2)),
    fun γ => if C.On γ.1 then q.2.2.2 γ else G.eqn (T.pr q.1, T.mx q.1.1 q.2) γ)

variable [DecidableEq E]

omit [Fintype ι] [DecidableEq E] in
theorem W_mx (c : ℂ) (X : Unk ι E) (x : ι) : T.W (T.mx c X) x = T.W X.2.2 x := by
  refine sum_congr rfl fun γ _ => ?_
  by_cases h : C.On γ.1
  · simp [T.hb1 _ h]
  · rw [mx, C.glue_off _ _ _ h]

theorem outSum_pr (q : ℂ × ℂ) (m : Darts E) (x : ι) :
    G.outSum (T.pr q).2.2 m (C.c x) = m (C.r (C.σ x)) + m (C.l (C.σ.symm x)) + q.1 * T.W m x := by
  rw [← C.outSum_wt m x, W, outSum, outSum, outSum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun γ _ => by simp only [pr]; ring

theorem zeta_pr (q : ℂ × ℂ) (m : Darts E) (x : ι) :
    G.zeta (T.pr q) m (C.c x) = T.u + T.v - q.1 * q.2 - (m (C.r (C.σ x)) + m (C.l (C.σ.symm x)) + q.1 * T.W m x) := by
  rw [zeta, outSum_pr]; simp [pr, C.c_mem]

omit [DecidableEq E] in
theorem pr_a_on (q : ℂ × ℂ) {e : E} (h : C.On e) : (T.pr q).2.2 e = 1 := by
  simp [pr, T.hb1 _ h, CycleIn.wt, h]

omit [DecidableEq E] in
theorem pr_a_off (q : ℂ × ℂ) {e : E} (h : ¬ C.On e) : (T.pr q).2.2 e = q.1 * T.b e := by
  simp [pr, CycleIn.wt, h]

omit [DecidableEq E] in
theorem pr_r (q : ℂ × ℂ) (x : ι) : (T.pr q).2.1 (C.c x) = 1 := by simp [pr, C.c_mem]

theorem eqn_r (q : ℂ × ℂ) {X : Unk ι E} (h : T.Ok X) (x : ι) :
    G.eqn (T.pr q, T.mx q.1 X) (C.r x) = q.1 * (T.F (q, X)).1.2 x := by
  have h1 := half_eq T.hp T.recB T.huv h.1 q.1 q.2 X.1.2 (T.W X.2.2) x
  unfold eqn
  simp only
  rw [C.tgt_r, zeta_pr, pr_r, pr_a_on _ _ (C.on_r x), C.rev_r, W_mx]
  have h2 (x : ι) : T.mx q.1 X (C.r x) = rat C.σ T.u T.p T.B X.1.1 x + q.1 * X.1.2 x := C.glue_r _ _ _ x
  rw [h2, h2]
  simp only [F]
  linear_combination h1

theorem eqn_l (q : ℂ × ℂ) {X : Unk ι E} (h : T.Ok X) (x : ι) :
    G.eqn (T.pr q, T.mx q.1 X) (C.l x) = q.1 * (T.F (q, X)).2.1.2 x := by
  have h1 := half_eq T.recA' T.recB' T.huv h.2 q.1 q.2 X.2.1.2 (T.W X.2.2) x
  unfold eqn
  simp only
  rw [C.tgt_l, zeta_pr, pr_r, pr_a_on _ _ (C.on_l x), C.rev_l, W_mx]
  have h2 (x : ι) : T.mx q.1 X (C.l x) = rat C.σ.symm T.u T.A' T.B' X.2.1.1 x + q.1 * X.2.1.2 x := C.glue_l _ _ _ x
  rw [h2, h2]
  simp only [F]
  linear_combination h1

omit [DecidableEq E] in
theorem F_off (q : (ℂ × ℂ) × Unk ι E) {γ : E × Bool} (h : ¬ C.On γ.1) :
    (T.F q).2.2 γ = G.eqn (T.pr q.1, T.mx q.1.1 q.2) γ := by simp only [F]; rw [ite_eq_right h]

/-- A zero of the rescaled equations gives a solution. -/
theorem sys_of_zero {q : ℂ × ℂ} {X : Unk ι E} (h : T.Ok X) (h0 : T.F (q, X) = 0) : G.Sys (T.pr q) (T.mx q.1 X) := by
  intro γ
  rcases C.dart_cases' γ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | h1
  · rw [T.eqn_r q h, h0]; simp
  · rw [T.eqn_l q h, h0]; simp
  · rw [← T.F_off (q, X) h1, h0]; rfl

end ChordData

end JacobiGaps.Multigraph
