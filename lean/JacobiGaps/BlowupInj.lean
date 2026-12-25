import JacobiGaps.BlowupBase

/-!
# The derivative of the rescaled equations
-/

open Complex Finset Filter Topology
open scoped ComplexConjugate

namespace JacobiGaps.Multigraph.ChordData

variable {V E : Type*} {G : Multigraph V E} {ι : Type*} [Fintype E] [Nonempty ι] {C : G.CycleIn ι} {x₀ : ι} (T : ChordData C x₀)

variable [DecidableEq V] [Fintype ι]

/-- The base point. -/
theorem exists_base : ∃ X : Unk ι E, X.1.1 = 0 ∧ X.2.1.1 = 0 ∧ X.2.2 = T.Q₀ ∧ T.F ((0, 0), X) = 0 := by
  have h1 : ∀ x, T.p x + 0 * T.B x ≠ 0 := fun x => by simpa using T.p_ne_zero x
  have h2 : ∀ x, T.A' x + 0 * T.B' x ≠ 0 := fun x => by simpa [A'] using T.p_ne_zero x
  obtain ⟨ρ, hρ0, hρ⟩ := exists_half_zero (ω := T.ω) T.hωσ T.hω0 T.hu0 h1 T.single 0 (T.W T.Q₀) (by simpa using T.crit')
  obtain ⟨ρ', hρ0', hρ'⟩ := exists_half_zero (σ := C.σ.symm) (ω := fun x => conj (T.ω x)) T.hωσs'
    (fun x => right_ne_zero_of_mul_eq_one (T.hω x)) T.hu0 h2 T.single.symm 0 (T.W T.Q₀) (by simpa using T.crit'')
  refine ⟨((0, ρ), (0, ρ'), T.Q₀), rfl, rfl, rfl, ?_⟩
  refine Prod.ext (Prod.ext hρ0 (funext hρ)) (Prod.ext (Prod.ext hρ0' (funext hρ')) (funext fun γ => ?_))
  by_cases h : C.On γ.1
  · simp [F, h, Q₀]
  · rw [T.F_off _ h]
    have h3 : (T.pr ((0 : ℂ), (0 : ℂ))).2.2 γ.1 = 0 := by rw [T.pr_a_off _ h]; simp
    have h4 : T.mx 0 ((0, ρ), (0, ρ'), T.Q₀) γ = T.Q₀ γ := C.glue_off _ _ _ h
    unfold eqn
    simp only
    rw [h3, h4, mul_zero, zero_mul, add_zero]
    by_cases h5 : G.tgt γ ∈ C.supp
    · obtain ⟨x, hx⟩ := C.mem_supp.1 h5
      rw [T.Q₀_eq h h5, ← hx, C.idx_c, zeta, pr_r]
      classical
      have h6 := T.den h1 h2 x
      have h7 : G.outSum (T.pr ((0 : ℂ), (0 : ℂ))).2.2 (T.mx 0 ((0, ρ), (0, ρ'), T.Q₀)) (C.c x) =
          rat C.σ T.u T.p T.B 0 (C.σ x) + rat C.σ.symm T.u T.A' T.B' 0 (C.σ.symm x) := by
        rw [T.outSum_pr, mx, C.glue_r, C.glue_l]; simp [R, L]
      rw [h7]
      have h8 : (T.pr ((0 : ℂ), (0 : ℂ)) : Par V E).1 (C.c x) = T.u + T.v := by simp [pr, C.c_mem]
      rw [h8]
      have hs : (T.s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 T.hs.ne'
      have h9 : (normSq (T.p x) : ℂ) = T.p x * conj (T.p x) := (Complex.mul_conj _).symm
      simp only [g₀, h9, zero_mul, add_zero, mul_zero, sub_zero, mul_one, A'] at h6 ⊢
      change _ = (0 : ℂ)
      field_simp
      linear_combination I * h6 - 2 * T.s * I_sq
    · simp [Q₀, h5, pr]

omit [Nonempty ι] [Fintype E] [DecidableEq V] [Fintype ι] in
theorem hasDerivAt_affine (a b : ℂ) : HasDerivAt (fun t : ℂ => a + t * b) b 0 := by
  have h5 : HasDerivAt (fun t : ℂ => t * b) (1 * b) 0 := (hasDerivAt_id (0 : ℂ)).mul_const _
  rw [one_mul] at h5
  exact h5.const_add _

/-- The derivative of the values on the darts. -/
noncomputable def mx' (c : ℂ) (X d : Unk ι E) : Darts E :=
  C.glue (fun x => rat' C.σ T.u T.p T.B X.1.1 x * d.1.1 + c * d.1.2 x) (fun x => rat' C.σ.symm T.u T.A' T.B' X.2.1.1 x * d.2.1.1 + c * d.2.1.2 x)
    d.2.2

omit [DecidableEq V] [Fintype ι] in
theorem hasDerivAt_mx (c : ℂ) {X : Unk ι E} (h : T.Ok X) (d : Unk ι E) (γ : E × Bool) :
    HasDerivAt (fun t : ℂ => T.mx c (X + t • d) γ) (T.mx' c X d γ) 0 := by
  rcases C.dart_cases' γ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | h1
  · simp only [mx, mx', C.glue_r, R]
    exact (hasDerivAt_rat h.1 d.1.1 x).add ((hasDerivAt_affine (X.1.2 x) (d.1.2 x)).const_mul c)
  · simp only [mx, mx', C.glue_l, L]
    exact (hasDerivAt_rat h.2 d.2.1.1 x).add ((hasDerivAt_affine (X.2.1.2 x) (d.2.1.2 x)).const_mul c)
  · simp only [mx, mx', C.glue_off _ _ _ h1]
    exact hasDerivAt_affine (X.2.2 γ) (d.2.2 γ)

variable [DecidableEq E] [Fintype V]

omit [Fintype ι] [Nonempty ι] [DecidableEq E] in
theorem hasDerivAt_eqn {p : Par V E} {m : ℂ → Darts E} {m' : Darts E} (h : ∀ γ, HasDerivAt (fun t => m t γ) (m' γ) 0) (γ : E × Bool) :
    HasDerivAt (fun t => G.eqn (p, m t) γ) (G.lin p (m 0) m' γ) 0 := by
  have h1 : HasDerivAt (fun t => (p, m t)) ((0 : Par V E), m') 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_pi.2 h)
  have h2 : HasFDerivAt G.eqn (fderiv ℂ G.eqn (p, m 0)) (p, m 0) :=
    ((contDiff_eqn (G := G) (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [fderiv_eqn_inr] at h3
  exact hasDerivAt_pi.1 h3 γ

omit [DecidableEq V] [Fintype ι] [DecidableEq E] [Fintype V] in
theorem eventually_ok {X : Unk ι E} [Finite ι] (h : T.Ok X) : ∀ᶠ X' in 𝓝 X, T.Ok X' := by
  refine (eventually_all.2 fun x => ?_).and (eventually_all.2 fun x => ?_)
  · have h5 : Continuous fun X : Unk ι E => T.p x + X.1.1 * T.B x := by fun_prop
    exact h5.continuousAt.eventually (isOpen_ne.mem_nhds (h.1 x))
  · have h5 : Continuous fun X : Unk ι E => T.A' x + X.2.1.1 * T.B' x := by fun_prop
    exact h5.continuousAt.eventually (isOpen_ne.mem_nhds (h.2 x))

omit [DecidableEq V] [Fintype ι] [DecidableEq E] [Fintype V] in
theorem eventually_ok_line {X : Unk ι E} [Finite ι] (h : T.Ok X) (d : Unk ι E) : ∀ᶠ t : ℂ in 𝓝 0, T.Ok (X + t • d) := by
  have h1 : Continuous fun t : ℂ => X + t • d := by fun_prop
  exact h1.continuousAt.eventually (by simpa using T.eventually_ok h)

omit [Fintype ι] [Fintype V] [DecidableEq E] in
theorem W_line (Q Q' : Darts E) (t : ℂ) : T.W (Q + t • Q') = T.W Q + t • T.W Q' := by
  funext x
  simp only [W, outSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun γ _ => by ring

/-- For `c ≠ 0` the solution of the original equations is not degenerate. -/
theorem nondeg_of_inj {q : ℂ × ℂ} (hc : q.1 ≠ 0) {X : Unk ι E} (h : T.Ok X) (hF : DifferentiableAt ℂ T.F (q, X))
    (hi : ∀ d, fderiv ℂ T.F (q, X) (0, d) = 0 → d = 0) : G.Nondeg (T.pr q) (T.mx q.1 X) := by
  classical
  intro d₀ hd₀
  have hr (x : ι) := rat'_ne_zero T.hu0 h.1 T.wrB_ne x
  have hr' (x : ι) := rat'_ne_zero T.hu0 h.2 T.wrB'_ne x
  set ζ := d₀ (C.r x₀) / rat' C.σ T.u T.p T.B X.1.1 x₀ with hζ
  set ζ' := d₀ (C.l x₀) / rat' C.σ.symm T.u T.A' T.B' X.2.1.1 x₀ with hζ'
  set d : Unk ι E := ((ζ, fun x => (d₀ (C.r x) - rat' C.σ T.u T.p T.B X.1.1 x * ζ) / q.1),
    (ζ', fun x => (d₀ (C.l x) - rat' C.σ.symm T.u T.A' T.B' X.2.1.1 x * ζ') / q.1), fun γ => if C.On γ.1 then 0 else d₀ γ) with hd
  have h1 : T.mx' q.1 X d = d₀ := by
    funext γ
    rcases C.dart_cases' γ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | h1
    · rw [mx', C.glue_r]; simp only [hd]; field_simp; ring
    · rw [mx', C.glue_l]; simp only [hd]; field_simp; ring
    · rw [mx', C.glue_off _ _ _ h1]; simp only [hd, ite_eq_right h1]
  have hx0 : X + (0 : ℂ) • d = X := by simp
  have h2 (γ : E × Bool) : HasDerivAt (fun t : ℂ => G.eqn (T.pr q, T.mx q.1 (X + t • d)) γ) 0 0 := by
    have h3 := hasDerivAt_eqn (G := G) (p := T.pr q) (T.hasDerivAt_mx q.1 h d) γ
    rw [h1, hx0, hd₀] at h3
    exact h3
  have h3 := hasDerivAt_line hF (d := d)
  set D := fderiv ℂ T.F (q, X) (0, d) with hD
  have h4 : D = 0 := by
    have e1 : HasDerivAt (fun t : ℂ => (T.F (q, X + t • d)).1) D.1 0 := h3.fst
    have e2 : HasDerivAt (fun t : ℂ => (T.F (q, X + t • d)).2) D.2 0 := h3.snd
    have e11 : HasDerivAt (fun t : ℂ => (T.F (q, X + t • d)).1.1) D.1.1 0 := e1.fst
    have e21 : HasDerivAt (fun t : ℂ => (T.F (q, X + t • d)).2.1.1) D.2.1.1 0 := e2.fst.fst
    refine Prod.ext (Prod.ext ?_ (funext fun x => ?_)) (Prod.ext (Prod.ext ?_ (funext fun x => ?_)) (funext fun γ => ?_))
    · refine e11.unique ((hasDerivAt_affine (X.1.2 x₀) 0).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
      simp [F, hd, hζ, mul_div_cancel₀, hr x₀]
    · have e3 := (hasDerivAt_pi.1 e1.snd x).const_mul q.1
      have e4 := e3.unique ((h2 (C.r x)).congr_of_eventuallyEq (by
        filter_upwards [T.eventually_ok_line h d] with t ht using (T.eqn_r q ht x).symm))
      exact (mul_eq_zero.1 e4).resolve_left hc
    · refine e21.unique ((hasDerivAt_affine (X.2.1.2 x₀) 0).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
      simp [F, hd, hζ', mul_div_cancel₀, hr' x₀]
    · have e3 := (hasDerivAt_pi.1 e2.fst.snd x).const_mul q.1
      have e4 := e3.unique ((h2 (C.l x)).congr_of_eventuallyEq (by
        filter_upwards [T.eventually_ok_line h d] with t ht using (T.eqn_l q ht x).symm))
      exact (mul_eq_zero.1 e4).resolve_left hc
    · have e3 := hasDerivAt_pi.1 e2.snd γ
      by_cases h5 : C.On γ.1
      · refine e3.unique ((hasDerivAt_affine (X.2.2 γ) 0).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
        simp [F, hd, h5]
      · exact e3.unique ((h2 γ).congr_of_eventuallyEq (Eventually.of_forall fun t => T.F_off _ h5))
  have h5 := hi d h4
  rw [← h1, h5]
  funext γ
  rcases C.dart_cases' γ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | h6
  · rw [mx', C.glue_r]; simp
  · rw [mx', C.glue_l]; simp
  · rw [mx', C.glue_off _ _ _ h6]; simp

end JacobiGaps.Multigraph.ChordData
