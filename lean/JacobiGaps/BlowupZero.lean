import JacobiGaps.BlowupInj

/-!
# The derivative at the base point is injective
-/

open Complex Finset Filter Topology
open scoped ComplexConjugate

namespace JacobiGaps

theorem two_by_two {z z' B : ℂ} {A : ℝ} (hA : ‖B‖ < A) (h1 : z * A + z' * B = 0) (h2 : z' * A + z * conj B = 0) : z = 0 ∧ z' = 0 := by
  have hA0 : 0 < A := (norm_nonneg _).trans_lt hA
  have h3 : ‖z‖ * A = ‖z'‖ * ‖B‖ := by
    have := congrArg norm (eq_neg_of_add_eq_zero_left h1)
    rwa [norm_neg, norm_mul, norm_mul, Complex.norm_of_nonneg hA0.le] at this
  have h4 : ‖z'‖ * A = ‖z‖ * ‖B‖ := by
    have := congrArg norm (eq_neg_of_add_eq_zero_left h2)
    rwa [norm_neg, norm_mul, norm_mul, Complex.norm_of_nonneg hA0.le, RCLike.norm_conj] at this
  have h5 : (‖z‖ + ‖z'‖) * (A - ‖B‖) = 0 := by linear_combination h3 + h4
  have h6 : ‖z‖ + ‖z'‖ = 0 := (mul_eq_zero.1 h5).resolve_right (sub_pos.2 hA).ne'
  have h7 := norm_nonneg z
  have h8 := norm_nonneg z'
  exact ⟨norm_eq_zero.1 (by linarith), norm_eq_zero.1 (by linarith)⟩

namespace Multigraph.ChordData

variable {V E : Type*} {G : Multigraph V E} {ι : Type*} [Fintype E] [Nonempty ι] {C : G.CycleIn ι} {x₀ : ι} (T : ChordData C x₀)

variable [DecidableEq V] [Fintype ι]

theorem eqn_zero {X : Unk ι E} {γ : E × Bool} (h : ¬ C.On γ.1) {x : ι} (hx : G.tgt γ = C.c x) (ξ : ℂ) :
    G.eqn (T.pr (0, ξ), T.mx 0 X) γ =
      X.2.2 γ * (T.u + T.v - rat C.σ T.u T.p T.B X.1.1 (C.σ x) - rat C.σ.symm T.u T.A' T.B' X.2.1.1 (C.σ.symm x)) - 1 := by
  classical
  have h3 : (T.pr ((0 : ℂ), ξ)).2.2 γ.1 = 0 := by rw [T.pr_a_off _ h]; simp
  have h4 : T.mx 0 X γ = X.2.2 γ := C.glue_off _ _ _ h
  unfold eqn
  simp only
  rw [h3, h4, hx, T.zeta_pr, pr_r, mx, C.glue_r, C.glue_l]
  simp only [R, L, zero_mul, add_zero, sub_zero, mul_zero]
  ring

/-- The derivative of the values on the other darts. -/
theorem line_off {X d : Unk ι E} (h1 : X.1.1 = 0) (h2 : X.2.1.1 = 0) (hok : T.Ok X) (h0 : T.F ((0, 0), X) = 0)
    {γ : E × Bool} (h : ¬ C.On γ.1) {x : ι} (hx : G.tgt γ = C.c x)
    (hd : HasDerivAt (fun t : ℂ => G.eqn (T.pr ((0 : ℂ), (0 : ℂ)), T.mx 0 (X + t • d)) γ) 0 0) :
    d.2.2 γ = I / (2 * T.s) * (d.1.1 * conj (T.P x) + d.2.1.1 * T.P x) := by
  have h4 : G.eqn (T.pr ((0 : ℂ), (0 : ℂ)), T.mx 0 X) γ = 0 := by
    have := congrFun (congrArg (fun Y : Unk ι E => Y.2.2) h0) γ
    rwa [T.F_off _ h] at this
  have h5 : HasDerivAt (fun t : ℂ => (G.eqn (T.pr ((0 : ℂ), (0 : ℂ)), T.mx 0 (X + t • d)) γ + 1) *
      ((T.p x + t * (d.1.1 * T.B x)) * (T.A' x + t * (d.2.1.1 * T.B' x)))) (d.1.1 * T.B x * T.A' x + T.p x * (d.2.1.1 * T.B' x)) 0 := by
    refine ((hd.add_const 1).mul ((hasDerivAt_affine (T.p x) (d.1.1 * T.B x)).mul (hasDerivAt_affine (T.A' x) (d.2.1.1 * T.B' x)))).congr_deriv ?_
    simp [h4]
  have h6 : HasDerivAt (fun t : ℂ => (X.2.2 γ + t * d.2.2 γ) * (-(2 * I * T.s) * (1 + t * (-(t * (d.1.1 * d.2.1.1))))))
      (d.2.2 γ * (-(2 * I * T.s))) 0 := by
    have h7 : HasDerivAt (fun t : ℂ => 1 + t * (-(t * (d.1.1 * d.2.1.1)))) 0 0 := by
      have h8 := ((hasDerivAt_id (0 : ℂ)).mul ((hasDerivAt_affine 0 (d.1.1 * d.2.1.1)).neg)).const_add 1
      refine (h8.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)
    refine ((hasDerivAt_affine (X.2.2 γ) (d.2.2 γ)).mul (h7.const_mul (-(2 * I * T.s)))).congr_deriv ?_
    simp
  have h7 := h5.unique (h6.congr_of_eventuallyEq (by
    filter_upwards [T.eventually_ok_line hok d] with t ht
    have h8 := T.den ht.1 ht.2 x
    rw [T.eqn_zero h hx]
    have e1 : (X + t • d).1.1 = t * d.1.1 := by simp [h1]
    have e2 : (X + t • d).2.1.1 = t * d.2.1.1 := by simp [h2]
    have e3 : (X + t • d).2.2 γ = X.2.2 γ + t * d.2.2 γ := by simp
    rw [e1, e2] at h8 ⊢
    rw [e3]
    linear_combination (X.2.2 γ + t * d.2.2 γ) * h8))
  have hs : (T.s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 T.hs.ne'
  simp only [B, B', A', P, map_mul, map_pow] at h7 ⊢
  field_simp
  linear_combination -I * h7 + 2 * T.s * d.2.2 γ * I_sq

omit [DecidableEq V] [Fintype ι] in
theorem ok_base {X : Unk ι E} (h1 : X.1.1 = 0) (h2 : X.2.1.1 = 0) : T.Ok X :=
  ⟨fun x => by simpa [h1] using T.p_ne_zero x, fun x => by simpa [h2, A'] using T.p_ne_zero x⟩

theorem inj_base {X d : Unk ι E} (h1 : X.1.1 = 0) (h2 : X.2.1.1 = 0) (h3 : X.2.2 = T.Q₀) (h0 : T.F ((0, 0), X) = 0)
    (hF : DifferentiableAt ℂ T.F ((0, 0), X)) (hd : fderiv ℂ T.F ((0, 0), X) (0, d) = 0) : d = 0 := by
  classical
  have hok := T.ok_base h1 h2
  have H := hasDerivAt_line hF (d := d)
  rw [hd] at H
  have e1 : HasDerivAt (fun t : ℂ => (T.F ((0, 0), X + t • d)).1) 0 0 := H.fst
  have e2 : HasDerivAt (fun t : ℂ => (T.F ((0, 0), X + t • d)).2) 0 0 := H.snd
  have e11 : HasDerivAt (fun t : ℂ => (T.F ((0, 0), X + t • d)).1.1) 0 0 := e1.fst
  have e12 (x : ι) : HasDerivAt (fun t : ℂ => (T.F ((0, 0), X + t • d)).1.2 x) 0 0 := hasDerivAt_pi.1 e1.snd x
  have e21 : HasDerivAt (fun t : ℂ => (T.F ((0, 0), X + t • d)).2.1.1) 0 0 := e2.fst.fst
  have e22 (x : ι) : HasDerivAt (fun t : ℂ => (T.F ((0, 0), X + t • d)).2.1.2 x) 0 0 := hasDerivAt_pi.1 e2.fst.snd x
  have e23 (γ : E × Bool) : HasDerivAt (fun t : ℂ => (T.F ((0, 0), X + t • d)).2.2 γ) 0 0 := hasDerivAt_pi.1 e2.snd γ
  have d1 : d.1.2 x₀ = 0 := (hasDerivAt_affine (X.1.2 x₀) (d.1.2 x₀)).unique e11
  have d2 : d.2.1.2 x₀ = 0 := (hasDerivAt_affine (X.2.1.2 x₀) (d.2.1.2 x₀)).unique e21
  have d3 (γ : E × Bool) (h : C.On γ.1) : d.2.2 γ = 0 := by
    refine (hasDerivAt_affine (X.2.2 γ) (d.2.2 γ)).unique ((e23 γ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp [F, h]
  have e23' (γ : E × Bool) (h : ¬ C.On γ.1) : HasDerivAt (fun t : ℂ => G.eqn (T.pr ((0 : ℂ), (0 : ℂ)), T.mx 0 (X + t • d)) γ) 0 0 :=
    (e23 γ).congr_of_eventuallyEq (Eventually.of_forall fun t => (T.F_off ((0, 0), X + t • d) h).symm)
  have d4 (γ : E × Bool) (h : ¬ C.On γ.1) (x : ι) (hx : G.tgt γ = C.c x) :
      d.2.2 γ = I / (2 * T.s) * (d.1.1 * conj (T.P x) + d.2.1.1 * T.P x) := T.line_off h1 h2 hok h0 h hx (e23' γ h)
  have d5 (γ : E × Bool) (h : G.tgt γ ∉ C.supp) : d.2.2 γ = 0 := by
    have h4 : ¬ C.On γ.1 := fun h5 => h (by
      rcases C.on_cases h5 with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [C.tgt_r]; exact C.c_mem i
      · rw [C.tgt_l]; exact C.c_mem i)
    refine (hasDerivAt_affine (X.2.2 γ) (d.2.2 γ)).unique ((e23' γ h4).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    have h5 : T.mx 0 (X + t • d) γ = (X + t • d).2.2 γ := C.glue_off _ _ _ h4
    simp [eqn, zeta, pr, h, h5]
  -- the two weighted sums
  have hR : ∑ x, (2 * (T.ω x * (T.p x * T.B x)) * d.1.1 * T.W T.Q₀ x + T.ω x * T.p x ^ 2 * T.W d.2.2 x) = 0 := by
    refine sum_of_line T.hωσ T.hu0 T.p_ne_zero (ρ := X.1.2) (ρ' := d.1.2) (fun x => ?_) fun x => ?_
    · have := congrFun (congrArg (fun Y : Unk ι E => Y.1.2) h0) x
      simpa [F, h1, h3] using this
    · refine (e12 x).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [F, h1, h3, T.W_line]
  have hL : ∑ x, (2 * (conj (T.ω x) * (T.A' x * T.B' x)) * d.2.1.1 * T.W T.Q₀ x + conj (T.ω x) * T.A' x ^ 2 * T.W d.2.2 x) = 0 := by
    refine sum_of_line (σ := C.σ.symm) (ω := fun x => conj (T.ω x)) T.hωσs' T.hu0
      (fun x => by simpa [A'] using T.p_ne_zero x) (ρ := X.2.1.2) (ρ' := d.2.1.2) (fun x => ?_) fun x => ?_
    · have := congrFun (congrArg (fun Y : Unk ι E => Y.2.1.2) h0) x
      simpa [F, h2, h3] using this
    · refine (e22 x).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [F, h2, h3, T.W_line]
  set A : ℝ := ∑ e, T.b e * (4 * (‖T.P (C.idx (G.fst e))‖ * ‖T.P (C.idx (G.snd e))‖) +
      2 * (T.P (C.idx (G.fst e)) * conj (T.P (C.idx (G.snd e)))).re) with hA
  set B : ℂ := 2 * ∑ e, (T.b e : ℂ) * (T.P (C.idx (G.fst e)) * T.P (C.idx (G.snd e))) with hB
  have hAB : ‖B‖ < A := T.nondeg
  have hs : (T.s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 T.hs.ne'
  have hI : I / (2 * T.s) ≠ 0 := div_ne_zero I_ne_zero (mul_ne_zero two_ne_zero hs)
  have hAc : (A : ℂ) = ∑ e, (T.b e : ℂ) * (4 * ((normSq (T.p (C.idx (G.fst e))) : ℂ) * normSq (T.p (C.idx (G.snd e)))) +
      (T.P (C.idx (G.fst e)) * conj (T.P (C.idx (G.snd e))) + conj (T.P (C.idx (G.fst e))) * T.P (C.idx (G.snd e)))) := by
    rw [hA]; push_cast
    refine sum_congr rfl fun e _ => ?_
    have h4 := Complex.add_conj (T.P (C.idx (G.fst e)) * conj (T.P (C.idx (G.snd e))))
    rw [map_mul, conj_conj] at h4
    push_cast at h4
    rw [← h4, T.norm_P, T.norm_P]
  have hPc (x : ι) : T.ω x * (T.p x * T.B x) = normSq (T.p x) := by
    rw [← Complex.mul_conj, ChordData.B]; linear_combination T.p x * conj (T.p x) * T.hω x
  have hPc' (x : ι) : conj (T.ω x) * (T.A' x * T.B' x) = normSq (T.p x) := by
    rw [← Complex.mul_conj, B', A']; linear_combination T.p x * conj (T.p x) * T.hω x
  have hPA (x : ι) : conj (T.ω x) * T.A' x ^ 2 = conj (T.P x) := by simp [P, A']
  have key (f : ι → ℂ) (w : ℂ) : ∑ x, (2 * (normSq (T.p x) : ℂ) * w * T.W T.Q₀ x + f x * T.W d.2.2 x) =
      I / (2 * T.s) * ∑ e, (T.b e : ℂ) * (4 * w * ((normSq (T.p (C.idx (G.fst e))) : ℂ) * normSq (T.p (C.idx (G.snd e)))) +
        (f (C.idx (G.fst e)) * (d.1.1 * conj (T.P (C.idx (G.snd e))) + d.2.1.1 * T.P (C.idx (G.snd e))) +
          f (C.idx (G.snd e)) * (d.1.1 * conj (T.P (C.idx (G.fst e))) + d.2.1.1 * T.P (C.idx (G.fst e))))) := by
    rw [sum_add_distrib, T.sum_W (fun x => 2 * (normSq (T.p x) : ℂ) * w), T.sum_W f, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : T.b e = 0
    · simp [h]
    · have h4 := T.b_tgt (γ := (e, true)) h
      have h5 := T.b_tgt (γ := (e, false)) h
      obtain ⟨x, hx⟩ := C.mem_supp.1 h4.2.1
      obtain ⟨y, hy⟩ := C.mem_supp.1 h5.2.1
      rw [T.Q₀_eq h4.1 h4.2.1, T.Q₀_eq h5.1 h5.2.1, d4 _ h4.1 x hx.symm, d4 _ h5.1 y hy.symm]
      have hx' : C.idx (G.snd e) = x := by rw [← C.idx_c x, hx]; simp [tgt]
      have hy' : C.idx (G.fst e) = y := by rw [← C.idx_c y, hy]; simp [tgt]
      simp only [tgt, ite_true, Bool.false_eq_true, ite_false, g₀, hx', hy']
      ring
  have k1 : d.1.1 * A + d.2.1.1 * B = 0 := by
    simp only [hPc] at hR
    rw [key (fun x => T.ω x * T.p x ^ 2) d.1.1] at hR
    refine Eq.trans ?_ ((mul_eq_zero.1 hR).resolve_left hI)
    rw [hAc, hB, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [P]; ring
  have k2 : d.2.1.1 * A + d.1.1 * conj B = 0 := by
    simp only [hPc', hPA] at hL
    rw [key (fun x => conj (T.P x)) d.2.1.1] at hL
    refine Eq.trans ?_ ((mul_eq_zero.1 hL).resolve_left hI)
    rw [hAc, hB, map_mul, map_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [map_mul, conj_ofReal, map_ofNat]; ring
  obtain ⟨z1, z2⟩ := two_by_two hAB k1 k2
  have dQ : d.2.2 = 0 := by
    funext γ
    by_cases h : C.On γ.1
    · exact d3 γ h
    · by_cases h5 : G.tgt γ ∈ C.supp
      · obtain ⟨x, hx⟩ := C.mem_supp.1 h5
        rw [d4 γ h x hx.symm, z1, z2]; simp
      · exact d5 γ h5
  have hW0 : T.W d.2.2 = 0 := by funext x; simp [W, outSum, dQ]
  have r1 : d.1.2 = 0 := by
    refine rho_of_line T.hωσ T.hω0 T.hu0 T.p_ne_zero T.single (ρ := X.1.2) (B := T.B) (W := T.W T.Q₀) d1 fun x => ?_
    refine (e12 x).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [F, h1, h3, T.W_line, z1, hW0]
  have r2 : d.2.1.2 = 0 := by
    refine rho_of_line (σ := C.σ.symm) (ω := fun x => conj (T.ω x)) T.hωσs' (fun x => right_ne_zero_of_mul_eq_one (T.hω x)) T.hu0
      (fun x => by simpa [A'] using T.p_ne_zero x) T.single.symm (ρ := X.2.1.2) (A := T.A') (B := T.B') (W := T.W T.Q₀) d2 fun x => ?_
    refine (e22 x).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [F, h2, h3, T.W_line, z2, hW0]
  exact Prod.ext (Prod.ext z1 r1) (Prod.ext (Prod.ext z2 r2) dQ)

end Multigraph.ChordData

end JacobiGaps
