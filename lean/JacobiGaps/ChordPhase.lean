import JacobiGaps.BlowupBranch
import JacobiGaps.TwoCycles

/-!
# The solution at the base point

The values on the cycle without chords, their signs, and the phase.
-/

open Complex Finset Filter Topology
open scoped ComplexConjugate

namespace JacobiGaps.Multigraph.ChordData

variable {V E : Type*} {G : Multigraph V E} {ι : Type*} [Fintype E] [Nonempty ι] {C : G.CycleIn ι} {x₀ : ι} (T : ChordData C x₀)

theorem im_w (x : ι) : (T.u * T.p x * conj (T.p (C.σ.symm x))).im = T.s := by
  have h1 := T.hw x
  have h2 : T.v * (conj (T.p x) * T.p (C.σ.symm x)) = conj (T.u * T.p x * conj (T.p (C.σ.symm x))) := by
    rw [map_mul, map_mul, T.hv, conj_conj]; ring
  rw [h2, Complex.sub_conj] at h1
  have h3 := congrArg Complex.im h1
  simpa using h3

theorem im_w' (x : ι) : (T.u * T.p (C.σ x) * conj (T.p x)).im = T.s := by
  have := T.im_w (C.σ x); rwa [Equiv.symm_apply_apply] at this

theorem normSq_pos (x : ι) : 0 < normSq (T.p x) := Complex.normSq_pos.2 (T.p_ne_zero x)

theorem rat_zero (x : ι) : rat C.σ T.u T.p T.B 0 x = ((normSq (T.p (C.σ.symm x)))⁻¹ : ℝ) * (T.u * T.p x * conj (T.p (C.σ.symm x))) := by
  have h1 := T.p_ne_zero (C.σ.symm x)
  have h2 : conj (T.p (C.σ.symm x)) ≠ 0 := (map_ne_zero _).2 h1
  push_cast
  rw [rat, zero_mul, zero_mul, add_zero, add_zero, ← Complex.mul_conj]
  field_simp

theorem rat_zero' (x : ι) : rat C.σ.symm T.u T.A' T.B' 0 x = ((normSq (T.p (C.σ x)))⁻¹ : ℝ) * (T.u * T.p (C.σ x) * conj (T.p x)) := by
  have h1 := T.p_ne_zero (C.σ x)
  have h2 : conj (T.p (C.σ x)) ≠ 0 := (map_ne_zero _).2 h1
  push_cast
  rw [rat, zero_mul, zero_mul, add_zero, add_zero, ← Complex.mul_conj, Equiv.symm_symm, A', A']
  field_simp

theorem den_zero (x : ι) : T.u + T.v - rat C.σ T.u T.p T.B 0 (C.σ x) - rat C.σ.symm T.u T.A' T.B' 0 (C.σ.symm x) =
    ((2 * T.s / normSq (T.p x) : ℝ) : ℂ) * -I := by
  have h1 := T.den (ζ := 0) (ζ' := 0) (fun x => by simpa using T.p_ne_zero x) (fun x => by simpa [A'] using T.p_ne_zero x) x
  have h2 : (normSq (T.p x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (T.normSq_pos x).ne'
  simp only [zero_mul, add_zero, mul_zero, sub_zero, mul_one, A', Complex.mul_conj] at h1
  push_cast
  rw [eq_comm, mul_comm, ← mul_div_assoc, div_eq_iff h2]
  linear_combination -h1

theorem kap_zero (x : ι) : 1 - rat C.σ T.u T.p T.B 0 (C.σ x) * rat C.σ.symm T.u T.A' T.B' 0 x =
    ((2 * T.s / (normSq (T.p x) * normSq (T.p (C.σ x))) : ℝ) : ℂ) * (-I * (T.u * T.p (C.σ x) * conj (T.p x))) := by
  have h1 := T.p_ne_zero x
  have h2 := T.p_ne_zero (C.σ x)
  have h3 : conj (T.p x) ≠ 0 := (map_ne_zero _).2 h1
  have h4 : conj (T.p (C.σ x)) ≠ 0 := (map_ne_zero _).2 h2
  have h5 := T.hw (C.σ x)
  rw [Equiv.symm_apply_apply] at h5
  push_cast
  rw [rat, rat, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero, add_zero, ← Complex.mul_conj, ← Complex.mul_conj,
    Equiv.symm_symm, Equiv.symm_apply_apply, A', A']
  field_simp
  linear_combination -T.u * h5 - T.p x * conj (T.p (C.σ x)) * T.huv

variable [DecidableEq V] [Fintype ι]

/-- The weights for the chord parameter `c`. -/
noncomputable def aw (c : ℝ) (e : E) : ℝ := C.wt e + c * T.b e

theorem pr_eq (c ξ : ℝ) : T.pr ((c : ℂ), (ξ : ℂ)) = par C.supp (0 : V → ℝ) (T.aw c) ((-(2 * T.u.re) + c * ξ : ℝ) : ℂ) := by
  have h1 : T.u + T.v = ((2 * T.u.re : ℝ) : ℂ) := by rw [← T.hv, Complex.add_conj]
  unfold pr par aw
  refine Prod.ext (funext fun w => ?_) (Prod.ext rfl (funext fun e => ?_))
  · simp only [h1]
    by_cases h : w ∈ C.supp
    · simp only [h, ite_true, Pi.zero_apply]; push_cast; ring
    · simp only [h, ite_false]
  · simp

variable [DecidableEq E]

/-- The properties of the values at the base point. -/
structure IsBase (m : Darts E) : Prop where
  r : ∀ x, m (C.r x) = rat C.σ T.u T.p T.B 0 x
  l : ∀ x, m (C.l x) = rat C.σ.symm T.u T.A' T.B' 0 x
  off : ∀ γ, ¬ C.On γ.1 → m γ = T.Q₀ γ

variable {T}

omit [DecidableEq E] in
theorem IsBase.im_pos {m : Darts E} (h : T.IsBase m) {γ : E × Bool} (hγ : G.tgt γ ∈ C.supp) : 0 < (m γ).im := by
  rcases C.dart_cases' γ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | h1
  · rw [h.r, rat_zero, Complex.im_ofReal_mul, im_w]
    exact mul_pos (inv_pos.2 (T.normSq_pos _)) T.hs
  · rw [h.l, rat_zero', Complex.im_ofReal_mul, im_w']
    exact mul_pos (inv_pos.2 (T.normSq_pos _)) T.hs
  · rw [h.off _ h1, T.Q₀_eq h1 hγ, g₀]
    have h2 : I / (2 * (T.s : ℂ)) * normSq (T.p (C.idx (G.tgt γ))) = ((normSq (T.p (C.idx (G.tgt γ))) / (2 * T.s) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [h2, Complex.im_ofReal_mul, I_im, mul_one]
    exact div_pos (T.normSq_pos _) (by linarith [T.hs])

theorem IsBase.zeta {m : Darts E} (h : T.IsBase m) (x : ι) :
    G.zeta (T.pr (0, 0)) m (C.c x) = ((2 * T.s / normSq (T.p x) : ℝ) : ℂ) * -I := by
  rw [T.zeta_pr, h.r, h.l, ← T.den_zero]; ring

theorem IsBase.zeta_im {m : Darts E} (h : T.IsBase m) (x : ι) : (G.zeta (T.pr (0, 0)) m (C.c x)).im < 0 := by
  rw [h.zeta, Complex.im_ofReal_mul]
  have := div_pos (mul_pos two_pos T.hs) (T.normSq_pos x)
  simpa using this

omit [DecidableEq E] in
theorem zeta_off_pr (q : ℂ × ℂ) (m : Darts E) {w : V} (h : w ∉ C.supp) : G.zeta (T.pr q) m w = 1 := by simp [Multigraph.zeta, pr, h]

omit [DecidableEq E] in
theorem IsBase.kap_on {m : Darts E} (h : T.IsBase m) (x : ι) :
    kap (T.pr (0, 0)) m (C.r (C.σ x)).1 =
      ((2 * T.s / (normSq (T.p x) * normSq (T.p (C.σ x))) : ℝ) : ℂ) * (-I * (T.u * T.p (C.σ x) * conj (T.p x))) := by
  rw [kap_eq, T.pr_a_on _ (C.on_r _), C.rev_r, Equiv.symm_apply_apply, h.r, h.l, ← T.kap_zero]; ring

omit [DecidableEq E] in
theorem kap_off_pr (ξ : ℂ) (m : Darts E) {e : E} (h : ¬ C.On e) : kap (T.pr (0, ξ)) m e = 1 := by
  rw [kap, T.pr_a_off _ h]; simp

variable [Fintype V]

omit [Fintype V] in
theorem IsBase.slit {m : Darts E} (h : T.IsBase m) : G.Slit (T.pr (0, 0)) m := by
  refine ⟨fun w => ?_, fun e => ?_⟩
  · by_cases hw : w ∈ C.supp
    · obtain ⟨x, rfl⟩ := C.mem_supp.1 hw
      exact mem_slitPlane_of_im_neg (h.zeta_im x)
    · rw [zeta_off_pr _ _ hw]; exact one_mem_slitPlane
  · by_cases he : C.On e
    · obtain ⟨y, rfl⟩ := he
      obtain ⟨x, rfl⟩ := C.σ.surjective y
      rw [h.kap_on]
      refine Or.inl ?_
      rw [Complex.re_ofReal_mul]
      refine mul_pos (div_pos (mul_pos two_pos T.hs) (mul_pos (T.normSq_pos _) (T.normSq_pos _))) ?_
      have h1 := T.im_w' x
      have h2 : (-I * (T.u * T.p (C.σ x) * conj (T.p x))).re = (T.u * T.p (C.σ x) * conj (T.p x)).im := by
        rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
      rw [h2, h1]; exact T.hs
    · rw [kap_off_pr _ _ he]; exact one_mem_slitPlane

omit [DecidableEq V] [Fintype ι] [DecidableEq E] [Fintype V] in
theorem arg_neg_I_mul {w : ℂ} (h : 0 < w.im) : (-I * w).arg = w.arg - Real.pi / 2 := by
  have h0 : w ≠ 0 := fun h1 => by simp [h1] at h
  have h1 : 0 < w.arg := by
    rcases (Complex.arg_nonneg_iff.2 h.le).lt_or_eq with h2 | h2
    · exact h2
    · have := (Complex.arg_eq_zero_iff.1 h2.symm).2; linarith
  have h2 : w.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) fun h2 => by
    have := (Complex.arg_eq_pi_iff.1 h2).2; linarith
  have h3 := Real.pi_pos
  rw [Complex.arg_mul (neg_ne_zero.2 I_ne_zero) h0 (by rw [Complex.arg_neg_I]; constructor <;> linarith), Complex.arg_neg_I]
  ring

/-- The phase at the base point. -/
theorem IsBase.phase {m : Darts E} (h : T.IsBase m) : G.phase (T.pr (0, 0)) m = ∑ x, (T.u * T.p (C.σ x) * conj (T.p x)).arg := by
  have h1 : ∑ w, (G.zeta (T.pr (0, 0)) m w).arg = ∑ _x : ι, -(Real.pi / 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ C.supp) fun v _ hv => by rw [zeta_off_pr _ _ hv, Complex.arg_one], CycleIn.supp,
      Finset.sum_image fun i _ k _ h => C.c_inj h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h.zeta, Complex.arg_real_mul _ (div_pos (mul_pos two_pos T.hs) (T.normSq_pos x)), Complex.arg_neg_I]
  have h2 : ∑ e, (kap (T.pr (0, 0)) m e).arg = ∑ x, ((T.u * T.p (C.σ x) * conj (T.p x)).arg - Real.pi / 2) := by
    have h3 : Function.Injective fun i => (C.r (C.σ i)).1 := C.e_inj.comp C.σ.injective
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun i => (C.r (C.σ i)).1)), Finset.sum_image fun i _ k _ h => h3 h]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [h.kap_on, Complex.arg_real_mul _ (div_pos (mul_pos two_pos T.hs) (mul_pos (T.normSq_pos _) (T.normSq_pos _))),
        arg_neg_I_mul (by rw [T.im_w']; exact T.hs)]
    · intro e _ he
      have h4 : ¬ C.On e := by
        rintro ⟨i, rfl⟩
        exact he (Finset.mem_image.2 ⟨C.σ.symm i, Finset.mem_univ _, by rw [Equiv.apply_symm_apply]⟩)
      rw [kap_off_pr _ _ h4, Complex.arg_one]
  rw [Multigraph.phase, h1, h2, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
/-- If all values are in a half plane, the sum of the arguments is known. -/
theorem sum_arg {ϑ : ℝ} (h0 : 0 < ϑ) (hπ : ϑ < Real.pi) (hu : T.u = exp (ϑ * I)) {α : ℂ} (hα : α ≠ 0) (h : ∀ x, 0 < (T.p x / α).re) :
    ∑ x, (T.u * T.p (C.σ x) * conj (T.p x)).arg = Fintype.card ι * ϑ := by
  have hq (x : ι) : T.p x = α * (T.p x / α) := by field_simp
  have h1 (x : ι) : (T.u * T.p (C.σ x) * conj (T.p x)).arg = ϑ + (T.p (C.σ x) / α).arg - (T.p x / α).arg := by
    have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h x))
    have h3 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h (C.σ x)))
    have h4 := abs_lt.1 h2
    have h5 := abs_lt.1 h3
    set a := (T.p x / α).arg with ha
    set b := (T.p (C.σ x) / α).arg with hb
    have hw : T.u * T.p (C.σ x) * conj (T.p x) =
        ((normSq α * (‖T.p (C.σ x) / α‖ * ‖T.p x / α‖) : ℝ) : ℂ) * exp (((ϑ + b - a : ℝ) : ℂ) * I) := by
      have e1 := Complex.norm_mul_exp_arg_mul_I (T.p x / α)
      have e2 := Complex.norm_mul_exp_arg_mul_I (T.p (C.σ x) / α)
      have e3 : conj (exp ((a : ℂ) * I)) = exp (-((a : ℂ) * I)) := by rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
      conv_lhs => rw [hq x, hq (C.σ x), ← e1, ← e2, hu]
      rw [map_mul, map_mul, conj_ofReal, ← ha, ← hb, e3]
      push_cast
      rw [← Complex.mul_conj, show ((ϑ : ℂ) + b - a) * I = ϑ * I + b * I + -(a * I) by ring, Complex.exp_add, Complex.exp_add]
      ring
    have hw0 : 0 < normSq α * (‖T.p (C.σ x) / α‖ * ‖T.p x / α‖) :=
      mul_pos (Complex.normSq_pos.2 hα) (mul_pos (norm_pos_iff.2 (div_ne_zero (T.p_ne_zero _) hα))
        (norm_pos_iff.2 (div_ne_zero (T.p_ne_zero _) hα)))
    have him := T.im_w' x
    have hsin : 0 < Real.sin (ϑ + b - a) := by
      rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at him
      by_contra h6
      have := mul_nonpos_of_nonneg_of_nonpos hw0.le (not_lt.1 h6)
      linarith [T.hs]
    have h6 : 0 < ϑ + b - a := by
      by_contra h7
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h7) (by linarith [h4.2, h5.1])
      linarith
    have h7 : ϑ + b - a < Real.pi := by
      by_contra h8
      have h9 := Real.sin_nonneg_of_nonneg_of_le_pi (x := ϑ + b - a - Real.pi) (by linarith) (by linarith [h4.1, h5.2])
      rw [Real.sin_sub_pi] at h9
      linarith
    rw [hw, Complex.arg_real_mul _ hw0, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
  simp only [h1]
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp C.σ fun x => (T.p x / α).arg]
  simp

end JacobiGaps.Multigraph.ChordData
