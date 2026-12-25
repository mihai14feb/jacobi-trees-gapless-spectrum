import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The resolvent of a self-adjoint operator at real points outside the spectrum
-/

open Complex Filter Topology Set
open scoped InnerProductSpace

namespace JacobiGaps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator `(T - z)⁻¹`, or `0` if `T - z` is not invertible. -/
noncomputable def res (T : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H := -resolvent T z

omit [CompleteSpace H] in
theorem mem_resolventSet_ofReal {T : H →L[ℂ] H} {x : ℝ} : (x : ℂ) ∈ resolventSet ℂ T ↔ x ∉ spectrum ℝ T := by
  rw [← not_iff_not, not_not]
  exact spectrum.algebraMap_mem_iff ℂ (r := x) (a := T)

omit [CompleteSpace H] in
theorem res_apply {T : H →L[ℂ] H} {z : ℂ} (hz : z ∈ resolventSet ℂ T) (u : H) : T (res T z u) - z • res T z u = u := by
  have h1 : (algebraMap ℂ (H →L[ℂ] H) z - T) * resolvent T z = 1 := Ring.mul_inverse_cancel _ hz
  have h2 := DFunLike.congr_fun h1 u
  rw [mul_apply_eq_comp, _root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self, one_apply_eq_self] at h2
  rw [res, _root_.neg_apply, map_neg, smul_neg, sub_neg_eq_add, neg_add_eq_sub]
  exact h2

omit [CompleteSpace H] in
theorem res_unique {T : H →L[ℂ] H} {z : ℂ} (hz : z ∈ resolventSet ℂ T) {u ψ : H} (h : T ψ - z • ψ = u) : ψ = res T z u := by
  have h1 : resolvent T z * (algebraMap ℂ (H →L[ℂ] H) z - T) = 1 := Ring.inverse_mul_cancel _ hz
  have h2 := DFunLike.congr_fun h1 ψ
  rw [mul_apply_eq_comp, _root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self] at h2
  rw [res, _root_.neg_apply, ← h, ← map_neg, neg_sub, h2]

theorem hasDerivAt_res {T : H →L[ℂ] H} {z : ℂ} (hz : z ∈ resolventSet ℂ T) : HasDerivAt (res T) (res T z ^ 2) z := by
  have h := (spectrum.hasDerivAt_resolvent_const_left hz).neg
  refine h.congr_deriv ?_
  rw [neg_neg, res, neg_sq]

theorem res_symm {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {x : ℝ} (hx : (x : ℂ) ∈ resolventSet ℂ T) (u v : H) :
    ⟪res T x u, v⟫_ℂ = ⟪u, res T x v⟫_ℂ := by
  have hTs : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT
  have h1 : ⟪res T x u, v⟫_ℂ = ⟪res T x u, T (res T x v) - (x : ℂ) • res T x v⟫_ℂ := by rw [res_apply hx]
  have h2 : ⟪u, res T x v⟫_ℂ = ⟪T (res T x u) - (x : ℂ) • res T x u, res T x v⟫_ℂ := by rw [res_apply hx]
  rw [h1, h2, inner_sub_left, inner_sub_right, hTs, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem res_inner_im {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {x : ℝ} (hx : (x : ℂ) ∈ resolventSet ℂ T) (u : H) :
    (⟪u, res T x u⟫_ℂ).im = 0 := by
  have h1 := res_symm hT hx u u
  rw [← inner_conj_symm] at h1
  exact Complex.conj_eq_iff_im.1 h1

/-- The diagonal entries of the resolvent grow strictly on an interval without spectrum. -/
theorem strictMonoOn_res {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {s : Set ℝ} (hs : Convex ℝ s) (ho : IsOpen s)
    (hd : Disjoint s (spectrum ℝ T)) {u : H} (hu : u ≠ 0) : StrictMonoOn (fun x : ℝ => (⟪u, res T x u⟫_ℂ).re) s := by
  have h1 (x : ℝ) (hx : x ∈ s) : HasDerivAt (fun x : ℝ => (⟪u, res T x u⟫_ℂ).re) (‖res T x u‖ ^ 2) x := by
    have h2 : (x : ℂ) ∈ resolventSet ℂ T := mem_resolventSet_ofReal.2 (Set.disjoint_left.1 hd hx)
    have h3 : HasDerivAt (fun x : ℝ => res T x) (res T x ^ 2) x := by
      have h7 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by simpa using (hasDerivAt_id x).ofReal_comp
      simpa [Function.comp_def] using HasDerivAt.scomp x (hasDerivAt_res h2) h7
    have h4 : HasDerivAt (fun x : ℝ => res T x u) ((res T x ^ 2) u) x :=
      ((ContinuousLinearMap.apply ℂ H u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x h3
    have h5 : HasDerivAt (fun x : ℝ => ⟪u, res T x u⟫_ℂ) ⟪u, (res T x ^ 2) u⟫_ℂ x :=
      ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x h4
    have h6 : HasDerivAt (fun x : ℝ => (⟪u, res T x u⟫_ℂ).re) (⟪u, (res T x ^ 2) u⟫_ℂ).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h5
    refine h6.congr_deriv ?_
    rw [sq, mul_apply_eq_comp, ← res_symm hT h2, inner_self_eq_norm_sq_to_K]
    norm_cast
  refine strictMonoOn_of_deriv_pos hs (fun x hx => (h1 x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [ho.interior_eq] at hx
  rw [(h1 x hx).deriv]
  refine pow_pos (norm_pos_iff.2 fun h => hu ?_) 2
  rw [← res_apply (mem_resolventSet_ofReal.2 (Set.disjoint_left.1 hd hx)) u, h]; simp

/-- If finitely many diagonal entries are given, some point of the interval is a zero of none of them. -/
theorem exists_res_ne_zero {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a b : ℝ} (hab : a < b)
    (hd : Disjoint (Ioo a b) (spectrum ℝ T)) {ι : Type*} [Finite ι] {u : ι → H} (hu : ∀ i, u i ≠ 0) :
    ∃ x ∈ Ioo a b, ∀ i, ⟪u i, res T x (u i)⟫_ℂ ≠ 0 := by
  have h1 (i : ι) : (Ioo a b ∩ {x : ℝ | (⟪u i, res T x (u i)⟫_ℂ).re = 0}).Subsingleton := by
    rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩
    exact (strictMonoOn_res hT (convex_Ioo a b) isOpen_Ioo hd (hu i)).injOn hx hy (hx0.trans hy0.symm)
  have h2 : (⋃ i, Ioo a b ∩ {x : ℝ | (⟪u i, res T x (u i)⟫_ℂ).re = 0}).Finite := Set.finite_iUnion fun i => (h1 i).finite
  obtain ⟨x, hx, hx'⟩ := ((Ioo_infinite hab).sdiff h2).nonempty
  refine ⟨x, hx, fun i h => hx' (Set.mem_iUnion.2 ⟨i, hx, ?_⟩)⟩
  rw [Set.mem_ofPred_eq, h]; rfl

omit [CompleteSpace H] in
theorem norm_res_le {T : H →L[ℂ] H} {x : ℝ} (hx : (x : ℂ) ∈ resolventSet ℂ T) (u : H) :
    ‖res T x u‖ * (|x| - ‖T‖) ≤ ‖u‖ := by
  have h1 := norm_sub_norm_le ((x : ℂ) • res T x u) (T (res T x u))
  rw [norm_sub_rev, res_apply hx, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := T.le_opNorm (res T x u)
  nlinarith

end JacobiGaps
