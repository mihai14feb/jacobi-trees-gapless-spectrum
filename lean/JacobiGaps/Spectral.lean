import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Intervals without spectrum

Let `T` be a bounded self-adjoint operator and let `δ i` be vectors that span a dense subspace. If the integral of the smoothed spectral
densities over `(a, b)` tends to zero, then `(a, b)` contains no point of the spectrum. The proof only uses the continuous functional
calculus.
-/

open Complex Filter Topology Set
open scoped InnerProductSpace

namespace JacobiGaps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cfc_inner_eq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {E y : ℝ} (hy : 0 < y) {ψ δ : H}
    (h : T ψ - ((E : ℂ) + y * I) • ψ = δ) :
    ⟪δ, cfc (fun t : ℝ => ((t - E) ^ 2 + y ^ 2)⁻¹) T δ⟫_ℂ = (‖ψ‖ ^ 2 : ℝ) := by
  set g := cfc (fun t : ℝ => ((t - E) ^ 2 + y ^ 2)⁻¹) T with hg
  have hne (t : ℝ) : (t - E) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hc : Continuous fun t : ℝ => ((t - E) ^ 2 + y ^ 2)⁻¹ := by fun_prop (disch := exact hne _)
  have h1 : cfc (fun t : ℝ => (t - E) ^ 2 + y ^ 2) T = (T - (E : ℝ) • 1) * (T - (E : ℝ) • 1) + (y ^ 2 : ℝ) • 1 := by
    rw [cfc_add (R := ℝ) (a := T) (fun t => (t - E) ^ 2) (fun _ => y ^ 2) (by fun_prop) (by fun_prop), cfc_const (y ^ 2) T,
      cfc_pow (fun t : ℝ => t - E) 2 T (by fun_prop), cfc_sub (R := ℝ) (a := T) (fun t => t) (fun _ => E) (by fun_prop) (by fun_prop),
      cfc_id' ℝ T, cfc_const E T, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sq]
  have h2 : g * ((T - (E : ℝ) • 1) * (T - (E : ℝ) • 1) + (y ^ 2 : ℝ) • 1) = 1 := by
    rw [← h1, hg, ← cfc_mul (R := ℝ) (a := T) _ _ hc.continuousOn (by fun_prop)]
    rw [← cfc_one (R := ℝ) (a := T)]
    exact cfc_congr fun t _ => inv_mul_cancel₀ (hne t)
  have h3 : Commute g T := by
    have := cfc_commute_cfc (fun t : ℝ => ((t - E) ^ 2 + y ^ 2)⁻¹) (fun t : ℝ => t) T
    rwa [cfc_id' ℝ T] at this
  have hsa : IsSelfAdjoint T := hT
  have hTs : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT)
  have h4 : T (g δ) - ((E : ℂ) - y * I) • g δ = ψ := by
    have h6 (u : H) : g (T u) = T (g u) := DFunLike.congr_fun h3.eq u
    have h5 (u : H) : (T - (E : ℝ) • (1 : H →L[ℂ] H)) u = T u - (E : ℂ) • u := by
      rw [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, Complex.coe_smul]
    have h7 : g (T (T ψ - (E : ℂ) • ψ) - (E : ℂ) • (T ψ - (E : ℂ) • ψ) + ((y ^ 2 : ℝ) : ℂ) • ψ) = ψ := by
      have h8 := DFunLike.congr_fun h2 ψ
      rw [mul_apply_eq_comp, _root_.add_apply, mul_apply_eq_comp, h5, h5, _root_.smul_apply, one_apply_eq_self, ← Complex.coe_smul] at h8
      exact h8
    simp only [map_sub, map_add, map_smul, h6] at h7
    conv_rhs => rw [← h7]
    rw [← h]
    simp only [map_sub, map_smul, h6]
    match_scalars
    · ring
    · ring
    · linear_combination (-(y : ℂ) ^ 2) * I_sq
  have h9 : ⟪δ, g δ⟫_ℂ = ⟪ψ, T (g δ) - ((E : ℂ) - y * I) • g δ⟫_ℂ := by
    have h10 : ⟪δ, g δ⟫_ℂ = ⟪T ψ - ((E : ℂ) + y * I) • ψ, g δ⟫_ℂ := by rw [h]
    rw [h10, inner_sub_left, inner_sub_right, hTs, inner_smul_left, inner_smul_right]
    simp [sub_eq_add_neg]
  rw [h9, h4, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The spectral lemma. -/
theorem spectrum_disjoint_of_tendsto {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {ι : Type*} {δ : ι → H}
    (hδ : ∀ A : H →L[ℂ] H, (∀ i, A (δ i) = 0) → A = 0) {φ ρ : ℝ → ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ y, 0 < y → ∀ x, HasDerivAt (φ y) (ρ y x) x)
    (hψ : ∀ i (E y : ℝ), 0 < y → ∃ ψ, T ψ - ((E : ℂ) + y * I) • ψ = δ i ∧ y * ‖ψ‖ ^ 2 ≤ ρ y E)
    (hlim : Tendsto (fun y => φ y b - φ y a) (𝓝[>] 0) (𝓝 0)) : Disjoint (Ioo a b) (spectrum ℝ T) := by
  rcases le_or_gt b a with hab | hab
  · rw [Ioo_eq_empty hab.not_gt]; exact disjoint_bot_left
  set f : ℝ → ℝ := fun t => max 0 (min (t - a) (b - t)) with hf
  have hfc : Continuous f := by fun_prop
  have hf0 (t : ℝ) : 0 ≤ f t := le_max_left _ _
  have hfb (t : ℝ) : f t ≤ b - a := by
    refine max_le (by linarith) ?_
    rcases le_total t b with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hfz (t : ℝ) (ht : t ∉ Ioo a b) : f t = 0 := by
    refine max_eq_left ?_
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have key (i : ι) (n : ℕ) (hn : 0 < n) :
      ‖cfc f T (δ i)‖ ^ 2 ≤ 2 * (b - a) ^ 2 * (φ ((b - a) / n) b - φ ((b - a) / n) a) := by
    set y := (b - a) / n with hy
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hy0 : 0 < y := div_pos (by linarith) hn'
    have hmv (k : ℕ) : ∃ c ∈ Ioo (a + k * y) (a + (k + 1 : ℕ) * y), φ y (a + (k + 1 : ℕ) * y) - φ y (a + k * y) = y * ρ y c := by
      have h1 : a + k * y < a + (k + 1 : ℕ) * y := by push_cast; nlinarith
      obtain ⟨c, hc, h2⟩ := exists_hasDerivAt_eq_slope (φ y) (ρ y) h1
        (fun x _ => (hφ y hy0 x).continuousAt.continuousWithinAt) fun x _ => hφ y hy0 x
      refine ⟨c, hc, ?_⟩
      rw [h2]
      have h3 : a + (k + 1 : ℕ) * y - (a + k * y) = y := by push_cast; ring
      rw [h3]; field_simp
    choose c hc1 hc2 using hmv
    choose ψ hψ1 hψ2 using fun k => hψ i (c k) y hy0
    have hcont (k : ℕ) : Continuous fun t : ℝ => 2 * (b - a) ^ 2 * y ^ 2 * ((t - c k) ^ 2 + y ^ 2)⁻¹ := by
      have hne (t : ℝ) : (t - c k) ^ 2 + y ^ 2 ≠ 0 := by positivity
      fun_prop (disch := exact hne _)
    have hle (t : ℝ) : f t ^ 2 ≤ ∑ k ∈ Finset.range n, 2 * (b - a) ^ 2 * y ^ 2 * ((t - c k) ^ 2 + y ^ 2)⁻¹ := by
      have hnn (k : ℕ) : 0 ≤ 2 * (b - a) ^ 2 * y ^ 2 * ((t - c k) ^ 2 + y ^ 2)⁻¹ := by positivity
      by_cases ht : t ∈ Ioo a b
      · have h1 : 0 ≤ (t - a) / y := div_nonneg (by linarith [ht.1]) hy0.le
        have h2 := Nat.floor_le h1
        have h3 := Nat.lt_floor_add_one ((t - a) / y)
        rw [le_div_iff₀ hy0] at h2
        rw [div_lt_iff₀ hy0] at h3
        have h4 : ⌊(t - a) / y⌋₊ < n := by
          rw [Nat.floor_lt h1, div_lt_iff₀ hy0, hy]; field_simp; linarith [ht.2]
        refine le_trans ?_ (Finset.single_le_sum (f := fun k => 2 * (b - a) ^ 2 * y ^ 2 * ((t - c k) ^ 2 + y ^ 2)⁻¹)
          (fun k _ => hnn k) (Finset.mem_range.2 h4))
        have h5 := hc1 ⌊(t - a) / y⌋₊
        have h6 : (t - c ⌊(t - a) / y⌋₊) ^ 2 ≤ y ^ 2 := by
          rw [sq_le_sq, abs_of_pos hy0, abs_le]
          have h7 := h5.1; have h8 := h5.2
          push_cast at h7 h8
          constructor <;> nlinarith
        have h7 : f t ^ 2 ≤ (b - a) ^ 2 := pow_le_pow_left₀ (hf0 t) (hfb t) 2
        refine h7.trans ?_
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (b - a)]
      · rw [hfz t ht]; simpa using Finset.sum_nonneg fun k _ => hnn k
    have h1 : cfc (fun t => f t ^ 2) T ≤ cfc (fun t => ∑ k ∈ Finset.range n, 2 * (b - a) ^ 2 * y ^ 2 * ((t - c k) ^ 2 + y ^ 2)⁻¹) T :=
      cfc_mono (fun t _ => hle t) (by fun_prop) (continuous_finsetSum _ fun k _ => hcont k).continuousOn
    have h2 : cfc (fun t => ∑ k ∈ Finset.range n, 2 * (b - a) ^ 2 * y ^ 2 * ((t - c k) ^ 2 + y ^ 2)⁻¹) T =
        ∑ k ∈ Finset.range n, (2 * (b - a) ^ 2 * y ^ 2) • cfc (fun t => ((t - c k) ^ 2 + y ^ 2)⁻¹) T := by
      have h3 := cfc_sum (R := ℝ) (a := T) (fun k t => 2 * (b - a) ^ 2 * y ^ 2 * ((t - c k) ^ 2 + y ^ 2)⁻¹) (Finset.range n)
        fun k _ => (hcont k).continuousOn
      have h4 : (∑ k ∈ Finset.range n, fun t : ℝ => 2 * (b - a) ^ 2 * y ^ 2 * ((t - c k) ^ 2 + y ^ 2)⁻¹) =
          fun t => ∑ k ∈ Finset.range n, 2 * (b - a) ^ 2 * y ^ 2 * ((t - c k) ^ 2 + y ^ 2)⁻¹ := by
        funext t; simp
      rw [← h4, h3]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne (t : ℝ) : (t - c k) ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hc3 : Continuous fun t : ℝ => ((t - c k) ^ 2 + y ^ 2)⁻¹ := by fun_prop (disch := exact hne _)
      rw [← cfc_smul (R := ℝ) (a := T) _ _ hc3.continuousOn]
      rfl
    have hsa : IsSelfAdjoint (cfc f T) := cfc_predicate f T
    have h5 : (‖cfc f T (δ i)‖ ^ 2 : ℝ) = (⟪δ i, cfc (fun t => f t ^ 2) T (δ i)⟫_ℂ).re := by
      rw [cfc_pow f 2 T hfc.continuousOn, sq (cfc f T), mul_apply_eq_comp]
      have := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa) (δ i) (cfc f T (δ i))
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h6 : (⟪δ i, cfc (fun t => f t ^ 2) T (δ i)⟫_ℂ).re ≤
        (⟪δ i, (∑ k ∈ Finset.range n, (2 * (b - a) ^ 2 * y ^ 2) • cfc (fun t => ((t - c k) ^ 2 + y ^ 2)⁻¹) T) (δ i)⟫_ℂ).re := by
      rw [← h2]
      have h7 := ContinuousLinearMap.le_def.1 h1
      have h8 := h7.inner_nonneg_right (δ i)
      rw [_root_.sub_apply, inner_sub_right] at h8
      have h9 := (Complex.le_def.1 h8).1
      simpa using h9
    rw [h5]
    refine h6.trans ?_
    have h7 : (⟪δ i, (∑ k ∈ Finset.range n, (2 * (b - a) ^ 2 * y ^ 2) • cfc (fun t => ((t - c k) ^ 2 + y ^ 2)⁻¹) T) (δ i)⟫_ℂ).re =
        ∑ k ∈ Finset.range n, 2 * (b - a) ^ 2 * y ^ 2 * ‖ψ k‖ ^ 2 := by
      rw [_root_.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [_root_.smul_apply, ← Complex.coe_smul, inner_smul_right, cfc_inner_eq hT hy0 (hψ1 k), ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [h7]
    have h8 : φ y b - φ y a = ∑ k ∈ Finset.range n, y * ρ y (c k) := by
      rw [← Finset.sum_congr rfl fun k _ => hc2 k, Finset.sum_range_sub fun k : ℕ => φ y (a + k * y)]
      congr 2
      · rw [hy]; field_simp; ring
      · simp
    rw [h8, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h9 := mul_le_mul_of_nonneg_left (hψ2 k) (by positivity : 0 ≤ 2 * (b - a) ^ 2 * y)
    calc _ = 2 * (b - a) ^ 2 * y * (y * ‖ψ k‖ ^ 2) := by ring
      _ ≤ _ := h9
      _ = _ := by ring
  have hzero : cfc f T = 0 := by
    refine hδ _ fun i => ?_
    have h1 : Tendsto (fun n : ℕ => (b - a) / (n : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hn)
    have h2 := (hlim.comp h1).const_mul (2 * (b - a) ^ 2)
    rw [mul_zero] at h2
    have h3 : ‖cfc f T (δ i)‖ ^ 2 ≤ 0 :=
      ge_of_tendsto h2 (by filter_upwards [eventually_gt_atTop 0] with n hn using key i n hn)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
  rw [Set.disjoint_left]
  intro t ht hts
  have h1 : f t ∈ spectrum ℝ (cfc f T) := by
    rw [cfc_map_spectrum (R := ℝ) f T hT hfc.continuousOn]; exact ⟨t, hts, rfl⟩
  have h2 : 0 < f t := lt_max_of_lt_right (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  rw [hzero] at h1
  have h3 : IsUnit (algebraMap ℝ (H →L[ℂ] H) (f t) - 0) := by
    rw [sub_zero]; exact (isUnit_iff_ne_zero.2 h2.ne').map (algebraMap ℝ (H →L[ℂ] H))
  exact h1 h3

end JacobiGaps
