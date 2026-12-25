import JacobiGaps.Count
import JacobiGaps.ApexSpec

/-!
# The number of gaps does not drop under a small perturbation
-/

open Filter Topology Set
open scoped InnerProductSpace

namespace JacobiGaps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem le_norm_of_far {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a ε : ℝ} (hε : 0 < ε) (h : ∀ s ∈ spectrum ℝ T, ε ≤ |s - a|) (ψ : H) :
    ε * ‖ψ‖ ≤ ‖T ψ - (a : ℂ) • ψ‖ := by
  set S : H →L[ℂ] H := T - algebraMap ℝ (H →L[ℂ] H) a with hS
  have hSψ (φ : H) : S φ = T φ - (a : ℂ) • φ := by
    rw [hS, Algebra.algebraMap_eq_smul_one]; simp
  have hSa : S.adjoint = S := (hT.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all a))).adjoint_eq
  have h1 : cfc (fun t : ℝ => (t - a) ^ 2 - ε ^ 2) T = S ^ 2 - algebraMap ℝ (H →L[ℂ] H) (ε ^ 2) := by
    rw [cfc_sub (fun t : ℝ => (t - a) ^ 2) (fun _ => ε ^ 2) T, cfc_pow (fun t : ℝ => t - a) 2 T, cfc_sub (fun t : ℝ => t) (fun _ => a) T,
      cfc_id' ℝ T, cfc_const a T, cfc_const (ε ^ 2) T]
  have h2 : 0 ≤ S ^ 2 - algebraMap ℝ (H →L[ℂ] H) (ε ^ 2) := by
    rw [← h1]
    refine cfc_nonneg fun t ht => ?_
    have h3 := h t ht
    rw [← sq_abs (t - a)]
    nlinarith [abs_nonneg (t - a)]
  have h3 := (ContinuousLinearMap.nonneg_iff_isPositive.1 h2).re_inner_nonneg_right ψ
  have h4 : (S ^ 2 - algebraMap ℝ (H →L[ℂ] H) (ε ^ 2)) ψ = S.adjoint (S ψ) - ((ε ^ 2 : ℝ) : ℂ) • ψ := by
    rw [hSa, Algebra.algebraMap_eq_smul_one, pow_two, Complex.coe_smul]; simp
  rw [h4, inner_sub_right, ContinuousLinearMap.adjoint_inner_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    hSψ] at h3
  have h5 : ε ^ 2 * ‖ψ‖ ^ 2 ≤ ‖T ψ - (a : ℂ) • ψ‖ ^ 2 := by
    have h6 : (0 : ℝ) ≤ ((‖T ψ - (a : ℂ) • ψ‖ ^ 2 - ε ^ 2 * ‖ψ‖ ^ 2 : ℝ) : ℂ).re := by
      convert h3 using 2; push_cast; rfl
    rw [Complex.ofReal_re] at h6; linarith
  rw [← mul_pow] at h5
  exact le_of_sq_le_sq h5 (norm_nonneg _)

/-- A point of the spectrum moves by at most the size of the perturbation. -/
theorem exists_spectrum_near {T T' : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hT' : IsSelfAdjoint T') {a ε : ℝ} (ha : a ∈ spectrum ℝ T)
    (h : ‖T' - T‖ < ε) : ∃ s ∈ spectrum ℝ T', |s - a| < ε := by
  by_contra h1
  push Not at h1
  have hε : 0 < ε := (norm_nonneg _).trans_lt h
  refine notMem_spectrum_of_le hT (sub_pos.2 h) (fun ψ => ?_) ha
  have h2 := le_norm_of_far hT' hε h1 ψ
  have h3 : T' ψ - (a : ℂ) • ψ = (T ψ - (a : ℂ) • ψ) + (T' - T) ψ := by rw [_root_.sub_apply]; abel
  have h4 := norm_add_le (T ψ - (a : ℂ) • ψ) ((T' - T) ψ)
  have h5 := (T' - T).le_opNorm ψ
  rw [h3] at h2
  linarith

theorem eventually_encard_gaps_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hfin : (gaps (spectrum ℝ T)).Finite) :
    ∀ᶠ T' in 𝓝 T, IsSelfAdjoint T' → (gaps (spectrum ℝ T)).encard ≤ (gaps (spectrum ℝ T')).encard := by
  have : Finite (gaps (spectrum ℝ T)) := hfin
  have h1 : ∀ᶠ T' in 𝓝 T, ∀ p : gaps (spectrum ℝ T), ‖T' - T‖ < (p.1.2 - p.1.1) / 2 ∧ (p.1.1 + p.1.2) / 2 ∉ spectrum ℝ T' := by
    refine eventually_all.2 fun p => ?_
    obtain ⟨h2, -, -, h3⟩ := p.2
    refine Filter.Eventually.and ?_ ?_
    · have h4 : Continuous fun T' : H →L[ℂ] H => ‖T' - T‖ := by fun_prop
      exact h4.continuousAt.eventually (gt_mem_nhds (by simp only [sub_self, norm_zero]; linarith))
    · have h4 : (p.1.1 + p.1.2) / 2 ∉ spectrum ℝ T := Set.disjoint_left.1 h3 ⟨by linarith, by linarith⟩
      have h5 : IsUnit (algebraMap ℂ (H →L[ℂ] H) (((p.1.1 + p.1.2) / 2 : ℝ) : ℂ) - T) := spectrum.mem_resolventSet_iff.1 (mem_resolventSet_ofReal.2 h4)
      have h6 : Continuous fun T' : H →L[ℂ] H => algebraMap ℂ (H →L[ℂ] H) (((p.1.1 + p.1.2) / 2 : ℝ) : ℂ) - T' := by fun_prop
      filter_upwards [h6.continuousAt.eventually (Units.isOpen.mem_nhds h5)] with T' h7
      exact mem_resolventSet_ofReal.1 (spectrum.mem_resolventSet_iff.2 h7)
  filter_upwards [h1] with T' h2 hT'
  have hl (p : gaps (spectrum ℝ T)) : ∃ s ∈ spectrum ℝ T', |s - p.1.1| < (p.1.2 - p.1.1) / 2 := exists_spectrum_near hT hT' p.2.2.1 (h2 p).1
  have hr (p : gaps (spectrum ℝ T)) : ∃ s ∈ spectrum ℝ T', |s - p.1.2| < (p.1.2 - p.1.1) / 2 := exists_spectrum_near hT hT' p.2.2.2.1 (h2 p).1
  have hcl : IsClosed (spectrum ℝ T') := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) T').isClosed
  choose q hq hq' using fun p : gaps (spectrum ℝ T) => exists_gap_of hcl (h2 p).2
    (by obtain ⟨s, hs, h3⟩ := hl p; rw [abs_lt] at h3; exact ⟨s, hs, by linarith⟩)
    (by obtain ⟨s, hs, h3⟩ := hr p; rw [abs_lt] at h3; exact ⟨s, hs, by linarith⟩)
  have key (p p' : gaps (spectrum ℝ T)) (h3 : p.1.2 ≤ p'.1.1) (h4 : q p = q p') : False := by
    obtain ⟨s, hs, h5⟩ := exists_spectrum_near hT hT' p.2.2.2.1 (lt_min (h2 p).1 (h2 p').1)
    rw [abs_lt] at h5
    have h6 := min_le_left ((p.1.2 - p.1.1) / 2) ((p'.1.2 - p'.1.1) / 2)
    have h7 := min_le_right ((p.1.2 - p.1.1) / 2) ((p'.1.2 - p'.1.1) / 2)
    have h8 := hq' p
    have h9 := hq' p'
    rw [← h4] at h9
    exact Set.disjoint_left.1 (hq p).2.2.2 ⟨by linarith [h8.1], by linarith [h9.2]⟩ hs
  have hinj : Function.Injective q := fun p p' h3 => by
    by_contra hne
    rcases gaps_disjoint p.2 p'.2 fun h4 => hne (Subtype.ext h4) with h4 | h4
    · exact key p p' h4 h3
    · exact key p' p h4 h3.symm
  calc (gaps (spectrum ℝ T)).encard = (range q).encard := by rw [← image_univ, hinj.encard_image, encard_univ]; rfl
    _ ≤ _ := encard_le_encard (range_subset_iff.2 hq)

theorem eventually_encard_gaps_le_family {X : Type*} [TopologicalSpace X] {F : X → H →L[ℂ] H} (hF : Continuous F) (hs : ∀ x, IsSelfAdjoint (F x))
    (x₀ : X) (hfin : (gaps (spectrum ℝ (F x₀))).Finite) :
    ∀ᶠ x in 𝓝 x₀, (gaps (spectrum ℝ (F x₀))).encard ≤ (gaps (spectrum ℝ (F x))).encard :=
  (hF.continuousAt.eventually (eventually_encard_gaps_le (hs x₀) hfin)).mono fun x hx => hx (hs x)

end JacobiGaps
