import JacobiGaps.PartB
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Different zeros of a diagonal Green function at the edge of the resolvent set belong to different gaps
-/

open Filter Topology Set
open scoped InnerProductSpace

namespace JacobiGaps

/-- A point outside a closed set, between two points of the set, lies in a gap. -/
theorem exists_gap_of {σ : Set ℝ} (hσ : IsClosed σ) {p : ℝ} (hp : p ∉ σ) (h1 : ∃ s ∈ σ, s ≤ p) (h2 : ∃ s ∈ σ, p ≤ s) :
    ∃ q ∈ gaps σ, p ∈ Ioo q.1 q.2 := by
  obtain ⟨a, ha, hap⟩ := h1
  obtain ⟨b, hb, hpb⟩ := h2
  have hb1 : BddAbove (σ ∩ Iic p) := ⟨p, fun t ht => ht.2⟩
  have hb2 : BddBelow (σ ∩ Ici p) := ⟨p, fun t ht => ht.2⟩
  have h3 := (hσ.inter isClosed_Iic).csSup_mem ⟨a, ha, hap⟩ hb1
  have h4 := (hσ.inter isClosed_Ici).csInf_mem ⟨b, hb, hpb⟩ hb2
  have h5 : sSup (σ ∩ Iic p) < p := lt_of_le_of_ne h3.2 fun h => hp (h ▸ h3.1)
  have h6 : p < sInf (σ ∩ Ici p) := lt_of_le_of_ne h4.2 fun h => hp (h ▸ h4.1)
  refine ⟨(sSup (σ ∩ Iic p), sInf (σ ∩ Ici p)), ⟨h5.trans h6, h3.1, h4.1, Set.disjoint_left.2 fun t ht htσ => ?_⟩, h5, h6⟩
  rcases le_total t p with h8 | h8
  · exact absurd (le_csSup hb1 ⟨htσ, h8⟩) (not_le.2 ht.1)
  · exact absurd (csInf_le hb2 ⟨htσ, h8⟩) (not_le.2 ht.2)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The diagonal entry of the resolvent. -/
noncomputable def gfun (T : H →L[ℂ] H) (u : H) (x : ℝ) : ℝ := (⟪u, res T x u⟫_ℂ).re

/-- The function `gfun` gets small on `U` next to `m`. -/
def Touch (T : H →L[ℂ] H) (u : H) (U : Set ℝ) (m : ℝ) : Prop := ∀ δ > 0, ∀ η > 0, ∃ x ∈ U, |x - m| < η ∧ |gfun T u x| < δ

theorem not_two_zeros {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {u : H} (hu : u ≠ 0) {U : Set ℝ} (hs : Convex ℝ U) (ho : IsOpen U)
    (hd : Disjoint U (spectrum ℝ T)) {c d : ℝ} (hcd : c < d) (hc : c ∈ U) (hdU : d ∈ U)
    (h1 : ∀ δ > 0, ∃ x ∈ U, x < c ∧ |gfun T u x| < δ) (h2 : ∀ δ > 0, ∃ x ∈ U, d < x ∧ |gfun T u x| < δ) : False := by
  have hm : StrictMonoOn (gfun T u) U := strictMonoOn_res hT hs ho hd hu
  have h3 := hm hc hdU hcd
  rcases lt_or_ge (gfun T u c) 0 with h4 | h4
  · obtain ⟨x, hx, hxc, h5⟩ := h1 (-gfun T u c) (by linarith)
    have h6 := hm hx hc hxc
    linarith [neg_abs_le (gfun T u x)]
  · obtain ⟨x, hx, hxd, h5⟩ := h2 (gfun T u d) (by linarith)
    have h6 := hm hdU hx hxd
    linarith [le_abs_self (gfun T u x)]

omit [CompleteSpace H] in
theorem small_far (T : H →L[ℂ] H) (u : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ x : ℝ, R < |x| → x ∉ spectrum ℝ T → |gfun T u x| < δ := by
  refine ⟨‖T‖ + ‖u‖ ^ 2 / δ, fun x hx hxs => ?_⟩
  have h1 := norm_res_le (mem_resolventSet_ofReal.2 hxs) u
  have h2 : 0 < |x| - ‖T‖ := by have : 0 ≤ ‖u‖ ^ 2 / δ := by positivity
                                linarith
  have h3 : |gfun T u x| ≤ ‖u‖ * ‖res T x u‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h4 : ‖u‖ ^ 2 < δ * (|x| - ‖T‖) := by
    have h5 : ‖u‖ ^ 2 / δ < |x| - ‖T‖ := by linarith
    rwa [div_lt_iff₀ hδ, mul_comm] at h5
  have h5 : |gfun T u x| * (|x| - ‖T‖) ≤ ‖u‖ ^ 2 := by
    calc |gfun T u x| * (|x| - ‖T‖) ≤ ‖u‖ * ‖res T x u‖ * (|x| - ‖T‖) := mul_le_mul_of_nonneg_right h3 h2.le
      _ = ‖u‖ * (‖res T x u‖ * (|x| - ‖T‖)) := by ring
      _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖u‖ ^ 2 := by ring
  exact lt_of_mul_lt_mul_right (h5.trans_lt h4) h2.le

section
variable {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {u : H} (hu : u ≠ 0) {p m : ℝ}
include hT hu

omit hT hu in
/-- The component of the resolvent set. -/
theorem comp_facts (p : ℝ) : Convex ℝ (connectedComponentIn (spectrum ℝ T)ᶜ p) ∧ IsOpen (connectedComponentIn (spectrum ℝ T)ᶜ p) ∧
    Disjoint (connectedComponentIn (spectrum ℝ T)ᶜ p) (spectrum ℝ T) :=
  ⟨isPreconnected_connectedComponentIn.ordConnected.convex,
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) T).isClosed.isOpen_compl.connectedComponentIn,
    Set.disjoint_left.2 fun _ hx hs => connectedComponentIn_subset _ _ hx hs⟩

theorem not_touch_two {m' : ℝ} (hm : Touch T u (connectedComponentIn (spectrum ℝ T)ᶜ p) m)
    (hm' : Touch T u (connectedComponentIn (spectrum ℝ T)ᶜ p) m') : ¬ m < m' := by
  intro h
  obtain ⟨h1, h2, h3⟩ := comp_facts (T := T) p
  have h0 : 0 < (m' - m) / 3 := by linarith
  obtain ⟨x, hx, hx1, -⟩ := hm 1 one_pos _ h0
  obtain ⟨y, hy, hy1, -⟩ := hm' 1 one_pos _ h0
  rw [abs_lt] at hx1 hy1
  have hoc := h1.ordConnected.out hx hy
  refine not_two_zeros hT hu h1 h2 h3 (c := m + (m' - m) / 3) (d := m' - (m' - m) / 3) (by linarith)
    (hoc ⟨by linarith, by linarith⟩) (hoc ⟨by linarith, by linarith⟩) (fun δ hδ => ?_) fun δ hδ => ?_
  · obtain ⟨z, hz, hz1, hz2⟩ := hm δ hδ _ h0
    rw [abs_lt] at hz1; exact ⟨z, hz, by linarith, hz2⟩
  · obtain ⟨z, hz, hz1, hz2⟩ := hm' δ hδ _ h0
    rw [abs_lt] at hz1; exact ⟨z, hz, by linarith, hz2⟩

theorem spectrum_below (hm : Touch T u (connectedComponentIn (spectrum ℝ T)ᶜ p) m) : ∃ s ∈ spectrum ℝ T, s ≤ p := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := comp_facts (T := T) p
  have h4 : Iic p ⊆ connectedComponentIn (spectrum ℝ T)ᶜ p :=
    isPreconnected_Iic.subset_connectedComponentIn (mem_Iic.2 le_rfl) fun x hx hs => not_lt.2 hx (h x hs)
  refine not_two_zeros hT hu h1 h2 h3 (c := min p m - 2) (d := min p m - 1) (by linarith)
    (h4 (by have := min_le_left p m; simp only [mem_Iic]; linarith)) (h4 (by have := min_le_left p m; simp only [mem_Iic]; linarith)) (fun δ hδ => ?_) fun δ hδ => ?_
  · obtain ⟨R, hR⟩ := small_far T u hδ
    set z := min (min p m - 3) (-|R| - 1) with hz
    have hz1 : z ≤ min p m - 3 := min_le_left _ _
    have hz2 : z ≤ -|R| - 1 := min_le_right _ _
    have hz3 : z ≤ p := by have := min_le_left p m; linarith
    exact ⟨z, h4 hz3, by linarith, hR z (by linarith [neg_abs_le z, le_abs_self R]) fun hs => not_lt.2 hz3 (h z hs)⟩
  · obtain ⟨z, hz, hz1, hz2⟩ := hm δ hδ 1 one_pos
    rw [abs_lt] at hz1
    exact ⟨z, hz, by have := min_le_right p m; linarith, hz2⟩

theorem spectrum_above (hm : Touch T u (connectedComponentIn (spectrum ℝ T)ᶜ p) m) : ∃ s ∈ spectrum ℝ T, p ≤ s := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := comp_facts (T := T) p
  have h4 : Ici p ⊆ connectedComponentIn (spectrum ℝ T)ᶜ p :=
    isPreconnected_Ici.subset_connectedComponentIn (mem_Ici.2 le_rfl) fun x hx hs => not_lt.2 hx (h x hs)
  refine not_two_zeros hT hu h1 h2 h3 (c := max p m + 1) (d := max p m + 2) (by linarith)
    (h4 (by have := le_max_left p m; simp only [mem_Ici]; linarith)) (h4 (by have := le_max_left p m; simp only [mem_Ici]; linarith)) (fun δ hδ => ?_) fun δ hδ => ?_
  · obtain ⟨z, hz, hz1, hz2⟩ := hm δ hδ 1 one_pos
    rw [abs_lt] at hz1
    exact ⟨z, hz, by have := le_max_right p m; linarith, hz2⟩
  · obtain ⟨R, hR⟩ := small_far T u hδ
    set z := max (max p m + 3) (|R| + 1) with hz
    have hz1 : max p m + 3 ≤ z := le_max_left _ _
    have hz2 : |R| + 1 ≤ z := le_max_right _ _
    have hz3 : p ≤ z := by have := le_max_left p m; linarith
    exact ⟨z, h4 hz3, by linarith, hR z (by linarith [le_abs_self z, le_abs_self R]) fun hs => not_lt.2 hz3 (h z hs)⟩

theorem exists_gap_around (hp : p ∉ spectrum ℝ T) (hm : Touch T u (connectedComponentIn (spectrum ℝ T)ᶜ p) m) :
    ∃ q ∈ gaps (spectrum ℝ T), p ∈ Ioo q.1 q.2 :=
  exists_gap_of (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) T).isClosed hp (spectrum_below hT hu hm)
    (spectrum_above hT hu hm)

/-- Next to each of the points `μ i`, on one side, there is no spectrum and `gfun` tends to zero: then there are at least so many gaps. -/
theorem card_le_encard_gaps {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : Function.Injective μ)
    (h : ∀ i, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ L : ℝ, ∃ ω > 0, ∀ ε, 0 < ε → ε < ω →
      μ i + σ * ε ∉ spectrum ℝ T ∧ L * gfun T u (μ i + σ * ε) ^ 2 ≤ σ * gfun T u (μ i + σ * ε)) :
    (Fintype.card ι : ℕ∞) ≤ (gaps (spectrum ℝ T)).encard := by
  have h1 (i : ι) : ∃ p, p ∉ spectrum ℝ T ∧ Touch T u (connectedComponentIn (spectrum ℝ T)ᶜ p) (μ i) := by
    obtain ⟨σ, hσ, h2⟩ := h i
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨ω, hω, h3⟩ := h2 1
    have h4 : ω / 2 ∈ Ioo 0 ω := ⟨by linarith, by linarith⟩
    refine ⟨μ i + σ * (ω / 2), (h3 _ h4.1 h4.2).1, fun δ hδ η hη => ?_⟩
    have h5 : (fun ε => μ i + σ * ε) '' Ioo 0 ω ⊆ connectedComponentIn (spectrum ℝ T)ᶜ (μ i + σ * (ω / 2)) := by
      refine (isPreconnected_Ioo.image _ (by fun_prop)).subset_connectedComponentIn ⟨_, h4, rfl⟩ ?_
      rintro _ ⟨ε, hε, rfl⟩
      exact (h3 ε hε.1 hε.2).1
    obtain ⟨ω', hω', h6⟩ := h2 (2 / δ)
    set ε := min (min (ω / 2) (ω' / 2)) (η / 2) with hε
    have hε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hε1 : ε ≤ ω / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ ω' / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hε3 : ε ≤ η / 2 := min_le_right _ _
    refine ⟨μ i + σ * ε, h5 ⟨ε, ⟨hε0, by linarith⟩, rfl⟩, ?_, ?_⟩
    · rw [add_sub_cancel_left, abs_mul, hσ1, one_mul, abs_of_pos hε0]; linarith
    · obtain ⟨-, h7⟩ := h6 ε hε0 (by linarith)
      set g := gfun T u (μ i + σ * ε)
      have h8 : σ * g ≤ |g| := (le_abs_self _).trans (by rw [abs_mul, hσ1, one_mul])
      by_contra h9
      push Not at h9
      have h10 : 2 * |g| ≤ 2 / δ * g ^ 2 := by
        rw [← sq_abs g, div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith [abs_nonneg g]
      linarith
  choose p hp hpt using h1
  choose q hq hpq using fun i => exists_gap_around hT hu (hp i) (hpt i)
  have hinj : Function.Injective q := by
    intro i j hij
    by_contra hne
    have h2 : Ioo (q i).1 (q i).2 ⊆ connectedComponentIn (spectrum ℝ T)ᶜ (p i) :=
      isPreconnected_Ioo.subset_connectedComponentIn (hpq i) fun x hx hs => Set.disjoint_left.1 (hq i).2.2.2 hx hs
    have h3 : p j ∈ connectedComponentIn (spectrum ℝ T)ᶜ (p i) := h2 (hij ▸ hpq j)
    have h4 := hpt j
    rw [← connectedComponentIn_eq h3] at h4
    rcases lt_or_gt_of_ne (hμ.ne hne) with h5 | h5
    · exact not_touch_two hT hu (hpt i) h4 h5
    · exact not_touch_two hT hu h4 (hpt i) h5
  calc (Fintype.card ι : ℕ∞) = ENat.card ι := by simp
    _ = (range q).encard := by rw [← image_univ, hinj.encard_image, encard_univ]
    _ ≤ _ := encard_le_encard (range_subset_iff.2 hq)

end

end JacobiGaps
