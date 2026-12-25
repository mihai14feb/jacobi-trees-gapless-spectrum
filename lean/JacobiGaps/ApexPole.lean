import JacobiGaps.ApexSpec
import JacobiGaps.CertTwo
import JacobiGaps.Eigen

/-!
# Next to every eigenvalue of the forest there is an interval without spectrum
-/

open Finset Filter Topology

namespace JacobiGaps

theorem ACert.of_unit {P R : Type*} [Fintype P] [DecidableEq P] [DecidableEq R] {d : ℝ} {K : P → P → ℝ} {B s : P → ℝ}
    (c : ACert d K (fun _ => ()) B s) (ρ : P → R) : ACert d K ρ B s :=
  ACert.mk' c.le c.c1 fun p ξ _ => by simpa [qf] using c.c2 p ξ

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {h : V} [Fintype E] [Fintype V] {ι : Type*} [Fintype ι]

/-- The matrix of the operator on the finite graph. -/
def adjA (G : Multigraph V E) (D : V → ℝ) (w : E → ℝ) (u v : V) : ℝ := (if u = v then D v else 0) + ∑ e, if G.Joins e u v then w e else 0

omit [DecidableEq E] [Fintype V] in
theorem adjA_symm (D : V → ℝ) (w : E → ℝ) (u v : V) : G.adjA D w u v = G.adjA D w v u := by
  unfold adjA
  congr 1
  · by_cases huv : u = v
    · rw [huv]
    · rw [ite_eq_right huv, ite_eq_right (Ne.symm huv)]
  · exact sum_congr rfl fun e _ => by simp only [show G.Joins e u v ↔ G.Joins e v u from ⟨Joins.symm, Joins.symm⟩]

omit [DecidableEq E] in
theorem grn_forest {D : V → ℝ} {w : E → ℝ} {χ : ι → V → ℝ} {μ : ι → ℝ}
    (h1 : ∀ i, Eig (G.adjA D w) (univ.erase h) (μ i) (χ i))
    (h3 : ∀ u ∈ univ.erase h, ∀ v ∈ univ.erase h, ∑ i, χ i u * χ i v = if u = v then 1 else 0) {x : ℝ} (hx : ∀ i, μ i ≠ x) :
    (Matrix.of fun v u : Fo h => grn χ μ x v u) * (G.forestMat h D w - x • 1) = 1 := by
  ext v k
  have h4 := grn_mul (adjA_symm D w) h1 h3 hx (v := v) (k := k) (by simp [v.2]) (by simp [k.2])
  have h5 : grn χ μ x v h = 0 := sum_eq_zero fun i _ => by rw [(h1 i).1 h (by simp)]; simp
  rw [Fintype.sum_eq_add_sum_subtype_ne _ h, h5, zero_mul, zero_add] at h4
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Subtype.ext_iff]
  rw [← h4]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
  simp only [forestMat, adjA, Subtype.ext_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Next to a simple eigenvalue of the forest there is no spectrum on one side, and there the Green function at `h` is small. -/
theorem near_pole [DecidableEq ι] (hG : G.Loopless) (hc : ¬ G.HasCycleAvoiding h) [Nonempty (G.Port h)] (w : E → ℝ)
    {χ : ι → V → ℝ} {μ : ι → ℝ}
    (h3 : ∀ u ∈ univ.erase h, ∀ v ∈ univ.erase h, ∑ i, χ i u * χ i v = if u = v then 1 else 0)
    (i₀ : ι) (hs : ∀ i, i ≠ i₀ → μ i ≠ μ i₀) (hne : ∃ γ : G.Port h, w γ.1 * χ i₀ γ.v ≠ 0)
    (hgen : ∀ q : G.Port h, 2 * (w q.1 * χ i₀ q.v) ^ 2 ≠ ∑ γ : G.Port h, (w γ.1 * χ i₀ γ.v) ^ 2) :
    ∃ t : ℝ, ∀ D : V → ℝ, (∀ i, Eig (G.adjA D w) (univ.erase h) (μ i) (χ i)) → D h ≠ t →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ L : ℝ, ∃ ω > 0, ∀ ε, 0 < ε → ε < ω →
        (∀ v₀, μ i₀ + σ * ε ∉ spectrum ℝ (G.jacobi v₀ D w)) ∧ ∀ ψ : L2 (G.Cover h),
          G.jacobi h D w ψ - ((μ i₀ + σ * ε : ℝ) : ℂ) • ψ = unitVec (Cover.root G h) →
            L * ‖ψ (Cover.root G h)‖ ^ 2 ≤ σ * (ψ (Cover.root G h)).re := by
  set c : G.Port h → ℝ := fun γ => w γ.1 * χ i₀ γ.v with hc'
  set K₁ : ℝ → G.Port h → G.Port h → ℝ := fun s γ δ => w γ.1 * w δ.1 * ∑ i with i ≠ i₀, χ i γ.v * χ i δ.v / (μ i - (μ i₀ + s)) with hK₁
  obtain ⟨t, ht1, ht2⟩ := exists_near hne hgen (K₁ 0) (fun _ => ())
  refine ⟨μ i₀ + t, fun D h1 hD => ?_⟩
  obtain ⟨σ, hσ, hnear⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ JacobiGaps.Near c (fun γ δ => σ * K₁ 0 γ δ) (fun _ => ()) (σ * (D h - μ i₀)) := by
    rcases lt_or_gt_of_ne hD with h4 | h4
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have := ht2 (D h - μ i₀) (by linarith)
      simpa using this
    · refine ⟨1, Or.inl rfl, ?_⟩
      have := ht1 (D h - μ i₀) (by linarith)
      simpa using this
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ2; norm_num at hσ2
  have hσ1 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨σ, hσ, fun L => ?_⟩
  obtain ⟨ω₁, hω₁, hN⟩ := hnear (L + |σ * (D h - μ i₀)| + 1)
  have hcont : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ γ δ, |σ * K₁ (σ * ε) γ δ - σ * K₁ 0 γ δ| < ω₁) ∧ ∀ i, i ≠ i₀ → μ i ≠ μ i₀ + σ * ε := by
    refine (eventually_all.2 fun γ => eventually_all.2 fun δ => ?_).and (eventually_all.2 fun i => ?_)
    · have h4 : ContinuousAt (fun ε : ℝ => σ * K₁ (σ * ε) γ δ - σ * K₁ 0 γ δ) 0 := by
        refine ContinuousAt.sub (continuousAt_const.mul (continuousAt_const.mul (tendsto_finsetSum _ fun i hi => ?_))) continuousAt_const
        refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
        rw [mul_zero, add_zero]; exact sub_ne_zero.2 (hs i (mem_filter.1 hi).2)
      exact h4.abs.eventually_lt continuousAt_const (by simpa using hω₁)
    · by_cases hi : i = i₀
      · simp [hi]
      · have h4 : ContinuousAt (fun ε : ℝ => μ i₀ + σ * ε) 0 := by fun_prop
        have h5 : ∀ᶠ ε in 𝓝 (0 : ℝ), μ i₀ + σ * ε ≠ μ i := h4.eventually_ne (by simpa using (hs i hi).symm)
        exact h5.mono fun ε h6 _ => h6.symm
  obtain ⟨ω₂, hω₂, hball⟩ := Metric.eventually_nhds_iff.1 hcont
  refine ⟨min (min 1 ω₁) ω₂, lt_min (lt_min one_pos hω₁) hω₂, fun ε hε hεω => ?_⟩
  have hε1 : ε < 1 := hεω.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε < ω₁ := hεω.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨h5, h6⟩ := hball (show dist ε 0 < ω₂ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact hεω.trans_le (min_le_right _ _))
  set x := μ i₀ + σ * ε with hx
  have hxμ (i : ι) : μ i ≠ x := by
    by_cases hi : i = i₀
    · rw [hi, hx]; have := mul_ne_zero hσ0 hε.ne'; intro h7; exact this (by linarith)
    · exact h6 i hi
  have hd : σ * (D h - x) = σ * (D h - μ i₀) - ε := by rw [hx]; linear_combination -ε * hσ2
  obtain ⟨B, s, hcert, hsum⟩ := hN ε hε hε2 (fun γ δ => σ * K₁ (σ * ε) γ δ) (fun γ δ => (h5 γ δ).le) (σ * (D h - x)) (by
    rw [hd, sub_sub_cancel_left, abs_neg, abs_of_pos hε]; exact hε2.le)
  have hg := grn_forest h1 h3 hxμ
  have hKeq : (fun γ δ => σ * K₁ (σ * ε) γ δ - c γ * c δ * ε⁻¹) = apexK h w hG σ (Matrix.of fun v u : Fo h => grn χ μ x v u) := by
    funext γ δ
    have h7 : grn χ μ x γ.v δ.v = χ i₀ γ.v * χ i₀ δ.v / (μ i₀ - x) + ∑ i with i ≠ i₀, χ i γ.v * χ i δ.v / (μ i - x) := by
      rw [grn, ← add_sum_erase _ _ (mem_univ i₀)]; congr 1; exact sum_congr (by ext; simp) fun _ _ => rfl
    have h8 : σ / (μ i₀ - x) = -ε⁻¹ := by
      have h9 : μ i₀ - x = -(σ * ε) := by rw [hx]; ring
      rw [h9]; field_simp
    rw [apexK, Matrix.of_apply, h7]
    simp only [hK₁, hc', ← hx]
    linear_combination (-(w γ.1 * χ i₀ γ.v * (w δ.1 * χ i₀ δ.v))) * h8
  rw [hKeq] at hcert
  refine ⟨fun v₀ => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨U⟩ := exists_unroll hG hc v₀
    exact apex_notMem hG U hg hσ1 (hcert.of_unit _)
  · obtain ⟨U⟩ := exists_unroll hG hc h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (apex_green hG U hg (hcert.of_unit _) hψ)
    rw [hd]; linarith [neg_abs_le (σ * (D h - μ i₀))]

end Multigraph

end JacobiGaps
