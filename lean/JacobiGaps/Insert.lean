import JacobiGaps.Switch
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Certificates and the induction over the vertices

A certificate for a vertex set `S` with `n` elements consists of conducting energies with phases `π, 2π, …, (n-1)π`. If `v` is adjacent
to `S`, then a certificate for `S` gives one for `insert v S`: the potential of `v` is put slightly above the first of the energies, and the
edges at `v` get small weights.
-/

open Complex Filter Topology Set

namespace JacobiGaps

theorem sign_of_hasDerivAt {g : ℝ → ℝ} {ρ x₀ : ℝ} (h : HasDerivAt g ρ x₀) (hρ : 0 < ρ) :
    ∃ r > 0, ∀ t, 0 < t → t < r → g (x₀ - t) < g x₀ ∧ g x₀ < g (x₀ + t) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hρ)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
  refine ⟨r, hr, fun t h3 h4 => ⟨?_, ?_⟩⟩
  · have h5 := @h2 (x₀ - t) (by rw [Real.dist_eq]; simpa [abs_of_pos h3] using h4) (by simp [h3.ne'])
    rw [slope_def_field, sub_sub_cancel_left] at h5
    have h6 := mul_neg_of_pos_of_neg h5 (neg_neg_of_pos h3)
    rw [div_mul_cancel₀ _ (neg_neg_of_pos h3).ne] at h6
    linarith
  · have h5 := @h2 (x₀ + t) (by rw [Real.dist_eq]; simpa [abs_of_pos h3] using h4) (by simp [h3.ne'])
    rw [slope_def_field, add_sub_cancel_left] at h5
    have h6 := (div_pos_iff_of_pos_right h3).1 h5
    linarith

/-- A box in which the function is controlled. -/
theorem exists_box {f : ℝ × ℝ → ℝ} {P : ℝ × ℝ → Prop} {E₀ ρ : ℝ}
    (h : ∀ᶠ x in 𝓝 (E₀, (0 : ℝ)), ContinuousAt f x ∧ P x) (hd : HasDerivAt (fun E => f (E, 0)) ρ E₀) (hρ : 0 < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε ∧ ∃ η > 0, (∀ E q, |E - E₀| ≤ δ → |q| ≤ η → ContinuousAt f (E, q) ∧ P (E, q)) ∧
      ∀ q, |q| ≤ η → f (E₀ - δ, q) < f (E₀, 0) ∧ f (E₀, 0) < f (E₀ + δ, q) := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨r', hr', h2⟩ := sign_of_hasDerivAt hd hρ
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min hr (lt_min hr' hε))
  have hδ1 := hδ.trans_le (min_le_left _ _)
  have hδ2 := (hδ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hδ3 := (hδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have h3 (E q : ℝ) (hE : |E - E₀| < r) (hq : |q| < r) : ContinuousAt f (E, q) ∧ P (E, q) := by
    refine h1 ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨hE, hq⟩
  have h4 (E : ℝ) (hE : |E - E₀| < r) : ContinuousAt (fun q => f (E, q)) 0 := by
    have := (h3 E 0 hE (by simpa using hr)).1
    exact this.comp (f := fun q : ℝ => (E, q)) (by fun_prop)
  obtain ⟨h5, h6⟩ := h2 δ hδ0 hδ2
  have h7 := (h4 (E₀ - δ) (by simpa [abs_of_pos hδ0] using hδ1)).eventually (gt_mem_nhds h5)
  have h8 := (h4 (E₀ + δ) (by simpa [abs_of_pos hδ0] using hδ1)).eventually (lt_mem_nhds h6)
  obtain ⟨η, hη, h9⟩ := Metric.eventually_nhds_iff.1 (h7.and h8)
  refine ⟨δ, hδ0, hδ3, min η r / 2, by positivity, fun E q hE hq => h3 E q (hE.trans_lt hδ1) ?_, fun q hq => h9 ?_⟩
  · have := min_le_right η r
    have : 0 < min η r := by positivity
    linarith
  · have h10 := min_le_left η r
    have : 0 < min η r := by positivity
    rw [Real.dist_eq, sub_zero]; linarith

/-- The intermediate value theorem along the curve `q = c / (y₀ - E)`. -/
theorem exists_on_curve {f : ℝ × ℝ → ℝ} {c y₀ A B t : ℝ} (hAB : A ≤ B) (hy : ∀ E ∈ Icc A B, y₀ - E ≠ 0)
    (hc : ∀ E ∈ Icc A B, ContinuousAt f (E, c / (y₀ - E))) (hA : f (A, c / (y₀ - A)) < t) (hB : t < f (B, c / (y₀ - B))) :
    ∃ E ∈ Icc A B, f (E, c / (y₀ - E)) = t := by
  have h1 : ContinuousOn (fun E => f (E, c / (y₀ - E))) (Icc A B) := fun E hE => by
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := f) (f := fun E => (E, c / (y₀ - E))) (hc E hE) ?_
    exact continuousAt_id.prodMk (continuousAt_const.div (by fun_prop) (hy E hE))
  exact intermediate_value_Icc hAB h1 ⟨hA.le, hB.le⟩

namespace Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [Fintype E] [Fintype V] [DecidableEq E]

/-- Conducting energies with all phases `π, 2π, …, (n-1)π`, where `n` is the number of elements of `S`. -/
def Cert (G : Multigraph V E) (S : Finset V) (D : V → ℝ) (a : E → ℝ) : Prop :=
  ∃ En : ℕ → ℝ, (∀ j, 1 ≤ j → j < S.card → ∃ m, G.Cond S D a (En j) m ∧ G.phase (par S D a (En j)) m = j * Real.pi) ∧
    ∀ j, 2 ≤ j → j < S.card → En 1 < En j

/-- An energy with phase `t` survives as an energy with phase `t + π` if the new vertex has a smaller potential. -/
theorem Cond.persist (hG : G.Loopless) {S : Finset V} {v : V} (hv : v ∉ S) {D : V → ℝ} {a : E → ℝ} (ha : ∀ e, 0 < a e)
    (hγ : ∃ γ, G.src γ = v ∧ G.tgt γ ∈ S) {E₀ t y₀ : ℝ} {m₀ : Darts E} (h : G.Cond S D a E₀ m₀)
    (ht : G.phase (par S D a E₀) m₀ = t) (hy : y₀ < E₀) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ E' m', y₀ < E' ∧ G.Cond (insert v S) (Function.update D v y₀) (G.scaleR v c a) E' m' ∧
      G.phase (par (insert v S) (Function.update D v y₀) (G.scaleR v c a) E') m' = t + Real.pi := by
  obtain ⟨N, h1, h2, ⟨ρ, hρ, h3⟩, -⟩ := h.exists_near hv ha hγ
  obtain ⟨δ, hδ, hδε, η, hη, h4, h5⟩ := exists_box h1 h3 hρ (sub_pos.2 hy)
  have hpos : 0 < η * (E₀ - δ - y₀) := mul_pos hη (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hpos] with c hc
  have hyE (E' : ℝ) (hE : E' ∈ Icc (E₀ - δ) (E₀ + δ)) : y₀ - E' < 0 := by linarith [hE.1]
  have hq (E' : ℝ) (hE : E' ∈ Icc (E₀ - δ) (E₀ + δ)) : |c / (y₀ - E')| ≤ η := by
    rw [abs_div, abs_of_pos hc.1, abs_of_neg (hyE E' hE), div_le_iff₀ (neg_pos.2 (hyE E' hE))]
    refine hc.2.le.trans (mul_le_mul_of_nonneg_left (by linarith [hE.1]) hη.le)
  have hE (E' : ℝ) (hE : E' ∈ Icc (E₀ - δ) (E₀ + δ)) : |E' - E₀| ≤ δ := abs_le.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hl : E₀ - δ ∈ Icc (E₀ - δ) (E₀ + δ) := ⟨le_rfl, by linarith⟩
  have hr : E₀ + δ ∈ Icc (E₀ - δ) (E₀ + δ) := ⟨by linarith, le_rfl⟩
  obtain ⟨E', hE', h6⟩ := exists_on_curve (f := fun x => G.phase (homPar S v D a x) (N x)) (c := c) (y₀ := y₀) (by linarith)
    (fun E' h => (hyE E' h).ne) (fun E' h => (h4 _ _ (hE E' h) (hq E' h)).1) (h5 _ (hq _ hl)).1 (h5 _ (hq _ hr)).2
  have h7 := (h4 _ _ (hE E' hE') (hq E' hE')).2.switch hG hv ha h hγ hc.1 (hyE E' hE').ne rfl
  simp only [add_sub_cancel, hyE E' hE', ite_true, h6, h2, ht] at h7
  exact ⟨E', _, by linarith [hE'.1], h7⟩

/-- The energy with phase `t` splits into two energies with phases `t` and `t + π` if the potential of the new vertex is close to it. -/
theorem Cond.split (hG : G.Loopless) {S : Finset V} {v : V} (hv : v ∉ S) {D : V → ℝ} {a : E → ℝ} (ha : ∀ e, 0 < a e)
    (hγ : ∃ γ, G.src γ = v ∧ G.tgt γ ∈ S) {E₀ t : ℝ} {m₀ : Darts E} (h : G.Cond S D a E₀ m₀)
    (ht : G.phase (par S D a E₀) m₀ = t) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      (∃ E' m', E' < E₀ ∧ G.Cond (insert v S) (Function.update D v (E₀ + d)) (G.scaleR v c a) E' m' ∧
        G.phase (par (insert v S) (Function.update D v (E₀ + d)) (G.scaleR v c a) E') m' = t) ∧
      ∃ E' m', E₀ < E' ∧ G.Cond (insert v S) (Function.update D v (E₀ + d)) (G.scaleR v c a) E' m' ∧
        G.phase (par (insert v S) (Function.update D v (E₀ + d)) (G.scaleR v c a) E') m' = t + Real.pi := by
  obtain ⟨N, h1, h2, ⟨ρ, hρ, h3⟩, ⟨σ, hσ, h3'⟩⟩ := h.exists_near hv ha hγ
  obtain ⟨δ, hδ, -, η, hη, h4, h5⟩ := exists_box h1 h3 hρ one_pos
  obtain ⟨r, hr, h6⟩ := sign_of_hasDerivAt h3' hσ
  simp only [zero_sub, zero_add] at h6
  obtain ⟨Q, hQ0, hQ⟩ := exists_between (lt_min hη hr)
  have hQη := hQ.trans_le (min_le_left _ _)
  have hQr := hQ.trans_le (min_le_right _ _)
  set f : ℝ × ℝ → ℝ := fun x => G.phase (homPar S v D a x) (N x) with hf
  have h7 : ContinuousAt (fun E' => f (E', -Q)) E₀ := by
    have := (h4 E₀ (-Q) (by simpa using hδ.le) (by rw [abs_neg, abs_of_pos hQ0]; exact hQη.le)).1
    exact this.comp (f := fun E' : ℝ => (E', -Q)) (by fun_prop)
  obtain ⟨κ, hκ, h8⟩ := Metric.eventually_nhds_iff.1 (h7.eventually (gt_mem_nhds (h6 Q hQ0 hQr).1))
  have hdpos : 0 < min (δ / 2) (κ / 2) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hdpos] with d hd
  have hd1 : 2 * d < δ := by linarith [hd.2.trans_le (min_le_left _ _)]
  have hd2 : 2 * d < κ := by linarith [hd.2.trans_le (min_le_right _ _)]
  have hd0 := hd.1
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hQ0 hd0)] with c hc
  have hc0 := hc.1
  have hcQ : c / Q < d := (div_lt_iff₀ hQ0).2 (by linarith [hc.2])
  have hcQ0 : 0 < c / Q := div_pos hc0 hQ0
  constructor
  · have hyE (E' : ℝ) (hE : E' ∈ Icc (E₀ - δ) E₀) : d ≤ E₀ + d - E' := by linarith [hE.2]
    have hq0 (E' : ℝ) (hE : E' ∈ Icc (E₀ - δ) E₀) : 0 < c / (E₀ + d - E') := div_pos hc0 (hd0.trans_le (hyE E' hE))
    have hq (E' : ℝ) (hE : E' ∈ Icc (E₀ - δ) E₀) : c / (E₀ + d - E') < Q := by
      rw [div_lt_iff₀ (hd0.trans_le (hyE E' hE))]
      exact hc.2.trans_le (mul_le_mul_of_nonneg_left (hyE E' hE) hQ0.le)
    have hq' (E' : ℝ) (hE : E' ∈ Icc (E₀ - δ) E₀) : |c / (E₀ + d - E')| ≤ η := by
      rw [abs_of_pos (hq0 E' hE)]; exact ((hq E' hE).trans hQη).le
    have hE (E' : ℝ) (hE : E' ∈ Icc (E₀ - δ) E₀) : |E' - E₀| ≤ δ := abs_le.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have hl : E₀ - δ ∈ Icc (E₀ - δ) E₀ := ⟨le_rfl, by linarith⟩
    have hrr : E₀ ∈ Icc (E₀ - δ) E₀ := ⟨by linarith, le_rfl⟩
    have h9 := (h6 _ (hq0 _ hrr) ((hq _ hrr).trans hQr)).2
    obtain ⟨E', hE', h10⟩ := exists_on_curve (f := f) (c := c) (y₀ := E₀ + d) (by linarith)
      (fun E' h => (hd0.trans_le (hyE E' h)).ne') (fun E' h => (h4 _ _ (hE E' h) (hq' E' h)).1) (h5 _ (hq' _ hl)).1 h9
    have h11 := (h4 _ _ (hE E' hE') (hq' E' hE')).2.switch hG hv ha h hγ hc0 (hd0.trans_le (hyE E' hE')).ne' rfl
    have h12 : ¬ E₀ + d - E' < 0 := (hd0.trans_le (hyE E' hE')).le.not_gt
    simp only [hf] at h10
    simp only [add_sub_cancel, h12, ite_false, h10, h2, ht, add_zero] at h11
    refine ⟨E', _, lt_of_le_of_ne hE'.2 ?_, h11⟩
    rintro rfl
    exact h9.ne' h10
  · have hyE (E' : ℝ) (hE : E' ∈ Icc (E₀ + d + c / Q) (E₀ + δ)) : E₀ + d - E' ≤ -(c / Q) := by linarith [hE.1]
    have hy0 (E' : ℝ) (hE : E' ∈ Icc (E₀ + d + c / Q) (E₀ + δ)) : E₀ + d - E' < 0 := by linarith [hyE E' hE]
    have hq' (E' : ℝ) (hE : E' ∈ Icc (E₀ + d + c / Q) (E₀ + δ)) : |c / (E₀ + d - E')| ≤ η := by
      rw [abs_div, abs_of_pos hc0, abs_of_neg (hy0 E' hE), div_le_iff₀ (neg_pos.2 (hy0 E' hE))]
      have h9 : c / Q ≤ -(E₀ + d - E') := by linarith [hyE E' hE]
      calc c = Q * (c / Q) := by field_simp
        _ ≤ η * (c / Q) := mul_le_mul_of_nonneg_right hQη.le hcQ0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left h9 hη.le
    have hE (E' : ℝ) (hE : E' ∈ Icc (E₀ + d + c / Q) (E₀ + δ)) : |E' - E₀| ≤ δ :=
      abs_le.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have hle : E₀ + d + c / Q ≤ E₀ + δ := by linarith
    have hrr : E₀ + δ ∈ Icc (E₀ + d + c / Q) (E₀ + δ) := ⟨hle, le_rfl⟩
    have h9 : f (E₀ + d + c / Q, c / (E₀ + d - (E₀ + d + c / Q))) < f (E₀, 0) := by
      have h13 : c / (E₀ + d - (E₀ + d + c / Q)) = -Q := by
        rw [sub_add_cancel_left, div_neg, div_div_cancel₀ hc0.ne']
      rw [h13]
      refine h8 ?_
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨E', hE', h10⟩ := exists_on_curve (f := f) (c := c) (y₀ := E₀ + d) hle
      (fun E' h => (hy0 E' h).ne) (fun E' h => (h4 _ _ (hE E' h) (hq' E' h)).1) h9 (h5 _ (hq' _ hrr)).2
    have h11 := (h4 _ _ (hE E' hE') (hq' E' hE')).2.switch hG hv ha h hγ hc0 (hy0 E' hE').ne rfl
    simp only [hf] at h10
    simp only [add_sub_cancel, hy0 E' hE', ite_true, h10, h2, ht] at h11
    exact ⟨E', _, by linarith [hE'.1], h11⟩

/-- The induction step. -/
theorem Cert.insert (hG : G.Loopless) {S : Finset V} {v : V} (hv : v ∉ S) (hS : 2 ≤ S.card)
    (hγ : ∃ γ, G.src γ = v ∧ G.tgt γ ∈ S) (h : ∃ D a, (∀ e, 0 < a e) ∧ G.Cert S D a) :
    ∃ D a, (∀ e, 0 < a e) ∧ G.Cert (insert v S) D a := by
  obtain ⟨D, a, ha, En, h1, h2⟩ := h
  obtain ⟨m₁, h3, h4⟩ := h1 1 le_rfl (by omega)
  have h5 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.Ico 2 S.card, En 1 + d < En j := by
    refine (Finset.eventually_all _).2 fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (h2 j hj.1 hj.2))] with d hd
    linarith [hd.2]
  obtain ⟨d, h6, h7, hd⟩ := ((h3.split hG hv ha hγ h4).and (h5.and self_mem_nhdsWithin)).exists
  have h8 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.Ico 2 S.card, ∃ E' m', En 1 + d < E' ∧
      G.Cond (Insert.insert v S) (Function.update D v (En 1 + d)) (G.scaleR v c a) E' m' ∧
      G.phase (par (Insert.insert v S) (Function.update D v (En 1 + d)) (G.scaleR v c a) E') m' = j * Real.pi + Real.pi := by
    refine (Finset.eventually_all _).2 fun j hj => ?_
    have h9 := h7 j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨m, h10, h11⟩ := h1 j (by omega) hj.2
    exact h10.persist hG hv ha hγ h11 h9
  obtain ⟨c, ⟨h9, h10⟩, h11, hc⟩ := (h6.and (h8.and self_mem_nhdsWithin)).exists
  have hd0 : 0 < d := hd
  have h12 : ∀ j, 1 ≤ j → j < (Insert.insert v S).card → ∃ E' m',
      G.Cond (Insert.insert v S) (Function.update D v (En 1 + d)) (G.scaleR v c a) E' m' ∧
      G.phase (par (Insert.insert v S) (Function.update D v (En 1 + d)) (G.scaleR v c a) E') m' = j * Real.pi ∧
      (j = 1 → E' < En 1) ∧ (2 ≤ j → En 1 < E') := by
    intro j hj1 hj2
    rw [Finset.card_insert_of_notMem hv] at hj2
    rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | hj3
    · obtain ⟨E', m', h13, h14, h15⟩ := h9
      exact ⟨E', m', h14, h15, fun _ => h13, fun h => by omega⟩
    · obtain ⟨E', m', h13, h14, h15⟩ := h10
      exact ⟨E', m', h14, by rw [h15]; push_cast; ring, fun h => by omega, fun _ => h13⟩
    · obtain ⟨E', m', h13, h14, h15⟩ := h11 (j - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      refine ⟨E', m', h14, ?_, fun h => by omega, fun _ => by linarith⟩
      rw [h15, Nat.cast_sub hj1]; push_cast; ring
  choose! En' m' h13 h14 h15 h16 using h12
  have hcard : (Insert.insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hv
  refine ⟨_, _, scaleR_pos hc ha, En', fun j h17 h18 => ⟨m' j, h13 j h17 h18, h14 j h17 h18⟩, fun j h17 h18 => ?_⟩
  exact (h15 1 le_rfl (by omega) rfl).trans (h16 j (by omega) h18 h17)

/-- From a certificate for some part of a connected graph to a certificate for the whole graph. -/
theorem Cert.extend (hG : G.Loopless)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S)
    {S : Finset V} (hS : 2 ≤ S.card) (h : ∃ D a, (∀ e, 0 < a e) ∧ G.Cert S D a) :
    ∃ D a, (∀ e, 0 < a e) ∧ G.Cert Finset.univ D a := by
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card V - S.card := ⟨_, rfl⟩
  induction n generalizing S with
  | zero =>
    have h1 : S = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ]
      exact le_antisymm (Finset.card_le_univ S) (by omega)
    rwa [h1] at h
  | succ n ih =>
    have h1 : S ≠ Finset.univ := by rintro rfl; simp at hn
    obtain ⟨γ, h2, h3⟩ := hconn S (Finset.card_pos.1 (by omega)) h1
    have h4 := Finset.card_insert_of_notMem h2
    exact ih (by omega) (Cert.insert hG h2 hS ⟨γ, rfl, h3⟩ h) (by omega)

end Multigraph

end JacobiGaps
