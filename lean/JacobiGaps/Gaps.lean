import JacobiGaps.Label
import JacobiGaps.Window

/-!
# At most `n - 1` gaps, and certificates for no gap
-/

open Complex Filter Topology Set

namespace JacobiGaps

/-- The bounded gaps of a set of real numbers: the maximal intervals without points of the set, between two points of the set. -/
def gaps (σ : Set ℝ) : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.1 ∈ σ ∧ p.2 ∈ σ ∧ Disjoint (Ioo p.1 p.2) σ}

theorem ordConnected_of_gaps {σ : Set ℝ} (hσ : IsClosed σ) (h : gaps σ = ∅) : σ.OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  by_contra hzσ
  have h1 : (σ ∩ Iic z).Nonempty := ⟨x, hx, hz.1⟩
  have h2 : (σ ∩ Ici z).Nonempty := ⟨y, hy, hz.2⟩
  have hb1 : BddAbove (σ ∩ Iic z) := ⟨z, fun t ht => ht.2⟩
  have hb2 : BddBelow (σ ∩ Ici z) := ⟨z, fun t ht => ht.2⟩
  have h3 := (hσ.inter isClosed_Iic).csSup_mem h1 hb1
  have h4 := (hσ.inter isClosed_Ici).csInf_mem h2 hb2
  have h5 : sSup (σ ∩ Iic z) < z := lt_of_le_of_ne h3.2 fun h => hzσ (h ▸ h3.1)
  have h6 : z < sInf (σ ∩ Ici z) := lt_of_le_of_ne h4.2 fun h => hzσ (h ▸ h4.1)
  have h7 : ((sSup (σ ∩ Iic z), sInf (σ ∩ Ici z)) : ℝ × ℝ) ∈ gaps σ := by
    refine ⟨h5.trans h6, h3.1, h4.1, Set.disjoint_left.2 fun t ht htσ => ?_⟩
    rcases le_total t z with h8 | h8
    · exact absurd (le_csSup hb1 ⟨htσ, h8⟩) (not_le.2 ht.1)
    · exact absurd (csInf_le hb2 ⟨htσ, h8⟩) (not_le.2 ht.2)
  rw [h] at h7; exact h7

theorem gaps_disjoint {σ : Set ℝ} {p q : ℝ × ℝ} (hp : p ∈ gaps σ) (hq : q ∈ gaps σ) (h : p ≠ q) : p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  by_contra h1
  push Not at h1
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  have a1 : ¬ (p.1 < q.1) := fun h2 => Set.disjoint_left.1 hp4 ⟨h2, h1.1⟩ hq2
  have a2 : ¬ (q.1 < p.1) := fun h2 => Set.disjoint_left.1 hq4 ⟨h2, h1.2⟩ hp2
  have a3 : p.1 = q.1 := le_antisymm (not_lt.1 a2) (not_lt.1 a1)
  have b1 : ¬ (p.2 < q.2) := fun h2 => Set.disjoint_left.1 hq4 ⟨h1.1, h2⟩ hp3
  have b2 : ¬ (q.2 < p.2) := fun h2 => Set.disjoint_left.1 hp4 ⟨h1.2, h2⟩ hq3
  exact h (Prod.ext a3 (le_antisymm (not_lt.1 b2) (not_lt.1 b1)))

namespace Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] {v₀ : V} {D : V → ℝ} {w : E → ℝ}

theorem phys_mul_physZ {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {z : ℂ} (hz : 0 < z.im) (γ : E × Bool) :
    G.phys D a z γ * G.physZ D a z (G.tgt γ) = kap (par Finset.univ D a z) (G.phys D a z) γ.1 := by
  have h1 := (phys_sys (G := G) (D := D) ha hz).zeta_mul γ
  have h2 : (par Finset.univ D a z).2.1 (G.tgt γ) = 1 := by simp [par]
  rw [h2, one_mul] at h1
  exact h1

theorem kap_phys_arg {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {z : ℂ} (hz : 0 < z.im) (e : E) :
    (kap (par Finset.univ D a z) (G.phys D a z) e).arg = (G.phys D a z (e, true)).arg + (G.physZ D a z (G.snd e)).arg := by
  have h2 : kap (par Finset.univ D a z) (G.phys D a z) e = G.phys D a z (e, true) * G.physZ D a z (G.snd e) :=
    (phys_mul_physZ ha hz (e, true)).symm
  rw [h2]
  have h3 := phys_im (G := G) (D := D) ha hz (e, true)
  have h4 := physZ_im_neg (G := G) (D := D) ha hz (G.snd e)
  have h5 := Complex.arg_nonneg_iff.2 h3.le
  have h6 := Complex.arg_neg_iff.2 h4
  have h7 := Complex.neg_pi_lt_arg (G.physZ D a z (G.snd e))
  have h8 := Complex.arg_le_pi (G.phys D a z (e, true))
  exact Complex.arg_mul (fun h => by rw [h] at h3; exact lt_irrefl _ h3) (physZ_ne_zero ha hz _) ⟨by linarith, by linarith⟩

theorem physPhase_eq {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {x y : ℝ} (hy : 0 < y) :
    G.physPhase D a y x = -∑ v, (G.physZ D a (x + y * I) v).arg +
      ∑ e, ((G.phys D a (x + y * I) (e, true)).arg + (G.physZ D a (x + y * I) (G.snd e)).arg) := by
  rw [physPhase, phase]
  congr 1
  exact Finset.sum_congr rfl fun e _ => kap_phys_arg ha (im_pos_of_pos x hy) e

theorem norm_phys_le {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {z : ℂ} (hz : 0 < z.im) (γ : E × Bool) : ‖G.phys D a z γ‖ * z.im ≤ 1 := by
  have h1 := (phys_sys (G := G) (D := D) ha hz).im (Finset.mem_univ (G.tgt γ))
  have h2 := phys_im (G := G) (D := D) ha hz γ
  have h3 : 0 ≤ ∑ γ' with G.src γ' = G.tgt γ ∧ γ' ≠ rev γ, a γ'.1 * (G.phys D a z γ').im :=
    Finset.sum_nonneg fun γ' _ => mul_nonneg (ha _) (phys_im ha hz _).le
  have h4 := Complex.im_le_norm (G.phys D a z γ)
  rw [Complex.normSq_eq_norm_sq] at h1
  have h5 : 0 < ‖G.phys D a z γ‖ := h2.trans_le h4
  have h6 : ‖G.phys D a z γ‖ ^ 2 * z.im ≤ ‖G.phys D a z γ‖ := by nlinarith [sq_nonneg ‖G.phys D a z γ‖, mul_nonneg (sq_nonneg ‖G.phys D a z γ‖) h3]
  nlinarith

/-- The denominators divided by the energy. -/
theorem tendsto_physZ_div {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {y : ℝ} (hy : 0 < y) {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0))
    (h0 : ∀ᶠ x in l, x ≠ 0) (v : V) : Tendsto (fun x : ℝ => G.physZ D a (x + y * I) v / x) l (𝓝 (-1)) := by
  have hz (x : ℝ) := im_pos_of_pos x hy
  have h1 (γ : E × Bool) : Tendsto (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ) * G.phys D a (x + y * I) γ) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun x : ℝ => |x⁻¹| * (1 / y)) l (𝓝 0) := by simpa using (hl.abs).mul_const (1 / y)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h3 := norm_phys_le (G := G) (D := D) ha (hz x) γ
    rw [show ((x : ℂ) + y * I).im = y by simp] at h3
    rwa [le_div_iff₀ hy]
  have h2 : Tendsto (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ) * (D v - y * I) - 1 - ∑ γ with G.src γ = v, (a γ.1 : ℂ) * (((x⁻¹ : ℝ) : ℂ) * G.phys D a (x + y * I) γ))
      l (𝓝 (((0 : ℝ) : ℂ) * (D v - y * I) - 1 - ∑ γ with G.src γ = v, (a γ.1 : ℂ) * 0)) :=
    ((((Complex.continuous_ofReal.tendsto _).comp hl).mul_const _).sub_const 1).sub
      (tendsto_finsetSum _ fun γ _ => (h1 γ).const_mul _)
  have h3 : ((0 : ℝ) : ℂ) * (D v - y * I) - 1 - ∑ γ with G.src γ = v, (a γ.1 : ℂ) * 0 = -1 := by simp
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [h0] with x hx
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  rw [physZ_eq, outSum, sub_div, Finset.sum_div]
  congr 1
  · push_cast; field_simp; ring
  · refine Finset.sum_congr rfl fun γ _ => ?_
    push_cast; field_simp

theorem tendsto_kap {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {y : ℝ} (hy : 0 < y) {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0))
    (h0 : ∀ᶠ x in l, x ≠ 0) (e : E) :
    Tendsto (fun x : ℝ => (kap (par Finset.univ D a (x + y * I)) (G.phys D a (x + y * I)) e).arg) l (𝓝 0) := by
  have hz (x : ℝ) := im_pos_of_pos x hy
  have h1 (γ : E × Bool) : Tendsto (fun x : ℝ => G.phys D a (x + y * I) γ) l (𝓝 0) := by
    -- `m γ = κ / ζ` with bounded `κ`
    have h2 := tendsto_physZ_div (G := G) (D := D) ha hy hl h0 (G.tgt γ)
    have h3 : Tendsto (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ) * (G.physZ D a (x + y * I) (G.tgt γ) / x)⁻¹) l (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto _).comp hl).mul (h2.inv₀ (by norm_num))
      simpa [Function.comp_def] using this
    rw [tendsto_zero_iff_norm_tendsto_zero] at h3 ⊢
    have h4 := h3.const_mul (1 + a γ.1 * (1 / y) * (1 / y))
    rw [mul_zero] at h4
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h4
    filter_upwards [h0] with x hx
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    have h6 : G.phys D a (x + y * I) γ = kap (par Finset.univ D a (x + y * I)) (G.phys D a (x + y * I)) γ.1 *
        (((x⁻¹ : ℝ) : ℂ) * (G.physZ D a (x + y * I) (G.tgt γ) / x)⁻¹) := by
      have h7 : ((x⁻¹ : ℝ) : ℂ) * (G.physZ D a (x + y * I) (G.tgt γ) / x)⁻¹ = (G.physZ D a (x + y * I) (G.tgt γ))⁻¹ := by
        push_cast; rw [inv_div]; field_simp
      rw [h7, eq_mul_inv_iff_mul_eq₀ (physZ_ne_zero ha (hz x) _)]
      exact phys_mul_physZ ha (hz x) γ
    rw [h6, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hb (γ : E × Bool) : ‖G.phys D a (x + y * I) γ‖ ≤ 1 / y := by
      have h3 := norm_phys_le (G := G) (D := D) ha (hz x) γ
      rw [show ((x : ℂ) + y * I).im = y by simp] at h3
      rwa [le_div_iff₀ hy]
    rw [kap]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have h8 : ‖(par Finset.univ D a (x + y * I)).2.2 γ.1‖ = a γ.1 := by
      simp [par, abs_of_nonneg (ha _)]
    rw [h8]
    have h9 := hb (γ.1, true)
    have h10 := hb (γ.1, false)
    gcongr
    · exact mul_nonneg (ha _) (by positivity)
    · exact ha _
  have h2 : Tendsto (fun x : ℝ => kap (par Finset.univ D a (x + y * I)) (G.phys D a (x + y * I)) e) l (𝓝 (1 - a e * 0 * 0)) :=
    (((h1 (e, true)).const_mul (a e : ℂ)).mul (h1 (e, false))).const_sub 1
  have h3 : (1 : ℂ) - a e * 0 * 0 = 1 := by ring
  rw [h3] at h2
  have h4 := (Complex.continuousAt_arg (x := 1) (by simp)).tendsto.comp h2
  rwa [Complex.arg_one] at h4

theorem tendsto_physPhase_atBot {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {y : ℝ} (hy : 0 < y) :
    Tendsto (G.physPhase D a y) atBot (𝓝 0) := by
  have h1 (v : V) : Tendsto (fun x : ℝ => (G.physZ D a (x + y * I) v).arg) atBot (𝓝 0) := by
    have h2 := (tendsto_physZ_div (G := G) (D := D) ha hy tendsto_inv_atBot_zero (eventually_ne_atBot 0) v).neg
    rw [neg_neg] at h2
    have h3 := (Complex.continuousAt_arg (x := 1) (by simp)).tendsto.comp h2
    rw [Complex.arg_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with x hx
    simp only [Function.comp_apply]
    have h4 : -(G.physZ D a (x + y * I) v / x) = (((-x)⁻¹ : ℝ) : ℂ) * G.physZ D a (x + y * I) v := by
      push_cast; rw [inv_neg]; ring
    rw [h4, Complex.arg_real_mul _ (inv_pos.2 (neg_pos.2 hx))]
  have h2 : Tendsto (G.physPhase D a y) atBot (𝓝 (-∑ _v : V, (0 : ℝ) + ∑ _e : E, (0 : ℝ))) :=
    (tendsto_finsetSum _ fun v _ => h1 v).neg.add
      (tendsto_finsetSum _ fun e _ => tendsto_kap (G := G) (D := D) ha hy tendsto_inv_atBot_zero (eventually_ne_atBot 0) e)
  simpa using h2

theorem tendsto_physPhase_atTop {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) {y : ℝ} (hy : 0 < y) :
    Tendsto (G.physPhase D a y) atTop (𝓝 (Fintype.card V * Real.pi)) := by
  have h1 (v : V) : Tendsto (fun x : ℝ => (G.physZ D a (x + y * I) v).arg) atTop (𝓝 (-Real.pi)) := by
    have h2 := tendsto_physZ_div (G := G) (D := D) ha hy tendsto_inv_atTop_zero (eventually_ne_atTop 0) v
    have h2' : Tendsto (fun x : ℝ => G.physZ D a (x + y * I) v / x) atTop (𝓝 ((-1 : ℝ) : ℂ)) := by simpa using h2
    have h5 (x : ℝ) : G.physZ D a (x + y * I) v / x = ((x⁻¹ : ℝ) : ℂ) * G.physZ D a (x + y * I) v := by
      push_cast; ring
    have h3 := tendsto_arg_neg (by norm_num) h2' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [h5, Complex.im_ofReal_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.2 hx) (physZ_im_neg ha (im_pos_of_pos x hy) v))
    simp only [show ((-1 : ℝ) < 0) by norm_num, ite_true] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [h5, Complex.arg_real_mul _ (inv_pos.2 hx)]
  have h2 : Tendsto (G.physPhase D a y) atTop (𝓝 (-∑ _v : V, (-Real.pi) + ∑ _e : E, (0 : ℝ))) :=
    (tendsto_finsetSum _ fun v _ => h1 v).neg.add
      (tendsto_finsetSum _ fun e _ => tendsto_kap (G := G) (D := D) ha hy tendsto_inv_atTop_zero (eventually_ne_atTop 0) e)
  simpa using h2

theorem physPhase_nonneg {y : ℝ} (hy : 0 < y) (x : ℝ) : 0 ≤ G.physPhase D (fun e => w e ^ 2) y x :=
  (monotone_physPhase hy).le_of_tendsto (tendsto_physPhase_atBot (sq_nonneg' w) hy) x

theorem physPhase_le {y : ℝ} (hy : 0 < y) (x : ℝ) : G.physPhase D (fun e => w e ^ 2) y x ≤ Fintype.card V * Real.pi :=
  (monotone_physPhase hy).ge_of_tendsto (tendsto_physPhase_atTop (sq_nonneg' w) hy) x

/-- At an energy outside the spectrum where no diagonal Green function vanishes the phase tends to a multiple of `π`. -/
theorem exists_label (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S)
    (hG : G.Loopless) (hw : ∀ e, w e ≠ 0) {x : ℝ} (hx : x ∉ spectrum ℝ (G.jacobi v₀ D w))
    (h0 : ∀ i : G.Cover v₀, res (G.jacobi v₀ D w) x (unitVec i) i ≠ 0) :
    ∃ k : ℤ, Tendsto (fun y => G.physPhase D (fun e => w e ^ 2) y x) (𝓝[>] 0) (𝓝 (k * Real.pi)) := by
  obtain ⟨c, μ, hc, hμ, hcZ, hμZ, -, -⟩ := exists_limits hconn hG hw hx h0
  have h1 (v : V) := tendsto_arg_neg (hc v) (hcZ v) (by
    filter_upwards [self_mem_nhdsWithin] with y hy using physZ_im_neg (sq_nonneg' w) (im_pos_of_pos x hy) v)
  have h2 (γ : E × Bool) := tendsto_arg_pos (hμ γ) (hμZ γ) (by
    filter_upwards [self_mem_nhdsWithin] with y hy using phys_im (sq_nonneg' w) (im_pos_of_pos x hy) γ)
  refine ⟨∑ v, (if c v < 0 then 1 else 0) + ∑ e, ((if μ (e, true) < 0 then 1 else 0) - if c (G.snd e) < 0 then 1 else 0), ?_⟩
  have h3 := (tendsto_finsetSum Finset.univ fun v _ => h1 v).neg.add
    (tendsto_finsetSum Finset.univ fun e _ => (h2 (e, true)).add (h1 (G.snd e)))
  have h4 : (-∑ v, (if c v < 0 then -Real.pi else 0) + ∑ e, ((if μ (e, true) < 0 then Real.pi else 0) +
      if c (G.snd e) < 0 then -Real.pi else 0)) =
      ((∑ v, (if c v < 0 then 1 else 0) + ∑ e, ((if μ (e, true) < 0 then 1 else 0) - if c (G.snd e) < 0 then 1 else 0) : ℤ) : ℝ) * Real.pi := by
    push_cast
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      split <;> simp
    · refine Finset.sum_congr rfl fun e _ => ?_
      split <;> split <;> simp
  rw [← h4]
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (physPhase_eq (sq_nonneg' w) hy).symm

end Multigraph

end JacobiGaps
