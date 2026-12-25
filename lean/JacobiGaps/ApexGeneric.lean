import JacobiGaps.ApexPole
import JacobiGaps.Forest
import JacobiGaps.Generic
import JacobiGaps.Count
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Generic parameters: `n - 1` gaps are dense
-/

open Finset Filter Topology

namespace JacobiGaps

/-- Generic positive weights: no term is half of the sum of the squares. -/
theorem exists_weights_generic {P ι : Type*} [Fintype P] [DecidableEq P] [Finite ι] {c : ι → P → ℝ} (hc : ∀ i, ∃ γ, c i γ ≠ 0) {w : P → ℝ}
    (hw : ∀ γ, 0 < w γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w' : P → ℝ, (∀ γ, 0 < w' γ) ∧ (∀ γ, |w' γ - w γ| < ε) ∧ ∀ i q, 2 * (w' q * c i q) ^ 2 ≠ ∑ γ, (w' γ * c i γ) ^ 2 := by
  set F : ι → P → (P → ℝ) → ℝ := fun i q u => 2 * (u q * c i q ^ 2) - ∑ γ, u γ * c i γ ^ 2 with hF
  have hFc (i q) : Continuous (F i q) := by simp only [hF]; fun_prop
  have h1 (i q) : Dense {u : P → ℝ | F i q u ≠ 0} := by
    obtain ⟨γ₀, h0⟩ := hc i
    intro u
    set e : P → ℝ := Pi.single γ₀ 1 with he
    have h2 (s : ℝ) : F i q (u + s • e) = F i q u + s * F i q e := by
      simp only [hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sub, mul_sum]
      rw [show ∑ γ, s * e γ * c i γ ^ 2 = ∑ γ, s * (e γ * c i γ ^ 2) from sum_congr rfl fun γ _ => by ring]
      ring
    have h3 : F i q e ≠ 0 := by
      have h4 : ∑ γ, e γ * c i γ ^ 2 = c i γ₀ ^ 2 := by
        rw [sum_eq_single γ₀ (fun γ _ hγ => by rw [he, Pi.single_eq_of_ne hγ, zero_mul]) (by simp), he, Pi.single_eq_same, one_mul]
      have h5 : c i γ₀ ^ 2 ≠ 0 := pow_ne_zero 2 h0
      simp only [hF, h4]
      by_cases hq : q = γ₀
      · rw [hq, he, Pi.single_eq_same]; intro h6; exact h5 (by linarith)
      · rw [he, Pi.single_eq_of_ne hq]; intro h6; exact h5 (by linarith)
    have h4 : Tendsto (fun s : ℝ => u + s • e) (𝓝[≠] 0) (𝓝 u) := by
      have : Tendsto (fun s : ℝ => u + s • e) (𝓝 0) (𝓝 (u + (0 : ℝ) • e)) := Continuous.tendsto (by fun_prop) 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h4 ?_
    by_cases h5 : F i q u = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [h2, h5, zero_add]; exact mul_ne_zero hs h3
    · have h6 : ∀ᶠ s in 𝓝 (0 : ℝ), F i q (u + s • e) ≠ 0 :=
        ((hFc i q).comp (by fun_prop : Continuous fun s : ℝ => u + s • e)).continuousAt.eventually_ne (by simpa using h5)
      exact h6.filter_mono nhdsWithin_le_nhds
  have h2 : Dense (⋂ x : ι × P, {u : P → ℝ | F x.1 x.2 u ≠ 0}) :=
    dense_iInter_of_isOpen (fun x => isOpen_ne_fun (hFc _ _) continuous_const) fun x => h1 x.1 x.2
  have h3 : ∀ᶠ u in 𝓝 (fun γ => w γ ^ 2), ∀ γ, 0 < u γ ∧ |Real.sqrt (u γ) - w γ| < ε := by
    refine eventually_all.2 fun γ => ?_
    have h4 : Continuous fun u : P → ℝ => u γ := continuous_apply γ
    refine (h4.continuousAt.eventually (lt_mem_nhds (pow_pos (hw γ) 2))).and ?_
    have h5 : Continuous fun u : P → ℝ => |Real.sqrt (u γ) - w γ| := by fun_prop
    exact h5.continuousAt.eventually (gt_mem_nhds (by simpa [Real.sqrt_sq (hw γ).le] using hε))
  obtain ⟨u, hu, hu'⟩ := h2.inter_nhds_nonempty h3
  refine ⟨fun γ => Real.sqrt (u γ), fun γ => Real.sqrt_pos.2 (hu' γ).1, fun γ => (hu' γ).2, fun i q => ?_⟩
  have h4 : F i q u ≠ 0 := Set.mem_iInter.1 hu (i, q)
  simp only [mul_pow, Real.sq_sqrt (hu' _).1.le]
  exact fun h5 => h4 (sub_eq_zero.2 h5)

/-- Outside a finite set there are numbers next to every number. -/
theorem exists_close {Z : Set ℝ} (hZ : Z.Finite) (x : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ y, y ∉ Z ∧ |y - x| < ε := by
  have h1 : (Set.Ioo (x - ε) (x + ε) \ Z).Nonempty := ((Set.Ioo_infinite (by linarith)).sdiff hZ).nonempty
  obtain ⟨y, hy, hyZ⟩ := h1
  exact ⟨y, hyZ, abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {h : V} [Fintype E] [Fintype V]

omit [DecidableEq E] [Fintype V] in
theorem adjA_update (D : V → ℝ) (w : E → ℝ) (v : V) (d : ℝ) {x y : V} (hxy : ¬ (x = v ∧ y = v)) :
    G.adjA (Function.update D v d) w x y = G.adjA D w x y := by
  unfold adjA
  congr 1
  by_cases h1 : x = y
  · rw [ite_eq_left h1, ite_eq_left h1, Function.update_of_ne (fun h2 => hxy ⟨h1.trans h2, h2⟩ : y ≠ v)]
  · rw [ite_eq_right h1, ite_eq_right h1]

omit [DecidableEq E] [Fintype V] in
theorem adjA_self (hG : G.Loopless) (D : V → ℝ) (w : E → ℝ) (v : V) : G.adjA D w v v = D v := by
  unfold adjA
  rw [ite_eq_left rfl, sum_eq_zero, add_zero]
  intro e _
  refine ite_eq_right fun h1 => hG e ?_
  rcases h1 with h1 | h1 <;> exact h1.1.trans h1.2.symm

omit [DecidableEq E] [Fintype V] in
theorem exists_joins_of_adjA {D : V → ℝ} {w : E → ℝ} {x y : V} (hxy : x ≠ y) (h1 : G.adjA D w x y ≠ 0) : ∃ e, G.Joins e x y := by
  by_contra h2
  push Not at h2
  exact h1 (by unfold adjA; simp [hxy, h2])

omit [DecidableEq E] [Fintype V] in
theorem adjA_pos {D : V → ℝ} {w : E → ℝ} (hw : ∀ e, 0 < w e) {x y : V} (hxy : x ≠ y) {e : E} (he : G.Joins e x y) : 0 < G.adjA D w x y := by
  unfold adjA
  rw [ite_eq_right hxy, zero_add]
  refine sum_pos' (fun e _ => by split; exacts [(hw e).le, le_rfl]) ⟨e, mem_univ e, by rw [ite_eq_left he]; exact hw e⟩

omit [DecidableEq E] in
/-- A small change of the potential makes the eigenvectors of the forest generic. -/
theorem exists_good (hG : G.Loopless) (hc : ¬ G.HasCycleAvoiding h) (w : E → ℝ) (D₀ : V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : V → ℝ, (∀ v, |D v - D₀ v| < ε) ∧ EigGood (G.adjA D w) (univ.erase h) := by
  refine (forest_induction (p := fun S => ∃ D : V → ℝ, (∀ v, |D v - D₀ v| < ε) ∧ EigGood (G.adjA D w) S) hG hc
    ⟨D₀, fun v => by simpa using hε, good_empty _⟩ ?_)
  rintro S v hv hu ⟨D, hD, hS⟩
  have hne {x : V} (hx : x ∈ S) : v ≠ x := fun h1 => hv (h1 ▸ hx)
  obtain ⟨Z, hZ, hgood⟩ := good_insert (adjA_symm D w) hS hv fun x hx y hy hvx hvy => by
    obtain ⟨e, he⟩ := exists_joins_of_adjA (hne hx) hvx
    obtain ⟨e', he'⟩ := exists_joins_of_adjA (hne hy) hvy
    obtain rfl := hu e e' x y hx hy he he'
    exact he.unique he'
  obtain ⟨d, hd, hdε⟩ := exists_close hZ (D₀ v) hε
  refine ⟨Function.update D v d, fun x => ?_, hgood _ (fun x y => adjA_update D w v d) ?_⟩
  · by_cases hx : x = v
    · rw [hx, Function.update_self]; exact hdε
    · rw [Function.update_of_ne hx]; exact hD x
  · rw [adjA_self hG, Function.update_self]; exact hd

omit [DecidableEq E] in
/-- The support of an eigenvector contains a neighbour of `h`. -/
theorem exists_port (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S)
    {D : V → ℝ} {w : E → ℝ} (hw : ∀ e, 0 < w e) (hS : EigGood (G.adjA D w) (univ.erase h)) {lam : ℝ} {f : V → ℝ}
    (hf : Eig (G.adjA D w) (univ.erase h) lam f) (h0 : ∃ v, f v ≠ 0) : ∃ γ : G.Port h, f γ.v ≠ 0 := by
  obtain ⟨v, hv⟩ := h0
  obtain ⟨γ, h1, h2⟩ := hconn (univ.filter fun v => f v ≠ 0) ⟨v, by simpa using hv⟩ fun h1 => by
    have := h1 ▸ mem_univ h
    exact (mem_filter.1 this).2 (hf.1 h (by simp))
  simp only [mem_filter, mem_univ, true_and, not_not] at h1 h2
  have h3 : G.Joins γ.1 (G.src γ) (G.tgt γ) := by
    unfold src tgt; rcases γ with ⟨e, _ | _⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  by_cases h4 : G.src γ = h
  · refine ⟨⟨γ.1, h4 ▸ h3.inc⟩, ?_⟩
    have h5 : Port.v (⟨γ.1, h4 ▸ h3.inc⟩ : G.Port h) = G.tgt γ := (Port.joins (⟨γ.1, h4 ▸ h3.inc⟩ : G.Port h)).unique (h4 ▸ h3)
    rwa [h5]
  · exfalso
    have h5 : G.src γ ≠ G.tgt γ := fun h6 => h2 (h6 ▸ h1)
    have h6 : G.tgt γ ≠ h := fun h6 => h2 (by rw [h6]; exact hf.1 h (by simp))
    exact h2 ((hS lam f hf ⟨v, hv⟩).2 _ (by simp [h4]) _ (by simp [h6]) (adjA_pos hw h5 h3).ne' h1)

end Multigraph

end JacobiGaps
