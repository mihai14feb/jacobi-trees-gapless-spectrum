import JacobiGaps.ApexGeneric

/-!
# Exactly `n - 1` gaps for a dense set of parameters
-/

open Finset Filter Topology
open scoped InnerProductSpace

namespace JacobiGaps

/-- Transport along a bijection as a unitary map. -/
noncomputable def L2.mapEquiv {I J : Type*} (f : I ≃ J) : L2 I ≃ₗᵢ[ℂ] L2 J where
  toFun := L2.map f
  invFun := L2.map f.symm
  left_inv ψ := by ext i; simp [L2.map_apply]
  right_inv ψ := by ext i; simp [L2.map_apply]
  map_add' ψ φ := by ext i; simp [L2.map_apply]
  map_smul' c ψ := by ext i; simp [L2.map_apply]
  norm_map' ψ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (L2.norm_map f ψ)

theorem L2.mapEquiv_apply {I J : Type*} (f : I ≃ J) (ψ : L2 I) (j : J) : L2.mapEquiv f ψ j = ψ (f.symm j) := rfl

theorem L2.mapEquiv_symm_apply {I J : Type*} (f : I ≃ J) (ψ : L2 J) (i : I) : (L2.mapEquiv f).symm ψ i = ψ (f i) := rfl

/-- The spectrum is invariant under a unitary map. -/
theorem spectrum_conj {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) : spectrum ℝ (U.conjStarAlgEquiv T) = spectrum ℝ T := by
  ext t
  rw [← not_iff_not, ← mem_resolventSet_ofReal, ← mem_resolventSet_ofReal, ← not_iff_not]
  change (t : ℂ) ∈ spectrum ℂ _ ↔ (t : ℂ) ∈ spectrum ℂ _
  rw [AlgEquiv.spectrum_eq U.conjStarAlgEquiv T (R := ℂ)]

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {h : V} [Fintype E] [Fintype V]

theorem spectrum_reroot {v₀ : V} (D : V → ℝ) (w : E → ℝ) (x : G.Cover v₀) :
    spectrum ℝ (G.jacobi x.proj D w) = spectrum ℝ (G.jacobi v₀ D w) := by
  set U := L2.mapEquiv (Cover.reroot x) with hU
  have h1 : U.conjStarAlgEquiv (G.jacobi x.proj D w) = G.jacobi v₀ D w := by
    ext ψ y
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hU, L2.mapEquiv_apply, jacobi_apply, jacobi_apply]
    simp only [L2.mapEquiv_symm_apply, Cover.proj_reroot_symm, Cover.reroot_step, Equiv.apply_symm_apply]
  rw [← h1]; exact (spectrum_conj U _).symm

/-- The spectrum does not depend on the base point. -/
theorem spectrum_base (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S) (v₀ v₁ : V) (D : V → ℝ)
    (w : E → ℝ) : spectrum ℝ (G.jacobi v₀ D w) = spectrum ℝ (G.jacobi v₁ D w) := by
  obtain ⟨x, hx⟩ := exists_lift (v₀ := v₁) hconn v₀
  subst hx
  exact spectrum_reroot D w x

/-- Next to every parameter there is one with exactly `n - 1` gaps. -/
theorem exists_exact (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S) (hG : G.Loopless)
    (hc : ¬ G.HasCycleAvoiding h) (D₀ : V → ℝ) {w₀ : E → ℝ} (hw₀ : ∀ e, 0 < w₀ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : V → ℝ, ∃ w : E → ℝ, (∀ v, |D v - D₀ v| < ε) ∧ (∀ e, |w e - w₀ e| < ε) ∧ (∀ e, 0 < w e) ∧
      (gaps (spectrum ℝ (G.jacobi h D w))).encard = (Fintype.card V - 1 : ℕ) := by
  classical
  obtain ⟨D₁, hD₁, hgood⟩ := exists_good (h := h) hG hc w₀ D₀ hε
  obtain ⟨χ, μ, he, ho, hcm⟩ := exists_eigen (G.adjA D₁ w₀) (adjA_symm D₁ w₀) (univ.erase h)
  have hinj := hgood.injective he ho
  have h0 (i) : ∃ v, χ i v ≠ 0 := by
    by_contra h1; push Not at h1
    have := ho i i; simp [h1] at this
  have hport (i) := exists_port hconn hw₀ hgood (he i) (h0 i)
  obtain ⟨w', hw', hw'ε, hgen⟩ := exists_weights_generic (c := fun i (γ : G.Port h) => χ i γ.v) hport (w := fun γ => w₀ γ.1)
    (fun γ => hw₀ γ.1) hε
  set w : E → ℝ := fun e => if h1 : G.Inc e h then w' ⟨e, h1⟩ else w₀ e with hw
  have hwP (γ : G.Port h) : w γ.1 = w' γ := by rw [hw]; exact dite_eq_left γ.2
  have hw0 (e : E) : 0 < w e := by
    by_cases h1 : G.Inc e h
    · rw [hwP ⟨e, h1⟩]; exact hw' _
    · rw [hw]; simp only [h1, dite_false]; exact hw₀ e
  have hwε (e : E) : |w e - w₀ e| < ε := by
    by_cases h1 : G.Inc e h
    · rw [hwP ⟨e, h1⟩]; exact hw'ε ⟨e, h1⟩
    · rw [hw]; simp only [h1, dite_false]; simpa using hε
  -- the poles
  have hpole (i) : ∃ t : ℝ, ∀ D : V → ℝ, (∀ i, Eig (G.adjA D w) (univ.erase h) (μ i) (χ i)) → D h ≠ t →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ L : ℝ, ∃ ω > 0, ∀ ε, 0 < ε → ε < ω →
        (∀ v₀, μ i + σ * ε ∉ spectrum ℝ (G.jacobi v₀ D w)) ∧ ∀ ψ : L2 (G.Cover h),
          G.jacobi h D w ψ - ((μ i + σ * ε : ℝ) : ℂ) • ψ = unitVec (Cover.root G h) →
            L * ‖ψ (Cover.root G h)‖ ^ 2 ≤ σ * (ψ (Cover.root G h)).re := by
    obtain ⟨γ₀, hγ₀⟩ := hport i
    have : Nonempty (G.Port h) := ⟨γ₀⟩
    refine near_pole hG hc w hcm i (fun j hj => hinj.ne hj) ⟨γ₀, mul_ne_zero (hw0 _).ne' hγ₀⟩ fun q => ?_
    simp only [hwP]; exact hgen i q
  choose t ht using hpole
  obtain ⟨d, hd, hdε⟩ := exists_close (Set.finite_range t) (D₀ h) hε
  set D := Function.update D₁ h d with hD
  have heig (i) : Eig (G.adjA D w) (univ.erase h) (μ i) (χ i) := (he i).congr fun x hx y hy => by
    have hxh := (mem_erase.1 hx).1
    have hyh := (mem_erase.1 hy).1
    rw [hD, adjA_update D₁ w h d fun h1 => hxh h1.1]
    unfold adjA
    congr 1
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : G.Joins e x y
    · have h2 : ¬ G.Inc e h := fun h2 => by
        rcases h1.pair (joins_other h2) with h3 | h3
        · exact hxh h3.1
        · exact hyh h3.2
      rw [ite_eq_left h1, ite_eq_left h1, hw]; simp only [h2, dite_false]
    · rw [ite_eq_right h1, ite_eq_right h1]
  have hDh : D h = d := Function.update_self ..
  refine ⟨D, w, fun v => ?_, hwε, hw0, le_antisymm (encard_gaps_le hconn hG fun e => (hw0 e).ne') ?_⟩
  · by_cases hv : v = h
    · rw [hv, hDh]; exact hdε
    · rw [hD, Function.update_of_ne hv]; exact hD₁ v
  have hcard : (univ.erase h).card = Fintype.card V - 1 := by rw [card_erase_of_mem (mem_univ h), card_univ]
  have hT := jacobi_isSelfAdjoint (G := G) (v₀ := h) D w
  refine le_trans (le_of_eq (congrArg _ (hcard.symm.trans (Fintype.card_of_subtype (univ.erase h) fun _ => Iff.rfl).symm)))
    (card_le_encard_gaps hT (unitVec_ne_zero (Cover.root G h)) hinj fun i => ?_)
  obtain ⟨σ, hσ, h2⟩ := ht i D heig (by rw [hDh]; exact fun h1 => hd ⟨i, h1.symm⟩)
  refine ⟨σ, hσ, fun L => ?_⟩
  obtain ⟨ω, hω, h3⟩ := h2 L
  refine ⟨ω, hω, fun ε hε hεω => ?_⟩
  obtain ⟨h4, h5⟩ := h3 ε hε hεω
  refine ⟨h4 h, ?_⟩
  have h6 := mem_resolventSet_ofReal.2 (h4 h)
  have h7 := h5 _ (res_apply h6 (unitVec (Cover.root G h)))
  have h8 := res_inner_im hT h6 (unitVec (Cover.root G h))
  have h9 : ‖res (G.jacobi h D w) ((μ i + σ * ε : ℝ) : ℂ) (unitVec (Cover.root G h)) (Cover.root G h)‖ ^ 2 =
      gfun (G.jacobi h D w) (unitVec (Cover.root G h)) (μ i + σ * ε) ^ 2 := by
    rw [gfun, ← inner_unitVec, Complex.sq_norm, Complex.normSq_apply, h8]; ring
  rw [h9] at h7
  rw [gfun, inner_unitVec] at h7 ⊢
  exact h7

end Multigraph

end JacobiGaps
