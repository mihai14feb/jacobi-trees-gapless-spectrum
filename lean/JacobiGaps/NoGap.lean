import JacobiGaps.Gaps

/-!
# Counting gaps, and certificates for a spectrum without gaps
-/

open Complex Filter Topology Set

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] {v₀ : V} {D : V → ℝ} {w : E → ℝ}

theorem res_eventually (hG : G.Loopless) {x : ℝ} (hx : x ∉ spectrum ℝ (G.jacobi v₀ D w)) (i : G.Cover v₀) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, res (G.jacobi v₀ D w) (x + y * I) (unitVec i) i = (G.physZ D (fun e => w e ^ 2) (x + y * I) i.proj)⁻¹ := by
  filter_upwards [eventually_resolventSet hx, self_mem_nhdsWithin] with y h2 h3
  obtain ⟨ψ, h4, -, h5, -⟩ := green_eq (D := D) (w := w) hG (im_pos_of_pos x (y := y) h3) i
  rw [← res_unique h2 h4, h5]

/-- The diagonal entries of the resolvent only depend on the projection to the finite graph. -/
theorem res_proj (hG : G.Loopless) {x : ℝ} (hx : x ∉ spectrum ℝ (G.jacobi v₀ D w)) {i j : G.Cover v₀} (h : i.proj = j.proj) :
    res (G.jacobi v₀ D w) x (unitVec i) i = res (G.jacobi v₀ D w) x (unitVec j) j := by
  refine tendsto_nhds_unique (tendsto_res hx (unitVec i) i) ((tendsto_res hx (unitVec j) j).congr' ?_)
  filter_upwards [res_eventually hG hx i, res_eventually hG hx j] with y h1 h2
  rw [h1, h2, h]

theorem not_same_label (hG : G.Loopless) {x₁ x₂ t s : ℝ} (hs : s ∈ spectrum ℝ (G.jacobi v₀ D w)) (h1 : x₁ < s) (h2 : s < x₂)
    (ht1 : Tendsto (fun y => G.physPhase D (fun e => w e ^ 2) y x₁) (𝓝[>] 0) (𝓝 t))
    (ht2 : Tendsto (fun y => G.physPhase D (fun e => w e ^ 2) y x₂) (𝓝[>] 0) (𝓝 t)) : False := by
  have h3 := ht2.sub ht1
  rw [sub_self] at h3
  exact Set.disjoint_left.1 (disjoint_of_phase (v₀ := v₀) hG h3) ⟨h1, h2⟩ hs

/-- Every bounded gap has a label between `1` and `n - 1`. -/
theorem gap_label (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S)
    (hG : G.Loopless) (hw : ∀ e, w e ≠ 0) {p : ℝ × ℝ} (hp : p ∈ gaps (spectrum ℝ (G.jacobi v₀ D w))) :
    ∃ x ∈ Ioo p.1 p.2, ∃ k ∈ Finset.Icc 1 (Fintype.card V - 1),
      Tendsto (fun y => G.physPhase D (fun e => w e ^ 2) y x) (𝓝[>] 0) (𝓝 ((k : ℕ) * Real.pi)) := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  choose ℓ hℓ using exists_lift (v₀ := v₀) hconn
  obtain ⟨x, hx, h1⟩ := exists_res_ne_zero (jacobi_isSelfAdjoint (G := G) (v₀ := v₀) D w) hp1 hp4 (u := fun v => unitVec (ℓ v))
    fun v => unitVec_ne_zero _
  have hxσ : x ∉ spectrum ℝ (G.jacobi v₀ D w) := Set.disjoint_left.1 hp4 hx
  have h2 (i : G.Cover v₀) : res (G.jacobi v₀ D w) x (unitVec i) i ≠ 0 := by
    rw [res_proj hG hxσ (i := i) (j := ℓ i.proj) (hℓ _).symm, ← inner_unitVec]
    exact h1 i.proj
  obtain ⟨k, hk⟩ := exists_label hconn hG hw hxσ h2
  have hπ := Real.pi_pos
  have h3 : (0 : ℝ) ≤ k * Real.pi := ge_of_tendsto hk (by filter_upwards [self_mem_nhdsWithin] with y hy using physPhase_nonneg hy x)
  have h4 : (k : ℝ) * Real.pi ≤ Fintype.card V * Real.pi :=
    le_of_tendsto hk (by filter_upwards [self_mem_nhdsWithin] with y hy using physPhase_le hy x)
  have h5 : (0 : ℤ) ≤ k := by exact_mod_cast nonneg_of_mul_nonneg_left h3 hπ
  have h6 : k ≤ Fintype.card V := by exact_mod_cast le_of_mul_le_mul_right h4 hπ
  have h7 : k ≠ 0 := by
    rintro rfl
    refine not_same_label (v₀ := v₀) (x₁ := p.1 - 1) hG hp2 (by linarith) hx.1 ?_ hk
    simp only [Int.cast_zero, zero_mul] at hk ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy using physPhase_nonneg hy _
    · filter_upwards [self_mem_nhdsWithin] with y hy using monotone_physPhase hy (by linarith [hx.1])
  have h8 : k ≠ Fintype.card V := by
    rintro rfl
    refine not_same_label (v₀ := v₀) (x₂ := p.2 + 1) hG hp3 hx.2 (by linarith) hk ?_
    simp only [Int.cast_natCast] at hk ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy using monotone_physPhase hy (by linarith [hx.2])
    · filter_upwards [self_mem_nhdsWithin] with y hy using physPhase_le hy _
  lift k to ℕ using h5
  refine ⟨x, hx, k, Finset.mem_Icc.2 ⟨?_, ?_⟩, by simpa using hk⟩
  · exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => h7 (by rw [h]; rfl)
  · have h9 : k ≤ Fintype.card V := by exact_mod_cast h6
    have h10 : k ≠ Fintype.card V := fun h => h8 (by rw [h])
    omega

/-- There are at most `n - 1` bounded gaps. -/
theorem encard_gaps_le (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S)
    (hG : G.Loopless) (hw : ∀ e, w e ≠ 0) : (gaps (spectrum ℝ (G.jacobi v₀ D w))).encard ≤ (Fintype.card V - 1 : ℕ) := by
  classical
  have h1 := fun p : gaps (spectrum ℝ (G.jacobi v₀ D w)) => gap_label hconn hG hw p.2
  choose x hx k hk hl using h1
  have h2 : Function.Injective k := by
    intro p q hpq
    by_contra h
    have h3 := hl p; have h4 := hl q
    rw [← hpq] at h4
    rcases gaps_disjoint p.2 q.2 (fun h' => h (Subtype.ext h')) with h5 | h5
    · exact not_same_label (v₀ := v₀) hG p.2.2.2.1 (hx p).2 (h5.trans_lt (hx q).1) h3 h4
    · exact not_same_label (v₀ := v₀) hG q.2.2.2.1 (hx q).2 (h5.trans_lt (hx p).1) h4 h3
  have h3 : (Set.range k).encard ≤ ((Finset.Icc 1 (Fintype.card V - 1) : Finset ℕ) : Set ℕ).encard :=
    Set.encard_le_encard (by rintro _ ⟨p, rfl⟩; exact hk p)
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [← Set.image_univ, h2.encard_image, Set.encard_univ]; rfl

/-- Near a conducting energy with phase `t`, no gap has the label `t`. -/
theorem Cond.not_label (hG : G.Loopless) {E₀ : ℝ} {m₀ : Darts E} (h : G.Cond Finset.univ D (fun e => w e ^ 2) E₀ m₀) :
    ∀ᶠ θ in 𝓝 (D, w), ∀ x, x ∉ spectrum ℝ (G.jacobi v₀ θ.1 θ.2) →
      ¬ Tendsto (fun y => G.physPhase θ.1 (fun e => θ.2 e ^ 2) y x) (𝓝[>] 0)
        (𝓝 (G.phase (par Finset.univ D (fun e => w e ^ 2) E₀) m₀)) := by
  obtain ⟨N, r, hr, hN⟩ := h.window ⟨v₀, Finset.mem_univ _⟩
  have h1 : Continuous fun θ : (V → ℝ) × (E → ℝ) => (θ.1, fun e => θ.2 e ^ 2) := by fun_prop
  have h2 := h1.tendsto (D, w)
  filter_upwards [h2.eventually (hN (r / 2) (half_pos hr) (half_lt_self hr))] with θ hθ x hx hlim
  obtain ⟨h3, h4, h5⟩ := hθ
  set θ' : (V → ℝ) × (E → ℝ) := (θ.1, fun e => θ.2 e ^ 2) with hθ'
  have hline (x : ℝ) : Tendsto (fun y : ℝ => (θ', (x : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (θ', (x : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_line x)
  have hphys (x : ℝ) (hx : |x - E₀| ≤ r / 2) : ∀ᶠ y : ℝ in 𝓝[>] 0, N (θ', (x : ℂ) + y * I) = G.phys θ.1 (fun e => θ.2 e ^ 2) (x + y * I) := by
    filter_upwards [(hline x).eventually (h3 x hx), self_mem_nhdsWithin] with y h6 hy
    refine phys_of_pos_or_acc (sq_nonneg' θ.2) (im_pos_of_pos x hy) h6.2.2.sys fun γ => ?_
    exact (h.pos γ (Finset.mem_univ _)).imp (h6.2.2.pos γ) id
  have hph (x : ℝ) (hx : |x - E₀| ≤ r / 2) : Tendsto (fun y => G.physPhase θ.1 (fun e => θ.2 e ^ 2) y x) (𝓝[>] 0)
      (𝓝 (G.phase (parQ Finset.univ (θ', (x : ℂ))) (N (θ', (x : ℂ))))) := by
    refine Tendsto.congr' ?_ ((h3 x hx).self_of_nhds.2.1.tendsto.comp (hline x))
    filter_upwards [hphys x hx] with y hy
    simp only [Function.comp_apply, physPhase]
    rw [hy]; rfl
  have hr2 : |r / 2| = r / 2 := abs_of_pos (half_pos hr)
  by_cases h6 : |x - E₀| ≤ r / 2
  · have h7 := (h3 x h6).self_of_nhds
    have h8 : Tendsto (fun y : ℝ => G.physZ θ.1 (fun e => θ.2 e ^ 2) (x + y * I) v₀) (𝓝[>] 0)
        (𝓝 (G.zeta (parQ Finset.univ (θ', (x : ℂ))) (N (θ', (x : ℂ))) v₀)) := by
      have h9 : Continuous fun q : Par V E × Darts E => G.zeta q.1 q.2 v₀ := by unfold zeta outSum; fun_prop
      have h10 : ContinuousAt (fun q => (parQ Finset.univ q, N q)) (θ', (x : ℂ)) :=
        (continuous_parQ (V := V) (E := E) Finset.univ).continuousAt.prodMk h7.1
      refine Tendsto.congr' ?_ ((h9.continuousAt.tendsto.comp h10.tendsto).comp (hline x))
      filter_upwards [hphys x h6] with y hy
      simp only [Function.comp_apply, physZ]
      rw [hy]; rfl
    have h9 := h7.2.2.dens v₀ (Finset.mem_univ _)
    have h10 : G.zeta (parQ Finset.univ (θ', (x : ℂ))) (N (θ', (x : ℂ))) v₀ ≠ 0 := fun h => by
      rw [h] at h9; exact lt_irrefl _ h9
    have h11 := tendsto_res hx (unitVec (Cover.root G v₀)) (Cover.root G v₀)
    have h12 := tendsto_nhds_unique (h11.congr' (res_eventually hG hx (Cover.root G v₀))) (h8.inv₀ h10)
    have h13 := res_inner_im (jacobi_isSelfAdjoint (G := G) (v₀ := v₀) θ.1 θ.2) (mem_resolventSet_ofReal.2 hx) (unitVec (Cover.root G v₀))
    rw [inner_unitVec, h12, Complex.inv_im] at h13
    exact (div_pos (neg_pos.2 h9) (normSq_pos.2 h10)).ne' h13
  · rw [not_le, lt_abs] at h6
    rcases h6 with h6 | h6
    · refine absurd (le_of_tendsto_of_tendsto (hph (E₀ + r / 2) (by simp [hr2])) hlim ?_) (not_le.2 h5)
      filter_upwards [self_mem_nhdsWithin] with y hy using monotone_physPhase hy (by linarith)
    · refine absurd (le_of_tendsto_of_tendsto hlim (hph (E₀ - r / 2) (by simp [hr2])) ?_) (not_le.2 h4)
      filter_upwards [self_mem_nhdsWithin] with y hy using monotone_physPhase hy (by linarith)

/-- A certificate for the whole graph gives an open set of parameters for which the spectrum is an interval. -/
theorem Cond.eventually_no_gap (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S)
    (hG : G.Loopless) (hw : ∀ e, 0 < w e)
    (h : ∀ j : ℕ, 1 ≤ j → j < Fintype.card V → ∃ E₀ m, G.Cond Finset.univ D (fun e => w e ^ 2) E₀ m ∧
      G.phase (par Finset.univ D (fun e => w e ^ 2) E₀) m = j * Real.pi) :
    ∀ᶠ θ in 𝓝 (D, w), (∀ e, 0 < θ.2 e) ∧ gaps (spectrum ℝ (G.jacobi v₀ θ.1 θ.2)) = ∅ := by
  have h1 : ∀ᶠ θ : (V → ℝ) × (E → ℝ) in 𝓝 (D, w), ∀ e, 0 < θ.2 e := by
    refine eventually_all.2 fun e => ?_
    have : Continuous fun θ : (V → ℝ) × (E → ℝ) => θ.2 e := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds (hw e))
  have h2 : ∀ᶠ θ in 𝓝 (D, w), ∀ j ∈ Finset.Icc 1 (Fintype.card V - 1), ∀ x, x ∉ spectrum ℝ (G.jacobi v₀ θ.1 θ.2) →
      ¬ Tendsto (fun y => G.physPhase θ.1 (fun e => θ.2 e ^ 2) y x) (𝓝[>] 0) (𝓝 ((j : ℕ) * Real.pi)) := by
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
    obtain ⟨E₀, m, h3, h4⟩ := h j hj1 (by omega)
    rw [← h4]
    exact h3.not_label hG
  filter_upwards [h1, h2] with θ h3 h4
  refine ⟨h3, Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_⟩
  obtain ⟨x, hx, k, hk, hl⟩ := gap_label hconn hG (fun e => (h3 e).ne') hp
  exact h4 k hk x (Set.disjoint_left.1 hp.2.2.2 hx) hl

end JacobiGaps.Multigraph
