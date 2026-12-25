import JacobiGaps.Cond

/-!
# Conducting energies are stable

Near a conducting energy the solution continues to all nearby potentials, weights and energies, and the phase grows with the energy.
-/

open Complex Filter Topology

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [Fintype E]

/-- The parameters for `S` as a function of the potentials, the squared weights and the energy. -/
noncomputable def _root_.JacobiGaps.parQ (S : Finset V) (q : ((V → ℝ) × (E → ℝ)) × ℂ) : Par V E := par S q.1.1 q.1.2 q.2

omit [Fintype E] in
theorem _root_.JacobiGaps.continuous_parQ (S : Finset V) : Continuous (parQ S : ((V → ℝ) × (E → ℝ)) × ℂ → Par V E) := by
  unfold parQ par
  refine Continuous.prodMk (continuous_pi fun u => ?_) (Continuous.prodMk continuous_const (continuous_pi fun e => ?_))
  · by_cases h : u ∈ S <;> simp only [h, ite_true, ite_false] <;> fun_prop
  · fun_prop

theorem _root_.JacobiGaps.neg_im_neg_one_div' (ζ : ℂ) : -(-1 / ζ).im = -ζ.im / normSq ζ := by
  rw [neg_div, Complex.neg_im, neg_neg, one_div, Complex.inv_im]

variable [Fintype V]

/-- The properties of the solution near a conducting energy with solution `m₀`. -/
structure Good (G : Multigraph V E) (S : Finset V) (m₀ : Darts E) (q : ((V → ℝ) × (E → ℝ)) × ℂ) (m : Darts E) : Prop where
  sys : G.Sys (parQ S q) m
  nondeg : G.Nondeg (parQ S q) m
  dens : ∀ u ∈ S, (G.zeta (parQ S q) m u).im < 0
  pos : ∀ γ, 0 < (m₀ γ).im → 0 < (m γ).im
  slit : G.Slit (parQ S q) m

variable [DecidableEq E]

/-- The branch of solutions through a conducting energy. -/
theorem Cond.exists_branch {S : Finset V} {D : V → ℝ} {a : E → ℝ} {E₀ : ℝ} {m₀ : Darts E} (h : G.Cond S D a E₀ m₀)
    (hS : S.Nonempty) : ∃ N : ((V → ℝ) × (E → ℝ)) × ℂ → Darts E, N ((D, a), E₀) = m₀ ∧
      (∀ᶠ q in 𝓝 ((D, a), (E₀ : ℂ)), ContinuousAt N q ∧ ContinuousAt (fun q => G.phase (parQ S q) (N q)) q ∧ G.Good S m₀ q (N q)) ∧
      ∃ ρ > 0, HasDerivAt (fun x : ℝ => G.phase (parQ S ((D, a), (x : ℂ))) (N ((D, a), (x : ℂ)))) ρ E₀ := by
  obtain ⟨M, hM0, hMd, hMc, hMs, -⟩ := h.sys.exists_branch h.nondeg
  have h0 : parQ S ((D, a), (E₀ : ℂ)) = par S D a E₀ := rfl
  have hc : Tendsto (parQ S) (𝓝 ((D, a), (E₀ : ℂ))) (𝓝 (par S D a E₀)) := (continuous_parQ S).tendsto _
  have hNc : Tendsto (fun x => (parQ S x, M (parQ S x))) (𝓝 ((D, a), (E₀ : ℂ))) (𝓝 (par S D a E₀, m₀)) := by
    have h1 : Tendsto M (𝓝 (par S D a E₀)) (𝓝 m₀) := by
      have := hMd.continuousAt.tendsto; rwa [hM0] at this
    exact hc.prodMk_nhds (h1.comp hc)
  have hslit := eventually_slit (q := (par S D a E₀, m₀)) h.slit
  have hpos (γ : E × Bool) (h1 : 0 < (m₀ γ).im) :
      ∀ᶠ q : Par V E × Darts E in 𝓝 (par S D a E₀, m₀), 0 < (q.2 γ).im := by
    have : Continuous fun q : Par V E × Darts E => (q.2 γ).im := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds h1)
  have hdens (u : V) (h1 : u ∈ S) :
      ∀ᶠ q : Par V E × Darts E in 𝓝 (par S D a E₀, m₀), (G.zeta q.1 q.2 u).im < 0 := by
    have : Continuous fun q : Par V E × Darts E => (G.zeta q.1 q.2 u).im := by unfold zeta outSum; fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (h.dens u h1))
  refine ⟨fun x => M (parQ S x), by simp only [h0, hM0], ?_, ?_⟩
  · filter_upwards [hc.eventually hMc, hc.eventually hMs, hNc.eventually hslit,
      hNc.eventually (eventually_all.2 fun γ => eventually_imp_distrib_left.2 (hpos γ)),
      hNc.eventually (eventually_all.2 fun u => eventually_imp_distrib_left.2 (hdens u))] with x h1 h2 h3 h4 h5
    have h7 : ContinuousAt (fun x => M (parQ S x)) x := h1.comp (continuous_parQ S).continuousAt
    refine ⟨h7, ?_, h2.1, h2.2, h5, h4, h3⟩
    have h6 : ContinuousAt (fun x => (parQ S x, M (parQ S x))) x := (continuous_parQ S).continuousAt.prodMk h7
    exact ContinuousAt.comp (g := fun q : Par V E × Darts E => G.phase q.1 q.2)
      (f := fun x => (parQ S x, M (parQ S x))) (continuousAt_phase h3) h6
  · have h1 : HasDerivAt (fun x : ℝ => (parQ S ((D, a), (x : ℂ)) : Par V E)) ((fun u => if u ∈ S then -1 else 0), 0, 0) E₀ := by
      refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun u => ?_) (HasDerivAt.prodMk (hasDerivAt_const _ _)
        (hasDerivAt_const E₀ (fun e => (a e : ℂ)) :))
      by_cases h2 : u ∈ S
      · simpa [h2] using (Complex.ofRealCLM.hasDerivAt (x := E₀)).const_sub (D u : ℂ)
      · simpa [h2] using hasDerivAt_const E₀ (1 : ℂ)
    have h2 : HasDerivAt (fun x : ℝ => M (parQ S ((D, a), (x : ℂ))))
        ((fderiv ℂ M (par S D a E₀)) ((fun u => if u ∈ S then -1 else 0), 0, 0)) E₀ := by
      have h3 : HasFDerivAt M ((fderiv ℂ M (par S D a E₀)).restrictScalars ℝ) (parQ S ((D, a), (E₀ : ℂ))) := by
        rw [h0]; exact hMd.hasFDerivAt.restrictScalars ℝ
      exact h3.comp_hasDerivAt E₀ h1
    have h4 := hasDerivAt_phase (G := G) (p := fun x : ℝ => parQ S ((D, a), (x : ℂ))) (fun u => hasDerivAt_pi.1 h1.fst u)
      (fun u => hasDerivAt_pi.1 h1.snd.fst u) (fun _ => rfl) (fun γ => hasDerivAt_pi.1 h2 γ)
      (by simp only [h0, hM0]; exact h.sys) (by simp only [h0, hM0]; exact h.slit)
    refine ⟨_, ?_, h4⟩
    simp only [h0, hM0, Pi.zero_apply, zero_mul, sub_zero]
    obtain ⟨v, hv⟩ := hS
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun u _ => ?_) ⟨v, Finset.mem_univ _, ?_⟩
    · by_cases h6 : u ∈ S
      · simp only [h6, ite_true, neg_im_neg_one_div']
        exact div_nonneg (neg_nonneg.2 (h.dens u h6).le) (normSq_nonneg _)
      · simp [h6]
    · simp only [hv, ite_true, neg_im_neg_one_div']
      refine div_pos (neg_pos.2 (h.dens _ hv)) (normSq_pos.2 fun h7 => ?_)
      have := h.dens _ hv
      rw [h7] at this; exact lt_irrefl _ this

theorem _root_.JacobiGaps.sign_near {g : ℝ → ℝ} {ρ x₀ : ℝ} (h : HasDerivAt g ρ x₀) (hρ : 0 < ρ) :
    ∃ r > 0, ∀ t, 0 < t → t < r → g (x₀ - t) < g x₀ ∧ g x₀ < g (x₀ + t) := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 h
  have h2 := h1.eventually (lt_mem_nhds hρ)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨r, hr, h3⟩ := h2
  refine ⟨r, hr, fun t ht0 htr => ⟨?_, ?_⟩⟩
  · have h4 := h3 (y := x₀ - t) (by simpa [Real.dist_eq, abs_of_pos ht0] using htr) (by simp [ht0.ne'])
    rw [slope_def_field, div_pos_iff] at h4
    rcases h4 with h4 | h4 <;> linarith [h4.1, h4.2]
  · have h4 := h3 (y := x₀ + t) (by simpa [Real.dist_eq, abs_of_pos ht0] using htr) (by simp [ht0.ne'])
    rw [slope_def_field, div_pos_iff] at h4
    rcases h4 with h4 | h4 <;> linarith [h4.1, h4.2]

/-- On a small interval of energies around a conducting energy the branch exists for all nearby parameters, and the phase passes the value at
the conducting energy. -/
theorem Cond.window {S : Finset V} {D : V → ℝ} {a : E → ℝ} {E₀ : ℝ} {m₀ : Darts E} (h : G.Cond S D a E₀ m₀) (hS : S.Nonempty) :
    ∃ N : ((V → ℝ) × (E → ℝ)) × ℂ → Darts E, ∃ r > 0, ∀ δ, 0 < δ → δ < r → ∀ᶠ θ in 𝓝 (D, a),
      (∀ x : ℝ, |x - E₀| ≤ δ → ∀ᶠ q in 𝓝 (θ, (x : ℂ)), ContinuousAt N q ∧ ContinuousAt (fun q => G.phase (parQ S q) (N q)) q ∧
        G.Good S m₀ q (N q)) ∧
      G.phase (parQ S (θ, ((E₀ - δ : ℝ) : ℂ))) (N (θ, ((E₀ - δ : ℝ) : ℂ))) < G.phase (par S D a E₀) m₀ ∧
      G.phase (par S D a E₀) m₀ < G.phase (parQ S (θ, ((E₀ + δ : ℝ) : ℂ))) (N (θ, ((E₀ + δ : ℝ) : ℂ))) := by
  obtain ⟨N, hN0, hN, ρ, hρ, hd⟩ := h.exists_branch hS
  obtain ⟨r₁, hr₁, h1⟩ := sign_near hd hρ
  have h2 := eventually_eventually_nhds.2 hN
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h2
  obtain ⟨pa, hpa, pb, hpb, h3⟩ := h2
  have h4 : ∀ᶠ x : ℝ in 𝓝 E₀, pb x := Complex.continuous_ofReal.continuousAt.eventually hpb
  obtain ⟨r₂, hr₂, h5⟩ := Metric.eventually_nhds_iff.1 h4
  have h0 : G.phase (parQ S ((D, a), (E₀ : ℂ))) (N ((D, a), (E₀ : ℂ))) = G.phase (par S D a E₀) m₀ := by rw [hN0]; rfl
  refine ⟨N, min r₁ r₂, lt_min hr₁ hr₂, fun δ hδ0 hδ => ?_⟩
  have hδ1 := hδ.trans_le (min_le_left _ _)
  have hδ2 := hδ.trans_le (min_le_right _ _)
  have h6 (x : ℝ) (hx : |x - E₀| ≤ δ) : pb x := h5 (by rw [Real.dist_eq]; exact hx.trans_lt hδ2)
  have h7 (x : ℝ) (hx : |x - E₀| ≤ δ) : Tendsto (fun θ => G.phase (parQ S (θ, (x : ℂ))) (N (θ, (x : ℂ)))) (𝓝 (D, a))
      (𝓝 (G.phase (parQ S ((D, a), (x : ℂ))) (N ((D, a), (x : ℂ))))) := by
    have h8 := (h3 (hpa.self_of_nhds) (h6 x hx)).self_of_nhds.2.1
    have h9 : ContinuousAt (fun θ : (V → ℝ) × (E → ℝ) => (θ, (x : ℂ))) (D, a) := by fun_prop
    exact ContinuousAt.comp (g := fun q => G.phase (parQ S q) (N q)) (f := fun θ : (V → ℝ) × (E → ℝ) => (θ, (x : ℂ))) h8 h9
  have h8 := h1 δ hδ0 hδ1
  rw [h0] at h8
  filter_upwards [hpa, (h7 (E₀ - δ) (by simp [abs_of_pos hδ0])).eventually (gt_mem_nhds h8.1),
    (h7 (E₀ + δ) (by simp [abs_of_pos hδ0])).eventually (lt_mem_nhds h8.2)] with θ h9 h10 h11
  exact ⟨fun x hx => h3 h9 (h6 x hx), h10, h11⟩

end JacobiGaps.Multigraph
