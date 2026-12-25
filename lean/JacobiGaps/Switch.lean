import JacobiGaps.Cond

/-!
# Adding a vertex to a conducting set, local part

Near a conducting energy `E₀` of `S` the equations have a solution that depends on the energy `E` and on the parameter `q = r v` of a
new vertex `v`. The phase grows in both variables. For `q ≠ 0` the solution is conducting for `insert v S`.
-/

open Complex Filter Topology

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [Fintype E]

/-- The parameters for `S` with `r v = q`. The argument is the pair `(energy, q)`. -/
noncomputable def _root_.JacobiGaps.homPar (S : Finset V) (v : V) (D : V → ℝ) (a : E → ℝ) (x : ℝ × ℝ) : Par V E :=
  ((par S D a x.1).1, Function.update (par S D a x.1).2.1 v (x.2 : ℂ), (par S D a x.1).2.2)

omit [Fintype E] in
theorem _root_.JacobiGaps.homPar_zero {S : Finset V} {v : V} (hv : v ∉ S) (D : V → ℝ) (a : E → ℝ) (E₀ : ℝ) :
    homPar S v D a (E₀, 0) = par S D a E₀ := by
  unfold homPar
  refine Prod.ext rfl (Prod.ext (funext fun u => ?_) rfl)
  by_cases h : u = v
  · subst h; simp [par, hv]
  · simp [h]

theorem _root_.JacobiGaps.neg_im_neg_one_div (ζ : ℂ) : -(-1 / ζ).im = -ζ.im / normSq ζ := by
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]; ring

/-- The properties of the solution near a conducting energy. -/
structure Near (G : Multigraph V E) [Fintype V] (S : Finset V) (v : V) (D : V → ℝ) (a : E → ℝ) (m₀ : Darts E)
    (x : ℝ × ℝ) (m : Darts E) : Prop where
  sys : G.Sys (homPar S v D a x) m
  nondeg : G.Nondeg (homPar S v D a x) m
  dens : ∀ u ∈ S, (G.zeta (homPar S v D a x) m u).im < 0
  out : ∀ γ, G.src γ = v → G.tgt γ ∈ S → 0 < (m γ).im
  pos : ∀ γ, 0 < (m₀ γ).im → 0 < (m γ).im
  slit : G.Slit (homPar S v D a x) m

variable [Fintype V]

omit [Fintype E] [Fintype V] in
theorem _root_.JacobiGaps.continuous_homPar (S : Finset V) (v : V) (D : V → ℝ) (a : E → ℝ) :
    Continuous (homPar S v D a : ℝ × ℝ → Par V E) := by
  unfold homPar par
  refine Continuous.prodMk (continuous_pi fun u => ?_) (Continuous.prodMk (continuous_pi fun u => ?_) continuous_const)
  · by_cases h : u ∈ S <;> simp only [h, ite_true, ite_false] <;> fun_prop
  · by_cases h : u = v
    · subst h; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne h]; fun_prop

omit [Fintype V] in
theorem Cond.im_pos_of_src {S : Finset V} {D : V → ℝ} {a : E → ℝ} {E₀ : ℝ} {m : Darts E} (h : G.Cond S D a E₀ m)
    {γ : E × Bool} (h1 : G.src γ ∉ S) (h2 : G.tgt γ ∈ S) : 0 < (m γ).im := by
  have h3 : m (rev γ) = 0 := h.sys.off (by rwa [tgt_rev])
  have h4 := h.sys.eq γ
  rw [h3, mul_zero, add_zero] at h4
  simp only [par, h2, ite_true] at h4
  have h5 := h.dens _ h2
  have h6 : m γ ≠ 0 := left_ne_zero_of_mul_eq_one h4
  have h7 := congrArg Complex.im (eq_inv_of_mul_eq_one_left h4)
  rw [Complex.inv_im] at h7
  rw [h7]
  refine div_pos (neg_pos.2 h5) (normSq_pos.2 (right_ne_zero_of_mul_eq_one h4))

theorem Cond.exists_near [DecidableEq E] {S : Finset V} {v : V} (hv : v ∉ S) {D : V → ℝ} {a : E → ℝ} (ha : ∀ e, 0 < a e) {E₀ : ℝ}
    {m₀ : Darts E} (h : G.Cond S D a E₀ m₀) (hγ : ∃ γ, G.src γ = v ∧ G.tgt γ ∈ S) :
    ∃ N : ℝ × ℝ → Darts E, (∀ᶠ x in 𝓝 (E₀, (0 : ℝ)), ContinuousAt (fun x => G.phase (homPar S v D a x) (N x)) x ∧
        G.Near S v D a m₀ x (N x)) ∧
      G.phase (homPar S v D a (E₀, 0)) (N (E₀, 0)) = G.phase (par S D a E₀) m₀ ∧
      (∃ ρ > 0, HasDerivAt (fun E' => G.phase (homPar S v D a (E', 0)) (N (E', 0))) ρ E₀) ∧
      ∃ σ > 0, HasDerivAt (fun q => G.phase (homPar S v D a (E₀, q)) (N (E₀, q))) σ 0 := by
  obtain ⟨M, hM0, hMd, hMc, hMs, -⟩ := h.sys.exists_branch h.nondeg
  have h0 := homPar_zero hv D a E₀
  have hc : Tendsto (homPar S v D a) (𝓝 (E₀, 0)) (𝓝 (par S D a E₀)) := by
    rw [← h0]; exact (continuous_homPar S v D a).tendsto _
  have hN0 : M (homPar S v D a (E₀, 0)) = m₀ := by rw [h0, hM0]
  have hNc : Tendsto (fun x => (homPar S v D a x, M (homPar S v D a x))) (𝓝 (E₀, 0)) (𝓝 (par S D a E₀, m₀)) := by
    have h1 : Tendsto M (𝓝 (par S D a E₀)) (𝓝 m₀) := by
      have := hMd.continuousAt.tendsto; rwa [hM0] at this
    exact hc.prodMk_nhds (h1.comp hc)
  have hslit := eventually_slit (q := (par S D a E₀, m₀)) h.slit
  have hout (γ : E × Bool) (h1 : G.src γ = v) (h2 : G.tgt γ ∈ S) : 0 < (m₀ γ).im :=
    h.im_pos_of_src (by rwa [h1]) h2
  have hpos (γ : E × Bool) (h1 : 0 < (m₀ γ).im) :
      ∀ᶠ q : Par V E × Darts E in 𝓝 (par S D a E₀, m₀), 0 < (q.2 γ).im := by
    have : Continuous fun q : Par V E × Darts E => (q.2 γ).im := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds h1)
  have hdens (u : V) (h1 : u ∈ S) :
      ∀ᶠ q : Par V E × Darts E in 𝓝 (par S D a E₀, m₀), (G.zeta q.1 q.2 u).im < 0 := by
    have : Continuous fun q : Par V E × Darts E => (G.zeta q.1 q.2 u).im := by unfold zeta outSum; fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (h.dens u h1))
  refine ⟨fun x => M (homPar S v D a x), ?_, by simp only [h0, hM0], ?_, ?_⟩
  · filter_upwards [hc.eventually hMc, hc.eventually hMs, hNc.eventually hslit,
      hNc.eventually (eventually_all.2 fun γ => eventually_imp_distrib_left.2 (hpos γ)),
      hNc.eventually (eventually_all.2 fun u => eventually_imp_distrib_left.2 (hdens u))] with x h1 h2 h3 h4 h5
    refine ⟨?_, h2.1, h2.2, h5, fun γ h6 h7 => h4 γ (hout γ h6 h7), h4, h3⟩
    have h6 : ContinuousAt (fun x => (homPar S v D a x, M (homPar S v D a x))) x :=
      (continuous_homPar S v D a).continuousAt.prodMk (h1.comp (continuous_homPar S v D a).continuousAt)
    exact ContinuousAt.comp (g := fun q : Par V E × Darts E => G.phase q.1 q.2)
      (f := fun x => (homPar S v D a x, M (homPar S v D a x))) (continuousAt_phase h3) h6
  · have h1 : HasDerivAt (fun E' : ℝ => homPar S v D a (E', 0)) ((fun u => if u ∈ S then -1 else 0), 0, 0) E₀ := by
      refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun u => ?_) (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
      swap
      · exact (hasDerivAt_const E₀ (Function.update (fun u => if u ∈ S then (1 : ℂ) else 0) v ((0 : ℝ) : ℂ)) :)
      by_cases h2 : u ∈ S
      · simpa [par, h2] using (Complex.ofRealCLM.hasDerivAt (x := E₀)).const_sub (D u : ℂ)
      · simpa [par, h2] using hasDerivAt_const E₀ (1 : ℂ)
    have h2 : HasDerivAt (fun E' : ℝ => M (homPar S v D a (E', 0)))
        ((fderiv ℂ M (par S D a E₀)) ((fun u => if u ∈ S then -1 else 0), 0, 0)) E₀ := by
      have h3 : HasFDerivAt M ((fderiv ℂ M (par S D a E₀)).restrictScalars ℝ) (homPar S v D a (E₀, 0)) := by
        rw [h0]; exact hMd.hasFDerivAt.restrictScalars ℝ
      exact h3.comp_hasDerivAt E₀ h1
    have h4 := hasDerivAt_phase (G := G) (p := fun E' : ℝ => homPar S v D a (E', 0)) (fun u => hasDerivAt_pi.1 h1.fst u)
      (fun u => hasDerivAt_pi.1 h1.snd.fst u) (fun _ => rfl) (fun γ => hasDerivAt_pi.1 h2 γ)
      (by simp only [h0, hM0]; exact h.sys) (by simp only [h0, hM0]; exact h.slit)
    refine ⟨_, ?_, h4⟩
    simp only [h0, hM0, Pi.zero_apply, zero_mul, sub_zero]
    obtain ⟨γ, -, h5⟩ := hγ
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun u _ => ?_) ⟨G.tgt γ, Finset.mem_univ _, ?_⟩
    · by_cases h6 : u ∈ S
      · simp only [h6, ite_true, neg_im_neg_one_div]
        exact div_nonneg (neg_nonneg.2 (h.dens u h6).le) (normSq_nonneg _)
      · simp [h6]
    · simp only [h5, ite_true, neg_im_neg_one_div]
      refine div_pos (neg_pos.2 (h.dens _ h5)) (normSq_pos.2 fun h7 => ?_)
      have := h.dens _ h5
      rw [h7] at this; exact lt_irrefl _ this
  · have h1 : HasDerivAt (fun q : ℝ => homPar S v D a (E₀, q)) (0, Pi.single v 1, 0) 0 := by
      refine HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (par S D a (E₀ : ℂ) : Par V E).1 :)
        (HasDerivAt.prodMk (hasDerivAt_pi.2 fun u => ?_) (hasDerivAt_const _ _))
      by_cases h2 : u = v
      · subst h2
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      · simpa [h2] using hasDerivAt_const (0 : ℝ) ((par S D a E₀ : Par V E).2.1 u)
    have h2 : HasDerivAt (fun q : ℝ => M (homPar S v D a (E₀, q)))
        ((fderiv ℂ M (par S D a E₀)) (0, Pi.single v 1, 0)) 0 := by
      have h3 : HasFDerivAt M ((fderiv ℂ M (par S D a E₀)).restrictScalars ℝ) (homPar S v D a (E₀, 0)) := by
        rw [h0]; exact hMd.hasFDerivAt.restrictScalars ℝ
      exact h3.comp_hasDerivAt (0 : ℝ) h1
    have h4 := hasDerivAt_phase (G := G) (p := fun q : ℝ => homPar S v D a (E₀, q)) (fun u => hasDerivAt_pi.1 h1.fst u)
      (fun u => hasDerivAt_pi.1 h1.snd.fst u) (fun _ => rfl) (fun γ => hasDerivAt_pi.1 h2 γ)
      (by simp only [h0, hM0]; exact h.sys) (by simp only [h0, hM0]; exact h.slit)
    refine ⟨_, ?_, h4⟩
    simp only [h0, hM0, Pi.zero_apply, zero_sub]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [Pi.single_eq_of_ne hu]) (fun h => absurd (Finset.mem_univ _) h)]
    have h5 : G.zeta (par S D a E₀) m₀ v = 1 := by simp [zeta, par, hv]
    rw [h5, div_one, Pi.single_eq_same, one_mul, Complex.neg_im, neg_neg, outSum, Complex.im_sum]
    obtain ⟨γ, h6, h7⟩ := hγ
    refine Finset.sum_pos' (fun γ' _ => ?_) ⟨γ, by simp [h6], ?_⟩
    · simp only [par, Complex.im_ofReal_mul]
      exact mul_nonneg (ha _).le (h.sys.im_nonneg h.pos γ')
    · simp only [par, Complex.im_ofReal_mul]
      exact mul_pos (ha _) (hout γ h6 h7)

/-- Multiply the weights of the edges at `v` by `c`. -/
noncomputable def scaleR (G : Multigraph V E) (v : V) (c : ℝ) (a : E → ℝ) (e : E) : ℝ := if G.Inc e v then c * a e else a e

omit [Fintype E] [Fintype V] in
theorem scaleR_pos {v : V} {c : ℝ} (hc : 0 < c) {a : E → ℝ} (ha : ∀ e, 0 < a e) (e : E) : 0 < G.scaleR v c a e := by
  unfold scaleR; split
  · exact mul_pos hc (ha e)
  · exact ha e

omit [Fintype E] [Fintype V] in
theorem onPar_homPar {S : Finset V} {v : V} (D : V → ℝ) (a : E → ℝ) (x : ℝ × ℝ) (c y : ℝ) :
    G.onPar v c y (homPar S v D a x) = par (insert v S) (Function.update D v (x.1 + y)) (G.scaleR v c a) x.1 := by
  unfold onPar homPar par
  refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun u => ?_) (funext fun e => ?_))
  · by_cases h : u = v
    · subst h; simp
    · simp [h]
  · by_cases h : u = v
    · subst h; simp
    · simp [h]
  · simp only [scaleA, scaleR]; split <;> simp

/-- For `q ≠ 0` the solution is conducting for the larger set, and the phase jumps by `π` where the new vertex is passed. -/
theorem Near.switch [DecidableEq E] (hG : G.Loopless) {S : Finset V} {v : V} (hv : v ∉ S) {D : V → ℝ} {a : E → ℝ} (ha : ∀ e, 0 < a e)
    {E₀ : ℝ} {m₀ : Darts E} (h₀ : G.Cond S D a E₀ m₀) (hγ : ∃ γ, G.src γ = v ∧ G.tgt γ ∈ S) {x : ℝ × ℝ} {m : Darts E}
    (h : G.Near S v D a m₀ x m) {c y : ℝ} (hc : 0 < c) (hy : y ≠ 0) (hq : x.2 = c / y) :
    G.Cond (insert v S) (Function.update D v (x.1 + y)) (G.scaleR v c a) x.1 (G.scaleM v c m) ∧
      G.phase (par (insert v S) (Function.update D v (x.1 + y)) (G.scaleR v c a) x.1) (G.scaleM v c m) =
        G.phase (homPar S v D a x) m + if y < 0 then Real.pi else 0 := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
  have h1 : (homPar S v D a x).1 v = 1 := by simp [homPar, par, hv]
  have h2 : (homPar S v D a x).2.1 v = (c : ℂ) / y := by simp [homPar, hq]
  have ha' := scaleR_pos (G := G) (v := v) hc ha
  have hzero (γ : E × Bool) (h3 : G.tgt γ ∉ insert v S) : m γ = 0 := by
    rw [Finset.mem_insert, not_or] at h3
    exact h.sys.eq_zero (by simp [homPar, par, h3.2]) (by simp [homPar, par, h3.1, h3.2])
  have hout (γ : E × Bool) (h3 : G.src γ = v) : 0 ≤ (m γ).im := by
    by_cases h4 : G.tgt γ ∈ S
    · exact (h.out γ h3 h4).le
    · rw [hzero γ ?_]; · simp
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h5 => hG.src_ne_tgt γ (h3.trans h5.symm), h4⟩
  have hsum : 0 < (G.outSum (homPar S v D a x).2.2 m v).im := by
    obtain ⟨γ, h6, h7⟩ := hγ
    rw [outSum, Complex.im_sum]
    refine Finset.sum_pos' (fun γ' hγ' => ?_) ⟨γ, by simp [h6], ?_⟩
    · simp only [homPar, par, Complex.im_ofReal_mul]
      exact mul_nonneg (ha _).le (hout γ' (Finset.mem_filter.1 hγ').2)
    · simp only [homPar, par, Complex.im_ofReal_mul]
      exact mul_pos (ha _) (h.out γ h6 h7)
  have hz : G.zeta (homPar S v D a x) m v = 1 - (x.2 : ℂ) * G.outSum (homPar S v D a x).2.2 m v := by
    rw [zeta, h1]; simp [homPar]
  have hs := h.sys.scale hG hc' hy' h1 h2
  rw [onPar_homPar] at hs
  have hyz : ((y : ℂ) * G.zeta (homPar S v D a x) m v).im < 0 := by
    rw [hz, Complex.im_ofReal_mul, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, hq]
    have : y * (0 - c / y * (G.outSum (homPar S v D a x).2.2 m v).im) = -(c * (G.outSum (homPar S v D a x).2.2 m v).im) := by
      field_simp; ring
    rw [this]; exact neg_neg_of_pos (mul_pos hc hsum)
  have hmv (γ : E × Bool) (h3 : G.tgt γ ≠ v) : G.scaleM v c m γ = m γ := by simp [scaleM, h3]
  have hsrc (γ : E × Bool) (h3 : G.src γ = v) : G.tgt γ ≠ v := fun h5 => hG.src_ne_tgt γ (h3.trans h5.symm)
  refine ⟨⟨hs, ?_, ?_, ?_⟩, ?_⟩
  · rw [← onPar_homPar]; exact h.nondeg.scale hG hc' hy' h1 h2
  · intro u hu
    rw [← onPar_homPar, zeta_scale hG hc' hy' h1 h2]
    split
    · next h3 => subst h3; exact hyz
    · next h3 => exact h.dens u ((Finset.mem_insert.1 hu).resolve_left h3)
  · have hv1 (γ : E × Bool) (h3 : G.tgt γ = v) :
        0 < (G.scaleM v c m γ).im ∨ Acc (G.Foll (insert v S)) γ := by
      refine hs.pos_or_acc ha' (by rw [h3]; exact Finset.mem_insert_self _ _) fun γ' hγ' => Or.inl ?_
      have h4 : G.src γ' = v := hγ'.2.1.trans h3
      rw [hmv γ' (hsrc γ' h4)]
      exact h.out γ' h4 ((Finset.mem_insert.1 hγ'.1).resolve_left (hsrc γ' h4))
    have hS1 (γ : E × Bool) (h3 : Acc (G.Foll S) γ) (h4 : G.tgt γ ∈ S) :
        0 < (G.scaleM v c m γ).im ∨ Acc (G.Foll (insert v S)) γ := by
      induction h3 with
      | intro γ _ ih =>
        refine hs.pos_or_acc ha' (Finset.mem_insert_of_mem h4) fun γ' hγ' => ?_
        rcases Finset.mem_insert.1 hγ'.1 with h5 | h5
        · exact hv1 γ' h5
        · by_cases h6 : 0 < (m₀ γ').im
          · exact Or.inl (by rw [hmv γ' fun h7 => hv (h7 ▸ h5)]; exact h.pos γ' h6)
          · exact ih γ' ⟨h5, hγ'.2⟩ h5
    intro γ hγ'
    rcases Finset.mem_insert.1 hγ' with h3 | h3
    · exact hv1 γ h3
    · rcases h₀.pos γ h3 with h4 | h4
      · exact Or.inl (by rw [hmv γ fun h7 => hv (h7 ▸ h3)]; exact h.pos γ h4)
      · exact hS1 γ h4 h3
  · rw [← onPar_homPar, phase_scale hG hc' hy' h1 h2, add_sub_assoc]
    congr 1
    rcases lt_or_gt_of_ne hy with h3 | h3
    · have h4 : 0 < (G.zeta (homPar S v D a x) m v).im := by
        rw [Complex.im_ofReal_mul] at hyz
        exact pos_of_mul_neg_right hyz h3.le
      have h5 : (y : ℂ) * G.zeta (homPar S v D a x) m v = ((-y : ℝ) : ℂ) * -G.zeta (homPar S v D a x) m v := by
        push_cast; ring
      rw [h5, Complex.arg_real_mul _ (neg_pos.2 h3), Complex.arg_neg_eq_arg_sub_pi_of_im_pos h4]
      simp [h3]
    · rw [Complex.arg_real_mul _ h3]
      simp [h3.not_gt]

end JacobiGaps.Multigraph
