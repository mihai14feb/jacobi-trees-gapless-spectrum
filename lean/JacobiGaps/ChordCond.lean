import JacobiGaps.ChordPhase
import JacobiGaps.PhaseA
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Conducting energies for a cycle with chords of small weight

For small `c > 0` the phase at the energy `E + c * ξ` differs from the phase at the base point by `o(c)` plus `c` times an increasing function
of `ξ`. So it takes the value at the base point.
-/

open Complex Finset Filter Topology Set
open scoped ComplexConjugate

namespace JacobiGaps.Multigraph.ChordData

variable {V E : Type*} {G : Multigraph V E} {ι : Type*} [Fintype E] [Nonempty ι] {C : G.CycleIn ι} {x₀ : ι} (T : ChordData C x₀)

variable [DecidableEq V] [Fintype ι] [DecidableEq E] [Fintype V]

/-- The derivative of the phase in `ξ`, divided by `c`. -/
noncomputable def dens (q : Par V E × Darts E) : ℝ := (∑ w, (if w ∈ C.supp then 1 else 0) / G.zeta q.1 q.2 w).im

/-- The derivative of the phase in `c`. -/
noncomputable def slope (q : Par V E × Darts E) : ℝ :=
  (∑ w, q.1.2.1 w * G.outSum (fun e => (T.b e : ℂ)) q.2 w / G.zeta q.1 q.2 w -
    ∑ e, (T.b e : ℂ) * q.2 (e, true) * q.2 (e, false) / kap q.1 q.2 e).im

variable {T}

omit [DecidableEq E] [Fintype V] in
theorem continuous_zeta (w : V) : Continuous fun q : Par V E × Darts E => G.zeta q.1 q.2 w := by unfold Multigraph.zeta outSum; fun_prop

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem continuous_kap (e : E) : Continuous fun q : Par V E × Darts E => kap q.1 q.2 e := by unfold kap; fun_prop

omit [Nonempty ι] [DecidableEq E] in
theorem continuousAt_dens {q : Par V E × Darts E} (h : G.Slit q.1 q.2) : ContinuousAt (dens (C := C)) q := by
  unfold dens
  refine Complex.continuous_im.continuousAt.comp (tendsto_finsetSum _ fun w _ => ?_)
  exact continuousAt_const.div (continuous_zeta w).continuousAt (slitPlane_ne_zero (h.1 w))

omit [DecidableEq E] [Fintype ι] in
theorem continuousAt_slope {q : Par V E × Darts E} (h : G.Slit q.1 q.2) : ContinuousAt T.slope q := by
  unfold slope
  refine Complex.continuous_im.continuousAt.comp (ContinuousAt.sub (tendsto_finsetSum _ fun w _ => ?_) (tendsto_finsetSum _ fun e _ => ?_))
  · refine ContinuousAt.div ?_ (continuous_zeta w).continuousAt (slitPlane_ne_zero (h.1 w))
    unfold outSum
    exact Continuous.continuousAt (by fun_prop)
  · exact ContinuousAt.div (Continuous.continuousAt (by fun_prop)) (continuous_kap e).continuousAt (slitPlane_ne_zero (h.2 e))

theorem IsBase.dens_pos {m : Darts E} (h : T.IsBase m) : 0 < dens (C := C) (T.pr (0, 0), m) := by
  unfold dens
  rw [Complex.im_sum]
  have h1 (x : ι) : 0 < ((1 : ℂ) / G.zeta (T.pr (0, 0)) m (C.c x)).im := by
    have h2 := h.zeta_im x
    rw [one_div, Complex.inv_im]
    exact div_pos (neg_pos.2 h2) (Complex.normSq_pos.2 fun h3 => by rw [h3] at h2; exact lt_irrefl _ h2)
  refine sum_pos' (fun w _ => ?_) ⟨C.c x₀, mem_univ _, ?_⟩
  · by_cases hw : w ∈ C.supp
    · obtain ⟨x, rfl⟩ := C.mem_supp.1 hw
      simp only [hw, ite_true]; exact (h1 x).le
    · simp [hw]
  · simp only [C.c_mem, ite_true]; exact h1 x₀

theorem IsBase.slope_eq {m : Darts E} (h : T.IsBase m) : T.slope (T.pr (0, 0), m) = 0 := by
  have hreal {z : ℂ} (hz : conj z = z) : z.im = 0 := Complex.conj_eq_iff_im.1 hz
  refine hreal ?_
  have hQ (γ : E × Bool) : conj (T.Q₀ γ) = -T.Q₀ γ := by
    unfold Q₀; split
    · simp only [g₀, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat]; ring
    · simp
  have hbQ (γ : E × Bool) : (T.b γ.1 : ℂ) * m γ = T.b γ.1 * T.Q₀ γ := by
    by_cases h1 : C.On γ.1
    · simp [T.hb1 _ h1]
    · rw [h.off _ h1]
  have hW (w : V) : G.outSum (fun e => (T.b e : ℂ)) m w = G.outSum (fun e => (T.b e : ℂ)) T.Q₀ w := sum_congr rfl fun γ _ => hbQ γ
  have hWc (w : V) : conj (G.outSum (fun e => (T.b e : ℂ)) T.Q₀ w) = -G.outSum (fun e => (T.b e : ℂ)) T.Q₀ w := by
    rw [outSum, map_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun γ _ => by rw [map_mul, hQ, conj_ofReal]; ring
  simp only [hW]
  rw [map_sub, map_sum, map_sum]
  congr 1
  · refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ C.supp
    · obtain ⟨x, rfl⟩ := C.mem_supp.1 hw
      rw [h.zeta, T.pr_r, one_mul, map_div₀, hWc, map_mul, map_neg, conj_I, conj_ofReal]
      rw [neg_neg, mul_neg, div_neg, neg_div]
    · simp [pr, hw]
  · refine sum_congr rfl fun e _ => ?_
    by_cases he : C.On e
    · simp [T.hb1 _ he]
    · rw [kap_off_pr _ _ he, h.off _ he, h.off _ he, div_one, map_mul, map_mul, hQ, hQ, conj_ofReal]; ring

variable (T)

/-- For all small `c > 0` some energy near the energy of the cycle is conducting, with the phase of the base point. -/
theorem exists_cond {φ₀ : ℝ} (hφ : ∀ m : Darts E, T.IsBase m → G.phase (T.pr (0, 0)) m = φ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ > 0, ∀ c, 0 < c → c < c₀ → ∃ E₀ m, |E₀ + 2 * T.u.re| ≤ ε ∧ G.Cond C.supp 0 (T.aw c) E₀ m ∧
      G.phase (par C.supp 0 (T.aw c) E₀) m = φ₀ := by
  obtain ⟨M, hM1, hM2, hM3, hM⟩ := T.exists_solutions
  have hb : T.IsBase (M (0, 0)) := ⟨hM1, hM2, hM3⟩
  have hprc : Continuous T.pr := T.contDiff_pr.continuous
  have hMd := hM.self_of_nhds.1
  have hZ : Tendsto (fun q => (T.pr q, M q)) (𝓝 (0, 0)) (𝓝 (T.pr (0, 0), M (0, 0))) :=
    hprc.continuousAt.tendsto.prodMk_nhds hMd.continuousAt.tendsto
  have hsl := hb.slit
  set S₀ := dens (C := C) (T.pr (0, 0), M (0, 0)) with hS₀
  have hS₀p : 0 < S₀ := hb.dens_pos
  have hpos (γ : E × Bool) (h1 : G.tgt γ ∈ C.supp) : ∀ᶠ q : Par V E × Darts E in 𝓝 (T.pr (0, 0), M (0, 0)), 0 < (q.2 γ).im := by
    have : Continuous fun q : Par V E × Darts E => (q.2 γ).im := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds (hb.im_pos h1))
  have hdens (x : ι) : ∀ᶠ q : Par V E × Darts E in 𝓝 (T.pr (0, 0), M (0, 0)), (G.zeta q.1 q.2 (C.c x)).im < 0 :=
    (Complex.continuous_im.comp (continuous_zeta (C.c x))).continuousAt.eventually (gt_mem_nhds (hb.zeta_im x))
  have hev := hM.and (hZ.eventually ((eventually_slit (q := (T.pr (0, 0), M (0, 0))) hsl).and
    ((eventually_all.2 fun γ => eventually_imp_distrib_left.2 (hpos γ)).and ((eventually_all.2 hdens).and
      ((continuousAt_dens hsl).eventually (lt_mem_nhds (half_lt_self hS₀p)))))))
  obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem {r : ℝ} {c ξ : ℝ} (h1 : |c| < r) (h2 : |ξ| < r) : dist ((c : ℂ), (ξ : ℂ)) (0, 0) < r := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa using h1) (by simpa using h2)
  -- the size of the interval of `ξ`
  set ξ₀ := min (r₀ / 2) 1 with hξ₀
  have hξ0 : 0 < ξ₀ := lt_min (half_pos hr₀) one_pos
  have hξr : ξ₀ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hξ1 : ξ₀ ≤ 1 := min_le_right _ _
  have hη : 0 < S₀ / 2 * ξ₀ / 2 := by positivity
  have hsl0 : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)), |T.slope (T.pr q, M q)| < S₀ / 2 * ξ₀ / 2 := by
    have h1 := (continuousAt_slope (T := T) hsl).tendsto.comp hZ
    rw [hb.slope_eq] at h1
    exact (h1.abs.eventually (gt_mem_nhds (by simpa using hη)))
  obtain ⟨r₁, hr₁, hr'⟩ := Metric.eventually_nhds_iff.1 hsl0
  refine ⟨min (min r₀ r₁) ε, lt_min (lt_min hr₀ hr₁) hε, fun c hc0 hc => ?_⟩
  have hcr₀ : c < r₀ := hc.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcr₁ : c < r₁ := hc.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hcε : c < ε := hc.trans_le (min_le_right _ _)
  set ψ : ℝ → ℝ → ℝ := fun c ξ => G.phase (T.pr ((c : ℂ), (ξ : ℂ))) (M ((c : ℂ), (ξ : ℂ))) with hψ
  -- the derivative in `ξ`
  have hd1 (ξ : ℝ) (h1 : |ξ| ≤ ξ₀) : HasDerivAt (ψ c) (c * dens (C := C) (T.pr ((c : ℂ), (ξ : ℂ)), M ((c : ℂ), (ξ : ℂ)))) ξ := by
    obtain ⟨⟨h2, h3, -⟩, h4, -⟩ := hr (hmem (by rwa [abs_of_pos hc0]) (h1.trans_lt hξr))
    have h5 : HasDerivAt (fun ξ : ℝ => ((c : ℂ), (ξ : ℂ))) ((0 : ℂ), (1 : ℂ)) ξ :=
      (hasDerivAt_const _ _).prodMk (Complex.ofRealCLM.hasDerivAt (x := ξ))
    have h6 := (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ξ h5
    have h7 : ∀ w, HasDerivAt (fun ξ : ℝ => (T.pr ((c : ℂ), (ξ : ℂ))).1 w) (if w ∈ C.supp then -(c : ℂ) else 0) ξ := by
      intro w
      by_cases hw : w ∈ C.supp
      · simp only [pr, hw, ite_true]
        have := ((Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul (c : ℂ)).const_sub (T.u + T.v)
        simpa using this
      · simp only [pr, hw, ite_false]; exact hasDerivAt_const _ _
    have h8 := hasDerivAt_phase (G := G) (p := fun ξ : ℝ => T.pr ((c : ℂ), (ξ : ℂ))) (m := fun ξ : ℝ => M ((c : ℂ), (ξ : ℂ))) (r' := 0) h7
      (fun w => by simp only [pr]; exact hasDerivAt_const _ _) (fun _ => rfl) (fun γ => hasDerivAt_pi.1 h6 γ) h3 h4
    refine h8.congr_deriv ?_
    rw [dens, ← Complex.im_ofReal_mul, ← Complex.neg_im, mul_sum, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ C.supp
    · simp only [hw, ite_true, Pi.zero_apply, zero_mul, sub_zero]; ring
    · simp [hw]
  -- the derivative in `c`
  have hd2 (s : ℝ) (h1 : s ∈ Icc 0 c) : HasDerivAt (fun s => ψ s 0) (T.slope (T.pr ((s : ℂ), ((0 : ℝ) : ℂ)), M ((s : ℂ), ((0 : ℝ) : ℂ)))) s := by
    have h0 : |s| < r₀ := by rw [abs_of_nonneg h1.1]; exact h1.2.trans_lt hcr₀
    obtain ⟨⟨h2, h3, -⟩, h4, -⟩ := hr (hmem h0 (by rw [abs_zero]; exact hr₀) : dist ((s : ℂ), ((0 : ℝ) : ℂ)) (0, 0) < r₀)
    have h5 : HasDerivAt (fun s : ℝ => ((s : ℂ), ((0 : ℝ) : ℂ))) ((1 : ℂ), (0 : ℂ)) s :=
      (Complex.ofRealCLM.hasDerivAt (x := s)).prodMk (hasDerivAt_const _ _)
    have h6 := (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h5
    have h7 (s : ℝ) : T.pr ((s : ℂ), ((0 : ℝ) : ℂ)) = ((fun w => if w ∈ C.supp then T.u + T.v else 1), (fun w => if w ∈ C.supp then 1 else 0),
        fun e => (C.wt e : ℂ) + s * T.b e) := by simp [pr]
    have h8 (e : E) : HasDerivAt (fun s : ℝ => (C.wt e : ℂ) + s * T.b e) (T.b e : ℂ) s := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (T.b e : ℂ)).const_add (C.wt e : ℂ)
      simpa using this
    rw [h7] at h3 h4
    have h9 := hasDerivAt_phase_a (G := G) (m := fun s : ℝ => M ((s : ℂ), ((0 : ℝ) : ℂ))) h8 (fun γ => hasDerivAt_pi.1 h6 γ) h3 h4
    simp only [hψ, h7]
    exact h9
  -- the value at `ξ = 0`
  have h0 : ψ 0 0 = φ₀ := by
    have := hφ _ hb
    simpa [hψ] using this
  have h1 : |ψ c 0 - φ₀| ≤ S₀ / 2 * ξ₀ / 2 * c := by
    have h2 := (convex_Icc (0 : ℝ) c).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => ψ s 0) (C := S₀ / 2 * ξ₀ / 2)
      (fun s hs => (hd2 s hs).hasDerivWithinAt) (fun s hs => ?_) (left_mem_Icc.2 hc0.le) (right_mem_Icc.2 hc0.le)
    · rw [h0] at h2
      simpa [abs_of_pos hc0] using h2
    · have h3 : |s| < r₁ := by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt hcr₁
      exact (hr' (hmem h3 (by rw [abs_zero]; exact hr₁) : dist ((s : ℂ), ((0 : ℝ) : ℂ)) (0, 0) < r₁)).le
  -- the growth in `ξ`
  have hcont : ContinuousOn (ψ c) (Icc (-ξ₀) ξ₀) := fun ξ hξ => (hd1 ξ (abs_le.2 hξ)).continuousAt.continuousWithinAt
  have hgrow {a b : ℝ} (ha : -ξ₀ ≤ a) (hab : a ≤ b) (hb : b ≤ ξ₀) : c * (S₀ / 2) * (b - a) ≤ ψ c b - ψ c a := by
    refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (hcont.mono (Icc_subset_Icc ha hb)) (fun ξ hξ => ?_) (fun ξ hξ => ?_) a
      (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
    · rw [interior_Icc] at hξ
      exact (hd1 ξ (abs_le.2 ⟨ha.trans hξ.1.le, hξ.2.le.trans hb⟩)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hξ
      have h2 : |ξ| ≤ ξ₀ := abs_le.2 ⟨ha.trans hξ.1.le, hξ.2.le.trans hb⟩
      rw [(hd1 ξ h2).deriv]
      exact mul_le_mul_of_nonneg_left (hr (hmem (by rwa [abs_of_pos hc0]) (h2.trans_lt hξr))).2.2.2.2.le hc0.le
  have h2 := hgrow (a := 0) (b := ξ₀) (by linarith) hξ0.le le_rfl
  have h3 := hgrow (a := -ξ₀) (b := 0) le_rfl (by linarith) hξ0.le
  have h4 := abs_le.1 h1
  have h5 : 0 < c * (S₀ / 2) * ξ₀ := by positivity
  obtain ⟨ξ, hξ, hξ'⟩ := intermediate_value_Icc (by linarith : -ξ₀ ≤ ξ₀) hcont (show φ₀ ∈ Icc (ψ c (-ξ₀)) (ψ c ξ₀) from
    ⟨by nlinarith, by nlinarith⟩)
  have hξa : |ξ| ≤ ξ₀ := abs_le.2 hξ
  obtain ⟨⟨-, h6, h7⟩, -, h8, h9, -⟩ := hr (hmem (by rwa [abs_of_pos hc0]) (hξa.trans_lt hξr))
  have h10 : ((c : ℂ), (ξ : ℂ)).1 ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  have h11 := h7 h10
  simp only [hψ] at hξ'
  rw [T.pr_eq] at h6 h9 h11 hξ'
  refine ⟨-(2 * T.u.re) + c * ξ, M ((c : ℂ), (ξ : ℂ)), ?_, ⟨h6, h11, fun w hw => ?_, fun γ hγ => Or.inl (h8 γ hγ)⟩, hξ'⟩
  · rw [show -(2 * T.u.re) + c * ξ + 2 * T.u.re = c * ξ by ring, abs_mul, abs_of_pos hc0]
    exact (mul_le_of_le_one_right hc0.le (hξa.trans hξ1)).trans hcε.le
  · obtain ⟨x, rfl⟩ := C.mem_supp.1 hw
    exact h9 x

end JacobiGaps.Multigraph.ChordData
