import JacobiGaps.Contraction
import JacobiGaps.Cond

/-!
# The solution that belongs to the operator

For an energy `z` in the upper half plane the equations of the whole graph have exactly one solution in the upper half plane. It is called
`phys G D a z`. The phase of this solution grows with the real part of `z`, and its derivative is the sum of the densities.
-/

open Complex Filter Topology

namespace JacobiGaps.Multigraph

variable {V E : Type*} (G : Multigraph V E) [DecidableEq V] [Fintype E] [Fintype V]

variable [DecidableEq E]

/-- The coefficients of the fixed point equation. -/
def follB (a : E → ℝ) (γ γ' : E × Bool) : ℝ := if G.src γ' = G.tgt γ ∧ γ' ≠ rev γ then a γ'.1 else 0

variable {G} {D : V → ℝ} {a : E → ℝ} {z : ℂ} {m : Darts E}

omit [Fintype V] in
theorem linB_follB (a : E → ℝ) (m : Darts E) (γ : E × Bool) :
    linB (G.follB a) m γ = G.outSum (fun e => (a e : ℂ)) m (G.tgt γ) - a γ.1 * m (rev γ) := by
  rw [outSum_sub (fun e => (a e : ℂ)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ' _ => ?_
  unfold follB
  split <;> simp

theorem sys_iff_isSol : G.Sys (par Finset.univ D a z) m ↔ IsSol (fun γ => (D (G.tgt γ) : ℂ) - z) (G.follB a) m := by
  refine forall_congr' fun γ => ?_
  rw [linB_follB, eqn, sub_eq_zero]
  simp only [par, zeta, Finset.mem_univ, ite_true, one_mul]
  rw [sub_add]

theorem exists_phys (D : V → ℝ) (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) :
    ∃ m, G.Sys (par Finset.univ D a z) m ∧ ∀ γ, 0 < (m γ).im := by
  obtain ⟨m, h1, h2⟩ := exists_isSol (B := G.follB a) (P := fun γ => (D (G.tgt γ) : ℂ) - z)
    (fun γ γ' => by unfold follB; split <;> simp [ha]) (fun γ => by simpa using hz)
  exact ⟨m, sys_iff_isSol.2 h1, h2⟩

variable (G) in
open Classical in
/-- The solution of the equations in the upper half plane. -/
noncomputable def phys (D : V → ℝ) (a : E → ℝ) (z : ℂ) : Darts E :=
  if h : ∃ m, G.Sys (par Finset.univ D a z) m ∧ ∀ γ, 0 < (m γ).im then h.choose else 0

theorem phys_sys (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) : G.Sys (par Finset.univ D a z) (G.phys D a z) := by
  have h := exists_phys (G := G) D ha hz
  rw [phys, dite_eq_left h]; exact h.choose_spec.1

theorem phys_im (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) (γ : E × Bool) : 0 < (G.phys D a z γ).im := by
  have h := exists_phys (G := G) D ha hz
  rw [phys, dite_eq_left h]; exact h.choose_spec.2 γ

theorem phys_unique (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) (h : G.Sys (par Finset.univ D a z) m)
    (hm : ∀ γ, 0 < (m γ).im) : m = G.phys D a z :=
  IsSol.unique (B := G.follB a) (P := fun γ => (D (G.tgt γ) : ℂ) - z)
    (fun γ γ' => by unfold follB; split <;> simp [ha]) (fun γ => by simpa using hz) (sys_iff_isSol.1 h)
    (sys_iff_isSol.1 (phys_sys ha hz)) hm (phys_im ha hz)

theorem phys_nondeg (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) : G.Nondeg (par Finset.univ D a z) (G.phys D a z) := by
  intro d hd
  have h1 := sys_iff_isSol.1 (phys_sys (G := G) (D := D) ha hz)
  refine h1.linearised (fun γ γ' => by unfold follB; split <;> simp [ha]) (fun γ => by simpa using hz)
    (phys_im ha hz) fun γ => ?_
  have h2 := hd γ
  have h3 := h1 γ
  rw [linB_follB] at h3 ⊢
  simp only [lin, zeta, par, Finset.mem_univ, ite_true, one_mul] at h2 h3
  linear_combination (G.phys D a z γ) * h2 - d γ * h3

/-- The denominators for the solution in the upper half plane. -/
noncomputable def physZ (G : Multigraph V E) (D : V → ℝ) (a : E → ℝ) (z : ℂ) (v : V) : ℂ :=
  G.zeta (par Finset.univ D a z) (G.phys D a z) v

omit [DecidableEq E] in
theorem physZ_eq (v : V) : G.physZ D a z v = D v - z - G.outSum (fun e => (a e : ℂ)) (G.phys D a z) v := by
  simp [physZ, zeta, par]

omit [DecidableEq E] in
theorem physZ_im (v : V) : (G.physZ D a z v).im = -(z.im + ∑ γ with G.src γ = v, a γ.1 * (G.phys D a z γ).im) := by
  rw [physZ_eq, outSum]
  simp [Complex.im_sum]
  ring

theorem physZ_im_neg (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) (v : V) : (G.physZ D a z v).im < 0 := by
  rw [physZ_im, neg_neg_iff_pos]
  exact add_pos_of_pos_of_nonneg hz (Finset.sum_nonneg fun γ _ => mul_nonneg (ha _) (phys_im ha hz γ).le)

theorem physZ_ne_zero (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) (v : V) : G.physZ D a z v ≠ 0 := fun h => by
  have := physZ_im_neg (G := G) (D := D) ha hz v
  rw [h] at this; exact lt_irrefl _ this

theorem phys_slit (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) : G.Slit (par Finset.univ D a z) (G.phys D a z) :=
  (phys_sys ha hz).slit (fun v _ => physZ_im_neg ha hz v) fun γ => (phys_im ha hz γ).le

/-- A solution near `m₀` with positive imaginary parts or finite continuation is the solution in the upper half plane. -/
theorem phys_of_pos_or_acc (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) (h : G.Sys (par Finset.univ D a z) m)
    (hp : ∀ γ, 0 < (m γ).im ∨ Acc (G.Foll Finset.univ) γ) : m = G.phys D a z := by
  refine phys_unique ha hz h fun γ => ?_
  rcases hp γ with h1 | h1
  · exact h1
  · induction h1 with
    | intro γ _ ih =>
      rw [h.im (Finset.mem_univ _)]
      refine mul_pos (normSq_pos.2 (h.ne_zero (Finset.mem_univ _))) (add_pos_of_pos_of_nonneg hz
        (Finset.sum_nonneg fun γ' hγ' => mul_nonneg (ha _) ?_))
      exact (ih γ' ⟨Finset.mem_univ _, (Finset.mem_filter.1 hγ').2⟩).le

/-- The phase of the solution in the upper half plane at the energy `x + i y`. -/
noncomputable def physPhase (G : Multigraph V E) (D : V → ℝ) (a : E → ℝ) (y x : ℝ) : ℝ :=
  G.phase (par Finset.univ D a (x + y * I)) (G.phys D a (x + y * I))

/-- The sum of the imaginary parts of the diagonal Green functions. -/
noncomputable def physRho (G : Multigraph V E) (D : V → ℝ) (a : E → ℝ) (y x : ℝ) : ℝ :=
  ∑ v, ((G.physZ D a (x + y * I) v)⁻¹).im

theorem inv_physZ_im_pos (ha : ∀ e, 0 ≤ a e) (hz : 0 < z.im) (v : V) : 0 < ((G.physZ D a z v)⁻¹).im := by
  rw [Complex.inv_im]
  exact div_pos (neg_pos.2 (physZ_im_neg ha hz v)) (normSq_pos.2 (physZ_ne_zero ha hz v))

omit [Fintype E] [DecidableEq E] [Fintype V] in
theorem _root_.JacobiGaps.continuous_par (S : Finset V) (D : V → ℝ) (a : E → ℝ) :
    Continuous (par S D a : ℂ → Par V E) := by
  unfold par
  refine Continuous.prodMk (continuous_pi fun u => ?_) continuous_const
  by_cases h : u ∈ S <;> simp only [h, ite_true, ite_false] <;> fun_prop

theorem hasDerivAt_physPhase (ha : ∀ e, 0 ≤ a e) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (G.physPhase D a y) (G.physRho D a y x) x := by
  have hz (x : ℝ) : 0 < ((x : ℂ) + y * I).im := by simpa using hy
  obtain ⟨M, hM0, hMd, -, hMs, -⟩ := (phys_sys (G := G) (D := D) ha (hz x)).exists_branch (phys_nondeg ha (hz x))
  have h1 : HasDerivAt (fun x : ℝ => (par Finset.univ D a ((x : ℂ) + y * I) : Par V E)) ((fun _ => -1), 0, 0) x := by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun u => ?_) (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_const _ _))
    simpa [par] using (((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * I)).const_sub (D u : ℂ)
  have hc : Tendsto (fun x : ℝ => (par Finset.univ D a ((x : ℂ) + y * I) : Par V E)) (𝓝 x)
      (𝓝 (par Finset.univ D a ((x : ℂ) + y * I))) := h1.continuousAt.tendsto
  have h2 : ∀ᶠ x' : ℝ in 𝓝 x, M (par Finset.univ D a ((x' : ℂ) + y * I)) = G.phys D a ((x' : ℂ) + y * I) := by
    have h3 : ∀ᶠ p in 𝓝 (par Finset.univ D a ((x : ℂ) + y * I)), ∀ γ, 0 < (M p γ).im := by
      refine eventually_all.2 fun γ => ?_
      have h4 : ContinuousAt (fun p => (M p γ).im) (par Finset.univ D a ((x : ℂ) + y * I)) :=
        Complex.continuous_im.continuousAt.comp ((continuous_apply γ).continuousAt.comp hMd.continuousAt)
      refine h4.eventually (lt_mem_nhds ?_)
      beta_reduce; rw [hM0]; exact phys_im ha (hz x) γ
    filter_upwards [hc.eventually hMs, hc.eventually h3] with x' h4 h5
    exact phys_unique ha (hz x') h4.1 h5
  have h5 : HasDerivAt (fun x : ℝ => M (par Finset.univ D a ((x : ℂ) + y * I)))
      ((fderiv ℂ M (par Finset.univ D a ((x : ℂ) + y * I))) ((fun _ => -1), 0, 0)) x := by
    have h6 : HasFDerivAt M ((fderiv ℂ M (par Finset.univ D a ((x : ℂ) + y * I))).restrictScalars ℝ)
        (par Finset.univ D a ((x : ℂ) + y * I)) := hMd.hasFDerivAt.restrictScalars ℝ
    exact h6.comp_hasDerivAt x h1
  have h6 := h5.congr_of_eventuallyEq (h2.mono fun _ h => h.symm)
  have h7 := hasDerivAt_phase (G := G) (p := fun x : ℝ => par Finset.univ D a ((x : ℂ) + y * I))
    (m := fun x : ℝ => G.phys D a ((x : ℂ) + y * I)) (fun u => hasDerivAt_pi.1 h1.fst u)
    (fun u => hasDerivAt_pi.1 h1.snd.fst u) (fun _ => rfl) (fun γ => hasDerivAt_pi.1 h6 γ) (phys_sys ha (hz x))
    (phys_slit ha (hz x))
  refine h7.congr_deriv ?_
  rw [physRho, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.zero_apply, zero_mul, sub_zero, physZ]
  rw [neg_div, Complex.neg_im, neg_neg, one_div]

end JacobiGaps.Multigraph
