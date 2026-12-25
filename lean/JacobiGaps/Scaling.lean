import JacobiGaps.Phase

/-!
# Switching on a vertex

If `r v = c / x` and `P v = 1`, the equations are equivalent to the equations with `r v = 1`, `P v = x` in which the weights `a e` of the
edges at `v` are multiplied by `c`.
-/

open Complex Filter Topology

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V]

omit [DecidableEq V] in
theorem inc_iff_src_or_tgt (γ : E × Bool) (v : V) : G.Inc γ.1 v ↔ G.src γ = v ∨ G.tgt γ = v := by
  obtain ⟨e, b⟩ := γ
  cases b <;> simp [Inc, src, tgt, or_comm]

omit [DecidableEq V] in
theorem Loopless.src_ne_tgt (hG : G.Loopless) (γ : E × Bool) : G.src γ ≠ G.tgt γ := by
  obtain ⟨e, b⟩ := γ
  cases b
  · exact (hG e).symm
  · exact hG e

/-- Multiply the weights of the edges at `v` by `c`. -/
noncomputable def scaleA (G : Multigraph V E) (v : V) (c : ℂ) (a : E → ℂ) (e : E) : ℂ := if G.Inc e v then c * a e else a e

/-- Divide the values on the darts into `v` by `c`. -/
noncomputable def scaleM (G : Multigraph V E) (v : V) (c : ℂ) (m : Darts E) (γ : E × Bool) : ℂ :=
  if G.tgt γ = v then m γ / c else m γ

theorem scale_mul (hG : G.Loopless) {v : V} {c : ℂ} (hc : c ≠ 0) (a : E → ℂ) (m : Darts E) (γ : E × Bool) :
    G.scaleA v c a γ.1 * G.scaleM v c m γ = if G.src γ = v then c * (a γ.1 * m γ) else a γ.1 * m γ := by
  have h := hG.src_ne_tgt γ
  simp only [scaleA, scaleM, inc_iff_src_or_tgt]
  by_cases h1 : G.src γ = v
  · have h2 : G.tgt γ ≠ v := fun h2 => h (h1.trans h2.symm)
    simp [h1, h2, mul_assoc]
  · by_cases h2 : G.tgt γ = v
    · simp only [h1, h2, or_true, ite_true, ite_false]; field_simp
    · simp [h1, h2]

variable [Fintype E]

theorem outSum_scale (hG : G.Loopless) {v : V} {c : ℂ} (hc : c ≠ 0) (a : E → ℂ) (m : Darts E) (u : V) :
    G.outSum (G.scaleA v c a) (G.scaleM v c m) u = if u = v then c * G.outSum a m u else G.outSum a m u := by
  unfold outSum
  split
  · next h =>
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [scale_mul hG hc, (Finset.mem_filter.1 hγ).2]; simp [h]
  · next h =>
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [scale_mul hG hc, (Finset.mem_filter.1 hγ).2]; simp [h]

/-- The parameters after switching on `v`. -/
noncomputable def onPar (G : Multigraph V E) (v : V) (c x : ℂ) (p : Par V E) : Par V E :=
  (Function.update p.1 v x, Function.update p.2.1 v 1, G.scaleA v c p.2.2)

theorem zeta_scale (hG : G.Loopless) {v : V} {c x : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) {p : Par V E} (h1 : p.1 v = 1)
    (hr : p.2.1 v = c / x) (m : Darts E) (u : V) :
    G.zeta (G.onPar v c x p) (G.scaleM v c m) u = if u = v then x * G.zeta p m u else G.zeta p m u := by
  unfold zeta
  simp only [onPar, outSum_scale hG hc]
  split
  · next h => subst h; rw [h1, hr]; simp; field_simp
  · next h => simp [h]

omit [Fintype E] in
theorem rev_scale (hG : G.Loopless) {v : V} {c : ℂ} (hc : c ≠ 0) (a : E → ℂ) (m : Darts E) (γ : E × Bool) :
    G.scaleA v c a γ.1 * G.scaleM v c m (rev γ) = if G.tgt γ = v then c * (a γ.1 * m (rev γ)) else a γ.1 * m (rev γ) := by
  have := scale_mul hG (v := v) hc a m (rev γ)
  rwa [src_rev, rev_fst] at this

theorem lin_scale (hG : G.Loopless) {v : V} {c x : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) {p : Par V E} (h1 : p.1 v = 1)
    (hr : p.2.1 v = c / x) (m d : Darts E) (γ : E × Bool) :
    G.lin (G.onPar v c x p) (G.scaleM v c m) (G.scaleM v c d) γ =
      if G.tgt γ = v then x / c * G.lin p m d γ else G.lin p m d γ := by
  have h2 := rev_scale hG (v := v) hc p.2.2 m γ
  have h3 := rev_scale hG (v := v) hc p.2.2 d γ
  unfold lin
  rw [zeta_scale hG hc hx h1 hr]
  simp only [onPar] at h2 h3 ⊢
  rw [outSum_scale hG hc, mul_assoc _ (G.scaleA v c p.2.2 γ.1), h2, h3]
  by_cases h : G.tgt γ = v
  · simp only [h, scaleM, ite_true, Function.update_self, hr]
    field_simp
  · simp only [h, scaleM, ite_false, Function.update_of_ne h]
    ring

theorem Sys.scale (hG : G.Loopless) {v : V} {c x : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) {p : Par V E} (h1 : p.1 v = 1)
    (hr : p.2.1 v = c / x) {m : Darts E} (h : G.Sys p m) : G.Sys (G.onPar v c x p) (G.scaleM v c m) := by
  intro γ
  have h2 := rev_scale hG (v := v) hc p.2.2 m γ
  have h4 := h.eq γ
  unfold eqn
  simp only
  rw [zeta_scale hG hc hx h1 hr]
  simp only [onPar] at h2 ⊢
  rw [mul_assoc _ (G.scaleA v c p.2.2 γ.1), h2]
  by_cases hv : G.tgt γ = v
  · simp only [hv, scaleM, ite_true, Function.update_self, hr] at h4 ⊢
    field_simp at h4 ⊢
    linear_combination h4
  · simp only [hv, scaleM, ite_false, Function.update_of_ne hv]
    linear_combination h4

theorem Nondeg.scale (hG : G.Loopless) {v : V} {c x : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) {p : Par V E} (h1 : p.1 v = 1)
    (hr : p.2.1 v = c / x) {m : Darts E} (h : G.Nondeg p m) : G.Nondeg (G.onPar v c x p) (G.scaleM v c m) := by
  intro d hd
  have h2 : d = G.scaleM v c (G.scaleM v c⁻¹ d) := by
    funext γ
    unfold scaleM
    split <;> field_simp
  have h3 : G.scaleM v c⁻¹ d = 0 := by
    refine h _ fun γ => ?_
    have h4 := hd γ
    rw [h2, lin_scale hG hc hx h1 hr] at h4
    split at h4
    · exact (mul_eq_zero.1 h4).resolve_left (div_ne_zero hx hc)
    · exact h4
  rw [h2, h3]
  funext γ
  simp [scaleM]

omit [Fintype E] in
theorem kap_scale (hG : G.Loopless) {v : V} {c x : ℂ} (hc : c ≠ 0) (p : Par V E) (m : Darts E) (e : E) :
    kap (G.onPar v c x p) (G.scaleM v c m) e = kap p m e := by
  have h2 := rev_scale hG (v := v) hc p.2.2 m (e, true)
  rw [kap_eq _ _ (e, true), kap_eq _ _ (e, true)]
  simp only [onPar] at h2 ⊢
  rw [mul_right_comm, h2]
  by_cases hv : G.tgt (e, true) = v
  · simp only [hv, scaleM, ite_true]; field_simp
  · simp only [hv, scaleM, ite_false]; ring

variable [Fintype V]

theorem phase_scale (hG : G.Loopless) {v : V} {c x : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) {p : Par V E} (h1 : p.1 v = 1)
    (hr : p.2.1 v = c / x) (m : Darts E) :
    G.phase (G.onPar v c x p) (G.scaleM v c m) = G.phase p m + (G.zeta p m v).arg - (x * G.zeta p m v).arg := by
  unfold phase
  simp only [kap_scale hG hc, zeta_scale hG hc hx h1 hr]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase (Finset.univ) (fun u => (G.zeta p m u).arg) (Finset.mem_univ v)]
  have h2 : ∑ u ∈ Finset.univ.erase v, (if u = v then x * G.zeta p m u else G.zeta p m u).arg =
      ∑ u ∈ Finset.univ.erase v, (G.zeta p m u).arg :=
    Finset.sum_congr rfl fun u hu => by rw [ite_eq_right (Finset.ne_of_mem_erase hu)]
  rw [h2]
  simp only [ite_true]
  ring

end JacobiGaps.Multigraph
