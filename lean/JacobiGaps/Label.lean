import JacobiGaps.Green
import JacobiGaps.Spectral
import JacobiGaps.Resolvent

/-!
# Gap labels

At an energy outside the spectrum the phase tends to an integer multiple of `π` when the imaginary part of the energy tends to zero. The
integer lies between `1` and `n - 1` for a bounded gap, and different gaps have different integers.
-/

open Complex Filter Topology Set
open scoped InnerProductSpace

namespace JacobiGaps

/-- The unit vectors. -/
noncomputable def unitVec {I : Type*} [DecidableEq I] (i : I) : L2 I := lp.single 2 i (1 : ℂ)

section unit
variable {I : Type*} [DecidableEq I]

theorem unitVec_apply (i j : I) : (unitVec i : L2 I) j = if j = i then 1 else 0 := by
  rw [unitVec]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inner_unitVec (i : I) (ψ : L2 I) : ⟪unitVec i, ψ⟫_ℂ = ψ i := by
  rw [unitVec, lp.inner_single_left]; simp

theorem unitVec_ne_zero (i : I) : (unitVec i : L2 I) ≠ 0 := fun h => by
  have h1 := unitVec_apply i i
  rw [h] at h1; simp at h1

theorem norm_unitVec (i : I) : ‖(unitVec i : L2 I)‖ = 1 := by
  rw [unitVec, lp.norm_single (by norm_num)]; simp

theorem eq_zero_of_unitVec (A : L2 I →L[ℂ] L2 I) (h : ∀ i, A (unitVec i) = 0) : A = 0 := by
  ext1 x
  have h1 := (lp.hasSum_single (p := 2) (by norm_num) x).mapL A
  have h2 (i : I) : A (lp.single 2 i (x i)) = 0 := by
    have h3 : (lp.single 2 i (x i) : L2 I) = x i • unitVec i := by
      rw [unitVec, ← lp.single_smul]; simp
    rw [h3, map_smul, h i, smul_zero]
  simp only [h2] at h1
  exact h1.unique hasSum_zero

end unit

/-- A function in the lower half plane that tends to a real number `c ≠ 0`: its argument tends to `0` or `-π`. -/
theorem tendsto_arg_neg {ι : Type*} {l : Filter ι} {f : ι → ℂ} {c : ℝ} (hc : c ≠ 0) (hf : Tendsto f l (𝓝 c))
    (h : ∀ᶠ i in l, (f i).im < 0) : Tendsto (fun i => (f i).arg) l (𝓝 (if c < 0 then -Real.pi else 0)) := by
  rcases lt_or_gt_of_ne hc with h1 | h1
  · simp only [h1, ite_true]
    exact (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := c) (by simpa using h1) (by simp)).comp
      (tendsto_nhdsWithin_iff.2 ⟨hf, h⟩)
  · simp only [h1.not_gt, ite_false]
    have h2 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using h1))).tendsto.comp hf
    rwa [Complex.arg_ofReal_of_nonneg h1.le] at h2

/-- A function in the upper half plane that tends to a real number `c ≠ 0`: its argument tends to `0` or `π`. -/
theorem tendsto_arg_pos {ι : Type*} {l : Filter ι} {f : ι → ℂ} {c : ℝ} (hc : c ≠ 0) (hf : Tendsto f l (𝓝 c))
    (h : ∀ᶠ i in l, 0 < (f i).im) : Tendsto (fun i => (f i).arg) l (𝓝 (if c < 0 then Real.pi else 0)) := by
  rcases lt_or_gt_of_ne hc with h1 | h1
  · simp only [h1, ite_true]
    exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := c) (by simpa using h1) (by simp)).comp
      (tendsto_nhdsWithin_iff.2 ⟨hf, h.mono fun _ h => h.le⟩)
  · simp only [h1.not_gt, ite_false]
    have h2 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using h1))).tendsto.comp hf
    rwa [Complex.arg_ofReal_of_nonneg h1.le] at h2

namespace Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] {v₀ : V} {D : V → ℝ} {w : E → ℝ}

omit [DecidableEq E] [Fintype E] in
theorem sq_nonneg' (w : E → ℝ) : ∀ e, 0 ≤ w e ^ 2 := fun _ => sq_nonneg _

theorem im_pos_of_pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 < ((x : ℂ) + y * I).im := by simpa using hy

/-- The function `ψ` of `exists_green` in terms of the resolvent. -/
theorem green_eq (hG : G.Loopless) {z : ℂ} (hz : 0 < z.im) (x₀ : G.Cover v₀) :
    ∃ ψ : L2 (G.Cover v₀), G.jacobi v₀ D w ψ - z • ψ = unitVec x₀ ∧
      z.im * ‖ψ‖ ^ 2 ≤ ((G.physZ D (fun e => w e ^ 2) z x₀.proj)⁻¹).im ∧
      ψ x₀ = (G.physZ D (fun e => w e ^ 2) z x₀.proj)⁻¹ ∧
      ∀ e, G.Inc e x₀.proj → ψ (x₀.step e) =
        -w e * G.phys D (fun e => w e ^ 2) z (G.dartAt e x₀.proj) * (G.physZ D (fun e => w e ^ 2) z x₀.proj)⁻¹ := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_green (D := D) (w := w) hG hz x₀
  refine ⟨ψ, ?_, h2, h3, h4⟩
  ext x
  rw [L2.sub_apply, L2.smul_apply, h1, unitVec_apply]

/-- If the increase of the phase over `(x₁, x₂)` tends to zero, there is no spectrum in `(x₁, x₂)`. -/
theorem disjoint_of_phase (hG : G.Loopless) {x₁ x₂ : ℝ}
    (h : Tendsto (fun y => G.physPhase D (fun e => w e ^ 2) y x₂ - G.physPhase D (fun e => w e ^ 2) y x₁) (𝓝[>] 0) (𝓝 0)) :
    Disjoint (Ioo x₁ x₂) (spectrum ℝ (G.jacobi v₀ D w)) := by
  refine spectrum_disjoint_of_tendsto (jacobi_isSelfAdjoint D w) (δ := unitVec) eq_zero_of_unitVec
    (ρ := G.physRho D fun e => w e ^ 2) (fun y hy x => hasDerivAt_physPhase (sq_nonneg' w) hy x) (fun i x y hy => ?_) h
  obtain ⟨ψ, h1, h2, -, -⟩ := green_eq (D := D) (w := w) hG (im_pos_of_pos x hy) i
  refine ⟨ψ, h1, ?_⟩
  have h3 : ((x : ℂ) + y * I).im = y := by simp
  rw [h3] at h2
  exact h2.trans (Finset.single_le_sum (f := fun v => ((G.physZ D (fun e => w e ^ 2) ((x : ℂ) + y * I) v)⁻¹).im)
    (fun v _ => (inv_physZ_im_pos (sq_nonneg' w) (im_pos_of_pos x hy) v).le) (Finset.mem_univ _))

theorem monotone_physPhase {y : ℝ} (hy : 0 < y) : Monotone (G.physPhase D (fun e => w e ^ 2) y) := by
  refine monotone_of_hasDerivAt_nonneg (fun x => hasDerivAt_physPhase (sq_nonneg' w) hy x) fun x => ?_
  exact Finset.sum_nonneg fun v _ => (inv_physZ_im_pos (sq_nonneg' w) (im_pos_of_pos x hy) v).le

theorem tendsto_line (x : ℝ) : Tendsto (fun y : ℝ => (x : ℂ) + y * I) (𝓝[>] 0) (𝓝 x) := by
  have h : Continuous fun y : ℝ => (x : ℂ) + y * I := by fun_prop
  have := h.tendsto 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The entries of the resolvent at a real point outside the spectrum are limits. -/
theorem tendsto_res {x : ℝ} (hx : x ∉ spectrum ℝ (G.jacobi v₀ D w)) (u : L2 (G.Cover v₀)) (i : G.Cover v₀) :
    Tendsto (fun y : ℝ => res (G.jacobi v₀ D w) (x + y * I) u i) (𝓝[>] 0) (𝓝 (res (G.jacobi v₀ D w) x u i)) := by
  have h1 : ContinuousAt (res (G.jacobi v₀ D w)) x := (hasDerivAt_res (mem_resolventSet_ofReal.2 hx)).continuousAt
  have h2 : Continuous fun A : L2 (G.Cover v₀) →L[ℂ] L2 (G.Cover v₀) => ⟪unitVec i, A u⟫_ℂ := by fun_prop
  have h3 := (h2.continuousAt.tendsto.comp h1.tendsto).comp (tendsto_line x)
  simpa only [Function.comp_def, inner_unitVec] using h3

theorem eventually_resolventSet {x : ℝ} (hx : x ∉ spectrum ℝ (G.jacobi v₀ D w)) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, (x : ℂ) + y * I ∈ resolventSet ℂ (G.jacobi v₀ D w) :=
  (tendsto_line x).eventually ((spectrum.isOpen_resolventSet _).mem_nhds (mem_resolventSet_ofReal.2 hx))

variable (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S)
include hconn

omit [Fintype E] in
theorem exists_lift (v : V) : ∃ x : G.Cover v₀, x.proj = v := by
  classical
  by_contra h
  set S : Finset V := Finset.univ.filter fun v => ∃ x : G.Cover v₀, x.proj = v with hS
  obtain ⟨γ, h1, h2⟩ := hconn S ⟨v₀, by simpa [hS] using ⟨Cover.root G v₀, rfl⟩⟩ fun h3 => h (by
    have := Finset.mem_univ v
    rw [← h3, hS, Finset.mem_filter] at this; exact this.2)
  obtain ⟨x, hx⟩ := (Finset.mem_filter.1 h2).2
  refine h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, x.step γ.1, ?_⟩)
  have h4 : G.Inc γ.1 x.proj := by rw [hx, inc_iff_src_or_tgt]; exact Or.inr rfl
  rw [Cover.proj_step h4, hx]
  obtain ⟨e, b⟩ := γ
  cases b <;> simp [other, src, tgt]
  exact fun h => h.symm

/-- The limits of the solution at a real energy outside the spectrum. -/
theorem exists_limits (hG : G.Loopless) (hw : ∀ e, w e ≠ 0) {x : ℝ} (hx : x ∉ spectrum ℝ (G.jacobi v₀ D w))
    (h0 : ∀ i : G.Cover v₀, res (G.jacobi v₀ D w) x (unitVec i) i ≠ 0) :
    ∃ (c : V → ℝ) (μ : E × Bool → ℝ), (∀ v, c v ≠ 0) ∧ (∀ γ, μ γ ≠ 0) ∧
      (∀ v, Tendsto (fun y : ℝ => G.physZ D (fun e => w e ^ 2) (x + y * I) v) (𝓝[>] 0) (𝓝 (c v))) ∧
      (∀ γ, Tendsto (fun y : ℝ => G.phys D (fun e => w e ^ 2) (x + y * I) γ) (𝓝[>] 0) (𝓝 (μ γ))) ∧
      (∀ i : G.Cover v₀, (c i.proj : ℂ) = (res (G.jacobi v₀ D w) x (unitVec i) i)⁻¹) ∧
      ∀ (i : G.Cover v₀) (e : E), G.Inc e i.proj →
        (w e * μ (G.dartAt e i.proj) : ℂ) = -(res (G.jacobi v₀ D w) x (unitVec i) (i.step e) * (res (G.jacobi v₀ D w) x (unitVec i) i)⁻¹) := by
  have ha := sq_nonneg' w
  have h1 (i : G.Cover v₀) : ∀ᶠ y : ℝ in 𝓝[>] 0, G.physZ D (fun e => w e ^ 2) (x + y * I) i.proj =
      (res (G.jacobi v₀ D w) (x + y * I) (unitVec i) i)⁻¹ ∧ ∀ e, G.Inc e i.proj →
        G.phys D (fun e => w e ^ 2) (x + y * I) (G.dartAt e i.proj) = -(res (G.jacobi v₀ D w) (x + y * I) (unitVec i) (i.step e) *
          (res (G.jacobi v₀ D w) (x + y * I) (unitVec i) i)⁻¹) / w e := by
    filter_upwards [eventually_resolventSet hx, self_mem_nhdsWithin] with y h2 h3
    have hz := im_pos_of_pos x (y := y) h3
    obtain ⟨ψ, h4, -, h5, h6⟩ := green_eq (D := D) (w := w) hG hz i
    have h7 := res_unique h2 h4
    rw [← h7, h5, inv_inv]
    refine ⟨rfl, fun e he => ?_⟩
    have h8 : (w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw e)
    rw [h6 e he, mul_assoc, inv_mul_cancel₀ (physZ_ne_zero ha hz _)]
    field_simp
  have him (i : G.Cover v₀) : (res (G.jacobi v₀ D w) x (unitVec i) i).im = 0 := by
    rw [← inner_unitVec]
    exact res_inner_im (jacobi_isSelfAdjoint D w) (mem_resolventSet_ofReal.2 hx) _
  have hre (i : G.Cover v₀) : res (G.jacobi v₀ D w) x (unitVec i) i = ((res (G.jacobi v₀ D w) x (unitVec i) i).re : ℂ) :=
    Complex.ext rfl (by rw [him]; simp)
  choose ℓ hℓ using exists_lift (v₀ := v₀) hconn
  have hlimZ (i : G.Cover v₀) : Tendsto (fun y : ℝ => G.physZ D (fun e => w e ^ 2) (x + y * I) i.proj) (𝓝[>] 0)
      (𝓝 (res (G.jacobi v₀ D w) x (unitVec i) i)⁻¹) :=
    ((tendsto_res hx (unitVec i) i).inv₀ (h0 i)).congr' ((h1 i).mono fun y h => h.1.symm)
  have hlimM (i : G.Cover v₀) (e : E) (he : G.Inc e i.proj) :
      Tendsto (fun y : ℝ => G.phys D (fun e => w e ^ 2) (x + y * I) (G.dartAt e i.proj)) (𝓝[>] 0)
        (𝓝 (-(res (G.jacobi v₀ D w) x (unitVec i) (i.step e) * (res (G.jacobi v₀ D w) x (unitVec i) i)⁻¹) / w e)) :=
    ((((tendsto_res hx (unitVec i) (i.step e)).mul ((tendsto_res hx (unitVec i) i).inv₀ (h0 i))).neg).div_const _).congr'
      ((h1 i).mono fun y h => (h.2 e he).symm)
  set c : V → ℝ := fun v => ((res (G.jacobi v₀ D w) x (unitVec (ℓ v)) (ℓ v)).re)⁻¹ with hc
  have hcZ (v : V) : Tendsto (fun y : ℝ => G.physZ D (fun e => w e ^ 2) (x + y * I) v) (𝓝[>] 0) (𝓝 (c v)) := by
    have := hlimZ (ℓ v)
    rw [hℓ, hre] at this
    simpa [hc] using this
  have hc0 (v : V) : c v ≠ 0 := inv_ne_zero fun h => h0 (ℓ v) (by rw [hre, h]; simp)
  have hγ (γ : E × Bool) : G.Inc γ.1 (ℓ (G.src γ)).proj := by rw [hℓ, inc_iff_src_or_tgt]; exact Or.inl rfl
  have hγ' (γ : E × Bool) : G.dartAt γ.1 (ℓ (G.src γ)).proj = γ := by rw [hℓ]; exact dartAt_src hG γ
  set μ' : E × Bool → ℂ := fun γ => -(res (G.jacobi v₀ D w) x (unitVec (ℓ (G.src γ))) ((ℓ (G.src γ)).step γ.1) *
    (res (G.jacobi v₀ D w) x (unitVec (ℓ (G.src γ))) (ℓ (G.src γ)))⁻¹) / w γ.1 with hμ'
  have hμZ (γ : E × Bool) : Tendsto (fun y : ℝ => G.phys D (fun e => w e ^ 2) (x + y * I) γ) (𝓝[>] 0) (𝓝 (μ' γ)) := by
    have := hlimM (ℓ (G.src γ)) γ.1 (hγ γ)
    rwa [hγ'] at this
  have hμim (γ : E × Bool) : (μ' γ).im = 0 := by
    have h2 : Tendsto (fun y : ℝ => (G.phys D (fun e => w e ^ 2) (x + y * I) γ).im) (𝓝[>] 0) (𝓝 (μ' γ).im) :=
      (Complex.continuous_im.tendsto _).comp (hμZ γ)
    have h3 : Tendsto (fun y : ℝ => -(G.physZ D (fun e => w e ^ 2) (x + y * I) (G.src γ)).im / w γ.1 ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := (((Complex.continuous_im.tendsto _).comp (hcZ (G.src γ))).neg).div_const (w γ.1 ^ 2)
      simpa [Function.comp_def] using this
    have h4 : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 ≤ (G.phys D (fun e => w e ^ 2) (x + y * I) γ).im ∧
        (G.phys D (fun e => w e ^ 2) (x + y * I) γ).im ≤ -(G.physZ D (fun e => w e ^ 2) (x + y * I) (G.src γ)).im / w γ.1 ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hz := im_pos_of_pos x (y := y) hy
      refine ⟨(phys_im ha hz γ).le, ?_⟩
      rw [le_div_iff₀ (by have := hw γ.1; positivity), physZ_im, neg_neg]
      have h5 := Finset.single_le_sum (f := fun γ => w γ.1 ^ 2 * (G.phys D (fun e => w e ^ 2) ((x : ℂ) + y * I) γ).im)
        (s := Finset.univ.filter fun γ' => G.src γ' = G.src γ) (fun γ' _ => mul_nonneg (sq_nonneg _) (phys_im ha hz γ').le)
        (Finset.mem_filter.2 ⟨Finset.mem_univ γ, rfl⟩)
      linarith
    exact tendsto_nhds_unique h2 (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (h4.mono fun _ h => h.1) (h4.mono fun _ h => h.2))
  have hμre (γ : E × Bool) : μ' γ = ((μ' γ).re : ℂ) := Complex.ext rfl (by rw [hμim]; simp)
  have hμeq (γ : E × Bool) : μ' γ * (c (G.tgt γ) + (w γ.1 : ℂ) ^ 2 * μ' (rev γ)) = 1 := by
    have h2 := (hμZ γ).mul ((hcZ (G.tgt γ)).add ((hμZ (rev γ)).const_mul ((w γ.1 : ℂ) ^ 2)))
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h3 := (phys_sys (G := G) (D := D) ha (im_pos_of_pos x (y := y) hy)).eq γ
    simp only [par, Finset.mem_univ, ite_true, one_mul] at h3
    rw [← h3, physZ]; simp [par]
  refine ⟨c, fun γ => (μ' γ).re, hc0, fun γ h => ?_, hcZ, fun γ => by rw [← hμre]; exact hμZ γ, fun i => ?_, fun i e he => ?_⟩
  · have := hμeq γ
    have h' : (μ' γ).re = 0 := h
    rw [hμre γ, h'] at this; simp at this
  · exact tendsto_nhds_unique (hcZ i.proj) (hlimZ i)
  · have h2 := tendsto_nhds_unique (hμZ (G.dartAt e i.proj)) (hlimM i e he)
    simp only
    rw [← hμre, h2]
    have h8 : (w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw e)
    field_simp

end Multigraph

end JacobiGaps
