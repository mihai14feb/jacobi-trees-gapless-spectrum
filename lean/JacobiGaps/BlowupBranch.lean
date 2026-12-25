import JacobiGaps.BlowupZero

/-!
# The branch of solutions for a cycle with chords of small weight
-/

open Complex Finset Filter Topology
open scoped ComplexConjugate

namespace JacobiGaps.Multigraph.ChordData

variable {V E : Type*} {G : Multigraph V E} {ι : Type*} [Fintype E] [Nonempty ι] {C : G.CycleIn ι} {x₀ : ι} (T : ChordData C x₀)

variable [DecidableEq V] [Fintype ι]

omit [DecidableEq V] in
theorem contDiffAt_mx (q : ℂ × ℂ) {X : Unk ι E} (h : T.Ok X) :
    ContDiffAt ℂ 1 (fun q : (ℂ × ℂ) × Unk ι E => T.mx q.1.1 q.2) (q, X) := by
  refine contDiffAt_pi.2 fun γ => ?_
  rcases C.dart_cases' γ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | h1
  · simp only [mx, C.glue_r, R]
    have h2 : ContDiffAt ℂ 1 (fun q : (ℂ × ℂ) × Unk ι E => rat C.σ T.u T.p T.B q.2.1.1 x) (q, X) :=
      ContDiffAt.comp (g := fun ζ => rat C.σ T.u T.p T.B ζ x) (q, X) (contDiffAt_rat h.1 x) (by fun_prop)
    exact h2.add (by fun_prop)
  · simp only [mx, C.glue_l, L]
    have h2 : ContDiffAt ℂ 1 (fun q : (ℂ × ℂ) × Unk ι E => rat C.σ.symm T.u T.A' T.B' q.2.2.1.1 x) (q, X) :=
      ContDiffAt.comp (g := fun ζ => rat C.σ.symm T.u T.A' T.B' ζ x) (q, X) (contDiffAt_rat h.2 x) (by fun_prop)
    exact h2.add (by fun_prop)
  · simp only [mx, C.glue_off _ _ _ h1]
    fun_prop

omit [Fintype ι] in
theorem contDiff_W (x : ι) : ContDiff ℂ 1 fun Q : Darts E => T.W Q x := by
  unfold W outSum
  exact ContDiff.sum fun γ _ => by fun_prop

variable [Fintype V]

theorem contDiff_pr : ContDiff ℂ 1 T.pr := by
  unfold pr
  refine ContDiff.prodMk (contDiff_pi.2 fun w => ?_) (ContDiff.prodMk contDiff_const (contDiff_pi.2 fun e => ?_))
  · by_cases h : w ∈ C.supp <;> simp only [h, ite_true, ite_false] <;> fun_prop
  · fun_prop

theorem contDiffAt_F (q : ℂ × ℂ) {X : Unk ι E} (h : T.Ok X) : ContDiffAt ℂ 1 T.F (q, X) := by
  have hW (x : ι) : ContDiffAt ℂ 1 (fun q : (ℂ × ℂ) × Unk ι E => T.W q.2.2.2 x) (q, X) :=
    (T.contDiff_W x).contDiffAt.comp (f := fun q : (ℂ × ℂ) × Unk ι E => q.2.2.2) (q, X) (by fun_prop)
  refine ContDiffAt.prodMk (ContDiffAt.prodMk (by fun_prop) (contDiffAt_pi.2 fun x => ?_))
    (ContDiffAt.prodMk (ContDiffAt.prodMk (by fun_prop) (contDiffAt_pi.2 fun x => ?_)) (contDiffAt_pi.2 fun γ => ?_))
  · have h2 : ContDiffAt ℂ 1 (fun q : (ℂ × ℂ) × Unk ι E => rat C.σ T.u T.p T.B q.2.1.1 x) (q, X) :=
      ContDiffAt.comp (g := fun ζ => rat C.σ T.u T.p T.B ζ x) (q, X) (contDiffAt_rat h.1 x) (by fun_prop)
    unfold half
    exact (ContDiffAt.div (by fun_prop) h2 (rat_ne_zero T.hu0 h.1 x)).sub
      ((h2.add (by fun_prop)).mul (ContDiffAt.add (by fun_prop) (hW x)))
  · have h2 : ContDiffAt ℂ 1 (fun q : (ℂ × ℂ) × Unk ι E => rat C.σ.symm T.u T.A' T.B' q.2.2.1.1 x) (q, X) :=
      ContDiffAt.comp (g := fun ζ => rat C.σ.symm T.u T.A' T.B' ζ x) (q, X) (contDiffAt_rat h.2 x) (by fun_prop)
    unfold half
    exact (ContDiffAt.div (by fun_prop) h2 (rat_ne_zero T.hu0 h.2 x)).sub
      ((h2.add (by fun_prop)).mul (ContDiffAt.add (by fun_prop) (hW x)))
  · by_cases h1 : C.On γ.1
    · simp only [h1, ite_true]; fun_prop
    · simp only [h1, ite_false]
      have h2 : ContDiffAt ℂ 1 (fun q : (ℂ × ℂ) × Unk ι E => (T.pr q.1, T.mx q.1.1 q.2)) (q, X) :=
        ContDiffAt.prodMk (T.contDiff_pr.contDiffAt.comp (f := fun q : (ℂ × ℂ) × Unk ι E => q.1) (q, X) (by fun_prop)) (T.contDiffAt_mx q h)
      have h3 : ContDiffAt ℂ 1 (fun q => G.eqn q γ) (T.pr q, T.mx q.1 X) := contDiffAt_pi.1 (contDiff_eqn (G := G) (n := 1)).contDiffAt γ
      exact h3.comp (f := fun q : (ℂ × ℂ) × Unk ι E => (T.pr q.1, T.mx q.1.1 q.2)) (q, X) h2

variable [DecidableEq E]

/-- The branch of solutions. -/
theorem exists_solutions : ∃ M : ℂ × ℂ → Darts E,
    (∀ x, M (0, 0) (C.r x) = rat C.σ T.u T.p T.B 0 x) ∧ (∀ x, M (0, 0) (C.l x) = rat C.σ.symm T.u T.A' T.B' 0 x) ∧
    (∀ γ, ¬ C.On γ.1 → M (0, 0) γ = T.Q₀ γ) ∧
    ∀ᶠ q in 𝓝 (0, 0), DifferentiableAt ℂ M q ∧ G.Sys (T.pr q) (M q) ∧ (q.1 ≠ 0 → G.Nondeg (T.pr q) (M q)) := by
  obtain ⟨X, h1, h2, h3, h0⟩ := T.exists_base
  have hok := T.ok_base h1 h2
  have hF := T.contDiffAt_F (0, 0) hok
  obtain ⟨N, hN0, hN⟩ := exists_smooth_branch hF h0 fun d hd => T.inj_base h1 h2 h3 h0 (hF.differentiableAt one_ne_zero) hd
  refine ⟨fun q => T.mx q.1 (N q), fun x => ?_, fun x => ?_, fun γ hγ => ?_, ?_⟩
  · simp only [hN0, mx, C.glue_r, R, h1, zero_mul, add_zero]
  · simp only [hN0, mx, C.glue_l, L, h2, zero_mul, add_zero]
  · simp only [hN0, mx, C.glue_off _ _ _ hγ, h3]
  · have hc : ContinuousAt N (0, 0) := hN.self_of_nhds.1.continuousAt
    have h4 : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)), T.Ok (N q) := hc.eventually (by rw [hN0]; exact T.eventually_ok hok)
    filter_upwards [hN, h4] with q h5 h6
    refine ⟨?_, T.sys_of_zero h6 h5.2.1, fun hc => T.nondeg_of_inj hc h6 h5.2.2.1 h5.2.2.2⟩
    have h7 := (T.contDiffAt_mx q h6).differentiableAt one_ne_zero
    exact h7.comp (f := fun q => (q, N q)) q (differentiableAt_id.prodMk h5.1)

end JacobiGaps.Multigraph.ChordData
