import JacobiGaps.Cover
import Mathlib.Logic.Function.Basic

/-!
# Changing the base point of the cover

For a vertex `x` of the cover over `v` there is a bijection from the cover with base vertex `v` that maps the base point to `x` and
commutes with all the maps `Cover.step e`.
-/

namespace JacobiGaps.Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {v₀ v : V}

namespace Cover

omit [DecidableEq E] in
@[simp] theorem proj_root : (root G v₀).proj = v₀ := rfl

theorem step_mk {e : E} {l : List E} (h : G.IsWalk v₀ (e :: l)) : (⟨e :: l, h⟩ : G.Cover v₀) = step e ⟨l, h.1⟩ :=
  Subtype.ext (stepList_of_inc h.2.2 h.2.1).symm

theorem step_mk' {e : E} {l : List E} (h : G.IsWalk v₀ (e :: l)) : step e (⟨e :: l, h⟩ : G.Cover v₀) = ⟨l, h.1⟩ :=
  Subtype.ext (stepList_cons_self e l)

theorem step_induction {p : G.Cover v₀ → Prop} (h0 : p (root G v₀)) (h1 : ∀ e y, p y → p (step e y)) (y : G.Cover v₀) : p y := by
  obtain ⟨l, hl⟩ := y
  induction l with
  | nil => exact h0
  | cons e l ih => rw [step_mk hl]; exact h1 e _ (ih hl.1)

theorem root_induction {p : G.Cover v₀ → Prop} (h1 : ∀ e y, p y → p (step e y)) (y : G.Cover v₀) (hy : p y) : p (root G v₀) := by
  obtain ⟨l, hl⟩ := y
  induction l with
  | nil => exact hy
  | cons e l ih => exact ih hl.1 (by rw [← step_mk' hl]; exact h1 e _ hy)

/-- Continue the walk `x` by the walk `y` and cancel. -/
def graft (x : G.Cover v₀) (y : G.Cover v) : G.Cover v₀ := y.1.foldr (fun e c => step e c) x

@[simp] theorem graft_root (x : G.Cover v₀) : graft x (root G v) = x := rfl

theorem proj_graft {x : G.Cover v₀} (hx : x.proj = v) (y : G.Cover v) : (graft x y).proj = y.proj := by
  obtain ⟨l, hl⟩ := y
  induction l with
  | nil => exact hx
  | cons e l ih =>
    have h1 := ih hl.1
    change (step e (graft x ⟨l, hl.1⟩)).proj = G.other e (G.endpt v l)
    have h2 : G.Inc e (graft x ⟨l, hl.1⟩).proj := by rw [h1]; exact hl.2.1
    rw [proj_step h2, h1]; rfl

theorem graft_step {x : G.Cover v₀} (hx : x.proj = v) (e : E) (y : G.Cover v) : graft x (step e y) = step e (graft x y) := by
  by_cases hi : G.Inc e y.proj
  · obtain ⟨l, hl⟩ := y
    by_cases h : l.head? = some e
    · obtain ⟨l', rfl⟩ : ∃ l', l = e :: l' := by cases l <;> simp_all
      rw [step_mk' hl]
      exact (step_step e _).symm
    · have h1 : step e (⟨l, hl⟩ : G.Cover v) = ⟨e :: l, hl, hi, h⟩ := (step_mk (G := G) ⟨hl, hi, h⟩).symm
      rw [h1]; rfl
  · rw [step_of_not_inc hi, step_of_not_inc (by rwa [proj_graft hx])]

theorem graft_surjective {x : G.Cover v₀} (hx : x.proj = v) : Function.Surjective (graft x : G.Cover v → G.Cover v₀) := by
  have h1 (e : E) (y : G.Cover v₀) (hy : y ∈ Set.range (graft x : G.Cover v → _)) : step e y ∈ Set.range (graft x : G.Cover v → _) := by
    obtain ⟨y', rfl⟩ := hy
    exact ⟨step e y', graft_step hx e y'⟩
  exact fun y => step_induction (root_induction h1 x ⟨root G v, rfl⟩) h1 y

theorem graft_bijective {x : G.Cover v₀} (hx : x.proj = v) : Function.Bijective (graft x : G.Cover v → G.Cover v₀) := by
  refine ⟨?_, graft_surjective hx⟩
  obtain ⟨r, hr⟩ := graft_surjective hx (root G v₀)
  have h1 : r.proj = v₀ := by rw [← proj_graft hx, hr]; rfl
  have h2 (y : G.Cover v₀) : graft x (graft r y) = y := by
    refine step_induction (p := fun y => graft x (graft r y) = y) hr (fun e y hy => ?_) y
    rw [graft_step h1, graft_step hx, hy]
  intro a b hab
  obtain ⟨a', rfl⟩ := graft_surjective h1 a
  obtain ⟨b', rfl⟩ := graft_surjective h1 b
  rw [h2, h2] at hab
  rw [hab]

/-- The bijection between the covers with different base points. -/
noncomputable def reroot (x : G.Cover v₀) : G.Cover x.proj ≃ G.Cover v₀ := Equiv.ofBijective (graft x) (graft_bijective rfl)

theorem reroot_root (x : G.Cover v₀) : reroot x (root G x.proj) = x := rfl

theorem reroot_step (x : G.Cover v₀) (e : E) (y : G.Cover x.proj) : reroot x (step e y) = step e (reroot x y) := graft_step rfl e y

theorem proj_reroot (x : G.Cover v₀) (y : G.Cover x.proj) : (reroot x y).proj = y.proj := proj_graft rfl y

theorem reroot_symm_step (x : G.Cover v₀) (e : E) (y : G.Cover v₀) : (reroot x).symm (step e y) = step e ((reroot x).symm y) := by
  rw [Equiv.symm_apply_eq, reroot_step, Equiv.apply_symm_apply]

theorem proj_reroot_symm (x : G.Cover v₀) (y : G.Cover v₀) : ((reroot x).symm y).proj = y.proj := by
  rw [← proj_reroot x, Equiv.apply_symm_apply]

end Cover

end JacobiGaps.Multigraph
