import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Common

/-!
# Finite multigraphs and their universal covers

A vertex of the universal cover of `G` with base vertex `v₀` is a walk in `G` that starts at `v₀` and never uses the same edge
twice in a row. For a graph without loops these are exactly the nonbacktracking walks. A walk is stored as the list of its edges,
the last edge first.
-/

namespace JacobiGaps

/-- A multigraph with vertex set `V` and edge set `E`. Every edge has two ends; parallel edges are allowed. -/
structure Multigraph (V E : Type*) where
  /-- The first end of an edge. -/
  fst : E → V
  /-- The second end of an edge. -/
  snd : E → V

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : Multigraph V E)

/-- No edge joins a vertex to itself. -/
def Loopless : Prop := ∀ e, G.fst e ≠ G.snd e

/-- The vertex `v` is an end of the edge `e`. -/
def Inc (e : E) (v : V) : Prop := G.fst e = v ∨ G.snd e = v

instance (e : E) (v : V) : Decidable (G.Inc e v) := inferInstanceAs (Decidable (_ ∨ _))

/-- The other end of `e`, seen from its end `v`. -/
def other (e : E) (v : V) : V := if G.fst e = v then G.snd e else G.fst e

omit [DecidableEq E] in
theorem inc_other (e : E) (v : V) : G.Inc e (G.other e v) := by
  unfold other Inc; split <;> simp

omit [DecidableEq E] in
theorem other_other {e : E} {v : V} (h : G.Inc e v) : G.other e (G.other e v) = v := by
  unfold Inc at h; unfold other
  by_cases h1 : G.fst e = v
  · simp only [h1, ite_true]
    split
    · next h2 => exact h2.symm
    · rfl
  · have h2 := h.resolve_left h1
    simp [h1, h2]

omit [DecidableEq E] in
theorem other_ne (hG : G.Loopless) (e : E) (v : V) : G.other e v ≠ v := by
  unfold other
  have := hG e
  by_cases h1 : G.fst e = v
  · simp only [h1, ite_true]; exact fun h2 => this (h1.trans h2.symm)
  · simp [h1]

/-- The vertex where a walk from `v₀` ends. The last edge of the walk is the head of the list. -/
def endpt (v₀ : V) : List E → V
  | [] => v₀
  | e :: x => G.other e (endpt v₀ x)

/-- `x` is a walk from `v₀` in which consecutive edges are different. -/
def IsWalk (v₀ : V) : List E → Prop
  | [] => True
  | e :: x => IsWalk v₀ x ∧ G.Inc e (G.endpt v₀ x) ∧ x.head? ≠ some e

/-- The vertices of the universal cover of `G` with base vertex `v₀`. -/
def Cover (v₀ : V) : Type _ := {x : List E // G.IsWalk v₀ x}

variable {G} {v₀ : V}

instance : DecidableEq (G.Cover v₀) := fun x y => decidable_of_iff (x.1 = y.1) Subtype.ext_iff.symm

omit [DecidableEq E] in
theorem isWalk_nil : G.IsWalk v₀ [] := trivial

/-- The covering map. -/
def Cover.proj (x : G.Cover v₀) : V := G.endpt v₀ x.1

/-- The base point of the cover. -/
def Cover.root (G : Multigraph V E) (v₀ : V) : G.Cover v₀ := ⟨[], trivial⟩

/-- Walk along the edge `e`, if `e` starts at the end of the walk; otherwise do nothing. -/
def stepList (G : Multigraph V E) (v₀ : V) (e : E) (x : List E) : List E :=
  if x.head? = some e then x.tail else if G.Inc e (G.endpt v₀ x) then e :: x else x

theorem stepList_cons_self (e : E) (x : List E) : stepList G v₀ e (e :: x) = x := by simp [stepList]

theorem stepList_of_inc {e : E} {x : List E} (h : x.head? ≠ some e) (hi : G.Inc e (G.endpt v₀ x)) :
    stepList G v₀ e x = e :: x := by simp [stepList, h, hi]

theorem stepList_of_not_inc {e : E} {x : List E} (hx : G.IsWalk v₀ x) (hi : ¬ G.Inc e (G.endpt v₀ x)) :
    stepList G v₀ e x = x := by
  have h : x.head? ≠ some e := by
    rintro h
    obtain ⟨y, rfl⟩ : ∃ y, x = e :: y := by cases x <;> simp_all
    exact hi (G.inc_other e _)
  simp [stepList, h, hi]

theorem isWalk_stepList (e : E) {x : List E} (hx : G.IsWalk v₀ x) : G.IsWalk v₀ (stepList G v₀ e x) := by
  by_cases hi : G.Inc e (G.endpt v₀ x)
  · by_cases h : x.head? = some e
    · obtain ⟨y, rfl⟩ : ∃ y, x = e :: y := by cases x <;> simp_all
      rw [stepList_cons_self]; exact hx.1
    · rw [stepList_of_inc h hi]; exact ⟨hx, hi, h⟩
  · rwa [stepList_of_not_inc hx hi]

theorem endpt_stepList {e : E} {x : List E} (hx : G.IsWalk v₀ x) (hi : G.Inc e (G.endpt v₀ x)) :
    G.endpt v₀ (stepList G v₀ e x) = G.other e (G.endpt v₀ x) := by
  by_cases h : x.head? = some e
  · obtain ⟨y, rfl⟩ : ∃ y, x = e :: y := by cases x <;> simp_all
    rw [stepList_cons_self]
    exact (G.other_other hx.2.1).symm
  · rw [stepList_of_inc h hi]; rfl

theorem stepList_stepList (e : E) {x : List E} (hx : G.IsWalk v₀ x) :
    stepList G v₀ e (stepList G v₀ e x) = x := by
  by_cases hi : G.Inc e (G.endpt v₀ x)
  · by_cases h : x.head? = some e
    · obtain ⟨y, rfl⟩ : ∃ y, x = e :: y := by cases x <;> simp_all
      rw [stepList_cons_self, stepList_of_inc hx.2.2 hx.2.1]
    · rw [stepList_of_inc h hi, stepList_cons_self]
  · rw [stepList_of_not_inc hx hi, stepList_of_not_inc hx hi]

/-- The lift of the edge `e` exchanges its two ends in the cover. Vertices of the cover that do not lie over an end of `e` stay
fixed. -/
def Cover.step (e : E) (x : G.Cover v₀) : G.Cover v₀ := ⟨stepList G v₀ e x.1, isWalk_stepList e x.2⟩

@[simp] theorem Cover.step_step (e : E) (x : G.Cover v₀) : (x.step e).step e = x :=
  Subtype.ext (stepList_stepList e x.2)

theorem Cover.proj_step {e : E} {x : G.Cover v₀} (h : G.Inc e x.proj) : (x.step e).proj = G.other e x.proj :=
  endpt_stepList x.2 h

theorem Cover.step_of_not_inc {e : E} {x : G.Cover v₀} (h : ¬ G.Inc e x.proj) : x.step e = x :=
  Subtype.ext (stepList_of_not_inc x.2 h)

theorem Cover.inc_proj_step {e : E} {x : G.Cover v₀} : G.Inc e (x.step e).proj ↔ G.Inc e x.proj := by
  by_cases h : G.Inc e x.proj
  · rw [Cover.proj_step h]; exact ⟨fun _ => h, fun _ => G.inc_other e _⟩
  · rw [Cover.step_of_not_inc h]

/-- `Cover.step e` as a permutation of the cover. -/
def Cover.stepEquiv (e : E) : G.Cover v₀ ≃ G.Cover v₀ :=
  ⟨Cover.step e, Cover.step e, Cover.step_step e, Cover.step_step e⟩

@[simp] theorem Cover.stepEquiv_apply (e : E) (x : G.Cover v₀) : Cover.stepEquiv e x = x.step e := rfl

end Multigraph

end JacobiGaps
