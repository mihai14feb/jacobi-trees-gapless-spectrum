import JacobiGaps.Cond
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cycles

`CycleIn G I` is a disjoint union of cycles in `G`. The vertices are `c i`, and the dart `r i` ends at `c i` and is followed by `r (σ i)`. We
compute the sums over the darts at a vertex if only the edges of the cycles and some further edges have a weight.
-/

open Complex

namespace JacobiGaps.Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- Disjoint cycles in `G`, with a direction. -/
structure CycleIn (I : Type*) where
  σ : Equiv.Perm I
  c : I → V
  r : I → E × Bool
  c_inj : Function.Injective c
  src_r : ∀ i, G.src (r (σ i)) = c i
  tgt_r : ∀ i, G.tgt (r i) = c i
  e_inj : Function.Injective fun i => (r i).1

namespace CycleIn

variable {G} {I : Type*} (C : G.CycleIn I)

/-- The dart that ends at `c i` in the other direction. -/
def l (i : I) : E × Bool := rev (C.r (C.σ i))

theorem src_r' (i : I) : G.src (C.r i) = C.c (C.σ.symm i) := by
  have := C.src_r (C.σ.symm i); rwa [Equiv.apply_symm_apply] at this

theorem tgt_l (i : I) : G.tgt (C.l i) = C.c i := by rw [l, tgt_rev, src_r]

theorem src_l (i : I) : G.src (C.l i) = C.c (C.σ i) := by rw [l, src_rev, tgt_r]

theorem r_inj {i i' : I} (h : C.r i = C.r i') : i = i' := C.e_inj (congrArg Prod.fst h)

theorem rev_r (i : I) : rev (C.r i) = C.l (C.σ.symm i) := by rw [l, Equiv.apply_symm_apply]

theorem rev_l (i : I) : rev (C.l i) = C.r (C.σ i) := by rw [l, rev_rev]

theorem l_inj {i i' : I} (h : C.l i = C.l i') : i = i' := by
  have h1 := C.e_inj (a₁ := C.σ i) (a₂ := C.σ i') (by simpa [l] using congrArg Prod.fst h)
  exact C.σ.injective h1

theorem r_ne_l (i i' : I) : C.r i ≠ C.l i' := by
  intro h
  have h1 : i = C.σ i' := C.e_inj (by simpa [l] using congrArg Prod.fst h)
  subst h1
  exact rev_ne (C.r (C.σ i')) h.symm

/-- The edge belongs to one of the cycles. -/
def On (e : E) : Prop := ∃ i, (C.r i).1 = e

theorem on_r (i : I) : C.On (C.r i).1 := ⟨i, rfl⟩

theorem on_l (i : I) : C.On (C.l i).1 := ⟨C.σ i, rfl⟩

/-- A dart on a cycle is one of the darts `r i` or `l i`. -/
theorem on_cases {γ : E × Bool} (h : C.On γ.1) : (∃ i, γ = C.r i) ∨ ∃ i, γ = C.l i := by
  obtain ⟨i, hi⟩ := h
  by_cases hb : (C.r i).2 = γ.2
  · exact Or.inl ⟨i, (Prod.ext hi hb).symm⟩
  · refine Or.inr ⟨C.σ.symm i, ?_⟩
    rw [← rev_r]
    refine Prod.ext hi.symm ?_
    simp only [rev]
    cases h1 : (C.r i).2 <;> cases h2 : γ.2 <;> simp_all

variable [Fintype I] [DecidableEq V]

/-- The set of vertices on the cycles. -/
def supp : Finset V := Finset.univ.image C.c

theorem mem_supp {v : V} : v ∈ C.supp ↔ ∃ i, C.c i = v := by simp [supp]

theorem c_mem (i : I) : C.c i ∈ C.supp := C.mem_supp.2 ⟨i, rfl⟩

theorem card_supp : C.supp.card = Fintype.card I := by
  rw [supp, Finset.card_image_of_injective _ C.c_inj, Finset.card_univ]

variable [Fintype E] [DecidableEq E]

omit [Fintype I] in
open Classical in
/-- Two darts of the cycles start at `c i`. -/
theorem sum_on (f : E × Bool → ℂ) (i : I) :
    ∑ γ with G.src γ = C.c i, (if C.On γ.1 then f γ else 0) = f (C.r (C.σ i)) + f (C.l (C.σ.symm i)) := by
  have h1 : (Finset.univ.filter fun γ : E × Bool => G.src γ = C.c i).filter (fun γ => C.On γ.1) =
      {C.r (C.σ i), C.l (C.σ.symm i)} := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases C.on_cases h2 with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [src_r'] at h1
        left; rw [← C.c_inj h1, Equiv.apply_symm_apply]
      · rw [src_l] at h1
        right; rw [← C.c_inj h1, Equiv.symm_apply_apply]
    · rintro (rfl | rfl)
      · exact ⟨C.src_r i, C.on_r _⟩
      · refine ⟨?_, C.on_l _⟩
        rw [src_l, Equiv.apply_symm_apply]
  rw [← Finset.sum_filter, h1, Finset.sum_pair (C.r_ne_l _ _)]

end CycleIn

end JacobiGaps.Multigraph
