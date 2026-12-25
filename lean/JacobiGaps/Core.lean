import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Basic

/-!
# Lists as paths and cycles

`A u v` says that `u` and `v` are joined by an edge, `D u v` that they are joined by at least two edges. A path is a list without repetition in
which neighbours are joined. A cycle is a list `h :: P` where `P` is a path and `h` is joined to both ends of `P`.
-/

open List

namespace JacobiGaps.Core

variable {V : Type*}

/-- `P` is a path from `x` to `y`. -/
structure Pth (A : V → V → Prop) (P : List V) (x y : V) : Prop where
  chain : P.IsChain A
  nodup : P.Nodup
  head : P.head? = some x
  last : P.getLast? = some y

/-- `P` closes to a cycle with the vertex `h`. -/
structure Clo (A D : V → V → Prop) (h : V) (P : List V) (x y : V) : Prop where
  pth : Pth A P x y
  notMem : h ∉ P
  left : A h x
  right : A h y
  two : x = y → D h x

/-- A cycle. -/
def Cyc (A D : V → V → Prop) (l : List V) : Prop := ∃ h P x y, l = h :: P ∧ Clo A D h P x y

/-- `A` and `D` are the relations of a graph without loops. -/
structure Sim (A D : V → V → Prop) : Prop where
  symm : ∀ {u v}, A u v → A v u
  irr : ∀ v, ¬ A v v
  dsymm : ∀ {u v}, D u v → D v u
  adj : ∀ {u v}, D u v → A u v

/-- The hypotheses on the graph: minimal degree three and no two disjoint cycles. -/
structure Gr (A D : V → V → Prop) : Prop extends Sim A D where
  deg : ∀ v p q, (∀ w, A v w → w = p ∨ w = q) → D v p ∨ D v q
  meet : ∀ l l', Cyc A D l → Cyc A D l' → ∃ v, v ∈ l ∧ v ∈ l'

/-- `F` contains no cycle. -/
def Acy (A D : V → V → Prop) (F : Set V) : Prop := ∀ l, Cyc A D l → ∃ v ∈ l, v ∉ F

/-- `P` is a longest path in `F`. -/
structure Long (A : V → V → Prop) (F : Set V) (P : List V) (x y : V) : Prop where
  pth : Pth A P x y
  sub : ∀ v ∈ P, v ∈ F
  max : ∀ Q x' y', Pth A Q x' y' → (∀ v ∈ Q, v ∈ F) → Q.length ≤ P.length

variable {A D : V → V → Prop}

theorem Pth.ne {P : List V} {x y : V} (h : Pth A P x y) : P ≠ [] := by rintro rfl; simpa using h.head

theorem Pth.head_mem {P : List V} {x y : V} (h : Pth A P x y) : x ∈ P := List.mem_of_mem_head? h.head

theorem Pth.last_mem {P : List V} {x y : V} (h : Pth A P x y) : y ∈ P := List.mem_of_mem_getLast? h.last

theorem Pth.eq_cons {P : List V} {x y : V} (h : Pth A P x y) : ∃ P', P = x :: P' := by
  have := h.head
  cases P with
  | nil => simp at this
  | cons a P => simp only [head?_cons, Option.some.injEq] at this; exact ⟨P, by rw [this]⟩

theorem Pth.eq_concat {P : List V} {x y : V} (h : Pth A P x y) : ∃ P', P = P' ++ [y] := by
  obtain ⟨P', h1⟩ := List.getLast?_eq_some_iff.1 h.last
  exact ⟨P', h1⟩

theorem Pth.reverse (hs : ∀ {u v}, A u v → A v u) {P : List V} {x y : V} (h : Pth A P x y) : Pth A P.reverse y x :=
  ⟨isChain_reverse.2 (h.chain.imp fun _ _ h => hs h), nodup_reverse.2 h.nodup, by rw [head?_reverse, h.last], by rw [getLast?_reverse, h.head]⟩

theorem Pth.single (x : V) : Pth A [x] x x := ⟨isChain_singleton x, nodup_singleton x, rfl, rfl⟩

theorem Pth.cons {P : List V} {x y w : V} (h : Pth A P x y) (hw : A w x) (hP : w ∉ P) : Pth A (w :: P) w y := by
  obtain ⟨P', rfl⟩ := h.eq_cons
  refine ⟨isChain_cons_cons.2 ⟨hw, h.chain⟩, nodup_cons.2 ⟨hP, h.nodup⟩, rfl, ?_⟩
  rw [getLast?_cons_cons]; exact h.last

theorem Pth.append {P Q : List V} {x y x' y' : V} (h : Pth A P x y) (h' : Pth A Q x' y') (hw : A y x') (hP : ∀ v ∈ P, v ∉ Q) :
    Pth A (P ++ Q) x y' := by
  refine ⟨isChain_append.2 ⟨h.chain, h'.chain, fun a ha b hb => ?_⟩, nodup_append'.2 ⟨h.nodup, h'.nodup, fun a ha hb => hP a ha hb⟩, ?_, ?_⟩
  · rw [h.last] at ha; rw [h'.head] at hb
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    exact hw
  · rw [head?_append, h.head]; rfl
  · rw [getLast?_append, h'.last]; rfl

/-- Two parts of a path. -/
theorem Pth.split {L M : List V} {x y w : V} (h : Pth A (L ++ w :: M) x y) :
    (L = [] ∧ x = w ∨ ∃ u, Pth A L x u ∧ A u w) ∧ (M = [] ∧ y = w ∨ ∃ u, Pth A M u y ∧ A w u) ∧ Pth A (L ++ [w]) x w ∧ Pth A (w :: M) w y := by
  obtain ⟨h1, h2, h3⟩ := isChain_append.1 h.chain
  have h4 := nodup_append'.1 h.nodup
  have hL : L = [] ∧ x = w ∨ ∃ u, Pth A L x u ∧ A u w := by
    rcases List.eq_nil_or_concat L with rfl | ⟨L', u, rfl⟩
    · exact Or.inl ⟨rfl, by simpa using h.head.symm⟩
    · refine Or.inr ⟨u, ⟨h1, h4.1, ?_, by simp⟩, h3 u (by simp) w (by simp)⟩
      have := h.head
      rw [head?_append] at this
      cases L' <;> simpa using this
  have hy : (w :: M).getLast? = some y := by
    have := h.last
    rwa [getLast?_append_of_ne_nil _ (cons_ne_nil _ _)] at this
  have hM : Pth A (w :: M) w y := ⟨h2, h4.2.1, rfl, hy⟩
  refine ⟨hL, ?_, ?_, hM⟩
  · cases M with
    | nil => exact Or.inl ⟨rfl, by simpa using hy.symm⟩
    | cons u M =>
      refine Or.inr ⟨u, ⟨h2.tail, h4.2.1.of_cons, rfl, ?_⟩, (isChain_cons_cons.1 h2).1⟩
      rwa [getLast?_cons_cons] at hy
  · rcases hL with ⟨rfl, rfl⟩ | ⟨u, hu, hu'⟩
    · exact Pth.single _
    · exact hu.append (Pth.single w) hu' fun v hv hv' => h4.2.2 hv (by simp at hv'; simp [hv'])

theorem Pth.ne_of_length {P : List V} {x y : V} (h : Pth A P x y) (hl : 2 ≤ P.length) : x ≠ y := by
  obtain ⟨P', rfl⟩ := h.eq_cons
  rintro rfl
  have h1 := h.last
  cases P' with
  | nil => simp at hl
  | cons a P' =>
    rw [getLast?_cons_cons] at h1
    exact (nodup_cons.1 h.nodup).1 (List.mem_of_mem_getLast? h1)

theorem Clo.cyc {h : V} {P : List V} {x y : V} (hc : Clo A D h P x y) : Cyc A D (h :: P) := ⟨h, P, x, y, rfl, hc⟩

/-- A path of length at least two whose ends are joined to `h`. -/
theorem cyc_of_path {h : V} {P : List V} {x y : V} (hP : Pth A P x y) (hh : h ∉ P) (hx : A h x) (hy : A h y) (hxy : x ≠ y) :
    Cyc A D (h :: P) := Clo.cyc ⟨hP, hh, hx, hy, fun h => absurd h hxy⟩

theorem exists_long [Fintype V] {F : Set V} {v : V} (hv : v ∈ F) : ∃ P x y, Long A F P x y := by
  by_contra hc
  push Not at hc
  have h1 (n : ℕ) : ∃ P x y, Pth A P x y ∧ (∀ v ∈ P, v ∈ F) ∧ n ≤ P.length := by
    induction n with
    | zero => exact ⟨[v], v, v, Pth.single v, by simpa using hv, by simp⟩
    | succ n ih =>
      obtain ⟨P, x, y, h2, h3, h4⟩ := ih
      by_contra h5
      push Not at h5
      exact hc P x y ⟨h2, h3, fun Q x' y' h6 h7 => by have := h5 Q x' y' h6 h7; omega⟩
  obtain ⟨P, x, y, h2, -, h3⟩ := h1 (Fintype.card V + 1)
  have := h2.nodup.length_le_card
  omega

namespace Sim

variable (H : Sim A D)
include H

theorem ne {u v : V} (h : A u v) : u ≠ v := by rintro rfl; exact H.irr _ h

/-- A cycle can start at each of its vertices. -/
theorem rotate {l : List V} (hl : Cyc A D l) {p : V} (hp : p ∈ l) :
    ∃ P x y, Clo A D p P x y ∧ (∀ v, v ∈ p :: P ↔ v ∈ l) ∧ (p :: P).length = l.length := by
  obtain ⟨h, P, x, y, rfl, hc⟩ := hl
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨P, x, y, hc, fun _ => Iff.rfl, rfl⟩
  obtain ⟨L, M, rfl⟩ := List.append_of_mem hp
  obtain ⟨h1, h2, -, -⟩ := hc.pth.split
  have h3 := nodup_append'.1 hc.pth.nodup
  have h4 := nodup_cons.1 h3.2.1
  have h5 := hc.notMem
  simp only [mem_append, mem_cons, not_or] at h5
  -- the part after `h`
  have hA : ∃ u, Pth A (h :: L) h u ∧ A u p ∧ (L = [] → u = h) ∧ (L ≠ [] → u ∈ L) := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨u, hu, hu'⟩
    · exact ⟨h, Pth.single h, hc.left, fun _ => rfl, fun h => absurd rfl h⟩
    · exact ⟨u, hu.cons hc.left h5.1, hu', fun h => absurd h hu.ne, fun _ => hu.last_mem⟩
  obtain ⟨u, hu, hu', hu1, hu2⟩ := hA
  have hpL : p ∉ L := fun h => h3.2.2 h (by simp)
  have hph : p ≠ h := fun h => h5.2.1 h.symm
  rcases h2 with ⟨rfl, rfl⟩ | ⟨u', hu3, hu4⟩
  · refine ⟨h :: L, h, u, ⟨hu, by simp [hpL, hph], H.symm hc.right, H.symm hu', fun h6 => ?_⟩, fun v => by simp; tauto, by simp⟩
    by_cases hL : L = []
    · subst hL
      have : x = y := by simpa using hc.pth.head.symm
      exact H.dsymm (this ▸ hc.two this)
    · exact absurd (h6 ▸ hu2 hL) h5.1
  · refine ⟨M ++ h :: L, u', u, ⟨hu3.append hu (H.symm hc.right) fun v hv hv' => ?_, ?_, hu4, H.symm hu', fun h6 => ?_⟩, fun v => by simp; tauto, by simp; omega⟩
    · rcases mem_cons.1 hv' with rfl | hv'
      · exact h5.2.2 hv
      · exact h3.2.2 hv' (by simp [hv])
    · simp [hpL, hph, h4.1]
    · subst h6
      rcases mem_cons.1 hu.last_mem with h7 | h7
      · exact absurd (h7 ▸ hu3.head_mem) h5.2.2
      · exact absurd hu3.head_mem fun h => h3.2.2 h7 (by simp [h])

theorem two {l : List V} (hl : Cyc A D l) {v : V} (hv : v ∈ l) : ∃ p ∈ l, ∃ q ∈ l, A v p ∧ A v q ∧ (p = q → D v p) := by
  obtain ⟨P, x, y, h, h1, -⟩ := H.rotate hl hv
  exact ⟨x, (h1 x).1 (mem_cons_of_mem _ h.pth.head_mem), y, (h1 y).1 (mem_cons_of_mem _ h.pth.last_mem), h.left, h.right, h.two⟩

theorem long_reverse {F : Set V} {P : List V} {x y : V} (h : Long A F P x y) : Long A F P.reverse y x :=
  ⟨h.pth.reverse H.symm, fun v hv => h.sub v (mem_reverse.1 hv), fun Q x' y' h1 h2 => by rw [length_reverse]; exact h.max Q x' y' h1 h2⟩

/-- The first vertex of a longest path has at most one neighbour in `F`. -/
theorem long_head {F : Set V} (hF : Acy A D F) {P : List V} {x y : V} (h : Long A F (x :: P) x y) {w : V} (hw : A x w) (hwF : w ∈ F) :
    ¬ D x w ∧ ∃ P', P = w :: P' := by
  have hxF := h.sub x (by simp)
  have hx := nodup_cons.1 h.pth.nodup
  have h1 : w ∈ P := by
    by_contra h1
    have h2 := h.max _ _ _ (h.pth.cons (H.symm hw) (by simp [h1, (H.ne hw).symm])) fun v hv => by
      rcases mem_cons.1 hv with rfl | hv
      · exact hwF
      · exact h.sub v hv
    simp only [length_cons] at h2; omega
  refine ⟨fun h2 => ?_, ?_⟩
  · obtain ⟨v, h3, h4⟩ := hF _ (Clo.cyc (P := [w]) ⟨Pth.single w, by simpa using H.ne hw, hw, hw, fun _ => h2⟩)
    rcases mem_cons.1 h3 with rfl | h3
    · exact h4 hxF
    · rw [mem_singleton.1 h3] at h4; exact h4 hwF
  · obtain ⟨L, M, rfl⟩ := List.append_of_mem h1
    cases L with
    | nil => exact ⟨M, rfl⟩
    | cons a L =>
      exfalso
      have h3 : Pth A (a :: L ++ w :: M) a y := by
        refine ⟨h.pth.chain.tail, hx.2, rfl, ?_⟩
        have := h.pth.last
        rwa [cons_append, getLast?_cons_cons] at this
      have h4 := h3.split.2.2.1
      have h5 : a ≠ w := h4.ne_of_length (by simp)
      obtain ⟨v, h6, h7⟩ := hF _ (cyc_of_path (h := x) h4 (fun h6 => hx.1 (by simp at h6 ⊢; tauto)) (isChain_cons_cons.1 h.pth.chain).1 hw h5)
      exact h7 (h.sub v (by simp at h6 ⊢; tauto))

/-- A further neighbour of the second vertex is the first vertex of another longest path. -/
theorem long_second {F : Set V} (hF : Acy A D F) {P : List V} {x y z : V} (h : Long A F (x :: z :: P) x y) {w : V} (hw : A z w) (hwF : w ∈ F)
    (hwx : w ≠ x) (hwP : P.head? ≠ some w) : w ∉ x :: z :: P ∧ Long A F (w :: z :: P) w y := by
  have hz : Pth A (z :: P) z y := by
    have := h.pth
    exact ⟨this.chain.tail, this.nodup.of_cons, rfl, by have h1 := this.last; rwa [getLast?_cons_cons] at h1⟩
  have h1 : w ∉ P := by
    intro h1
    obtain ⟨L, M, rfl⟩ := List.append_of_mem h1
    cases L with
    | nil => simp at hwP
    | cons a L =>
      have h3 : Pth A (a :: L ++ w :: M) a y := by
        refine ⟨hz.chain.tail, hz.nodup.of_cons, rfl, ?_⟩
        have := hz.last
        rwa [cons_append, getLast?_cons_cons] at this
      have h4 := h3.split.2.2.1
      obtain ⟨v, h6, h7⟩ := hF _ (cyc_of_path (h := z) h4 (fun h6 => (nodup_cons.1 hz.nodup).1 (by simp at h6 ⊢; tauto))
        (isChain_cons_cons.1 hz.chain).1 hw (h4.ne_of_length (by simp)))
      exact h7 (h.sub v (by simp at h6 ⊢; tauto))
  have h2 : w ∉ z :: P := by simp [h1, (H.ne hw).symm]
  refine ⟨by simp only [mem_cons, not_or] at h2 ⊢; exact ⟨hwx, h2⟩, hz.cons (H.symm hw) h2, fun v hv => ?_, fun Q x' y' h3 h4 => ?_⟩
  · rcases mem_cons.1 hv with rfl | hv
    · exact hwF
    · exact h.sub v (mem_cons_of_mem _ hv)
  · have := h.max Q x' y' h3 h4; simpa using this

end Sim

theorem Gr.acy_compl (H : Gr A D) {l : List V} (hl : Cyc A D l) : Acy A D {v | v ∉ l} := fun l' hl' => by
  obtain ⟨v, h1, h2⟩ := H.meet l l' hl hl'
  exact ⟨v, h2, fun h => h h1⟩

end JacobiGaps.Core
