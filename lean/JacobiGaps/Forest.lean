import JacobiGaps.Graph
import JacobiGaps.Reroot

/-!
# Graphs in which one vertex lies on every cycle

If `h` lies on every cycle, the other vertices span a forest. We use this only through an induction: the forest grows by one vertex at a time,
and the new vertex has at most one edge to the old vertices. The first application transports the fibre over one vertex of each tree to the
fibres over the other vertices of the tree.
-/

open Finset

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E}

theorem sim (hG : G.Loopless) : Core.Sim G.Adj G.Dbl where
  symm := fun ⟨e, h⟩ => ⟨e, h.symm⟩
  irr := fun v ⟨e, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hG e (h1.trans h2.symm)
  dsymm := fun ⟨e, e', h, h1, h2⟩ => ⟨e, e', h, h1.symm, h2.symm⟩
  adj := fun ⟨e, _, _, h1, _⟩ => ⟨e, h1⟩

theorem hasCycleAvoiding_of_cyc {h : V} {l : List V} (hl : Core.Cyc G.Adj G.Dbl l) (hh : h ∉ l) : G.HasCycleAvoiding h := by
  obtain ⟨p, P, x, y, rfl, hP⟩ := hl
  obtain ⟨P', rfl⟩ := hP.pth.eq_cons
  have h1 := hP.pth.cons hP.left hP.notMem
  obtain ⟨C, hσ, -, h2⟩ := exists_cycleIn_of_list (n := P'.length) (by simp) h1.chain h1.nodup h1.head h1.last
    (by obtain ⟨e, he⟩ := hP.right; exact ⟨e, he.symm⟩) fun h2 => by
      rw [List.length_eq_zero_iff.1 h2] at hP
      have h3 : x = y := by simpa using hP.pth.last
      exact h3 ▸ hP.two h3
  refine ⟨_, C.c, fun i => (C.r (i + 1)).1, C.c_inj, fun i k hik => add_right_cancel (C.e_inj hik), fun i => ?_, fun i hi => hh (hi ▸ h2 i)⟩
  have h3 := C.src_r i
  have h4 := C.tgt_r (i + 1)
  rw [hσ] at h3
  simp only [src, tgt] at h3 h4
  cases hb : (C.r (i + 1)).2 <;> simp only [hb, ite_true, Bool.false_eq_true, ite_false] at h3 h4
  · exact Or.inr ⟨h4, h3⟩
  · exact Or.inl ⟨h3, h4⟩

/-- Every nonempty set of vertices that does not contain `h` has a vertex with at most one edge to the set. -/
theorem exists_leaf [Fintype V] (hG : G.Loopless) {h : V} (hc : ¬ G.HasCycleAvoiding h) {S : Finset V} (hS : S.Nonempty) (hh : h ∉ S) :
    ∃ v ∈ S, ∀ e e' u u', u ∈ S → u' ∈ S → G.Joins e v u → G.Joins e' v u' → e = e' := by
  obtain ⟨v, hv⟩ := hS
  have hF : Core.Acy G.Adj G.Dbl (S : Set V) := fun l hl => by
    by_contra h1
    push Not at h1
    exact hc (hasCycleAvoiding_of_cyc hl fun h2 => hh (h1 h h2))
  obtain ⟨P, x, y, hP⟩ := Core.exists_long (A := G.Adj) (F := (S : Set V)) hv
  obtain ⟨P', rfl⟩ := hP.pth.eq_cons
  refine ⟨x, hP.sub x (by simp), fun e e' u u' hu hu' h1 h2 => ?_⟩
  obtain ⟨h3, Q, h4⟩ := (sim hG).long_head hF hP ⟨e, h1⟩ hu
  obtain ⟨-, Q', h5⟩ := (sim hG).long_head hF hP ⟨e', h2⟩ hu'
  obtain rfl : u = u' := by rw [h4] at h5; exact (List.cons_eq_cons.1 h5).1
  by_contra h6
  exact h3 ⟨e, e', h6, h1, h2⟩

/-- Induction over the forest. -/
theorem forest_induction [Fintype V] [DecidableEq V] (hG : G.Loopless) {h : V} (hc : ¬ G.HasCycleAvoiding h) {p : Finset V → Prop} (h0 : p ∅)
    (h1 : ∀ S v, v ∉ S → (∀ e e' u u', u ∈ S → u' ∈ S → G.Joins e v u → G.Joins e' v u' → e = e') → p S → p (insert v S)) :
    p (univ.erase h) := by
  have key (n : ℕ) : ∀ S : Finset V, S.card = n → h ∉ S → p S := by
    induction n with
    | zero => intro S hS _; rw [card_eq_zero.1 hS]; exact h0
    | succ n ih =>
      intro S hS hh
      obtain ⟨v, hv, h2⟩ := exists_leaf hG hc (card_pos.1 (by omega)) hh
      have h3 := h1 (S.erase v) v (notMem_erase v S) (fun e e' u u' hu hu' => h2 e e' u u' (mem_of_mem_erase hu) (mem_of_mem_erase hu'))
        (ih _ (by rw [card_erase_of_mem hv]; omega) fun h => hh (mem_of_mem_erase h))
      rwa [insert_erase hv] at h3
  exact key _ _ rfl (notMem_erase h _)

variable [DecidableEq V] [DecidableEq E]

/-- The fibres over the vertices of a tree, seen from the fibre over one vertex `r v` of the tree. -/
structure Unroll (G : Multigraph V E) (v₀ h : V) (S : Finset V) where
  r : V → V
  τ : V → G.Cover v₀ ≃ G.Cover v₀
  r_mem : ∀ v ∈ S, r v ∈ S
  r_r : ∀ v ∈ S, r (r v) = r v
  proj : ∀ v ∈ S, ∀ y, (τ v y).proj = v ↔ y.proj = r v
  r_eq : ∀ e u v, u ∈ S → v ∈ S → G.Joins e u v → r u = r v
  step : ∀ e u v, u ∈ S → v ∈ S → G.Joins e u v → ∀ y, y.proj = r u → (τ u y).step e = τ v y
  first : ∀ v ∈ S, ∀ y, (τ v y).1.find? (fun e => decide (G.Inc e h)) = y.1.find? (fun e => decide (G.Inc e h))

theorem Cover.find_step {v₀ h : V} {e : E} (he : ¬ G.Inc e h) (x : G.Cover v₀) :
    (x.step e).1.find? (fun e => decide (G.Inc e h)) = x.1.find? (fun e => decide (G.Inc e h)) := by
  change (stepList G v₀ e x.1).find? _ = _
  unfold stepList
  split
  · next h1 =>
    obtain ⟨y, hy⟩ : ∃ y, x.1 = e :: y := by
      cases hx : x.1 with
      | nil => simp [hx] at h1
      | cons a y => simp only [hx, List.head?_cons, Option.some.injEq] at h1; exact ⟨y, by rw [h1]⟩
    rw [hy, List.tail_cons, List.find?_cons_of_neg (by simpa using he)]
  · split
    · rw [List.find?_cons_of_neg (by simpa using he)]
    · rfl

theorem Joins.inc_step {v₀ : V} {e : E} {u v : V} (he : G.Joins e u v) (x : G.Cover v₀) :
    (x.step e).proj = v ↔ x.proj = u := by
  have key {u v : V} (he : G.Joins e u v) (x : G.Cover v₀) (hx : x.proj = u) : (x.step e).proj = v := by
    subst hx; rw [Cover.proj_step he.inc, he.other_eq]
  refine ⟨fun h1 => ?_, key he x⟩
  have := key he.symm _ h1
  rwa [Cover.step_step] at this

theorem exists_unroll [Fintype V] (hG : G.Loopless) {h : V} (hc : ¬ G.HasCycleAvoiding h) (v₀ : V) : Nonempty (G.Unroll v₀ h (univ.erase h)) := by
  classical
  suffices key : h ∉ univ.erase h → Nonempty (G.Unroll v₀ h (univ.erase h)) from key (notMem_erase h _)
  refine forest_induction (p := fun S => h ∉ S → Nonempty (G.Unroll v₀ h S)) hG hc (fun _ => ⟨⟨id, fun _ => Equiv.refl _, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩) ?_
  intro S v hv hl ih hh
  obtain ⟨U⟩ := ih fun h1 => hh (mem_insert_of_mem h1)
  have hvh : v ≠ h := fun h1 => hh (h1 ▸ mem_insert_self _ _)
  have hloop {e : E} : ¬ G.Joins e v v := fun h1 => (sim hG).irr v ⟨e, h1⟩
  have hne {u : V} (hu : u ∈ S) : u ≠ v := fun h1 => hv (h1 ▸ hu)
  by_cases h1 : ∃ e, ∃ u ∈ S, G.Joins e v u
  · obtain ⟨e, u, hu, he⟩ := h1
    have heh : ¬ G.Inc e h := fun h2 => by
      have h3 := joins_other h2
      rcases he.pair h3 with ⟨h4, -⟩ | ⟨-, h4⟩
      · exact hvh h4
      · exact hh (mem_insert_of_mem (h4 ▸ hu))
    refine ⟨⟨fun x => if x = v then U.r u else U.r x, fun x => if x = v then (U.τ u).trans (Cover.stepEquiv e) else U.τ x, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x hx
      by_cases hxv : x = v
      · simp only [hxv, ite_true]; exact mem_insert_of_mem (U.r_mem u hu)
      · simp only [hxv, ite_false]; exact mem_insert_of_mem (U.r_mem x ((mem_insert.1 hx).resolve_left hxv))
    · intro x hx
      by_cases hxv : x = v
      · simp only [hxv, ite_true, hne (U.r_mem u hu), ite_false]; exact U.r_r u hu
      · have hxS := (mem_insert.1 hx).resolve_left hxv
        simp only [hxv, ite_false, hne (U.r_mem x hxS)]; exact U.r_r x hxS
    · intro x hx y
      by_cases hxv : x = v
      · simp only [hxv, ite_true, Equiv.trans_apply, Cover.stepEquiv_apply]
        rw [he.symm.inc_step _, U.proj u hu]
      · simp only [hxv, ite_false]; exact U.proj x ((mem_insert.1 hx).resolve_left hxv) y
    · intro e' a b ha hb hab
      by_cases hav : a = v <;> by_cases hbv : b = v
      · subst hav; subst hbv; exact absurd hab hloop
      · subst hav
        have hbS := (mem_insert.1 hb).resolve_left hbv
        obtain rfl := hl e e' u b hu hbS he hab
        obtain rfl := he.unique hab
        simp [hbv]
      · subst hbv
        have haS := (mem_insert.1 ha).resolve_left hav
        obtain rfl := hl e e' u a hu haS he hab.symm
        obtain rfl := he.unique hab.symm
        simp [hav]
      · simp only [hav, hbv, ite_false]
        exact U.r_eq e' a b ((mem_insert.1 ha).resolve_left hav) ((mem_insert.1 hb).resolve_left hbv) hab
    · intro e' a b ha hb hab y
      by_cases hav : a = v <;> by_cases hbv : b = v
      · subst hav; subst hbv; exact absurd hab hloop
      · subst hav
        have hbS := (mem_insert.1 hb).resolve_left hbv
        obtain rfl := hl e e' u b hu hbS he hab
        obtain rfl := he.unique hab
        simp [hbv]
      · subst hbv
        have haS := (mem_insert.1 ha).resolve_left hav
        obtain rfl := hl e e' u a hu haS he hab.symm
        obtain rfl := he.unique hab.symm
        simp [hav]
      · simp only [hav, hbv, ite_false]
        exact U.step e' a b ((mem_insert.1 ha).resolve_left hav) ((mem_insert.1 hb).resolve_left hbv) hab y
    · intro x hx y
      by_cases hxv : x = v
      · simp only [hxv, ite_true, Equiv.trans_apply, Cover.stepEquiv_apply]
        rw [Cover.find_step heh, U.first u hu]
      · simp only [hxv, ite_false]; exact U.first x ((mem_insert.1 hx).resolve_left hxv) y
  · push Not at h1
    refine ⟨⟨fun x => if x = v then v else U.r x, fun x => if x = v then Equiv.refl _ else U.τ x, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x hx
      by_cases hxv : x = v
      · simp only [hxv, ite_true]; exact mem_insert_self _ _
      · simp only [hxv, ite_false]; exact mem_insert_of_mem (U.r_mem x ((mem_insert.1 hx).resolve_left hxv))
    · intro x hx
      by_cases hxv : x = v
      · simp [hxv]
      · have hxS := (mem_insert.1 hx).resolve_left hxv
        simp only [hxv, ite_false, hne (U.r_mem x hxS)]; exact U.r_r x hxS
    · intro x hx y
      by_cases hxv : x = v
      · simp [hxv]
      · simp only [hxv, ite_false]; exact U.proj x ((mem_insert.1 hx).resolve_left hxv) y
    · intro e' a b ha hb hab
      by_cases hav : a = v <;> by_cases hbv : b = v
      · subst hav; subst hbv; exact absurd hab hloop
      · subst hav; exact absurd hab (h1 e' b ((mem_insert.1 hb).resolve_left hbv))
      · subst hbv; exact absurd hab.symm (h1 e' a ((mem_insert.1 ha).resolve_left hav))
      · simp only [hav, hbv, ite_false]
        exact U.r_eq e' a b ((mem_insert.1 ha).resolve_left hav) ((mem_insert.1 hb).resolve_left hbv) hab
    · intro e' a b ha hb hab y
      by_cases hav : a = v <;> by_cases hbv : b = v
      · subst hav; subst hbv; exact absurd hab hloop
      · subst hav; exact absurd hab (h1 e' b ((mem_insert.1 hb).resolve_left hbv))
      · subst hbv; exact absurd hab.symm (h1 e' a ((mem_insert.1 ha).resolve_left hav))
      · simp only [hav, hbv, ite_false]
        exact U.step e' a b ((mem_insert.1 ha).resolve_left hav) ((mem_insert.1 hb).resolve_left hbv) hab y
    · intro x hx y
      by_cases hxv : x = v
      · simp [hxv]
      · simp only [hxv, ite_false]; exact U.first x ((mem_insert.1 hx).resolve_left hxv) y

end JacobiGaps.Multigraph
