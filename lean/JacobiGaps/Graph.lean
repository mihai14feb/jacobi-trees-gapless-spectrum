import JacobiGaps.CoreMain
import JacobiGaps.ChordCert
import JacobiGaps.TwoCycles
import Mathlib.Combinatorics.Pigeonhole

/-!
# The hypotheses on the graph

The definitions of the graph properties in the theorem, and the certificate for some part of the graph.
-/

open Finset

namespace JacobiGaps.Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- The edge `e` joins `u` and `v`. -/
def Joins (e : E) (u v : V) : Prop := (G.fst e = u ∧ G.snd e = v) ∨ (G.fst e = v ∧ G.snd e = u)

/-- Any two vertices are joined by a walk. -/
def Connected : Prop := ∀ u v, Relation.ReflTransGen (fun a b => ∃ e, G.Joins e a b) u v

/-- The vertices have two colours, and every edge joins vertices of different colours. -/
def Bipartite : Prop := ∃ col : V → Bool, ∀ e, col (G.fst e) ≠ col (G.snd e)

/-- Some cycle does not go through `h`. The cycle has the different vertices `c i` and the different edges `e i`, for `i` modulo the length;
the length is at least two, and a cycle of length two is a pair of parallel edges. -/
def HasCycleAvoiding (h : V) : Prop := ∃ (n : ℕ) (c : ZMod (n + 2) → V) (e : ZMod (n + 2) → E),
  Function.Injective c ∧ Function.Injective e ∧ (∀ i, G.Joins (e i) (c i) (c (i + 1))) ∧ ∀ i, c i ≠ h

variable {G}

theorem Joins.symm {e : E} {u v : V} (h : G.Joins e u v) : G.Joins e v u := Or.symm h

theorem Joins.inc {e : E} {u v : V} (h : G.Joins e u v) : G.Inc e u := h.imp And.left And.right

theorem joins_other [DecidableEq V] {e : E} {v : V} (h : G.Inc e v) : G.Joins e v (G.other e v) := by
  unfold other
  by_cases h1 : G.fst e = v
  · rw [ite_eq_left h1]; exact Or.inl ⟨h1, rfl⟩
  · rw [ite_eq_right h1]; exact Or.inr ⟨rfl, h.resolve_left h1⟩

theorem Joins.other_eq [DecidableEq V] {e : E} {u v : V} (h : G.Joins e u v) : G.other e u = v := by
  unfold other
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, h2]
  · by_cases h3 : G.fst e = u
    · rw [ite_eq_left h3, h2, ← h3, h1]
    · rw [ite_eq_right h3, h1]

theorem Joins.unique [DecidableEq V] {e : E} {u v v' : V} (h : G.Joins e u v) (h' : G.Joins e u v') : v = v' := h.other_eq.symm.trans h'.other_eq

theorem Joins.pair {e : E} {u v u' v' : V} (h : G.Joins e u v) (h' : G.Joins e u' v') : (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- `u` and `v` are joined by an edge. -/
def Adj (G : Multigraph V E) (u v : V) : Prop := ∃ e, G.Joins e u v

/-- `u` and `v` are joined by two edges. -/
def Dbl (G : Multigraph V E) (u v : V) : Prop := ∃ e e', e ≠ e' ∧ G.Joins e u v ∧ G.Joins e' u v

theorem Connected.cut (h : G.Connected) (S : Finset V) (hS : S.Nonempty) (hS' : ∃ v, v ∉ S) : ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S := by
  by_contra hc
  push Not at hc
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hS'
  have h1 : ∀ w, Relation.ReflTransGen (fun a b => ∃ e, G.Joins e a b) v w → w ∉ S := by
    intro w hw
    induction hw with
    | refl => exact hv
    | tail _ h2 ih =>
      obtain ⟨e, h2 | h2⟩ := h2
      · have := hc (e, true) (by simpa [src, h2.1] using ih)
        simpa [tgt, h2.2] using this
      · have := hc (e, false) (by simpa [src, h2.2] using ih)
        simpa [tgt, h2.1] using this
  exact h1 u (h v u) hu

section cycles

variable {ℓ : ℕ}

open Classical in
/-- A cycle from its vertices and edges. -/
theorem exists_cycleIn (c : ZMod ℓ → V) (e : ZMod ℓ → E) (hc : Function.Injective c) (he : Function.Injective e)
    (hj : ∀ i, G.Joins (e i) (c i) (c (i + 1))) :
    ∃ C : G.CycleIn (ZMod ℓ), (∀ x, C.σ x = x + 1) ∧ C.c = c ∧ ∀ i, (C.r i).1 = e (i - 1) := by
  refine ⟨⟨Equiv.addRight 1, c, fun i => (e (i - 1), decide (G.fst (e (i - 1)) = c (i - 1))), hc, fun i => ?_, fun i => ?_, fun i k h => ?_⟩,
    fun x => rfl, rfl, fun i => rfl⟩
  · simp only [Equiv.coe_addRight, add_sub_cancel_right, src, decide_eq_true_eq]
    by_cases h : G.fst (e i) = c i
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]; exact ((hj i).resolve_left fun h1 => h h1.1).2
  · have h1 := hj (i - 1)
    rw [sub_add_cancel] at h1
    simp only [tgt, decide_eq_true_eq]
    by_cases h : G.fst (e (i - 1)) = c (i - 1)
    · rw [ite_eq_left h]
      rcases h1 with h1 | h1
      · exact h1.2
      · rw [h1.2, ← h, h1.1]
    · rw [ite_eq_right h]; exact (h1.resolve_left fun h1 => h h1.1).1
  · exact sub_left_injective (he h)

theorem two_ne_zero_zmod (hℓ : 3 ≤ ℓ) : (2 : ZMod ℓ) ≠ 0 := fun h => by
  have h1 : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 ℓ).1 h1); omega

theorem one_ne_zero_zmod (hℓ : 2 ≤ ℓ) : (1 : ZMod ℓ) ≠ 0 := fun h => by
  have h1 : ((1 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 ℓ).1 h1); omega

theorem three_ne_zero_zmod (hℓ : 4 ≤ ℓ) : (3 : ZMod ℓ) ≠ 0 := fun h => by
  have h1 : ((3 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 ℓ).1 h1); omega

/-- A closed path as a cycle. -/
theorem exists_cycleIn_of_list {l : List V} {n : ℕ} (hn : l.length = n + 2) (hch : l.IsChain G.Adj) (hnd : l.Nodup)
    {x y : V} (hx : l.head? = some x) (hy : l.getLast? = some y) (hyx : G.Adj y x) (h2 : n = 0 → G.Dbl x y) :
    ∃ C : G.CycleIn (ZMod (n + 2)), (∀ x, C.σ x = x + 1) ∧ (∀ k (hk : k < l.length), C.c (k : ZMod (n + 2)) = l[k]) ∧ ∀ i, C.c i ∈ l := by
  have hv (i : ZMod (n + 2)) : i.val < l.length := by rw [hn]; exact ZMod.val_lt i
  set c : ZMod (n + 2) → V := fun i => l[i.val]'(hv i) with hc
  have hck (k : ℕ) (hk : k < l.length) : c (k : ZMod (n + 2)) = l[k] := by
    simp only [hc]
    have : (k : ZMod (n + 2)).val = k := ZMod.val_cast_of_lt (hn ▸ hk)
    simp only [this]
  have hinj : Function.Injective c := fun i k h => ZMod.val_injective _ ((List.Nodup.getElem_inj_iff hnd).1 h)
  have h0 : c 0 = x := by
    have h1 := hck 0 (by omega)
    rw [Nat.cast_zero] at h1
    rw [h1]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
    exact Option.some.inj hx
  have hlast : c ((n + 1 : ℕ) : ZMod (n + 2)) = y := by
    rw [hck (n + 1) (by omega)]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
    have h1 := Option.some.inj hy
    rw [← h1]
    congr 1; omega
  have hA (i : ZMod (n + 2)) : G.Adj (c i) (c (i + 1)) := by
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < n + 2 ∧ (k : ZMod (n + 2)) = i := ⟨i.val, ZMod.val_lt i, ZMod.natCast_zmod_val i⟩
    by_cases h1 : k + 1 < n + 2
    · have h3 := List.isChain_iff_getElem.1 hch k (by omega)
      rw [hck k (by omega)]
      have h4 := hck (k + 1) (by omega)
      rw [Nat.cast_add, Nat.cast_one] at h4
      rw [h4]; exact h3
    · obtain rfl : k = n + 1 := by omega
      have h4 : ((n + 1 : ℕ) : ZMod (n + 2)) + 1 = 0 := by
        have := ZMod.natCast_self (n + 2); push_cast at this ⊢; linear_combination this
      rw [hlast, h4, h0]; exact hyx
  obtain ⟨e, he, hj⟩ : ∃ e : ZMod (n + 2) → E, Function.Injective e ∧ ∀ i, G.Joins (e i) (c i) (c (i + 1)) := by
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨e, e', hne, h3, h4⟩ := h2 rfl
      have h5 : c 1 = y := by simpa using hlast
      refine ⟨fun i => if i = 0 then e else e', fun i k h => ?_, fun i => ?_⟩
      · have : ∀ i k : ZMod 2, (i = 0 ↔ k = 0) → i = k := by decide
        refine this i k ⟨fun hi => ?_, fun hk => ?_⟩
        · by_contra hk; simp only [hi, ite_true, hk, ite_false] at h; exact hne h
        · by_contra hi; simp only [hk, ite_true, hi, ite_false] at h; exact hne h.symm
      · have : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
        rcases this i with rfl | rfl
        · simp only [ite_true, zero_add]
          change G.Joins e (c 0) (c 1)
          rw [h0, h5]; exact h3
        · have h6 : (1 : ZMod 2) ≠ 0 := by decide
          have h7 : (1 : ZMod 2) + 1 = 0 := by decide
          simp only [Nat.reduceAdd, h6, ite_false, h7]
          change G.Joins e' (c 1) (c 0)
          rw [h0, h5]; exact h4.symm
    · choose e he using hA
      refine ⟨e, fun i k h => ?_, he⟩
      have h3 := he i
      rw [h] at h3
      rcases h3.pair (he k) with h4 | h4
      · exact hinj h4.1
      · have h5 := hinj h4.1
        have h6 := hinj h4.2
        exact absurd (by linear_combination h6 - h5 : (2 : ZMod (n + 2)) = 0) (two_ne_zero_zmod (by omega))
  obtain ⟨C, h3, h4, -⟩ := exists_cycleIn c e hinj he hj
  exact ⟨C, h3, fun k hk => by rw [h4, hck k hk], fun i => by rw [h4]; exact List.getElem_mem _⟩

/-- Two disjoint cycles as one object. -/
theorem CycleIn.exists_sum {ι κ : Type*} (C : G.CycleIn ι) (C' : G.CycleIn κ) (h : ∀ i k, C.c i ≠ C'.c k) :
    ∃ C₂ : G.CycleIn (ι ⊕ κ), ∀ x, (C₂.σ x).isLeft = x.isLeft := by
  refine ⟨⟨Equiv.sumCongr C.σ C'.σ, Sum.elim C.c C'.c, Sum.elim C.r C'.r, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (i | i) (k | k) hik
    · exact congrArg _ (C.c_inj hik)
    · exact absurd hik (h i k)
    · exact absurd hik.symm (h k i)
    · exact congrArg _ (C'.c_inj hik)
  · rintro (i | i)
    exacts [C.src_r i, C'.src_r i]
  · rintro (i | i)
    exacts [C.tgt_r i, C'.tgt_r i]
  · have key (i : ι) (k : κ) (hik : (C.r i).1 = (C'.r k).1) : False := by
      by_cases hb : (C.r i).2 = (C'.r k).2
      · have h1 : C.r i = C'.r k := Prod.ext hik hb
        exact h i k (by rw [← C.tgt_r, ← C'.tgt_r, h1])
      · have h1 : C.r i = rev (C'.r k) := Prod.ext hik (by
          simp only [rev]; cases h2 : (C.r i).2 <;> cases h3 : (C'.r k).2 <;> simp_all)
        exact h i (C'.σ.symm k) (by rw [← C.tgt_r, h1, tgt_rev, C'.src_r'])
    rintro (i | i) (k | k) hik
    · exact congrArg _ (C.e_inj hik)
    · exact (key i k hik).elim
    · exact (key k i hik.symm).elim
    · exact congrArg _ (C'.e_inj hik)
  · rintro (i | i) <;> rfl

end cycles

end JacobiGaps.Multigraph
