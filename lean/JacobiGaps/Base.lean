import JacobiGaps.Graph

/-!
# A certificate for some part of the graph
-/

open Finset

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E}

/-- The two ends of a chord. -/
def CycleIn.Ch {ℓ : ℕ} (C : G.CycleIn (ZMod ℓ)) (a b : ZMod ℓ) : Prop := ∃ e, ¬ C.On e ∧ G.Joins e (C.c a) (C.c b)

theorem CycleIn.star_of_ch {ℓ : ℕ} [NeZero ℓ] (C : G.CycleIn (ZMod ℓ))
    (h : ∀ j x : ZMod ℓ, j ≠ 0 → ∃ a b, C.Ch a b ∧ j * a ≠ j * x ∧ j * b ≠ j * x) : C.Star := by
  intro j x hj
  obtain ⟨a, b, ⟨e, he, h1 | h1⟩, h2, h3⟩ := h j x hj
  · exact ⟨e, a, b, he, h1.1, h1.2, h2, h3⟩
  · exact ⟨e, b, a, he, h1.1, h1.2, h3, h2⟩

theorem CycleIn.on_joins {ℓ : ℕ} (C : G.CycleIn (ZMod ℓ)) (hσ : ∀ x, C.σ x = x + 1) {e : E} (h : C.On e) :
    ∃ i, (C.r (i + 1)).1 = e ∧ G.Joins e (C.c i) (C.c (i + 1)) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k - 1, by rw [sub_add_cancel], ?_⟩
  have h1 := C.src_r (k - 1)
  have h2 := C.tgt_r k
  rw [hσ, sub_add_cancel] at h1
  rw [sub_add_cancel]
  simp only [src, tgt] at h1 h2
  cases hb : (C.r k).2 <;> simp only [hb, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h1, h2⟩

theorem CycleIn.ch_of_adj {ℓ : ℕ} (C : G.CycleIn (ZMod ℓ)) (hσ : ∀ x, C.σ x = x + 1) {a b : ZMod ℓ} (h : G.Adj (C.c a) (C.c b))
    (h1 : b ≠ a + 1) (h2 : a ≠ b + 1) : C.Ch a b := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun hc => ?_, he⟩
  obtain ⟨i, -, h3⟩ := C.on_joins hσ hc
  rcases he.pair h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact h1 (by rw [C.c_inj h4, C.c_inj h5])
  · exact h2 (by rw [C.c_inj h4, C.c_inj h5])

theorem CycleIn.ch_of_dbl {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : G.CycleIn (ZMod ℓ)) (hσ : ∀ x, C.σ x = x + 1) {a b : ZMod ℓ}
    (h : G.Dbl (C.c a) (C.c b)) : C.Ch a b := by
  obtain ⟨e, e', hne, he, he'⟩ := h
  by_contra hc
  have h1 : C.On e := by by_contra h; exact hc ⟨e, h, he⟩
  have h2 : C.On e' := by by_contra h; exact hc ⟨e', h, he'⟩
  obtain ⟨i, hi, h3⟩ := C.on_joins hσ h1
  obtain ⟨k, hk, h4⟩ := C.on_joins hσ h2
  have h2' := two_ne_zero_zmod hℓ
  have h5 : i = k := by
    rcases he.pair h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rcases he'.pair h4 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
      replace h5 := C.c_inj h5 <;> replace h6 := C.c_inj h6 <;> replace h7 := C.c_inj h7 <;> replace h8 := C.c_inj h8
    · exact h5.symm.trans h7
    · exact absurd (by linear_combination h5 - h6 - h7 + h8 : (2 : ZMod ℓ) = 0) h2'
    · exact absurd (by linear_combination h6 - h5 - h8 + h7 : (2 : ZMod ℓ) = 0) h2'
    · exact h6.symm.trans h8
  exact hne (by rw [← hi, ← hk, h5])

variable [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype V]

omit [DecidableEq E] [Fintype V] in
theorem gr (hG : G.Loopless) (hdeg : ∀ v, 3 ≤ (univ.filter fun e => G.Inc e v).card)
    (hmeet : ∀ l l', Core.Cyc G.Adj G.Dbl l → Core.Cyc G.Adj G.Dbl l' → ∃ v, v ∈ l ∧ v ∈ l') : Core.Gr G.Adj G.Dbl where
  symm := fun ⟨e, h⟩ => ⟨e, h.symm⟩
  irr := fun v ⟨e, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hG e (h1.trans h2.symm)
  dsymm := fun ⟨e, e', h, h1, h2⟩ => ⟨e, e', h, h1.symm, h2.symm⟩
  adj := fun ⟨e, _, _, h1, _⟩ => ⟨e, h1⟩
  deg := fun v p q h => by
    have h1 : ∀ e ∈ univ.filter fun e => G.Inc e v, G.other e v ∈ ({p, q} : Finset V) := fun e he => by
      have := h _ ⟨e, joins_other (mem_filter.1 he).2⟩
      simpa using this
    obtain ⟨e, he, e', he', hne, h2⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (lt_of_le_of_lt card_le_two (hdeg v)) h1
    have h3 := joins_other (mem_filter.1 he).2
    have h4 := joins_other (mem_filter.1 he').2
    rw [← h2] at h4
    rcases h _ ⟨e, h3⟩ with h5 | h5 <;> rw [h5] at h3 h4
    · exact Or.inl ⟨e, e', hne, h3, h4⟩
    · exact Or.inr ⟨e, e', hne, h3, h4⟩
  meet := hmeet

omit [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem HasCycleAvoiding.cyc {h : V} (hc : G.HasCycleAvoiding h) : ∃ l, Core.Cyc G.Adj G.Dbl l ∧ h ∉ l := by
  obtain ⟨n, c, e, hc, he, hj, hne⟩ := hc
  have h1 (k : ℕ) (hk : k < n + 2) : (k : ZMod (n + 2)).val = k := ZMod.val_cast_of_lt hk
  have hinj (k k' : ℕ) (hk : k < n + 2) (hk' : k' < n + 2) (h2 : c k = c k') : k = k' := by
    rw [← h1 k hk, ← h1 k' hk', hc h2]
  have hadj (k : ℕ) : G.Adj (c k) (c (k + 1 : ℕ)) := ⟨e k, by have := hj k; rwa [← Nat.cast_succ] at this⟩
  refine ⟨c 0 :: (List.range (n + 1)).map fun k => c (k + 1 : ℕ), ⟨_, _, c (1 : ℕ), c (n + 1 : ℕ), rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun h3 => ?_⟩, ?_⟩
  · refine (List.isChain_map _).2 ((List.isChain_range _ _).2 fun m _ => hadj (m + 1))
  · refine List.Nodup.map_on (fun k hk k' hk' h2 => ?_) List.nodup_range
    have := hinj _ _ (by have := List.mem_range.1 hk; omega) (by have := List.mem_range.1 hk'; omega) h2
    omega
  · rw [List.head?_map, List.head?_range]; simp
  · rw [List.getLast?_map, List.getLast?_range]; simp
  · simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro k hk h2
    have := hinj (k + 1) 0 (by omega) (by omega) (by rw [h2, Nat.cast_zero])
    omega
  · have := hadj 0; rwa [Nat.cast_zero, zero_add] at this
  · have h2 := hadj (n + 1)
    have h3 : ((n + 1 + 1 : ℕ) : ZMod (n + 2)) = 0 := ZMod.natCast_self (n + 2)
    rw [h3] at h2
    obtain ⟨e, he⟩ := h2; exact ⟨e, he.symm⟩
  · have hn := hinj 1 (n + 1) (by omega) (by omega) h3
    obtain rfl : n = 0 := by omega
    refine ⟨e 0, e 1, fun h => absurd (he h) (by decide), ?_, ?_⟩
    · have h4 := hj 0
      have h5 : (0 : ZMod 2) + 1 = ((1 : ℕ) : ZMod 2) := by decide
      change G.Joins (e 0) (c 0) (c ((0 : ZMod 2) + 1)) at h4
      rw [h5] at h4
      exact h4
    · have h4 := hj 1
      have h5 : (1 : ZMod 2) + 1 = 0 := by decide
      change G.Joins (e 1) (c 1) (c ((1 : ZMod 2) + 1)) at h4
      rw [h5] at h4
      rw [Nat.cast_one]; exact h4.symm
  · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
    exact ⟨fun h => hne _ h.symm, fun k _ h => hne _ h⟩

theorem cert_of_disjoint {l l' : List V} (hl : Core.Cyc G.Adj G.Dbl l) (hl' : Core.Cyc G.Adj G.Dbl l') (hd : ∀ v, v ∈ l → v ∉ l') :
    ∃ S : Finset V, 2 ≤ S.card ∧ ∃ D a, (∀ e, 0 < a e) ∧ G.Cert S D a := by
  have key {l : List V} (hl : Core.Cyc G.Adj G.Dbl l) : ∃ n, ∃ C : G.CycleIn (ZMod (n + 2)), ∀ i, C.c i ∈ l := by
    obtain ⟨h, P, x, y, rfl, hP⟩ := hl
    obtain ⟨P', rfl⟩ := hP.pth.eq_cons
    have h1 := hP.pth.cons hP.left hP.notMem
    obtain ⟨C, -, -, h2⟩ := exists_cycleIn_of_list (n := P'.length) (by simp) h1.chain h1.nodup h1.head h1.last
      (by obtain ⟨e, he⟩ := hP.right; exact ⟨e, he.symm⟩) fun h2 => by
        rw [List.length_eq_zero_iff.1 h2] at hP
        have h3 : x = y := by simpa using hP.pth.last
        exact h3 ▸ hP.two h3
    exact ⟨_, C, h2⟩
  obtain ⟨n, C, h1⟩ := key hl
  obtain ⟨n', C', h2⟩ := key hl'
  obtain ⟨C₂, h3⟩ := C.exists_sum C' fun i k h => hd _ (h1 i) (h ▸ h2 k)
  refine ⟨C₂.supp, ?_, C₂.exists_cert_two Sum.isLeft h3 ⟨Sum.inl 0, rfl⟩ ⟨Sum.inr 0, rfl⟩⟩
  rw [C₂.card_supp, Fintype.card_sum, ZMod.card, ZMod.card]; omega

theorem cert_of_theta (hG : G.Loopless) (h : Core.HasTheta G.Adj G.Dbl) :
    ∃ S : Finset V, 2 ≤ S.card ∧ ∃ D a, (∀ e, 0 < a e) ∧ G.Cert S D a := by
  obtain ⟨a, b, Q, x, y, hQ, haQ, hbQ, hab, hax, hbx, hay, hby, hor⟩ := h
  have hs {u v : V} (h : G.Adj u v) : G.Adj v u := by obtain ⟨e, he⟩ := h; exact ⟨e, he.symm⟩
  have hds {u v : V} (h : G.Dbl u v) : G.Dbl v u := by obtain ⟨e, e', h, h1, h2⟩ := h; exact ⟨e, e', h, h1.symm, h2.symm⟩
  have hab' : a ≠ b := by
    rintro rfl
    obtain ⟨e, he⟩ := hab
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hG e (h1.trans h2.symm)
  have hn : 1 ≤ Q.length := List.length_pos_iff.2 hQ.ne
  have hP := (hQ.append (Core.Pth.single b) (hs hby) fun v hv h => hbQ (List.mem_singleton.1 h ▸ hv)).cons hax (by simp [haQ, hab'])
  obtain ⟨C, hσ, hc, -⟩ := exists_cycleIn_of_list (n := Q.length) (by simp) hP.chain hP.nodup hP.head hP.last (hs hab) fun h => by omega
  have hc' (k : ℕ) (v : V) (h : (a :: (Q ++ [b]))[k]? = some v) : C.c (k : ZMod (Q.length + 2)) = v := by
    obtain ⟨hk, h1⟩ := List.getElem?_eq_some_iff.1 h
    rw [hc k hk, h1]
  have hself : ((Q.length + 2 : ℕ) : ZMod (Q.length + 2)) = 0 := ZMod.natCast_self _
  have c0 : C.c 0 = a := by have := hc' 0 a rfl; rwa [Nat.cast_zero] at this
  have c1 : C.c 1 = x := by
    obtain ⟨Q', rfl⟩ := hQ.eq_cons
    have := hc' 1 x rfl; rwa [Nat.cast_one] at this
  have cb : C.c (-1) = b := by
    have := hc' (Q.length + 1) b (by simp)
    rwa [show ((Q.length + 1 : ℕ) : ZMod (Q.length + 2)) = -1 by push_cast at hself ⊢; linear_combination hself] at this
  have cy : C.c (-2) = y := by
    have := hc' Q.length y (by
      obtain ⟨Q', h1⟩ := hQ.eq_concat
      rw [h1]; simp)
    rwa [show ((Q.length : ℕ) : ZMod (Q.length + 2)) = -2 by push_cast at hself ⊢; linear_combination hself] at this
  have hone : (1 : ZMod (Q.length + 2)) ≠ 0 := one_ne_zero_zmod (by omega)
  have htwo : (2 : ZMod (Q.length + 2)) ≠ 0 := two_ne_zero_zmod (by omega)
  -- the chords at the ends of the path
  have ch1 (h : 2 ≤ Q.length) : C.Ch 0 (-2) := by
    have h3 : (3 : ZMod (Q.length + 2)) ≠ 0 := three_ne_zero_zmod (by omega)
    exact C.ch_of_adj hσ (by rw [c0, cy]; exact hay) (fun h => h3 (by linear_combination -h)) fun h => hone (by linear_combination h)
  have ch2 (h : 2 ≤ Q.length) : C.Ch (-1) 1 := by
    have h3 : (3 : ZMod (Q.length + 2)) ≠ 0 := three_ne_zero_zmod (by omega)
    exact C.ch_of_adj hσ (by rw [cb, c1]; exact hbx) (fun h => hone (by linear_combination h)) fun h => h3 (by linear_combination -h)
  have hcard : C.supp.card = Q.length + 2 := by rw [C.card_supp, ZMod.card]
  refine ⟨C.supp, by omega, C.exists_cert_chords (by omega) hσ (C.star_of_ch fun j r hj => ?_)⟩
  by_contra hno
  push Not at hno
  have hno' (a b : ZMod (Q.length + 2)) (h : C.Ch a b) : j * a = j * r ∨ j * b = j * r := by
    by_cases h1 : j * a = j * r
    · exact Or.inl h1
    · exact Or.inr (hno a b h h1)
  rcases hor with ⟨hD, hD'⟩ | ⟨h2, h3⟩
  · have k0 := hno' 0 (-1) (C.ch_of_dbl (by omega) hσ (by rw [c0, cb]; exact hD))
    have k12 : C.Ch 0 (-2) ∧ C.Ch (-1) 1 := by
      by_cases h2 : 2 ≤ Q.length
      · exact ⟨ch1 h2, ch2 h2⟩
      · have hxy : x = y := by
          obtain ⟨Q', rfl⟩ := hQ.eq_cons
          have : Q' = [] := by
            cases Q' with
            | nil => rfl
            | cons _ _ => simp at h2
          subst this
          simpa using hQ.last
        exact ⟨C.ch_of_dbl (by omega) hσ (by rw [c0, cy, ← hxy]; exact (hD' hxy).1),
          C.ch_of_dbl (by omega) hσ (by rw [cb, c1]; exact (hD' hxy).2)⟩
    have k1 := hno' _ _ k12.1
    have k2 := hno' _ _ k12.2
    rcases k0 with k0 | k0
    · rcases k2 with k2 | k2
      · exact hj (by linear_combination k0 - k2)
      · exact hj (by linear_combination k2 - k0)
    · rcases k1 with k1 | k1
      · exact hj (by linear_combination k1 - k0)
      · exact hj (by linear_combination k0 - k1)
  · have k1 := hno' _ _ (ch1 h2)
    have k2 := hno' _ _ (ch2 h2)
    rcases k1 with k1 | k1
    · rcases k2 with k2 | k2
      · exact hj (by linear_combination k1 - k2)
      · exact hj (by linear_combination k2 - k1)
    rcases k2 with k2 | k2
    · exact hj (by linear_combination k2 - k1)
    rcases h3 with h3 | ⟨z, Q', hQ', haz⟩
    · have hu : IsUnit ((3 : ℕ) : ZMod (Q.length + 2)) :=
        (ZMod.isUnit_iff_coprime 3 _).2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
      refine hj (hu.mul_left_cancel ?_)
      push_cast; linear_combination k2 - k1
    · have c2 : C.c 2 = z := by
        have := hc' 2 z (by rw [hQ']; rfl)
        rwa [Nat.cast_ofNat] at this
      have h3 : (3 : ZMod (Q.length + 2)) ≠ 0 := three_ne_zero_zmod (by omega)
      have k3 := hno' 0 2 (C.ch_of_adj hσ (by rw [c0, c2]; exact haz) (fun h => hone (by linear_combination h)) fun h =>
        h3 (by linear_combination -h))
      rcases k3 with k3 | k3
      · exact hj (by linear_combination k2 - k3)
      · exact hj (by linear_combination k3 - k2)

/-- A certificate for some part of the graph. -/
theorem exists_base (hG : G.Loopless) (hdeg : ∀ v, 3 ≤ (univ.filter fun e => G.Inc e v).card) (hbip : ¬ G.Bipartite)
    (hc : ∀ h, G.HasCycleAvoiding h) : ∃ S : Finset V, 2 ≤ S.card ∧ ∃ D a, (∀ e, 0 < a e) ∧ G.Cert S D a := by
  by_cases hmeet : ∀ l l', Core.Cyc G.Adj G.Dbl l → Core.Cyc G.Adj G.Dbl l' → ∃ v, v ∈ l ∧ v ∈ l'
  · refine cert_of_theta hG ((gr hG hdeg hmeet).hasTheta (fun h => (hc h).cyc) fun ⟨col, hcol⟩ => hbip ⟨col, fun e => ?_⟩)
    exact hcol _ _ ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  · push Not at hmeet
    obtain ⟨l, l', hl, hl', hd⟩ := hmeet
    exact cert_of_disjoint hl hl' hd

end JacobiGaps.Multigraph
