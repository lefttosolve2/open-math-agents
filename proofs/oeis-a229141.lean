import OMAStatements.S_oeis_a229141

-- Problem: A229141: Number of circular permutations i1, ..., in of 1, ..., n such that all the n sums i1^2+i2, ..., i{n-1}^2+in, in^2+i1 are among tho
-- Upstream: formal-conjectures statements/oeis-a229141.lean:0 (declaration OMA.S_oeis_a229141.main)
-- Credit: @thejaytang (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

open Finset
open scoped BigOperators

namespace OMA.A229141

-- Closing a path by cutting it into consecutive blocks and reconnecting them.
section Paths
variable {V : Type*} {E : V → V → Prop}

private def block (E : V → V → Prop) (s : List V) (a b : V) : Prop :=
  s.head? = some a ∧ s.getLast? = some b ∧ s.IsChain E

private def closedPath (E : V → V → Prop) (s : List V) : Prop :=
  s.IsChain E ∧ ∀ a ∈ s.getLast?, ∀ b ∈ s.head?, E a b

private def segment (s : List V) (a b : ℕ) : List V := (s.drop a).take (b - a)

private theorem block_segment {s : List V} (hs : s.IsChain E)
    {a b : ℕ} (hab : a < b) (hb : b ≤ s.length) :
    block E (segment s a b) (s[a]'(by omega)) (s[b-1]'(by omega)) := by
  refine ⟨?_, ?_, (hs.drop a).take (b - a)⟩
  · rw [segment, List.head?_take, if_neg (by omega), List.head?_drop, List.getElem?_eq_getElem]
  · have hi : b - a - 1 < (s.drop a).length := by simp; omega
    rw [segment, List.getLast?_take, if_neg (by omega), List.getElem?_eq_getElem hi]
    simp only [Option.some_or, List.getElem_drop]
    have he : a + (b - a - 1) = b - 1 := by omega
    congr 1
    exact getElem_congr_idx he

private theorem segment_next (s : List V) {a b : ℕ} (hab : a ≤ b) :
    segment s a b ++ s.drop b = s.drop a := by
  simpa [segment, Nat.add_sub_of_le hab] using List.take_append_drop (b - a) (s.drop a)

private theorem segment_end (s : List V) (a : ℕ) : segment s a s.length = s.drop a := by
  simp [segment, ← List.length_drop]

private theorem block_join {A B : List V} {a b c d : V}
    (hA : block E A a b) (hB : block E B c d) (hbc : E b c) :
    block E (A ++ B) a d := by
  refine ⟨by simp [hA.1], by simp [hB.2.1], hA.2.2.append hB.2.2 ?_⟩
  simpa [hA.2.1, hB.1] using hbc

private theorem block_close {A : List V} {a b : V} (hA : block E A a b)
    (hba : E b a) : closedPath E A := by
  refine ⟨hA.2.2, ?_⟩
  simpa [hA.1, hA.2.1] using hba

private theorem reverse_blocks (S : List (List V)) : S.reverse.flatten.Perm S.flatten := by
  induction S with
  | nil => rfl
  | cons A S h =>
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    exact List.perm_append_comm.trans (h.append_left _)

private theorem close_three {s : List V} (hs : s.IsChain E)
    {i j : ℕ} (hij : i < j) (hj : j + 1 < s.length)
    (hv : E (s[s.length-1]'(by omega)) (s[i+1]'(by omega)))
    (hu : E (s[j]'(by omega)) (s[0]'(by omega)))
    (hij' : E (s[i]'(by omega)) (s[j+1])) :
    ∃ t : List V, t.Perm s ∧ closedPath E t := by
  let A := segment s 0 (i+1)
  let B := segment s (i+1) (j+1)
  let C := segment s (j+1) s.length
  have ha : block E A (s[0]'(by omega)) (s[i]'(by omega)) :=
    block_segment hs (by omega) (by omega)
  have hb : block E B (s[i+1]'(by omega)) (s[j]'(by omega)) :=
    block_segment hs (by omega) (by omega)
  have hc : block E C (s[j+1]) (s[s.length-1]'(by omega)) :=
    block_segment hs (by omega) le_rfl
  have hp : A ++ (B ++ C) = s := by
    dsimp only [A, B, C]
    rw [segment_end, segment_next s (by omega), segment_next s (Nat.zero_le _), List.drop_zero]
  refine ⟨A ++ (C ++ B), hp ▸ List.perm_append_comm.append_left A, ?_⟩
  exact block_close (block_join ha (block_join hc hb hv) hij') hu

private theorem close_five {s : List V} (hs : s.IsChain E)
    {k j i l : ℕ} (hkj : k < j) (hji : j < i) (hil : i < l) (hl : l + 1 < s.length)
    (hv : E (s[s.length-1]'(by omega)) (s[i+1]'(by omega)))
    (hu : E (s[j]'(by omega)) (s[0]'(by omega)))
    (hik : E (s[i]'(by omega)) (s[k+1]'(by omega)))
    (hkl : E (s[k]'(by omega)) (s[l+1]))
    (hlj : E (s[l]'(by omega)) (s[j+1]'(by omega))) :
    ∃ t : List V, t.Perm s ∧ closedPath E t := by
  let A := segment s 0 (k+1)
  let B := segment s (k+1) (j+1)
  let C := segment s (j+1) (i+1)
  let D := segment s (i+1) (l+1)
  let T := segment s (l+1) s.length
  have ha : block E A (s[0]'(by omega)) (s[k]'(by omega)) :=
    block_segment hs (by omega) (by omega)
  have hb : block E B (s[k+1]'(by omega)) (s[j]'(by omega)) :=
    block_segment hs (by omega) (by omega)
  have hc : block E C (s[j+1]'(by omega)) (s[i]'(by omega)) :=
    block_segment hs (by omega) (by omega)
  have hd : block E D (s[i+1]'(by omega)) (s[l]'(by omega)) :=
    block_segment hs (by omega) (by omega)
  have hT : block E T (s[l+1]) (s[s.length-1]'(by omega)) :=
    block_segment hs (by omega) le_rfl
  have hp : A ++ (B ++ (C ++ (D ++ T))) = s := by
    dsimp only [A, B, C, D, T]
    rw [segment_end, segment_next s (by omega), segment_next s (by omega),
      segment_next s (by omega), segment_next s (Nat.zero_le _), List.drop_zero]
  refine ⟨A ++ (T ++ (D ++ (C ++ B))), ?_, ?_⟩
  · rw [← hp]
    apply List.Perm.append_left
    simpa using reverse_blocks [B, C, D, T]
  · exact block_close
      (block_join ha (block_join hT (block_join hd (block_join hc hb hik) hlj) hv) hkl) hu

private theorem closed_swap {A B : List V} (h : closedPath E (A ++ B)) :
    closedPath E (B ++ A) := by
  cases A with
  | nil => simpa using h
  | cons a A =>
    cases B with
    | nil => simpa using h
    | cons b B =>
      have hh := List.isChain_append.mp h.1
      refine ⟨hh.2.1.append hh.1 ?_, ?_⟩
      · simpa only [List.getLast?_append_of_ne_nil _ (by simp : b :: B ≠ []), List.head?_append, List.head?_cons, Option.some_or] using h.2
      · simpa only [List.getLast?_append_of_ne_nil _ (by simp : a :: A ≠ []), List.head?_append, List.head?_cons, Option.some_or] using hh.2.2

end Paths

section Mixing
variable {V W : Type*}

private def mixing (E : V → V → Prop) (m : ℕ) : Prop :=
  ∀ A B : Finset V, m ≤ A.card → m ≤ B.card → ∃ a ∈ A, ∃ b ∈ B, E a b

private theorem mixing_pullback [DecidableEq V] {E : V → V → Prop} {m : ℕ}
    (h : mixing E m) (f g : W → V) (hf : Function.Injective f) (hg : Function.Injective g) :
    mixing (fun i j => E (f i) (g j)) m := by
  intro A B hA hB
  obtain ⟨a, ha, b, hb, hab⟩ :=
    h (A.image f) (B.image g) (by rwa [card_image_of_injective _ hf])
      (by rwa [card_image_of_injective _ hg])
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  exact ⟨i, hi, j, hj, hab⟩

private theorem mixing_path_three {E : V → V → Prop} {m : ℕ} (h : mixing E m)
    (A K L B : Finset V) (ha : m ≤ A.card) (hk : 2*m ≤ K.card)
    (hl : 2*m ≤ L.card) (hb : m ≤ B.card) :
    ∃ a ∈ A, ∃ k ∈ K, ∃ l ∈ L, ∃ b ∈ B, E a k ∧ E k l ∧ E l b := by
  classical
  let K' := K.filter fun k => ∃ a ∈ A, E a k
  let L' := L.filter fun l => ∃ b ∈ B, E l b
  have hk' : m ≤ K'.card := by
    have hbad : (K \ K').card < m := by
      by_contra! hbad
      obtain ⟨a, ha, k, hk, hak⟩ := h A (K \ K') ha hbad
      exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1, a, ha, hak⟩)
    have hcard : (K \ K').card + K'.card = K.card := card_sdiff_add_card_eq_card (filter_subset _ K :
      K' ⊆ K)
    omega
  have hl' : m ≤ L'.card := by
    have hbad : (L \ L').card < m := by
      by_contra! hbad
      obtain ⟨l, hl, b, hb, hlb⟩ := h (L \ L') B hbad hb
      exact (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨(mem_sdiff.mp hl).1, b, hb, hlb⟩)
    have hcard : (L \ L').card + L'.card = L.card := card_sdiff_add_card_eq_card (filter_subset _ L :
      L' ⊆ L)
    omega
  obtain ⟨k, hk, l, hl, hkl⟩ := h K' L' hk' hl'
  obtain ⟨hk, a, ha, hak⟩ := mem_filter.mp hk
  obtain ⟨hl, b, hb, hlb⟩ := mem_filter.mp hl
  exact ⟨a, ha, k, hk, l, hl, b, hb, hak, hkl, hlb⟩

private theorem ordered_subsets [LinearOrder V] {m : ℕ} (hm : 0 < m)
    (A B : Finset V) (ha : 2*m ≤ A.card) (hb : 2*m ≤ B.card) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, m ≤ A'.card ∧ m ≤ B'.card ∧
      ((∀ a ∈ A', ∀ b ∈ B', a < b) ∨ ∀ a ∈ A', ∀ b ∈ B', b < a) := by
  classical
  let f := A.orderEmbOfCardLe ha
  let c : V := f ⟨m-1, by omega⟩
  have hf (i : Fin (2*m)) : f i ∈ A := A.orderEmbOfCardLe_mem ha i
  have hlow : m ≤ (A.filter fun a => a ≤ c).card := by
    let g : Fin m → V := fun i => f ⟨i, by have := i.isLt; omega⟩
    calc
      m = ((univ : Finset (Fin m)).image g).card := by
        rw [card_image_of_injective]
        · simp
        · intro i j h
          exact Fin.ext (congrArg (fun k : Fin (2*m) => k.val) (f.injective h))
      _ ≤ _ := by
        apply card_le_card
        intro a ha
        obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        exact mem_filter.mpr ⟨hf _, f.monotone (show (i : ℕ) ≤ m-1 by have := i.isLt; omega)⟩
  have hhigh : m ≤ (A.filter fun a => c < a).card := by
    let g : Fin m → V := fun i => f ⟨m+i, by have := i.isLt; omega⟩
    calc
      m = ((univ : Finset (Fin m)).image g).card := by
        rw [card_image_of_injective]
        · simp
        · intro i j h
          have hj := congrArg Fin.val (f.injective h)
          exact Fin.ext (by simpa using hj)
      _ ≤ _ := by
        apply card_le_card
        intro a ha
        obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        exact mem_filter.mpr ⟨hf _, f.strictMono (show m-1 < m+(i : ℕ) by omega)⟩
  by_cases hB : m ≤ (B.filter fun b => c < b).card
  · refine ⟨_, filter_subset _ _, _, filter_subset _ _, hlow, hB, Or.inl ?_⟩
    intro a ha b hb
    exact lt_of_le_of_lt (mem_filter.mp ha).2 (mem_filter.mp hb).2
  · have hc := card_filter_add_card_filter_not (s := B) (fun b => c < b)
    simp only [not_lt] at hc
    refine ⟨A.filter (fun a => c < a), filter_subset _ _, B.filter (fun b => b ≤ c),
      filter_subset _ _, hhigh, ?_, Or.inr ?_⟩
    · omega
    · intro a ha b hb
      exact lt_of_le_of_lt (mem_filter.mp hb).2 (mem_filter.mp ha).2

end Mixing
section Hamilton
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} [DecidableRel E]

private theorem close_longest {m : ℕ} (hm : 0 < m) (mix : mixing E m)
    (out : ∀ v, 4*m ≤ (univ.filter (E v)).card)
    (inn : ∀ u, 4*m ≤ (univ.filter (fun v => E v u)).card)
    {s : List V} (hs : s.IsChain E) (hn : s.Nodup) (hp : 0 < s.length)
    (maximal : ∀ t : List V, t.IsChain E → t.Nodup → t.length ≤ s.length) :
    ∃ t : List V, t.Perm s ∧ closedPath E t := by
  let u := s[0]
  let v := s[s.length-1]'(by omega)
  have hu : s.head? = some u := by simp [u, List.head?_eq_getElem?, List.getElem?_eq_getElem hp]
  have hv : s.getLast? = some v := by
    simp [v, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show s.length-1 < s.length by omega)]
  by_cases hclose : E v u
  · exact ⟨s, List.Perm.refl _, hs, by simpa [hu, hv] using hclose⟩
  let d := s.length - 1
  let f (i : Fin d) : V := s[i.val]'(by have := i.isLt; dsimp [d] at this; omega)
  let g (i : Fin d) : V := s[i.val+1]'(by have := i.isLt; dsimp [d] at this; omega)
  have hf : Function.Injective f := fun i j h =>
    Fin.ext (hn.getElem_inj_iff.mp h)
  have hg : Function.Injective g := by
    intro i j h
    have hh : i.val + 1 = j.val + 1 := hn.getElem_inj_iff.mp h
    exact Fin.ext (by omega)
  let H (i j : Fin d) := E (f i) (g j)
  have hmH : mixing H m := mixing_pullback mix f g hf hg
  let X₀ : Finset (Fin d) := univ.filter fun i => E v (g i)
  let Y₀ : Finset (Fin d) := univ.filter fun j => E (f j) u
  have hx₀ : 4*m ≤ X₀.card := by
    apply (out v).trans
    rw [← card_image_of_injective X₀ hg]
    apply card_le_card
    intro x hx
    have he := (mem_filter.mp hx).2
    have hmem : x ∈ s := by
      by_contra ha
      have hpath : (s ++ [x]).IsChain E :=
        hs.append (by simp) (by simpa [hv] using he)
      have hnd : (s ++ [x]).Nodup := List.nodup_append.mpr ⟨hn, by simp, by
        intro a ha' b hb' he
        have hb : b = x := by simpa using hb'
        exact ha (hb ▸ he ▸ ha')⟩
      have hlen := maximal _ hpath hnd
      simp at hlen
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hi₀ : i ≠ 0 := by intro h; subst i; exact hclose he
    let q : Fin d := ⟨i-1, by dsimp [d]; omega⟩
    have hq : g q = s[i] := by
      apply getElem_congr_idx
      dsimp [q]
      omega
    exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hq.symm ▸ he⟩, hq⟩
  have hy₀ : 4*m ≤ Y₀.card := by
    apply (inn u).trans
    rw [← card_image_of_injective Y₀ hf]
    apply card_le_card
    intro y hy
    have he := (mem_filter.mp hy).2
    have hmem : y ∈ s := by
      by_contra ha
      have hpath : (y :: s).IsChain E := hs.cons (by simpa [hu] using he)
      have hnd : (y :: s).Nodup := by simp [ha, hn]
      have hlen := maximal _ hpath hnd
      simp at hlen
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hj' : j < s.length - 1 := by
      by_contra! hh
      have heq : j = s.length-1 := by omega
      subst j
      exact hclose he
    exact mem_image.mpr ⟨⟨j, hj'⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  have hd : 4*m ≤ d := hx₀.trans (by simpa using card_le_univ X₀)
  let left : Fin (2*m) ↪ Fin d := ⟨fun i => ⟨i, by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (congrArg (fun k : Fin d => k.val) h)⟩
  let right : Fin (2*m) ↪ Fin d := ⟨fun i => ⟨d-2*m+i, by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (by
      have hh := congrArg (fun k : Fin d => k.val) h
      exact Nat.add_left_cancel hh)⟩
  let K : Finset (Fin d) := univ.map left
  let L : Finset (Fin d) := univ.map right
  have hK : K.card = 2*m := by simp [K]
  have hL : L.card = 2*m := by simp [L]
  have left_member (i : Fin d) : i ∈ K ↔ i.val < 2*m := by
    constructor
    · intro h
      obtain ⟨j, _, rfl⟩ := mem_map.mp h
      exact j.isLt
    · intro h
      exact mem_map.mpr ⟨⟨i.val, h⟩, mem_univ _, Fin.ext rfl⟩
  have right_member (i : Fin d) : i ∈ L ↔ d-2*m ≤ i.val := by
    constructor
    · intro h
      obtain ⟨j, _, rfl⟩ := mem_map.mp h
      change d-2*m ≤ d-2*m+j.val
      omega
    · intro h
      have hi := i.isLt
      exact mem_map.mpr ⟨⟨i.val-(d-2*m), by omega⟩, mem_univ _, Fin.ext (by
        change d-2*m+(i.val-(d-2*m)) = i.val
        omega)⟩
  let X := X₀ \ L
  let Y := Y₀ \ K
  have hX : 2*m ≤ X.card := by
    have h := le_card_sdiff L X₀
    change _ ≤ (X₀ \ L).card
    omega
  have hY : 2*m ≤ Y.card := by
    have h := le_card_sdiff K Y₀
    change _ ≤ (Y₀ \ K).card
    omega
  obtain ⟨A, hA, B, hB, ha, hb, horder⟩ := ordered_subsets hm X Y hX hY
  have Ev (i : Fin d) (hi : i ∈ A) : E v (g i) :=
    (mem_filter.mp (mem_sdiff.mp (hA hi)).1).2
  have Eu (j : Fin d) (hj : j ∈ B) : E (f j) u :=
    (mem_filter.mp (mem_sdiff.mp (hB hj)).1).2
  rcases horder with h | h
  · obtain ⟨i, hi, j, hj, hij⟩ := hmH A B ha hb
    exact close_three hs (h i hi j hj) (by have := j.isLt; dsimp [d] at this; omega)
      (Ev i hi) (Eu j hj) hij
  · obtain ⟨i, hi, k, hk, l, hl, j, hj, hik, hkl, hlj⟩ :=
      mixing_path_three hmH A K L B ha hK.ge hL.ge hb
    have hkl₁ : k.val < j.val := lt_of_lt_of_le ((left_member k).mp hk)
      (Nat.le_of_not_lt fun h => (mem_sdiff.mp (hB hj)).2 ((left_member j).mpr h))
    have hkl₂ : i.val < l.val := lt_of_lt_of_le
      (Nat.lt_of_not_ge fun h => (mem_sdiff.mp (hA hi)).2 ((right_member i).mpr h))
      ((right_member l).mp hl)
    exact close_five hs hkl₁ (h i hi j hj) hkl₂ (by have := l.isLt; dsimp [d] at this; omega)
      (Ev i hi) (Eu j hj) hik hkl hlj

private theorem hamilton_list [Nonempty V] {m : ℕ} (hm : 0 < m) (mix : mixing E m)
    (out : ∀ v, 4*m ≤ (univ.filter (E v)).card)
    (inn : ∀ u, 4*m ≤ (univ.filter (fun v => E v u)).card) :
    ∃ s : List V, s.Nodup ∧ s.length = Fintype.card V ∧ closedPath E s := by
  classical
  let P (k : ℕ) := ∃ s : List V, s.IsChain E ∧ s.Nodup ∧ s.length = k
  have h₁ : P 1 := ⟨[Classical.arbitrary V], by simp, by simp, rfl⟩
  have h₁N : 1 ≤ Fintype.card V := Fintype.card_pos
  let k := Nat.findGreatest P (Fintype.card V)
  have hk : 1 ≤ k := Nat.le_findGreatest h₁N h₁
  obtain ⟨s, hs, hn, hlen⟩ := Nat.findGreatest_spec h₁N h₁
  have max_len (t : List V) (ht : t.IsChain E) (hnt : t.Nodup) : t.length ≤ s.length := by
    rw [hlen]
    apply Nat.le_findGreatest _ ⟨t, ht, hnt, rfl⟩
    rw [← List.toFinset_card_of_nodup hnt]
    exact card_le_univ _
  obtain ⟨t, hperm, hc⟩ := close_longest hm mix out inn hs hn (by omega) max_len
  have hnt := hperm.nodup_iff.mpr hn
  have htlen := hperm.length_eq
  let A := t.toFinset
  let B : Finset V := univ \ A
  have no_cross (a b : V) (ha : a ∈ A) (hb : b ∈ B) : ¬E a b := by
    intro he
    obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
    let L := t.take (i+1)
    let R := t.drop (i+1)
    have hLR : L ++ R = t := List.take_append_drop _ _
    have hc' : closedPath E (R ++ L) := closed_swap (hLR.symm ▸ hc)
    have hL : L.getLast? = some a := by
      dsimp [L]
      simp [List.getLast?_take, List.getElem?_eq_getElem hi, hia]
    have hpath : ((R ++ L) ++ [b]).IsChain E :=
      hc'.1.append (by simp) (by simpa [hL] using he)
    have hp' : (R ++ L).Perm t := hLR ▸ List.perm_append_comm
    have hnot : b ∉ R ++ L := fun h => (mem_sdiff.mp hb).2 (List.mem_toFinset.mpr (hp'.mem_iff.mp h))
    have hn' : ((R ++ L) ++ [b]).Nodup := List.nodup_append.mpr
      ⟨hp'.nodup_iff.mpr hnt, by simp, by
        intro x hx y hy he
        have hy' : y = b := by simpa using hy
        exact hnot (hy' ▸ he ▸ hx)⟩
    have hd := max_len _ hpath hn'
    rw [List.length_append, hp'.length_eq, htlen] at hd
    simp at hd
  by_contra h
  have hne : t.length ≠ Fintype.card V := fun he => h ⟨t, hnt, he, hc⟩
  have hlenle : t.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnt]
    exact card_le_univ _
  have hB : B.Nonempty := by
    apply card_pos.mp
    have hh : B.card + A.card = Fintype.card V := by
      simpa [B] using card_sdiff_add_card_eq_card (subset_univ A)
    change B.card + t.toFinset.card = _ at hh
    rw [List.toFinset_card_of_nodup hnt] at hh
    exact (show 0 < B.card by omega)
  obtain ⟨b, hb⟩ := hB
  have hin : univ.filter (fun a => E a b) ⊆ B := by
    intro a ha
    exact mem_sdiff.mpr ⟨mem_univ _, fun hA => no_cross a b hA hb (mem_filter.mp ha).2⟩
  have ha : m ≤ A.card := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (l := t) (by intro hnil; simp [hnil] at htlen; omega)
    have hout : univ.filter (E a) ⊆ A := by
      intro y hy
      by_contra hab
      exact no_cross a y (List.mem_toFinset.mpr ha) (mem_sdiff.mpr ⟨mem_univ _, hab⟩)
        (mem_filter.mp hy).2
    exact (show m ≤ 4*m by omega).trans ((out a).trans (card_le_card hout))
  obtain ⟨a, ha, b, hb, he⟩ := mix A B ha
    ((show m ≤ 4*m by omega).trans ((inn b).trans (card_le_card hin)))
  exact no_cross a b ha hb he

end Hamilton
private theorem perm_of_closed_list {n : ℕ} (hn : 0 < n) {E : Fin n → Fin n → Prop}
    {s : List (Fin n)} (hnd : s.Nodup) (hsize : s.length = n) (hc : closedPath E s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      E (σ i) (σ ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩) := by
  let f (i : Fin n) : Fin n := s[i.val]'(by rw [hsize]; exact i.isLt)
  have hf : Function.Injective f := fun i j h => Fin.ext (hnd.getElem_inj_iff.mp h)
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  refine ⟨σ, fun i => ?_⟩
  have hi := i.isLt
  change E (f i) (f _)
  by_cases hs : i.val + 1 < n
  · simpa [f, Nat.mod_eq_of_lt hs] using
      List.isChain_iff_getElem.mp hc.1 i.val (by omega)
  · have he : i.val+1 = n := by omega
    have hlast : s.getLast? = some (f i) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1
      exact getElem_congr_idx (by omega)
    have hhead : s.head? = some (f ⟨0, hn⟩) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have hz := hc.2 (f i) (by simp [hlast]) (f ⟨0, hn⟩) (by simp [hhead])
    simpa [he, Nat.mod_self] using hz


section Character
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem char_values (x : F) :
    quadraticChar F x = 0 ∨ quadraticChar F x = 1 ∨ quadraticChar F x = -1 :=
  quadraticChar_isQuadratic F x

private theorem char_sum_translate (hF : ringChar F ≠ 2) (a : F) :
    ∑ t : F, quadraticChar F (t + a) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

private theorem char_corr_zero (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ t : F, quadraticChar F t * quadraticChar F (t + d) = -1 := by
  have hperm : ∑ t : F, quadraticChar F (d * t⁻¹ + 1) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Fintype.sum_equiv
      ((Equiv.inv F).trans ((Equiv.mulLeft₀ d hd).trans (Equiv.addRight 1))) _ _ (fun _ => rfl)
  have hterm (t : F) : quadraticChar F t * quadraticChar F (t + d) =
      quadraticChar F (d * t⁻¹ + 1) - if t = 0 then 1 else 0 := by
    by_cases ht : t = 0
    · simp [ht]
    · have he : t ^ 2 * (d * t⁻¹ + 1) = t * (t + d) := by
        field_simp
        <;> ring
      rw [if_neg ht, sub_zero, ← map_mul, ← he, map_mul, quadraticChar_sq_one' ht, one_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, hperm]
  simp

private theorem char_correlation (hF : ringChar F ≠ 2) (a b : F) :
    ∑ t : F, quadraticChar F (t + a) * quadraticChar F (t + b) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  have hh : ∑ t : F, quadraticChar F (t + a) * quadraticChar F (t + b) =
      ∑ t : F, quadraticChar F t * quadraticChar F (t + (b - a)) := by
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun t => ?_
    change _ = quadraticChar F (t + a) * quadraticChar F (t + a + (b - a))
    congr 2 <;> ring
  rw [hh]
  by_cases hab : a = b
  · subst b
    simp only [sub_self, add_zero, if_pos]
    have hs (t : F) : quadraticChar F t * quadraticChar F t = 1 - (if t = 0 then 1 else 0) := by
      by_cases ht : t = 0
      · simp [ht]
      · simpa [ht, pow_two] using quadraticChar_sq_one ht
    simp_rw [hs, Finset.sum_sub_distrib]
    simp
  · rw [if_neg hab, char_corr_zero hF (sub_ne_zero.mpr (Ne.symm hab))]

private theorem char_second_moment (hF : ringChar F ≠ 2) (A : Finset F) :
    ∑ t : F, (∑ a ∈ A, quadraticChar F (t + a)) ^ 2 =
      (A.card : ℤ) * (Fintype.card F - (A.card : ℤ)) := by
  simp only [pow_two, sum_mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, ((if b = a then (Fintype.card F : ℤ) else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [char_correlation hF]
      by_cases h : a = b <;> simp [h, eq_comm]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_ite_eq']
      rw [show (∑ a ∈ A, if a ∈ A then (Fintype.card F : ℤ) else 0) =
          ∑ _ ∈ A, (Fintype.card F : ℤ) from
        Finset.sum_congr rfl fun a ha => if_pos ha]
      simp [mul_sub]

private theorem char_count_bound {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (f : ι → F) (hf : Function.Injective f) :
    (∑ i ∈ I, quadraticChar F (f i)) ≤
      2 * ((I.filter fun i => quadraticChar F (f i) = 1).card : ℤ) + 1 - I.card := by
  classical
  have he (i : ι) : quadraticChar F (f i) =
      2 * (if quadraticChar F (f i) = 1 then 1 else 0) +
      (if f i = 0 then 1 else 0) - 1 := by
    rcases char_values (f i) with h | h | h
    · have hz := quadraticChar_eq_zero_iff.mp h
      simp [h, hz]
    · have hz : f i ≠ 0 := fun h0 => by simpa [h0] using h
      simp [h, hz]
    · have hz : f i ≠ 0 := fun h0 => by simpa [h0] using h
      simp [h, hz]
  have hc : (I.filter fun i => f i = 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact hf ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hcast : ((I.filter fun i => f i = 0).card : ℤ) ≤ 1 := by exact_mod_cast hc
  calc
    _ = ∑ i ∈ I, (2 * (if quadraticChar F (f i) = 1 then 1 else 0) +
        (if f i = 0 then 1 else 0) - 1) := Finset.sum_congr rfl fun i _ => he i
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum,
        ← Finset.sum_filter, ← Finset.sum_filter]
      simp
      omega

private theorem char_sum_square_translate (hF : ringChar F ≠ 2) {b : F} (hb : b ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 2 + b) = -1 := by
  rw [← Finset.sum_fiberwise univ (fun x : F => x^2) (fun x => quadraticChar F (x^2+b))]
  calc
    _ = ∑ a : F, (quadraticChar F a + 1) * quadraticChar F (a+b) := by
      apply sum_congr rfl
      intro a _
      have hfilter : (univ.filter fun x : F => x^2 = a) = {x : F | x^2 = a}.toFinset := by
        ext x
        simp
      rw [sum_congr rfl (g := fun _ => quadraticChar F (a+b)) (fun x hx => by rw [(mem_filter.mp hx).2]),
        sum_const, nsmul_eq_mul, hfilter, quadraticChar_card_sqrts hF]
    _ = _ := by
      simp_rw [add_mul, one_mul, sum_add_distrib, char_corr_zero hF hb, char_sum_translate hF b]
      simp

private theorem moment_lower (A : Finset F) {c : ℤ} (hF : ringChar F ≠ 2)
    (B : Finset F) (h : ∀ b ∈ B, c ≤ (∑ a ∈ A, quadraticChar F (b+a))^2) :
    (B.card : ℤ)*c ≤ (A.card : ℤ)*(Fintype.card F - (A.card : ℤ)) := by
  calc
    _ = ∑ _ ∈ B, c := by simp [nsmul_eq_mul]
    _ ≤ ∑ b ∈ B, (∑ a ∈ A, quadraticChar F (b+a))^2 := sum_le_sum h
    _ ≤ ∑ b : F, (∑ a ∈ A, quadraticChar F (b+a))^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := char_second_moment hF A
end Character

private abbrev Residue (n : ℕ) := ZMod (2*n+1)

private def rep {n : ℕ} (i : Fin n) : Residue n := ((i.val + 1 : ℕ) : Residue n)

private theorem rep_inj (n : ℕ) : Function.Injective (@rep n) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hh := congrArg ZMod.val h
  simp only [rep, ZMod.val_natCast_of_lt (show i.val+1 < 2*n+1 by omega),
    ZMod.val_natCast_of_lt (show j.val+1 < 2*n+1 by omega)] at hh
  exact Fin.ext (by omega)

private theorem rep_ne_zero {n : ℕ} (i : Fin n) : rep i ≠ 0 := by
  have hi := i.isLt
  intro h
  have hh := congrArg ZMod.val h
  change (((i.val+1 : ℕ) : Residue n)).val = (0 : Residue n).val at hh
  rw [ZMod.val_natCast_of_lt (show i.val+1 < 2*n+1 by omega), ZMod.val_zero] at hh
  omega

private theorem rep_ne_neg {n : ℕ} (i j : Fin n) : rep i ≠ -rep j := by
  have hi := i.isLt
  have hj := j.isLt
  intro h
  have he : rep i + rep j = 0 := by rw [h, neg_add_cancel]
  have he' : (((i.val+1+(j.val+1) : ℕ) : Residue n)) = 0 := by simpa [rep] using he
  have hh := congrArg ZMod.val he'
  rw [ZMod.val_natCast_of_lt (show i.val+1+(j.val+1) < 2*n+1 by omega), ZMod.val_zero] at hh
  omega

section Prime
variable {n : ℕ} [Fact (2*n+1).Prime]

private theorem residue_odd : ringChar (Residue n) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

private theorem rep_sq_inj (n : ℕ) [Fact (2*n+1).Prime] :
    Function.Injective fun i : Fin n => (rep i : Residue n)^2 := by
  intro i j h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · exact rep_inj n he
  · exact (rep_ne_neg i j he).elim

private def edge (i j : Fin n) : Prop := quadraticChar (Residue n) (rep i ^ 2 + rep j) = 1

private instance : DecidableRel (@edge n _) := fun _ _ => inferInstanceAs (Decidable (_ = (1 : ℤ)))

private theorem residue_mixing {m : ℕ} (hm : 0 < m) (hp : 2*n+1 < m^2-m+1)
    (X Y : Finset (Fin n)) (hX : m ≤ X.card) (hY : m ≤ Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, edge x y := by
  classical
  obtain ⟨X', hXX, hX'⟩ := exists_subset_card_eq hX
  obtain ⟨Y', hYY, hY'⟩ := exists_subset_card_eq hY
  by_contra! h
  let A : Finset (Residue n) := X'.image (fun x => rep x ^ 2)
  let B : Finset (Residue n) := Y'.image rep
  have hA : A.card = m := by rwa [card_image_of_injective _ (rep_sq_inj n)]
  have hB : B.card = m := by rwa [card_image_of_injective _ (rep_inj n)]
  have hχ (b : Residue n) (hb : b ∈ B) :
      (∑ a ∈ A, quadraticChar (Residue n) (b+a)) ≤ 1-(m : ℤ) := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    have hno (a : Residue n) (ha : a ∈ A) :
        quadraticChar (Residue n) (rep y+a) ≠ 1 := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      simpa [edge, add_comm] using h x (hXX hx) y (hYY hy)
    have hz : A.filter (fun a => quadraticChar (Residue n) (rep y+a) = 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr hno
    simpa only [hA, hz, card_empty, Nat.cast_zero, mul_zero, zero_add] using char_count_bound A (fun a => rep y+a) (Equiv.addLeft (rep y)).injective
  have hbound := moment_lower A (c := ((m : ℤ)-1)^2) residue_odd B
    (fun b hb => by have hh := hχ b hb; have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
                    nlinarith)
  rw [hA, hB, ZMod.card] at hbound
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hbad := le_of_mul_le_mul_left hbound hm'
  have hprop : (2*n+1 : ℤ) < (m : ℤ)^2-m+1 := by
    have hs : m ≤ m^2 := by nlinarith
    exact_mod_cast (show 2*n+1 < m^2-m+1 from hp)
  push_cast at hbad
  nlinarith

private def signedRep {n : ℕ} : Option (Fin n ⊕ Fin n) → Residue n
  | none => 0
  | some (.inl i) => rep i
  | some (.inr i) => -rep i

private theorem signedRep_inj (n : ℕ) : Function.Injective (@signedRep n) := by
  intro a b h
  rcases a with _ | (i | i) <;> rcases b with _ | (j | j)
  · rfl
  · exact (rep_ne_zero j h.symm).elim
  · exact (rep_ne_zero j (neg_eq_zero.mp h.symm)).elim
  · exact (rep_ne_zero i h).elim
  · rw [rep_inj n h]
  · exact (rep_ne_neg i j h).elim
  · exact (rep_ne_zero i (neg_eq_zero.mp h)).elim
  · exact (rep_ne_neg j i h.symm).elim
  · rw [rep_inj n (neg_injective h)]

private theorem sum_rep_square {b : Residue n} (hb : b ≠ 0) :
    2 * (∑ i : Fin n, quadraticChar (Residue n) (rep i ^ 2 + b)) =
       -1 - quadraticChar (Residue n) b := by
  have hbij : Function.Bijective (@signedRep n) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨signedRep_inj n, by
      simp [ZMod.card]
      omega⟩
  have hsum := Fintype.sum_equiv (Equiv.ofBijective _ hbij)
    (fun x : Option (Fin n ⊕ Fin n) => quadraticChar (Residue n) (signedRep x ^ 2 + b))
    (fun x : Residue n => quadraticChar (Residue n) (x ^ 2 + b)) (fun _ => rfl)
  rw [char_sum_square_translate residue_odd hb] at hsum
  simp only [Fintype.sum_option, Fintype.sum_sum_type, signedRep, neg_sq] at hsum
  rw [show (0 : Residue n)^2 + b = b by simp] at hsum
  linarith

private theorem residue_in_degree (j : Fin n) :
    n ≤ 2 * (univ.filter fun i => edge i j).card + 2 := by
  have h1 := char_count_bound (univ : Finset (Fin n))
    (fun i => rep i ^ 2 + rep j)
    ((Equiv.addRight (rep j)).injective.comp (rep_sq_inj n))
  have h2 := sum_rep_square (rep_ne_zero j)
  have hχ := char_values (rep j)
  simp only [card_univ, Fintype.card_fin] at h1
  change _ ≤ 2 * ((univ.filter fun i => edge i j).card : ℤ) + 1 - n at h1
  omega

private def intervalSum (n : ℕ) [Fact (2*n+1).Prime] (x : Residue n) : ℤ :=
  ∑ k ∈ range n, quadraticChar (Residue n) (x + ((k+1 : ℕ) : Residue n))

private theorem intervalSum_fin (x : Residue n) :
    intervalSum n x = ∑ j : Fin n, quadraticChar (Residue n) (x + rep j) := by
  rw [intervalSum, ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem intervalSum_step (x : Residue n) :
    intervalSum n (x+1) ≤ intervalSum n x + 2 := by
  let f (k : ℕ) := quadraticChar (Residue n) (x + ((k+1 : ℕ) : Residue n))
  have he : intervalSum n (x+1) + f 0 = intervalSum n x + f n := by
    rw [show intervalSum n (x+1) = ∑ k ∈ range n, f (k+1) by
      simp [intervalSum, f, Nat.cast_add, add_assoc, add_left_comm]]
    rw [← sum_range_succ', sum_range_succ]
    rfl
  have hf0 := char_values (x + ((0+1 : ℕ) : Residue n))
  have hfn := char_values (x + ((n+1 : ℕ) : Residue n))
  change f 0 = 0 ∨ f 0 = 1 ∨ f 0 = -1 at hf0
  change f n = 0 ∨ f n = 1 ∨ f n = -1 at hfn
  omega

private theorem intervalSum_shift (x : Residue n) (k : ℕ) :
    intervalSum n (x+(k : Residue n)) ≤ intervalSum n x + 2*(k : ℤ) := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [Nat.cast_succ, ← add_assoc]
    have he := intervalSum_step (x + (k : Residue n))
    omega

private theorem residue_out_degree (hn : 578 ≤ n) (i : Fin n) :
    n ≤ 4 * (univ.filter fun j => edge i j).card := by
  by_contra! h
  let x : Residue n := rep i ^ 2
  let A : Finset (Residue n) := univ.image rep
  have hA : A.card = n := by rw [card_image_of_injective _ (rep_inj n), card_univ, Fintype.card_fin]
  have hsum (z : Residue n) :
      (∑ a ∈ A, quadraticChar (Residue n) (z+a)) = intervalSum n z := by
    rw [intervalSum_fin, sum_image (rep_inj n).injOn]
  have hχ := char_count_bound (univ : Finset (Fin n))
    (fun j => x + rep j) ((Equiv.addLeft x).injective.comp (rep_inj n))
  simp only [← intervalSum_fin, card_univ, Fintype.card_fin] at hχ
  change intervalSum n x ≤ 2 * ((univ.filter fun j => edge i j).card : ℤ) + 1 - n at hχ
  let f (k : ℕ) : Residue n := x + (k : Residue n)
  let B := (range 20).image f
  have hB : B.card = 20 := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have hh : (a : Residue n) = b := add_left_cancel hab
    have hh' := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (show a < 2*n+1 by omega),
      ZMod.val_natCast_of_lt (show b < 2*n+1 by omega)] at hh'
    exact hh'
  let q : ℤ := (n : ℤ)/4
  have lower (b : Residue n) (hb : b ∈ B) :
      q^2 ≤ (∑ a ∈ A, quadraticChar (Residue n) (b+a))^2 := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
    have hk' := mem_range.mp hk
    rw [hsum]
    have hshift := intervalSum_shift x k
    change intervalSum n (f k) ≤ _ at hshift
    have he : intervalSum n (f k) ≤ -q := by
      dsimp [q]
      omega
    have hq : 0 ≤ q := by dsimp [q]; omega
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hq, abs_of_nonpos (by omega)]; omega)
  have hbound := moment_lower A residue_odd B lower
  rw [hA, hB, ZMod.card] at hbound
  push_cast at hbound
  have hq : 100 ≤ q := by dsimp [q]; omega
  have hqn : (n : ℤ) ≤ 4*q+3 := by dsimp [q]; omega
  have hle : (n : ℤ) * ((n : ℤ)+1) ≤ (4*q+3)*(4*q+4) := by
    exact mul_le_mul hqn (by omega) (by omega) (by omega)
  nlinarith [mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ q-100 by omega)]

private theorem large_parameters (n : ℕ) (hn : 578 ≤ n) :
    let m := (2*n+1).sqrt+2
    0 < m ∧ 2*n+1 < m^2-m+1 ∧ 16*m ≤ n := by
  let s := (2*n+1).sqrt
  have h34 : 34 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hsq : s*s ≤ 2*n+1 := Nat.sqrt_le _
  have hlt : 2*n+1 < (s+1)^2 := Nat.lt_succ_sqrt' _
  have hprod := Nat.mul_le_mul_left (s+2) h34
  change 0 < s+2 ∧ 2*n+1 < (s+2)^2-(s+2)+1 ∧ 16*(s+2) ≤ n
  refine ⟨by omega, ?_, by nlinarith⟩
  have hle : s+2 ≤ (s+2)^2 := by nlinarith
  have hh : 2*n+1 + (s+2) < (s+2)^2+1 := by nlinarith
  omega
end Prime
private def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, code => code % 1048576 :: unpack k (code / 1048576)

private theorem length_unpack (n code : ℕ) : (unpack n code).length = n := by
  induction n generalizing code <;> simp [unpack, *]

private def digitVertex (n word : ℕ) : ℕ := (word % 1024) % n

private def certVertex {n : ℕ} (hn : 0 < n) (word : ℕ) : Fin n :=
  ⟨digitVertex n word, Nat.mod_lt _ hn⟩

private def checkEdge (n a b : ℕ) : Bool :=
  let p := 2*n+1
  let root := a / 1024
  decide (0 < root ∧ root < p ∧
    ((digitVertex n a+1)^2+(digitVertex n b+1)) % p = root^2 % p)

private theorem checkEdge_sound {n : ℕ} [Fact (2*n+1).Prime] (hn : 0 < n)
    {a b : ℕ} (h : checkEdge n a b = true) : edge (certVertex hn a) (certVertex hn b) := by
  obtain ⟨hpos, hlt, he⟩ := of_decide_eq_true h
  have he' := (ZMod.natCast_eq_natCast_iff' _ _ (2*n+1)).mpr he
  have hr : ((a/1024 : ℕ) : Residue n) ≠ 0 := by
    intro hh
    have hval := congrArg ZMod.val hh
    change (((a/1024 : ℕ) : Residue n)).val = (0 : Residue n).val at hval
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  have harg : rep (certVertex hn a) ^ 2 + rep (certVertex hn b) =
      ((a/1024 : ℕ) : Residue n)^2 := by
    simpa only [rep, certVertex, Nat.cast_add, Nat.cast_pow] using he'
  change quadraticChar (Residue n) _ = 1
  rw [harg, quadraticChar_sq_one' hr]

private def checkTail (n first prev seen : ℕ) : List ℕ → Bool
  | [] => checkEdge n prev first
  | x :: xs =>
    !seen.testBit (digitVertex n x) && checkEdge n prev x &&
      checkTail n first x (seen ||| (1 <<< digitVertex n x)) xs

private theorem member_bit {n : ℕ} (hn : 0 < n) {x : Fin n} {xs : List ℕ} {seen : ℕ}
    (hx : seen.testBit x.val = true)
    (hxs : ∀ w ∈ xs, seen.testBit (digitVertex n w) = false) :
    x ∉ xs.map (certVertex hn) := by
  intro h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  have hh := hxs w hw
  change seen.testBit (digitVertex n w) = true at hx
  rw [hx] at hh
  contradiction

private theorem checkTail_sound {n : ℕ} [Fact (2*n+1).Prime] (hn : 0 < n)
    (first : ℕ) (xs : List ℕ) (prev seen : ℕ)
    (hseen : seen.testBit (digitVertex n prev) = true)
    (h : checkTail n first prev seen xs = true) :
    (∀ w ∈ xs, seen.testBit (digitVertex n w) = false) ∧
    ((prev :: xs).map (certVertex hn)).Nodup ∧
    ((prev :: xs).map (certVertex hn)).IsChain edge ∧
      ∀ v ∈ ((prev :: xs).map (certVertex hn)).getLast?, edge v (certVertex hn first) := by
  induction xs generalizing prev seen with
  | nil =>
    have he := checkEdge_sound hn (show checkEdge n prev first = true from h)
    simpa using he
  | cons x xs ih =>
    simp only [checkTail, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hnew, he⟩, ht⟩ := h
    let seen' := seen ||| (1 <<< digitVertex n x)
    have hx : seen'.testBit (digitVertex n x) = true := by
      simp [seen', Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    obtain ⟨hunseen, hnd, hchain, hclose⟩ := ih x seen' hx ht
    have hd : ∀ w ∈ x :: xs, seen.testBit (digitVertex n w) = false := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hnew
      · have hh := hunseen w hw
        rw [show seen' = seen ||| (1 <<< digitVertex n x) from rfl, Nat.testBit_or,
          Bool.or_eq_false_iff] at hh
        exact hh.1
    refine ⟨hd, List.nodup_cons.mpr ⟨member_bit hn (x := certVertex hn prev) hseen hd, hnd⟩,
      List.isChain_cons_cons.mpr ⟨checkEdge_sound hn he, hchain⟩, ?_⟩
    simpa only [List.map_cons, List.getLast?_cons_cons] using hclose

private def checkCertificate (n code : ℕ) : Bool :=
  match unpack n code with
  | [] => false
  | a :: xs => checkTail n a a (1 <<< digitVertex n a) xs

private theorem checkCertificate_sound {n : ℕ} [Fact (2*n+1).Prime] (hn : 0 < n)
    (code : ℕ) (h : checkCertificate n code = true) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, edge (σ i) (σ ⟨(i.val+1)%n, Nat.mod_lt _ hn⟩) := by
  cases hu : unpack n code with
  | nil => simp [checkCertificate, hu] at h
  | cons a xs =>
    simp only [checkCertificate, hu] at h
    have hbit : (1 <<< digitVertex n a).testBit (digitVertex n a) = true := by
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    obtain ⟨_, hnd, hchain, hlast⟩ := checkTail_sound hn a xs a _ hbit h
    apply perm_of_closed_list hn hnd
    · rw [List.length_map, ← hu, length_unpack]
    · exact ⟨hchain, by simpa using hlast⟩

/- Each entry for a prime lists one cycle in base 2^20, least significant word first.
   A word stores the vertex (counting from zero) in its low ten bits and a square
   root for the edge to the next vertex in its high ten bits. An entry for a composite is a proper divisor. -/
private def certificateTable : ℕ → Array ℕ
  | 0 => #[
    0,
    0,
    0,
    0,
    0,
    0,
    0x8030040501801004040040200800,
    3,
    0x100600c05018070100400c01004030200200800,
    0x200400c01020080140301c0701405018060100200800,
    3,
    0x18080200202c0600c04018090100a0040500407004030280101c00,
    5,
    3,
    0x200a0200c0200d0280b020080380900406028070080400c0100c05038030280200800,
    0x3c0901c0e0140d02c0c0200b034070180a01005014080140303c0103006004040340200800,
    3,
    5,
    0x1c0d0380f00c100040c008110140801c0e0140a0240b0040900c0503007030040340301006010020240103c00,
    3,
    0x4c0d0401104012030100480e0140f0480b0400a0100c0500900c0803807010060100202c05050040300301c0104c1303000,
    0x281302c0b048140440e0500f008100400d044120540a01c08048090440704c0200c0604803034050440400c01014110300c02800,
    3,
    0x381001c1203c140480f0341603c1501c0a02811048130040c0400d0040805c0b0040505c0902c070200204401054030280604c040480e01000,
    7,
    3,
    0x58110141502c17020190141605c130080d064080440a0440e00c09048060540c04407044030680503401020020240401c0f0481204c1004818064140480b03c00,
    5,
    3,
    0x101c074170601a02c180441405412070160641500c130580c04c100180d02c0e0280b044090500500c0a074010240f02804068080301b05c11060190100605807070020380302000,
    0x1c1c0241b05c0d02c1d044180301a0280f0401505c110080c0400a03405030030380207006060080500400c010101402c090681207817008160080e02c100301902c1303c0b0640700c00,
    3,
    5,
    0x3c1e0041c04012014190681b0701f03c1a01c18020140301105410030160700e078080800b0700c01c05058020041301c1d0140d02c17044070380a05c060641504c010802001c03074090340405c0f08400
  ]
  | 1 => #[
    3,
    0x7c190501a05022040170041d02c210582007c10070180600d038110500c0540b0440708c08050050240103404068160300a0380f06c1b04c060501e074090101202013018030100e0501f06c15068140241c07c0200800,
    0x901b01021080180781a0681703c230701604c15070110900f068140300d034020040b0500c0880a068080180908422044130481e0142008c1d0180e03c0707803004100901c060050241f08c040781908006054120340105400,
    3,
    7,
    0x401a03c2205c26030240881e0841d0241c07019018150101b0181103418054090400205c100500e08c0400c010141708c0308c05038230380805c1408c0f07c1f02406044120500b03c16048070540d0182500c2104c0c05c0a070200381302800,
    3,
    0x1c1e0742204c2104c170482303c2709c1d0681a02c1c060060500b04c090280f0801904007064050840109c04034080701f0581b0080e0182807812008130302408c1403010054020940a0940d0942601c2001411090250940c0641600c1502c0307c1805400,
    5,
    3,
    0x8c2b0402406c2a0881f068200101b0b015084210581209c0f0a811074100200e0a40705005044030680602c0403c1709c29090260382205002068230942705c1307828080010301903808008160400b0441d03c1a0b01c01c2507418084140580d014090600a0640c05c1e02c00,
    7,
    3,
    5,
    0x402202c250102e0542a03c2c0381f080200ac120600c01009084130301d06807088080940d08c0b08c060a404054270b014014010901100c1e0581c034180042f0041a0180200410010150082d0400309c0f02c1b06826018190a8210740e03028090170a00a084240c0050382b0b823080290981602c00,
    3,
    0x2c1800c270482f0a42b0ac2e0581c0a02409c1900c2302807088140841208c0d0340f0180a0a8050ac04048030241b0581e0b010020290542d088090c40c06426080310601100c1d03022090060c4170a80e0882507c1f0702104c160881a0ac01058300402c014080b413028150a40b07028064200202a07c0200800,
    0x543104c250ac230b02e0902908027058300c02201c160bc210641d0381b0101305812028080c80e0a40a06c090b41904c32078040a00f0a41c06c2b0900303c1104c1e08c1703c2a078280b00b0780707402064010682d04815054180500c0582000c260082c0240501824074100640d04c2f080060481a0b8140481f0a400,
    3,
    0x54230bc320ac21080340b82a0282f0cc1c0a4300b8190801b0b00d05c1a0200b080060c4120cc0a008090700400c010200c03c1e0741f004280b80f05c240582001018020310402c0c81601814030030a8220501d008080802902c130ac2b0281507c2d048070780500c110d00e058170b4100882e0a43307c250802608c0207c2706000,
    0x8300b82a010350a029098320642e050220081c04c14054160441504c0a0b8120101100c090a00707c08014030d0340582608001040050880c04c1b0802f09006038180b40f0942d0502509c210ac1009c0d0700e07c27044170a4190940b0381a08c2008c310082c0501d00c3308c2b0381f0a8230b802078040cc1e09c13088280c82404000,
    3,
    0x7033040350b8300202b010370282f04c3602421070200301905c1a0dc1807c1509c0f0b00e0480d00409088030701409c0b024290642701411058310681304c32020240a42e04c2508c1e04c2c034170dc100a826020040a8070100a0b0010d42207c120642a0181b0c8280d40c0441c0b823008080d82d0b80503816084060b4340641f0ac0203c1d03000,
    5,
    3,
    7,
    11,
    3,
    5,
    0xf4330dc3a0e4340c4390d42d0642a08428064270d026078240b8250641c0481904c080900b0cc06078010e814004120d8150f4030a01e008090e4070902f084040d8180981b0700a0880f0982b0781a00836068290bc1f0b43701c2c020130e0170441d0c0300942e064110c80d0c8200c4220743b02c3207c160cc3c0580c070020d03d0e0230603e0940500435004380303105c0e0bc100a42104400,
    3,
    0x183f034380b03d0643e06c310682b0942a0d0200a8270902f074131040b0cc090080f0ec240440a044030f406094170f8190281a030230081208c1003814030370fc1d050210dc2807c250f0040e8330dc150d83606422010320cc290dc180783903c05020340d4160a80c0800e0941e0582c040260682e0a4110342d0e8300780d0e83a1001f0bc080201c034020041b0583b02001018350803c03c400700700c00,
    7,
    3
  ]
  | 2 => #[
    0xd83b0703503440020240383c0182f0501d0a023020170d81001c0c064071042c0902b088030f801068130d40603c080b0020943e07427098310e03004443088220b0290483d0241c0f4200a02102014084410ac1e0ec04110380741b0d0150783a0e82e0c01f05432034160540b070120b40e0381a020280140a0c033068390502a0c0340f0370f00f03019028250702d00c0904c180d826030420783610c110640d0480508c3f08000,
    0xd43908c4005c410e43b0783a0bc3f054320c0340f42503426060190382d06c1e0a40a114140d02a0f407070080702f00c09098210c011058061100c0c40405c3c088130a01f064430ac220a40f08044018360e81605c1b0bc2904c420ec3707c270880104402078330ac2b0c00504c3e0ac240ac0b024180181006438104310b02c10017110280f41d048030441c03c0d0280e01c1a1003008415058230a4200bc3d0ec120082e0883510400,
    3,
    11,
    5,
    3,
    0x743e08c3d0c03701447044320e42f0d02e004250bc351142c100240182b0241509808088230d8060ec0d070040b0140b034018450c820048441143f0e83309429114090783c0d83b05028084430b40c0fc160a4420801201c2d118391283a03c300c81e0581d118130740e078100881c00c171101f0080a0a42600848058210fc2a05c1b04c41080070ac40018380f0310e8050880f07419004460902202018064011282701c0206411080490f8360701a0d00b0940311000,
    0x503c0a4420743f0a82f0bc35128330743201830004290d02e11c261101e0b4150f00f114071101c0e40609c010600a0f03702848060470a00c0441a0ac240942b0202806c311241d04c1b0640b08c3605c180f4190e02706c250f41204c490d4221140d018110a42d0b0380bc4a0d02c0903e030080d04100c430ec340b4020383907c400b8230c40911846100210481411c2a1003b0841701c0403c3d00c1302844098031141604c050b01f1283a0d4200a410098450300e01000,
    3,
    5,
    0xb0440dc4a09c45114490a429014340082605c1e134320bc4107420128170180c0c8101280a04c05048010ec040882b0c81a090150f04b050110682709c0e02c2f1283506c1203c06010020a03a06c3612c2d0dc3707c4c0f81b0fc031240b060420781909c1f0c43f0103806c3e134211144612839034280ec400a4300cc230280707c2e080330182c0184801009024430883b138160ac0f08c3c05c180241c03c0d0444d0244700413084141042a0702403c250e01d0c03d104080643107c2201800,
    3,
    7,
    0x8c4a078450144110c2f0e439128370bc440984b0d82c0142b1442d1201d0ac1c138190e4100e817004250600613c160243a0285007c2404c1109c05048230dc310ac0c0a4340b4030f4470681407807058401141b11835014290f03c0e43611c33098420243b0f812114210244e050150c80d1101f0881e0dc430c4280a80f0e4180340b004381084c024010ec2a12826058300441a0b827094040f002028490582210c4d1183d0c43e08c3f0d8081300e0640a008320e0460482e02c131202007c48118091384f02400,
    3,
    0x83d0f0460c04e02c520c44212c3c144210a0300ac370042d074230c81e01c260fc0f0bc1f06c0d0801905818040070d03905406010020cc3b0242c040510a4320b81a12c20148280b00e0cc081341713c2e12844114030183308034040050680c0904a09824020120ec1012011080010cc290682f1284c0cc3602c13090140c83a0180b0283f12c400f01609c3107c380741b14c4112c5014c3e1444804c0a0e41d0fc4b0c0450e41c018470fc220404f04835088090802a1104d0dc250d42b04c150d44309449008270780407400,
    13,
    3,
    0xc83903c470d4521584c0a0481282d1404311437114290e81d150180b8120582a0ec11050050e00309008104070e0221142f0584400c490b05412c01110280b84f0f0250701310c0b14c550ac2b108500bc0e0ec3207819040170a81600c1f118460d03d1342402c360f0230d040114040b43f0e84e0a026054450d83113c530bc0604433054270e4141001e03c3a0ec380f4410941b1482c0bc3c00c0a03c34034100683b078350404d06030074090e84b0ec211202e1580f014021400c008420603e0281a0c8200b44a0841c03c0d0c4151405104000,
    5,
    3,
    0x404a0e845138440283e0404214c3b05036080300bc250982910c220140c0cc210601d03419070130f40a08401040530c82614c4b0f8021244f038240dc34010390a83214c05094100b01f1641a1143a15c161043d00c150bc1715c3812806104510f42a02855124350d00b080500a05205c180500d0bc570a8540d82b0341c1500e06c4d0805603c480681e12c580703f0ec03020410b808144400502f0a44c0b82804c3c0301402c09008311282c0a404138471100f0fc2012c2315446108271482e0842d044070a8110d4490e033134430dc370ac1214c1b0084e0ec00,
    0x118411283b13c510c84f140540705515c400a43e0a4330f83814c2905c2d08026040050442411c1c13818090010c4490bc0b038200243003c1d0cc2e0944404c4d0902f1044a1181f140171384e04423060530ac5900c090c84c0641a0d432028060d8450441314404020371340807410084160500d07c3a088520542506c560ac191502711c3f124031605809c4b01c46120500ac220540e02c3913414048151403d0b0070dc0a11c110a42c0b8480dc1e0e80f018350e82806c420f0341040210c5715c1b11c2b0f812154310500c1603611c431642109c2a0303c0984709c00,
    3,
    5,
    11,
    3,
    0x444f0ac5d0f05a0ac511644c1384a02053040480901c1184207c2a01c1e10c0f0cc15118190080c0500d14804048490c8201704707c451002d0504d1340a0e01f074291701304c23028070e8300e40b15c2e01c380ec4415c351403a11c0308c461383c15c14014010c4250c812028080c409074501640215c390385501c4109c321504e1184b08c171142816406108160745c1705402c0510c580c41b1102f1683316018140270285b0cc2b0f45e134570c02c08c0e1143b150560e0260081a1784000c340743d0703e09436048590ac43100311702104c1d128100583f03037080520b42404c111402201800,
    0x543c0303902856054380501a0e0350f0490342c040241204408c211481d0dc09080060381e0b407070010a804050020a4520545b154430b4290cc420584f0e80d0c8260144b01c470c03e0041116c5c0d80a08c27040460b4570200c0141b0102f0a05802c0e0605a104081280f03c03078200b4551684d02c3f0e41902414178361781005c3b0505e0c02e170481745402c050f43710c590ec410704c0e82b0c0280c816050311002d0e0330085f118400100b06c2302c30064171403a0844e098130ac3203025180341781510c4a14c1f0103d1142217c2a15c5006c1c08851060530801213c180284512c5d0b400,
    3,
    0x14c5b1305d0546016c55034560e44805c4717c400d8430343d0c4451242f0a01e0341a11413100310e414068070d422170420ec250641b020051443b128381643709802150351581c0a42a10c1d14c5302c30074010a041144521345413c0611c4a0843e0c4211844608444040241400f1183f12433078500304b11c321680c188160043c1440d05c0a0885e0904c07c4f090180d4510600901c1f054390b02807c3a0142b0903611c570d02c1485c1242302c1911c150fc5a0cc2d0dc27014170044d0fc61090030b8260242e104581484e1480b13034128200900806404034120bc59024290dc0e1581013849008111185f0e400,
    0x98620103f100610883d1145a10c2e0c83800c371602d0242c12c271502506c201801f0bc1b1381512808014030dc051884008c1e184041204b15c35010210b0420fc0a0fc41110391184604c530544c0f45f0801a0e04506451048140481d0343c0a41805c5b0e4291482f024550b8360281c054320ec430840e064301700f030260f4090a419148161285d0ec0109806010020d04d0f8440d85409410148591645e0c433094521244e0a447114311380703c3b04c230143e00c2b0286012c480f00b070241684912c171440c0bc5617c570e85c10034060110e8120c4500f42a0dc0d128280844a0185802c4f0603a154130982201800,
    3,
    7
  ]
  | 3 => #[
    5,
    3,
    11,
    0x124680445619c5114c670445d0ec5503c4a16c461a44312c360bc260a82b1802e0141306c2917c0a118051000817c171201a0a8060285316c310344405047178111841609c4c120191681d12c6119c3304028184381a05c188031883a1782c1400414825028150cc451806411c3f13c420a45215c211605810c1f16c500a42709c010984d1580b0c03703c0c04809020481000e18c301144f17c63070540141b10c23040020b020014180ac41030100982a01c2d084390ac240841c150070fc5e0c40d13065010600c42f180620984b0f0570f43d16c490384e0e44007c5a1a435120340f03e1005b0ac320c05f1883b114661785901c22124140fc121081e0a80f04c3c05800,
    3,
    5,
    7,
    3,
    13,
    0x1386c1104719c6e1385c0346a0385409c681186704c511103f1143712c451a4330704d08c3b04821078200d01402c091082d11830080161605d080151684a138401244601c4b17c420745e0f823140281840e17849118531382e0f42508c590e82b040620745f0e8650c41e064321642a1604100c640242913c3e064580581c0ac050185a00434090660284e0dc31024240900b0d0030a852080060d43600c13158350e0260a408084630784c08c0f0b03a0f00d1981f1a4100645719444180010a0550e84f0300704c171a42f0986d0e0380ac1d07c270281a02c50128600540a16c390080c0504302c3d0b41803c48104120d002154691282c0f0560bc1b0b45b0bc2206c041806b0583c1ac6117c190e4110e800,
    3,
    0x286a0105f1246319469160671b05d1645a0fc530d848070151542e0682904c281b4051b0080c00400c010640c14435080100d04717c091b06c1784b0c03707432134581b00e09c0b04c1711c5c1383c1b4030e84d078510dc1d1bc2a10c450484c04c70014400ec270706e14c3b030431bc190e026070070242d0781308c610501600c6414c501605e04023118110b06011c4a098240e42f1c40209852134181706207c20114540a8220cc6d0f034190390d8121042b050681005513c57078300b41c1581b0cc3a1280d0d4380306b0901e0a03300442094660c4491186f0041f07c210303e0a40f1bc461805b1804f1a406038651102c0bc0a0d4360701a1884107c14070250805608c31140440844e0f43f0785905c3d1bc00,
    0xfc660f4621686107c5c174510f44c054581781e088490143d0803a0c8230f80b03c1d0580e03c3109c1b11003168081a0430480f040210a06d164040d45f0a04d1643c08c520485614c291706f1583316c6b1985b09c2d048060c83f0e0110600905c340c44e144250644a060380c8630183b19c690c82b0f00a0e8260d04715c0c0044f168411c41f0ec2f158600d42c18c4214c441ac37094351c817048161285300c1c0c43212c2818870094301a0010cc220a85410c671201a154650ec20134130ec151081414848174400206a07c1818424070101345702c68014501c845060361445e0f85900c2e0c00d150710905a08c191ac6c0206e0105d1040205c5506812148071100511c270f0640602a17c4b108390d44609c3e02000,
    3,
    0x18c6b0a4731bc601887005c4e1886e04459124560706c0684417c391ac2f13c3f19c220082714c1f040210781314c2e050350f84209c101380206037144630e0450ac4616c570b06d1783b1400619c4908c3a160361305f0c41416820068720e00e0686f0f8011ac1a1485519c320cc3809c531ac7105c6407c2c06c2a1984f0585e09005134670544c1245a140150e01b0880d0dc5d15c2d10c0311c0b12025108660b4471a04d1b00c1803d1643116c5b180500bc400881810017198120b41c0600817c411840f0e42404c110d02600c480f06a1c8680085210069008230d4190503319c2b0985415c5c1143e178650901e0e8300d44302434134611501d07c58134621642900c5114c28134160103c1940a1c04b1404a028040f0091a40700c00,
    5,
    3,
    0x1a07604c691dc4c1b46613c641845517c5712c4b154490fc48164210703f06c4204c541a8360f82d12404198120a0180503c150070f44a07850170390785312c6115c7519802034271d8461b00a11c3003c2a0405906c13028721a8651581c01c3d06005160710bc1d0241613c0106c2518410128630784316c260f84406037030601947404c1e1405a0884d0f42e144671802205c03018511985c0b06c02432028060d01f180701d46b164470f05e01834194311d81a06445090680a4380084f16c3302835040141742b1a81919c1b1943a040520382c1a40e1206d07c5f1b8411d0150382412c2910c3e0501705c4e0180d1a40f1847319c6a1386211c401282f0645b1b0090e46e07c2007058098560400c0585d1383b0ac6f14c111040b0b4231882804c0809800,
    0x118640f466150610bc76178650545606c5d0f82f1d44c150391644205c4618c310b4161d82407408110050400218c340e0320706013c6306c5912c4b09c3f14c290a47417c300080d038441a0181a0751685b160770d04905c5c08457044731ac1a074230dc2c1700e0c451118250542a05c0112c4506c1d194060841c10c6a128531b06f1382d12840018671cc3a0744d1b42812836180370f46d10441178170a8331b4220ec6c0341f1046b0b05210443020700646e1b03b064111d80c12862120350a009094270b0580204e16c2b1380f14c200601b030381441e0e8140c47211c3c1cc690603d04c5f1dc5a00c130180310054150710e4150b4261780a01804138500683e0101908855014681d84a1dc5e0f84f0ec480d8210a012048070442e0cc0b0c04704c1010800,
    3,
    5,
    13,
    3,
    0x94650705f0e0530d01215c1f11463008350345c01c3c1880f1d84a06c211841c1381b10c330f8161c40d1d40a1007a13c27074341c8300c869190761483d1407c1146b02c361804f18838154580b42b0ec1919c230a8420c4791c8111d4551d0661381e1583b0882a1444403c4c0a02c1e41011824134750345d09051134171bc5a17c130c004180280c43918060178490203107068034070487b11829064081083f0440e1382f1c0540a0021a825194180900304c431084604c560640506059198671204d1502e0185e0dc0c0b4010501d18c1513c711c0451846d048570b0321a45b07014094770c46e0f8701a0640bc091b02d0540b09c4b17c471886f0785015c401ac411c4730f0221d86c0707214878040741e44e0a02609c1a0844806c6a134060ac200e43e1e862190520f437184611f03a13800,
    11,
    3,
    0x4043144740a46705c5c0e4661c44e090480b42e0cc3f154291a8130d03e03c19080151d01c11c1d064081e00f1084a164501803a1845d144511347f018381bc690f4450f8701786e158350f07c128580f4570f462154310144f1f0591e425028171740b13c200105b070640b0051801a0e81f05018078121080e17c160a456144060302b0483904036020021e43d1dc5f1a4441746b1b02f144300e86812c3c0407e010711e80a0842a058141106312c21078610f40416c371107d0a41b16c5415010094111007a0a40306846054401900c1e4261e80d1e479170721e43315c07010770086a14c0914c221e8551487b174471b44107c650f46d124491686c1a44b17473178341287602c3b0906f04c781945a130320602310c2418442104751d4520a82811c531006017c1e01c4c0b02d05c2c01c010b8270745e0904d12800,
    7,
    3,
    0x1bc760b8790907b1786714c591bc311f0800cc2e2005809c571903b2082a0fc2308c130a45e0dc200dc180340b150261987c0b05c188731ec2719c060646b164290e4521c43a1ac0803847088550dc6c1941216c7106805184770e84f0741f07c6a1b07513c331f062044690f40d084351283d20c01100510b44a0380a11403204810606f0f8171a845154240483e19c100744d08c2b144560642d06c5d150540f07d1d4191d0401c846044530401e0b0071a43203870044781445a138641d8650ec6e0a87214830110211140f0c02c1e81d1f8821804c17c63130430b0441640e1183f0c8481e42808c360601b16416018740942f038410704e1787f1fc150ac500c81c00c370d04206c6114c490e00c0485b0a45f178110ac4b1e40915039084681b4600841a15c140d86d1483c0686616c040b4340ec021f8380a8251547e0842208c7a15400,
    5,
    3,
    0xd46617c6c084760487517c5912873134521545e0605706c3b1843e170530cc491302b094300cc1302821054190884e11c5807c7a1d02f1e85c0d040068470148106c3f050281b06703c0a0cc0c12c8007c0405c271cc010d83c0cc340c025070831e04c0c4141d4480f87d1a8081f01c12072218181e8070b80e02436204371fc85088150d46b138450d4060a877090091f86d1085a0606e0484f0203a09c621e40317c0b0487b068331940d218441cc7f1e40f038320f0411ec511681f06411204820082c1342a184230782e1342d1ac50080391a4691e0560bc742004b1084a0dc161884d098380dc0219c781d8711d45b0d01a1f4681d06f17c05168241146a11c120dc631c05f0b035158311e01d1f0201b854020640e46109c3d160290f4651005d0907014c430802204810048170041b18c791084603c1e13c7c174421a07e1508413060008260545506400,
    0x2187605c741885f11c6a0947c1e86908c4718c631a44b1504a15c7300c5d14c4106443050310a4201d00b19c1c11c1902428080140a417124571b47e1dc150c05216c860400a204340fc4d1f4091a43e1580315c5c1c82605012194370082d1000f0c8621c8401186c0844f1e43c14065150540947b1943d0f42f1800e1f4461ec422083f0c02110c61038811f085058551441b1986f028711ec800c0780c81f14c5e0c42904467130560b02a0e03906c130d02714848204771d0500cc080f82e1c8231881809c22200250387d16c0417c3b200071841a1ac662184c214380c46d09c491c8680c42c0b0331503a0244501c790c0240d80c1d46e0207a1a07f17035068830d88416c10008160b80d1a0301444e098530b436020020f4601745a0a0440b0591d4060446b1fc701f01d1e8511a4750207216c051dc5b114581d08213c1e12c6411411118011783204c2b18c00
  ]
  | 4 => #[
    3,
    5,
    0x881130620b48220c6e0c0710b87e198630945e0086110c4b1bc422204e150441d03e0482403c2304c211a8191542b1205b19c6021c131281f068561a81d1f466068280e83b1d00916c8416833068400185a0f0300a46c0c81a1e4880080b1e8451a0862245f200681182c16817220500687f20c260f40820c3622465180830a41420c3d02c250d8320081b134121e43f0280511c060a4101a0770440c210780c407224380fc7619c5220427038691bc700a029210891841e13c741c42a0182e0a45d0504f074150444d140851a42f10c02078482102d1b4411883c05835104031dc6b1940a2041c04c4611420130790584a0c067204550c8471840d024591b43a1bc751641110c3410c011186d174642207c0e843030510305c2000e1887a0984920872208581cc2218c181a8530fc3120c870ec8003439100732184c028540200f1841613437024040bc5706c7d1006a16c7b1e86f1f400,
    3,
    0xe8791b46e1046f04c7303458014891c88a1ac712143004c530f00b0e05e038221c83e1b01211c242040418c2e1d07b0bc1e1d04f1481f0042b204721906104c560400c1a05d128111c03f1f435230571041506c522187c04c7a04874228091c41917c650281c0048518055028171586805850088591f07e05c0a1b43c1e88b1746c0b04113c420441b0880103c88160820bc7610c750a4380681d0bc66090771903719c4b1a080050481bc630485f040141f42d0bc0d1ac270e04a1c828208341cc200bc6a220700406b1ec430a840068060fc4c1b48322c0810c441083222423214871e8600541803c5403c7d1b06d15851158101f8451102c19c1a048031683b2242a02c290446219484140640f4160ec7f1005b11005210690103d08c251f45a1a40f0c081084261043103c331245c0b82f04c2109067224130940e1983906c3a0384904436020022044e20446028780248614847184070f84d1b400,
    0x30841a4661e4741d0550b06e20c600405c0145114c4e2004f0043b06c570e81a0d4480a01e0dc2315c1f230111b80d03c56138321d8101ec8611c6306c5d1e85a0b4311d83e2247d08882088591e812024671c8332148811443074720ec7f15c89074301548712816044280d04b128370a817024751782e00820128290d82c1041b0200513c021b41c0b8261402d064641c46521c760388a1006c0644411c832088c0685e0244c16c582346122c341d4501e00c1b8151b40f15c36138350800a1387a2243915840118211906b10c381e42a2282f1e45f18007198780c4031f04711c140684503c73198090c48514808194011bc542183c1d07b1884d1fc811904a0446d1b47906868100250187e1bc0413041188691a8220d4802340e1740b1b0061505b2141d118180b8191083a0444606c6f0a08b094521b071010270346a138701f05310462198130a03d010240742b214491e43f014422187c1c07702c00,
    3,
    7,
    17,
    3,
    0x11c861748807c6f0a4710b4751f06a0147414c60118500604911c351fc2f1ac2c0643f18c120f803174140140106487124450f07e0f08c1c80f240201041917c4b14418054400d4131483a220730a40921c060d825084341bc1c230801d41e22029114110c05e0e85d14c261043b0c87c2288220c051d43c2207f1ec4a0e4560bc550987a16c4f0787918c581001b1a431058391ac321d0910e04618c6613c510b88a1bc0c0d07d22c520d80d190530f40a17c4d1b8020a0621947b204841481f12c380dc631703e1f87804027018100d88b044651542a0283020468208420305a17c0b1c42e22017050852444e120230946c09c8d178242300e10864038360dc720bc7709c4302c220cc9004c281e8541508e084331987610c671b05f070690d04105c7019457048161c808114070dc6d1e08f0c4370ac3d208832242b0986100881120440904803c5c16c2121c040e41d0dc2d1b01503c470645b1b44c0786b050891d86e1081a0a4590ac00,
    5,
    3,
    13,
    7,
    3,
    5,
    0x1048c1747d08062190981a46d1d4670607e0d87b0585c0f44d0e44e1cc300cc4c040381e42f1e8090d4050e02e050342286f150841088319c761887c200451b432054962446b0c40b1b81a0380c260370f83a2446a1e86e1c0351d056190950fc522348512c47258112549700c5407c36038240c46c0a43c0b45e2385010c481c0421b47901c400b88d2442a19091238800d092168771507026065258391a41614c861740e154900c089120141ec271c8190083e0f89411c8a0c87825026024881945d1b40a074250c85f10002158040fc681084f1d05b0dc1b0c8031a48203c2b0d8750e07309c151bc43134550dc63070641206616881008741608b068291cc101a88f0c01821c610a02d144230280719020188121704419c711680103c3b24093014690c0062403d00458200720080d1c04b0140f0645323c1f220310c03f0ec1e0045126022154462045a1e08e0407f0082c1445723c4a08413148491741d1e033248081b8591e84115817230211248705c7a208600481c1702822400,
    3,
    0x18661307c1f87a0f0821545c1ac6214467250500306c0444f0c05210c2321851130442341c03c0d15c1f1ec0c02c951dc0305c5304c260f0682405606c4c1f03a1b4010dc30064171e855124790989a230720208d22c4719c6109c3b0309813004210181c0601f06907432020112344323c762507d11c2d0408f07c5a1688e0bc250b02e21840080371cc1a030351dc3d0f8121d007024891084d21c882044e1e40f020630e48a1bc3f0e08419036184781dc2715c460ac210dc6e0b8381b45e2144b1008c234870dc970745b13c750d0961d8132602b0c0732146b1f41d184060341b1d87f008861f04103c2c1dc0a040711984a0505902834250080108b1889310033120200e48123480154391209211c850c8491ec2f20c8324c701142a174290b01e228481105f0d40e0b40b1607e25822120151d81607c740e87b004901c80905494158772243c1285d2184202c1925c542402401c3107c10100051f80206c6f02457150280a8911543e004641546d04058048450981407065104991146a25800,
    0xd862054870086a1ec8116c5b1dc6326c4d124781647c090571cc4a1d44904c41010170582c10843090101100e1ac7e02c930080c0344011c690b88d1b80705871068700f0231d48b1fc540b022248731fc1910c081b4941c40907c9206c261784626853128860985600c9b18c970d0120804417c2502c6b0b47b08c8c2447d1480417c0f0fc550c03f2242d1d0891a85a2700b1e8840dc650643010c2b2044804416130381883b0f0321d0820c4721e4141341d07c340bc3c0448a1a027078390e05e1849a13c5f0a81a250662242900859030900b477104051444c2209620c7f09488220450f82e1e40d0a8641d083054311140312851160200082a2685c1ac3d21c020e428088471208e21c990983a1b06f1581f1b867104800e87a1d442240110f8680e06112c6d0a4371ec0626c740b80a10c582145d22436130130044e24018038150288f200950683e2343509c1c1302f204011304f2306e16c91060240c47919c1b1504b18c1e0bc6c0546008050038850c4760e03309c211a89810452270750e400,
    3,
    0xbc831106d080970f45302c6a0f89a170510dc5c1283a1784e20020234390481d1d4232040a23c1b1f4072441a10c89220102281122c3723c5521c4b1b0250207d050220a80b0804d23c1309408170760144c0f0050e05d2002c04c7111c360f07426869238490086817c12150351a08a18491268471a459050951207e164431f86e098320402115c9b088060a4700c83319c28224041ec0e08c170b48102c181984115003268841903d158821482614c8d1b41e1088517c2700456050581dc14034660e4751b42b1107319064268800ac771e83017c091c43808c7f0f079080980985f1c02f0949215c8f1243b0ec540f45e1e81c26c500106b13c8711802108521fc0d1281f0d057188440b8450249404c161243c274290e86c05c902249d13c4f018341187c0283f2542a0c0191f4880b02d0182e10c01198990804a04c460ec9c02c310944213486064630e8611606720c0f258961388c2580c1085b0646021c781f05a1ac8b24c7a0e07b03c24254622606f1fc151fc482783e188931e4721d4652308e1a44022400,
    11,
    3,
    17,
    5,
    3,
    7,
    0x84a114082164891387d0f8782547a1fc741a47207c6d24875060440c8551c4531d852134471d436160461cc171386804c0f00c111609f28454278392546f0741a0c087184611949b0b09e14c141201611c411d8561c4510a02a11430234231541d1009223c4f0946c06c10098a01f07916c991c06504c76130121983f0d0951441b09c0c1a4a20fc7f0300302820100802000511c63040591e42f024480bc7b2700601002284091701c07c380f0880843b198a40fc21200571d8972583a0cc0e0407e2082e0c0640600b1ac31154670c08f02c58058070d4150b46604c8e1889a12804158291f4281289d098961304a0fc401b01928071194370085f01c322548d100691bc1e0546b248941448a1a4181644e0288c16c0d24c3c1d09c0d05d0c4431405c1001f1e4240e02525086134771385a25c621b426288331b8910e8980646014c90130012482d1489329445134220783d1047025c4920827070850f8132144d01c4c044830c0420203e18073108350707c0388b0086a1b45b1285e128a30786e08c0a13c50028810a0840643418c4b0e0080f02b2942c0dc00,
    3,
    5,
    0x10c7521c77018a72649f098a310c8d16097204732845a2145d0c84b0942f1c4271e41b14c0a1c0071f46915c06070371b07812c8a118442800f29c17228541b83519026024301085e20034198681881323c74030861e8951b0790d89a1a46c1e4920106b08032130281708c0900b148a00a0642307e27c38138872786305401144982a0091104a25c151f06e274482709311c4e270571085c1e8701881a04c4f0d0a42646a0dc96254211bc561508e28045280a61a823214472688b1941814894190202483f01010154901542c0644312c841a4422241c11c652508809c05044a21485019c08014030c83d0782a21c51070622880d1ec1e13811170240e48f034040f00e03840048a5188190d0551449b01c3b23039010a11fc801e05f0703c21414180250bc521c0360249d0a02d0f46d2501d1141f25c710c0612204c0647b2289c1cc3e03c6620c7f0c42b0d07a09c811d4292749e07433278820e49102c411c0022280c014590c01614c992943a0c8720b853220220706f03067204121bc580f03109c7c1082e1287d2145b0dc830e4491e0890ec6005c850c8760f84d0204627000,
    3
  ]
  | 5 => #[
    11,
    7,
    3,
    0xe09c098960bc8e254a21808821497020850b4742685e1f0372284422c7e0a83623c6812c50058251a8141ac111f8a01506d0302d1782121c1c0ec1914c730487a104542542328846168200101f1a809270052644f0406e0d8290f8801f0470dca30a82717c791a87c2009e0e02b29c62298750bc0208c86064a51004319c512845d25c3e2049f1181722008150a81288c1d0a6104391805b278610b4410b44b0446b1e4891b07f12c9518c561045c2a4121d804130a10b072168011302f1486c0a42208c911bc4c04c63298930e8aa2540c204301e048074830c01b1707b2a094260131c815238031d860038a916c3b198761308718c521c45f090a4130670680e0508d16c820f4992749018c58078a702c5a18c6526c9d2108f0500f07c3c0608b10c4d0bc06204421a0840501e1109a1149205c1a0acac2304e0ec3f148781dc9807c2a1008a1286909c3d0cc571784a2880b1b431174490e46f11870154321ec712649b15c3808c2e060160387708c07124531342821c35298ab244340b82422c660c05914c1d0c4100647d1246a23818280810f40a248641d82c0983a23055288261880d09845148402543305000,
    0x2807a1bc78018ac070ad1d07b158a81485c15c6b0085415c4617034130660684417c3c0882507c0e0cc1c2280c2547611c05200110448d084230a0410a49c1b48e1f079230650e80a1b40117821180380788f1b0a405c6c0d43f1b0712847f298680647d1b48011030210aa01073174850645f0f0450800f0e414220191584a0c0150645a224612889201417028532543e0e06a238952b04f0c81f09c51124121cc9a0d8a60a0400402b210501c4352982c11c3b04c42238270e4691301b260201d4a21ec4e134930e87e1c01d09ca0270480c46d24c2f0444900418150130749f00c891e85b15c8119c0215807294372543221088010631e88a274641f8971388728c5228860234560041e0f8832803a09c570ac032349916c0928490078310045e140a30e0161cc10160060086729c941c48b150282ac361f896064262a8580a02e2486f184391c8040882a02c741d0861d8221ec432744d0881a0ec75050a9038981b808028771802d0844c0ac911005d1449d0f4591349b1fcab058722b09e1b4701a8a72ac6e08c550bc621108c0c0a1188292040d0cc0b174330c83d16c4b1347c1b484140a51e8820ac241844716800,
    3,
    0x504f124a909c9c2989e188ae0a85c05c4d130800207105851278441c0410784b1582c2382d20c2b1ac262ac0f24c8827c081e8061d04328063084301ec9d01c7e200662242412c691244c1f4031fc4e0dca125c13054a32b48c12c6f0949004098194721d07724c812a43c1a49a2a4220ec28298592a46001018158450e0470645e234930c41c1203f0505510c650dc46188a614c6b1f43401c532a81708861290191e825290200e4841101e084291ec952288b1a03e050a72c0212bc332945b1e0272c00e114750c45429c620248929823248091b81420c0d204052606a264012bcaf084502bc2f220352846d070a8208871944907470044161c45f060831786c13c152a0942508605c7623c960a83602002260561d83b2781d2305814c7c25c2a02c1b0e8971507b1ac31228ab2887a0ac3d2a48a024aa2c0a22883720842058072840b080851e448024120bc381bc8f04c820086716c7911c4a178100c00c1f85727c321d07d1c85a074a40402e0e404024921b83a1248e1c4ad038a50e07f094520e4400dc910f878238741386e1ac731ec390c8111dc1a1701f280a01a0991f08d1ac5d05c681a00a23c642b09f0acac2849b1d800,
    5,
    3,
    0x128b21e4af1c0aa1908c240ac258921708d2486518c851944617864084610dc2e0b044060221dc152983a2a80a164201487f1ac831040b1cc10128982b46f0ac721c8430dc2629c5b1e8a02b4a31c47725c07270861488001818058091f08220868220142346e21c271189d1b4531d8661c4880a081270361a4a8004332782b1145e0f4051f41d11890054342442f1184c0cc1a1e43d05c620b8a72306716884080730781b288021605918c3826811268012ac760284d2009e0c887110a91e49f188ae064492145a2243b2000c1544b06c8a2242d1c4471746a2207d170081004e2284f2c0992241f02852290300ac931787126c1720057298961080f0e41201c5602c6c08451014941c87529c970286320c7c060b11748b0e49c0501e2985f288a40e0500144802425290240e8b01ec450c8401b429080371f09518c1925855098781549b2447428c2822c6d164a51f88f0e0ad03c7a2bc311885d0601c28c7e0c8231f835150422b021034912ac031541314c411d0691b83f200791a43914870120541d032028061988e16c4a0280426889014a61740e2b03c1bc2a2402c1800d228a22a4a12746024c9a26c6b0b05c1307b22c161a058150ab2103e02000,
    19,
    3,
    5,
    0xd88d004690808f200b6148a81bc5f0348426c570a85c0143e280582407d1284d01c490dc680340726c162141b0dc3914c0e1949f234461b46f0547b2789321cb5178282486d1dca31283d0ac41230531c45a06c4b03c8b16ca412867154af2783007c3a2386b0dc7e1841c0e8322b4712c89d014600b0010546a15cb109c860cc8e17c14044242b8a2260a10d085154510c41517c231f83f1c41e020131fc781147f06894048830c81d1e04c2647c1a82b1a8ad018562386205c8c11c45204551208918c0a1a8760f821200ac248ab03c261e4102982a10003040542142028cb20609120435104b00743b0881a14863010520e875238992c01215c6e13c181fc92060610284e11c481a0090185903c3301ca607c9c020a90804a02c4700429118771809821c361882e1d8312c0b4068651300c1b4222c0952141f2209b25404180050a08009c70280ae2802f1cca72c4661c4401146416c901a48a2d85003c0b01472134192884f17c6c1c01107c172245d2249e0d408258b3080742bc960ccaa11006010021105e0fc79144371540d29c971e8880f42d1987a098431905b24ca00743807c9a1a0811dc422d4a50880f040340c4872044418c2c044732ac27010250dc3c218820a000,
    3,
    7,
    0x789a0786710cb8014a81f0a61e04f1fc511785206c4e0dc47180460644b2802c21839214090780b228022bc0514c0c0c8a71a82d1cc3a0a46424095090132e08301c9e154b12389914c89288a40906e28c922a42f2bc3c0307b0784a010710a45a1343b1b036090400908c20c6f00c930bc0d1cc1628cad2e82228c45078601b48f0b848234ae2586c1005d080a02e40a1804101c1a2807a2d8232ccb50b0312301d138a21001723458080280ccb31687018c320d84920c631a0292085e0580304c2a05814220341101c06ca5238800282e0680f1e07d1608401c102586228090040151f4b40a89b18875214a30e01225c260e477244af1107f164650188e088591f03f2b4040e0aa2209620879040a12848d094271f872080302981f0386d290192bc420185324c5f0c0200209c240072d8b62dc561a87c090851a8441241b0304d0a8940907318c76104821481809c012e057280430f86906c24078ab1ec210ec7e1403515c91140b71fc610b09d0b83304c55070251b4b9244111cc37254542880627c982bc6a2e0a9044880147409868054b20942b2643e04c8a2b0970080e2cc862806b0bc9f128781f8ac2884c2ac5c170662683d2e4502d8872285b23c1e1d0b02dc81238381d48b2400814800,
    3,
    13,
    0x2dca820ca40c896110870e0641a07918c67198521142c2e43a020260b44b044442f41b108232b4200081a26c0a0c02117091184b4108920e8b322c7308c6d26490248621b05529075244142785e1b46f274512e486088351c08e10c4e138420e4162dc460ac702787b0801d1985915815008120f0491e4280a89f1fc332902e2382f0648824c291e4172d830160b821cb12886b0e8810b09805c660d03217c4717478194312104a1bc502dc40034372b45c174990fc041f839280a021cb00685f150761f0bb208051fcb20447111058238ac048b512cb60801c0ec2b1e02a1080b2cc6e110801b8a61d05408860294941486c0387f0888f13884060071e08308cad2c48d2649a2907e240851304f2ec131f00d2400f028272283d1686a1a43f22c252b49d1e8111080c054061705d1c80318c5a224b90d04c174531b89e030970ec190a0aa00c3807c63070ae20c3c2d4821205b240a713c02220932ac100d49510034168222083b1482d078a9064432301e0d04d0f4241c40e0fc570ac692f456270361503e1506520c012f4a11c4090e08927c6114c7a1a0082c0a5258450548a1c0af0b8740081f1447c2589c154182248c080b7268681e8772e8a3108482048b0cc411547d26cab27cbc284721f0ba27c9b158a216000,
    3,
    0xc6c03cba0e066280a80a4a51dc9b2e8991fc4f0cc5c1545a2a8570c849184412483829c0f2382925c53008320745f0846d27c422948c1b8a32a0151c03f0d4070e8560808a064301c408170612d0702587d0980c28c6900c95138831d8010183a120161f88e0204507054014200d0762f026114b921c5b0c82c248b4144b229c1d11ca42d82b0e0432ec811542d00c1a02893084a90242e2f873190822346029c5e2e0591b89c220851ec1419863258b5220a61c00a08c6e0889a18c8428c020c09e008b31dc17260091f4250247e10c28274be0cc870b471058941842728cbc1ac3b270230bc1f168042c4682bc4a148b816422258911983902c650d8aa18cac1d0580bc472e88f01c6f03c4e2f8ad06855264900ac800c0a01343305806108750e48b2c00d2684d094a22f49f0a8370a4ab0fc4814c7c1606a2480b1f419118b121c98034032707222c7b0a8bb2d41b10c8d1aca1084921387a1682a1b84c0b8970c8502f8130bc3c1e0b62dcae278891ac96268312103e2c4642087906c86018740d0101a01c2681116c241403501c521284b0445103478148672c86b1282f004af1cc5d0441e230051187f1d0b01ac442e49d00877238342c80e178401e8a71a8360f0bd25c3d278212846224c4601c121641817888044b70e400,
    5,
    3,
    0x2649d220a3224bc2c4ab27c8713ca61d49a2749922c661a04216474214300846e1e438030642344b0ec2a1b01a2ec7015c7c23c6f18c5708c2f04852008910ec542a43e0f4761b820108272d89020894150c00f05b03014210190ec3d1381706c7d1d81e224aa1f4ae2340f1e02b00c2615484284a91a0b223c8c0e0481c8340c8b3190151d0290782c0f4b1260b910c3701cb82381603c241dc9323c60178a1218101705d1b4a2078ba00c6c2d001020852583527c8608cbd0d07e23c4c1e42d0e83f108b70a04d2040e0648e174502581f0e83c0f4712203b19c7f28c2129c180dc250b8680747a0e82309431294bb0bc6214041008953089c1148d1845903053214092389f1f0822484a0b4550b46b254750680c18c1c1f04f2e4361a45e19c132d0440b8792587b1644e0f4581fc5c274062683a0b85a12005300c11ec9723c980c48024cb40dc0a1b089038220f8830c4111e47304caf004922806a2e463200402c40b234490f85f3080d00ca430847024022ec430c47201065120041201d16451164b500ca70ac2818cb6284072888120cbe1186d244bf0d0561141b14c7820c672e88a0f408270b0290322dc461ac880408f210a80a02e304a0008452ac9e1c0a5028ad0e096120ac1fc7729c8b02c332fc392e069078032b412068611f89b1dc00,
    17,
    3,
    5,
    0x17c7b08c5302ca703cb92149c170a2074b20c0522e84c07c822b063258480283b014210ec3d07c231dc1f018012e4080844e1489908c461788c030131b02d0d06418090188c02486528c8a2d0ad1709d2fc0d238c405c1a0cc9f294931d47a1e48101ca9120550508d2a071090bc2e45e2383200c73084171a038064921f836064b500c2e22c4b1e46226c1d1642b2d84d170061448e21497048960ecac044a0180b12084f0ec0e2cc7613c1e304a329470250831583121cc22942208c3e16c60318571100c314660d41103824064741642a2244a2d4163043a01c1b1501900451280882cc0b090282105c210aa1301c0147d14c6e11804314201a81508c27290430cc6b0f42c260ba2b4802280f240612104027c9a2186a2d045024bb0a084110720ec6d2a8ab020101ec562d4690f4a10e0791e0980ac770205a15489214b82bc9502c6c0649b25c03204861486f2c8502e0341e87c08c6826c0902cb7090c1158ae1e0261cc5f1c494240bf140250d8a61283c0e85b2c8a41a4b61d8b303012208b41d4af10454264c528449038421082f2a041208591c08b078b02141417c9e124021cc0a1b43721cc31407e1cc44168850a0912a4181b03f3188725c05034a52fc3905875218bd1f478260be2685d1d467124070288f2cc35080291c447218300d4581bc331d8a81947f13800,
    3,
    0x2386f2488b144b11fc85304730d85f2a0810c87705c692f0561a42d13048264421383422c2c308332701830826050122d45a0d89e2dc790b42f114580307402c010683a0781c29437270a62501514c870803f1984c21ca20b00c0c41b1b0541285513446264592741d2640a2346a0e01f0d8282703d150621b84720c97208c5094aa0348e22cc21f07f2284d1d0501c4a0058880f46311493048640ecb70c8ab174bb1a4bd21cbe20c162b0a52e896138820b0ad0c8c31b81923845298362b8940847b168c01d449010c1180800b05e258440f82429072310b614c752a4bf0980627483090b22d891228b029c5b02ca32703c1e87c1689210c2b08c650cc2313076264bc21c3b1d43017ca70b0712b08909c8603ca813c990cc380d441060351dc5205c8404c5c2780204ca415c60288ba14068154c61f49c2f49b1880e164202584a1446d1e87001c9f194032f4a9208100ec0f0e0c42346b0808d01c5116ca1084571ec2e2dc1e0ecb514c6e2804e10c130d87e1003e0a45d250391147a28c612c4212f022144b9240af0a84f2d84b2e4071107826c2a2f4671389a0748f1908c0e4c703c04100082bcb805040140b330c980f05305c952249014c1a08032204ae068092201425c112b47d29c3110005260251a4291840b1ecb4180432d06c1ec661948a180ac034271041729c0d1249d07c00,
    13,
    3,
    11
  ]
  | 6 => #[
    0x284a511498024c61a474248a8054540f4882b08e21473080700cc5528868228430c43e1503c07c1d1b83a3101a29c4b0ac721188f12c2e17897068941788a0d4180b83122851320b018c250d06b298282885e0640a2d8a2084bd260ad2842c1fc46264043284a134292145c06c9327c63144782f450300571a49a0cc452d87d2386a2cc1419cc41d88925847058a7084530fcba0bc381bc9906c90048652ac092981e32cb8028112d41c038172e0262a027280aa128c2240871c0bc2e86e0a044010300fc6d308cb16c96084161087b020c51641227cc910807144022ccab290b2084391e8841b84e3082104cc7274b730c2a328a93085d0f434248b50807f034b4024ca158b920c1f2249e23c8c0502f31c101483d314af128823200d1d47e24049078c11c0be0b09c1286030c2b0d4a31906c1d47c0f04c208bf2c435104080e48b0ec231288d294b32f0422a0520c4372b403244361e4202ac0c20cc32a40b17c9d0b024190322e01922cac1b40f08476050802686f2304f0a8911a00524479328b12dc67018922983f0f464034a11d4c02885b034a6064062f85a07813310ae0500e19c853005912c5f0602d2d84d1c448200b61987a02c222448101c3b104150fc410645806ca42081b2e4331cc771dc4019cc80d4a008c8316861320862a49b0207133069024660e0bb1a89520c9f1fc751506225c56220012a000,
    3,
    7,
    5,
    3,
    0xaca202cc006ccd19c9c0fc9f150ba060af0889a2e468208402b87f2703f2688c2c03b2942c2dc27114240f8050848313c9d3449115c80270111c8a92e4931bc1410864284c42b435044a61e88d0402e250a82c4772b0660b88e0b418304531289806c17250360701a18cb312c5f30c790188826c2814c0b0c0b20ec3c0d03a0a41b33475120ae32051098d00a4c60f8950b01605c321c0692582512c81248722b0592d08a16492048c8230cc248c908c52054851ecaa00c1905c5b2b8032a0ca17cb52cc430c09e314542706d274c50b01d1147c1bc7a15cb0194222e4200f4b7108822804b07010174991e8152e4260d40f038ac1cc4c264c3144a33183d24446114081d0230f85d290311cc1f32c4f2b409118742ec902e0601805a17ccb2d8b91fc2d0c42b018bf24c732988f148340f0c71b0a7020c21b0472dc3818ccf324b60801c2987b2100a308761d0651f0330c4ab2986c2106a25002198c132861280a020048164300747d340130c08928c9b09cad080390b057164450e81231c0d290bd10878130862144e308a12a48b0c44122094150372b03e31c441447e254b809cb421c562a00717c4d1082931c2a15497278842180e02cbc2dc703380116c2128071018670ec04230a5320492780c234963346f3280618858198b11241e0b8a41ec421442f2b8872046213c502c84a198550406e2006b1dc5e064ce29cbe2805c178630f0bb22800,
    0x33c78160b2298931a8a12186e2b8851a4710386a21c40140140105d238340202d02c322d03c2c01f268161b810040552203f200cf0bc6301c9731c302f89131c3816c0e1c05315817244ca0ac2207c66014583445c0e81107c592204b204412bc2018894200bf1a08917ca2304ac178af198b83208e0842e2980b27c0203457344b6180aa2549221c902b03518c070b8490988f0500f148872fc701e07a2fc4a1e42b24c8c2489d0ac8415824194810b086134822385005cc61546908c481041b0c476030040e46b1944624005188cd2f8b11042631c513041e2341521c090787c228313103d11454080640e8d11306c2a4880e42a048a41d0a00c88b1f02923c2f10c9c0b8be118360484501c13220a32240820c6d1b0950cccc2782c01856050ae288c90c0282e8231c4a621039230b713c833381828c9e288b322c0d0644d038622dc7e0a46722ca9134b50c0a72b874344c02ac1c13cd0120b40f0c507c610109b3283b088981d87d2cc9f198992fc0a2983e02c1d0bcb9348440447b33480060ba26496188a5108bb12cad1640c16052034770604c05c751f8251505a268061886f26c272a42107c4f3281a05443080ab124c32845b05c030803311ccb0f09a1c4730d4c1164791b0b029c4e2ac3a074120c88a1b45f168c7124c414c8d1080102468250ce2a4602945e26ca831c420c047144722601908cbc154650e8bd0607f0ecc80d837298c203800,
    3,
    5,
    7,
    3,
    0x1dcb51b0ab074b71a4711d8842388b0b0a412c6423c812543e0b85413c6120852168511d84d14c400e02e1c434158031045915c3b0400d35409348d222846064861684e338370203612028324be2487f0bc8a2540804c820581b1684322c1017447224cf22c2f0c4cd32cba1dc7e14cb01685f2e4890b4581b0761d4a71f88e010492dc261cc0f2d0921f00b25824114c53344425085290290f8930f42a260cc0b4502b47c2bc35020141e49d1907d1607b130061b8042104230c691b4d12c4632acca230bb020271ec0124cc32146e2506a09c0a330bf2c0c007053134561c81c2603820c721743105c8f1f85d26467310a11a495048a330caa2045a028020b89627830088190407918c911842b228052848c1843f018a52d4702404f26ccb350391241e220222481f2cca81dc9b090a22dcc1024c80687a3200e35873120bd3405e0245725c2c05c15350161a4201bc9419cb922c9f2809905caf070770c05c3486f07c782147435023254832fc171d8d63103c0b0252c090074660ac4a1249c35087248a02e4323505507411348d32b0071d49a174a616068098410fcae2d4970cc2109c1811c5b12c120acad2acac1c4c21503d27cb12306b1582d038d012c6c0b89e340b405cc70c0c61c81a060332107519013270ce14045100b2138b620c0c1b8c42f0881b84c1bcb806865178d41c0800188d1a8622a0d5080bc104482b83a2086d06898120c903ca9068b30704b3541d0a46005c00,
    0x1ccb224a40649825cc8180d21cccc128b128c692003c2905c198782d05b0e8902740f2901d07801144070101413c1f2b07e06c0c0704f258d405c600f08611c170c4702ac2a2bcc40d80a2c026340b317464040970703f2886802092108c3118a02a01b2685910884024d00e40224cb91182d1ac2519c4e0e041070962bcc71d4501781e148c6270a9020d622c5a224bf214a61a4730bc120b85e220bc1786f308b403c2e318801c88724437288562103a22c9a29c4d310c5360580fca80a81a0dc131403508c7611c420b0450ec3d15472304ba16c4c220af320471d84a1509f184a22446111439324ca2b80d0d46e1009b1fc8f1dcbd2680b0843418804008b22ec88034290bccd1680929c9e06095330d513cc10341c160c22048926c3e1f80e1e016134a51082c20c511484b1e05534c8a358181446310822168bb2d48e0640603c382c8b8110be260cf1a0b52606b02c8127c7c050621cc3b0c45d098152207d2ec851d8d114053290ad11c83068771803233023314300146d02cc007c312446a04c9301c990ac8c2885f2949d108272b46519c8b1b4a32407b2b0030b410318661f0941807a14833208521a84035874248ce28c2815836180751a4b72c811080ab020d7214b02e48222843130a70a0481909c04091110b625cc91a44415c2f140213407f2d0aa15854118ac2a41916849140a11e46c1b408048ae0d405090671d4791507124c462a4d31e857080242442b0888d17c2007800,
    3,
    19,
    0x290d80d0cd0ccd11a8c713cae1d8d52acb71d0bd3402436c66154921f4761f08825cb412c382a43a1c8301f4201ac14168c42ecc62f00413c16304cb2b8d027c0603c812d43f208781e8970cc4f11439218a534c030fc2e25ca922c40100741481d2dc4e2ec3c26c9e1dc930843700c901402f30cc3004911801a0889408c591906f16caa2d4641540931c0823813020be1f44b0f80f200b61fc98090712048b1b0da168231dcac35c85200a42bc0c320700dc2113c481f04d31872124611548f300272f4d702452084a7258ca0c01b29c2630ca6238cf1e00b0680e2bc9a13c5a184420c4511e875078a11cc3d174af1241123836150c91f487358010e81028c462588205c803484525c630e4b131015190cc1f05e02ca809c6a3688a26c2b0f8ba1bc570205031c9934c6c23c1f1246e1502d0c4b0258c02bc7f2e02829c9b0d0b32682c0c00731c1e1e0c1278182fc581f4ab34033014962b0a02ec2514cce144490486b144653007e0584a258050309f2c84726c6d194b21f0c212cbc3541c358951a0d635cb9298d4134022345b01455334430b0d9050d225c54270561f8ad21084274440e84c2fc3200c7923cc5300a22300a33c8e1e47b11c3b2a8313607d330bb1fc173440d054bf34068190192fc3e2c8c80787c2082a2c07a1083536c5d0686203c8c2588d174d33442929c60214530245f0fc122b841338863489c24c9d1fc89090672a869238830045c2c8b80b83405022110b513c77068a31f07329000,
    3,
    0x1f8c2334b72a0d82ac8d3709b0d08720c752904f07c89348a91146933c65090551504d1544214c3c1f02c128251dc58154c9090960a4d3310600305b0549f058110743a19c121a46a1c43517cdc1bc6d3007605c23010a62548235491164521f0b10486b0e42401c64130500046c0d4b920407144cd148a32dc092dc632eca72f4db1c4b21505c0686f0e834088bd1bc4c2785111c162bc373409930821214720c48e0e87c36003350932d05f184ca2f00b15074074bc20c1f0b4d214438018b410cce090202689011006154c707cc30e87a22c711d4311e0c60a4d62a42e0b0da0ac611ec84094951a4d11c0980eca02e04523056118cc1f03f3602a060a507c28348a42f0181082d2a4883705d14479234d01e83b374942281035473250080f44609022314192a4d41cc5e0848b0085a3204e074b00c402214af008270506e0e4c02c459204492e0b83648c1c4773245305813208331d4bb1d8aa178ac2a40505429250be05480218a10c8d906c97360a20089c33c2b164ab200b6254470c04b0c0482087f2749d1f85734c170046614cd7058c42607b1586717cb32b8ba10070374141f0cf1dcc5340bf31c3e2c40f25c262dc0e350300d8a80548a250ae22839234440e8432680c1501c300812fc042b01b3649a0541a110d523c3d3487e11c151a47d1c01d314403009e1c0c103068008b51843636c861e02f14c0d1a883274ad0944a3206231c1e2348f1d0781704100c321b8c80bc85230cb184923140a0e4540c0012ac00,
    5,
    3,
    0x1bc7007cab314b90e4c122c9d008ac1488607c3e2086a224272583317c37298572701d2283003c182502234c1502c8208c0d358b4208381aca5288051880c16c890405c09801308da22c8e0e8a20ccad1f0561ec0e238d80ec0a290c91bc8530c612f88f034041103c3346c114b211c623681a2b4cc35c35120200440f1e8a60c8493601b338a12246e2eca42a0390041c14c8c13cb6130972bc48048c3230253003b178472a84c1e04e1684b0c4161707c2a8c71f845044741f47609c3f03c7d10cbb2007712829368df014bc1b84a32c503647a2dc2b2bc06298cf2c8bf2c03d2a84631c5915413330580a8a00c4af0b42a2f89e318c0134b02087b2f8aa340512906402cd4328b71ac671c4ae198963186b1a4c5208c61005d250210981e1349803403264920c0122a4311303a248522dcbd2c807288ce0b05b1a899054810f86320c421848329078294a91f8c8120d317c661a8db10c9a26891030d51ecd1324cd0a4d0378432f0b12f4b32b434068262c0a30f08b20c8d1906024cd71442f3347f2589020c9c3645f2e4752bc71008de1108823844264142005a144400a893250722e47335836008232588a1a8530f45e11c9f098a7334090988712cb82ac2d364b5280a834cca06c65118cb2c895258dc344322e86f110240609b29068188d229c10204691c041214be02cd92fcdd2f4801e40b150c21c82c2fc791804f1fc281d82e2ac020f41f0d0d6118c43605529c7e08c940806d12c172c4111fcba33408258541ec191e44d0408411000,
    11,
    3,
    5,
    0x270ad21cd1170c334cd91e8d7214950dc852c8780a4802dc6c0c4611cc592c4501dc540984c28c1d16c0400c010f0dc2384b2e0331a0b02f4e01109d090ac0b0cd0f4320280628c8d0b89e22c9305c2e0f84a2a01a238cb0dcca168b621c1900c3f2dc071ccc4090c80e4cf2182318477250672f49c098de0d00d20420090e12b424104bc360281b4db37839208a325813004cc06c340dc8c2d06030cbd110b905ce321c353341c1e0620a092320c212c63098700ec0c18c442d8b107c512681b2d8d22f8410e414230dd074c12f47d2ac111b871234302c898324881607b2e43604053038400c4b20e0312400a14458258d8390d416cc615c83224af338872fc211f09a0d82f0e44f1ac3b2f8371387c20c8a2ac222142d150bb18c031e80f0c4091b02718005364a61d81e1a8ba2505b094df270ce2a8c52c45a1501f0844d130751e09b13c0b134da258e21e0ae390181fca9340a52144721c4518c7e0847a1487320425134b80f8901344e08cc01d82a368b32e4a82d0c71d84637c481ec57090910d4be144722743e38c3a0cc5609ca21ccd01146e004a7380a11c8b71a8550806a254d3294382602c228a434c151345c108262747f1c816160990f85214c961f4292fcab2c874018423406b0e86815494190971b4bf1a85f37810184822a4d5020891d03c1905e0fc6d2fc692483d378840a8792342b0b45d31c6f0dc8f298493708e16402158082dc17378120589f348d60fc66358aa020651e0c9388642f0430b8b52e40e00c7636cb4354863548132c8b29ca030800,
    3,
    0xb4ca28caf24cd3010d20c8bf058a22749a3643b0a48b1bc313785723035104381a42e228302d0082d00a158022549d1b0b03544338c450b4b816c3618888294780106c22cad30c061a88e24439164a42eca61d4c327cd4248e21902b288610245a2583e0e8cc11051324960e824078de2d41a0948a0f021110142404637c761d8dc1ec3d298c1028831b4bc028950f866140810f49b1447c2389c280712649f14891104cf1e4bd2d8b716412360402782a09cd71d48224c2d0a86e394931d0131347a35416164252986322c7401cb52bcda38c6b064872e8e51704c2ec7217c44388b62743c22c983609212c4f248b435c490b450288d02e07e1e4c20ec640d028284073801c3085e194ac0345f1b0341b4223304d08c0e018b9048260d4013604a304c8154770509003cab2005d1084733097180d13402c19c68300420341f2e0841c460350b32c03733c291d080130172d8c02645b2387f080522d43f034a0018b1154791ac591f4700ec53114d81c08d1c0c6134aa2b43a124ae344690c0c7374c9034a1190d515ca8044621a06d08c560400c32c2013c190348930cc4230d91e0e322010368cd03cc516c861201d250411b0942fc2318c58068cb0c00f07c152a832100a535404364be1080313873254dd0e8e0180b2208d60ec1e31c6a08c0d0b8481cc4b0501100c8f240bb2d8990ec0925c7d0904e134a9318542fc852e8e42d8183845c1c8db310ba01c1b1186534c7b2382707c2f2f87509c550308c3649e1c0332a4df33c672b0ce2086f0400b060a7254e119805064a323c00,
    0x320ad1d0a811078180d9124910f4b90187a2d45e0e4680a8450944c09c250483229c403582e260232080d25c09204b832c5430c1d298c0294a20cc392b4a501c7c1dce10e02629cbc064802989c39cd5040a323476094111c004340b10d0270748a30c49308c20bc182903c26cb40947416c83070410708d2e01c070281bc51130351089f2209e1308924c2c378560f0da2e8d1280d6054dc1e01031c591346e16c220347d0405b34ca7390661a007138b711830018c32c80133cb51149a1d06a270b6028c4174e50903d0944f1b00225c531f858190de2ec153689501c851a8b30248f17c2b21088208843008b33820020342902f15c17248430a09331c1f29c8e31c990f0cf2a8bd0704401c2423865174190cc9b0a4e21cc751283e00ccb204810b09735c48378c11c0c50686407463098af0e0c7214373509420082264e32ec0311c52250c91187937c162b03f010ab2ecaa04c9028cd32e0b02603a360ac15c55134bf298770a4df330312941b394b2118471fc5c300a91c057024a01284e3946f284611f8050fc981282112c1e190c63885a1947e1dc0b0244a2ec0c1b8061c4721240a264db18869318dd0d06738c710900f38cc8328422843319ca4330ba1a8130cc1a154ce1e408240cc070e62106d0c4873604b244963707b0686b0c4141c4360e0cd30ca1168ae0500e294d730c6c0d8732b84d1d85f340a6234700142902c503245d1a0d234446088d035c7f38c38128d813892184ca2c82a0a086210e002c3b098d4150121f062238bb1ac6004c2d21ce4308be0848c2689d34400,
    3,
    0x209e170991d8de034a90f05916c940d05429c7e2188d2b04a11c80154441e43907c2f27831350160300a28808170060a8c038c1d20cbb25407364752347229c972540927ccb070ca0649311484204ab164a30e48725cdd3949f1044f3182915cbe268c92701b334b52bc81178cf2f8132d02c1d8a6184330cc7c3708a1fcd32804e1606339c502502e21c7b0f0df1d0d20609c2a0473383704cc7088401b055204853a03c344e02d8193683b3246e14867328b42687a2bce30ccb90a04d20890224ba228b3008221bc0b1cce42ac5b1884b1600d21c7d12c230146b0f0361748f180270b4e830825168e6234050c8e2158781c8321b42027cd513cd72e4960c0b213474040a43905831c680bca01943e2f00f0ccd000c8c180d1028d936c1702c5618c1c1cc263903d154182d05e2c09834ca52b82104cda150db1d07005846350ac25c3a194660088e19c48290a70f8790e44c390d4380622e8cd24cad24892184d81b89a0806f18c82264b1214b7360c81e45d2b0601fcaf0f4c113842338491b852304dc090bd21c10114a839c4333464370c232838348831c46919cbc190010b0302f0ae00c9109c141885c37cb82d0d63201f298bf274e11f06c19095188351a445318c621c280442d05c032fc530c0ce2048832cc502c770f4b62f86d074613947f104122e09d1b4c42500e210650d886250aa2587334cb02f49b1dccc1585127c2a0ec0c104020a83f148c30045732c042e4e50086a0a0a12e85f32c15388761d81a14c111005a264240201e2e83402c2b2b0e739889208a223871234412708b2f800,
    7,
    3,
    11,
    5
  ]
  | 7 => #[
    3,
    0xa0e827cea094e73a8d3098c11cc7f08c8f0e4ac2709f2ec5b16c8d1906700c563680332c3904021180081984d3b47b0bc0c0b4c333caa3b08b37ce301ca8334520102a1645d1a0c2374221b86f1ec6b2fcae0b011288df2b4251048003454360b92e8a406024148bf0b48217438008dd0f004060d01888704c0e2b0531441a19c73280172405f3a41f3784706c423182305c4e1f4ce09020164a20d44622872018131542b2a40f04c652846a3307038c271c0162a4740d0e63bc3c2ec63190af158790109e034c4310a10e009248e413c3f2d0c73743719cca2c86e30cb525094398da358a3078581dc4c3a0ad014e0328d438c71060dc0549c27cb8288d7170311689b2c840018440cc3e05c952a4e92fc7e2c8cb398302c8db334eb108962b8b225c2c09814308a5320be1b4b007c1b204290443b27c432f033354d5094190e493348890e8cc2dc85028841d40b33c321ccd63543a2748a370122ac1e038c8330620586c2c0550bc49038ed27c81248451a498228e537076268ec2d0b1090a92f815194ee3b4c0070972f886044cf0a4051d4780a0351b866260020f0283841001cd123c0a27841150cd1887c2c47d26c900b8a0058c6198180707a3a85c134883609d278bb2605e060ba0f0483042e084262b0b71005720c600b43d018d22a4c922cb63ac5903092330bc12851218362708e3542d18cbd2284f2ac1d1a8b40201c03c0d0408c174ab2bce22b4013146813c2f34cc531c6d0ace12f406340d8168691f8a72f4a60ac9914483258500c0b328075194611409a1a8070645a21864018340244b1ac4a10cd9084de298773809136400,
    13,
    3,
    5,
    0xd8ce07886090db3c8d73c4963847f2c82a0fc452a0241482f17423040281581f02c172a0141e00f3a80d080051ac1a098be0a4b11d058330b43c8c3100012988f17c200b0393344c2c4901786d2b0e7118d914c99034df3844d144ed0f88d1189135cca2d87d3b47625cbb11c250ccf0340a922073380b22501b034dc3bccf0886415887268d2168dd2088b0ec4b3b8720c04302c7404027104100081e2e82b040e9010332b03c11ca006c08020de16451280ea350ba21cb91f4811005d0386719ce6238301fc0205cc23b89e304d409c711109d120601d83b04856108b63c8e1194da0f048238f1140471382d10c2605012110ac180773b87a0d06e13c942086c2f4621d819270d6200950208c358ab1f0700e84035c66304ef2d0d51985f1649810ca40e49a1b05928c9212c0a31ccc2c868208c0060c92507915cee1684f3bcbd2a8e00c838130e3230830e0ad1f41c23055174a50d8a82000b088bc26c410643a288342ecbf05cd81ac781846919c9f3406a2986528c0c3805a1747b38cd118cd008c162e050100493648808013198842344a210e5360b01e0090b4cd0908220021388e22845c2e81d3183733c850106f2c406030c135cb73b4c82cc5b314c521cb51e4c41b8971b8632b4f2330a7230571b81106052398cb0b0a21382c33c3d3c4c7330aa1e0422f43610c892801822c291e4930f4ec3548a134a1050533289c3384e334070243e094e4230443b880218af384752102e1f0e82dcd33487e2cc5e03ca63346b1a0350a43220c3132c221cc7c328b318846088a3244543683f060042ac030a0b8088152d89b1c8eb0286105cae2f48e070c62180e01000,
    3,
    0x1a08419cee3b0e237492324bb14c8e0a45830cf207cb538090290a707c5c26483070770440c2f8592301225c0d270d31a4d73c43919c9e004e60a8a50dc7c0a4a802089148912acb21d0c428c4e298621a4ab2b440218962f0982c82013c6d14cb026c85024801043f334b90fcb82d81f348bc09c1c1286e220c20f07225c090846c168f1284be0b0aa3742c3d06023ca10442724cca3842f02003248733009d300cb1cce915c352743127c37194ad29028130da0a07a1882d31c61370dd04cc833ca9174ce378b70ac4d038c307c471cc2411cdf02cd910014168681cc341bc151b44937c07340262c0013c8d52fcc01b4e40f05a0986b14442110de0844b0e08f024413443d068f41d45e038b63b4e10f87f3bc4c0e851114b1130d40682b2500f0e878388a313c191f45f1a01d14499248060f06a138172d4d20ec1101c5523cdc39421190322503334ce83102a0d0812d40e3803601cb30901825408170ba14879264cd24ccc24c29048db0d88c1503e0c09b380e3218e01a45d01076030042c016268f32a850364e51dcae1384f18066040ef1004823c2e3383b3748a22c8d05844098a62581a2a4cf0c4c708caf06802080bf340b438c3c120eb2e8450e4ea1cc4a1bc2516497344c62445637cc929063050931383a05c1e36c3826c133502235c05094640407b2345b2fca2120881c86528cd8158e7130f00dc87310d017cac2d4530907136ca41007026095298d13c069008a0084303b07d1241b064941287e264432b8bd31c461380a208ec14474070751d423230c51049c1708b1e8672f0570cc8630410038ed2900b1849f2cc9a11c820506f2bcd61285402852244c13b400,
    17,
    3,
    7,
    0x1a0ad334ce17cea28cc40b49e1d8bc388ac044592c09325c9c130660dc60368710f8511c0493883f3cc27078123c00d2e89f2504b188683944c0b85e100020f40e19845064b6354df268ba1e8e01088b028d4190880281e308c6294c7324ec1f87824c3629484018523b8802b09d0942e0c491294431dc0a0d8551ec9a2380627c113d0f533cd1350c0248b92b8973145f0147712c030fca0030733a8d72e417154ef2700b1e81d1808d230db1f86b1f02334892294e20c4e1088e70ac2d1d8302d48f20810054653640822ccf1643c0042b2d08c2c8321bc70108722ecb73a0b12e0942d41921cee2fc34180f100469144e6074a5354b8028bb2cc7f1e81b20cf235c5030c633d4950cc98288ab28ca32d81f00c3e0942f1487624c872a4c8044e30ec572b41301c2c0c099208a418cf31d46a3542a324dc200823d8e52b04f3ac382d07d208eb1b8d5174751684200c143dcd21a01823cb3394e93206e2dca6214da0c4ae0c41a190c3314b529029140392145c3c0a23b4a8120041446f3b8f4340b2268561e8b4318c21a0370f046090222cc5328090184c51502437cca17c48158673e4cd0744a1c825240543785a01481360d92b444038f7354c11c40930c20198b03ac210d4a7064a910847094aa0e8cb1c04115001298cc2d8153887c1944d0587b388be354d007c4e0d81c2086c30c8528c3a0a4f830c3d254d8230351ccf0150de130072147433cd6164640848e024bf3945d19c052d4622108a09c9b2d8d31a8e413c26288ed158bd1007924c162cc892ac7e2b8330c00f2306136c8305ce8108f619cdd08c31390af1bc0c0b83b2e44004ca100c96390581505b1cc7a00cc9314282e86d0948612c00,
    3,
    0xf0c40f8fa3b4e52dcc92a8c0028ab1409b0f48d07c773d44d2b0411a82d038211882c0a06626c1b104191401c1b47d1a4ec18c360fca82445a1001515c9c0e83328805264be200433606c218d92388e2307509028308453c0c3188550a80c284290786025898034030609417ce0228b3300e8124b4274110181f0d4ba26c2e3b410270e33b4743b422038c8284aa350cf3dc1413ccd074f831c371205c008c12609338c9921cca154923906d004a507c2f0742321c082d057314dd198181f8ef0a4de024121282b3404238cf52d43d18cf33486b1b8d0168393c888150d7290b80f8f723848394a72403e270e43306426469114f90447a3e4022ac072b462248272f0ce1bc802a48c2acb53c4782504727c820dcdf3643204cd8054a60d8440e0061047011c35054bd31cd33c456360af018242547c39c71218a3328131940a328dc1ac5f3484b310db1e87609c4c2c0f13047f0b48708c203703b0200104883100632ccac128e13545815c25374262340e05c462045e1986e024c5154313341a324bb174a20d016064d42600f028842349e198511203f1fc6f1003a2048b1b01e378681384914ccc208ad06090200b0050e21bc501c82a1b05926c343ec173d40b310da084c63705b2e8c21f8a139c9a2848f3507e2c09635c8115c1d0ec893b4f20c4f63484a2fc9111c950e80d1d04f1c0b9144d13640904c85294e90c4b71fcb226c4e330b63a45d164ee26cbf224971ccb1060ea130bc3e0d63ac541f040210d23c061194e60d4a4310d5328520b06501c9f0c4a93746a29c861dcae204cb00ced240731940429830278a02588a3483c2d0720e0e70ec382c0f015c7b1c879090f42c86731cc7294eb3749d0a45339800,
    5,
    3,
    0x130e111ce02dcec1fcee300dc0b87a2b8b823c9b120911b86009075180881d0ae108570204d2600a2904237c1029c49208f1388560dc6d178270d465004c63ac5f3f04f3e82a02469138e7268a504479344df08cf33ec9f2785e2a4a01101d274d92102b2cc530c43d270242d477398800880213c6212098374b339cad148613f841234e5320d4388f4194a11a46c290452182036828314c938c3a170d822c71234e637cc42909212cfb0a04c33c031f09a2cc6f3c41e060052642c1d4860b8f50a068394763b84a0241f24c97150cc014630681718c7b35835354e40dc6a294852bc46290ba1704e374ac080be3440e10cf91f46e270993842d058f6268f00cc1125ccb0d031234ca1b436140290e440194591b08f0589e1a44b168780e8cd02cf7134373bca81a419210c03141402c091487d194b629c1a2785c1b408118393c004070552f8fc220a301cfa39452260182ec1c39ca93dc2f0307f2eca73483c2bc3f06c901685b178bc09c94228ab048d336406318011bc8121cb00f8953683b0d0542f02100c15364482c42224c0d0f40b3c8932cce83b4742e0ed1dc44290c234c43034a213cc13f4c8128b41588e2c0e9024de2c8f8240673487301866138fd070641b0301d43e230382e8af3808316cf2384721687e17832030ce2e858160163f41226cef2e8ea038bd200d62988219cc7120a622423108a4160500d45d1fc0f0d87c2148b3e8b70b896038db1b82e2989d36c6b3b051310330c0bf1905a274b1320e22a80c1acd2210d02c8253aceb094da230b533cdd2d8d13dcaa37084130703b4e30508730cbb0688a37c9c1ac470b0d7148132d08d10c1b124892e4b92d4cf3d4343c08c3f8c3324262080709cd503cc5220b211400,
    7,
    3,
    5,
    11,
    3,
    0xac59144e6088c72ecc30e8d4254581ec540d448304903b883200631b055244330782424c450bc172b41a03c4c0fca923cfa27861374ef1c40420c150447b23885308863b4d7168b030cd106ca225ccd37818114201fc5a1a8342588a3946b0b0701584e380083d0a4088eb1386d0349a1688e1b847108520f10319c572682215092148a33389f324c1230c5040ad3b0790ec7f20809004b70d8ce2dcb43805d2540e3cce734c010f05136cdb39cea3d46712c353e4d509841340912847d108ba368fc01c3019843388e2290b30d01e234f63ac9e244f73702f2bc5f1fd002502a348bc058692bcb5090440f85b2e828398390ac811601c19cdf2cc0529094274880c08c3a8732cc0b10c501b00a0bc2130c2601c37278fe0e0a63b4c41809c00c2b200660bc9334ce0090da28884334f12f4e919899244601604d3d8f8174071d0623fc3e31cfb35c2e244d30fcf43ecd22bc0d3843c40cee3849b1c0e32dcd03d8a01b4c036076404c8384ab0cccc164ec284192d8561242d0e098274023ac322408d3186a1d01136cbe2fce41cc710d4a73ac461d0b837053188f3208652b89d3f41040ced310b61e8d934ce120c1b294e8088250107e008960d478138ac2703d21c3f1c42909cbb130751106e17c4037c0c3c8d8310c91f0aa32c1317c4f2ec1f2d4a81310114c1d32c7a1e0b92b90228cb20c8af27c95050f0258d6238bd3384b408422300f2fc7c28cbf26cdc268ca31097384cb3c8163248709849204313b0360b4ae030800b8b110c74160770bcc60c0cf1701407c6c168f20383b38cff110721505e0182c1dc0638ca50dc23010f9184641103a3a8c215cf53d08f3305c094de0148b3dcfd34089240e53084a134381dc2705c82054dd0e803134a11f86816c1226c6f36800,
    0x120aa058f7074ef279012d4e5088f40b0dd144632bc87354591f85b144452200a334851244e0b41d04c4d2880321c7e0ec891f06d4104b2dc881a4802d41a2f8323482e328ce2342434ca4134953705e244c9264291203f330942885d164a717cd31e43e24468238cc34cb723cd43a4e33d07b330b51ecbb35cbd2ec1b0049f1ec5f33433128341c03b188c83409e060e00ccdb21ca3330a9280751f89c020842bc6b11c39234b01e0183ac500a8ee184770989b0ecfd0fc443dcd01b4920dcf9244cf3c43a34c8c3d0ab2dcda3a4d6134150f043158163f88108c0627ca6240413d0f53301717c21394c43a05c234f327c2c2d48d2f0ff324980cc67380622fcd50c0371707630c23298113487240405174e20fc082a4ea24cd93d8193e0f8384d105ca81a4910b0fb108862acf63c86435c09014e600c353681331070394f01182603c7d2f427184e7230b6048e41e4ae284af2e0ec380bf324931750320c831c09d230743bc781d48a0a0ca15cde2cc1e1fc31304d22e0fe398e13c02b1fc4a3b03d2f0fa0cceb3dc900986908ccd2e42d1c47f0c82a0c00c314a1070483bc40394583dcc7104e91b8a536cdc17c5a3e40d1b00b1d0c22a44f220381a0cb24c7a338f22546f2bc2236055258512acbe204c326ca01f8043bcd70d41f254fc2001413c650045703d02270d8334df3cc8b274ba1583606d003606c4008e120462f8ad3a0b13f80208c4c3b099294252807c080c61a0bc088713e86632c96264492e8013b00f11c1c314b909c1021c542a0e801c8f38d042f4a206c20404ac2581208ced0b8301e0b83fcf1228b31ec423286a00c8215cc0150070ecb43b8c507c790bc603f852224733dc0e184c14009a38861188970c03c074530382808cb215456104473a86e0942f01c00,
    3,
    17,
    23,
    3,
    13,
    5,
    3,
    7,
    0x234df108ba0a50b314d70c0f5044ea330e70a4c802cc012cd8110963d8b74307b3fc7a050790e8673801c33c083e02534872370f11f43a034ce018ab39cfc1283b1ed060dc3d16c341ac171080115c5c0dca9308fd284d6308a70ac2812cac0b4c93dc4a404b9010f73c8a8364bd0d90104c8516005188d0400611dd0242cd21805b2d8453c48b2d442009051b87c0d46c320c4324573c8e30645231447178c62dc102088325cb63e88711908160ec1a8bb260f01885a1e01b2a0072f88a154dd0a4841642315ccb3788237864270373a44d418130d41822c1238ce93b4604004c064201406939c300c41a034b82d04313ce13808f1c43e108a51ccff0681e2a80d120b418ce50f8cc14c5419cfa010b1218d40b4e82308e08873144a02dcf8100a21d03f0dc0f25c621bc3623050334242648920cc5240ad2f49711c940e8921f4660dc911d07023c950685940d07338f42505f064161608d2ad093246f18cb03a06a054771a0f60d8e4080ef134d104cdc0e8400d8983d8e002c322089d0281f1a49f4143111cb20ad00358763c019034223cc2e1ec3c2844427802058b32f0330082d12c0c354991810d1749304429170c13a4562144e0d4042b90337ccd0bced214af3bc2f0e5040545d2ecdb0e0353d88037c5e074680ac0a2144b33c7823038380583cc9b42c631a4fe1b8150709a37ce6180ae29cb5298110fc743ac9000c8c3bca4160c3084d53f4de0290a25cda0e87e1fc2b2bcf9224653d855310482149c0e4a31a4d33d46b0104f1a0d920c4612c0b3fcca134ee3f8260ac7d0b4a1240032ac533bc513b8a6344be014880c4094302c3801d33cf214c7f210cf4386d0a10c028860d8bf1c4e23c0aa14c2a0a4bc338063c8813409e1e83923049328c210cc70acf3248eb250413ac2709c751a06e2d87106c210f4141f0fb1f40e01000,
    3
  ]
  | 8 => #[
    5,
    0x430bc360c41d8fb254c7080d610c87078c6140ca08c2d2dc5a09cbb140990f4551646b07c4b374390a41618014420a53346e328bf110e91340e06d0b0f4883c46a4307b25caa3889c0c02737c4c049060147c42cdd378be0dcf02e043268b32482535c9029c6c058ec2d84d21cfa2bc101fc75250cc1e4d201412254e60d88f02415420e134854250760e4d503c651a49134085060590785813cb9248af2585c04c9b00c13138d83b8572410024ce30ac41350933b0e002cff3c8c93dcd329ca71806916cfd3e89804c2a018ae0787712cf119c7f0d8c03bc280d83e1803725c3b42c9e3a4453d8923e82012cb618d031083f230ac0e8a9130e82948c3ec621940f41c803f0c80cca0374502309626c1d0445b0bce41182b32004038ad0790a148c11dcf63d0300a8340880242c8a400b52305e35c1a2906d411082b4c3440810b0ef3c4480f8b73e449350030e8180a43d140940bc783380d154093a8ab3d88630861390d02c4b41ac7309cb81e81f3042e3148d3f4710f4520a0672d42c0583c1b02f36042230e5348600dd0932482278e728c083b81c31c701081e3bc232b84a398a2078f831cd4420740d49a3fc113f4a625463428a32550c2800c0302219c353708e23031294da26466190cf3304f0c0052c8de064f43990e2cccb304400e4eb0308b304f309cce3e8d93b86825d05028442f472151013684e2b0382a8df25cb0150b2064891001903c3a364a13850f2345f378b12f8c541c06438f90c032250f23acc20ec01108ea20c331c056390fe314db028263f07d238f54449f3350413c6f21c21434292b90d05097045101b40a0a4173e8460309537c9d2c90225c792790729c24364fc28084064530a0a43d41b0747e36864170dc1885d19447234a81343627c072e4ed3407a02cbd384e2398d73b0ee38051294d1224ba26ccd0980b3fc8336cf71d800,
    3,
    19,
    7,
    3,
    0x3d4d733cd83d8c9218c026d1141cd3440b8194ae080b23cc9b3988c398860a8701b86f1f84340c3005037230061f4390f84514103258ce3d8f02a8d41c8162c44e2a8720740c3b49d42468310ba0c0e62e8880c4050bc202a0af0c8691680d1845a418212e8460e07d0a86b0150e0bc97404472b0ca2290f230a211c841a009218d5288ac2a42e2f04b2307c3a46103c8f198f7458e93dcb919c8e0c10d174343d0142041f348a13ecb40a0441a4323b5151600e18cc102849128e10a0e80c4603e0b01f0a3198c5004f50402819ce5318541300a39863290fa3790910c1110c981749c0a8a93b4a023c763fc5c06cf13b41b2745e35010178380501d38c24290581ac952143105850224ee30114119041f02f070d91c4c8254aa228b10088a3ec940b4522a50718c1837c3532cf329817330a717c3d440cb1f1050cc2227c9307c0f0d8873ec5d0c82a36c034206e3ad0b3207110c33168cc3886c40c854581c32113198bf03c423889905ccf31c6d234be2c4570703a194f94343b164ab41c27364b52c07844c6a3c4df424c405c622bd10040c333c74270dd161011dc9f0a04026c021b8131c4e02143f3b9002047f21c4f3a87a114233c908430a521cd01d48d448f62d01e41c3e0b8dc088652280145890170962dc772ac8311cc70b4a82dc4106c891d4e3364bc33c56240510c88138c55034e416482009120e85f101064302b0fc66100b33fc672fc1a390de3c8fe3d88b00cf4354f22883c128790389a10859078bb1f0c226cb7361021b80b0d8193b4923b8363c0f809808300293f4ec1dc752dd0c068262647e200cd4181516cfd404b63984c00ca40f87b0244d2c4da24880178e71f42c1d8fc3bcc6298072b04a0650a1582d148d6060123449e2b8a630891340ef1d8480905b214251d8d219c5306c7316cff354eb25ce2110db308d127064204ed2e0ad040ea3a404108bd038fb2f000,
    13,
    3,
    0x198bf3a1160610c2109f1a89a440b7384fd3b5004208842472274773f068268aa3e85a1a03e32c7145c614300e2fc38004732582d270083908a11c1e33c21218543f0cc0d88d0c4f9174cb258e72b4f345c3d21814238bb2a4ae3e0c41ac282050d3a0df084a604c903e8570b431378b92b90e1a8c9198bd0808244c2f214e32f0363c06722c2917832064af1ac1712c830c106438812781804c2c4104a3ac69038ac25ca2061080a0860888b1180f0588f228372c4ab1f0783e4b21581f13c033d43c2286b364bc304890386c154d828c4d0ace42d8e80b43a3dc4b4341b0e4e11bcb6104351a8912849c034f125c5838c4f2b8c51002e1d501214e516c0c3a4ff37010400cd4304737c1930c1c188013686216098014a317503320d03e07a25c6f2a44c16918100ad3585b3d9124646320d13144f00582404c111406a31004278a93442a1f50901ca144c9716c2b048fe110c8158e6184231847e1dceb174512c8a70e1150c01d02cc0134da42cc313c413bc9d12c134640a26c50260850443f300f60accf274d91a4ca33080340f431c9e464db424d50a87c21d02098d62706606cba2b856348221dcea294163a4591e8b13dcc74288e31c4e154fc0e8e22545e384dc2b4ec1e4d42a8463850715c3920d103f8ce204b4248c236c272fc490ccf5178e9110be450950b86d38cd108c3322c9b0ec933f0532e41215d0f114423bcc60407f060fb27c44094ef12c251905d2eca5154dd2b892038063ccd717cb045034224f70244542c962647b1b4f23c47505ca80983020c3b2a50a05c4824026434ee3d805268071787008887040431790b184520ac552606e448760bc60054ed110b8040f81608c1604012511404d3230790f0091e8843540d31c742a899435172941525905420de298b30b064010c10c4e0390203a45f434a426514150a03dcd221d042285c3dc7d1980b040941c0020341a434651c8fa1c0b544c00,
    5,
    3,
    0xca61dce70acf90050609511180ec134c80fc8314c5b08c9f0b06a0a83908816264291744346c12260320f40f330471fc3043d012983e2383b17c3d2c8633f09e34862308e53b4b2024c2210fe27840120d73c0152347d41908398d1290c5390173c0192305325cf122804288be39cbd2fce601c99048c743c2d2ccef34cae1850b444374249c0c83a2789b0d01c0f5073e4b7188a011cb43147628cd50ac9d2ac07224e02b0c610c3c1d4903acb93888d0900331902468ce0d0ee014491a06108846384a405d052d91a095121786f4705a0e8330a104078a11b0b5450854101138c5d388ac3f0562b0712750d1549a3580a2b4cd220c11f8e20f49808ceb16ccb0f8de3b8790a84a368aa060c9010264408a450f32cc2e43cd320cbf2f8520344b2a4db230b00445f1fcff1a80c070f526ca92082b1d8310e91524028160253404e4048c1850a208e900c97420f60ecb11f038294690547a24d191a46c140ea290b6151003342446c1e28034320c4128232150f10ce80790c1d0093f8443087b325173409522072308b313868128af348a83f88422cfa094f80506d13c143011b1d42c32c0d17cdc01c541d06b0a4e111c9133c2f274593c0963b865278a2064273f4ca0d00e3e48e1f4ad420df228f0150922607e3085804509168d006c20214860887f37445140350382a295180d48f368a30d4730e0771ec1b1403f1b8223b46e3ac5e38503420211e8181905043c641288b23c4d235160a85712889334dd04cd22a84c09008159100ccf74507028c931e4751b8743d8b83ac782001d05d133d40139482204023c50e12442418d90a0a5198ab324811ece340cf4140511041a050413fce4300fd0c0a7309143544f4606610094034cf260d60846004cc0294102f006270d83e87c158bc15448424da214133d4ba018d41b4873588036c053608835c5520c671b036050fb2b0ed0e8fc1540b184c33081f434bb068cc38c5c234f229800,
    0x15d1b1dd172c5143c4d11a1010dcf637cc53dcd016861384b1300af2245701c9601c900684e3043a4503b1802f3250d328fd34482468ce264ae34816124b74747b06d071546d3089d038793ac5a1243f23c132142842892074fb400482b8e9468421702d1a8810d8fe0305e3b0b426905124df2bcba1f4ee2302006c77198b5414f5088c2140b0010f04051c4607d2b8273bcc42080b2f8ed1b8ff02cdb28c22190e60d4834204635847138251b0930447e18c672f0ea0847a02c980991a0181127506368cf220032acd51cd0b2bc622645b444701e82e3846e074c32c5104681f378562b4e7044fc0283d338aa3c01d18c0714c6a218a5295030dca6311082b43e0801e2e02a16c6b0b83c130170b8260d44a0b4ac184092fc580bcf73609e0ec8c2b0f111c952d10233cb93f0be3941022c6c318d8130330d8020b4eb4301b1c0343f401160bc2748a424b309d151c111304c8474bb3e04c3447c0f4360b4e13d50c32045038653ccc0344723cc0a3a0e2178e835c2c398733109a2ecd2418151f48b2a0190e4e542c8544c4f1588e37ce43ac8f445193d0141b02b36c8605c380807f1185322830334630b8a22d0f9174d70b49c114050c021360b6254bf42866358ad00cd342c600c064234782fc692305f1e41c2b071440ec454a145852344c64343119c372e85038868440751fce3378c11a46f4491837ccc098ca0c0a41e489248290b812440dc0089b03084338063280f0d43926c742bca7220433d05c2f4a01a0e0080403684b2188d220804209f2d418044971e876178f33d83234c940f0040e8cb378d61a90425c5d0c0882f4cd3240e1a10906cab3980d40cd42c0ef444a30f4d90b91619cde0610e17c9127ca80fc4d3100846423168f4370fa331121ad0f2b4b82650039049228bd28841340540b4244745943cc9458da148872680c1650a254f23b8510ec552c844304b205899118dd004a92583516d131e8f83e01a3f4c722800,
    3,
    5,
    0x6cce300b219113060e1094cf14cc309cb017ca6418aa340af150a046c7141c642ac253704e0d041198163985e38079218bc1090f2c88e25453134703fca83a05c32d022e82c3c04a42c570f0a91a4fd43059360d00a50a43002219113f8f213c7f18c1416cb830cff3f8d52e4c53ac9f240f0431043bc4d0f8eb324d8464ad2142b288b5194d92c06027cdc40d172849009844034092d80e0385d440fb2d86d2e08a0705608c5f40c4f040e23d4262f48025c0c260c80c0611c09806916188302b51b308f62888708c200888d01c15118f814452178ed1d89c3e073448280e41d19914390a3200070941b3a4b62f46c460332e834120d32289a0649e0d4f72201235c7c0e4dd144621407221c6605ce03d8492e83944843460a5318843ace61502e2cc3c208a42c44b11cba154830042729c9d124932083a0b8bd38038108922c0d13440d14ca73cca24790b1a10e0a40f3a0bb1710d204240384c1bc7a45c130f90946901264222cd001383f300b441851198bf0045b2689109485310ec23cf43b867011183d0fe3a88c11c451440b12c580c4013a4060a4c21ecdb114ac4182d278de0251e0e8311f0112308f400630b0f32407d4551d27cf9250881a8481bcc14743734c052b4d726c1a2cca10f0b9024550700a35ce3274c703c040247524c231ac423e0943f4b72103e0300838c810843d03ce7428be128d2258d4280172006e134184810800cc0234da3d81010d1f00832230f507c3b2345a3a0cb0a0ca1406f11c7640078104d628095458e50248235ce422ce814505201151d4362406a474863ec7e2ac1c2786b110ef0f11938865130cc038471c4891f10c1dcae06cdf33046170cd34d1a0b89b258741d4543f81e178c4290ab27c96180ea078b335829420c936d1c13c4017506091071c9121141f1fce90d87b21c50290692d08b1242f330970e0191dcf11a8351150343003029102542144468390b138cee28cc61082a270993e4fa358fc2007702c00,
    3,
    7,
    11,
    3,
    0x17d1c0b8e5355113c91f1dd0828cb4410bc3dc9f3d894270dc4647111083058550188a1fc6c27837064212d008380c633523494701a4853649c2d9030187c40c1842426090693710c170d910904488c8124521984a098240dc301cd0a200c04111204035398032c02e1392008cf22841f048ed0842c0502d0f5222d493094ea390a0018c50b50e010d313d211cc633805437cba300d7494eb1485d26cf13f44e208a82c8ec42c04214ef36066074f4078c12dc7524076354220441c1f8ce040064901a2f8db22084070071180d2f9192e4150bc27010dd441152011a270b11c88e1652440453250ae260050dcc743d13420a21e8481d0593d905164862f4f8004ad28d102302f0847a05812330283700e2349614cdf1c4b032c162c8b9208f92f03427c3f48c193c865184202c1141243307c3d3b0f73d506210822d80a108990d8da414b73a0a41f4e41d43a4942a074971503e2d4cf1c0020f0d11a8e246cb60c4c2419163008f4784c044613291d3243c39cbf0185c3cc0f130924305a0a4a14948809d0b05cc3210800789138c381e4d22e4f01f42330cde28849170cd2a03931c4d334253d4573a41b19495440680b86733ca316900038cb264773f44b2cc5146041190730f88d1c4a62c0e8080453bd0d268780204f200fe3d06e45c5b2f4622b490128a7404a90e40b240b82207b0801d254af29cbb2ac582d0fc1fc7d08072090e13fc8b1691705cf32911b3889d25411098b507cfa299182803b47cd8234bd358e737d1e004c92744239829134603f498310fb13cca490fd274e335050290130d8f61e0440340922010204741147f4642b3c46b348a519c81190aa40cac2ccd4390b32d46a0486f0b8d00886d3fc4636cb21e41e0b50137d02270d52690f2f0d6098f51109b220e02ac32060562d8e9294171706404c8943c43288cc31cc4174ab4108c30d090bcee4603632507304011945e0b40c3644000ce63d85f22c143287e21c472dc9a1ec87294be050792f4ff1ac9e1cc3108c00,
    19,
    3,
    0x460e5154fd12d1a25d1c040d6370a142cf02709e0ecbb0f4cf0e09329cc60303f04c4637081098312ec2f1c8280ac302e8ce31c0f08c9b114e72c1202a00741814150632a89c3d0ef2b888444960c897370dc0146b1b8f4010df4091f3b4492d886280951585e110b3098e12a4c30206e0780d3f435310733cd0005d133bcde220c00ac4f20ca227c582087c1408a154211e8042041836c2033c642c022439040bc0c3b427150b01e514194a9090533401520d1e0dc523d4060f8ac489122201f028892f8ae25d18374ab14d153611720803344fe221250cc661d01d10cbe40457434bd3f41e3d0410842e34c4c0dc173c0b720c7f0a03d0d0902209144425080e3130a3480a716d103b44d3dd270d81c43c43395093709f2e4c41091b1445c4251624cba341062ec8c2dcaf264cb150f80d0191701a30cd21a86849cf231ce0198bf32c09068c21c40a268292a04e325031bc5114c384347b494cd100333a0d7138e21848e384c817c760b8d103d0c400803c85f2a0e404436260cc420230ecc9420870d4d41dced11c792805a0e4ee32cfb1acf6148eb1bc0e3f4711183b20062340d302d0e0acd034802379192006f2b8602543c2711d308e6078ea0e0160e4921ec2b3044b409020887a3b0b80a0322988333c6c0a09a49cca1807e32067200c714c851f811068dd254501510f3dd082a837040e923812224db0187801cda1d01b064013c4fc4303e0ec562e42d445111ecf5170b53ad211f8770505507c984205b1702a28854024991188d0685d27cb63303a1f8393d440290b41708f3a46a2c9011c49d45805364f33c47032c722d48b294130ac743890d43442230820a9261a047034a83e8c5374442f04a43cec244ad0a06d424bc06ca4329070c92413ca6198451c42c2f92248caa2c069300481a4a520c590d0d8188843fcb1058ff1f8b927923409051f010130a00586502cb2184260910b49824488f11980809ce837cc11990a1a4d90687d320fa3706147c3410c752d0940e4d54480b0d4f7304f942400,
    5,
    3,
    0x33106298ed1810237065258f331d1a304af450871ccf62f0994808119c42130842141b154020245b458351a81300ceb0302f2b5172a11b020e8081243d0be3d4d7134dc3e48e225143a4d60a8912d4c51a80f260ad42094198c93dc3347c38374782c8b40bc5f0c47938095268322d0bb0f0714390f2d8cd16cc20bc62404903880321c4e0792221422154a517cc43404c234541e8fd214072dcb1284852ccbd0742a180e525ca834476330dd2f0bc3942b1ac770709a2381c2845139425448411d107108c1064432ad0d179252acd20409222483068b63f51d38ce44645c2ec5813d27108c74707035900440e62e008398b5331131a429098f91b43d428de468ab1a4a701853281053cc490ec2e2cce91d903110243991230d150e0ec130a91447b484cf3fcf407cea3b4ba2592a27019310b3138e722868200fa1389f3211e394da03c3b14d213c09d0b8e1231230484012c0c43480200b83283a21c0d0c89c45c341910e03cd04140e11c4a0344d118361588a23d0b06cf13dcc83943c369082f85a1981a370b93e864038cc28d0a26c8d1d43938c5731cac3a9090684f128301088c1f1203a82117863130cb4880512c2c494751f06b43c86354e0124b70ec7d1009b040091706a175282ec16240f2430522d8ef02cdb1bc0a04473128443c8473a01415d1c3983f0cc3720cfe3ec5d49cae1b045260d549c7e0d0b02c40106901064d83b4ff09cc6094503ec043d46d2644803d291942d2c0560201725ce23b012080f73508f3381e00cf0281112cc6125ca32007228c23270931e089280f80b0aa23c74340d316d1f298593c4a12b8a02d1184a8e332c46354d11d41d225262088b014153ccbf3b4a40c097174c018866238b20d86e21c0b24498280101ac7c394d93c0ca469101685e05d041543e1a1160a09e0fcee020604483138c6f300a23b01f024061204b0890c3f87a4a09634427454f51a8553c0fb060113b8ce021190f4d43a8672c026308df1848818cc31f469054a6160822607f1ec183f4203606c40c28160fc0e400,
    0xc1121850e0610b0ed04114df358fa01cfb2d86921c8a29c7a278b70606621c4540c33378501f80c308121342f3fcb520017264b306453058133a50d2200d3b4bc0c1163c0ad444b1044ba244eb2606a49cc13952108cc7471231301905c7e3d0a5019273ac3d24c3518c373292609c182480f364864989f2ac461bd1848c84378d30cc9a280bf26c603cd060b85b464880085a37d15114ec17467034e92b8cf138742b43e3e8ea1fc9339caf01014384d50fc414b0f0338a2240c54111c0bc0a2a4fc044054447c2448738cf6388c40bcfd0b0ac278ed23105324e62682a318312dc632c00e264cc2e8c8348ee054f70b4ae144471b89c01d25184094a8de004d740ce42b8300c0a3248fe1005c4843f49c4312c70470022ac4f050db2647b2ecc036440424e2478b640c653a89646d101f8a7360d8230f2004394407206c54024f93a8f53a4441b4aa2ac2c33c2b360e7414770848b418900cca92342830882330030e41c2a0d62588c08880111031c83c214e804c1a2a8043a91d00c11484941846b250dc3ac2d26d000cd2211914140511908f02048148bd3e0e542ce01249b0f1091d45f308520784a05d012b8b80a4d40c8150fcca2843a240a613c072e11911d110088d144d006c4c394b00286f2552a398a802cc32a92918c204003b0e81d47cdd098362c11741c711f4bb10c2329c6818c6d0acc9440790fd0c1609508834234830fc4e198581b8e11c0e3140c24283827d202f492468d911c8e40cd115ccb04c7f258ab1948919806314763c4974547d230253b0cd4946e16c56154854a89d2400b3f8320c11307822148a02e8ce2510f1a4c62e50237cb20700104459360101c12424c91348080c461038f84109e129081ccb940c553f478410242ec4d07c422c45e14c1b1006c3851e44426254f41281f3951b41d0a3bc1e26c2132cb43785d42c990112803c161404b3d0294a4be1882717c982e0d20f8ff374ef2f8a13992b288753f462420da3a50721c5728cf31f91f16ca42c8f10a11a3c8644942e248732cc810cc4906800,
    3,
    5,
    0x24117024e7154793c8f24092c324972f8c9194bd2a86e23870170571dc551501d41c540605040c252f009398083acf918c3a148ea1c00c46c8833cc02452818519228e62b8a73f1273705c3a43226d1312d00074d0374313d4641b5141108f348802cc6c2f8d940cd62d86b150d506120238d42b430424a9040842b8130388b08c7245c580ed12064d8480c32dcbc17c5d1f4c5468f039d020f8292a4362908d42d0c268341c80d454b844d2a074ef2f4ae3b818360611d0011f4ab3c0ba24c1b118030f07a334af0a0d24acc4288cd3640b319093cc810cc991500e1f0ac17c1e3990d16cb12c8212bca5028e2120373b90417ce83f49539cdf2042a3e4453b0e30e0fa2c0433b0c218860058902650b1fc3c45042348392f48c3546916d2337d0a070a42d0070c110478463b81a3489c1750e2ec682349a2a4152b52b3ac2d1a5052d447008f430cc6310403f4591b8b20d8f6400cb408f74944d08cca20406254962485e1749b02d1a2941c3f07e418ad294980dcbf140bb3000f1e0f513d1b1f81f2f09f1f4660fd2648c492a43b14d2e478241ecd74b8c735891170a03a4aa4b8b4038862a0cf18c3504c262348e06420308173c51f11c8a2f4fb01c6f2f0d32bcee1e89d10c23469060dd2124111048f3204da3c878168e12791d0bc730d8b0354fc3c0100ac221647f424f12185f234122d83e254872004c360db0c8eb460a23c05327456204823400502c2b17016204b322851429243e5010dcc8400274743f27c4f20c65134922ed032685a14c0a0b4ed4812d2d463170481d8671e0744410838c330645b2b47d48d2947ce922093204b61a46a4244b198021a11c210a12d483410e54804a1c8fd28c3818ca840ccc1c51e3ad22078c13483d478d14187c1f4ec1ec113b0143047b0c0ce3ac2e45476214a6150520a828378fe2e89434cbe0a1152e4de0a4e00a52511d074649e06c752880446c6d228dd40c621d8b71bcb944c4e12071338773d10f33cf84b8442c91837cdc160e42ac2f0acff0c089058b5044413281913d16014851782c2e4a320c00,
    3,
    13
  ]
  | 9 => #[
    0x511a23d2839cc9204d83f09e340d33349c4a4640446641cc3330811c862134534244b3bc054403f3342d3140b06d142742f0190546c460dd2b004be41cf610cf40746537cf90bc962e4e018061364bb3ad2d2207a1dcce378e21f8110549713c493500a1910a1d81b430f31dc501a4df1940c0d0ad120873e0d7374420d5110dc39418212dd1b120450402c401064aca43fc5b219224b91f2388346d1d3e877478da158d53588e3d4b13141816c1d1ecb64290426c443bc3c2c901074734ac130e07b3713012c3a01d1600d081d08a0d4253e03d1bc2229917184401b0584347d3f459338063e0e1388a54c07c008e3230c6041234706e3a8f82b0b32583346118004430ec1e0dc7840c243049515c192106c024c5050694605e235033dc76154a8048c74bcb42f8fb3683714c80088dc0bc322346040cbc0582608c36024a701d0e08ccc1aca247452234e537438254de444941d8103e9270b8511d9100c0633405d174db3b8ba09c4a1e49f490b80843e0110d1609a058f10d4982d521498af3f8ae174ac10c04098561c4990c88f48cc8234071b0022e88c3189d22cab3548620cfa45c72384dd360f011c703e8913c8900092e3ec793386b320fe2b4d6434482a8030d0ed3d8f7298e40bcb715d24014e81e51c27c20444d9128cf0948d1344f0dce7008d2015070289316d1302d004782a270ec40d0c3945c028d414cbd3d4273049b25cd1208cd4903512112168c02bc673cc2b048472444e0cc234905f0a8f5234c23b47e398ea2b029020b518d0f2985a0a919089093a11e470b0458541b0cb38c7f08c15220bf1600d3e0c406088449203c8551584d4b44c0f8a90ac6d374a6411253f4173a8a02c0b24602e3bc4149ceb1bc750b12643ce9485290286a45482370284a016434013d4301c5314541f1f4b947c893347436ce6258f2424093b12a378ff41cfc080d02a4922bc14400a3424853d4aa374c12208443c12109152d8340892c0b4a12dc0e18cef2a471350083ed2f4a81c3d43b1f06804c0f24cca3c0571cd020886f0741a338ee078313ccfd0d50b0d08b2e000,
    3,
    0x4c0e1341324211349cde480ad10ce4164950f0a3064bf0e4960847a23075244620b08717823028072981322c2c190f03e4b41047f364cc168d04ac1e06926494a523c211400d3e01f15c3223c414807c3644a4bd090b8c10c0883251533c2a2511f0e8222d4042206e49c893d0eb3683a3202f2b42d1bcbc1cc593846b48cb92707e0b4904c8111b04905ce5018b50207314497161213b4613544f474e21a493348e7138e61c45d114fd274860e80b0a8a9259234581529c52048812208b2283f3bcd1128a1260c648cfb1383921cdb0d00309c1d4151415d2d0bd252d0ec2c4aa150dc2445b3e0642189a0a88f141241bc43360ac074370149c3b002174183487242cef328a7290d814c82094012c0a627cf20803801017054ba29c5147899194bb2244e144ea1dd1d4a8261b12c1c0d34147125d302a0600a05305d020952e388a83ec3b4591601c5e034cf27c483cc124cd1b360d23f88c12d19238d52c01620cb03b094328302f0af14cf645d31199201b88e2a4051610a2245523d27018ee0e07034c9e0d8103b8cd1c44b08c653e8081c48d33cff3684c458c915433320e907806118b23889f1c91a2b500318791d06d49d2b308b321d2236440190854c4343f058224422fc5c100f8380d64b8b83dc2e2800f298ae03cf53ec541f4744c02710c690bd0b1a01903cdf2ad0e1541b110cb214773f4911e4f32f51e190fc2fc440e080334362a9333390c1540c3a8283a9110582542cc80c8350ad0f4a1030581c2c47808cca374c73ac1a298d70a8bd2602b46908018c23ed1020cc0074e0280be3d5182846a468141109d15ca02803d174f134c2013ca2140fa26cd42ec6f1cce30907d164500283c388f7034b7278091a8661349b3d08336506088ce2286749cdd14ced0a06322d0d009123f4f93851c4552a400da2148a14c983c88415c3149d28230f44584d42857004293a47b0d4b10f8452f04606d17270e8120d91346c188fe3e9011c4b60305f36868268560e4a4094761fcab4b8c53f45a11c92250c34d03e178241b40a0d00e3f0c40d9042c929399051912f2f447245070b800,
    0x224bd1211e20d320a51c318ff1b0c20c0fc0a0c00d4fd28cb514c9627484060280c85c0ec671f8643540846826190194b4971b4553f84a020a42791339802020bb188242606f43d29280a008ce400d0e0f4ca0581d2591b298051e13327098384344440d285154c4622ec251f4f340cc60a077150e6230b8309281e51214105050ce4bcd534c4c0711d1088d0980732cf62184836c0e430850ad0d2751a041143e90f4503a114a72e8dd40061100e9298663ecb0164570a8bc2d4c7044462cc7d1e89e414ab2800616d2c354653e00a240da0087848cd34181e4ac5a200882a04726cc4094cf288c32691f0f92336c183bcaa1b82c260423d9174c4f0268d226d192f9212fc10278814b0b11009d40c7401cb9250594146e1b08b314434a03914c8e2684e05427125270487908c15244170e43d45916490d437049338910401a48c20388e5490d73648236d310307318c132846b114a52490a0fce3394ac0c0862c4f21b86320109018700e43740cee3805b3146d0d4f74348f31d061a4933885d268091bc5f1a12e1289f028dc2c84d1ad023a1012d0b42a92b0c8bf38cbe1805e1e8cc47868400e83ed104b90c27087054ba4787b01c303143f24451168e70e044208db424230b48a1ecea36cb62e4712d4ec175261bd2a35c6c3e42a268d125c6a3f8ef0b4803a934300a629ce0018b73f920308c54647c3b0d92280f2612f1102239c833012d1281c09911024a94a4563600b314d6494b324103295181d8041404b4d42b2049a18c1210801174f9338693402f35c50218760a411288334483238cf83249449c953507233c4126435080d0270eb0a87f2ad0b2f8360f4a22fc541b47e1a0c818ced470453507501429044532147a4680c214cd2f0890d49b470fe148a32710418c3e3150739cfa08038121304bc4011c313cc9917803198c10d8a10343c2a4af4d49010922198de3dc601a41f3d8140a83b2d0e23b0f147092285250b458378ae0209c1542d1e8f44d4161908c06100338a8444523c0c9150d80152426c4f135084802e49ce12a0cb068b23c0f52301b454ad21021050fb044df03c00,
    3,
    7,
    5,
    3,
    17,
    0x408651bd323b93631ceb0d9172c8ed3fd0032cd43f8ce3cccd1d47b1085c138b51fc5739840108a92081134027284ec3ac6a164e3100c53413a068124ac2f020031cccb4086414125248d90dd1f44d3128c35391352c4093dca53692422063450cf14c792d04b39c482289e3b0023a4c002927335032e01b068c84b087030bb3b8f7180b12e8443e438438fc1d11a2d8f02d91026c4d3680a0805f4b11517c8f2243a2683f07cbf308aa15d1c3302e348be3f8222ed203dc0b164ae0400844498420bd1e0ea380a40283c450d8008e2134e80b0144e4d3348582c8193a0f84b0704691215833231114bc9c060284585b2c0e11cccc320752d8ca4bc6d1c03b16410388522d047038824841a2c824040b3024fa0dc4c1dc90380251d4132812d4c0ad18cd61fc614509b108514c8a82b8932f87a3b4771c80f0d41d22909194881688a4d8060c0fb37c26424e009c232cc554082d21cde3683126c563213918913160e5144841b87f0480d210a11e83940850204fd2e4593c0672e49a2b9290e50c4411b04c3215c4a2b045254b63e0890a134395060710b365222a00c22d140d85316c181a00738cb0394b94a52e0a49406cb4388954bd382392f174d0444910bd372bc04460b84b43e224c14a46b0f420268621150e2ac601208b088bc454e71005a0c08c1302a401283047e32ca23307447cf3184ee1ccf224cff0c0921fc4310c013390f4b8e4245040b8d74a4544404211c864d1230d4461052c140c949c712412a42cc4119073005d180852a4fe0b4302b84115c4e008c31b4df0750a4c8374049916c6f0452108880498b21e11e3c80e3ccd2274a7284661cc2940036481162f09f30cda4084f2c41e3f4c71608d3a4f1140c63902b265190b47c29868154ef0ed1826d1d1e8963b4e9154a0404ba0d8734c82c3546c410721a8a321c1f3901c474491e0db05d011d1262d4344dca61c097318d14c0f4200d50cc814bd08214833a0af254f5030164d05e2492b355304e105020f6470ac0e8050a4b70d47d440f9030211e0151dc8e4a4e63e0dd210c241d024a0762dcab4cc3d3d869280dc0609d42078378173406e1750d0593340800,
    3,
    5,
    7,
    3,
    0x4a4f01e1050a92c3b10f0f90e1e93a2cccf304d74d0c934cd9044c01ac7f3449d09c0839cad3e0604682216c46338761380d210c50bc1a4fc923e8710f4ec2f45838c4c1510c3f1023cd1c3fc991f052408c12b92441c1020c3028c26224792781549d071248e0a86910d384f488028a12f0dd1286b3c8dc1d44b2f8681510115d2b0a0c833439090c3108510485f195262051e3480e500bc4986617c5a40417351312a0ba06d25224da3845917845114bd2641b1c46d34d2d3d4931f4d03045d49820424f90109442c61470b50592a1f82d39d2f44441470f839cfc26ca93ec2b0089f3a4d52587d414063702747ca01e043170e33183c1a0d4058e91943511cc632ce00a4543d4bf3186a224d6210ce1cd1700c8b2e93e441354d4a45005c099222784d3f44e3cc3d1f1360c0b43d01f3ccfb388ca3311d39c902688220d151b4953b4b8039233c01d371034f4f13a0403e8c73990a304e83c4e64946f0ac8925c7422ca318d32200571c0862b49a3f43b43134274b91ec1c4b5203e01e0b825374242e8642a0673c92134c421d8aa438d8138ab0c872310291e00f4d0e72e0d22f8a5454fe404f40707832c071681301133264041fcea28096148912613931c623750026c5e2d8e54e88d2d89c020873b809214de078050fc83254b1178db0610823897134850341937d29180be25d04264ee0800b39d2e3e8a70e8b22283a355270182f4c50b330114d09b1cce22b0d1228341ec98200c20307027c0c4e4b71544f02018230553007c108630a884284654f0283c4b3079110742a32480078cd2a450464322c0b62d83f4710d29c473087a2f46c4591f1048a4d0ae1fceb1f453358482587b0d40a35844139094653c0cc12444ff204cc0d51927402210f62743815c361dc011bc33050491e08f324210e11310881295104b112458bb2613f305284b4f30a0d32c4c44d4fd49ced3d0a6158df030b02847e1c4752904a348e12e0772351b438fa19c2c3850621c230a09e21d180ec731b08c32456314f5374e43345b034f2154371f031280ef01d141113b1d5370ed1a4342e0f8cb4a86e0a4a20bc3e330161093d46414188f74c8ac0c0af24d161d0a838d3047c0315000,
    0x2093c0712f4c13f14135029300b10c394e2174832b8802946b14cac2c02249c482606d198ab3f01e45c2b1241b150c04084c1e0b1184c419d15164ea40809218d92f0ae4088f3d4fe31c430bd14090d123caa3ac453d08b4003640cd21693d460e11e4a8224731bc420d11e4a0a125cc72e12600d1a39cfc1b47e4802146931115170a81c1e00e16ca51b8d74c13701cf3478b2260b70acda1586e4cc443f075374411710f4185f1700211cee310a620876089123c8f74f41723c874dd1d45c282f12c3e8e00184e1b4ec32d003090334865128cc488691003305c5d380310ccbb0d4063993e1fcc640c231d83b2d93631127148cd1d0923b4081702c0f07a3fc61410fa1f87c30d040e4dd350633392d348f51d8db3687233c96288ef128bd22c151408c360a402c970d12b30064204b02101607cc903c5e038e93cd1312060128264bccb01d11160893483f2d0743c00f1391b4711f3f40735c37495250389b178662605642c304213a1110b2d018254270904f0541242c46340af1053b0389f2003926921065011448e100792002d1907f030033a89129c680a1023c485105380fc142b838278be188ce3bd243e8c30e106310fd4649844d0d384a00542e048e8264572f8012006c1ec8d2f8ff124d6228810c4c112908078e60f8eb2904d40c502e0944c90705071398ed1e41d4785b4a50919cad020a301c67384402b1100fc4a25c86281233e4c54702417c3d0642a028ca00c904fcdf184cf4e4044dc3a3a89304cbf21c32078a22f0523c05c4f4c23ac2f4b0a7070dc16c351b0050985411ce724c252fd190947d4541a4f8b837c19208621010e0989d090780e0823a0113510a3849e1345334d29150842d429124d50c1400386a470e53987b3ac203606f4700c278b91ac491507049539100f63943e10c99488bc20c770a8e4394f910c1f0ec9a3c0de2fcb30f0583e8472a8f206d05194510dd32360b636c0d1c8884812e298ba2d80b210f1369332ccf429c954c1340ecd03a8c83789c008fb32d221a0344ecd84392a120593c40a37d1c4984b118554181336cd4418f8105282403c06118208e342cb53008a2c916300d32c8a9080f05005a3d01023520078b420800,
    3,
    0x7939268c1428f73f4ed4e4e42a13f23cd7428ef10c9f4d4b7364901488600873074812b082260354304b1f0523d017098aa42905251153304f3ed4240c982bc9c42c3d28c57150f0150f525cde2800b12c362f8300248f4e51f048054782e4492d1a92e3a1074f07e3bd2015480330d432c6c3f0c44bd25474713b10614c964f8a0210144152942d31320264d8b9470fa3bcb821d221e43310c2a1e4a114c663b4993f44a348192c8834bc6a3087905c783ec0a1a90f3204d1d5110e895090c21348a43cf63181b41c314ccc5504cc344b53146d4a48d4903b3b863348010f02f23d351792a3e4694794020c6b1d0e9335144045d470f1464a9078da2ec9726938258ff360fd034cf2bc471240825cce37d1c084584209d0dc554d89228d2f180f44ac5a270273b4853411b23c544a10433cc7310c93b4fe278e72280645c1c3986744cab4d51e1f0cb1dcc021518308702510206c294e4ea35c5b348f30d82c1593a01ccd238374100f3ac3f42472345282b0f22dcbe03418088153cc25134a63f022508390c53300c7d2a45e2d4dc1f11d37d270a4500650c118742549a0e4d50bceb4d07746cf91b4bf2ec3c420bb1249145d002a82d1f4a43b88b1b443234a73102441804081342f4413a4db2b937180e54250a388400f0494bd1a2193c4b09b50c883104c1e50e42c7b500b32b0104dcd3310ba3f4e2471163bc93508030cc021b44413d081b01339cc846ce64e92c4bc893183a490ca3e8ee4505c400624143e0a4113100e184592ece81b834404234708e11ca334c1242c09219133f52650cad070e1449242bd0140d3e328451e4752f0d6298ac3606135094464d201056178b23e87f3a02b2ac1a0949e27cf80b9124f11913cbc3d50335c6e3f4b64308c23c6f03d1734465484fc3d47a325412b93d0b9301912143451090af46cd01604e4110943c07350d943cdd40d3b4a864388213ac0d4b50b4812346cae4701d360a22445f47cd1208bd1402813c1f484684780c33cc62e4a52ec4607cc34e0fb1c4e3244a815453310e03d1323b484434b41f01e298604b8ec04d1047c76028b122c8718c42268df06cd8304480fc3830c200a0b01f1360290d2807c4f92b4fc160183219800,
    11,
    3,
    0x31344dcc63a1052d5424152b3f1213e89b1c48e0a0c211c781b462350141a05d08d073183647c052f01a1280e474ad204e1248514a418470d4328480b539121304293c3a9254e4fe3d8bd4307e34c231b8ee2c8de098c80ecfc3e0fd29d044682e4c44950d13228151a06d0347f191363dd3a4551f2f0f1074962fcc11a886071292f8d3254f50b08a4f91a260f8278983c8271a11439ceb224972dc77238a03c43c10d412152e25cbf27901444a83cc7a10c763dc663b457229380cc453d53f434750811c401062482d14cfa1a0d21ec4b2b0a3140523dc34029372c8c0299200f4c717447064b7259272607c200ae4048d489231b9282c5032fd24490084605029054320bb48c0f49c5c258631bc9e030b024c5e144711b9092340429c291204249d354d8a40ec3e4e0382e4871a8943149f255443644a0e8c5144ed16c4d1b406178b14252637020394a9018dc0d4743e86a128a74692f5141c4e8f030c6b4648f0a09d1a82b5009c2c882458392c8c432c5302803190e4368f23c87d4746c0d90f3cce50306e1250b13d001603521401014193a90c0b012420bc1f50d1742a160794c8694f4b50c0fb224cc33cab3e8d7294ff4a1194bc892043f270b408044014653481d45495400d548d151ec882a42f1410206c46480e248d322bcf64c44c015183ac3337931514b62bcce4c0ef1a51b2e0b849ccd44c114e85b0f92c068283b85a3d8d11940d4dc242a81b12cea1f41f06cb2060e31f0904011e1c021159330e03a030583fc10238e90d8ca47c3133d08100be2154042d222cc640f493230d622c0c0a4704c80b2393d090850084f47cec470091e8d9180aa4b0670806004c591d80a1645f160f93087240cba2d46828ce0170b3060730bd162d0a10fcc323c8b23c2c2c52a0846f0e8b9024df1c425120813e83b1c8162a0f72ed0a2a4261781e4d8db2cccb4e8300dc4e080da2a8f44a4612d10e11422384dd3dc84388023bc403383d00d3b37c414e1112a4994dc17378af4ec83258cf0fd4313d17480563fc8c394922ec5533cc91e8803e5450dd100b07b4a4d03649a41ca20ec43434a62cd1215491400e81b8f307c0716d2d4f4e74e0e60d8d823c3238cac0b53e0b4133b11d0b8372dca532000,
    5,
    3,
    0x16532484e5214d51e13b445390d4dd330a33dcf733c81268923644d34c833608d1604a03039498064400c4601807493301372ec360853a488df2c9200dc0949c820c00d4f0e127c58400a40190c4d873058d230ce84046200d1f3a82040c8b1092d0e4ae4882e0fd331a43443c9e109094e5463f0f134c25228f904c8c4b545064523085f4a841330693587b2c8c4261074fc433ecb91c81052444449184785e195412612b23895068d707cfc1ec61138f801c6e479273892630d47268c502ce3044c6034ed2392f41d222b13d1887d1e419258331091a3cc63444ad378981282442d1d00d033791b3293c4e0ec2dc1e2647e18102440174041b478b1490dc3b48933c421547f4ecb74c49d410a837cbc4b0d04c8cc2cc4913916154b003499489234ac0b3b43f3f81613c452bc1d3b04e3e4540e4ea168b826853250c1174f503d171cc30258723192e504fd4e460160f245c573dcdb340a22511e0f42d284b534c3a4f86d180b61c466004d40bc6c521310383d4347c1a0554503b3c1422845b24ccf00cc73b4380845a2bca0179050206b0f52c1d8fe504e61ec1313423289364850f15c2c3d1154d48f06086180bd090ee1600f22cc32240a2e0be0d8f02002f0c87106928364af0b42a4a4651204f088bb4590b0a4d63a40548468268a707c5102c97394912e4b41b03542488178d34512446c4812129288aa2790d2c81443c402bc6a488d847d2a018fa380372bd3f0ccde28856044c80d47a35002271110588a0f080374c90b890360f62e80840cda359301d05046c5d1bc1f25910324ab248f443948520210b4ce4c49f0a4262884b130460e84c128e21d4272dd1232cd93dc8517c1113d0e4c8291f43c22d001a03e044f3130cd1c4ba22c6f2441516cca3fcfb2006420d3412c8740c791ec740dc6729d25200ac0a0b31c8ff16d0a1cd38510e02405c4c8321d00e2113e318012cd2117d1c06913444e74ec7809901031354cc12064d12189b055141649622ce94e1405143125cc04ec1c32c7637d44504473808e474043741a4acb2428072d4c218ce40c54310ca60e877478bf368a12e49420ca506ca94ac9c040cb284031c5041d4703551904106434ef3587533c843802b3049a4f0591b108328eb1e4223cc282ec00,
    0x3f5420591310cfe429314514527d48328de368dd1b0c539ce74a0cd1b8d33f8d51fc8c18cbd4089820cc92c433168802c42d360c70303814ce4158472e1224241601c952dc103d10938cf9294f440d3a15c6c4a1352e14906cfd164f10800a440c634009400e82b8560b4d64c8f2420fb401255286d2d10a2a45b250695105e3a8ed4082e0eca21a9102a544140be0a459168c32fd2e460781fc0b3704d2745105917148213112c06c200440f094f70841c040ca36d2a3242933c844f87726c852e0b311cd25109625c3a040f61047d428221dc8f4fc1545c9f15ca8454ce370df15cb546c7a1d899514b4025054cc55140f509c2b0884f524300602a02504180ea0a4a41149741c45278713a4cb3f45a29c053f4622c49e250d91991239cfa1b8504143205441494b83e09d0e08d354521d4d740d2b1905303463400430614631cee349202346e210a63e412420352d8e505ccf2ad000611f350da2a05d1092844c2335d2432024424251cd3e3d0941b91413c194d89a25ceb518761680616c79194911ec144c5011f017079364609325ce13dce23e0a102cc116c604a4262983c1b51c1b0a04e0030c4463514038cbb27401370b718c1f245472706a128082342c3a8bf270c2394bc2e0b1520113f8361252d26cdc1c1063b80d21d27058493400e43cd03487e14c8a24804134822b81301472395393f41d3949c17081378673b01a2cc640e88e144742fc020e06513d0d2cc754bc5719d3f268881e0cc335373a50b0ac402e46841d02444831bd07444c023ce315d0e088b91f4730c5180151e1c0280fc5f1ccaf3449b2211d52870390b205c611e0d4428a9064a52144a304d8500e00a4440e489234f01953b4803e1a8ba3b06f318ef3cc4c458ad4a85c0945431c3121839098072dc8b1b5164cd1a0ece905c3b33d301c1334d4583e4b61749010c8622d3c080f34ec373dd3825d1b4a0c84784e4b94123d34290db01092434340acd136d082acfc3f0a35047c51d112c4870fcf82fd4351cac090a731d26161034d9233a13d1fd151407b360b01c4663a4ec055191400c051324fc2f4103f3581b2986b225214ccff3392f2452946cc41747f0841e2b8ab1a84b120e6300273dcaa1ac481443d4710f114423e01812d0c130ae0ec00,
    3,
    5,
    23,
    3,
    11,
    0x3bd34081414192d405231e1211cd04174f3108fc148d93b1251c4124807c2e4ce3dc7f398d409421228560f84b188642994a2e9452fd0b0294f41828440434c0b5428323807a0793f3b91c2981f2b42f3400b0f85f45d0c3dcc546c8a4706f2843b309483ec8b45060005471cd192bc3f2e54d31d0819466058e2274e633cd751c6245ca04b04617c5a4348e4a8f24aca22f515290b02b0691e0991dd494e4862202e3353b0d8fd261295251e1b0d0378f53a4f01f463040ca540aa1142239c521e04e20c681c08703d3114cd31dc8007070468a13a808344de44c9f28c90080b723c8153d072d9220182914c342f0a8110fe02136490dd154b9014b619927298ae0500e1e89d3a1101e0510b0780d473128a30f4cf158854dcbb4387619cef0a5000a47945c113803c3c8181f40a374df384830084c0ecea2e13338c92480af228591c52a28c2450c7e0a5263bd3a3006e450032d0491607709cc33f8dc2e8bc1107d35013318e0119442d854154b247d0e200a902d0a34088260f83fc1c4e4d113c8d2ec5023cda05cec10423240eb078ad238473341d00cd82513004c1a3702b334ff08ca62791b264e932d461391141d125086c0711a2388c0e420268f40ccc20881e16d3d1506a52502200ba2e45b51906214e10b4914194b04894490ac4554e0f4c8290c44a8373509a4ecbe13c55534bd2a0143b9092d02a3a88918c4a02d282701539938244bf16453448100b05c130cc541030f4b32d0ee029354f4b839c0203c972510d330c73d0ed1fcfa07ccd4409c4892b4b8062f8c94a8f61592c51482014c6468f93dc4545501018422cc4f3b8d52b4d227c0c108a427d2f0dd324f04829c6b2b47145d17224412f46d4547b504c10a8350d0a715d05325372cc251d484539245413c4641750467049185109e15d143802d2d0442082c51496374c01bd422d116460b124093128db05c650f427078403e00d520cb510b40f4263841b488e43e416178074045d2013e2e90f0c0f1114311609509c04159430804d264e83ac3d0791f10ce31445e2611300ce54300f22cd61ec9b07433304614d08f53d1d28c051e9404814c0045726c303b4f73c8724a43e294fb0400105c9832c19418ab06c384e92e4a93914c582f4a53c0744243a130363780900c3930075105202e8e742400,
    3,
    0x231354c9035094e1b52a2f5012fcf11649e25ce12b49d474c30f4bb36886538804248a2c06c3705e3605c11031548c83e8241dc3e2885434d3937c2c32cff1c4284844a0bd41054521207221d511b8ee29470160c949c262a84245ce9394df094502740d0bc1c15d1b53c824288729c331a9131b11d31891210d02bcb52dcd938094174d822c4e20c5a334f32bc7322c65360a102d2b49cb9074ec44926154ae41427034e83590a12462178cf0254b0f4013614725ca641c18210580f0610f8120487d0a4fd50d08450842fca709c193754243530070210144d508043cca40bd442d46a46835314a2408ef46d46089210749f379002047f3310f4e8951e0fe4001038c491b8bc420ed13d36080053251e164b01645708c960ec921e49c090cd1288d2f8e23387a42c0815cc21d45115cfa1e53f30116111274281a031291cc074fd1a1e4ac4148c16c0301499420ad21cf41951211478110142ed043744c48c39524dd0dcd117cc01e0792746b3313e2b483350aa264c4259235108f3d0a3298e44a07c2b109481333b41f52ce3224d320d341e86f31c1d34d2d28c380fce00347603d15244d53e04b0a53d10463474432a5103552e3c11832cde3dd37544ce191190fc4642c714c83a048b437ca8178fb2f88b40069084bf0f9051605d4a0d62014828d4f0b4c60e9253ace53413a3f1143bc59438fc21c304c845004600b4f70c4562950240ca52ac9b4f5403011c14caf350974190643d0b2e05f100c5058531492429cd241922264094a81b070f633538060f52941747c374804125cf83e10e23d170c425015453102e498292710c230b842840534ab264bd400850c08e3f013034740541123c0a148d71acc10687b18d283510741d4d2346d0942b04c36458cc020f00a80c1ecb20cc981600b49847409323900e4c8a0408c750c223301e38c6439c665043f518be4d55053c770c5203103b39c2a4ec5b1c943084894350d4b8f94a4552307e268da0846852c3d1642021c484044f114232493c0bd4c15ca9405312dcd42f8b753c3c3e4db52d2f4102f390152e0670553b43c02330b60d0882584449032488343ccdc4389338d1118c063d80f0612c42d49348ba4f0f20fce71109a3f0ea090751451f2f0164dd4a2a86e0382d26881100b3210cb2e8b13e8900a4eb13cca024e627c00,
    7
  ]
  | 10 => #[
    3,
    0x4387649cfa44d39379434ecd33a49a54cb60ad382e0e3458ac404694d46333c471dc3d078263a8340b0381f4224fc8e434ce1fd4e528ff0292b4b9314d0e21854940903434c7221173f8f73a94144d530ccd70e9184dd3029c751946a0b4320a151539230e8b5054a30a4da1f91c23150275094506813d2214c310c0bc1a845011113093548ccc39c97185254b8c11405233c7e4b0134181107c462051a2410c208621700c491084e4d55085f2f50b11c7f0480d0a51f039401b8c3308a81507728460264cd344b9130d246ca021c3c2d47c1a4334094b1c4913603a3582c32c35514b71887927c67181143b8124c81a5505e380f60aca542d214881521d2c01936360bd4384b344174855413c9212d294683f008b24e40a2593f3d526550c41c06b02064314c21a09d18c08080e84f0a429c373d4480d4013c0534a0dd43d3b114f9274991b4e93c470444d049113130052c0cf1bd0d0ec73440c83a0832d07d2a4ee48890540560a4ef4809c16d2a50ca9388663bc9f094430c09841142190f30e02e0a45b234bf2c006460f83a4e017cf44d12d4a8543e89609933350af034193242525cad3113e2d41f2041d3c085050b118430274493404a2546c4f5160ccc5250e41d42a328d62bd372ecc9214f51a91b1d12039d003b94616c14011320b94430461428e54c4db3e8403f88020c5d51d2e2a42f06451350862945c4090f0894f254024206e2dcb01181834c1b439244152f4eca62a44212c4e00c232ec090549b50c8d28c212880f068b405cdc0487a4c13c248f117c593e90a428fe34c3e311154254a2a855494d1108933b8fc400290312832ca24d8df3985a35ceb5082849d4c0502d0481e3c08a53c8c5388223cbb510100187143c8f5006d4e53a2d4942794d0047b3c4ea288873bd19340cb32c042ace7108f03b8d94f08939c391491d044240d9021200b284ed50901440d82cc20038ec371472b02b23507204fb18cc63f4d4030843204f03007480362a8654d0814950506850109520f01609444288a75203b0293d3e874529061ac414d1343591e2447211145218aa174be5090e4bc0334057380ca3e4880c8fd4d4a13d86f2948b259042954851910248de474583f80e5501c524784092740ce13b44d2bd12518ba0fcc0384ae494b30c0b8050ab0acf20144c3cc27104e64a0950bc9e0bc00,
    5,
    3,
    13,
    0x3994a55545478fb19d2d149533c4951652b354e6304e2054c61c8d7194a2340861104249046138381c006424311985a3ecd3434cd4e0204dc491a86f3fd2637c79440e406d1b3494e0a06e00cb14ecb010d13540243fd411d53d4ad4349c63068171c82211c0c550d505c540607f0e0664b877238f7434a63c86d1a5272b03c4793340109400813191c1e89d4c53249948090a4224a35640221c0f2e1361244f140d8405182348b155573b94c03d152c4b5414ae3bcb4230fe0845745433350de078a123c4b220d40b0763814d138993801e374ca14c2a454192cd512b4a915d21478563a08707c6c4109c4ecb23685c300d01b0f51550648d0a434a83a89653d3f3e4e05590b214534ec3010d3c3908c4c037149164ac7d048ec2589b2dd243195219d075181047d344a90f2e0eb2545d1d05f2cce30c409440f03d074280a549891334ba3306826c6027102011115282643ccb1b1000e5011e0c14bd0455844208ef5651a1e0d2330ea3fc641605e3f032124144acbf1147c4b8710a075338e95300a448fc1b14b210c502cb33d0611b4054544e23c704ec2806cb71642e1d52f53c523791e434412f48455cb9470f2540c20e89e2850e2bc3f3acaf37490194294643b184b8565421fd37149542495022c73408880b92e14465158e525cee4f0c4278ff500d1044402d0be1fc342d42f4c0214c9174881d384352ccf60c4082d02334c36490ac2382c530f91a48e20d081e44d260dd0cd122351d43c394f47e0a45b068a74f13e10d1f3a4bb11c0353897168470886a26cdf0847b241031b4cc0c03a3ed2511d202448f0b45941093195225192a111562654f018e8518580089840d10098bc498ad420cf189491e82d3a50d538c92b8122041a1106706c181844c4bcf13a48321c62158891e90519ced2c9311509a558db431302d85050135544c00f80d4143d3c1553305107c92561143e40e3f06b294bd37c43075404fc2b264ab36cf33e128360252f8784fc451b4070dcfd1407a1cc8a440f429c01528c32cd1918cd90053937ca01dc69314ce094dc13c483781c28cda370f8410114d89f2c13a290c8478800b43e2ed2949d3b19cd628c7243d2c4e9582b82704cb641c8226c130f08d0c0943fcc72410c4f4042005550d44178aa314e1020163a80b500fa30085321473d52342d461a41f2381b2384a004e7014151d5383cc00,
    3,
    5,
    17,
    3,
    0x5115d1a0f32a9543d1190acf23bd4d478c9528c70f8b1538ba570c6520af1d89d32491244a605c293c08156c7a3244c484043ec722a11102ce72ec2005cb23051246c3323c952b4821b85b33d0d1bc4641c132ec83458253012a098c8110a5550942200a030ad2b4f83540f1e09f38c0d0a0a708ce22f8d8070e4521203d4700e0d03bd4c56d4a48cf51480c1a95037d0b4ed3e498234fcd3048355649b4747d4b4533fd183689836501034fa2d0e1058a327d560a8403f8d63253326d2842c9a4f0a93943127c90124470f40b0991611d5845c550e13c51058460aa1a43d058481c4e93a13b4e4dd35056318c353c5a41c772f115528242343c41535094d2430f919473024cc3c48a42cbd258924882b154c24094407d53455211b10c0552c13469020de0783a1084f06cc5474bf2785c558d41310949c8d44c4d0603231cbb008f72186d0186f4a4dc4a10608508144624bc52185250d0a11d4b74b0ce184ec458d10c12707c6c1ad044d8cf36ce60588c1e8f646807114ea0753710c97130032d0410606822c104f1070dd5243c270d1220c82e12cbc29c122c88e558214581c04c370e4592e0ef1c06436939560c43ec51078891c42d328091c47608cdf4945f294612fca20a14f09c152e80e3bce5521262a0651fc75501412713d4c51a3cc993f01e2e0b54e05d3641a1a8453d47432524474eb488384f0cb0c4663e0fb3a943004713d15a018d72451d1b50f274881dc013e0b41802c208db4b844094f0028391714021028574ac4b4863f41b2cd131349e4944b4786e234ab4813f3dd313c4da1101d4243b418a40a49c3882a09418490433dc7b0a50048d03178840e4e8340870c14e155424181130ce03a01f460d9024ed309491fd4654d47258142a0791106030132414801043f468b900c22104a03190a5747f011170440208ca8050d53c94b4d155024f441d1f5406b5515c3611b424b64ec2f579292208b250573753a0792f1c92d210304d4c047948008cd4444a20063164e300cae435362c8162fc7e244490e9023dc3e2491017cee1011e2705437105241342a017380f13f8c143cff1755152d574f90e245452400818d2e114504f06a211304a8933f8b8540ca144062ec5e14cb02ed230c11c56042140fd0b49641d145448547cfc4e87c54cfe07c344c15b270b300d381ac785748f2084e500192e8361400542426258be01959418673392b1a000,
    19,
    3,
    7,
    0x4194615955195570914d4f9004212b2b10b08929035050447c3e0e8170d03980e41cc00248e308180281b510032a04e48c854eca93a4421d101328b0479102bd5b0f46c104d74d80c02cf903ce4444b9394ad478ca340953bcf52b4a53986e18408061334a4734e151378040f4ef17cd33a4b81309a169301012f340d541c2706cf33dc86568f40c48c14023548c14201a54441438221092a18d4c4cc5d5089f14d2e480a04089e36c3d4b1592415f0dcdf4d05106d250d8b32c0ce2b0ff3601f394f0474ec3d12d12407030b20047e075544d9430c15c11936494da328aa164242886649c3e0c5374489919c1617ccb570431090835c621290e380642ed381b07010121218bd4a82d440f2428be324fe52474498f72654813c7a118c4451190ac9d0bced3bce952c5c5087f515093b4690ed1b4e55d4ec113181d1d4db298eb5340649d3c0108332d56374e047cfa160fb240ea37ca72a5532bc441f8c55091a1fd0f4cd0a330e31a831220980614919075268a8284ba2f097470612c4f60b0bc204822386712518154d228d1e3284b0d80139d231752c29c451e8934a11d294fd0186f13c8b2ccbf304361904f148283f85b1f8e6448134ec570a48f12c2b538fc49c3036d27488d129ce1554b11494f08c501343c57049561200f1344e5264151209535070323e0565707b4a83b29c8a33d410b00d2f44c0e4a20dc252351f0dc894909120821084292151101c154a914234780494e51837584650847d21d3e2948414d4a13ca6020c6204540d8790b106310174b5602a0771c53b07547239440d89021439105583e4345683f3805a078093bcc90255a1e10d419223ecf80f0ab4391718d3f400c8014b73f4cf4d82f2b4261f0c21c0c74249c2186351481098cd1bc874d02a1005203896074761fc4d2296131c1e284482c52426c8809c5310cac318053400234d162115050019075423a42e1602c4fd4b148a141c71184465350736ccc4650412cee1b85e060e21cd40194a31815e2908d448af1753a30068470e5171022c09b278d414cd8465391c8dc498f13007226059508352400a3b4b43f094044d64646d1240f5311343855279523d4c30550338c47071152184a488dd518380290c328585288002840218b652c605801406c5f40c924c0de2746b42545244ae36ca41ace7521284253d5286a1f0200c00b550d9404bb35d323e8b5274124f033029314881c3e4102611c1203a49400,
    3,
    23,
    5,
    3,
    0x530e3495323b12646147341140d9081c0c62f0cb364bd384ab040b9288901b8691b0714c46b508351703f5941c07005364f42794a15cb14e93b484a852c805647834cd0061293f06334ced3293f1c4ca070ea5613830c11140404e4f5235603ccba56842101191d0fb1883b095181b8fe27cc0260a43e14028ce82d0be4d53e5093c17cef3b13938d31410ae160562f51e318f23f0995381956c432d4651615611828220e2409161750c26070241284d0c52e83a2b5482e50e25cd123cff4b8d80109d1c14c3488a4609b2147b5987d584973bc834fc865094f02c794b48f1586002c4b1ac5f50d1c4c952494dc0d0293547a1d482194014489a58cb30380315467534af2e40f40813364933ed11500740d9512b4e91c55b43834099074d02a3d104400df595131906c0305403ca92f4ee06cbc480d9188922203e3692c15cad3395312d5e138853fc1d334a30ec14248321885544902400a6514150153a1c02547050289372140a488a2560610150f33012468b64b466350752ac811c90b280f84a41e3d48e428473288c294aa090b42f4c3471441a83c578d6380890f0452a0bb3d1581d8c218d1f07ce421c5c520a1464ce25c1f11857398f12b85b10c26244643a14600c9803cd4035332b84e4c4bf2f0d73d15918d0a1847318110521663f04a3b45845c090b0390ec332184f2b4203646f0d4c90088748d23114e6244d249095170b21f06e590082980e0e9353bc1a0ecf32889e521094c4461896443c911ccc805468550c73d5412780d03965424cf3a5253e85a4f838080c1570de26c8830c762b5490442d4fd5a2b8ac115303bccd4dc0c1a0fc500061d0da4c8f9548dd38031110370792b4007c4f905204f00c0183855d3392f1207f360962e0941fc2716c4d1591b50945294480e08b48521008841a1271d9503385e4994e1f45908d012d02246d2a0a8e10181632c9c2a8c415802275620d163514e05741b41d203f4fa1e8515402423d1a2452d191153bc4151453429610b00b1149f2b06a030a04cce71851d4d0f74482e20c230c45d2bceb4480703d4b5382b2903d5911255c4c32c360c9243854344cfd1cd17008491b95455906068e523cec2790d0c06d290a719d3624c44549344047e174f64e08d2e55c0fc043f0db02d005113d10c171954d5392e23d03420b019cd33c02c249574a42f0d0d5440b8294211c87747c7239522304103cd421f86251c522d4cc0555f1b8301cca5390b5375552ccb74e400,
    7,
    3,
    5,
    0x498f3241353c55e219503594c3f92e2a0d40a50e154f43dcb1274d1370a80489f2706f36c880840e5a41d300154a43032cbb040b03388e0442754cc7569432011f4185036968130a4558fa2ac71031363a88034128364963103f2796a1d1530050c0a4602d41945ce715c26450160093e20c0a04c625386507cdc1b42e030e4074c32cc4f1642c3f547050a12a4b43a886350e03f48d23529220643444b2eca33a07a47c47110ec189200c0d8329564cc2f208be1d4b33fc891d8ea068143242a1e06a05d5b518534d0cd35d1e2f44522558060e9068af28cc24dd57070821553835c751f44807caa0b4132d15c0b5150054129cf62e44a26d1b45d2151cca354c900492255344983841cb649d2d3bc4c0391a4dc5740c7b5143c54c411892f2d4ad3a12b4a4903a4520b044285011d49b5510b0d0fb5785d0ac5e1e86c58c9849116408d71b4fc0493d548bf4383557829088491a93b354da3b48b580d2160a614c810a0032cc061a1074645118070248683e06945cc532c562bc01184ce0fc4252ceb58805028931dd0d31cba010e503cd54ec7255100238c4578ef1b8371d4a95055d028bd1e4672ac1b4ac461595206c7f2f9221982d10c084181f2f0c842c233d510409454805b0a47e4d436289122d42256c8a19d603b0ae0285c338cb19c280a15140ccc48c0b1581c1a07d20d5f59d4945163098122690821d26290210f8f51514e5407452d14114ac3a1310a0972ecf056087110553f00c3e83b55434310c11794853ced24466574104b4f70f9544f4630a94443524070e808007061131a020294de008851b83e301394d4a5414792a84e1054a4ad272a4e21d91749504420733288356cfe1716550043274400b8d32991856119120fd20ce1154391d8b24a10219cc037c093144d4c002588d9094d6404f14fd3208025249112181e1fd060995a3983d03d3c44cb92c9091f8c62a8764e1402f4ab3ad1c0e4b81c8993ed4d5acdd2454b505660742b070df2b4184680f30d2308cf8274b556d6146c5f40c78464110490519559228330f49a4a8541a89d040bc3b8a0474e3484ee3507c10c1a5303219c8f5348436c3a2e94243cdb1353f270041f53a4a0d0474313ad250406e0ac5a51d300c4242480d0b50f3806d26c583fc91495552f0ff3289e31d69564f232d62469373047752c94178951cd031f0170accf1cc9c0a8613fd644514f50c6b54059240e613d673a8a70cc8c1511d25cf90a9462cd2c4692a4e1333e8a2528b70a50a13800,
    3,
    17,
    0x498e34cd5a564f715d452592e569304f8e4020cb098b8560b7484a3178ac2f485430a10fc651d85417c0b0e85f4244a404012acf44a8c04dc3351d6755c02308ea39cd53ccf94056a2303d3550129c95398a84c1650c8194a4ad0e87f0a8f6108883b41123d643a4210608b1d9084ccbb3c87a2a8af42cfd2a891205560b051344920c0410fcfc4454246859120fa59cc505d4114d3d4c0774bc070f16329900320ca1d90c26cc34dc4540c704384d1b46120c37210b42b06f488ef15509214be080095a840541620392b5b00f4d907505431c0223cd39360f3319294b94f5ac4321c830d8e64013c19c682709d3591a4b01f2e5050685732d444b1281cd54295100fc7232cd6571130951956081551274007e04c76298da42d170e0f14ccbd4fd550e52a14159065584493603147358db490032b0992346b4f4c41914b51d2d2c469385250f4745105d3c8231c0e848c6c3c0380e09b27ced0202c0f8272513e2f45a3f8aa298ab3a116274a23d4c95600a204b61f406544ee430151384833c733c52f59c82520a5474f8248b048480410a62b0843a89709c2408922204791ccc228c893a0d84d86e0c442369310e91211524054b32791c1353f128041a03a2b56d0d4cc588900d8ae488443481b440d451c3f0e14d3d94e2403412c142e8e5108ec3f05e04ca025c2d5693448d35418b15b86d42c965b45b5b49c1b41a3e93b33cc611503500c133d0e3881e4c15f080643f9460b47c2b0b53d42b11515544f24e049525491414c0541c068935148e21d48118dd2ac3928d5c3110f1884f4c0253ac8f158cd4f91439968128355a121064ce4e81d4984b4646a0584e25d6034d0a210294c418334e22f5110d0d32441054d6b19c7b25d5054d23018d7008fe0b43e580503a91d5b13a574d2084b9170281c5060948d0914019d1b380e03ec632645c0f8c8228ba4f07859553208d020c3602c5545d5e538b226808470cf175021b0f55511e10cbc3d4dc3502e3e0de465333600c100c7244310c0261a830168eb40417524fb514672dc1353c3c2140502d1f29d382d40d4849f5088744d0b4f086344ff26ca9159514b4a44ec2f320a7274523d49a55cbf2c9614dd4a1815d588201a475250162a066320e71984659c71154e91500e2a5200313725ce132c3b3806247cf00515b1704746cd12c50d5796c0e5044c118589320c1261443200898218943004c2742a118533ecd95912c3c566108df421690c5523e48c11812200563588a1d85846060181574f89e30c7d14800,
    3,
    11,
    0x4d0eb570f61dd141956502d505bd214c8cb2acde50097224a7508a01444f168242b86831c4e3702937404150131152d194a311d2c25c952e4085747b0310822d2b3e46a530554848c5855356d03450e2088435887d10167139094843355d575615f5885158ccd3980e29c582144b2c56b344fc50ce7574e019d43328540bcb1560f5318401149c1886b5b08a254961c4424a86c13c853dd1a1dc1742070460841f525211040b16d16c3a1ecd44407e5a1562e518354022c11c09c6e479622684a5b54250ca616d3c42506494b7340ee5bd5a048ad078ce25cf9278445a84d5294a12c0a37d6c4091506d194d446450c305c902d10d2105e2a4321146d2cc73160522ccd226cf40ed0e4803b224b600d5d0fcdf4e8e119cc555cfb408603c0785b0c74d8891d4bc59c7c508d7101705483614cf14c4395346f12d1e428b247c1d448d60d13340c665188e300dd4f0b53ec01164160f87f1c03405148578ba33cea4e4fa5745754527225593243d02d133a517099610e50c180a91f96f39018268263bc5604555394ac02d440c8ef3150b40c494982d530dc174c04c5601194b180030c4370605c4acbd0ec5b009364b0be3615b500e94c4f32949a1091d16d5c255381d9394c4c22a8b3524f7444c4068a84f0414d50f3c930588760d493200d53fd3e1351104c2f210a11cc985a0271c863055640985f3141f459324342a374ab4206555448505122b8140ac20364d12f54c2f9665113f388ff5c4f22103058952041050e494261581e120030645694e54d2f254451e0102f8bb5b44c400831601e0888b1a8474a40d57d4616cca1a1493f5243bcf84b462295312848651081284da074752fc5a1c8e83400c1b48f2f8154bc693ecd0384825749f384a5039353b4c603861311105a85d4401a4a0740e51f05d693947a525411e50018c19458cf5448858d543656e5812919ca2230fd1e11b28caa258c915028048312f53a284ed05cb03a0f020c724c53712151228b8540803f4ae351471ac05370775256a3f9450bc532dd34004e515c9b510a41e5224f4711642116140280e6034af1c9680f95e2ec915810a5900912838500125b8925742b3a83c5b40b358250c8b400926530235bc9e2112804c073d8501393b04c1b56099268bf0c42e2bd233a0112903e458db3988d0390108cd95c54d5b8b95bcec4614f5683f2f02c0f8790dcc133cd851467085164d0fe5b0350f4e43749d0f022068cc319024a8d318d2a10cc8399074fce32581c4cd631500619c0f52d2e048871353d044594f000,
    3,
    0x2b15e47d05025233b90e579340e8f64e4ef418ba3c4994388f21c9a378690bc502444d0f0754b43457c232c84510d0a4847f4c9500f928254934f4054ec1339d1a2f4e9140c6398de4d0d81084a318601012f1951c074ad244b829d430847c578c3450880dca03dd00014964992b084d4424cf5c82e33cb34f91e2480e4850c49cc50c4e341cf42e0ed2444704c10168ee3dcd04ad4e175213c0c00b420524d532141261611155c3f87a5947d14894184ca4d8e8110190c0063a55a30d602f106455462d08500cfd1040f1d11d33c6d374bd1b4dc2e1141856d51c572201731d6f3fc0337c351390d25d2a10966448cc4e4e412c2803d3c4e101301574f446550d33fc3055d6e24958334822b05c35031590983795940ce64c0362b0e13a85b1942b21cfb3d80849ccd181264a8b24185e4c8a94a4714acf017949494be148fa4c8400e8a849086399151e4dd0cd30318d11b47e3f858268725b8e01802f228b74b06f3f94820cc14f8184d4f21792e4f87b414fe3310b4fc9d048434692c0604947437354a70d51b290ab2284e1893f3e16a0a44b1ad6c2c0a308d67480fc430ea2808d4c4cb3c93a3bc9f4b45423c445653d0d85312d4a1546629c803a88e3392733c5214d443f4163ed5f461111d41b338bc0b8144ed1757965430703c16926c2d4196b574e75a40758539310ac455455bc683083f11c6b28c4f461205b8594e087418ff1a8f74b147118270b5522fcb14f8411c0d70bd403b4b0498972c4eb4fca43a43b1114d1f14c1153e14c245a8a14b964430560753716065428b4378a515432470121380a418380c131589725c89b46cb547cbf381182348b024d23b13314542030a23610f28529148222695d55519568815b41c2ec9e03851540c711d08258611bc83324e55a0f9480904142a42848480a62bd5b1405a564b6109621285d4b08a2a57105cd64301f36525540da0ac0b01879110763611f3343d380f5414e219474054110dc262413828004398622f4251192457d553a01a484290c91056caf581133089508cf85ac0225d04198150a4c43c82127c4c3e55634c6340551568ce4744219433349020913b230552cc3c57532324d908caa3c01e4dc09574c92d4f1404bb22d2d4800c4f5092c4843195348136458ec3d8f3075074489159c0d2b86426912168df4f54f13439149222e09c044c20e473151351a87833568091701fc1d5c4ae39c6e0d48918c0125c3a59c77154b9214672b4db4e85f0506a04c3e3a503439160c02c4854b4008c4bcc8348921386c4a56306d5459c00,
    5,
    3
  ]
  | 11 => #[
    7,
    0x295761116531d4733d3714d22100b92812b32c8c4506a594ba0ad205bc69348f557861024423902747c400a01b45d660ec43325644c0a7338d253cc300434258fa574821991e3d81d32c1807caf32d0b3fc741815d5856a45c932f1611e06f5b1721a1155343e358f70a0414e41f3f05c3089a3d0bd16c923c859185594d07620ca55753b301273694a1d07e08c2a11d4c1bd3505c49130b65c0b7298db4c0970ed1328ce11493d5853e3ccc50f1684a15c2e40825c295ac6750825034770f8cc1912a380cb4c8e05c0264491d3a0e807562300e24095a188382c52c0f0ab258c60ed6d09028268453887341d0009091058200fc9d1604d541504c0cf0c542528be5a0632d44a08c6b2c4b82ed335380916d0343d1f3c43c2988f138851140a1f50e21cfd0b8392a89b3490f47884110d5218dd1188e1c1455c4ca3fcad3348a2655f39cfe4e46d4d0981802f5a0cd574e9414531dd5516d575b111484552312113508428da435411ac7f48c141dce400d040c48d0840d440780fd3a2a0eb384484aca104cff0500b1900e2ed4d4642c4014039802378540f0682194b204b03c506588a00c0652cc6042cc84e13f5b41a158df40d522bd4f16c99444dc5012f03c4c420d8388d1598a2238c23680358d0752cea3d8862700c2fcfb4345e479363811b0111a4c8711801c1dc2d3f1320251259444208d424446260e7305711d0ed1342b4890a054fc0f94311cd953975160a353d093c8f2578ec5acb30e4bf3d96f130830ad390ecde14956028c4258ef19d3c1d47c535582152509d014c8f0570aa47d38298f31ec6c230512f8951710d2903f46cf83c54950c1234534491513bc725108703c3d0a005548c1339295c1532396c56cd30185d2208107cb5454f43b88b4250249d23254524e83738c21264d7330662dd283f0d0375632444f0815b4200f07d742d14432ce52c83504524035542301526518209480753126c641c5304505a209460096741cb45c40626cf14851928c705102227089158b22d41010011484b10689e05d6914c4b2d801120192a490574881a8ae020ac1950c3797348cc703c0424c172f4130b0d60a8bb194c90c8ee4180735c75568a4398e3120c02ed705b926184a63442e1dc3b3cc580bc2441ce60142329c9f36d162acbc52c3a3c847520804d07a0909423ca80acf601c50344ce0e4621489c029601cc7d0e8572b830164a94f96b5905f1411703079278561b4161f12d31c312346e2a14e4f4965b9145b4362484e4e56e4d87b271104085b1a01e48105560f951d5e2c52e3f11c35833050322f800,
    3,
    5,
    0x4b962039743d16823156029052895755d260ad1d58103574fc5d0e11185f4a1025587128c622d0820c4563940a42c910f4951492c29c39545352e83804ca54f42125c8617c655014f06410524a41394208cbe584da249704812f4fd50304170595422080140a75bcd0480f433d2e370ac4b9660c91605c295e4bf0a5414304f1b03103cc25d8dc34c9701d2252845498ef4386d1ecc70c0d94388e0908a1bd1542d7341ce50a551548723c8b85b53c54c8f4a8965042e3606f2bd18388522f43d5001d19432054cc0e90a0244136092070a6308d52b11a01943194055a8e74e85a478d45809e588e9278a136c371d0b9250bb29cf6560361f95c5c46b55884044c052c643451f5800e038b60e11227c041d53a2a4c623d7908d475cd451fce014089084d11502f1854d04c1b08133128ed53c933c4a320576354ca3f4675c953278134011b4acb7195584180c3114a2341806c42350df2ecfe364701a9314c8440fccf17cf34e01e5b83c3f024505073c866124f82f1640dd281e04b1c96a4b03f54119168941506a575770b15a100ea510f10e47d4ed3b4c86e3cd49040c9385602fcf057440435325089c3605c0e85325c260d8b3228af0a504458c34085d04c1f5096e5780f3dc333407408c58379485a82c0955e170c139c49230881e92d2c8ae46d17579105c94c1747a4cc7834921541783348355487584602fcd6584811bcdd3cc340244d3d40b2b95b4b4fa4ad083500321ce24dd092852b55827290122186c4410c1b9134ec2313014320d20d8ff4bcf50f04a13d59568bd248250e8750b8150d95d4256542c5921d6d01868450e63809d430e3565014883b0256b53d364fd0e15c7c48c1632d2402485081110dd23018790bcb52789a514b21b030568ab21c4741cb4084ec461462556f510bc4fca95147e3c42b4e514324f2514631dceb2a5380cc7751506140083948c200ee4a8ad5a90b16569488223f555055344193f4c0465a0432a0ba185255005106cb15354e1a171548113843505caa389394595f09c540341c481441c4202508b0245e030061602818c192d43e5e8500cc9914100234984392a444cd2493055c02244555d0de1d4c51d809318734c50f06cce018903fc762d07f4b87b57d3d36cdb264d7390b0065372c82a474a055d673dd401291e0d5203e85b07c9b0042d3008d15d52280c84a40d13cfd1e4015c8694f54b200d85204c48457134e85001a5d92747d633b4a8464075843a1f4f92e8d34a44e350c4410481ecfb20129288e42a53e374a25e1614dd0d33cf7341724b96c039751f09f5591c35c61378cb50000,
    3,
    0x2bd1a2f96c1d95f0cd6f2a16230d575910c028fd520c65a8be5809518c732f8313b05b32c1b2c4091d436074045e51810c7f1b4bb310f35203d4581208d070604f095291e52d3f54c194c232d71391745e522428850f8ab2b427124d1308dc398cc1f41e5645c1ed7938c3e540381c4af378a818d334f0475a08112c9e09d760b91635d12179683496457caa21065308f0114bc034b8438402900d43c6850cf10884e2b55a12d1027c7d3fd35255780cc772c49102106130841f566450901849433c5f491370105d214371a8342352c1ed1d4d9534215b5bc7c120a6438b34bd582144c1294201c9f1b5401b92a1a9472ad1f460592fcf7544e45d02b0f1614b44b3256e1a03b2c91538920514321507b0e408394424a06a23926474de00c55299362cc165393914428078f94d8e934c491140a0a47e3e4ce04d055d8b9304235b0ee59d315b8465bc833953829824544eb2986d03cca08ca3424061446c2e01f4057b224990fd5209c333893c0f8b1590875545040002264171e8b532d284148c15c9824005354225240b3e09d1117232c88274a52fd3e500630fc0748d2b2c0e31b8db4fc20394802814e22c86328bf0380146c780ed652854d311232bc5e17d1c210f50184129044358a74a8f833c9b5c8ef1a0250850b218ae1016a5c4fe5c93f464e85c4d44b4a4494f2411464450e0cca0188583f44d355040501d0407545d275996d0900c3084558d21209144910a418cf0606f5a030190432e0d05095d5591e2e0fc3f4700f82e4c4d50f4760a05634c8a484ea3f901365630ac963c55136c14128b02b12e594715a51325039374b2264133082a0994b0c932005561b8d93755e064970a8ff260da4c88b280c1580c75189c414d7150741e86439d1b3116b048c035460284df1d8484ac3f4e0353a85a358d3045491cd435d8102b8dd3a82c020893392555021461093206702d174fd4f4c0260ac72470512fd034e90f340541052f5a954529453350d219304246257ccd4ece11a46e128b41281a121771ac824c88e3e8663f4a9450f44187a57924068d25bce20cce65bccb4995941cbd558fb0217a454ac56cc44c8ad5ad700640f5389a594531a9111902d2a02f2910830cc9150b62994a4c5753ec0e560c343c8f17457541501f4c8558ed4896918419540292dcba598f6510613d01c104e53c13a1b0a2319674f1601150021079361025e4115cd731ec4a32c5249d415f06b2293d519482895c0143a10c18411443f00309155444a119ce7078d83b4e0074ec574d64693b418fa5153449015120930203c594921d0b75e8c5465192048d2ec6919000,
    7,
    3,
    13,
    0x5bd1a2cd5d5853716d213f51f5cd490cd731a8a1428d91b11b410c80889a530b32447542ca22a05d198881300f2b88531c4f3756908c302904d2d13a454da578430f02211d430c94109d014986705cd535ce053503190b200d581c4f14f8285ec5e0a81d1382e094910145650005121644592b280712c48e554aa2383d4054f05c31279383408c0797208803210341493c0fc173c4c6415534b4393c827598694951549d7952cc54a8ff09c7d458f63b00813d6f5480738cd44553d110e35bd3b430b950ceb37d3329484339093ecfb028d03456752c63090461a56c4d4165e93643d0c09d1136c025a82a414f01a5714556b2457604836374980e8531514d5f41f5f06d2bc3b3f10e174d21a57005160324370a88d349344788f2e47c2180b17cce2486c328ac4d4bf148405fd423c15b599541bd5a1a93f0d0923c4681285f005234d8ca270324c0d65c0ae45c2f1e80e3bccf1a890234414710d2911c35cb02a96a5fcaf5cd7d0787a205294c17a0795957004580cb54d2f2846f364dd4c5181185b4e81c504c3088df2c15636d741e894414e63f96619d3e5a49c194c93a8c13ad510b4e429d303744e3b4db0f05450cfe364ef3d4515f4ed318d758d2d4bc7b3f0e1334790903a0950a140a30d4be5a40c540351956d0c0132f127384c23ad324cc3e328f75a10f4e49750cab5589e3050249458009001b925338744ec195086639d2a1c84b22cb7484ad0c4fd2300a56965064d10811338ccc2084c0c46e518f43994a0ac7e419550c9635091d1fcb41905a474b82b8092f4c02142d568553ecea301071306b11c76025173542c510bc4008127d280b45c0440d230124116219d4b318b63f1123e910040263706a4345246c78121042e526240a91a17746c832f4ee104cd04cb122d751c5220ed6e121053d9443f8ba184e73246021c14434570c4e23d08a400ec03906570a84e9404106101d4e4c4594c89b248333a4653047f51d574c8822a05005568430480dc3c01935348bd2b1162148036021380e90d88b589140bcdc300963c96116120054725e0f524c241ac991789f3c81a4fc29458d35992e5c815410253ac8958ca75e0f84fc0116d7c408065a90b07462254475e17f228645d4e52d0a540cc73f1081b1782e8730e4b542cc436d1e204a61444a4cc9d3e4f35d4700bc77408a44f1245e5524f4d81441e1e023341392381819d3158c935ece83755e0ccfa429500e4f23dc1b148a03e4203bcfc49c425555f388bb2cc1143010174385b8494f1482a0f90d0444112c4c84521895174875d17b0fcde179450655c0943f4b82b4ad4c0a57e431470f5190854622c864c000,
    3,
    0xe5600711e2356c135563d9792450f450be5f8b0434b4114f60145a4853734cc2358671a02e33ca21444a57014069085d5442741204cea384c03ad6f3fd3e3e0fb0189418515020bb3d4203a9511ec3e4c15d0d54e5bc180d040230ab138a506d664f509230024bd7e040e90d40f1a8ef248c83b8571c8514f5770b5310d4ba389120a93245d235c8661547c4d8445d881331525e554414163bc7e048794688c1f4e62c8bf2044f3786d304da054f53c064088320910c25d18164840902b1016e21d714f0bd400690e15035d3a0881c10114409802792120850111195306f409421e0bc348fc5bcb33715e5b0a13340a350534d0db2a4ec190e75891d078a3260232acff50965060293b90a129381c17a094885a1063e425058864597b4248b42043158d92c84705d6813438440893a83b1d14632c9c3742f1b1480d4f85f88e0c5760c021078fe1e03f068561895555008458262b55b2a863088cc25ce80581f578ce3ac284bcc538d6b5dcb243d7d1584e0a4af1a90d541166042a5e46a498993f163464c15c4ee3449033cd5024aa4fd1747c7f5d8c908831408053f4b757cd3604592241d0353b2a95830c174214139461305720a9055300d4354b3057f3b4ad05c651e91130ccb01cd63d4101c4960585d3817c0654d369203247b53c03350f0320e54858123c920b95348c723716a234e3595263f89a550543acde170e207c5b395332b95a4d9593ac8a11d1b275344a89b11c76575101ccb9144583eca93505f3c4754143d2d8240993d25c8d2294c3407d508cf530b64a5642e0931f573378b8231611050e5455c5749f4b90227c6c5c4012d0525fd6709cfa4bd004b41951903229405ad4f3843719cf43a870188ed42d0b10175570dc2d8f73f54508d071f139228c62e0833600b4052b1e9783bc735f12a0452d57807231270916d12d430b482110714c9745c82c2148f0e04d5805c5e4c728d2838169560ae1484b478ac04c1e488dd06446094620e4e137135500272248510c3449ca73440e190d82946e420f3380d22ad2f1c5043a44813491210391cd621d0a85b4095e149260fd58c9e1d43a3893c100971a8450f9295c0425b92c160772f055510d42d43049c13024a62e524070415ec2d5c55759c981455f5247a5652517c9d28036310155a8333312e07835380e457c490e4953c41a2511f460d124487505363c54a1d82202d01304f9558b160080594740541120d474fca405d3f0b4c45112218113570ca12c1b100684b8b556ca04791a12cdf2e0d01e44c2b0605ecc34c46b30ceb299303700c26c06094f1199703f05e010cd26c3c054e0298d73611c600f21e8781740443c00,
    5,
    3,
    19,
    11,
    3,
    5,
    0x2ed6a14928538ec4610e1b8f2170ce5acb3308a408ca13c08e30c992b8391b81f0583b02830044321d0271000a37405121013c12128ce71383308d56554c231458069415bd755b8d642449435652f8f9514f512c25249630e5675314e51064601025543a4f97d5f8260fc760e89e1b11735459584653140b059223bd6d3f0451dc8b0b16c20d8000c5a2d0e30fc520b45e3b87c20c234d4690b00f1e50a0147521d0f3958349c914b4a009c3c5600e4050934d61224cc5c5542fccd3acbb498ab5693616c09599294994f58002348041e52a054543b11e144961e4115ccbd09cfb00976540ed4d82e55814188314c17f124d75191a33545229742717c58cf34eceb350b03b15e478b80b070574dd3205153c7e2592f5c94220d114f8800d44623d7228843334c45d0471e86b4c8bf161781c02b355684a4fe2501312d2c42d1523d0d394a85e9233acf03055206d1420c6247d48348565ad81374343797911d003707d19c9c4d04b50c211680d390d1321074ac8c004c10953d1692d398d827cc92bd2e488842c0d506d5d558a30915f0b5202605c294e24c4ae408971207452543018e408d85540604a89053cf101c5b549192390b57c3f3bcdb0484f2c18654c9a038fa5c1323e0a23e91c5353326867370104207b5d8e90493f3f8d22b1345948a600de14cad2584006c36198f71b4f83141b488c712842498980e51d00cd45557b319182fd5a0856417ca527c794256f400824552741c714946f088e00bcf6299102e01600ce85b0dc0fd6636d1b2297310d086194060d03319385590541c224c4864f05f480f40c424549592511f1dcb4038b73fd7e258085881e141123344429c2a4c44a598df5012506cb64b506349475317700c4c4c0c059d7a55c6847c9f3b8483109d5f13917c1c584775893a3816b5b94d29d705b4c3179312dd51218d944c8553926584b943c0743187445301a48d4d56e0d958425135f4733653c2341901cac1b8aa3a92b2dcea4486c5b41d2703d2694b05d8839d8241c551a4e12d13b109624b8a63a9571895c5284e4e420370925fc613ec2f45017545843147f01546260da0288857063054ba0d0890297138c0120ce6599043dcef4d8725f53e028a938cb10f4875fce5008b230cb54088f4b8353d0ee1189b0a83e054661b453088ca1890c541353c803399443789416cfc458cb49cc6380d04d0ff18c3839c4d0b4810cc834485d4f9494d93700c1528516130373f1550e857090411e14a1dc2c561501c169289534b01a00cfd1f00c61c294c06d280bc0f1600706a4d8cf38406300932d94c60d5b01495008c5510286147a4f850190781c8af420c811418368be52012140d3140a751c6e4982d5bd2452800,
    3,
    7,
    13,
    3,
    0x15d5009d31239823a573551353f52b5ad2f00d1d594ac43cf5048691a4f34dc6112c374ac0822c954983247c1f5f97e26c164992949558498b62b98b1c94e1d55529c5f040c360cee1f85b344c85887a0344a02804008d64dc5d3f0b55649216082274ce2d840200ec5fcb13004f2618318d48058845f8d42781c470593b17114d7b5fca50f4d5390df4a4de4d862298212214607c364a184591445416b4f0685d89808d45240965c0db4185c4b0d02642848d115c8ae0850e17c1b11d3b2491e1e1663c186369371f4292c95d4b96e0498153c461cc473a5331210b6316951cc2054b0578b72d4f02c9250514c5741161585005102783e0906346c10535081f5141357d3bd26035705e1382b4a4484fe49c493380a0511a10018518f41e83a374872e42e2a8b2371754d07f5dc0e5e020198300ec713f8605710f0657656c15064994f42f0885a42cd15546b5641e490b8268340217f5d53c540bf5f0581a06e0406d434e2004575754335865344fb22913098414cd2a5cc5e4e5874f48b4387b12d420289e42c4b3487e419150cc1a311025513012c7932953010724512d25557158190bc6f5991637c0539c8c1acc70bd2144445011273a96a2bd4d254511f4134a54f37c4420075358fc1acfa5fcc054d5b04d63520d758152409414f53e1501248856050332a1605b134095780802521cbc500cd4d076378c6488ef284c146009578aa138f94e15c3054b3157961cbb2618c510cb5f8a857d175a91f50c2c58c771e16f634ea2401740c3160c531d1091388d48951544ed3808e611392b56c519122103b178020dd0c58d0630c9012cba535545d96d498a650873278da19919248d33f0a7508eb1152c1acad40cfd424f84853f0690a120f70548a4c86648c9f1c8b414401470c95fce41e4d8184e74ad3d170394b47c1049a01c86065564d47832c1444cd25b1800c4850b0a9224a213561374dd0ecf2218e321426348cf088c50bca00d49d60c242f4be2a8704617a544030d4e02b8ca61d740448950ccc60c351580c0e8812fd6740d245e08f0500f5d8932d14a3d968401891383f0954912c525e0dc540e541d3a4942a4d4a30287d0855900867130e80d45021d8a2f86435d002cc80624232f9222fcb943d1c560ab240430c49c5ad7c38c745383d2c9284e4885f0273fc223a5182b51b08c0b578483e15a18105511773dc381486a2814722c4e1b5656104c194e93600d364546283c32cd93a82b2ac4d309620fc9b4a4f1174f64290d48d644498d484bd0d54023d3242c062c8915805553883014af1f972294c44415e460a13481d43007501044892e460974e9014fd36548e6408ff4006c4c103604b3221231c42d4749449120420e160c4220d072b1883815f5dc00,
    17,
    3,
    11,
    5,
    3,
    0x4b14b0ed53339281a5335bd1d5b0ad578d8160a8414ac00858178952a8834d4650c0531184a26840414091982f3f4a5218f20bcec17479120e30697a0789f471321080149cab350334f40a079385cd9325d784f0ce2518c299263705b0c97454cf31844c548fc18d8d4281b47d0b2d4b10b8b6150b42e49b25d2c29139310781bcd4408383d5584055162cc72404144067090a65cc545780f074032e114638c53f82c1b46033ceb3553511922304e9484c61fc5c445851740c2906e3043e5d02749cc12b896174763d4b34c84d0e10e540325d5883ad6b3f1840bc9e3f48d2d84919cdf33cbb3f8523586f14cfe189362918a198dc051712041d61cca148061053c4990f5bc6a54c744c8154346b43451119213a1813dc9829045264b76246c240fb430de3c8622a1902cc501301c4c0ef190712bc4e1051021088410f1454141c5914e42308527198134604454c304c1460102d388285e8bf498b25fc0862d05469860a89a58c483495d5fc69080e10ed344100b05cf85786629c202d4cd20499144dd4c142339730c52a3447d1b9114e130308aa3c56d030b03f56122d0c044f727d873f8ea535621d818449294b026464d319472465091054d548f5471230756c02d1b4d117130f005c5633c9d2b4772658e2c14838d5e1b47f280c33602148c8f5314c50c42545192316a62cf622ce042ca23e4c95311a3e4af5f15752cc21fd5b1255f6042512489239774d49715531224e4050754c168281675bcc045d594dd8253c0d005474e89c48d125d9034148a0a8ff39d00148d03f4870204f64c161f42a1c8024845a4393d3791f64d6f2350a19c702b8da1586126d3f3d8470408b1141747d3e3fd690302e2b47e10c5f4091309d641c8bd200ed435075e14a4a8633752b18cd94a0d244d162d83c09d08651651149440d544d18b154cb2452d4443d63c925757d19572014575cd600c4e7079764897b125243c15a2290d0845955c7c3c0055e94900d180810222d44569555281e45c2925943584683f97947c915d0fa6207330575634101846417c044318f1c8803c8460b8864d0be218e6078db63915061401e47a074a71d1561ec8e5591c07c193401238cd70540e4f4850b83b1f94f4b97e354ee0f0bc3985e5c1013891e3e81a380904b95c4bd522e5892988c19cc8314a90ac93068a4084555957c45cfd4a54e4314524d70645664541103cf92c8ae330ba52192254b52a40762837144a04193a11137240a32c1832184357d0407c84190f4094e54d43641d3b4648220031604394dd2e1952f520d5204b84c8223ad803e5411ec3a339501a8346482426481468d65b0d1364cc0b04b1fd253d8a13ac3f3a8353516e410e863d065305d5441f00cc4150cf4817f4f06d1587b0c0e232d63414b937d206502b5d000,
    0x1d1083696c02d210555c0b8fe4053b628ef07d0d150e75a0e91fcd93a0e31c8954084f46c7a0f83c60c1563033148f64346d421670bc2a0cd1c3346f374623a4cc040d81ec2b5e85e4e4fa1b91422c8911453538f8325865c4f34fc294118e541021a842228115ed4a1f51d6309305d5a1111f310f46412012d250a8ca3249f43968254c00416e0e54d38131288be5858925992334c74714f44084098f060c9424c76278a95d4202f1530580b58d546381a2cd87328c65d8e5058c92a98a54c464f57f48cd4459650ac81360c35d047210b43b55021d193c0eb5a83a34c8a0303863051284d03c128271054215937193124280d091405364a46b0d4635a0db3c0493887e369885c98d0d0b50e1420809803878610ab63c50260a6391702795b6058c34cc160cee05512275401485d0289b4a8724e4b920d7d138045888c089783b05a650850a53c1cd661ecf11054b4c515451843491040086250610916a1348d4d0e63084b0d1440ac7421904055555c10b0a8ed41552414640a83f3dc391acbc3f8de4fcb8120a31bd7c2c482490271b05664d64178bf04c0c1e41c24c2d5d5351e16b3d0a03317a28cb61dd2a5b4ac5f972158e42dc022583d1818f31c671213f0186c1d4705785450ce22b49a1710963d2b1f4d26208e6247c12c9d27ca5009384d81d5ad4340ccb3c83043865305711783b348fb294ec3b97454c991b06e5c4770880e01c450f079228ad4f93e119601084a20cb12756d02982330f75b41b614fd32d290ad5e0e539178b25140353857370485a8131ecb0534bd6109c208925a4222215853d2f5f90e5a0d53088841c555e0a82741e1d42f35d074180f4f9173c8371b4bb2d181424965e4f93e0d733c8f3b46626c2c5b8ba3a4173d56f609915f45257cf222979398ae3b5453f80a21d2d0590c1f18344c18348cf144191e02e15d90361273b43e2c06a4689050426224ea2917e28d065043605021628412903110d751810a2d55636d2c0a0603a9764ecc233c680853244c4446933218a244071524cd454100f0d3210dc140f51d47d3a98b0a0835d84c2b4ff458e11c8b71d4160dc43148326094765146381483785f1c13a1556111d5f0e5114fcda0c53d3e0124407f171494d11e40ca109497580732084e264580d5032b5695dcb3595132c0692741f6002559cdf1390f1a880450dd0605b45d51374871a07558173261374f926630d64c02452d5d64124640fc2a9772c14c57c4d5d8d1515163a89e5e4aa220352051b3d00621c3406980444e04110159c230f1623a80743d85358592d9341608b011412090063005188ce2511a5392e5680d114c42e92236530030a76154e410e8610c553d236387b65008540af28c14188c8650015057b1b1575d0401b4a45485c5ad1856c09081940656351000,
    3,
    5
  ]
  | 12 => #[
    19,
    3,
    0x545383cd801c17c441725056e42111311143755143c94664de3506c5184731c0a15c0c33c0b1944d0d4203f05b628a64c0a2624303f1410113b3502b190f90e89e244ec5acc8100f039c171318b050014248a18887120293c1650dc764583f449832a4c24b84a181154c445535664843340d493081242d36168134b550445633803d5587315c07655605e4b81ecfe4a021580ad56d0019c90168cb3e4c423892350a5371993919228c8516cf22a18903d0d3b45a1014d4d0460d9555bd612f8770e0744e96f5b419594d03b97d568100c4b428c97650aa530285f4a36504e1012a1706a298e5021323f95d03d70244b01f809190320e19733ce9530bd1d0ef54c364b1730d808558ac1fcbe580695f905281195fd1e14948069823405f12870091281451d280782c0fd3952f1d8150d411590b53b4ca4b8c108d4b63d402110a39c4935d862bd2e2d45c2882655c2a400963bc52089300e93f4f0b70c4c9648b1008a8444a0609761bd1a3910433c8b55154464184310e3ec9d3e0c73fd7a5bcba4750242cf35085e04564234d51a0f739d4e17c810812d1a02f24d854e5235c05344c02120f6264e10fce764d083153e2393d2444c5790f37c3a1ecd80318e24c3e240631e86e5f1714c567639626447a3fd3543d4240d841988641067301950b1431484f2f0db4e156324c3378b6240ab030a1338481e947510b334c55650cf33c62380e6535135d9791e5750b0822781f6484419d9143c91630d7124d2454a909c7e1a40e324ce1240d24cd64f55756d46328ae1a48c3b0240691033d3a61c71619885853408cdf3595b5d8274091f20c354387b3719352c7f415592e4ea4fd5a210545012b1e8e23f4cd6012c6696b2a11c25c64109095a03c278f1120034c08d0f8bc3017e454503f45925ce02c4d95051b1b4e86217b46004588433d4dd3c95e511213dc382344028517399393a4d3304f43a0d437c0f4c87c205784dcfb0b1314d8930255f0c0a709c5859926189030603b124da1b18d3e89b31c311c42211c390d981134c5481943510658c9f4549a3a0c00289924434521582d50b4d58c0b0e44ccf85345d1cced4741621c1e0b468639163415c18c980ad4c5098f3d88304c6f258802801c4a4954acf5378af318144254f43c052919861cd136d6d3a112400dc2fd294f44b4f44164153100ee050895246520860391772d81a2e5444393c3f42350574121901d0bf354b2070fa0b96c4ad4a5d4062346b314b927d2450d272897f05d185b8370350c4bd6a4656828c660a89c0248e535074987532cbb2d0c6415200498a0ec2561d872346d42c614c4cc5048f5b41d4314528cfc6582c234a42899662d334c0515bc1b58c4225c2e2b1526687d17ceb50456321692bc883c42d5e1225d4721a8842c13756d25428ff4a47918101110e33d8571cc00,
    0x4d942464fa1d50837cea1bd073548824cc8524da570dd0707b4708210085550472607c280451b0391982d5701d085952b53d05c921f4b411d15534e720c9b1c9235d071188f52a4211ed44368732e90f3f8e1490be4dc7d01866154491a8cd2e9570885566d7312940458705095d6089311931264ca309203f981570a34d8cf62434565134c8120645d2a12862010400d3610243b9773e196180a84349e1c87e598533208d610f23c4e511095048ae0dd591c0192e52e1e1621046d54028544271b14a46c6a25c233943656c0d2c10a110a7578652acee1d5715097a054d0528b0255861b969418df3cc8a22552309935f5123698f2d5496454142c3a144915b4170b98b60cb1461063c5992391b4b5261a431294033b061469025500a328cb0f93f1d8aa4595e3bd821240142c430047531081401673185f10d921c52521cad514f626429311196110d5e833448f1238764552c3501f50d6566c8b4a1544e4583c1015fd0c230221d17d3bcf94c0ef114841850b399565215a19880204cc2c8ec3bcc65e4420a85a0b82c3214d3c4d62013e5a07914d111246763d1a091145e1704f8de2d41436d9a328a44b41a37524125551482513050621793d4483f097365304ad98011362457f4a1631142b1d4c95fd6b2b8dc3b9100a98534d890e13b2d8bd52d224444c0e9500dd330443f17ca165c076395311d87320d4155480b8830811e43ca65781658d3c2044a0c8ab498990f1213684d265680dd7e594113f08903c9f118185e84e21947149040ad4b4bc630ac462d8fb2903b541803c8b611d291f558628c21aceb310fd60c3d110351684f328a5610e43f477318ba0594e3c18a4152f3f81c538e064cce388db5cc94374e33ec0e3bd1d1483e03c564582f474c52253a0bd941a832444a03b8ff5f95c524d21056c5816a1514556c624949a0480c5f18e0c4604c96e4c4b82a0725c0572605e04c20368964712d08c0932c06128d52850e0b86f3c46c6087f430a93392b234bf2948e2f8d719d2a034590d14f43851191742806922802011343d8c464486539902a4d85385b0b927651755b80f648f325d603a06e294bb61ce9518264480b4813509d8d0898337c1b370fc0c8c116ced45c4163d913ccc02b94359166508904507a13972058b744d882111c040e816c541ed3755cf024500080b250d6f2501e3f54c1496d2dc2a1857c5d415238870e51f1d4a2518f4624b32d15b304e653961355781c89d5913966d763e8132ad8c078e2494b91e964130d12a1381487833c3038d5f1b0d928c4b3b48c0289c554085e8c7438f8069323408f0bc5c0a8044319755d7b36d5159116135842342e509462706b208bc1b1181786435c0521837125054c10955103064980c4f757c6861c7436c402fcb56003863c5206c44078fe0e4af328ac63917130c30643c34400,
    3,
    0x30d6d2319a581501712b3c19742d3325102348fd468c81ec9a08c7a1585933c781e8620e81b0901440c1d128154ec9f5a4843705747ced0a53b0e1911497010d3a3f86d4dd3f610ef104d019cbf40c1a211831e0551399b64cc62681265d3d488e22296f3e43522d46214da541634a4f0038a95086f4f0ad08089464b14352d12030064173d1526014d270311053e49071020d805c602700f1642d4c1214d0aa149581ccf9610a1348925287e5e53731d453941c3dc544f8f56000102c5f280262ec0d4246e1a8c3238321d03a3ec405e888200e80c4496607d6712307d872019405d0d648e73280655179129812b951250070047262896304e31b06657d0b458a264c9d635625dc61674de5e4432dc774f82921928491034c172495935dd2c600b7128fc1e4214108b265753507c151291b0b21acfe2bca61ec632e885178a35b91438d5e3b4b6610f1318be20065584741415a20011048f7630a54599c53d0a598bd0dc4263c90324993bd4860d4e5895d271050e882245993dd0758c8340d36110e02d9111b0ab05d55050ee64d6c66ccc4d4952ed2a5e43c3f4d1539060d467488235900c638db018ea509475ac97488c157135355304244e6684c3a0f32b4d60e9243c90f355612fc5d1f118144dd1283b670fa38969010f453cc560cd40650c0404b2b408350641c87b509311bd1b2d989518ae470204f81f4d4d72057850087464cf4258a039595ad084d8b035d490cc253404705034324fb3a42b404ce5ed900c9711c841270eb3191063c0b3713c430d939d56651271254c604ca2257d0f4860784515c3919d886285b41d7c63c0545848074384517603144268ba4e0223a0c036ce118c5823998494cd5a56a5a00e2046b614940747550c024dd774708f52c98654561798c5b4b4080033e89e28c273184d124106297a4ece61dc6a1881352caf4f0536045105d8d325045a1223d95f3cd8406ce46441e26816070a41517317d382d03e4151f1c86c1444a0982403519120c41ad54624d323d8f3cd855c14b634b33c45a5d47603ca7598f660d17040f82758e1f1642195c29d960794028c4f4e9162197e2b48e568691a85c600ac4cc183bc8c4c8b53f8375f88d220bc644e936d674f91a19c9350d651a942255341a96b2351e3ecb901cd241d92114332217f4b08a2497b1482e5e50e429262c1820c195390c73a1665e8c9004441502c54d1d63574050285f1090a87f2498b5a1804dd01130df0ad325d5860283d5415b169414c4466040a505685cc7916d003492e628a00d868090703c14f2687330081384dc2f8b8548ec670e539cff28c194552f439534749c134c25a9395051c0ed6e04d20461155a8095dc04448911d4d50a1604794a510a8554f249d431fd131cc366002a5495742c2f30125268cb130bb044802505216c5e0e83f291125689b2045060c00,
    0x3d7a65d8705d6143d8b369425b10606d111dd3e49504570c6124cf118851bc82558c052856358322ec090a4315717d1105f375806146b4e4674ed4d104cc1ac23071105e8283958a5c9821e8e80c8c804922130ea571976299a35473038404952f31521274db0555437089054af480a45d1810106941c0f434a02d11315c661d4345c969310ee2ac8636cd01f46d2cc3547d014550f4898c14412549983a9243f5941144159c81208f2468bb2081e2e57053d735952c5380c288a60c0433d95663120090d35f0271a4c7164204b47a384384c1594846c3a49b5216d4dc2a0883b0e108260653c59113c051b0635c8832b890018c23bd1d0e0fe0e4e1089291b80d2188b588fa510d92e158664770a93d174a25105c0e81b3b07d1e8d80201964d63180ce0fd77674682b821354ab288dd314bd5b1836688a09c8e6357e1a061420796254a5c47c2081f2e55a394b733d660091727947664115fd5c3fd2d4409f0bd6e58003420e03349358d2a3b84b1bc5953123219880f41c3a4a8269281bc96340be160512657107c914880e3c9521cd0348c265cd46561092d5451584e0684f5e4604686a5fd964cc3a304a93951f4b13c038da1e9323f93b2a5412156a225685b84c6083d154882487b5c4081f5950e11b4a4f02043748c46340ac374e31f0aa091791d8c334cbf0b17c180a12bd2e2ecf33697264114274c1648d24b05215c0446cfb279515302d40c6e1449424c5e419271916c0c04d318d10983c164ef2b0b64bcdf56d26550bc514eb0a44444c953d515310010fc4a40d741bd4433d405e40625c9e378e44f43f501535a1355cc5d5195b4791800d3603c3026c550d4b8614875a845324b22fcf81719259d1c4e90e258c45fcca5c09d2ac764f4805a13820c8d544fd0782f5b15d174022456f369930a02c548ec07575334d500d9c26c131dc394b4b106c2e408980cc723ac2249d392c0de3ecd41c40a0ed7b604570190d2113a4ed6023916470b5418153300b2d8ae11c97544e50954e3c8a55685b48416449845986f2213428c7142930315781187e48d505e9314288c169652a15e2c4e6244b31acf60195715c54288582949c080a7301250a5001a45a381865e092095852b5761719b065892d09903c1d368c535cad29d331790c2148f1b4e20f94915cb944884184cd224f931474384e72b4622a5673b19d674472502b5c0640c599668d734ca3654780bcb40e12b4b519578481dd0a1d4f74c8245718e6413f0c9434f56b080750f0cb28d052902930810024070acc9399486555f631645a8f1060701809a4c87f62cff640172c54c2a4e931414100dc13907099374657f1a955414d6361624cc333c4f5070361ed4f348b00a85025cf44c5021591a5fc49598534503e394ba3cd8f038185504219512410fc1a0255741a3e91e22d4b63d0b47190398ed2c18d3c000,
    3,
    7,
    5,
    3,
    0x113b4b576439060691d12d61280fa588d2480d746cc640cf626cb05aca55fca72dc8f5603862084534390b4100dd4a67867374cc554420257c13c5f2386320d321d85706908058ab2a8a60dc9120ca136878581934844c44c871717d604dc58832634b84ad9a648d8438160498422427225245cc4a1e48b010aa5b91a0192d31c45194d41ac692b8e355d02024c30f40c358d32043d2795f06ca40890f654960c0cf300fb5d449620d05f11f224bd3ac752081c0e18f2c98502424301443b8bb1496c66c983dd0e044563c889320435b941549534dd306040f16052549334512e3d88357c6e3d56f54d6e52592144e02c41d5ac03470f50b54365d3f64d044f49414c8d0502b20c8504d2b3604d03d1e525453c19f1001156cf91c56b5e50a0c96d0458b54cae1590b50c0452ccd6503b455982450315977308534e580419992ed690dd5c5bc091e18703d8d2b8541f42d5d53c49866369604ed29559720e41205082330a92ec135100854d4d1dcb555c460e0ef1e0e14695a21c5c5fcc5569146887d3b00d138b94a87c5c4680fc361654b2fcad079582fd073d54722059270f84650568cbf0883a67c2a345480856440c7f630924241468d56348c8421104843329c474346c3a125058f03dd273103c0fd90308f21492636c265899b3d167138ea3513e5107945c2e0192c0ccdd4e4e43b444644bc520281498a194db611710ac725785a600d96393540cd50e4b35f4f15e5155e4ce684022b8ee5289f0519d301175e00b1940a08c611689751c9904d0c29caf48c2557d49271661943e6200727818110be604581f01f4c0ff48d233c4761500e3252863cc05c49003cd62181e35c063456a0f0c135101125574f550104c94d1745a44b3f819205346850d13cca02080178216044f360ed2f4fc0c54f3514c54c15470933fc7b4506a4d82c5fd195715d5b48e11d7e58d7f09188588a028c35179952e98e62c711a4011cd4e550eb460772a9794d4b75448123d8642131565940c0e962c176584e10cc4024301d031530742f596108e839062329391b8b43b820298df1ac9c4092f049375e11b3f0484f1220f45b07c405a918430de6494264cb223511359a04ed38155214d0861dd75464a20e0f41e9462ed70180234d1893309e1546d439656109b0446419473460f7308d15a0702b86f09981538fe3bd16379550947e2dcb1271132b55b338da5b53d4e9121606b4055427834390fd47582141516053a5218c0085d468ac3a8a31d15e605a2330290c51c3f92a37cb62385545cc7288a83306521ce64c9682c9090b97a58c5e2d41b5795208d6349d9c42562628cb6780515c5168ce71a19153d365e47a22c3f5a5a14709a330e25f42f4749d11c504f983468c22a19747d591609531920240880a9735d99e61d0051140510374dc6055d7b0ec8c14022098ba67ce55e88a2f0f3448412fd78304ec6201a23800,
    29,
    3,
    5,
    7,
    3,
    23,
    0x615923cda83217a4d5323e162541344d8de134d33f55c6207a1146622451488c428ca4474040482c5f8032980f4715816966484ad578b42694565446654d0380c241d04545a159c762cc120c419448b3265731ac1c14013628ee49cea128b1670cb671a72b42e138473607d250a349cff64d0e29c952d12a3854c3385d019514e8d63ac625d4915307443cc53418342d3713c4c4884f2f4264e53c068432c490500bc55d8d25c0e66d11400801a5a5474b0228822f82a431974e998531772511f34da0139246096b4683f0e50f41031574181f19b441650814d06d0d2313552913435793a0f12407b3d9a30981f4cd913251d361726a47c091102097134473328d12e06e3e95005cf2534d9150e5479783c92c39cd8579460988f3c52d4248e364c33c8836a115698fb2a4d40c54e269283c94247c6d054a0528e4568571802f2e0fd23c17660b801481438ca0e86f20052698373612e55d1851c9457cdc5c8ce2cd544ec6810c5c2c9011b570228c72e8751783b3a50a5d8c0084850b4bf518864753b5bc9b07c395ed084c19a118422c071280e139d942a8ed4d19d4580908993370cc078301d89d4c939500934c00b0356c2407732c33568584d8e621c08481861b45406825265844982739d2b2e44b5fd9f65c5a2a1755418a1587f0841e3503e3296f5a9966343442d90124dd679813793a20ccd1b15e3a0d50d01b230f518d0b5319e224140945e49d171d8ba6858e555385544020c055a5311e8f04b88d270c84cd163b5533086363c2337d5f30c9a16cef54576365a66352266cb73d9571c8b54ac4a3901a40140694e2428871ed6358c89589a95a4aa0bd363a9441b85f2e4024754b1787047d004457d46c98278ac200015e08403d294f1270298c2648b309231b125145590495b638eb3ec442487e0297e12828391481205046cf3254db1a549204c1590e03e46a0880d08c49201553f13f3b860050214acbe5216e3e98b33d805f5523851466d072d8f654c224a943624f84b45b044fe4a83808cf4634a8290923d4651f40c308413a4153217f1014f4f5645686c51d192f436449091c512620df1ad5a1457b3051c4f0966598816c483615d63cda6a459290c61ccf95819c58c6120c885b8a9299741dc7823d0c1fd212b12f401055dd4157c1d0c5683c0f74d4e80bc4e4c1036853d23024450b6218c93d44d3eca13148c135a442c3a69ca64b0af1256d11c2d2e8725693362969424ae614d22691b0b8a2188291906b4b4a7531265ec321351a2d4071619909547350a559c9c16985120165bc56134ec071024dc97558e328045308fc3a0993a89f600673e51e010ab11411680fa3bc555b5606854a6a83c0f8bb439952f0645ec20258105a120408d732c062ac53485a2220e95383d4117c008b963c355cd3e1058221d6139c0a064cf24d066596758cbd3d18f4e08a10ce711c9e499875602b4a9304f4795115642c691dd6a628b20358943800,
    3,
    0xd960271414d4cc4c56d1299e541440553557c9b1b4bc37cb34fc5e228690489554093020f216c6610037158150b0531b96f0dcfb2c40e2685022d933280a1acf8699922d0f118ca52b0a83e191390f6261014b4805e1a4290e9445593202061514695434bdab008b71f52b265100805b5a8771e05a3501033c600347842430408f52f92f2c94b394ba0a5716158952d7c40d163a1855083649d170c5735a5902106c2216c5dd8317981315a32dd373810a4614d33d7a15c49199622446d21423629521bc1c40d975843914cb10449d2397408182574992e1070986e6650d45c140410242484340ad0555b4e5690fcc621c9a07d5d3254f05d67640342351847809688270593b571083e120068591fd64348054212a314b84f148378bd1fce14bc683fdaa5307f2f05c6208f31cf451c3d264585bd8a370bf03801008a25b4e62b47a1b48137cfe538913151b5c565050475a8c30e054140b93bd0c2859f3e0fd240702356841d9605cc81f53d4b4e83dc312046a1f59a33d500684332890118df2b02b5b93c0a82f3b0a732d53289614e46410caa17c833f547494384dd19151a0604ff0588645c17389840557f16c924d4bb05075555262204251d33478ca499292fd8859d280341a074d2215940cd090152c1055f3dd1c3fca631576379002204e5c0f92bcd31a41624851030e00b8611c5a62a0ea250c44dc55190be6a4ec0b18b089131a00f01c525b8ef344fc4ed3f3e474125573cd5a2884839d1554cf02d8c234ca916cc00756a5bc4b55ce4410c91b9630353a06ccf5798f2dc6b155875d95e1e9804c5053f9322503b341342ccde3b01810488261a5364d92b46340c2a1240b1c558314464750e01d3e6453146ced489a205d2e64c33169860747d15c25100ae2acc16a130248cd009a85f0ce1496b324454e5400807e024d83b94a69422138291ac5d421756844f4207c2206265d243604d5c0402391a0603c1b93958936264852b4f72f54c41123204b6578e547d783549e668da284dc301a94b489320fa4141f1e18e40d0b1704a170193a0263f92753c965803520c281bd0f12ca00e5110d18d51d51474a33cd0621c97518562a8670657268d2d5980c18c12580b065c41085983f0a1071793e4942f4dd034d62d044138032795c69c11045384dd7b48195578134447b470d00c11d2ecf3674c55085f3259c62c2e0799d4f5a70e07156c79560d4511125448c620653a40d4508b019a106c2c681035786f5fc32135255317d54cb51ecd75241d34c1b2ed465ecb451ccb1388e4e599468980e15555d703ad4514ce3524575f5563ed1e48cdb6712266ca417154138736108d0542140072038086182d3b50444082268ab0e0d12414e0901e1a8074a44c060876243a199496302431d7e3700448ce76948a32cac36c9c614b2365424799b3d9216217747cc744c02129662343f6318c224d54d56e62c3e6091f420eb0d8e2068760e4ee3c8064109f210af18800,
    0x49cf33459c36d824d95e1757f328ef2015c1911a5f4e70acce098ab2088d5d81752ce32a0673a4a53cc4a1c80561c9a2941442d745650f0156806959281113d9910f9935713a4c4fb35506078f21494a05d2047961220e6065784d9336519a170494915a5d09c1387b0e4503c15631539329071e852680cf3c480065195891c658b550d5f3a9a437ccd654ba0ace02f87751922404a1590666a5341a43d4b97b6584f618ca6880b0842b545845c0e8048fd4280710c864e595049216242d5d838030c6440976406d3f882334265bd083b46926876178335f8d4550796713e4f47a10c4d3d4191bcd541da85e8b80c0a62012e6383a2a461199273205818488325674a06b5787d05cbe530082203604172511492654d40d4139481680a303c410fc96198741848b550df074b33559b031282698f55d9e2051e110e422c424a904314645412639c7e15185371005a4b71490b57c6537d2b629544b52a304570084c2c830338db49c294c8281708e1556b4acae579a1281a53f8f01a5695e8393400f4f00d4ed0e3258962cf13f14e2314f359182c48c1e0f744196218595a8f55fd4632c844b1166a5944d42f30d506558b45427339a33fc756940c3e0bc1253c384c7369021a0ea608c42ed8c408326b0953953526d5d00c6f07d7c29cf621816254d864002314a03b03726c8558d805914c320f848117384995c43c2dcbf44563539814a50c0502a5401122cb026d105f91f124461fca43dc6c1096d100fa4d9776011d58da237509654c50c9135785d409291182c395510e4ec588552d5120e09b1205b030af6b01d40c06588f4420d000d7e56409224eb028ac140a8104c3568b44a8892a10310ccc570e94d1554885e1182401186210d25299d3d4725e4d921d4416c0e3c53655988581525d42e1dc9e0b05c2952f544a705c122e9ab2cc9f18044271ac491575d0fe30d15420d650c48391a007958618733e925585453256f5fcd1591302a0c94e4916416c22d92248216003e271aa3a93b21c1a32ced0044b6846e1995b4313f3287150cd310c1c041a9444c23c051494942c187681312993d5d81330d473fd4b534454780a62597638a2055143bd2d1a85f0bce13e0101f99f53843400532fd713f0ee56d1b3c4831f86a5dce52e0bb4199909cff1f4de528fc11862110203d8546858e03d6e684013113204124488155743f139481f973238aa4dd6a504870497a66d4318cc8300253a49228cf95fc901210d2ccb6509014945a0f9646048f4701840d600c8932b87f2c537268ad038bd0a06328cc13e0dd2a50a504a90b84e3f175519a751ce23a0355e8b931cb1301766041e4094211c8a1a84041ccb69c9d275704fc473a15311d2c594030e905228702fd792558d5d18a588225816529d384ad62454311ac34260684ac602052356cda604b24483b5d0046ac9822cd7560235494018d661581f1fd983b41b0f5a60c07c0a45620d7d414dc0fcc046078045903118360800,
    3,
    0x9953e9532ed935c9520ed4330166340bf15506684ee4288b340c44d08e3f87334c3d4883500c28228694b82e63c222387251832170881d97e04c1c5f43b491022ac81204cf1f57f090062dd37358a74584341d6e2602c221512705b2319d49d10555484e40a6948d0884852421588fc4700b0f4e52f4980ac781544e031365dcd2380314a8f81c0793046d344a954d88010d6390f3419914d05e6b82a5752f379806253837c0e510de2e58f55c7418d6d1c11f6156837d7c4f06a4614b3f90837170164ca1b99946d903f8663e1192207c585852812822c294e89b3b0622bc543dc5a424f7158803a4fd074ac27c0843d7d2d0d1064995b40c244fe63c5817da50e876329411107f4e181231ab634332f856424be3252a208e3518aa629646a12968cec3c8245e95a0e4903647d5cc495fd97030f65701d2ad0c1fda40250a5c97b04904064f9679a70f464474fa5793f014b80d54e3887045c89674ae1341706c7b2fc61115a3678865e46f234e8448181115b2289f028a5510e9148ba38d4c510341100f45900034390c0502f99a0099f3c0203d176114ad1a1033dd441a54046da211d351dc4d279982b08510554368254642d4cd253786c6244645c090b4106912e2a4ef59cd70393a3c9180ed3b5556c340e21804f67d0d4d5565558407d473587759c424212d5393e4d0f4125423f1325b1670896f3d4b22250512805468df160b16a8d319c41049a8190a82c84a171593504513d864057525934329336855c1e41565d58099aa00c6b3f9711889119d224e11b3e4c32e8f10f56226cc50201a419655a8871bd1c3ace0538014d4ed5d4ff2bc8330c1b5307e214c7654e63f4603490963ca346c161615d641110cccc3e8e155d942fd1a2c19e340ce581a64151e3503f03557318043359b484b03aca207827004bb42c8a354a157cd42e12c4654518527455796293c3082b4f560214b93b44c6a10b1a0cb6b08f614531d88c25dac2407a4ccd9620b65c8961d56a4accd1b8302ec132ec84161775d520639746bd4f260b51389a4dc406b93d28c12620a0359893f8f015d723313007d07219314a8a46a4dd591504d53930173490e72d44b3a0ab324d001cc80d45c27c1f480070b9832c17a54c9452d1d0c5215b882635240d892508575d1ae28d2b110023a54650838309824e923688f56394d2d4da1a8e453c6832d8c108633a1ad364d55a83e011965a4eb47517454fb4b578108c151c5f0989c2316b26871024b43e43762d0f504db6114923852251a93d1a00d49738c6715065264472354a57c110619c2140336c550f0954bd6152cb357d8d37cc0699012c0dc194d81a0c93e03a651873c5692c89e258c609d553a414140bc4646e50c260b1162a093098233455f6745d3ecaf38c363b18e20cf2544a625c0d675124282f26c195558b5fc4426d5e41875645921a9154bcc25d9636b9263091307d8a3541e3e859044b702c9d124ea1550e1f451009140c5a16a0bd5583c25800,
    5,
    3,
    11,
    13,
    3,
    5,
    0x4eda34197333d9d6c5003258257d5255910124d246d03614d3150c3268712c09f19cc13501d41c393642f020034f535018da3210f08989504a4699345b522498f00ec78634371651b43d6f624dc35c1305d2818cfa3fcce4b53010186579202958c6680d245a8441ab36cd72701425c8016ca2075b14f86941c9b3c46e404b63f8b4674d13c14468d531096e5ed550452a599af0c8c23e18a00c70170ad21d3c2913d5fd01178865a9912fd653c8115d8c04ed1e0414e434b11592611408660a66618d518ff0d4476b9b53b46c480cb0e816364515f95a051a53403102518364e76c85f640f21fc096cdb44a84c424fc39ca01e0596a452684a769dad00d7c1a57f5046a60d7b6801b1e0cd480aa3c458150b34456742c75661996c48e224545c0af304436816a6697e635a041c9a16cf96687e10547449121101c6844956948335842709124023059633217719ca31b8c7529723a55e4dcf31c0b82300a0ed6664cf16d0500e59a3a8415f894570cc1485569d46410d606c4b338bb260f764d274397a4e88d6b83f0853339d7545ccf3f14902d3f63c0b1a0e5125ae5511a1a9022f883298815e0066ad81259871f1602a99b5c8562b96957507548325ec6028072610c91447a644df61063074e6445582f8b521951181154f9a75e98f15154571623559f2b1295385c6cd833158b3f4b227d2b331884ad9c35846429680f0d83e436170ed5d9232f8575f4770e4825ad715915b57c33059404648c3cc840c9436614c5306f1682a400ef3f85e5a514055924b0bd1e03439db055c954ecea041a61bca801c650dc674b4d9188c547198564c4378791c909035245dd80610d559c1816c4a2c8995c8a14088947197689b239c8b1a41210c66248db438ba558c638d8e69911058e151545390e81a0c83ad0e2643d6940444d411d90c3719624c6265428150966b55d6490656d3705476399a206d904085a4f1b349cab420e361d780c52c5dc016c8190c0be09844630bc474880802931d936847c3d16d2550b481054502402c1e43485274a9080902e5132d4050a0403114f3ac45170685a0174e03a2dc426bc305c54d020982b12504c484c92e4e05b2e8734847d170eb559a46a8b93fd571f539024262d8e01c0ec1b19452c9d0a81a23021218e95d03e3704e119506cd9e2a1382451c20c3c279174e83b65542030e4608640fcfb691ac3e42b5dc4f258fd3e89307d4a0bd3a00574114f55542c09d4b1a40c03c2028d705908742cee1c50a0dcfe1b959114bf6c4f64048a65cb05984d089a1014150489719d791788f3401f2dd5607c381746d5e16b2286b2d8251e9a96316417d5c6602d5e4022b82e659aa1c4070e89e3c4536c9195112f3f49251d16154ae6740f0250809d850651d654de0f4ca0253b0ec742956c04d2d4c13e470b73002734136670dd67cac4d50436d7d34c102f15f2717668ce2381954b87b3e90d4a861334d03acd424c224751f039211180e0245d310f818d6118435161311f5321647f3149c4b0f458ca528000,
    3,
    0x3015e459a146d910518b3c52a5e55406504670f851549640cb48c8d37467530873dc421f8415184b2f81b550811c01e4814b4c91a02c2731d7b6a13a6dc5534002378db0893c2fc485fd87409073b0993a90f155446a4175e92b5a8444ec1559c4f6256c605af0d8523651617dab65c74071b53053d6ad1062879205b72e975178c36442c38cdc404c1038290a17c42133540403a8840ed8d0810802cee6a47111122455553b41134c68341a9308206a46e3f4a321c142903e0f4e9060ff134da20cfd0d5ac10d9c2f03f1ed8a1990e639370ccb535d93558882ec8f3ad9010d5f3e4bd0799901d30161523717064558638be5c0c562dad2e9231cc604dd51695b10cd21685621791858581400c643d0c05ced2c40f06c652218323850260f4628f0538632780d4bc591c571474b3448b65282d5ec5814986241145fc340d0535783a458a661141098732f91d639656cd34268e657cab28093498d9530900c4b0219940687e660756e08965d4c2105a565826717242cd44a56e3f46f5246d2c92c314180e8570110a34d3f4594a1d8b70d5320e08e22813648123ece231cba394211084d1fceb5c928654bf21cd60943531c806b4693445f07cd55e44e20529614a05a84542545130b44110b3c1734d00e6349658d984e59a608fc0c0105a830498061e9593097827828698082e4313bd263c456559642dc5b280df2bc2e4f84c0108a3f1683ada20dcd72541c1b8cc56d606c19f314641819261c7637d880816f4844a59d892a4ac494431d11c324d256c362601f6052e489471cc2554851570b22f9b333d024d14e3cd8521c5e49d9b274fa5b0cf68091484ce29d4237098401531c8ad4c56b53d0034566651630d5b2321506302f56c782ed014145d608d3005842d56940437024044996747c3b664fe3b8e33041d0c0d0315b032d31678946717e5798f458b9375a333caf3dd6d67c0707cfb45c3333cf310c393d106334c70a8ca4ad803d95c2c96a4ec4918c05280c4585114147241016690542e87a64177494035982362da7098a20ad39429aa1653e640f6411274057d20ce52009d188463bcec4115b424c96851f49c7b18495470ef651172d8c04b57623d3646c2436105554f54c8015b0223718c640c20e87f26c62304cd3145c394a833d2442083231a6008e44c9960a9562dc9b4a8e80f54012c7d004c86014f3914d3a5610cd1b1b40b3186c48c6a4e535671576ac8c190aa5c82b3cce10b466300266a49c0849f561a5380f16002a31c61429385650d67da4080ea0d57410546428f90f120350862a519681252d5ae0815a0697f05809401a01c8a55b9485259e1c5a86dc9a3f4823dd956a89214913680bb2cd434b0a12687c1e9b60d8f732c705499d284323a8e7498b8530a44703d53d092d4474ecbc2f8ae2843c575792340a1f515579034f419598de4551245d7a32c7753c8b3a4e063cd800db40e40c1b0972f8a91b15d43cb16592f0189e11885454dd32d2d16cd13c4385d98e0b997318a7128f25dd3b2d86b31c1a4311e5e400,
    0x33d5e158f43fd5a33132515b417da45dcf93554626cd76ad21060f1481395ecde540ba1c467084aa5543e6d82b390966355f2cc1b1902c3c03461d4a1ed942318144c9a3740a5d0184657c5e1956bc9c3185e2d05b24d6f3906c234443dc661f559581a02353162daf0600b5d4245310f2bdae481985f95865ca546cb5634b2440a6150524d9056a0c72e57b588fc4f100168b1588302a40f5ec600c8a152cac184a3154cf18cd56e002611aa6b4d15b48629438500282c5335c01d4bd5c52cae325263092d44d9a69d0e2c4591b43d4b14f58d1b2d80c11d4023c5c41d6a2c0ca5fd14598a41ec8763873165475c4313353610d5d0e11602cd91e1194fd2b031a21ad836d8df554820c5295d80739d41110e3265b742c432f8935d0641256111c77024e7441152481a2fdb347891494cd418c31d1912a44d2acbb618054e8f731127384294ccee46c505d49267d722354e6149f43c536cd700c87b550f032c2d08c855c0f832c2227197304262e1b25c1a1180a72d07448c7532d6e2346211da742c0e3953a2b90718186224db3898b60c970d8cb12c810148a054b75c01f63d7d6984f281220645a3f9782f9ab21415670c92a10a49d852551a2fd7f639666714b6b0af09530481684a179681a813420190ad0053c6508f4d5025ecd439552625083fd0b4a4cc0883b1984c6b8dc2954c140470f89d390b31f06b2c5453c56920d870089b0d40128d3b3fd1e4212c68ce8695550ec7f154760cc9014da60512e650145190630c194e89e491510244664cc600c40158353b81e24c5f4bd8026d672e11f434c10d19341c614893458d991446a011281ccfe0a13d2655b6e4792b8ed22cec535b123511135101888901cd35dc031288b1fd9056123684165d9014203f148ea1a4ff6288c5bc5521025189352bdb059c231888d264d60f458519b6550d20ec6d164803a0391b4e42018e271772e8c8698130b19c5e8fa21ca03892f4d0a23cd540cd0d4c59e571a50258223d734f8b464d625f109478e00553e42857284886a8111f18d3f571350b04b0690f42a2cd564a85403c8e56c4963412175a304c414699f574d0311133544e0a4dd5b8bc4ac84578785ac0804cc53d18f624706bd2a50842600fb5bdb84f1202ad175f83a564a9135a93a9635e16d2b8f24357a540360651267499054632180d27c514c9382e11c09dad159253296c2742e3007c5a87e43c04410371cd881b976168bf4844a5042f299421f5492c59d1813f6ad7e1f07d041044959224d5742ca80a14414433500e5544e20896b224e15586f6d56532989438092b18c36984640b83dcbd0385d10c723b49501d43290f65454d0ed74668c42b8fd1110c591243f883528b93998a390f3064e64d85629c684d0be6910322017490f5630da60550510ab5311d6b8eb08d600e9751c065320c014d4846cd843cb64307a0241c2e02111898181b55799b1391844c10285640c9ac1c8ef3704b3203c4407127894494061bc323a86e060ce6ccc2214272c048191373159616d530b8e9378452c000
  ]
  | 13 => #[
    3,
    0x1b91103174661ba151ad071af329994d1ac69d8719d4a1a47a2a0e7484f8108d51383f2b8425300c0ec7223c3a3940617c34198d32a93515c7e6483357512260990b9030bd6c1a403504fc5157b4a95f1e98f40d721d1966c17a1f558378496a84b5fd3c59c846dcb206d421b12425d6b4845c111802ad5b1f878024532402c1f96e1fd096159c1d0185b082304bb3ed45370c528c575dd9a10c2f398b84f19b4bc051bc1b3f4596a13b049931d0263114b66ca53753065965451856744d3e9b013cc84151c4200e4241f5691b38d494b813349753892059d0b558dd2610e4986f0b53907c656c1b56c513519141a16347c23630c41cd8c050b9125510940b4440214c405493e3e576340ab09dab49083685412f85a451272f4ef2cc874103b1b5531bd704ed384d0165a02a6782b1cced101434d9814ecc1430b602c586ec6b3fd0d6bce4519aa1ed072ed234c4862ecbc66c205fcf7311481c4f120ce02b1920ec890585f5e14f04c045b94c64da61cc743b4d213063524cb0643e54c2e55d8d378d646c6262d2a3a0b543d986acc70789c47d641f0324f933164e10496765868371253799d1e14d3392b67466004ff5f41158500640e23f05537d593402d488196e8a0681941792e15d91118da11c9b340d76ed3d3cc4322c9602caa2451f1ece92fd552ac515797337d3409c9568d162ac7122d7c2306935cc00fdb8524566b5054b8b337c9f0644541d8a338503787f699022455721132010f458c272eccc3441d20db36b094628474bcba055901e08a37c6a3b1975851051c855d11e5994068d31149786d5a34e8461e5ae508120e46d5e5261a87b3d89a1804f4b88d43d560755269c4a6a54635d37061b4084fd40d71370d42f8ca1609e039a06a59e0e43c4e16f3050c30cdb444cf6895a3d5614bd5d064c31f46c0b4884e8c93ed041459f168381842455da904da24e1b60b86e155181115e2c8ec3a08c014c2260616c97f2a1772907d5a4f6608bd27c353901520ca3695a826ce3050675d8d93c4771f4f0374eb6412948cad639171ccfb2a0374181064d623495c0fd443891d1f1895f1b13e43624d661dcbf5952266c0959c0f4190a53c0d02cf32f0f260890084de6749730c75394296505d3e58b4b97e0b8a26b4213f16a084314b5793e84e021a15f9360cca925d7d5f81e1449221c22408013a1a76d19538988240b431ca62e106301b726428478735fcd03a13f121603b8f90a8306553a4408e56ca14ac6052d0f3c8d1659840c0e61fd68459835188f5a4805681a38501110af5089322c7c3094749cac2bdb2174ea0bcf55a4c6570ce1601408d866244c6789d6b4fe32d08024393258e368be5c51a628a4285501d48168c794c5690c12f374b16d48b49425489a5584483886430128344412e1542d12c258fa6781c320dc6994e21cb72d80a2818226c170f0912a1190ac5228515590df3bc5443808220cd098702a4075fc444dc76528e5131b91d8a82a8983acd837ca73a85b2ecb05d12127c5e66c3d1bda4690ee0fce8274ae4652d24d6d23400,
    7,
    3,
    19,
    5,
    3,
    29,
    17,
    3,
    5,
    0x5f5762fdae515830d5b148d6c235645a55c550c02bcd31d8a71492b3694906cd71982c36880658526a81d520381d990024306c1390cd5b104213b17a2349127d565097145da46fce652c2f69d2e064c349d4e0f12755d60240970cccf12014664790fd9a621ab5b08b5085f5856a53c5b178f33e9a158467361376008d0a8c462c6242ca82a8266d94f565ad2643666c901855030466385782b8d62cc080bd08038c2381046790528c01060811f5a94ac43365076f42a301142a0e24b9653c991119024f0984793863cf417c7a4c8c71ac45715453459f5b06a645100a8bf1f4fb63c642bca3308e30243a04c2d1d91a28c330380b13c3262122174352b8df1c96b495c45a1012f1682214d68934630ba1dceb2001a180fd3e47060525561a8270db0e54808cc949423070920bd814e46143ca9680765bc4b6a18234458065330b14a34cf5438f20892361860509154183e1d58a708de2653070c82180a41b1196686324407649613458c6e9514991b5552c1617b39c51325531a1b468010659a06750a4dda52799c4292d6147d64cb6174cc28839100ed07c851687e6f1a71a03707041284ef34d006995d365035f08c2342761924664090286c480714f03b3c8846447835c9b145921f81e0d1620745c4d09a12552714771cd1f61caa2e48e561bd450c1124c60e03d2fd8939c125551d29d985f82e30d776415961544130026155e1884a0ddc320db84f15f03c6b0d4ee458292b5932c9a3421121d19705c0a51c4e3a0ff448d52d59e0150f47528478e8661a61a4182517024511330721110e01d5a05c2030cea400896556d1602b154d8215c11a92f014fe0bc554308652d8d518b84b1aa0ad2a35c17690fa3418041d842d0a25391e01d950fcec591575c059604e55f07b1b1216549d1dd176ac47079322713d214af2fc04048754bc74425be1f90933c426cd1c52d692ec68550dd1841f1adb341d0c639bb48850254693fd7f078f1355720d0fc6c4ca0297d0a0e76cdba6c49f3e196020d13846e2c8f70fc3c4a40c4b8b05a988114e03699b48d2931142220f016c1b1ac252202253c88410ad2dd6369ccb480c56c9b766c313648f1a958319943685e128b1591796cc830d073019ac298f90c0f62198e430a6420401c9c21f57e500941289e3f4d9669666dcd22b4ae271365c4531b80e06ccd1bc112505a148e1071476dcb4004bd6d46d09865208b508c93434ab0e4875a4150582464cd454131618f86a0a170920681b616444118b234d6715d262489c3f53a388540f0482b04c514e95513e4ac0d6d96e1510d274da3248a0bc0f454a02243f209a2348d02e034110056614b094b926dbf5018f1b93f5784d2e9185fd87158b321d8b201b23b01c069b02ccdc1987c661745553c33d46365865e0132110b115352a4996b45d690bc489b5561133e4061cd732b99d12c191d47f135b9195af039436305746d54564283116f6e17c1f4955a9416f95515cbb32599089161193b69096554491b94c29ca5244ac2e4c836175510b75344f664560490668dc0321406b446380ce6746f551bc55cbe4b0033418503ce41d01650c00,
    3,
    0x271a24d5bd1018c2917234575158fb3c95f321422311c4e4ef0e48701c892207c0c87a104242ec22668141281d3b1845904710561318666e182025506490d00c9b41cf0008c2679061c8636f56753da13c5c06c1762043218d3e5481e120ec679251bc501d8205601b4d09f6f03d08835070d4494af4104933857584181e0b14ad956c9bf38c780f0fd0c1c66e4a702cd0589be03c274dc834f593350596c9452f4ac2f5ac15c822f1586f54b154381a9a8378175d1a05f194054052dd8e334396d9994e45a29db74c0b4204e56e8643357e61c123906c1f0626d472650ce6fc68645bb16c883c92a42d4f4804d2dd186cc9d58cb703cbe6b0d23390541535639495b9205c162044422800462cfc52186331c5408b82cc333f5a96d40b549912b55916c853a516414c62203c575a3290e35d85b358c321cc9130551a12e4794d3850353d7308c2967c0162c71188845f09716c1c5253130d3f3d58838d332189a009153c5b96a1375e0284dc2b55d474605d4d0962499c058df6010e2d18a480a6268486700e67cc5551875b8dc0ad1d684e23718d2bd7d14560424955d5a42b555658e46202e21d226751a1f06a3cd5c3857737c4a285bc61c6010c3a0159f6495b579084884f1856c1acd917db3388de1e0521516f335971e598475b22ddc1460b30687613c9207d532782a5a4860851f1bc8a5d09e09911248aa344b6688e8191743395a418f61d9123414e274d85fc411c54447d174b87760c21189071f8eb4651e6d0f35d0301715e0d9485b090254bc6bcee0d8ff4d04e0592f3b06b5c8fa4517c530e62958f4bda73bd2445c1f5fc7f485382e5141d54c6fdad594f5015b1218ad6a9780dc5e06c982186145c7947c6d189ba5493a16c316f04b3254a10571620d52fd1043d2112daf534a53e99a075664c19e35cf10d4f2464d137c3e1d80d5d580581b53455d004ae1b13b494f421552635021f123604ba5a9545c4081d4703e9a54d1090bc0a1d9c20ccb53dc6f2dc40685b04d469258cd4b44433d851b146290a25a0e72417b52d6e1a8543fc75574e04bc1504519070815bc7e29cab03cf85c051680675e56457843618a43d0b20e83f3b940534941e4c7504c033c8c5e09900d0b50541650a16588f470fe1ed9b491aa61cc80ad344955758551688233ac161903b495363a583351ae1ec8d0c52949080079694e556594a371c070445647c364c5686bcf7331a617c371e05314409484265c4655888e4a82d5884c5cd3d3005f1a9392a8453ccd622101568db1fd700a56b1b56a0e0932219d17d2c06411158dd021281a5046fd6d25cbd0c91b0e0cc32c020dc10080e9271324500f1e4065cdab28c586fd430ecbf0c846614741ac134b073621b62d0342b927634cb29cb05d526518d313d131d4a95b10a4189c565b80f4c46fd305817a281651793c1a06e2918920181250ea51d630887b2f8cf16d7f3612b584a01712d2410c6c5905b41a469c3468bb70ce14647d4b8b947d0f3359634500100d73e192024da5c42c3948b2c9b4424f937cc16f98b374ed100ca4a9c423003278914f9793140c1345c6402f500a81d0254c8190ac00,
    11,
    3,
    7,
    0x5dd567211363d2b1191d28936259224c90a274d00fcc6490e5248ad474913487f1046a5f05a54414278710f01a3ace43cc0132d073e18b6e4ab2d89f2617160cac204296a0161f0af6848a2c54b71ca25213165d99164352006750c5c56508251ba26c392ccc33717f34c042d5452392c125a97295323825691636496571d2050c5b34501694e91cd9769cb30480b2d12d2ec891b55b005b83a569720bc238194f8f9098d66c5a51bda3668bb3048b698dd2805d415671854f1a02e665906d59532daa340303dc224081207470590f36c1682a9252ec7b35c9d1611f2c58a2519e0293b428b472c061c9ae4c9be3d15d409525b4df6a57a2fccb1d482490ed460ba45d49134ea070404a96e6e80c1603753090191920246f6887c2a9c3630dc5150516cf14ac03554c75f8e751cfb6d4151d97b55ceb361bb181a831d1e0759c475441c1c43b4171150b58cca2d941058cd455593b14321474159182a5722c9af1185412c5f351b44584d3a095695a63f0471f9ad24c1e7016f129033c1bf0e0f7480a5088cf6f5c9418792fc8f6793c5f8b654db369d337283b2d5b93249b4157c35c426fca63c86659d8163d833e4b507948020a7435324055c280b11618e5c8c06890e62d940a54d17c3f11d2445d6a5404c430e24c873380986bd6c7006813cef3dd046bcf54493f25c7a50036550cc368242a86e03da10853e428b91481f429b10c4970bc603edbd42ce01746d4d86142cf87182a3241c3d8aa1cd750c0645ad550d13544cc11597747186455475d5a26ecb067423345140900954c0521d5f3312e554f0481092643d30d9f390bf198de3e1646500d345585e52a2b4b858c784492f0495a6ddab2546b5fd8c16d505e5801fc0a100d210c262185255c6c4a9214e93a365343759a5f0184a9384f0514888869c7e550fc531b70a1ac63d574083425db5050490edb60d9264a54c4409a56c1b3d44b26d5e57c5353d9815c4e5382d4f8d12bd152c43a29dc55f08c655c24a1911451620142481b2018e326530194d75888761d874682b3ed85278416515447c210044f1a8505c1c63e892270650f09906cce13469714444497e268810894e470c92f9882c00f4adc74459311160414274f9022887d724ec504b20b8800b97038c77528d42b8d96ccdb06cfa0c8a91cca02b57439d845d094218c21fd271f0764953962c13151780750f5244645ca43cce80c0f2389516b8285c0f46785667d17164105699662458258f627d664f0a34b8e605cae271121406261c84160bd101ca471060f56d1c08e1c50c6b13d1903832d231c0452c5b05e18d6f0a8205374fc725e811369113951b2ac9e008860bdc823032234e11f4fe37c9348d280297d5744a35d4a1ad10600ee0dc430516129cc8074be55c9603576214b7170022717964cff0881d1d5a471c590188d6c189024c55e1a73c1a0448d80916b1200e10573414316c4830d04861857330da4b5c15c1006111965c335d91a53129419c06805e2858f2619b5740858d402802f480fd028d54110d6f4206fd1c684d30eca14dc070cc9c0943e53c551a9622cdbc4683c6fd461c485014634002c55d823f4c4638754a99d13400,
    3,
    13,
    5,
    3,
    0x22ccb215925a5c639d8a718b70a55a165227119c258c4434cd064bc0c4a7320b36dc362f8325744a624202b0280749a2ec14149825e0633717851114498a815cae474211b8755a02e6f4a90a4da1247757d3b1a1426b0d442571200510dd54168c359cf02882a70d7e45577548cf4dc4f7411e35ce4224e34d86522cd8064e60500c00d185f96f0d4c66093c2394c5c801195a2240972d546624fc18c2d0144333cdd12438130d9168735ac5e190a54a5cb0f58d394a66a4a1645403f46b451a3201ab1bd4e4f53a6c0400b9022e4f26792a118eb1614d62cad6ad7d5d80b1d427229382e955094b15a10b5dc2b320026d86f1d8680312571119289c20a46a668421c01340d971e48f468fd0ec24344e15416856d49408d52bc74341354cdbd5992f704bf2b10f2f1ce1058371da8338d71a95d39c504443d48cf33107d0489e30c78730ba314dc0d0181dcac3b9a41d1ad4649c6a4926686c35d562e50d5d80f3749f3102c2e8814b81e4b8f50ad7f308db1d1ba3c5bf41987474df4c5613ed534194f430a34d0e75454342c12328a0389471e56c69c0d1451d6f049424c144c9b370c23f8cc06532350b6208fe518ce5d10a379cc3e923115c853c5c68d2b1fc05715845096446d2e33c8a4059973c103b14a63c8e30121241c04555c5d0303553707416551246183f21c4d374b215d911589933dae39d5130d706dc062752c5155f4185d738b51941a41c46664711c56b175c3494d241d8f4c87e235aa495280114403dc40f19e30998188946e930580bb211804b45b675b5154a42508c105b71198b1447f6d98e3886223c1c6a5452781544916009523c026369334a064430f7519395c17b6693e3fd0107dcd67913479cf73d88514451ad501483b1f86d689652e5061a15b68da66fdb328c0a5748b5540357cf4660c92d8e838476218c55ddbc60c484781d1109173c5364d663241f6c99b53cca678f93bc4b2f8546a4612f5a90b87c1a9734f0084c444734411694b15466718d66a4982c1a0324f169caf0718c4b83a3c9c1451482e4ee64db45591c2d811405a1564f65304c72070051960ddb0654696d9172090536db871d761dd6a23c3931d860ccd34710845d674d8c7149073c4725ed9d289791144e205c729cde6596d40d113142f408a2215592788917d751a0b96c87b5713f224bd3bd9f065100a5a741995184314d585690ec311006a8075ad9a3e174114b05390c5b9200ccc80d1a5335ca51488189154bc5851c3c3a09d47ce05b157471b617c0e045b903d03508855d0fa659096a969425bb448572d9946a8871f8e54bc936c01917db23a882544095d5b1024171cd1a4c12d398866206e5cc84529be1911f480ed0f17a1b05612c555e429630833d4d11a9c52a57c10d6325d720ad292b8be540226901b6e8b4539af2513604d0e025c9678ef25c7a488235ec47330590c18139c34429ac0f926278250b435688d040d6e160e931c372053d4788d4b879708ab30904141413d0f8235605b40422d3103c80388b8414603e1896f134548676f1906055871caa1a8332d11b3295e094c03d51246c5a1a0ff0c8523f8fb2085f340e22d090468ea20c9509527578961f5626343e35d935f000,
    7,
    3,
    5,
    0x4995b5c5c64458d1dd734a5b55292171d4b5a1a60c4f62f8c64f45b724d7738165a4af4bc280404535c2d058386e8901e07e505887286b37402520b10c553185b6598fc195b7150f41ec796ed673597904d2e495132d94d194534c1103a5525bc23291832811e59c0e3cc4a5fda11910c129b858d582e0a656d852350d6bd6d299644d80c034c15592448c925bdaa429a5648f21a52707d126655f708873816b6a8cd5f98a0950139d896d8662c0e64e09d4b0291a4195cdc94dd7d488374a576219d00c9af185a06c144048c34b57451cbb1e8ae5b5876b86d1652d23cf168c094c97c4ed0069d783243a3f0541f4f50183223da85984c268361783f344df095491d5636c89a0814a0bc011a025035280b4496f5a305807091224c54062ccf04911530bf4a44336c766e45d0f51911d1b5a97e5e90a5f08e111ce2381e2a9cc2d0083d52b37dd26483c6bcda43d03680cb1490f6b8602d475568f7401a91908c4c9654c125295610bcca364055f03d359b4099165ccdd30d4c284104953e1ccfb55dbd0e8723c90e5219853c9674d02041233647d628f335cde0b53d040be634502cd7b19dc768150319150cce30acce35c352fd26044e2589b9514d81ad60070620c4e519dc26013774cd4588d24896f7256239d3b1ad77300ac2b5d1140d64ec185a9555e0152a90626093259693185865d9f050981bcf04fc115a85f0458c3705c22d1f5ec690242a555942a0c75314564c9e35c853d48b161c175118219a764803350ee1e57f1845e2a446370b33802e1d556068a26b9a44c44f36027701c002870591202f12a63d321a8a02806e105bb0a0216112f348b6734174f81c56d1a139804096a2d8b409193104566a14e458bc5ac130b8fa745843418f20d1443d68751a2450cc2e4224c5336255a484682c1083285748d75355b11e4204d0aa334310ad9d0d1ba4f8866e0ef2b8a4664525481b3808d5e9bc11d8e24495675b30e8dc4355c0d4782488a5743b08dbe678e7301b0219043fd464b0f9450885607a1e8c00806461c064d4552cc654200f644831bca13cdca151c33a01d21cc44684e00d511584729c484d04b36d713f82f26905249911b5ae2b4a83cd824f19b2341a2291d600d13a06a0d8342342c0e17a50ce85f463431663b430015c51298b1d0ea611ac2b8fd3dcc503ce05b4ff1acec744e10c49f11c0d098b85bcc9474145b5865a8e94e49c381071110b65dab0b4a332d9e0b02605012511812613c18ca722ceb5795e465725e07f3d199024411815967cb0280b76e473394a9138ad3b480194915282b6b4772dd902b5093a80b454d50ed4f5d8b95886739c5a39471524fe555cb0e9541883342c0417539720c24144d4d547414b53a56e56134725350948f2453f5112c1404011c99701434dc8465c59750db2ac9b4181f6809716c7c349311dd96751705f4bd615571a05166882148810e5921bcd95a0444513663cab168240cd5d385413047b098a5375b2265481f489019c815c392b8615cc42575955acb26d11c269c421ce417c6f6719c158ed6a07467c6c19138575972adcf094d328c0a6b8ba2c43e521d32a9425b8d0720943a99a1fd291ddcd681bf54cf80853a5256c3d5172d1303a0c859dad18c00,
    3,
    0x5e94c4cdb61b5824953f275a96b978105b24752530ccd2951b66534338be60517694651d4ab67c6409c473a426394ea1881d53c5773c68748cc1040f2f5c829c2c3c8eb1d8a04988025c6e1297f7419b695c9410a80fc053d5d027996514b404c5c488664899c6897754039754ec431c40bc9e41dbe1698805d1f5a83c05993724156c0223dc75240953c00620913391a80d97a679281cdb7388715844c19d09334234105a0c8bb1643e321bc461796703404d0b29c3f078f803d4f5313949da60983d654e33b42f0ac435f500018b9545685d4140bdaf72cb349818734495e8323e4f61788c301564ec857484133c4d3957511c813b49727027284d91f5212c1234b03714808045556cd670a11c140533b80929c63474ef4f425008920ad840255f5695310cc242c3023da1688a240dc30286c13c8367d90171a221d2d148c3004ca5d585114ff2a964735862813c45499354b24255c3b079531c62505f4e4026513a400f535c9b120900e58751ce5215ba20069435361410d2c812094db0d4f257cd55106f534f0438364b0c00899e10d476a9065640d610da518e6344ad171ce6f0013e57e18592584a7194c5199cc465602dcd4458dc2955b5e1421d97b638a4405b3051662b02b535cf714a32051930d27374b6344cb3a85037daa5088e0d41b0506b1496a3592c604e7019a04d963208d765cac34c0a6015048c4e4a9bf09c7e2b9c55ccf41f411678d64f8f172d4660d332b8de6c01f5e06122c8d2515257d2e5c094438d25b5a42048257c2844532598331e8d313d516a45e180e83b9050fd4543c3a168ae485543a9cd6012f150bf2e46a55d182656c131d5690bc0607f468dd220d00b804405416f1c2115ac3091447c0e6f9296783b32ce4408676689d5fc1956149320203c8b51f8543d5706a0871c4131c1944652634c60660840c0106b41643077139816f84a684a90c4b8311084e9bb5cce00e98d0244831d2a344fe1615a4ec7a1c165045626c5cb370883a474588760c0df1a8ee4d14328510675c75040334462378f3430075e1245851a5b87204959358733f0c95f86d2d8c6458af6a5d25249a261bd41d8f1d029608b06b5046a0424f10e554a537cb14209819d38568a11015d329225ad1627c702fd8b6b02d641833d90c3f591650fc7515829d72350865601751c59369ae30cfa1e94d254896cdb45b9ca1a4215594e534fb48440564f9314cf3f44f535d318540291c04f1992c5300d81a66d714b1a53a5b01b5b16c511330c868d6d41d3b71dab48cce5082a5119a1150f6fda74c0e22508f168246c49f6c8c10c0c42456e5e8380d51d4c19f615126682e3aca6045150a58c610fd61dc10448b19d353e4785ed800c59d6e9614bce9710d15608a1340b2212b1500c0b44b6f4f7314b7419d46693e44d4822d8e03557394bd5f573094444f0565707c70c1e4887b415691d16f2756b0e50729c46694e13709c12891160aa0614a1b9316f1950d176594d86e0c7581a3115b92e597175207493d2017d3a50229431529b859dad3ac96459891b4454d101344517350a3885b731985914474c581614b5fd1e290933090369c7d520ed2a4353ec1c4118a175d10bd743d1b55297c5a05233d371745549c5d55d5e098ba59800,
    23,
    3,
    0x691d4509be5858e44dab6d973765127189d0a0be601b6041214aca5680c36448e5f84a1ac6e258686705c604136b96e0ccd5744512b9c0208a05c5c6570a3334ff7585633898190c5608d00f95f36d25279a50111a048991702832dca71cfd2113f0e5886bcc133042511972185e0e45d5b5646f92c6a1274a84023c2564ce06bd96034a4580fe15c7129d61555cc1bd326500457131570160c4154f0674686907109765830452626008499877180e50c0b3c9633010e2b4ee1d46605ca648d9b1b8111b84f1e9a97189050c1e1e1334ed6d51420750ce5e1531c8580b42b5c5b31e9d65c14e608c41cd8a5dd6206156485c135d65220c2154f60481f20cc93f56967d7b0600d6cd90670e97192a6f1676098f09cd92bcdb24d1f038f56583b1210c2e9ad639b225d5c19cb22186413c700c980215a369c7c0a5985c8931f8177447f301375c5381e9a20e889495992e84b0c474598b31298b509af1cc917655e3bd2e25913408f91690173d660b4953283c1b1d72894f5c191358e1431471e5390e8212b4d1095453f849499207480144c333d0eb4c5b05a5ae5c5d0115440ec2e3b87d3a0750c12d1f8244adb81597274076558f4148f15dcab6d05926c52250dd51c841ed026099554d89278cb49d7a73c345cd771959a23463514387417c328cf56c505ecb42a185404c0419d3371682a53a404e2759145e92f5615123c7b50d2b0cd8c078874c13b504470c4d36e46140c5f4e5933509f3a9c54e0ec6b57d701aa224231a10370d55389c75bd00218271f036620771a4ca0dd0d638df44da00acde74c3d490ad724f23f5810305a129586882c374fa7390f0b543375ba705594b9a61c14d384096e04d534d22c1414b4f00c00c5d19c2407817055145a76f4182a06d6700a71c410fc822214b4bd07354543598d4f54a5f99f66c605f99d164bf1308f1514868908685ac644e66648343175610dc0f49e0e16a728bd5e44355479711150b0b75ed056b0a8349cd04ce35d01c5fcf36f16b0d0f8141766ece72ed6c6f13d670d419cb5731d82d54c214e812dc43893e59486685354a4920bc5717d8663c9b2550a6619254154368ef2112862c946e8b8671bd1d1c345cbc1141b684fc584ea6283a2197e205427109742549249a47455b16ccc079a8705b71d8c7495cb0cc4c49ced3486b335d5148ac57d4638c0712014315572d5303486f2384509cb93c8da35db56c0266980223c4e4902a405106f179519346f5704e08a0d4885bcb051462254ae56129631114e1a15352459dc212582555180bd233fd5d60872544a74bc1a3a1406215034db46ed1c07c1921904170c80fd1e620854d07e3c51628496180802ed844e012185742643f1cdb15089c1d9c86040526cb63d8af1d8a96386a6a0d843cbb054d73955a26d6f271d1615b91799e205365b16011c1d67578734033ac375880f6405b731cf568ba575226e4fb6a9ce244a16f8aa73873414cd23ce408c061611b1c0f73bca25f53c66d06541bf0e8356b83e6186c1ece50cdc9490396f1bc750d619c7a525bb5809a4202f619713288b54d9422d19294534284812c290750b6d51d258b10584626dd22457f2108c4102d3cc100e0224d51711c44288315fc81640c66888d2403241c65664304ad5235800,
    13,
    3
  ]
  | 14 => #[
    0x725b7405d21cdb45a1a805dc9174e1601361394d464d659055420ab2b09f4c8c0230742508c1d8146342323c134c44812dd33d80252cf2154da459d173cf111dcb5191f5a05a6c520539605154f0846957cfc07827360a5254e01dc31721783a1241e8c36ad9b1f12d568104550d370af52d3e2a1c531c613f50e454522c4db76d7b7694c5e854265422d9921695b235615f4ea295aa4798c4193026497530f5498ef529ad1444001c892aca15c113618586b02c6ac8a4a1bc575a14a57d670dd180ed02c723b5960a19a17d1a138bb38c60309996c0cf3bd8a410301a545029d873d3c49c934745c1907c2e5d64486203c6610dbf0c0343056b761024e4cd0d0b2315806c56e3291e0104f224753e9395dd1c2c1102b8bc459324441c10d163cccb3a5da5a06358cae2dcd7725ae549a95c0187203e74d1154d5363876404de2d0286fd59561d4378a3538992fd3a5d151531b5368870f98f5c4e955c0d63c0545d972111868c7e0cc260586c120a91b04b625633398220d851f17a40d67641140c00a58965064be0e5736e4bf671cf719d51b52f03c650644e3083833c4a4ad90511555649b5b1a54e9546307f4011b5085918d34491374a4fe4f40c5ad312815d158c8585c06a49037d053c45f0a9db3c5191611d0a0120a07d5c1cd199c22b894251af58084569042207b37c062a82e1355711c6e2b83a45c794c8571e5494b4c4724561c1ca268533310667ceb1b5a216cdc714cc204b14094b7049d004d01202d46d74168fa6656a2a1c6438f63f0b42897721c32538010502f12c43271a00114826c9c4b43c1397c1b135129866792b305d7064d30cd690a44d2007730d75144c1528074f424574ad64c0e62c64488452a1335ac1d2e45b2fd295315a0dd2a104731714e2f1b03381f6bdd0104f06e8496e0e20d4196687820cbd6ed7f57cb00e0090a5a64601b4312e1b5c83ad236c5720e8b60a1c10e52765c155fcc250109325940ac25675ce158d175552634040548e671953c15f4153d5e50a0a0705990b65cf77152c164444e1b8685cc1e4a246cd97689e3a84657d464ccc6349884c88548cd24f94761447081b9469a4555912cca051c3d39dba75d2613c6b02c6a3cd9d72c711441a0314017d072cd8166d0158ca80486f2b9714a96c284c94488b1fc3b3b1c33c5b3225662040861cd85c07a4b42a44881200516b42b310a62295c419be0b16d3a4f93cd2549c1e1a8b525d6472c6d0dcf82c187319bd030aa399c4424213cc9668500299b10d8172c0e72b8b7158a45c10c73908345b255528729413540f4b58e0348f2e80b5f0e56806748d68614ac684830904c33403738e8609a304cee260e61ed0f4619c5c9ab3dc68660981d93f100ce6852171d791508230912054366757e2e0860f0fb2496f5f50347c8d0f8506ccf332cf44a4b91b45d0415074176404b8064801c0e43352237d701983941983661170813b12c4144c2219d156cd93579ac5502908cca158e3524112599f1f0fd074a75659e3d58b69956534b3074ba26491764955a144231b6554164989247d5e6b8df55d8d0d9a714d843b598730d441042311623e89a359893ec8830dd9094ec67c5e368ff2303f02c35299bb461386d02020cc71e543665c76a4d5244336b94a598c55c1580ec370d800,
    5,
    3,
    7,
    31,
    3,
    5,
    0x413b2e1ce401dc0b97e1994d6417c73d856ed7a1b53f4a10b1acf1390dc3fc35634612dc5f510cc144264781626dcb02d752e99c645602d07842ceb4b0566fd653ad344e5af0f4682198f4b5662f939581701d96b64d3d4b5d86a91e6603c02c6b55da2164e3760fa39dc95911d2642a688421394178cd440dc5621d565c9d615ac4ac575ed2a3b0e2738254f8a8215b83a59a4355e2f4ed66c710c9d408c4326d1f4808151c8f0a0b36210a28506200fb2f92b0500911c0d379923f0b55dc3f23d815a8f811d552c9d6585576b4dd26cca1a4586b544384030b5c60fd8e1541f359627149a024445147c1a89c5e44a13c594988433d232e4f61711658c052bd5643d613b0e40f82837532240207452f005a1389d71b5643a4ff3bca0559a86cc37144c34ed1b7153c29c6d029986a17f0c82d52098338be7410411c7f5acc403466170184983804112054d02d449274132d184728c0758aa4f1585646027c910a94c3dc821053e3acc869851591c866c462c5da0b4f71a597041526ad7726c14405dd1fc67084830d5684a995435c124946608906bcac268922f0b05684f54d79180a14406340530124216b46c12dbd6c4de0386f5e5bb560735d1052b47e355934d99f014177354f4108c7041165d803189e4e833100e61685d465436e8d8248e13a9b5444695fc312d04e5f4af1a5283510944c1d135ae5888e1802f6dcd73b012304150ad42209515407566c5a4815d0f04715c5b2d5b1640b76e8a665990020935219e5b98614864074b1548942c0b43045e6f92754d9b0d439410863f1d253d7114c6e23dc74d9870a154530f95b0652f15070c1e6f1311940e5f1383fcc15214e49c55191e1691151e1d04358a2a4875d90f48da4390c25d03454089374c7120a40402c0548837c2e7193352549534bd20cbb6304b559742881a2cd73559224c08b08cbf4dda03b8d93accd4f4e5601e2525ab59d996bc7275135204df3e120325c02f0ec1a4741308d35d183a1024d4540dcd26f07a5507d31d1a1a09745c2321d8d1cc0f498402cc455fd941212e5acc66c5835c0761d9c32c0ef6791c695264d9074a5ba3d0ea5604c534ab624c50f15a538013c563378da7154b12c9f4c937614ba1cc3014945708f46ed2c4ed4a2bd7b331cf534fc460a366d6957db92456e39cd626900389bf535ad1943e0d46a50d244c0224c1892a4362fda9040293ac0759dde3cc85780522810d5f50113ca76b8cb5c1293a0e04f9c225959231a72b9ca3416a479c407c99310f34c89613db6060e8214db0e55f179cc145db2e47b28d143945c588a524c0c2ec0b491a53303a5d16f055174e56705408385d9568ce338ae458cf5ac066c8b90247736936578d5785a61d0d3139105f908224624452166d251959d13c045fc324503b13c7959148115b34715c6d40a3c9aa0a4532dd533a0ad4a8272649b1d9191191338c2b535be118d15641c355b032d8b3bce72e16c569764acf2164bc4283d21dbc0b9cd6cc70278191b9b400d40190024c4c912596029b2228fe718a97544d5908a450b6788f006c412d41b1617828424671d346d724d0fd549826a04810dd108c50208b858cb20d90c3b8104597d744805b5116ac9575de0130a238188208ee16d2d52d8c4e147308f56990360d3a3c95b325a37019134ce9109df2410e5c56d0c9b705400,
    3,
    0x4ad7e509d90f96718199669bf275943ad5518d17548b3620e23b4893b90f7045971c361045e004440e42e51428795c67889778c5d304b06c120408924b9be500b2658314cc6b235da6e0341f1413b0a13a99f300e36f9c0181c96b40702852108fb229520cc8851db15f87b36c4d33c8746cf75d0223ad3b3d4856d5a46c5ab1c49d0555918411459b5091122a8e5454c636d3a21072549ac4919e4e8b554d165996a2d8b4685a97547c5c97f3b5134e47e640275611e0a5975dc81291d3404ae400f13c12a055c7654145dd304f52f2f1c830c60334ad624fa3c81f4e03f0991f0b1336042354d8c6587d179355d1af22d6b268d76e4a755c1e7314d25c800adce730fd1588f45d250293e5d58e20de13080f3e1dc420d37809b388540cc4f6b875638ba2a0ea4f1960600c3c12c548381bcb1219ae64cf04c12d184a544d7b62dde2583231908658410190b0386650c4756d7a740ed218b854d561ed7055578790940ece7305462216e6e00136ce90d8431ad5b1bd605f86f63d842bc67624e6425026d5c326079118fc734c81ac764a1ba0ecce4a1a8181753598f478ee029bd268bf335a0519144d01333c9871c0629812098ab361891802c5a099250bb340a25f8aa7398568939540834a43b2f5cf4459848821775b8784290a9b3348c44adcc460530ec15128554dd630a9450554025d795b132651aa05961615c22fc4c3dd72791575ed4e1149323c5c604cf56c6a255541acca320d02a5b961d65110da46882730335940d4402d244d61856f57944515420f0c5629a33d49c671805385f6cd075c85b0ed3c770036b90a325344fc96215882a40252c77714de4907a344cb6f19b6dd533bdb60090139c6e275e01cc0a43c421cd2e62c2f0b49e74d5c3e8e43a4df1552214c56174f46957d2e86c638c961d1d0189a2e43e17c374856933cdd4b8a35092153084058c0020b7705310c9923685a2edcb2e9043b1932e4f6178db6d58143069181b773d111096c0bd192e56d628d84b03925dad509c4238dc01cac605482bd4c015d053c74398eb2802050dd876db2791a206d186844a275dd611c15c15a540e83504530db0701e30295f1c4bc18819779df33d0e5b451435d77908d53d916409f238e13b8095780b6b82410c3a100587713765086048c729d4b099a7729155043c348680f4d4219a66c49069987579101a0735c909045bb71c1a50cd13195d0810572ccd29025675261a94f19d586e928020c11bcb66247f5b9766e8f22a4d5358d93bdd26e0af6186d7641044c1c6f02b2198621cf942cc226017181d6485d43a04b2048e66dcd6981d09929131d11e5775f9383b0051958b608a4051823611c720f86a849485bc39d7c2e08c614a06a9667955e489e41f8d26988b424bd030910a1d56e08a2f1e22312b4b90332c956e58d66004101683787110c640ed1a0d0ff681501f048520a63c4181d8f340d4a1d450015a172551478615ad906144e5e1730e0ec0d9954242a1fc261fcbe55d9a50d006310612d0c1691b3f8705159c22c305e4f565ddb43d3d48974590e0408ef6ccb961d6460878208cc19c653113f494083143d6dd24470a961dc54a9712346224d49770350752337016069b46398a5e046268404f90d2a1623e057539472c0c31719d6b54309d27718fe62936410635d0a837d830c1ca5ac0e2b41b3a1a566000,
    7,
    3,
    0x85c35b5c63455a321901b5e7575753f58d35940649216b8ef52d2942c322c0b7660a20c459090796249852c1e754583109c461884e4442cd041c8fd2587f711a024106034b5770946b9d50552e6ec314e8a47a1cb56c734583502c4c444a521cfa2884964d3e60dc5331011d45610d2a64c576c17f6a16b320d267dd6268ba52d8e41d68578cc3ec99498d669c1d3397476d1b48d5d191a8729c118db33793629c4d568483597b564f42384e5b9d77387833d2c015556e1e0765810e48e6ad780299543cd75e4223755b18ce44b9475148a5ad341bd826bc7b65087348fb4ad793f16f1b0bc1242e4cc93730b16b8671c0431ac652a85a2bdad1cc361502d5addf48c2134522084e01e80177d311ad1211d08300f839d355c829109ce59c646980c7904a660471e44b311504310e421b821c9f46d3f454e3574cd1c8e7790c649d2455d2b138c255d984802546d760715608db04ec925fd620b4d00d9e318c7204c7556d710957a49184371a642d594b0c9780e622cdb4d91c4bd2740cdf5bc6070cda650832bc88751c46a868400f9355655d81b488522e838034201ac3b2e513169a72ec2f704815599c57517775bd4dc160cc8d2b9114fc9e47ce53a4113b0ad164aa339054bdc9330c566403451d931973550f55e5d21f50b215c723042701b528c1a650b82b4dd5c5d45ed60794243ed461b80636c083507c5bcbf46d45679332944f0a0fe48da44ed9f5f9511e4181a0e9570504a0cb2ac2805d4c4a0963b05c5c5235f59e359642159b1613d580156243e1115c1095e3d4ff04870020bd1195f33486698d135453239a3064372943c4e93c4f9d3551de5ecb4470122ddb66f45e151411cd3b6dc3d355ac771253e446739191386b1e80a7a0772f4f274d1a110396b0d45cc5b26dab2380d27ca14cc71299836a5860c599755633b0d9009e26249a561b928ce26985d4a5c267c910e4bb175024d54931948268f31354b4f14e345703c8824614414c6a1d97e470b376de6579dc39d694a11e0e4620cd3a110b94e0f639dcf7614f54ccf7510a759582a114195b744138580692c9530ed30478134e91f1019a381da590a86e9b17888c0dcf7448173f4ec748043994a2b0c738926665396094d0556d0a4ae011a1165b265d15769852b1725c19279cbe36943509e121c6c6890f2b0d35100e3250746d772006d4180b2b5aa125af4b89b4280f6058a798c8194631f5895ad325bca617cb03d1e557d002e4336f4ac020a74688f621ae535933292d6719d728e125489310ca5c9661701046885084ed26dc007dcc0c194615cd2116c1117d08ddd1edd80ad913ec2c30cd529c23080742118070cb2495bc2c07d3c58c73c02279965f8f12851032cde1fcab565672a090268c00cdb43bd54791095146f0f5a26a4f06989512814140a308845234b64d1db69007734fc06d20231c8481bf671872718b45dd1350ea41c266101f3303a724af76942449be091ba3a92f6e5a9588612ec196c0dc2a4eb555bb7042a640c41c0271bc556b5282c5e44ed0c200760b16e1e86626c7a1fd977606e1fc540f51d0c9615ac7e2f91843c514e09d071ca4c1571b8803b0344845f1683f7344113cc3120843e440734300796a648051d18f4988b254a979d7c5e8ce5bc976dc090e5d00c42b3a4c1211371f516384a0300e8431a566cee5ad523901c138d8695031490d2dc00,
    11,
    3,
    0x5b9b4705ba53d015a96a3355718d155f1a95992a421a2770b61bce4318770f08612c9471c7279421160441d41c0a1d86a5715585b350275103376d1a6d0ab754ce051cc2a417240f2264422f5e6410473fdce00950551e817148751413e059455d06e4a6769c90ccea449cd1e97c754644f86112198379d5028ed4619653ccc08519028e54140756946554e10e0b30d0f75d89f5f12809003298a23b1135153f1c1dd51d546cc7d0b8d65b9b63113034499364aa0d556525600258a518a701d32145e021d1b4c08342438329445080b771aa234da750de6794228c561642b5ecc316c8c6583171d21031af660d84046203c4629d042bc95565256300e54962360092b4d06e9267056b729720913a7758d098f61596d5dc912681e3d44c3f43e1ad3b0746e171b26a03067cd4790fa754c94ac1a6755a6882403d000c0080e05e2bc58295c6409e90e0c77ad5f44d6806d1162d4744d53171be1818961811291971b8782e02316167479b84bdb773819551813eca124d10199a46f9636e9654e13801db0494c06d1162189275d8b490cb3488a5382f1a18e4c4e828534045094614d590d558d553d192554c509cd96b84b1b402399d36c05f1092471de325ce97757e67c986c8822d4b96892b678a8798ee77471425e27084f0888f618655c03b535a13fcbd211c7510b4580d1458135d09b695835b85771d70400101380c4b4ae394cd141391457962cbc2799e791a72086f3289d270ef77c751e16c5d5a53a45c7882e2e13672c525f5785d9d100d7448d6f2ec0d429204dcc852552120803f4452189636dd70c8f41b82c348b81d0e02c0936e01b3b8b20951d31c846148e6950d2fdc304d5c4dd93288c154d0e42c2275c7b45012690411956940d3d0b0326a4b5254a9095511cd660354c4d14e0485d70d402b5886d935258ba6900f224363e986031a847ca356dca268eb4fde50110a528af475a34d98c3b1313844d20d1f2653e0cd87654d737ca01ed3c1c47f0614a1c05a64d7a05c2d2b19f69137349bb04c1d5c8db6084e0ccf3620f85d055270ff0e9b529c74398a41054b68dcb371032b1056b0f0528160300a121e770c3958d221107e6d8a53855e38195755ab0e0e76b0fc0f96433490518354a59b7241f485124e5b34a4d23588932d2d6212f368056748d0c44040dbf0c9c048c7358c6c5a5dc63c253715b720534f47929460780c66289e7199c16c01641d4570d3185bd735b93ad85491e12506627db1661077210f2101422029054760107c1716104d99331c21bc9c5fd0b7597d0050c4a0344e1ae4384a5583d3645165c69685806c52940d84220e21606a1318f705c5280f95ecb0028ca4e177641df1203c0751e0bcbb1f443795ac49c88048372bdad3e4182e543491de13d940811c2ece62347048908465763f9ea301c1505060a19d0688510975699492612c390f11192327c483240408d02790df5ed7b3ddd65d514115d9169c44646b11d6e5847a70006301db431907489734cdd1b5d2438dc3e54f6f420465e471cbe270f51388b55c3a0f0fb1dcfe0299a25d735d1910f8bf46527781581f8ad44d17384681203f064491394519dc80b13347cc468d2e58da0454fd6fd7f614263acec3e1180e5cf5e8e3644544f9595e867764153609a6502a454cf32c28021a608c875f86d6195d070b7678637258206081645bc248b10a0ac3a9da53cc24f85056400,
    5,
    3,
    23,
    0x741ee18198289d26758e1a5bd03d675d55f369500bd49560d05f9232a9130f50b3549e104930bcd74848c25c2a74d5575947034db6997c099c46a05226dc31f8f81d011579ca150cf7188b17d6a615072889028528330b3781a1671213f44e109ce1c09d2d9a84bd03754281b03328d1171d24098c46704619ddb2bc300544125856229826f8b22ed582a4a40cc4f274805e96640d657406245dae4649a78dcf534bd1ade41b1e95e4d2168c6330b6749b23208f73c0c678880e9ec0191d0401e5454d441af139b40ed91040ab1255b4d4e2254590197a28478344d9704d516ca3299730f0af055055752e69dc24004a0789f550151391e5c01263d9f1f0f1600ad650313345a5917f6c8ec7b9d34e8797483e140391b17b5e405199df3e0735ec4b650980e98b7052d3192f378b528d992585438d833f4bf3a9870d1954a1a35d0895e93d32deb55842214e82f4a241006144b0778e516da942caa5543733d79215a002da501dbe620f01ccfd6194b3ecce50cf9688b41e134035380f082110166f96b4e5391e425559c55405513836159e24c0c86890e579c126d9e7446b330700b5432f80972d443a5610f5700c47543c6c4f410479cb680b7311ad0108312974224f6378a12288178d42270470bca06f8c5471d04a035239e84c8581f11418d29285d6575c04c81f6f41b638576594e22ced10c760d9b36d440275d76c8fc1fc7d2547e1257d318c96cd046516c670e46b585504ca598ef3a4e10ddc768d844cdac1696051537360c32d80e585335e1810713c5ad89165dc141401cd7e3a1bb67de5529096d1a63bd2a1155a4313a529801f8df2c1ba209643a19d665cd7ac442b4ff3d5123fc693d9d40c1880f022291323bd3f3683b37c5309d2265525158215c4c75913e1856d12de7108ae7601809c912fcbb0dd08578725fdc63688a0a8ee021bc2b01314c9908cfb6492b688963b5bf419261c4c00a8f23982d00d1c3045f5f0272ed1902506625b53c96f5d1866dcf339d36289011009c388243ecb8249e62490c5583c6a8f73085c2891b2d9b9638da3282b74c04728876fd3127ceb4243262c860e4a60214c72c0f6e80a2e5de3c468610925b4ba0f902230d82a1903651779d8c6f0491992c440d379162769b75e597164173bcfe604972a802719aa6a0c1361924cd930f48d75130175781655d0c0b16a845624d45a10d1483a6559a204480783467c1a199b647dda1142f0a8dd1a87136152115e0081165e94673d15559c808866514a74d14a2147b218cb1295e7618f27c5e4947f3216935d200343d0ad596c9563d5483cce9024e6170234fd001e5946c86f0e95118596479d155db8224601a11a6c5d52841942cb9764fa588ac0502e6d50f16c0868d75430201807a09d570151840ccc624d627c6414c844f81d1586e4a8655d82c13ded15c4d320dc448265e050639d8154745adab3007c601c9744ea068140880b425a42cd5c691535653b119415185d7bda255467311770456e511dd301d904029198e32c5e35cc94244f567c5b5a527728c269968700a948c384e9e112572118f42cce00a86a1e4433941c5b9711fd760e8033b00d3f1b160c61568953743f68c637196337ccd6388e54ca865c4c29c07744de03935508e768d4f1fd0a465a7729450a9cc341b05f8be2546d36d9b2b4513b085138011519c1c91f681540a1ea170bc38ca565077049102809b1c0d15c18a5198d25400,
    3,
    5,
    0x791145dded21d98731c44718154d272c12039105150ed010e04c4d330cc96ac5c7b06b198df008b17747171433539ba361d91a02401d36390bc0d0c81eca676c6d3482d749194ddbb5240a5408d05038714295842b4d0da5991a71cd60c9432b52f714e65fd1b705b1050755491c31805339856d86357934660d228499594197157357d183adc12edd4441c5541ec549df398174f4575fd1d439640301b659da4fcbe484502940e5904d695253c5e31c965081b31c00b59c0f08c825c0b96ac805ddc34f4ec2c16f27cdc0b5d13444816cd152d8e2ac796c5a308c70628b61bc7a7b8a8409ac3b547401622c1682c19365c847545b4315357cd852cab4384c0047d0bda21e9d63958722ce707c1a3e5cc53c091f1a02dddd218160bcf623561658a33fc46380f03c0c340dcd0f5665552b189952806966ca15d043741d0271441459b401ae1d00732c1149042649e1574e25b9de0c0625f938441395b42f051212853f46c02365492b4f951557130251509d7645f2512c498cf6a03f634ac3a0d01cd7210d7e7ac7b32cbd0bc04440fc5758811d0e32546328e43c1b443cb569456238b20c8b86e58d6398f701e517dd5450d51f1c070d4e5947343cdb511290ddab74d555990f2f9222d0f43b4205608b2b8f26a4351654a19ca75d48a4c56a5a8ba55477379714b17f6f54f5b9a95ddbc354e5699353c4586c41e32d114e012358456bda141cb71b43c14c67184ca3acf85982343d6c0884b6411372190248ce234ff0281c0657c0f0226546a1509319c491492a2eda4778c1320c454caf409516895050d30004fb1f44f1849e2a133680943807e6391073cf1174dd231086e06c1dd6e18872224fd59dce5d58c2298908901564593990940c0336c89354ad7c06f5b8542343d054913f8cd5d5866e49261d1f6003b1017665d5a68ccb771b02fd3b1013c0595c0655f5f8851949a408324659656d7d181e7059412f4d45adb9305312497a469580941f604a54113745dee0e9aa51de91fc281d4f73a4767785e5d4e8094c2285035245a5044e2a495460152a1266f07f56d42554a4709cf4799f21c5d385d3570a0110830e1c2655b824c64435c80610d0b1803b93d0903e30d590bd5d4f853051a73cd77629041f5be3292d255973e0865c465739606d93e4c0393e15457ce1774a96d0b3648521289b061b52fccc0b488070a2625f11c19c20c8f35d8279d8a38d8b548fa50cea6a5e433c3a6482c1d4782646e0c57549d9d2b1db219325c13a0ccee6787c0bd916ad28085b241c8c3cd2e4656b6e0344342626c68721ad6d1cb26d17088de191ea2454579d4b269d753855204275141d379d871c9739c411f5990516755c4a2a55e1788e7a0ae4207465413315072f1af744142f19a475e0200813955b53ddc534510b90b4d8c709900500bb1a496521ef63db704ce950c304849c728404c912681b639c087c59e1310658ce32c1e85a54c049e215d243c0983c1a5741231c5bd0c0eb5f4c04097058c361f51e4f50a374c61dc01510107bdd2015782e8c57c887508b4699690b10c0711524dc9695ca72c2a330f568956179945ecd94cd79500aa0cc6035d527550217deb44d6d175bf6209f17d4d349920b418385f05d40600983344b0208ef4b4615e82e0cdc7378bf7a5c607c31204660900d68d16099a83f444044fe0503756cf304d631f94820de61cd845982118cd7409746d40c22890124477997b1a1a61154028800,
    3,
    7,
    17,
    3,
    19,
    0x58d4c2a964139b1725501a9ca3a14f2f8fe381377c90238cd63c8b54d886668ce5e4a31988a1a8361802072006334c72c05613c09640f06f0ed26c4a63cd11b0ae0c0646c1ed53c7d26cc23203a0a8a064d315a17f35c6f5803c5b4f50a89974d8d259eb015b20156a1853b185296089f1146b1a1da7dc48005491589411417525e1521160644f029e70e1473bc10071934580d79d43081c1521c60c02a6311a3b4d56b1a0329be454882492e09c5a5953d1a4ee2a4e24b9a1399a8599564e4b2009a33845d7ac901a86d46db4759131010e2c0254a1d720dcd0f59b5812d4ecc82a4726693f4b8c35a4d438d361c85c6f8b00f91e449404986a3919a3ac60050c14251123da260d331452b4a509445991d454278ba3c1620c89144467240f8581065f1893f9ab661db635660696b55c7b50d4878584558bf3b4315a1de4cc3e474fc15dad3a8ca6e1d9058a16d0d77590c6f0b3020e66891b2d440348a95c19c415ae1c0f350986645976cdb56fd3c140bb2dc015b4760e55e6c9455387f38cf92acea5000f5c098455c9101633c1d82107554837551040f88f6454e0b4571d1260893e464fd654a566119168297a570704143f8b84d83f6104717db709555230ef31551290117d1f677d5245493004c56c4e140dbc0fc8078c08308d0375617e1ac4f40c780a2331246d546501913d8326dcff1245911534381286c12525ca812d5d439807d57e170025d9cc274a73842c60c5b740234e0c961c4119514618b419d5a3bce960d8353dee2b596004960c05f0d59e771d2091ef6b9416d1c73a01d191ec650774d8d279cdd469156792f3b09753481404875880753d6f54c841184b5f16c525bf0d53a22994720331cc9e7c55967816590437b9f15c84e0f0f4170216ecf67c54d444da1cc35661221917d10dd3404465bd8b0d0b974daf6f862474bc449d1654d91a1231187461cb15fd1f040db5b8d32bdbd5a9826b1e352842164346a8e8164185ad536111036542620e43709d5c8f2201037a1f468003234af3408c23de433dc87dc95364e3495a9398ad3bcfa61c837b8df4715c1b0225b5b63e8266ed00744f12dd1230d72461a64f4e078c7e378445cddf319c42585802d053b532681e26101a594de5d5815c01c1b5b85896d600bd45de95e5cf7d9d026d217308b0f09c271586dda4575e066cfb49dd4078495783939c526206e69c0e79907484663a5aa0b54a148730f58f41cbe054c6101d62902e6710b4450851dcb4c0695a9f3390044f1925c1b00694b6c56e40c9b139697182b66d76209bb771771841e460193bc27234515758a501381b10d2402f4188d559f23857135ddd168b77945e165f508d393b4241095778863660710d81b284ac4b5b94797577d5b525ea7849a0e51d1f0f70adc24f061728852057a5d59f7d8e73ac5052530090a47a04575d2c5f90f2443b231952b92a7c9a53d58875579080a669855158cb3d1c04c5f7619542b8ec0c93551965319dc4ed9d50de85296766ccd2ad200d5602550a5f8124f98c335183997302c7929578708ab62cc4005f02a015391ba4e9c5685743740563c6c05c9268190374823bdc31b17b3208e760707298e6712765ccf118cc5c585468e56fd5f121981442d51dd5509872c0654e47a1881371d68090680b8536a1e54501f3ad17584383b00b3417c099e622c281643d6551c2f40a24cdc1a8c04b8eb48101778b627c897c4d82614406db33e87811c4c36dce17c7c745a76d0aa3b04d73c302c400,
    3,
    0x7153b2f992025c35e5ef1c5b70516e095aa3bda41451a7e05032883708c05086e1984e1d8191c427100016cc3d73d465c4de7b1902ed4d5752628d6719c4752d812450a2d814158c91a0153e0793d0dd3905f0f4af2e58340925764323e54a0d55203cad620ba465051cdb23780e298fc69c6f788ae189a23e5f312cb62f101441f41883627d0b1849b545eb348064e9083616b46c4b668e27e4883f5e837d732d018281040d0992800a41c65040b95e9350d5886814f1849e528da5e42d108f40f84a2b5c53180f1614375875041a324ced1c92249d1b45d77670a811d4b0913a07565631d008df9245346e4ca37cbb684566056d25da966c9c4503f2bdc86fdcc2f4975fdb3378e5545cb6b88a73c615284928113021c2664fb4c0eb3e1a1515b9494c409da85951707c7d0ed1e0515010c090104d2b4312902672db13901d49c353d1405a15e7498a6911d0e164344e4609d8400a275dab03c8903d3f4e0db1c4ee140cb52855151ee78d7e3dd09520823c8815c4103a15313c2a1fd1f2296c53c7c151167004c08ce765927165ad0d48b3f95b614053ec8e548bd2881a16d85218b4141566dc5e521630246c40d1161d6849ddd5f0202c9be53d74098d776138330346fcfa5706a390954b5d235c4047db64d1d371102650aa38cb53750f0ccce5a1035a5e078d767c5a75a52f2ad9b154850d0c27e17f7e98d1bdf518d596a9f22a1d1675941d068011450859a1a96f09dd40a59d5c0b1735ce7dd78039f17b52c5dd962dda01b4e34645d178b27a4a4289145f9516fc2b3a960041ed2e57c170761e4f05888f510c7329b0569f8574f554d474606412c781c4cc289cd3c812009b807413705d635c0c71033124226d5bc65906214a5628086055f70ddf5a45a4eca742cd51d8d12dd481917b069151e47b731f65b5e91bdac59d8b651ba2e8f72b4412cc436710e16ca1158215350c30c9f3a0e00f0926b0fd6d5c73106607d827dd9c6c8a64512d4952033dc03011840d99081bb3ad6a624982c0806bde31f58f6055d570ab2f1954eca317d246e13d2842f3501119d3e62d61091ec3f4c540c0416d236cc962117d6e936435e67194227c51664e96e88c458c159997734bf5447e7200b0594c379801b1982d9e207541551a5118e1584d45895843d8e0e8b051db5228d323dca070391381e2b07f50d5a5684513c696e01f6b1074401b570165a0d9440585c872479a641471775de484466b5dc6713747572320d05ac6325557054375c12e0b444541843e1396012a7503e44ce878dd51b1791057a23cf16092b0a0737703b0bd934f45237c0237de752c3c5d921511e1135ae0342919c4244ca0470845d8d2329c9068776bc873c500574b35c8530e95c515d75f1754f41c03c0d7d9f75bd55115691742e57119114b74e5911ec5c3e0935d87a791bf7cdbd760d87c0576c459024862d438045af2353c599e4050946b4df0d0ec1f06d74848094235cdf0785c16acac1399f468c6238cf1fc9a1210d31931399865a4bc06dcf11db4719320c9e54c42456971775890ac3a7e0f95ad301b89d099445915421d1207149488ff471c63b42c24025075d93b0747dd331698774407208627dd294a830215706bcbe5dcd6078e63a08d10cf249ddb3d54e36d9e6e5c47a4703e98c615ea36cef3a45b1c46b18c17374fe0a562480a937cc31992843cf800490748f65e04f7e0670451c25d665b8c8764284f8b8718605440369054595da6e4ea0c091018cd384f34fcdc70d1019800,
    5,
    3,
    0x65599559922d9a36ed6e24d5b3816f685601216c010eb6aca768c9f4d8875bc5f3443d41c4c0145951c7a058120504906991720755d48869182215611d8ba1f0f44b45d760436c0371e4fd4c0b26a1245805b5f5052603a3f1f93213935cbc7591a448af32d753b80e4b9186c4a414c517c5013802c4fc684f168559ef3f8fa699ec7ad221e9f4771d47652e708bd6004a4cdda034c3509cc3c83f350c94018a4fd4d3087915d352c4ca37114265340a1b5425ed1714c7d10c244a67841d4f5ea309ad590b95b115314fe3f4170a97b40ccf6559536c4b3b5e079c41414d72990211010141852718442d477b4ea7b5dc605b05a5a149de13cc15430e42bd9f4394e045c8651c1568a560c6374167039e44f5100bc2b1d885070d97cdaf6e9ae4d8863589e4284f598aa550e81bcc67746e6bc387782e76dce0e52a4e9cd1b4920297e614e13dc28748da478ee6d8ab3f5a0340066a02572c1a2ed3030d8f7a5f86d99a1d82f53cc46cd2d15c7770d3f494c14b5b97a89c67061755a511c3b09c746b03317d587a0dd34cc5658e26a9494a925181135c5db341b7454d05d80750c96154d513852109d02548047d7f56c944800f4d4bb78ca11f0dc735891b5c53002967c98380541cc3e1296a5f4092e49a0113e7e194731a81f9de66c3940c583b027334222f8132fdd564957584f2165745b53a20d21699785695143d773cd9b0c05e4d9126b50321dd72b1881111b0c1277cc8e1286055d972a88a370a903cae485e509c034006f578d37a0931c1c62308d060f35d1281c1430f47c07ce7240ec061bc07cb54a1736f9c078c9d484450e98e7a51d340bf33c352d831031a9158cb7bdfa471cb78c5c5086c2e9b11cc32440c02dd627346516c69245374451e1a8b00743c12dbb119636dd523404e5b4190f9e607842719bd785ac3702d584df3c9fb57171428a2685d911164378e31fd0f4ccb7268b1149a70c5d3195b37bca8024e57a5095415c0bc1c4d9f7680f90d1b400c7d1b9417c4475298775cfb7b93d7ac99504361a19638d4b640d25900c2bd195ac055cc206d88b2a9dd0304454d1c5b580564567c024581d809506105e36b4217a18c2551f38882489f07c5085856b661767015f029ca7f0de425b2305b63a1162f0661801e5240d181861586d1a4ad574843a440281c76059e011c24887b654f8610266814f3c9386d90a4dd44359e90cd0e7319c6c85076df3200ed0b471058d657d2f2f4343442a69deb62c9042d00109d25946769002480a360cfc2d8557b4143913b5440b33448355501e0be16de240c3063570790ef48198150d417cc8704cd2dde86f5c94e0082e15d2598356d5500c974ac816f47315cff75089444017bd7c318837c9fc2346426d666f9b82892b491f16e4e61d072425903c87f569f2159ab7d09140523428b455cd104d297ed207cd725893c381aa0e41b740c76110d0dde714dcf1641118d695e8b6250c254057534e90312c1050422dd6260d84a946189df055bf58c6a0e5be079536e8f50f1f60088c185335e9366a00a455a2345566e54a090467a5a66715a5249b234f7658166f0a0794e06a8f6249110f5c4765544101f4b8f1414185ed172ddba430ce3714534cac3c47e1d095180765a5651c926261422fd593606b780f0245074a5f547581668b828d8b7717a0bcb35f070785a40659d671937d4534396d6c90b14cdb115ee234047a8623f1481658d271326d5d15c931130781f04d7e17d6842378d5e7accc7d54027dc30a05a1448f2a97973c00
  ]
  | 15 => #[
    0x2c1e5581f219d5700d7e7ede43ed667cd65611ad2b11c478f2220916ed1240c14424cb76498358a129470288677799e5794f78de96fc48498856240b6355f495613a8106d40461d363b1e7484847dd1e5a86e4b49762d5e45c2b4b51548809609401041c0e8411958e16d043cdaa6accc031ae421980c0353948f1cce5684b4591bc534e8158032e5342a02443d5126c22054c51fdd25c5f15b51b109c46897a2153839d4b689f6228b76702d3ed493391625d6a4f420068e9350f413427631411445a535d36ecf6670c415c0e4b8ac0b52706c6b0c1142dc432cca63558856c3221cb61dd005ddb86b8a4351f37844e4e5c53fcc2320bc4a50338cf91907d2b4652c95a5612a3806d3a1136a4aa555de0517d48910271395b4c7301a81791f2e4f7711934e5554bc51521e65b13f355ea42d37100de7a5da279ee6ec293b04a7d43d30c387c50c524344ec2174cc8560fa334e34e4be3055c4445d3c463731cc4d483391af225ce3d51873cb0251915117f2892d6a9837199f1a1b330d8a3b02e60d993b12b50d544a8a736d7208cdc2f5f90d97008df4170451f06428c8a685800f5747297151d8c6d07e4ade31c4b17216c499091bc4c601ca7247726c5611479361583d5440dc3c698ca3e197244d148cb31483a19186005b770cc65f126228494c875781e17b15b4746a04da6281c75ac18574f51f407370425990f580ea315085cceb13c1d794bd528152bca8174a94a4992316076d6f679234edb53518b2d9d96004d4f5b95184b605c30f12445c72591ed3646c2bd1920d1152506068db139a965dbd0accf36d6b488ec3180c4a4b20203e29d592f1d6151c92f573358265450103cce5fce21eda408d17748ef471fa6fde8238dd66d56090597716434dac344e447c9d5c578095855e8cd7850d5ed3c051bb259e0269b64145b728f1299fc71c4f0ad76468b865d9c784fb42dbf65d20404740c09c7600601db4340ee110396602c3243b36ddb4709a779b07f0967c0821edd1499d7430b92a935529d51350b5f53334c7c5a4161cd0e6847f100f02dc17628d32b01b1e0544a4f335c052c1b25f001089a15fd076f10a3e1297918d3a4d079150091222d53b68d6835d2e6d4940d931365f54d1a54f402461dd0e41a214804c8e049d483d577064552bc53260d95299a0d893631957b48963df740902389a37a9fd4dd057659d438ae604695c95d2606f55831684e61f4472996e6c05031581405a05d1637e0b5321751447b59861639ec3741204dc11641133da24f43f464d6575eb6d9ab0085772d4d705d80a542011be2257946c3766c1365d5314c25619673b5df1793a131691989b524c1545894f92507cad2b8c0240d8208785c5966948b0a17b24046740685b13e2c05f1053d0b89e7596d680403ace1450a00982f111b135ddc01552014fc4708d6e0ed5388e0b1fb38028080362b8623cd2c5cd2f3e94e7e91a4ddc0240761989f088ab730083f0fd36cf81fdc82ac0d740d54f5ba1f887761921e18f621302f4fe6c4886eda77581e0459b50df850d8258dcd22c5c360d24101f0a8d7784667f594478e7114d411c7134d904185e220a24b0a502def3a8df0c0957054a2747a7b0c94e9217f08c04c606151d6313212d845dc3019ca307444048ba3947343d431d54542d874082a15d47574da451280a9d41bd4c541cb40c0f534906e4af34d62444333e0ff718c368c5875823228bb13df0289c2241cf3a97c364520ad465b492505d0551c6574860400a338816e1e26acbf21c1918000,
    3,
    5,
    13,
    3,
    0x3d56c451d2425a03311508dc529d3437504274f7549896fcd55f14e178930e0697b0583349118855144101d005500615813d1010b564c8335410f88555d272b8086d97029db170ce4434cf589ca0a50c54961089573bcfe70114008766216d6d0c52bd6b05ccd3f83a788bb4750728513061fc2acef77ce54143e3980f1d5ff4d5080d9212b8fc0f450060ec50065078d1685c91c9c30814c654a21b07c7811232d674697147c94615d16f5ef0f08b6483c0418f3192f59c29574403ad4f33c2f4bdd818c064989f4d4a12e87d711c4415b8728ac17968335c11b4a30410655c592617a1d54b5d9ba7353e3c0170a9dc778380e5a31dc240edad38d012442e1c021805732a9757c20073cb3489766adf3284e8605de318ce72d0a798d6790011951e145d70e46877d9c43dea6f9975ccfa040d414484431b27d45a4dc3412de042129364be7e9e41c0f5681dd6d5db7dc8726dd6325a551dfb4509073d1c66cff2b80a4042d68dcb4300e02502154e601c951c0eb3c16e06602428c03383f805a870c1d541df019c85b4b4165ac5c8d006cc12a5f27f1317059d091785855e208735e82660d303f55a2c4a65ac820dd6a6a59a080fb064aa6bd20738f36f48e38dda464603a15630da65d136465c25bd4d1084d14c185a5f71bd2d0ad167a12a1b95850148179981c9bb74d8b1e55d031c6121180d8b92e1ee28c66401523f182059e50f8230c52b4743b00c6e6f872360a00345478d4227883441395f05e6c50f0141b63cb00a1b36e5357a9057fc035a06340c777d9655344f44cf21d9fe3e58d27d223807022c287bc447f9e3470cc49c5b3600c7689c6a43702917248ee804043a86a1fce14a5f91d8bd709b4800b74bd8c3485c1f993281d30d0481a433128c358d9934d5405cd267562615f51549e684626d5cc8055112cb5339e71706d7d5d46046b56dc7509531fc11255814447b5f5ab04dbd3c9a70f145365f8609cd2ec15550e052d2e490a41ccdf6a8dd5c0f81b5a2070422dd3768ce2461cf764275ec8c31475609f63fdf07f8c739896160cb3e45f1504c581696a9960501f61cd7361873f8b816d9f76052359e16ede95d5a14b8203c9840993816c3d80c0d70592049ce6b87f2ec2a241bc4d55f3bc07439234c4db43da932d28785595091b519880d9552280b429647c8781d813674e37f97b4e8392f0416195b045405d1a4585f41442b20c4b681b7691bf3810e0bd95228b25609b1212c655be188c23aca77853a3b4f66b0790f467699095dd5c650ca64c303c8bf2ecb16713c53864138f1599b520cf47e0806f5747a8da2e14974172010190a471350b63b49a608ad5fce943d660499065dfd154161b9460c5337116075c35599d522d865ac14425941bc8d024ed800a9634987407a160814f456011e82941e714026604a6d55019503078f95f01c084471f05321111420f01fcc66198a399b638486314576987e184993ad3244c4e6444612092430514942206cd8680c4444095f9853c1b9271ae75c451fcfd23d795a11d2991f735b04c82533c6c6adec53cdc4298e43074571471f52500dd01f4ae43d007b94467577695f14c591055e65bc6f2a14a7d5190a17e0b91a461805317d0d2011e4a809c4941d833d9fa3d88823831528c9569d9251eb3fcd3708e773ded6c89d71cbc6cd6f0288a0648966d0d5d9266dd9b7751024cab800d92a943588de301c0768435808f525aa0881a7417c1fde21a17f3599e4783657097415630e8ba3d0ea50c2c129244d0a572032798af7b45d5a9af22d3f0353b3a4126a800,
    0x22d4b1c5df1a0d947d717f539241ff0ad1f03d00304c237cc56f0ae38c6d7585e41c8372c352345b1f08e118186d1626d9412dcf4780726a05f6f81538c9c445421100c7001066cd32d451285f35606570dfc015c5720db634705707c76964449ab4a4a93d10735590675cc39ce526c054ed0c451e84edd8155e7294e240158368b117db60cca0321547313e6e81c29de045812080ac2211e11c3c1096822d164d8ef3742d494076e5dc5504a04d893a19e3b1883093079c6110d443a02a28da92996b7fc1463d0e5a5176ddc76e5ae7287a49149129082c199061c0400e04659218953468192b4fe128200a8a505c5040d775701d6d538159f95ad657701f5f20164128714972e98d4b8873b1940d0f0439db7e10354ca6429a0479fe380082303f570784bc1b465c61019a2c41e791137255c550c4425fd688a82f948644423a58055c325b82854152398cf491b17952d2208265c2f6b8bd270ec055ee589333a18b3dd6d61c862ec3d800dd4902469dc82bc93005693a8e6232033613b49137389a11fd121349e71c9a0980f00dad214296f9ce2f9d9765b917504274440b53d705202dc0b09cea5983e565ac760747a47d738f94543755de21484e73166310597c85458ceb0d95168915760251404804d3c450891d0ca8105d6ed8f6a86b7905840cba2c8b9614aa06d233300176db761d0d760a1579e92615946c4f8106817c916edbb359c26989978156029a3094926c596199112c5c90ad4c114cb4fd61479cb2619d4c9722a8336558343c3477cf640dbc74cd17c1f52c0c93d8132896e0d17d3c8e34917945cfa1b867425457895d408d257d4a15ce951404204e70453a691677456c34d7f7cd251a0223dc737a43a0397603da81e6007b8453616f2cc980152e76c84049dd315240e2026a9b24483960c3609cb633080528ee0989d32c4c635b001d60095195499b0b0fb2502c201275e9a76a9b8450be6692a3a55e6299838d842e587548bb23c7e4b193741d37518c0686649c38248bc66173481d43158e0990a590da1b54f1e86a4957e604210b46e7616a455f623cad2c4555d830668cc498437912c59c26335317bdf77c0521d15f494e44cc5a4540d4b1de2add534453624c18115a75dcf5d55b390af6e9a278d34068a480de656831709f42a1fa379d14251a0d8270d463321cd568e150dc34411d474907344b6c17854c7b1c1b367c49321e51142e2c150711053e0d059dbd08dd637d74608642fc0e091ed098d46bd0f21dea4d8e86f8c6550b46f57c384ab71d2625d7b52cf177c695552f4d0f7288d74788b2a5463bdba7adca2e9f257c9f3359f6e8a21ec6277c0364c416e8c06f4166e48c56dbe620a7680b34819c5e4c30ccb05212264485739090d081245554b90671def08c1a2acdc7909b7c5293cc2b3e057740d56901766c6c134f30287f235d20bcbf4c114408887797a190114d5214c5e30a0cd6a8754609568986005433207950536098090bd3f35d1880cce6b0b849cb50a05c784462058a2103b630d63e1eb51ca347da452dc46888a6450b7fc8d0a99559582589025191c65df1250c773c560351b5a8f51d985045e101c71711d73c981528060100232c4d0493215d350d1d05f48f5a44766cfd629c177940418de685f02d8d80c0f82a5757acb25e9970194e019e4308fc470ed2952b68daf555101746027896015f836c77441aa5f4c81d9ec4406f355703c5b42010134991631da318941b1471d076151b561cdf44d4d5c0b729dfb754ff77040744237a9a5438f2681bf2bda65c80a555573e56310c00,
    3,
    17,
    0x2ad863b15c34dd63b5526f89a4dd3e76d145ad3f71127068f132081608105e85d670856287d4fc3e224010e0807addd208ac5286d105b30e864254496e20363c72539114ec971c4aa4b9f304190108353c12011d5544d176193175071688603dd752710306db019d780989d762022bd7b0506a0fd3c5d418565305fd5a3790981d8f1c4d7268282dc4109dfa359085c9c45f1cc178ec65ca47e9e60441c398a30fcca3f9c11056e4a0c318cf53a8262653521dd925ca82747a601d34e8d16844f531c838456021eb5355f4a1dc0584e0bd70459a72b910708fa420b20ed48544470dca63941148daa5c18b5411e1705f7bd6718d4b6f4c9535e21c966595fe750300acc52814a0e9165ac17719fc4981a671764bd9851983360b46fc8c46981511a97657f0a1bf0b4ed274b102574029f03b0384dd437006e54d3a459074785171c742e0e4304522f9641b47812cb91dc432643b4dce3750db574bb468e62882d7a0da0dce981c84584e77f5ac119334446c369c3095ba6bda0095543c50617c624d4872890b3f0de114946b0a76dc7931d18514252c40a124554312a3f0f22409c2a06505145759623545c70de0375f50b41534dde2216f3249816d6a50d23794c64e8341240856cb54b8eb69c1f5d5ed50429564826700f2708d3c0f36e8590ad8c72d852985b045732ccbf661b953921618be0a4dd1b9cd2843213c8f1ec9b7e1d809c02311a2494c132cae0b1f1695d04d5bd188695155b67df90951f05582500b30d168691960797230cce761592497e348ff3c5f27c9cf4e5a84a807619155d49f101ae0c587231b6180cc6f1196112b7c83114c4479d2c1d18022d8e045577e8fd3f8d24188b391284082a0f94f49994421371b1ec46888760707ed38240ba50d5663d39294f06cdc901cfc7bcfe3b4a971997749612b87b7341408ce1750b774d1d818ee0dc8e4502249ce05b932522064259308d995349e7186b06cc2169d5759da2d14c3a8bc38d421fda65cd050cce8815ea511022f5c74d58d28c0d55023249f706c0e44cf4571ce7407f2a0d01256d3789335c126199b0c4e5075a449d651a101725711ede738d69429df0807e645b52802f7418a194ef59d49601e15b59e158f6769d15752d3a8674a49200477138d9425c54659f149db588f90f16c13c952f49043804805b10254423d4d6a04c668453dd884110e42cc40e82010405639f823cf7650c081840594333a8197a4fb6bd47548cf1041d259244d8663d9e8508d80b9ee2f086684b61accd5ac635c4544491c3b51241dab7f81e70dbb0e43d0ee000d992434d33b07547d0d7b4d46d48a0fc5e369955dd514201b0dcc8265fd2eda171c463f591356015bc0b7e84a7a46f7c47639c611c16365950489af398c72ac73038d55380c5a8211a1fb1f85371d403c5bc3450a0ad6b310584fc4d6093d209ad21468344b86ddbe269e46c0ea57c3a5adc24d5e34bd34110b00c006551c65fcbd260cb73c2e4e10c57c246a91b3cc4b6381319d25755d75b4835e03f7ac5a1e839520d6118161a941360e27acaf338f82a57a7f14e798dc35457428031e5e944c5062d360fd79079223e146561f44b0ad02c2c689b25d90f26904391ef0d8898104821d291f1f64083c0f9841d15e7c5a55b8a54f0a01e1d447c991459c4e0df60d602c0ab4319d5919a3787c611ca49d13015260a20466d1a8043770d7c048966f9ff224a21a9cb06ca12a5b72d53b190421e9531c9b8641002ed894e8914a9e5215588092f7da051d9d26217d778275782b2fd77035b420c096bda35455d0f92e29436531c018c00,
    3,
    7,
    5,
    3,
    0x775c221533155cc4c99208193315357412d77927620b15b8af77ce37bc4a31d30108ad64cd5634905a4097c8511256c5106401dfd318b30a86880c96029e805c207308b3816d0407c415ea6b0f66acb53351b6d55d7cd814cdd60a556688231487e13cf1245aa1f8778015a5a056805d30c20b37daf08e095f8837d02f565f1135654ac3602497761f52d96f3a10a1e94619c1c7957908434659da4b41e1541d6f81828cd949e0a039974c0a00d8b832d7d62cc578d36491893bc08728780816674cdc67c60130bd3159b7f13f455ca0883d0c00b294471d50c1b9d87c5e717d6218d8d210b45a4072a0c950dad15c46805571a8317d0b7081704a58a74c27718261b1ba420a15b8b25c1bb325e62304947d0913dec431a95d0c81b47d5eddd730e005d90150120b0733d48148564748cb36d8f52ccc82db75d15509d59518dd4c054539505813c6d8f9639a0568530846f6e8c71d1ed1443e1315e8150b5f5d0380710c59e8105d2184025d152082b31d4c16568141eb1445f5a4bf280f47f46e564820addf1081a67c893e0761fd315a0502f51d7d9267a85e5b899445dc5d1586718702859660287fde93647a27d4e1300d02c21105854690548dbe15415651a651cac80469148113317b65c173715f4d0387ada56bc291d5fb7851f6359f51cfb5ac863d512499956046a6a1f453d711546d76118588ae6e19d1203c5d8ca43980111c1164e26ecb03fe034d86b3cda87e845488f8791f957d0009d1642cbb2743a3bdb81211e674a2160a801484519480a430138e80b1c42352e6784f310ec3402d031c80f0c4170932699842d113a1b438875601420d9e113d785698e44879772001f4de28c0a0d0523dc487d18433544020c6071b12813909df76281678df25309261a01110651106746cc24f80e224c149dbc25d45651236d1066b9d12ad1c0ec065dc74254bc480d83c40c3c5ce6cd0806d0310435638a4675ac5792c555a10d4425b0cf4ede2364e5168fd050db3dc4e648b93c5f647dfa0bd4f08cce1c93b534435fd77760fc740ed7885c30da3471c55f08d649735b08c0d8ea405864d9b97042a3a0a57cd72478c3574b655dfc429c94e9e068dd25d0ff7b9385f91977d017ed2b665d93549d0ec22414a73849e19013788ee2a9f32652433d7f2049c251b06a8a63b5b2388100606320803581f86c4d41d1bd585940540537d3d7910e5c98c154c0701142c59c735536a480394e60c01f4cd633edb6365f02e4415ac586914b2cd40020f3534d77851a0dd6a6ccd15f9511b13729175245d43c161785b32c06675d7c746087f8cd4c8d62303273d6b24014499a718d043d907141545918b141de175600d94a6357a16134414192c5416b0916d4ef0801b545e4278ba6345b61c4c568556209f01c5a2080433895264700e4376d1e572c25550941204d35ce4279ee1189b3c1c3334f77f1820993e4b8a30b0f56ac332dcaa361e35006136dab14532604027006c7adcb3ac3949c3f58191660245f120728e16b910239a4345cf7da054d8853108e754a9820726e15b254df3ac3b6040f4e5d779cd05bce91f9962b9cd1b8eb5f9b51e0e74852569cf224928409213e1c613143605db3f1ae771d52fdbf1155c0f12f10517800876f90d821834649a161887b05746922559c72613a271ff331c0620fa49cda3d1677e607018440e1fe0bc7f5042e364d309d995856e3090f3657476569660625c001641ef2c17607d4745c880359a1d47b6f84b4d1a20b9130a88a65e064c88f75129620ab0cc985b95263cd263a0459cf035e0275cfe7dd025982c7acbe3f57e4ed2a5d54d3214926400,
    0x7160c2f9cf035851f9e5619716b9fa8294e69dad72cf6159260650752ceb2fcb25a8634a8436a0bc58c8f2d06946129510871a079245e30bc4c3cdac3a5a64a1727b1bf0c860198ad5420b1ac7a778a2548ea0c4073a838230184612265121764cb1ba044ad7e060f252c2d07906310c55ac0d2d816704463b6017a4e219c365c582484211987c3980e319d46c56510c782918e5203758c1d1a845239454080425df74688d1a95d22de12a1d3395a003d0862c5658d1d3fce1821163459351cff598774e1d27557d408a14b1fd3f54f1e5960600c77dab691116388e11de61d4d06d0343ec6a684ee3b5b1768d204d4d17e08538f34a8f05b5c261a0616cfd5f54b130c23bd98558654213d2a5d8409b93e80613d2f5fc91754ab7f1742545f4742f108e97fa0a018581bd547edc40ac826b8735b5f8349131d8cc509ca600b650d3159e036757651991668925fd3f229041d052740ce01d0c0619c6896f6906853cc6499a70203d26c1c2f4d13e10341c99331fe3acc74e4746d4a316c6e235e40c8b9750a5491e2561e0569e92516a2592a81d1439d4c589f25d1ed0887b5e5c57f4081f48847d250aa00789602b8dc7a9836acf44610d4400b414d80482e07939229f45018842156735433916e044c4408b13b0c9121465008923c6204070161331f4d56f4e7074f51ba070d1ef22597461876f95c7c01b5a99f439ce4609b1d0e8581a92d0fb3a89a0642628c502492c46c8c168331193c7091e0a1581441e760fa7b91221d9d660f8534420ec75728af6d5b51906b429df2dc5d4dc4e4114a0c10e5ad7c4b42b6d10a66562280407c58c3c9527803f7d9c858c324fc3557cb47d48b048a80dd8d33db01f0d93452e48d1c251bb288174dc90190cd5e4200bc48100b30796948d5b4d4b52d81278d795dcc0015a3734b044964735f3691274fdfb1645b1cc4b121a8379dc5689c6f5421b5683c0e3149d56ac05794ef059780658f4253547548675c62a51b3dd2d4d1d75f90f4d47f50c4174cec440e02417756dcc2811f379d11018a0ac8a0f49547028540312fca08095e135de505c97f9b24c82959c5e7c85a46883355a20bd896e0843a59228ce41a4ba3c1665f5f53cc640796c284de5243e6b1616f02372dff4443b030811747d139731f46d54917524f1278271e4dd31086059cb059f03fddd70dd637d9e5f19016ca97d0595c520108fe0fd1537cdb3d4fc5bd104cdbc3a04d7719b26cf9435f90c0be3409717da52dd862e093444e645d004f1813a9f623d84335491697b1197f5c95f18d53164b7829cd02d325547e62ce5715804605c520100a4724e130225af701706284a39a090760536567280031e42c335993a0aa0cc3a21c3064daa66deb0c19a7941402c0975d6b5008550cae3142a0101f2dc804fd5108141345ec74c5536cc36a5c1795ea0892b07cbb4c09d2052468cd32ad376604f4a15549cac6e14002cc10dc1a2f90973c53201fc77d3e3eda4018da5d015530a71d01924ca651ddb81d953d5ba17c2268c025f1c3269ee06494405b435d5a7519471d575dc765406c4986161db6748393200102dbe139473c93a2dcb85c1da0f5754e96d1b8cf4180a3e4d63c9e84b90577d5056da11340f480a476cf76998b2eced440d4259b70fc9f43849235c7068ca225191ed234f1d03bd592e9e7789633d0117811a48c2463cc8589b848144788df17c251697a5744455c542a1d93913b2e5bd835023913836066571184b0713ccbf005c0779f12acbd7353676c132810b3cd284fc3c3d49e72096011b32b8d718847802023509845101068510b86f6253472867721ae4b85721800,
    3,
    5,
    7,
    3,
    0x181f204a0868e026e5b538ddf125f4251cd025b64d0cd6adab46dae564974396c508fa33d670407427564434ae7903d3d97f7cd9e2d9683586f7edbf27d4f2780e0f8cc7d0266a9ed4ed8a12453841302d469560877420b5011b52c2d7347a105d843d4e24da4238e910dc06e0064a077230d333004385b029cb439909774f10cccb3adc16a8456609e00ce52b534720882d891786044ecdc769d208ce0364d007d0d210e8435c7080ad01c4e40486345a9109c9549101a9705600d29c103a45c534e44f8090943a82d37434f90515b261dc7c083005e22b17314d4d7ac1e304c83f19863c296f19c2c0657847d2e06a549354096043c47149ad699a76492459caf3e5fa4c4b2409ca80c8f04d0457def7f9a1648a81a8a03195c7ada0530eb3847b23031268115509b39dfd26cd50e43f30e0c584c5771f83393a0909428994819f523d8b20d8f1f13b30454389e07b944034fb1ed267a9481dcf51e0121e5468092902162705512f06b5a47c64d53045195fdb45a101168687e1914213d0a0ac15c55428b9010ca6cc226a4c34193f0e0f206cc92c88420a0a2a1fe63ce2309a30f9fb6ec445fd0a155c37a020084e32795200880219bb198ed2e97a5a5666e4d22f92b380025b900229c2039116a4402b5eb4b48181478441e51f0051f15a1742b75982549890602f59a115e035470f7670467fca22ec5a0f8b37c56f7ec8561c1f25dac220790bde165dd116d1682d76830f84d11f1e4b0305432114012c661055620c36148a6455365d4ee191d54ae0904c1d57c21289803a0925e92e19d037b8d42d138264ff49d5f26cbb361138012222414168642b1e329d8768d7b1a89c758611c10f3f5ff441774e03b0389f79858754421c9fc825851088c0f8966ccda6be067316e0cc4130933634b82acce264606cd6d6603380d390dd1c37ca7615f62e19901419399751a8626194a0b8737f15e089d97f41b191471b5831f4254410b73cd95f1172a0510f1f9731783499a32de734cf60686d5bdc811908341b12a56959d7476c4a2408b5cd540809a410d660c37455210484f385491b91d669453cc762be1080827799274b4f3315dd3f56b55d9d3082e50cfe259ba4fc5269cb6464716cca96f5bd66803571280540b748a453cdb754c05ed0c3382a39d311bcc6650933d0d71cd2a7b5d0790a30c87e60e00100137e98d2e17d7d48a764a10b60f4e98166992499d6831b2220487a0be0695d51c3227450828f024418660de559711a1a565d726902c6454c4ec95740cf6903805523590823f0e73308d210ef1f1c562df33d52f81c4c7519564d075ec568381a3acbd1803c50c8e7298846c0a4b4d868c303f0fd426035f4fc429637d0df65184799de3c9f12aa0d1f9a2698dd28423549a61411e1cc677c8346cde96140c755cc6adf738d864c04d57dce500081fd6a3e8d14805b2e4396c8c108ca5135d355c4b6edaf065581551a788c717d144f207385022fce10c0ba65c89384287e912109aa6e6052c55039dd77f9e44c9652b86c3345e769797e601174bc3599b4edb96eddb105e65f9ec58dd40a9ea7a53e4781c6f46e27193271904c45725875128ea81dda32d2c69c4317c7f3b1e87393c7d05d759617f1972f9bc611b75907008d8e70459311c632dc4238c43849d4fe0e42106625be120722e8162819f3117c090b1321577c18c64d052649017115474e62ec3e7e099185411cc4926cf45a1cf409b85b8c237c5f47c1713118801f0768245f0987e50e4f4154ada804cec7f0013b5ee290ab64cb700932279553157e56d96385424892d5c8bf2100f139200354b560b55c1253bcaa09007220634e95914db3699cb73000,
    0x32d8e209aa301692bdd878d9e44d3918562304d94352606499489583e479774f5458b01145d604311506e0e807541e55504a7c1445616d81c912687e1b03f5a0f75a9dc821cc1fc2a1a1006a8445c5911f987228774a4a83f4380bc2034c6071dce51817728ce7cce10c1b84f4da62e0071d5a301840d9b077def84d9252995050a20eda76fd651419b7686b4da0b09d3b408762f199829e812d966188c09131568e40edcb2d43b679141d95069cf35ec8170d60838dc2692a3e04c0ce076c9151e530208a4494936f1254ed4a1884d82a0f36923494d17c19d7d1cd02cbf63421650e97c0fc7d8ab48c3c55d010f0825c9326642e0096a171596e4c76cd342fd1f1c1a55b85923208338266d1ea691722ac0c3b06d0ac19521f361049531830f40b1b58149cb64602871d7f32cc183056761c120da9495d9590900f8b3535db6bd9403143231ac320710248d1b5d32f5d22adf51c917550d6580253e57602d24239d6618345fda3538f27640f2312734205249073f5be4454b6859053cb81046f4dd744280e1c1715851b3547f6147a1001b390477a05b3597e4fdf068ca12986a604127c824569756d5b6325035c41d7a97b578d24e0132bc1c0c9a66d8080613c5ad137d9bf3543048c3d1c82f06c847411c09d384f16b5493d674b50687b439e2704e66bccc3d43a495782bc15758652fc4265801068e7118831256141da4660df2754545a06765280d4dd2fd5217cfe7d494568521847866cf9464065b9b2479413693503da8775ec20cd446cb200cec2c4bb2617c54dae015ba6095351c100c56620cb14e0632282b4f0ba6146c3858b27dd02c461354187318960506821bd6e16e2d5b55280548c8822dc4249110d4a0155fe211f825c407b5a04520e49c686554f64cf480d7d4f8c2460691f50f36858354646520438d36239562160a5e02767c660155b475041c4ca28816075fb0d43972caf23ce83019c43ccf810d30450c7cc2d679ca1b12971089749a27458d0a8570708003908505fd834ae374de5fdb92d10a6c5b7158334795e504bc6b0cb66deb0155f7a07c5f580722128151d5212f2c4ef514c3798486d55c4f0453fd025c99301d2b205e316e091cc375020d64dbc8344e2d5df5cd557053f6f9481551e7e9467a9091fca516588840857552d388e564d0b5fc35344c0489400d87238d983c4c6089c5169b131c364f4ad840410a968518530a9d72709682c8a3a1ee351fa3e8be664a94ec0d0cc4b6d50d4dc9723c098148b0f5a1005ff790d76f5856441e0f5c8194952b5f635c70111f2229492317a6dddd14120281191a19a6b9e1244511614755d2e684d871ca78160c3e8a3639f97de012cc732dceb158ee6e53e430fa7613a1f8f084c04254c55a97075dc253582528d56b8fb2ec291e08f0445c159e932df12249c3b4fd6ade48459f775c04d487159b35d551838bd821c375d8c5e5c91d432614113ac7d841125cd6348dab3a12c7216c624ea67c540f9cf389c7825d40f867731f70e2034d9677cc2c84023650c4365e620c1a798506d96f710b77d964611d1100142c5bb69910044034c89f034022f49a2c4f80f0227d4d0179213c9866f4cd124b455e02579c673ca6234b91bd795a1af3a11683cc8640927585f15de714c98698c9744627b0e033557464554bced3249e159d5028ff8404f4205e48ded7b1da69c747f9373a58a705180cd73735052c09b6a94e6809d23d0e744ac844f1568f65d5b4621420d15d48533398e20e5de815777e8aa7bd1a632102940a0a9e05a4861c87537a11605ad4bc1f61c5a671970fc4300d4d0dcdb54ce312122638466548e1654c23554715fc2f5f44dd8f54c3e02000,
    3,
    11,
    0x4a5c728de010dbf78dc5681b579d2f7ed914512e698ff414bf858c24849f370be2d4a47349e2c893654837e027749820585c464a55bcd55316834d6d7b9cb25c1e3e17d6f9975d2037143c620dc09d892e4d23691370da3275a084981428fe48caf608926c9378346478def32496049ac29d0a3016775c99534737a5af21cd720c7d4d5432b58b635f075190071fc64d1b4d9de4e0975be0b1745371c45664c7685361b1f784c511659d74a1461556669f2744600293c7b20130001174a669dff2a9637152a1d987148793b04f84de87246b1e17a2815d80209398ac6ca045f03d111012d4fb3d1fa5cd85504753c4e92bdc14d5354c88712c0b039a7775a17ac8e13d0601211418a83949846195725597781472cbb46d125741a3d0902b0173ca1280d4f78ce65a4f3859d613c8f6504c2b999788705ed6a025dd611a67d5d70a90f42c327b9032a49a8398f7c44d448715c99632a0f6556b2fd002e8492305d380470f9df7f88d6a0385b83a3b006788ad4ed80391d0211187c60e0c52c0a122855881d5944d55c419d316cb3558304c6065e09b5e92842555480102f9b92860c758f43dc1d30516198cf1f109038fa04cdd7f9b72e9db0cced3004a40907680b105de15c139366138314d371c44c53d34ce71e0d16a96004491189754ac2463d6223c854791950835429537854b5f90d3c57b0f1d258c44011e55b14a82df87f59f110c320d510cdc324d7c279f1770e57b1c968da484c3b528892b93e6b5f3409f4111250788065808794051d1ba6f9c621872405f62c8627848b04cc144d6622df53b48a11d695ddee7e4eb53d23494a91b8a31b52715dcc628e83643f4f02514948661bb63df95c91f4d834378820d1fb3694e140c507176069b63cd835696c0246f572000d0d818dad1dcc04b4281ec6c3c5113f45f784121ad081d488385a2414f0680ea61cc81d1cf5f138042077e80457c577b0e061929445eb810f54d47e405cd4c5c01e4db5810e5e9263895224056714ef2b5e7421330259b5d02e6c0f7530fc541707913f76da92157473934279714f9776dccb5044253c550bcb56b5413682f7715f459a85b9be44c4318a08259aa810b74841f139790bc3e6dd64175720342b5283602dda075585e83176c0311cba839b41dc4e5085b6fdb34909d338ca2d4d90ac6e42009638c9301152d0860f46361d1a2fcd0564395c0e334cee574467c4f86acb67553123ddc52cd35c5d977d0b4bc192b4b2029923c578419e660cb452077439ca654026d547650136916e011213491c65d0c3151e0f423391426995b0791d4fd8e471bd8318c6c4b81193b4a9143b5ed0c4f1155ce03a154bc7b80946290a21e4ec42cf92d0413299e5417e4adc2570da5081c40454618e242048694655295403d657707c1f1fe3fa0a00cde744072006d1bc26059451b4817cd446c4ce08c40494767c58a6c59a3eca1740a0030614d8742ede93418646d8411cfd8256f41dab41cc4848183080d3d4503e9403c9982c4660715a2741b22c95578151f0b9730940a8696c5d81395e245171d9d48148c1053a840165f4bd578bc284f6475025685a3cc7a0b078754297fd613f9303059c14c9c2884b334d6720685d0aa7f5b1485041f1d12b15061d577c8ab2c4226a82a34905649b873033635b03600f1e593265ea50de33402003d8d071ec6391083c847a0ae2742c20db25d8d454058346103805e43a026d82d069a57b0c665dae5fe0d6053253452504cc23cdf568e16440e810e41bdfd3a5240917f1754c32cf22d0215952b2352d628375381103067789e26ed204f87f75ca7541732746a7f0b03e1c88185929e056d40c4bd49799d55c1bc02ccd5a1e42040a6cc00,
    3,
    29,
    5,
    3,
    13,
    23,
    3,
    5,
    0x1d5634fe180220c0120d8011a7dd585a8eb35d731295d2c04a4dcca34cf3410a7490cb0589e070182e8555880e2e427055216716b24441409bc02835055d485c377fcba26c6c20daf7e8b7275e33d1ef4e964521867820b0ecd95e14f374297f8e43f60969d382f1677b58b599ba125836284c47d3260513828fb7947247c1a238d6658152a9da234ad87809694a43149f250010d0b8154b27b8dd10110841d509a04238087993a3b17e481d76b4f13cd510c0b62c0250049d5788d1255a33490858631e00c0900d745652c0c808c1f829996e4c95c5de6f19c25dec62de7064f64446902d4c825fb5f50b7f85024cea189c57c4b04a8ac169c132caf539c080479625c91319820d5b28cda6a05172ca3324625c1d31ec335a57b2cc2228d923017c09924801ae098dc6e5023410e0f858845803f1115915e3b1b8205226a02f0ca1c2bc9c456100ee0865df46a185645124850a500fa06d237e8a8588d56848a4b5fe761b0249ce6c21b1c98e411d81187f6e15f5fd727e83a0e1a55216f1f888244ab26ce86659d5dc3851ddc47c524c1711ac237a2012b5776212f730643a9b148ded5099049181339b467cf81b42a0b04e481562fd2a4494a459401c17d2cd172088c1c5e26e60f6950c6f0ed73931675602a1bf2cdcf801aa12d825545a5f1f6241f863d8c184ff79da963555139fd22028471ff32529781f779d527a8654941e0d97f3b4d80985d024e17b49b7a5342ad3e4ca053b5dd13403274f50b60a225ea48c592b945458c71908740ca957097130ae4f0c43bc1351cfd4254620402161c2284c637d6624cee094cd62d536ac3c504d45f4d35a02e06d4d251e0209b70da190bd8a82c842d8a525ce32d04d34cfc28d8465c057996108ccf5919a2a5942f87e074a66020e6a048858102c80b364806e52b510113541b571410a61e181420a51d4e9db7bc963cd49300916e8745a4366a8aa2c9f386899619c471098184bb72a062d4cc0706a27548841a861c43511cc6c4077483f359f21d55933dad7511505903790c073016558f71c485590780b1914789261da23686e49cd2370122f0f9735a36cdd90c93b7550d3f44687cd05202b83853301201c9eb0d46d1b93d3b2035399303c6131cc3649b571d5c5787c07c4782cd14a47109188675695cde54583e8798f5194b399cd2110815077034062b8a018445790a2174b384a1d115b34611c3e51e0281d6e44f368543e8ce0e92d83d6a7782c558be35d2c5d08b0fdab424bd125b9531bd835f1230e0411e85aa003c8e20a1706dc5c150147a4563ea1170dd2365682898942cf44fd96119c87eda40b5fa295301114757a12441435651b7e094248b520844085620ccc5285cb0d8245046614d4e024860993f23d25571974bdd60cddf3b9045d99e4016e4188e4617464514054935e83b69d37024820e9546e9ee7f8b9428d75dd446c8c2459d07a9c6024600fd6c7f82d3446824136139ac2b4b456c7d625a0030de6d5507d175751057c8bf1a8df67d6d3c86f1cc214e8ec28215218764545f685e93fd7661c317912e065b637dfc53919565f0779a13b98d38819350f26493c83c308348919d067e613631d15107b0a1bb61d01819164b5093783962a07785877b8a18147074c1701c04821782b5e6794677a4402845b7944b49cef1a1e1780e78519b0d59f699797f60247c5e7e4db3e0735ec491490718c1c1789a0ed2639dca0a4576d5275251f3108f0b46b0cdc7008342d4e6675398550f794b156da647da713e1441095348f0230755c9f515083080fe60c8140595040bc6f4205fc7a195332180f270e949500509286ee1a0bc3d6a40a0f2175b1e46b55786dc3338c1524262b9be5a97a665f960e162ad356a8e52b918270421343208db266c00
  ]
  | 16 => #[
    3,
    0x61d6f08dc00695524937259d63a514425694712d355277f1c9770a5281104f9040210d51c7521864368537a45d38ccb420b63112c5112a2e05b03c725c0040e0a781206810c404da17d0d772ce655c60658201415648dde63011210a47eda4489843d82f39c4f6fcff4f4401002a2a91c30dc709cd54ed7d6d5ac3a5080adb70419a460ec5ce057a1da4084d6ccb82b5c30edec509770f8a82d80e0b0e83184e364bd1f0ed4c0a95216e67c3d0fcde26d494f9e626546501a813406468485ec9c0406d4381b379f35edd77ede85003c42cf93fd39465956dd785c16d2cc058705e35d5d1a8382c4c725cb0075fa7b11a2a1472358e7998619d5a7ddee7688d4393d27c1e42109040df1c51e5e58a1c59c0e8867a4ba744f46eccf4946f824b3821ed6ac1a845d5224361496c619996bd193e8b46b5742f506071ad1ad9d4cc024745f7f91284a0032e192c48c6d00a4f5583561c60da7268940a4142b585339fb4556120dfd248ae85c3a48e0e345202fcdd0ed83094963c45717d8d1d5df0f4835050c870c8188ea7e491860777f1c87a5c66ed8c7c00b86e1b1fe1a2c1d280567649cc2a8e42bd17805038160905c8f8561d5a06e560445c1f44e5cf1c5ff3dd6832217675b01b04b4408e080d219e0f1506247115535a06a497231312711f83c3b2847059551710876bcc03f14b4943213e0b80c540cc9b5b94c06cdb1854a229230f0b746db356d7937c0f2787a1347c0521f3e41232450848bb6644a49039615b639921755165b93b10c1d180782e5b84a8410b4ef31a0a809f94c4aa6f065601e05602e2d18f4b5db1590a770ac4dde5820c9844525a8d02813e6014e7498b0cc9a624590d85a440823bcf02a553520694ad8718410234fb5b0840ac18051946c1a34bd26258a2355c22f59852e0319d4d5c113728036b9650919e71107599f2091590f47b355fc16cf21b0f50096a2fc686e45146c733543340cbe37df05303456213154fd689a21e14450899735364ce020392f0596341de921e1e70c56235be09df53c15202e0884c8b090217e13861db56cdb40b0f7548e521c6a4805c1f827858e7325647cdab7b1716a1b27cd0b76cd9299af869f63b885645307400772858444e2285dc2b0f14c102381f843592116044807d2a03f03550568d17001c4dd424ace38653c540e902ccd2d89e849bd48d7539466634b2239f117ce133dd835dd9505017d5f7538bf20493759a962098854801dd800c0a06ad1d234da6c96b5d1bc5b91833c7f5a0357c4ee67dcd2d5e47ac170f5902701f55c921c55f4ad9f2159625a206c6162553f214f6300a664c8a055824e612060b16ede30f02c70c2619d24010fa1f40943618081403399386d0558895121d477deb76816608740d215360ce3fd451102d7f0c14e4194ed5e2f8dc5989013815584d380135508470ed9182932660c6035ea4dc886617e008a3851ae1e170505ca051e15b15b302110a4a1171c1514e02ee077c973460cc84c242140d4e0c372d1b2c4896d467280d66586c6c4ad5a431416146c97f75822149662a0288557b3210e2e07e870d85017a34808139810b99b7fdbf2d522170450e84949446795005847607cca3c4eb5913a80d1156c424f157841600106b7212b7792e04d7c28c01768c55b8fe19c81255a52d55c405432660128c9d5a1b1284b5275dd728f85bd250bdd35e00c52430435e72784c291544c9625c061264134e455051897e4af5c479785335adef590b901c3777610740c22dd3441cab499b9161bb061aa3e976131cb5ec43775ce4d5c4600bc488712d5c5004d4199fe811972d0253f60c575720820d2ecf351823125281214f57c2979588530fc2402b3ddba6cd41741d16d10f415d04689f4446320c3e5bd2940d48031e2181a664400,
    0x53de04b1f1555a5221b02bda2129bf2bd73119522f95e195551214722cbe5093f5d8bc75d331c86032c296fc1c3d8af2c4912294f509963644e529f53b0de2660b5b9c84f5b5419f75059d760cc701e241c7a0f4d605539418a60d49850c940983a724f266df81a8f60619b615944d92f0753622e073f4685318a214a7610f1369656e15b66517459420998258a0913d686d91276dbc274e20c5e644918671436ba161917638954824050acd7005054a1b32f5cd73c66635d56de1551d2b5cd8e650c8238101fdb976089375d94dc2113dd11157288859334f5218ce040060de1e331c57c45a1dd867b13045900185026c17d180d852618539672a2056a53a79c824b16b7d0781f9202a9ee0587f695dd5acd35386c26de739963670b76890f191012dc1475857544cd295b40282a158bf5f8c9590360dc1b1ee193a5fa140267dd84764bb5f0836343983925558476809b085916ddae4244f411e87c524199f908e02121ed394171620f378a36e1cf08418215271dcdc5285f079094746d229b62900e57da6089e96d18b5253108a1c635287ed500c8e45c41308d3e548c6564a0885641e97426cb6635483e44c1c4463b12c6fdd27ee2106dad2a99880d0613484050e7060b27b82f1d1576211a7e4ab48d8174433202133c9c2721465dd1e8209e7b50a722114d9cc1e4b47b1627c41a42d8c33c9d4c8744997504cb135dce4d5b8520fd818ee011df6107c119ec6fd340a60a318ec35870005587f9614a43257c6b158355b8d445c042bc035a56e56dd7058a17dc642720c378543451f7bc5c3912262c4587d0d46d893820452d07125490c8412b1602904b554e0078791ece13f16917d8d6701f878751f0ff3a0495358f6a47131db72b9db8140a5242e8116d7e07b2d90e76c0d38c0b5cdde6897a4fe1f4f4a96cdfd7a4a2821c727d0b4fda1660f466de30605d1c1a3554503717e311993f5107b1167b57b164d517d372ed150bc558320d614d027d3c404f0098fb2989a77e00224ca36d136b96618d564242d0f5bb870ac5b14d588d11b1a74b99c6f9807908f6392a2f9ca111954709f328230dd830401e52de46a178225d02f5a80819a80cdb40c885a442355c07404d1ccbd3988002476025d62192e340b5551ab2ad5f110a4391c6850ea0b1e16e997360b8884cf6d81240c44821b122c69780ef345af1316c7dcc3634ae250da47da45190385d3873820035b2734936788a290d9230d28896a2dd886e9ac19d1c5d6102308d7e06e1b61d0d40882c587d4fc2e05b679f36eda01e89036c3f2e214169351621a1283d3fa1216cdd06c270f05e1d55c64cf76915a7894a204875046302062585c979c3426c8b49cfe665f2330193e9851246537c3c035e5494725a1eb5940c1a4cb0857c3386f211ff2e0c460d4b6b03b4cc777359303d1d8659e304ad880c71a8e96ae031dc161c837854407f97f824ba7ccb33e4e34c56f824025a5321b8c221908519bd4ddef2042b350c037c257611b30d5901a017d8097200f1c0817608e07dc43194c36d70315dc380f3480b0635fc65a08448a530d4417861565be7b0077689c1948c2e9515cd264643844c9746192215aa2850456c564c987038e606c5365171754df7fc99169c15b84a7b0e54850c848aa3ccc520d3d698fa6b4512bd214c03186892270a8382205f4730ac951f9d3790677980108d90411f67ca0677d2d6303053c3e0f5772c9f44b4c12e86a6d01d36c2c42cf930617704eb295d8135f04c20e0e9cb061fb0d123750221a929839416b052279537f4f810919375da758e8104b9379c34f47d30c867911404d5d00d1187028508ed095a9864150f14064c11164431f5455d94e6b896441ba031794fc7e7b424081fe7453b689ea451d445e1b220855359f6a4481f000,
    3,
    0x5392e4de175ea2068a1e6260b16d4781d2f62d290d122410d4810f8794b8354306951b2b8445fcaa614966901a0a5750d18e23552671e431060295cc6ed33771955cc2f59520128a70dcbf6e4881dd93488117fd0854544655d6640a62f5dc0d06d37c6e64d0e3ddd5265b0689a76a1b2690816e49047891558e8660284719c14de00f8f77400525583250861897b1b8cd3e139394a31456567d483ccb62b853265ef23466051496ea1d4ddda4bd240459e0d8526051c8606b63864320323e0c37edbe0c5e1375b4218d30d0f378ccf45e1f6dc9b649fc0c523734c76d8925416e790b231ccb71d071edad49d123f8344fc1b4840a222190f07a19cb068c1e739e30757c6e8552e827218de6083e2ae0555902214fb6dd150d20d1744c239e55cddf6cc721b8d806c45335fb408431dc71074c21ea0948cf4794ec4757474c332e9980bc8e4d4bd774af85e212481f395c055214610d55059b09984865411d0e2415c580566374b5890d23cced5ce0c219cb1607034904818897182b2201d7f80845d8b4a592038fd18c7e4217f7ddb305dd7084bc1fcd72b814080e9748ff644fc1dd017219188cf13754e5bd46451513952a620e4780d07b09c801813790549c090743640cc6041ca0f91e859b631099829793a0da2f586365a44bd5e0f0382c4ef59c7369d96859cd2c4d60f8c1155285708425422790954c1a65202a6cd0d7d9f81fc696bdc34392b274c916c131e9c72b48b8155035a08024ad2e953500a835df25a60a4a03c210f24fddb2116f5a1d2829ff261c1278783b8173201576e040b9ed600931f1628460237cb738450285f73ec41054ea6b89f820a911d13261d94fa235fcbb280f5840766161a449d82c44a2d87764d1082576255ba4f1032b49e4114b05d646e9ea25da582d160d5381c97860d3d780c5484c04adfa0a4ee70de669d217fdac36c12878eb52c35881c63e5427c0ab7aa030cc9a3285d78215479871b0fe4ac10528be031bf7005a18c407045b548070294c135fd810241c05f47e136a914031457982e0c999229ab77d3e4ac0e3990006cfa4ece574c46171852f5aa1416c2e1632f49420130484482ca1b48a0e66c3d7184f2b9821008d755c82bd5819880711704785e1513f370c8428255d5883c0e031df362821414396ac0c6fc510943a6d6125647b41d7a3216a2ec4d3bd5449816409d37a1eb15d3a615a86bd5f59437340e32b5f1855bc1e1f53a969301a1039682e5e9709733004b135ae1b9f626d0f3912d2550c4158f15cb3556012ccdf7a0b16ac064fc9d51d2677c5c3061807c260e95c4c5b76dc3173c85035fe1e5b5800ca568f0114db34c592ed716153c7891914c046d0ac6b51f0d95b0421603082464677a049454ba155c265d60048f97ec423020609d4f860542cd59316116b5b86987f61063798a25d9ee065800316b494dd29c58339353353b1180d4d92c3587d2bda32190a79dd146d9009d7d439d0150027d97e3cc741059709c030fcf65c8186cd72574751454a6686224c291c1f938dd411df003e220ddcf384474d8b9761326d11a6cd6186d892798d478d11f9dd5551d2a117098972359a2ddde35db16e9435006804c0f750e68258a265184287c669af47d4d080a04b8207d0b4409a0580794e81c2361024dc92fa07104c4194a50c5a2858e15198c338d9515e70b86515df4011ec3f45665823435404f03f76c197a82c7f8ce7ec0b6a127341361c5312cc2d8148a4786a010ae6ed370619d0e84e215062f95d1a8a1615251fc6f1a9678750b7c86c2383b54dbb5096d6688f0d5a9531b9241097793431ca4531bd4dd5a0c557315c418d944c1777ede8188cc5dc0182511489ce2b48751861384571419f5fc98014838360f138e7561e24788c5061c0f6006e9557b556808dc3b400,
    7,
    3,
    0x1161e782035d61121def811f07152b591e11b58e6111b699af771885dd742bd5c858f83dcd9690cb5941301803248815ec0a349282f9eb660cd5852f0f5192894718ca7379a9145f4605b5051fb21d135f45f2999f37d9486c8c0487c019975460083e041584b70d304eca42b096340802046d0dce9799a3140bf16d5f2d5f6480366587d88069254fc4146065d0d2e56c7790249115091ba43c583c470210b72d206230d7234c319e18418d3368a846527155dc7cc445b520644864e8311dca127d2260cd5888af89c097c82c14144491ca6396533909125c15cc6a39c8d0792d449e8011d381837314ac7d1671c1c4441ff22d2a22c52818430dd3d2ee194edf55c57e5c887314902a41c7bcfa07c35394eb8889b3fdfd6dc105d1704fcec849a50395b5d4ab2c9107e0215f46b030058581703c5e671692548f30c59474827b1bd6b05b644b459580679557c8f23bc188709c085f17c4fd871e53fdcd528f64a9036002753e102eccf1703d128d6004674de1373dc56d5b64cc39181aa7c5da5c5de6b8730980e13098125c65c0b9379911ed455bc1d1adec4a601684c45ad571d1fc830c21c4141157d3010f3c193481242a4c87c956559496a136064a6214620f1776d001390940b98212961099a74a518062053919825e1f549815c45122c451711a89868761df8290c710d16f1591a4dd11824562257482671cf066c1f6b0b236db82603439d4a14c383f5d715a21821f33dc936d1f8301500960b09047034a2194cc29616874f54aa204660864142525cb5c0ca4cc3b2414e7889148d9c118ea345392790148c8e091fa8600280d8a745cc0b8a047d3b150225f8891ec923b0b68612349dad5748440d5e3643c3f1c74701b67d0b00cae058dc24d9d1c9c24d8e2574ef8016d60c330205d029330cd175311e444251544d6b9127e9d116cde1b06f446177dd85690fb2dd481704c7c9c04484e5f9c348cd28995d7ca1561db93061b410e73b43f7b95258c4171c9d5a8f97fcaa0a1f71c17b3cd84820830d8284c1f26ddd57ad9e4ed0e7bd262148b318ff3b4d8350544e03073ce13d06c520153060f8718c78dee5e0b11097211d057c4554bd1d74d6a45d9204dbf305256f8be424797e88854d113710a658a91d5624cd35418fe505077d80f0e54b235d2615b10654311404139293bc8a5c87275c575a1db5189e33cba4bc63486127e1751a8ce778e5774082dd4f7fc651c9a43ad7f84199255e05e93c75d3f41cf41bc50454df541be70d4110d6f654b3800990782a4ea1c41ce83f53853d731d0560ba0d15cbc49dbb31471484667620c1d9dd511896483a30dd45ec4f57c7500d635c56b028f73b8e366c7b418c13ddb468cc03f09522de33ede95bd0868474775c92495874934038e072187891e7179ea690da048f105596461063c0a50fd325907e5606e54c2f7142e6119540cad2f57a1398b7fce60ec97291215687826a1a61d71839e221429362238682d1b1bc6a4ed5cd16435ce70c204554c1980b752147fd37794f31c16844d2e278321881a7ace42f9b778183691512611c1a1644acbd008484ae0a16461375cf014d0418063c5a07950028dac7f95465c1e119ae8753a1f4db3a03e17dd68298d730161a19063864820075e1a2431fe88d5356d78135d00c42b6f576405796996e0e41982442116245e8bb5ac110a45a05c536f8c76e54d21da65d1ab090ee0fa22741d966960801b31305c3e5f91d95a7d5ed4ad861fa095320283c1227cc67b085449466599a281d8818760c1b06bde67584041823865a14a8d46509a8749f5612c3c4a325a260b94059db245c0d5aa0e84c0c7e51f16104818b517966718c5510c935114388775099b42d3e4098f73a074207a80dc8631a838e1d24c4a7d8b04ad31388b8575e40487f4857c5f0462e4493ac00,
    5,
    3,
    0x85e56d1ca681cc6fddf119322f1d9075f4379b56858b0c4f102586261776f50e560d8130f65e4c17088a60c1f56c461496151488548b2544f2691b15bca93e910199cf05e17249e746e245ad088257a1d9666bdab67969735db550fa316252f8e12c0364912149cbc27d521b0522261f1d0db47d424a9fa5c8ac7a8325d5aa550d9478965743f4301b30cfb6d13d865d84de230c9bb5289e005c53cdef1f47a5a093488e54f9bf15c79630441213c2a87f7de181460e22911294254ce0517030399807189d80a035058408ca81b81c149d65f1736c55f18614741350fdce888142757b2bdeb499d34d18c421024247c214626dd8a4698174da27b0cc4ecc240907319724b56086cec73d5679ca40f61370c387883350095008b527c5b6f1c64656d55e2703d57274506b9d20e1501f1877c20d690c0865547403763dae2c4b84a4f0524996b0dc0b5b278c5d4d8b1774807f94643c412bc754056e4a08b4a959568ce5ee10504150f9922ccb704d7856c24370194f60b4e05980d2917e1e31185274e35c02d7b00f139266ed17424d76660a2112d009f0578cf5643a8a20971067008d44e4a6235376a9223b1f81796823d6f15d41220d00810d24d1c13d0632220169d1839a3444563944b2e15d88c926f04e3cd9362c12578276bc5a4b52a645ad32421290eb575fc389c172216590ea56c5337cd14b4ee5bdf56b98f8703e6e0548080c1ad20194494348d7b9644414b3d42c7b9470a8d54a44c5e124541fd5386934df7655da4061565e060f5d727622849a024c0a0cd3f665a150c8f098897e58d63d4e575f25d12f654355047b584b02514d368bd660af379af28cf50f8df8588c7958979629351dd121444d0da3550f4fc70589053b5b3529764e96509d82870297757571d382e03b779d07f4b6238636c08546d344240623d3164591249e65f574818ae599c24510a058b967c0b0054c4c0058251d296112a97d17cc96415e4a1158749a800814ec3c0c9b42bc916c88325843334972553034cbb3c07667d16615497f95306cc56d840465f65fd6a3d0f965c5867d1a3ed8e2a9fb6b98883c2f1e4ca554557fdff5a5ed030f3015cb60cfe22d126493a09a04538f451c642061c6b4e234d251c50c7e9f15ca19254e729cef3505f6a52e124ba835b80e0c84cd9c4c1ba4ad3663d1e2615a5fc90829b715df302d432c1a90302b6750b3a0116ec9b3592b290203ccb3425ec0f46d8791f5e9a55d9830c621818f7430b47bdb64eced5f8aa46c5185c9444c074c904250280b0c605d9e4455c399ea4bda6339230d0fd705004f8e823e013261a87e0f6c04827971821e1368454d4391ad7e4ccc3551b04adc3865e81111b56d9a0a04a570732a4e067cff4f4653e8cd3a9d5684e94dc01191517e86619d6b298171a86e871983f17c690710d8d38347483d5804c03651be1e45c3b05e1746c58d337687d439e0458318307e0c17f06c6f02c0268e006e594680d663de233c781ec344b1a73a82e69cad5cd0369c98148725a99b495c4051ac2b9406659d248a52280486501501975aca7538dd0ccd26409f2714f5892c560867899634d7069a124a0cb7dca27344d561951248e255de1bc8704c0e6b1dc5704f300237ee284e4de220165d2081817960d198a1e9204186f5283c4221300d0a9996e5906b9bd7561b1b49c7d0e4590084b9e31b8826607759de43ec264196749dc96d5c06b9c87b9624e1fe4c1a88520752c6a4786185d275d5147ee0c889d463d6c204ab5293b01d3e1a1cd0d4e640d637dda42f5455be021a82a73c106919f0390934d3901e260d0686203d4d0602c5b91446b7801a054a0104a16391306813504be2855b19ca3550096b8fc4001e351c758484778f87b04204518724c73b5551b948848c4118bf01df95b4476cdbc04a1d2b81d52057409ee2094a73c00,
    11,
    3,
    5,
    0x3b9f40a61b4f5343f5977ddd961d9d5c2220317d8418f4d4dd3f4d006032430743e4fa29c5c0bc2d650a357c30651af334d3458d5248770b89b17848644ca628ac448074de0f0b5c662987871a8320f1225e4498e44857702ce64c85544db1638602016e8a87e1003e511065bc9243cd47bcc85b9cf0b59240cc12dc375a8a75e0ae3505e0ad955589d614b45b1e5895071f62c3062318878585d7788ef22dd34993c13dae565a2751384e6125348c36d224cc3a218041097679ccd738490c1ab6b1ca06d786a88177e0474c400841f1a0b5358842bd963587134a131b42331c335359a091c90d4ad070d911d69088ed8284f22c24004a62e8903d5f52b04a5e9b07c50e03438711e26e4761a1d04798d549d41b8964f93b0e9467bc9c300eb5e46e7550a1f5b50a9a6045be3d0415c4726a4e8308ab578343b22549a214342583dd688c4d76808519f0840ee0a8b1291f26a8e93c62789cba3f9ec059da364af4dc275d91500a0c0bdf63fdac17e0d27a0a660181c11b3ace72f92c794533bc2f510da078933a54e7ae10711a55e161871652e1e102d913b55f121562dd3f5f4a58911a428582b967805307f5684e9a72355b16d3e1f9335e5b40c0ff8849702cb97c5283e91678e00450f40adcb7f53d4e5a169c2c028892dcd2211d1820be5901112c518200112d35165f36f89e6f1093b4b03d429884943c95e2406a5445b798a46f8572747c164bc884c4595a31d80970dcd389f8825601390064c528409a25d4c0688e6249507ce140cfb7190b70dfd33dc3208dc4191f1bd204619f371904ddaa6da038904519859764fe0643c59de640cf630619704bf3fcc25d5660d9c168cd749043260cc71cd84d02b6b0986e5c846d21579f748dee2e5134b4f2179ba1f5012b8500fcd13407a1e4f02b97336541655746ece5400753ccfd114215605d429cc69c62645087786541c6d2a5842712718104581141fa1e2b44c240a175456368540f2065cd980f124250c01fddf671b67a5bf6b17a7c55a0bc3f4b01742e26374994fd9b2106f3a8df66df12e9c53f4807516a688c51fc44688ce3b98e1f1de525ed3c1fa3308864d7b6dd1953df97dd02399e01d5624e9e96c9173980a801a439c147e18b566173e816755b973d035e8b25701015e2a47e167f9327d0e385891114e20f8313a5587acde4fa14698f95f4cf6f4220b50c33d937a55585e1f270f32156b325db281990bc35509833002a0d1255c88a3990f844ec785ce7b559060a05d9bd32d492cd812841e050db3f9445ecfc1d96f7dcaa4b86646461339481620e3d1318295d185b87c51e4641525136231390520766dd52cd0d561800920b49cea28036405822211133039158a83844b50a2b5f22836c6b720693457f630732b518514b71e60967989201473712a4dce08696d625fc176156d988652294d070331c732dc05ba01508827c4424054f4ad2f5ec128180e3503b2d06300c9f0114d0f4055d15285d576c8bd7361a598cb1f41d1543d4cdb73340f3b9dc5191c6907f6857108912604c63ed726c9d87a52d854f7450201c81970563485052b868324852420224426396202f5530580b8ae2d1e0c30ddad7e21c2999e4de0547d5144d4265e082687b67de880140451261dc5a179ea418034e1450bdff6a5ef40937879c41417e5e175628470c54a3fd795804e420793e9944693a4998c41218019dd545d26902861e2419cb3500461985f6655024c063848614970229e33a01c3d80c435fe221546a0b88507d834bb2a164430b6855851711d0b2117188d3f4f58b8c92c9b336c8b4216c4f46c0492e7241b3c9b264c0212dfb19d5c4e97c8781a7a00d4d5a9871a070d10224876cdbc6e9291cd2b61c8389d8a07cf870ca9505c264e1d2e9bb6359c2a5e70048f6b1861a1232c4a2844d65394b5f02e01543359eb180c73b067094647601310c00,
    3,
    19,
    0x451b5645fb299a74498f3f1e67318011cbd0a5416d954059360691480ce73f112700b82082d4a85e6c0db0400575ca570097560442c530588d9784bf1e95d0d47468c0f540e648c0e0e87332997434084551a69da33f61c348cd5f6126d9aa2f5ec894a382dcb440164701d68d7f80d878681402c095c8d024d447edca5d08006c3e844523316b4c49e04db873c286b0647d91841a165a4295a2256b49a4640d7c0cb7fd933445b86cc72acc20d83d0bc1f25db3845e9381cc506004a422875068111f521bb6f902380fd8003b8ad79514f02d8826a1252b6243856f2212b539ef01961785d55d0bc695046c5bf61de2798570c8b740e0a24c723f12409e034fa1d524fe588450e94e548a86143551cc0744706cc757850d3f88e15db63b881328244e98e0547867c79461fc0a06e8513202ca650d2e3b1e55cca70b8a98080a6e1486584643d5255de446ce2061de1d94931847021f9722082f9374d4485620e885345cce30c6056dd4b108af3dc6f58189291a902df23aa283c5733880c4e09b2e54d5ce2c7c13549d461b4117682f5b17d1ad637381c3d42720a048541782cfb7999f1f0127f195509b93b59d7a07b641823a17b28dc13654f34031862182897773e1e6c8927986a5604c0e02b781050281e256190547c5a86c5d1500450b7509f211203eda026c0418928764ad46cd6809d9500407193c468b23d4ef264673d4ff5e90957c874b4182182e4d4913f45d87893698668758885ccf2d45176d5b1fdb4701a2099da778950e0a20ac347551b4ac13844b4134994015a3e1dd2fd9429d333156d47cd3569ae3b56c02584765e14a9ad3f53e0fe300a12358a272f8f9685928984a3c1d88a84131c8a1d20676cf42c839458f713d6a3388f3a1476f22f180da46443489a4488c139cab2d01b571003f4944c970078bb600303346063d2c3ed133c991610e42c43659929115c815d5f480d7678150c85f5c196788832411e689a63709069dd23806513590580c83ac42084c585c4f2696835df10d955280dc2ccc97d9760ea1b029dc31611299cd6ece86dd677884e899f6282262162d2d02614c3a3ed3d61621381f71043c5c8b31d938724ca189d17097151cf51fc4b5b57270c3718a0b4486b74ce5566073714554c064c85a3d4a1815d42f1833558d4c4e15ed5e025db334fc775d77b4025711d2ce2b14e093bcd44ba136dcba25c7d2a97e1b8544983806de35e82c8c4f81782a0e1ba5c511039e8384d21389d349bd0cd3b1c1212cd016d4772318c161d0719653a076858686d5982c508845f04940116e0d6d0b97548c78dfd6ee29179578bc9c8b40b27553488550bd7458dce8720f14086221c676515198ec40e1f5c5568b88d6f04d3dc105e0497d0611d1fa78c25149b065dab720d5274e91711c14d0f5699e784ac730d10757816caa0d22e7c071669a1605f33ad51521b27503f180f1748ce855c9571ff330190583358e02525c3159af41cc323dd34e93160df8265b76960c548c63a8f21c4236a058810030a5264dcee629e05b175504cc1e18b38462469b18818635d1966a221ddc26a4ed7da1050088328596585c8319a09d58148df3810a5789833d278694321a1a219f46112a89ca0088dd30832290633c9e77ed5c6a06d35215355be7f8b1514b079496238b60ed6e1050c17d39521fe1ac564bdea791c75e0be4156447c213cdeb70053215815cd626554c040d88bd07548b524ce0535d650166788c432dc02081a2b98a4e59c2dc8b571cf4ad03308de365c4574072887e2213a0b9593c9a875ddf568ea05d7c818eb1fd9b4e1167452f2d5425445038d174fd10308ae1247f3f9bc531407e17a56dac4f4fa64d0e4e1854bd225487a52169406208a6178713f7f8f60d1ee1d8897e420801f56eded142011262a6cc6976a143d1c5100a467d2d5b8f349884395a533a233ad994cd4a5b8853856045c00,
    3,
    7,
    0x3ad72651cc7a9718a9658a134719475a4922690379c7c324e70387808d2026c218a041550751481e7200c3e0468656b759042b5ec2420f1c80647997698c40c9242d99c2a9744b47349dbe890fe2962730607400cd589572954d5ac278cd2b0c4cb76c94090584d82f5c8650086e41d9874060481fd52922248908159a6909158889850d5750d3526135c1b71508d8748a6bd864c50e4d0c86217e0109f324b94286127016880527384a6f4eb850f715da6438967a22c05cbd812053986640cd70d9533b51d3f5174b9ea0d82345cea6349e76533611e670045809164542b7a5a161d4a5b0b12120a7aa0b5841f6b1de6ec936361703cc565d9e548a30e5074bc22459cb508c75b5ba25201630df2fa2e311dc555733448b774a5141238c0ac0e088035ee4600146e25285130a5a32b8f0789c5709c35f4591d9ab5713a6c62d5e4335b42e84ca639c4b08cb41455a2e53c7d895821606d9bb6888f54cb62f10a0e4e24792c8ba162f9a2040e568ca84583228882720d18b03f0316926ca03edd57d82c4614e2197f0a97737812789c437457471c14420c7311e2408e6988c450263a0bc57200070e142cd68a9291b9154b56c71cde8a53673d5541e2473c4d11d305114634cfd81cf933595825b01f9fa2f5518b4ca72c15809a41715e2a8113f436671af4b6105404e1a4fc589ad57a1f5f50c43c5053d3981cbb36cb8768e05082a75552639d9644025a590490f44d4135b0b53313f08d88179fc832328305617cf82b5802259478593399110dcaf7c54b1c8446e61d0ed702d9ac37df163d3d0e1aa4b83d3a5843a9661692f2e18f579b4365f44383005d58875e771d1a7bc374b40e0605b5900d1b471595f054e095bd41228352d16d6c0423a91b65405811d45e8862e86c3a1fb4ed196c4ad499eb41e2a78cc97855f294fa31211611487013269c240fa19780a966840611fe15c4c1418c73564598ab075508240b11556324da6386f1114f3dda95e47f8b1b62d96f5d5ef25114540ec3052d4541b16c703911c101b31c874639081a50f0b9e25e9283c231488c05a5b85e5896d97c32c5f69485094d95a0197b5637787d4544935c3802099130393bc7646c9c891926ddd169c082958788138381d87a4b24a13b0d5e504d784b8e41392a1a9db0a20e6006a85e081696a785b26f510790fb1959d83e14419d72c0ef4acba0c1ce3d9ff830b00b86d09c530f0a47122b605c90a43a235767e41854e2f4cd12121e44e97b5e937401bf28429304510483128c2807a3078a1b885ca0bdf2385bc8bc874285527864030f638a22814e61fd268404f12e268b21a820c361e1c33612548486b03b2c5cf7ed4015e1829c0f2bc9d3e94c3b1590a810355d2705ed5fd214b5f77ac0941967888988b8bf179824c6212c86782c798ad96238e938cd2049f668dcd3505438dc05de1e8ad9b73c171192e571d37b2232f9e30fe200221519db53541d19dc6141065a58a5309a899e886d996a9dd140a123c817497a85cd407544540d813cc16a20d0d4044a4ae02c69871bd6c50914083631f96f8806a4f10282d0900a47168171c779de927d010c9c84295b3647a290722516e6cc254d8e838df352803040cc6b8474411f24962554c20e1275e83c5001a3bd0d040b7130ce559020ea33628a756d003f1a00a53532a283055d01cf3510681acff65407665c27f943171f54e9f81f0ed048c636d8d48cdd4a14242c63518e33708402118128f50e12548c1c7dddf865547d1455f47e3ecd08487b35e0377a020ce29782063ed83419492ec625cc5d6dd0b1d84337da871c5e16d7d4513e031da0bdae85d915cd79755d65c0a2390aa7c83e5a1a588204730202306b56c9b6d58e7a8be8205a6fd8b6f0dc448f26bccf5f4146b1a70a1b93a19f831b164877019e08845c4383444d3143de134175784ee6b50514cdb1cdd00f55c6b897835617fd818398501cb370c00,
    3,
    11,
    5,
    3,
    17,
    7,
    3,
    5,
    31,
    3,
    0x3f9cf516331460f6bd8c4213a1c5bd2713b0d11b2f4d511101218c3174617c48d2a4735044e0a0262443c5f4220419c6517e370c410d64329af054020cc4522cf37b0b68481f148a83b4a47be0900e0b2507c1dc5a1d84b1354f635cc6aa3a2b5943c1f73d97956e1c36a144019b561ea094e71a00e270532d1a085e3662108558eb129070a8766ddf213da43fe101593f4f4bf3e4504c5e82387059a3d021d71b99239d596aca9469f57111d0282d5057833c4229c311e45d8ccad5a497391366c189050f6355f35a1ec0d14d3e1152c84d6a8851bccf5619e1443d88220620058c9913c61f0e565534933c8c70a87b0980c388bd8adc8105bb75d310709c350d85be0852cb8481e734d51480e23f4b75d9e4618377f9a863c2080d0b8f96e7bce410619262172311e8355b625327b1488d80667184784407758d511d02f8e5210ff3e60a29a2e3e4ba5aa2881c18438d1181860a92b3a14e238ce5980d22835511b3488630315e32985368d029e11200926c52e330742b5465ec6d0cce37222f85832161e285e3c5f5553f1617c0dc21a31779ed36a247f8171b962345424b0af0b1a21f5952acfd701c03444f83d680e13e4f48b748894511f039d50d0a535a003c48f2f92d2e1ab19de13f81a7dc7d0817d398368110f1f20579c9947d5d5a20e1a5821a0c559ca14058b108344a1c555a1d89cf94b8041418a140662c9b64b93d7d9d11dc6f08a23184c11a8df805818503f524522247f8bce13e9d48a06c5658e1cc9b120843f90a4b85f818651c09620cb5835eb09e136649a51c8e76230291ee2a50072cdd61639571a509438191052a524078b16d8a7800ae4703987860522321397a518212c424718ef2c1127581b589db0dd56020494e1dd874cd7d20660d50865c951dba0818753a2b741f88bcd376c5e359901f5114ad538d0871654b39df45c4648a9205c5996304a634f83d5c17a0770b9b91ed9a6c4d77896f6c1306d1b0101138c0b07dd144763538c5477c906220d0b4f2741cb354435dd7c078c9810f44ac161b16b89da6871fd5d08a30db4390413021281939031698c07a78121845742ecb92357f11dbc7a0620404431e34829ce0e8a04d6258dc1e4da0c860b3238c07cce81b07939c2580c672804c6740b428b46f138589f0698d9234a28ad09474986e48630c2e2dde6150bb6214c309aa43cf76615834094285ae360d63382b82c2a5ba1b091c70b9cd641264915c085ad494ed6f9490c12c4114722a3b67c6b39008558fc4b1668e89e02196805d388629516382888833059720681d5a1829bf1156c885ef2d8137da0721d6d7a1720ba2d7f9355b5d220c4721a182dd165661e500fe779c4684813e94a112276b12a178d46c828635ac2e1ca3a9df7b6158d9fe2fc102ac274e5417c0f02d1715597055a37111e3324d24f0e95f8f56652714c57541e0779197e1f924056090db850ab02e2264cee6e42c1f601819b522cc617da970001071dc5145b245887d41c201e5639d93989539ca671c782419d5f81576e213ed60334de68d98761b7304ea068144c945390f12643b850511a2031c5b1011288ed8f739063280f120726bc710711a471771e1041e86e708b2140aa2697b2d83e4f8ca5ad3c2547e3f5c32c091665fb16dff5b0da6d1b806e3e261373100a8eda3475436bd635acfb781345f8cc6f50c0c144264072da260f15f3c1d636023484295150300c1d3bde91a90d4e458360801b9b26c45c2c4831c976090ec094e02c1c26551776012165c64d8751889f2a616710c232811054a38a019229405b5f1495298252208910485fa598824e4ac1d86a0952506dd819d0e2c92f7195748c8c5e4e671409325fc510691c42f5b9de53c306a99769cc869d02221527917362a2c5016a0f83a435f62d55414c9d3222a14123254bc610488e604735a727dbe7c19f7c04617d806356700cbe1b4cb6051845533008fa631da76d5a6291c72d836c1938d003680336720259d757a4555ae1a61400,
    0x67def0394649dc33f1da0e624785f8500f0139133c9c611cdb4a90a138b65402c764c54102836cae04008014036907e554ca6802e4f51140d1d5e573260ec7ed710ec785d468069e170da30e56f549c5801767880d2e85f2359111c65150058298a8a5361821e03dca484c8890e635a076040a59c7d5f4b21205b461851f95a35e0f6a15f6644188d070c9fa751bd87ddc6145e598702a0677a1a5860868ecc4518218e88a65d143a845034e361cfe3c52f4906e8d58f1386a5ec91229e8902097d584368e5051b67bcde8acac310312c834840dd8449517de6651c84848738c85036028f62620902470b56422021c3d5d4d233cd3255bf3a10b50c2538142142277d8e8429dd6e59445c60096180b0f22d49f65c35369e38c5a152de02940e690c24208805dd1155d90963a6c1ad565920f88f8701d674798e93016c398f93d33038629d574a312cd6253c59409ed1ca1c8017f05809310bd0ccd65611c4e5a447d602cd182b0551b815119580ccef2f92d3e8204c85a4f58e63c1c5255e52e05258a9651c20290e1f0b361a3c755332798d3891b87d2670d3c2019c6d139684182212961c7b34d9a6808e7a9b2485f9780271915c3fccb5909247426269051c19d74545498b88c1f31e00766475729df8952769dc912ca07356d7ccc16e87164d0c7f01903e172f229655668a94887d203e19f50856094836c06912e39341158704072d968b0a106225044f850d783857a7d89069cf42e22a33ce702a337556a529aa420fb2fe088dd721597083204074110fd37085b83ecad069f67d0c95d2356259049c44089eb44cce03e2e2f447015f26a57e83de7766062f9af019a8369c0254af36d222cd644a01b0b93423e1380c991ca013a5108447272619754c025159501164040650ca770141101874749b21d5276e1469029324014fc328f45754802188a32e4ee7ce3e08df50112c7a07633433221176c50904c304618801dfc375635ac520748155e031e91a8c9617b8c6189654e4ab089e57a538391a04f9c77e0f67a0ba8562809cff47837795955a20c765fd60a1d25ceb79125218c3878a46f01e55c431b12b0e5930ce1b645de87d47579d34997d20c3f330970f106818e93091e2860a4dc801b81446d5554d97064a6640367f4bb879ac23cb77c1316d87a0cdd2301833c5568e8772a5748c944288b15706f480d86693b5b0be25051371085b6158395069c420d49c638d10ec9a47c6c10e387316808c497b04a480747497b8b63f588241c064066235c1c43ad2850c3c405f03615b5d0d514622206306aa320e4610f44c839822e5358848454d8082d7c4b1cf514f96407c871ec1000b8d82d88cd7028a54a9ab6fd792354f3810d0cc040905339dba8a8cd25cda88d756d16c410124353287d247d5b92c0e42262c3a98b1bcf7582002bc6b801a2621b7568cc25d4b67d988b8c731a36319db82dfb071e90d5e4330630e1575b1772f5690b9cb7303b035f158894860a20216b48048009212dd992fd006c5b51ba2b0da2d3f9fe7d4104d94e12816004bc4e8d484caa6dc8b7d83e371ce42143698b055c823249e10e3d7dd1f1505819c236345d86c1f814f140e1a39e3711589581cd0e88941db30ecfa8f92a2243a7e13e3b95428dbc4c5be6a1d045a114f58c0a9a6740dc3a8e14e5d4814b4660d9731e20b1536a5b10202b674ea1a5ff00621460cf1e1f7480624ecbf8f5864681a0142f3bc17664225a0465ac0f245d72dcf30d58178c934893f5ec9818d40081b010cdf7fc4d0a1cc8e04e3251984212504e006413300fd6448c1904f1c4b97e54a4eca879a105614c3884b0913a2d60b7b08d42a16490f53740c4de0e6c1672a10f7692e0515166104035a72955d251f408db45ec668fa1f804965f63b0a60d5b5ea83d491207f041ae1a99e6d1ee4edc1380ed35cd051234761015b05032c738fc9d02923640fc8696e7014d4d22f3506d545d62610342c2a2d8e21e45c1edd84119b8fda931dbb14d1288c541c400,
    3
  ]
  | _ => #[]

private def checkSmall (b i : ℕ) : Bool :=
  let n := 34*b+i
  let code := (certificateTable b)[i]?.getD 0
  if n < 6 then true
  else if code < 2*n+1 then decide (2 ≤ code ∧ code ∣ 2*n+1)
  else checkCertificate n code

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified_batch (b : Fin 17) : (List.range 34).all (checkSmall b.val) = true := by
  fin_cases b
  all_goals rfl

private theorem verified_small (b : Fin 17) (i : Fin 34) : checkSmall b.val i.val = true :=
  List.all_eq_true.mp (verified_batch b) i.val (List.mem_range.mpr i.isLt)

private theorem small_perm {n : ℕ} [Fact (2*n+1).Prime]
    (verified : ∀ (b : Fin 17) (i : Fin 34), checkSmall b.val i.val = true)
    (hn : 6 ≤ n) (hsmall : n < 578) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      edge (σ i) (σ ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩) := by
  let b : Fin 17 := ⟨n/34, by omega⟩
  let i : Fin 34 := ⟨n%34, Nat.mod_lt _ (by decide)⟩
  have hsum : 34*b.val+i.val = n := by dsimp [b, i]; omega
  have h := verified b i
  simp only [checkSmall, hsum, if_neg (Nat.not_lt.mpr hn)] at h
  let d := (certificateTable b.val)[i.val]?.getD 0
  change (if d < 2*n+1 then decide (2 ≤ d ∧ d ∣ 2*n+1) else checkCertificate n d) = true at h
  by_cases hd : d < 2*n+1
  · rw [if_pos hd] at h
    obtain ⟨h₂, hdiv⟩ := of_decide_eq_true h
    rcases (Nat.dvd_prime (Fact.out : (2*n+1).Prime)).mp hdiv with h₁ | h₁ <;> omega
  · rw [if_neg hd] at h
    exact checkCertificate_sound (by omega) d h

private theorem large_perm {n : ℕ} [Fact (2*n+1).Prime] (hn : 578 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      edge (σ i) (σ ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩) := by
  let m := (2*n+1).sqrt + 2
  obtain ⟨hm, hp, hd⟩ : 0 < m ∧ 2*n+1 < m^2-m+1 ∧ 16*m ≤ n := large_parameters n hn
  have hout (i : Fin n) : 4*m ≤ (univ.filter fun j => edge i j).card := by
    have h := residue_out_degree hn i
    omega
  have hinn (j : Fin n) : 4*m ≤ (univ.filter fun i => edge i j).card := by
    have h := residue_in_degree j
    omega
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨s, hnd, hcard, hc⟩ := hamilton_list hm (residue_mixing hm hp) hout hinn
  exact perm_of_closed_list (by omega) hnd (by simpa using hcard) hc

private theorem edge_jacobi {n : ℕ} [Fact (2*n+1).Prime] {i j : Fin n} (h : edge i j) :
    jacobiSym (((i.val+1 : ℕ) : ℤ)^2 + ((j.val+1 : ℕ) : ℤ)) (2*n+1) = 1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simpa only [legendreSym, edge, rep, Int.cast_add, Int.cast_pow, Int.cast_natCast] using h

end OMA.A229141

open OMA.A229141

theorem OMA.solution : type_of% @OMA.S_oeis_a229141.main := by
  intro n hp hn
  letI : Fact (2*n+1).Prime := ⟨hp⟩
  have hcycle : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      edge (σ i) (σ ⟨(i.val+1)%n, Nat.mod_lt _ (by omega)⟩) := by
    by_cases h : n < 578
    · exact small_perm verified_small (by omega) h
    · exact large_perm (by omega)
  obtain ⟨σ, hσ⟩ := hcycle
  exact ⟨σ, fun k => edge_jacobi (hσ k)⟩
