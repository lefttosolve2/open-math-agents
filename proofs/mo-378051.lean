import OMAStatements.S_mo_378051
import Mathlib

/-! Proof. Let `L = levelList (2k+1) k` (a duplicate-free list of all `k`-subsets) and `B` the set of
`(k+1)`-subsets.

* By induction on the list, `l ∈ assignments r L B ↔ Forall₂ r L l ∧ l.Nodup ∧ l.toFinset = B`.
* A perfect matching `f` gives the list `Φ f = L.map f`, which lies in `middleAssignments k`; `Φ` is
  injective since every `k`-subset occurs in `L`. Conversely, for `l ∈ middleAssignments k` the map
  `S ↦ l[L.idxOf S]` is injective (`l` has no duplicates), hence bijective because both levels have
  `C(2k+1, k) = C(2k+1, k+1)` elements, and it is inclusion-preserving by `Forall₂`; its image under
  `Φ` is `l`. So `Nat.card (Perfect k) = #(middleAssignments k)`.
* The three small values are then kernel computations of `#(middleAssignments k)` for `k ≤ 2`. -/

namespace OMA.P378051

open OMA.S_mo_378051

theorem mem_assignments {α β : Type} [DecidableEq β] (r : α → β → Prop) [DecidableRel r] :
    ∀ (L : List α) (B : Finset β) (l : List β),
      l ∈ assignments r L B ↔ List.Forall₂ r L l ∧ l.Nodup ∧ l.toFinset = B
  | [], B, l => by
    by_cases hB : B = ∅
    · subst hB
      simp only [assignments, if_true, Finset.mem_singleton, List.forall₂_nil_left_iff]
      constructor
      · rintro rfl
        simp
      · rintro ⟨h, -, -⟩
        exact h
    · simp only [assignments, hB, if_false, Finset.notMem_empty, false_iff,
        List.forall₂_nil_left_iff]
      rintro ⟨rfl, -, h⟩
      exact hB (by simpa using h.symm)
  | a :: as, B, l => by
    rw [assignments, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, hb, hl⟩
      rw [Finset.mem_filter] at hb
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨h1, h2, h3⟩ := (mem_assignments r as (B.erase b) l').mp hl'
      have hbl' : b ∉ l' := by
        intro hm
        have : b ∈ l'.toFinset := List.mem_toFinset.mpr hm
        rw [h3] at this
        exact (Finset.notMem_erase b B) this
      refine ⟨List.Forall₂.cons hb.2 h1, List.nodup_cons.mpr ⟨hbl', h2⟩, ?_⟩
      rw [List.toFinset_cons, h3, Finset.insert_erase hb.1]
    · rintro ⟨hF, hN, hT⟩
      cases l with
      | nil => simp at hF
      | cons b l' =>
        rw [List.forall₂_cons] at hF
        rw [List.nodup_cons] at hN
        rw [List.toFinset_cons] at hT
        have hbB : b ∈ B := by
          rw [← hT]
          exact Finset.mem_insert_self _ _
        refine ⟨b, Finset.mem_filter.mpr ⟨hbB, hF.1⟩, Finset.mem_image.mpr ⟨l', ?_, rfl⟩⟩
        rw [mem_assignments r as (B.erase b) l']
        refine ⟨hF.2, hN.2, ?_⟩
        rw [← hT, Finset.erase_insert (fun h => hN.1 (List.mem_toFinset.mp h))]

theorem mem_levelList (m k : ℕ) (S : Finset (Fin m)) : S ∈ levelList m k ↔ S.card = k := by
  unfold levelList
  rw [List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    rw [List.mem_sublistsLen] at hl'
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange m).sublist hl'.1), hl'.2]
  · intro hS
    refine ⟨S.sort (· ≤ ·), ?_, Finset.sort_toFinset _ _⟩
    rw [List.mem_sublistsLen]
    refine ⟨?_, by rw [Finset.length_sort, hS]⟩
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · exact List.subperm_of_subset (Finset.sort_nodup _ _) (fun x _ => List.mem_finRange x)
    · exact Finset.pairwise_sort _ _
    · exact (List.pairwise_lt_finRange m).imp le_of_lt

theorem card_perfect (k : ℕ) : Nat.card (Perfect k) = (middleAssignments k).card := by
  classical
  have hLnd : (levelList (2 * k + 1) k).Nodup := List.nodup_dedup _
  have hLmem : ∀ S, S ∈ levelList (2 * k + 1) k ↔ S.card = k := mem_levelList (2 * k + 1) k
  have hBmem : ∀ T : Finset (Fin (2 * k + 1)),
      T ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard (k + 1) ↔
        T.card = k + 1 := by
    intro T
    simp [Finset.mem_powersetCard]
  let F : Perfect k → Finset (Fin (2 * k + 1)) → Finset (Fin (2 * k + 1)) :=
    fun f S => if h : S.card = k then (f.1 ⟨S, h⟩).1 else ∅
  let Φ : Perfect k → List (Finset (Fin (2 * k + 1))) := fun f => (levelList (2 * k + 1) k).map (F f)
  have hΦmem : ∀ f, Φ f ∈ middleAssignments k := by
    intro f
    show (levelList (2 * k + 1) k).map (F f) ∈ assignments (· ⊆ ·) (levelList (2 * k + 1) k)
      ((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard (k + 1))
    rw [mem_assignments]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.forall₂_map_right_iff, List.forall₂_same]
      intro S hS
      have h := (hLmem S).mp hS
      simp only [F, dif_pos h]
      exact f.2 ⟨S, h⟩
    · apply List.Nodup.map_on _ hLnd
      intro S1 h1 S2 h2 he
      have c1 := (hLmem S1).mp h1
      have c2 := (hLmem S2).mp h2
      simp only [F, dif_pos c1, dif_pos c2] at he
      have := f.1.injective (Subtype.ext he)
      exact congrArg Subtype.val this
    · ext T
      rw [List.mem_toFinset, List.mem_map, hBmem]
      constructor
      · rintro ⟨S, hS, rfl⟩
        have h := (hLmem S).mp hS
        simp only [F, dif_pos h]
        exact (f.1 ⟨S, h⟩).2
      · intro hT
        refine ⟨(f.1.symm ⟨T, hT⟩).1, (hLmem _).mpr (f.1.symm ⟨T, hT⟩).2, ?_⟩
        simp only [F, dif_pos (f.1.symm ⟨T, hT⟩).2]
        simp
  have hΦinj : Function.Injective Φ := by
    intro f g hfg
    have h := List.map_inj_left.mp hfg
    apply Subtype.ext
    apply Equiv.ext
    intro S
    apply Subtype.ext
    have := h S.1 ((hLmem _).mpr S.2)
    simpa [F, S.2] using this
  have hΦsurj : ∀ l ∈ middleAssignments k, ∃ f, Φ f = l := by
    intro l hl
    obtain ⟨hF, hN, hT⟩ := (mem_assignments _ _ _ l).mp hl
    have hlen : (levelList (2 * k + 1) k).length = l.length := hF.length_eq
    have hidx : ∀ S : Level (2 * k + 1) k,
        (levelList (2 * k + 1) k).idxOf S.1 < (levelList (2 * k + 1) k).length :=
      fun S => List.idxOf_lt_length_iff.mpr ((hLmem _).mpr S.2)
    let g : Level (2 * k + 1) k → Level (2 * k + 1) (k + 1) := fun S =>
      ⟨l[(levelList (2 * k + 1) k).idxOf S.1]'(hlen ▸ hidx S),
        (hBmem _).mp (by rw [← hT, List.mem_toFinset]; exact List.getElem_mem _)⟩
    have hginj : Function.Injective g := by
      intro S1 S2 h
      have h' := congrArg Subtype.val h
      have hi := (List.Nodup.getElem_inj_iff hN).mp h'
      have e1 := List.getElem_idxOf (hidx S1)
      have e2 := List.getElem_idxOf (hidx S2)
      apply Subtype.ext
      rw [← e1, ← e2]
      congr 1
    have hgbij : Function.Bijective g := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hginj, ?_⟩
      rw [Fintype.card_finset_len, Fintype.card_finset_len, Fintype.card_fin,
        Nat.choose_symm_half]
    let e := Equiv.ofBijective g hgbij
    have hsub : ∀ S, S.1 ⊆ (e S).1 := by
      intro S
      show S.1 ⊆ (g S).1
      have := (List.forall₂_iff_get.mp hF).2 ((levelList (2 * k + 1) k).idxOf S.1) (hidx S)
        (hlen ▸ hidx S)
      simpa [List.getElem_idxOf (hidx S)] using this
    refine ⟨⟨e, hsub⟩, ?_⟩
    apply List.ext_getElem (by simp [Φ, hlen])
    intro i h1 h2
    have h1' : i < (levelList (2 * k + 1) k).length := by simpa [Φ] using h1
    have hc := (hLmem _).mp (List.getElem_mem h1')
    simp only [Φ, List.getElem_map, F, dif_pos hc]
    show (g ⟨_, hc⟩).1 = l[i]
    simp only [g, hLnd.idxOf_getElem]
  have hcard : Nat.card (Perfect k) = Nat.card {l // l ∈ middleAssignments k} := by
    apply Nat.card_congr
    exact Equiv.ofBijective (fun f => ⟨Φ f, hΦmem f⟩)
      ⟨fun f g h => hΦinj (congrArg Subtype.val h), fun ⟨l, hl⟩ => by
        obtain ⟨f, hf⟩ := hΦsurj l hl
        exact ⟨f, Subtype.ext hf⟩⟩
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_coe]

end OMA.P378051

open OMA.S_mo_378051 in
theorem OMA.solution : type_of% @OMA.S_mo_378051.main := by
  refine ⟨OMA.P378051.card_perfect, ?_, ?_, ?_⟩
  · rw [OMA.P378051.card_perfect]
    decide +kernel
  · rw [OMA.P378051.card_perfect]
    decide +kernel
  · rw [OMA.P378051.card_perfect]
    decide +kernel
