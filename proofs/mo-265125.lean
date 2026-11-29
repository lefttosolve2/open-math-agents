import OMAStatements.S_mo_265125
import Mathlib

open OMA.S_mo_265125

private theorem jump_neighbors {G : Type} [AddCommGroup G] (s : Set G)
    (hzero : 0 ∉ s) (hneg : ∀ x ∈ s, -x ∈ s) (v : G) :
    (SimpleGraph.circulantGraph s).neighborSet v = (fun x => x + v) '' s := by
  ext u
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.circulantGraph_adj, Set.mem_image]
  constructor
  · rintro ⟨_, h | h⟩
    · exact ⟨u - v, by simpa [neg_sub] using hneg _ h, sub_add_cancel _ _⟩
    · exact ⟨u - v, h, sub_add_cancel _ _⟩
  · rintro ⟨x, hx, rfl⟩
    have hn : x ≠ 0 := fun h => hzero (h ▸ hx)
    exact ⟨by simpa [eq_comm] using hn, Or.inr (by simpa using hx)⟩

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  classical
  intro n r
  by_cases hbad : r % 2 = 1 ∧ n % 2 = 0
  · simp [hbad]
  rw [if_neg hbad]
  have hpar : r % 2 = 1 → n % 2 = 1 := by omega
  let V := ZMod (n + 1)
  let f (i : Fin (n / 2)) : V := ((i.val + 1 : ℕ) : V)
  have hf_val (i : Fin (n / 2)) : (f i).val = i.val + 1 :=
    ZMod.val_natCast_of_lt (by have := i.isLt; omega)
  have hf_ne (i : Fin (n / 2)) : f i ≠ 0 := by
    intro e
    have he := congrArg ZMod.val e
    rw [hf_val, ZMod.val_zero] at he
    omega
  have hf_inj : Function.Injective f := by
    intro i j h
    have he := congrArg ZMod.val h
    rw [hf_val, hf_val] at he
    exact Fin.ext (by omega)
  have hfneg_val (i : Fin (n / 2)) : (-f i).val = n + 1 - (i.val + 1) := by
    haveI : NeZero (f i) := ⟨hf_ne i⟩
    rw [ZMod.val_neg_of_ne_zero, hf_val]
  let up : Fin (n / 2) ↪ V := ⟨f, hf_inj⟩
  let down : Fin (n / 2) ↪ V := ⟨fun i => -f i, fun _ _ h => hf_inj (neg_injective h)⟩
  let mid : V := (((n + 1) / 2 : ℕ) : V)
  have hmid_val (h : r % 2 = 1) : mid.val = (n + 1) / 2 := by
    have := hpar h
    exact ZMod.val_natCast_of_lt (by omega)
  have hmid_neg (h : r % 2 = 1) : -mid = mid := by
    have hh := hpar h
    have he : ((n + 1) / 2 + (n + 1) / 2 : ℕ) = n + 1 := by omega
    have hz : mid + mid = 0 := by
      change (((n + 1) / 2 : ℕ) : V) + (((n + 1) / 2 : ℕ) : V) = 0
      rw [← Nat.cast_add, he, ZMod.natCast_self]
    exact (eq_neg_of_add_eq_zero_left hz).symm
  let extra : Finset V := if r % 2 = 1 then {mid} else ∅
  let jumps (S : Finset (Fin (n / 2))) : Finset V := (S.map up ∪ S.map down) ∪ extra
  have hboth (S : Finset (Fin (n / 2))) :
      Disjoint (S.map up) (S.map down) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp hy
    change -f j = f i at eq
    have h := congrArg ZMod.val eq
    rw [hfneg_val, hf_val] at h
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hextra (S : Finset (Fin (n / 2))) :
      Disjoint (S.map up ∪ S.map down) extra := by
    by_cases h : r % 2 = 1
    · rw [Finset.disjoint_left]
      intro x hx he
      have ex : x = mid := by simpa [extra, h] using he
      subst x
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, _, eq⟩ := Finset.mem_map.mp hx
        change f i = mid at eq
        have hh := congrArg ZMod.val eq
        rw [hf_val, hmid_val h] at hh
        have hi := i.isLt
        have := hpar h
        omega
      · obtain ⟨i, _, eq⟩ := Finset.mem_map.mp hx
        change -f i = mid at eq
        have hh := congrArg ZMod.val eq
        rw [hfneg_val, hmid_val h] at hh
        have hi := i.isLt
        have := hpar h
        omega
    · simp [extra, h]
  have hzero (S : Finset (Fin (n / 2))) : (0 : V) ∉ jumps S := by
    intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨i, _, eq⟩ := Finset.mem_map.mp hz
        exact hf_ne i eq
      · obtain ⟨i, _, eq⟩ := Finset.mem_map.mp hz
        exact hf_ne i (neg_eq_zero.mp eq)
    · by_cases h : r % 2 = 1
      · have eq : (0 : V) = mid := by simpa [extra, h] using hz
        have hh := congrArg ZMod.val eq
        rw [ZMod.val_zero, hmid_val h] at hh
        have := hpar h
        omega
      · simp [extra, h] at hz
  have hclosed (S : Finset (Fin (n / 2))) (x : V) (hx : x ∈ jumps S) : -x ∈ jumps S := by
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        show -(-f i) ∈ jumps S
        rw [neg_neg]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    · by_cases h : r % 2 = 1
      · have e : x = mid := by simpa [extra, h] using hx
        subst x
        rw [hmid_neg h]
        exact Finset.mem_union_right _ hx
      · simp [extra, h] at hx
  have hcard (S : Finset (Fin (n / 2))) (hs : S.card = r / 2) : (jumps S).card = r := by
    have h : extra.card = r % 2 := by
      by_cases h : r % 2 = 1
      · simp [extra, h]
      · have hh : r % 2 = 0 := by omega
        simp [extra, hh]
    change ((S.map up ∪ S.map down) ∪ extra).card = r
    rw [Finset.card_union_of_disjoint (hextra S), Finset.card_union_of_disjoint (hboth S),
      Finset.card_map, Finset.card_map, hs, h]
    omega
  let Choices := ↥((Finset.univ : Finset (Fin (n / 2))).powersetCard (r / 2))
  have hc : Nat.card Choices = (n / 2).choose (r / 2) := by
    simp [Choices, Nat.card_eq_fintype_card]
  let make (S : Choices) : RegularGraphs n r := ⟨SimpleGraph.circulantGraph (jumps S.val : Set V), by
    intro v
    rw [jump_neighbors _ (hzero S.val) (hclosed S.val) v,
      Set.ncard_image_of_injective _ (fun x y h => add_right_cancel h), Set.ncard_coe_finset]
    exact hcard S.val (Finset.mem_powersetCard.mp S.property).2⟩
  have hread (S : Choices) (i : Fin (n / 2)) : f i ∈ (make S).val.neighborSet 0 ↔ i ∈ S.val := by
    change f i ∈ (SimpleGraph.circulantGraph (jumps S.val : Set V)).neighborSet 0 ↔ _
    rw [jump_neighbors _ (hzero S.val) (hclosed S.val)]
    simp only [add_zero, Set.image_id', Finset.mem_coe]
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · obtain ⟨j, hj, eq⟩ := Finset.mem_map.mp h
          exact hf_inj eq ▸ hj
        · exact (Finset.disjoint_left.mp (hboth (insert i S.val))
            (Finset.mem_map.mpr ⟨i, Finset.mem_insert_self _ _, rfl⟩)
            (by
              obtain ⟨j, hj, hjf⟩ := Finset.mem_map.mp h
              exact Finset.mem_map.mpr ⟨j, Finset.mem_insert_of_mem hj, hjf⟩)).elim
      · exact (Finset.disjoint_left.mp (hextra (insert i S.val))
          (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_insert_self _ _, rfl⟩)) h).elim
    · intro h
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, h, rfl⟩))
  have hinj : Function.Injective make := by
    intro S T h
    apply Subtype.ext
    ext i
    rw [← hread S i, ← hread T i, h]
  rw [← hc]
  letI : Finite (RegularGraphs n r) := by unfold RegularGraphs; infer_instance
  exact Nat.card_le_card_of_injective make hinj
