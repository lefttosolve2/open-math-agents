import OMAStatements.S_mo_265125
import Mathlib

namespace OMA.P265125

def J (n r : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (T.image (fun j => j + 1) ∪ T.image (fun j => n - j)) ∪
    (if r % 2 = 1 then {(n + 1) / 2} else ∅)

lemma mem_J {n r : ℕ} {T : Finset ℕ} {x : ℕ} :
    x ∈ J n r T ↔
      (∃ j ∈ T, j + 1 = x) ∨ (∃ j ∈ T, n - j = x) ∨ (r % 2 = 1 ∧ x = (n + 1) / 2) := by
  unfold J
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image, or_assoc]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma J_bound {n r : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range (n / 2))
    (h : r % 2 = 1 → n % 2 = 1) {x : ℕ} (hx : x ∈ J n r T) : 1 ≤ x ∧ x ≤ n := by
  rw [mem_J] at hx
  rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨hr, rfl⟩
  · have := Finset.mem_range.1 (hT hj); omega
  · have := Finset.mem_range.1 (hT hj); omega
  · have := h hr; omega

lemma J_symm {n r : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range (n / 2))
    (h : r % 2 = 1 → n % 2 = 1) {x : ℕ} (hx : x ∈ J n r T) : n + 1 - x ∈ J n r T := by
  rw [mem_J] at hx ⊢
  rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨hr, rfl⟩
  · right; left; exact ⟨j, hj, by omega⟩
  · left; refine ⟨j, hj, ?_⟩; have := Finset.mem_range.1 (hT hj); omega
  · right; right; refine ⟨hr, ?_⟩; have := h hr; omega

lemma J_small {n r : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range (n / 2))
    (h : r % 2 = 1 → n % 2 = 1) {j : ℕ} (hj : j < n / 2) : j + 1 ∈ J n r T ↔ j ∈ T := by
  rw [mem_J]
  constructor
  · rintro (⟨k, hk, hk'⟩ | ⟨k, hk, hk'⟩ | ⟨hr, hk'⟩)
    · have : k = j := by omega
      exact this ▸ hk
    · have := Finset.mem_range.1 (hT hk); omega
    · have := h hr; omega
  · intro hj'; exact Or.inl ⟨j, hj', rfl⟩

lemma J_card {n r : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range (n / 2)) (hc : T.card = r / 2)
    (h : r % 2 = 1 → n % 2 = 1) : (J n r T).card = r := by
  have hinj : Set.InjOn (fun j => n - j) (T : Set ℕ) := by
    intro a ha b hb hab
    have h1 := Finset.mem_range.1 (hT (Finset.mem_coe.1 ha))
    have h2 := Finset.mem_range.1 (hT (Finset.mem_coe.1 hb))
    simp only at hab; omega
  have hd1 : Disjoint (T.image (fun j => j + 1)) (T.image (fun j => n - j)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨j, hj, rfl⟩ := hx; obtain ⟨k, hk, hk'⟩ := hx'
    have h1 := Finset.mem_range.1 (hT hj); have h2 := Finset.mem_range.1 (hT hk); omega
  have hd2 : Disjoint (T.image (fun j => j + 1) ∪ T.image (fun j => n - j))
      (if r % 2 = 1 then {(n + 1) / 2} else ∅) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    split_ifs at hx' with hr
    · have hn := h hr
      rw [Finset.mem_singleton] at hx'
      simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · have h1 := Finset.mem_range.1 (hT hj); omega
      · have h1 := Finset.mem_range.1 (hT hj); omega
    · simp at hx'
  unfold J
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ (add_left_injective 1), Finset.card_image_of_injOn hinj, hc]
  split_ifs with hr
  · rw [Finset.card_singleton]; omega
  · rw [Finset.card_empty]; omega

def circ (n r : ℕ) (T : Finset ℕ) : SimpleGraph (ZMod (n + 1)) :=
  SimpleGraph.fromRel (fun x y => (y - x).val ∈ J n r T)

lemma circ_adj {n r : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range (n / 2))
    (h : r % 2 = 1 → n % 2 = 1) (x y : ZMod (n + 1)) :
    (circ n r T).Adj x y ↔ (y - x).val ∈ J n r T := by
  unfold circ
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h1 | h1⟩
    · exact h1
    · have hb := J_bound hT h h1
      have hs := J_symm hT h h1
      have : (y - x).val = n + 1 - (x - y).val := by
        rw [← neg_sub x y, ZMod.neg_val']
        exact Nat.mod_eq_of_lt (by omega)
      rw [this]; exact hs
  · intro h1
    refine ⟨?_, Or.inl h1⟩
    rintro rfl
    have hb := J_bound hT h h1
    simp at hb

lemma circ_ncard {n r : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range (n / 2)) (hc : T.card = r / 2)
    (h : r % 2 = 1 → n % 2 = 1) (v : ZMod (n + 1)) :
    ((circ n r T).neighborSet v).ncard = r := by
  have himg : (circ n r T).neighborSet v =
      (fun k : ℕ => v + (k : ZMod (n + 1))) '' (J n r T : Set ℕ) := by
    ext w
    rw [SimpleGraph.mem_neighborSet, circ_adj hT h, Set.mem_image]
    constructor
    · intro hw
      refine ⟨(w - v).val, Finset.mem_coe.2 hw, ?_⟩
      simp
    · rintro ⟨k, hk, rfl⟩
      have hk' := Finset.mem_coe.1 hk
      have hb := J_bound hT h hk'
      simpa [ZMod.val_natCast_of_lt (show k < n + 1 by omega)] using hk'
  have hinj : Set.InjOn (fun k : ℕ => v + (k : ZMod (n + 1))) (J n r T : Set ℕ) := by
    intro a ha b hb hab
    have h1 := J_bound hT h (Finset.mem_coe.1 ha)
    have h2 := J_bound hT h (Finset.mem_coe.1 hb)
    have h3 : (a : ZMod (n + 1)) = b := add_left_cancel hab
    have h4 := congrArg ZMod.val h3
    rwa [ZMod.val_natCast_of_lt (show a < n + 1 by omega),
      ZMod.val_natCast_of_lt (show b < n + 1 by omega)] at h4
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset, J_card hT hc h]

lemma circ_sub {n r : ℕ} {T T' : Finset ℕ} (hT : T ⊆ Finset.range (n / 2))
    (hT' : T' ⊆ Finset.range (n / 2)) (h : r % 2 = 1 → n % 2 = 1)
    (he : circ n r T = circ n r T') : T ⊆ T' := by
  intro j hj
  have hj' := Finset.mem_range.1 (hT hj)
  have h1 : (circ n r T).Adj 0 ((j + 1 : ℕ) : ZMod (n + 1)) := by
    rw [circ_adj hT h, sub_zero, ZMod.val_natCast_of_lt (show j + 1 < n + 1 by omega)]
    exact (J_small hT h hj').2 hj
  rw [he, circ_adj hT' h, sub_zero, ZMod.val_natCast_of_lt (show j + 1 < n + 1 by omega)] at h1
  exact (J_small hT' h hj').1 h1

end OMA.P265125

open OMA.P265125
theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  intro n r
  split_ifs with h
  · exact Nat.zero_le _
  · have h' : r % 2 = 1 → n % 2 = 1 := by omega
    have hfin : Finite (OMA.S_mo_265125.RegularGraphs n r) := by
      unfold OMA.S_mo_265125.RegularGraphs; infer_instance
    let f : (Finset.powersetCard (r / 2) (Finset.range (n / 2))) →
        OMA.S_mo_265125.RegularGraphs n r :=
      fun T => ⟨circ n r T.1, fun v =>
        circ_ncard (Finset.mem_powersetCard.1 T.2).1 (Finset.mem_powersetCard.1 T.2).2 h' v⟩
    have hf : Function.Injective f := by
      intro T T' hTT'
      have he : circ n r T.1 = circ n r T'.1 := congrArg Subtype.val hTT'
      have h1 := (Finset.mem_powersetCard.1 T.2).1
      have h2 := (Finset.mem_powersetCard.1 T'.2).1
      exact Subtype.ext (Finset.Subset.antisymm (circ_sub h1 h2 h' he) (circ_sub h2 h1 h' he.symm))
    have key := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_finsetCard, Finset.card_powersetCard, Finset.card_range] at key
    exact key
