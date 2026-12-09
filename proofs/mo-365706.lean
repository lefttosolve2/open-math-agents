import OMAStatements.S_mo_365706

open scoped BigOperators
open Finset OMA.S_mo_365706

namespace OMA.Mo365706

private theorem degree_large {n m : ℕ} (hm : n ^ 4 < m)
    (edges : Fin n → Fin n → Finset (Fin m)) {d e : ℕ} (hd : 0 < d)
    (hX : ∀ x, ∑ y, (edges x y).card = d) (hZ : ∀ z, thirdDegree edges z = e)
    (hn : 0 < n) : n ^ 3 < d := by
  have fiber (x y : Fin n) :
      (∑ z, if z ∈ edges x y then (1 : ℕ) else 0) = (edges x y).card := by
    rw [← Finset.card_filter]
    simp
  have hnd : n * d = m * e := by
    calc
      n * d = ∑ x, ∑ y, (edges x y).card := by simp [hX]
      _ = ∑ x, ∑ y, ∑ z, if z ∈ edges x y then (1 : ℕ) else 0 := by simp_rw [fiber]
      _ = ∑ x, ∑ z, ∑ y, if z ∈ edges x y then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro x _
        exact sum_comm
      _ = ∑ z, thirdDegree edges z := sum_comm
      _ = m * e := by simp [hZ]
  have he : 0 < e := by
    by_contra! hh
    have hzero : e = 0 := by omega
    rw [hzero, mul_zero] at hnd
    exact (Nat.mul_ne_zero hn.ne' hd.ne') hnd
  have hmd : m ≤ n * d := by
    rw [hnd]
    simpa using Nat.mul_le_mul_left m he
  by_contra! hh
  have hbound : n * d ≤ n ^ 4 := calc
    _ ≤ n * n ^ 3 := Nat.mul_le_mul_left n hh
    _ = _ := by ring
  omega

private theorem large_pair_hall {n : ℕ} (weight : Fin n → Fin n → ℕ) {d : ℕ}
    (hd : n ^ 3 < d) (hX : ∀ x, ∑ y, weight x y = d)
    (hY : ∀ y, ∑ x, weight x y = d) (S : Finset (Fin n)) :
    S.card ≤ (S.biUnion fun x => univ.filter fun y => n ≤ weight x y).card := by
  let T := S.biUnion fun x => univ.filter fun y => n ≤ weight x y
  change S.card ≤ T.card
  have htotal : (∑ x ∈ S, ∑ y, weight x y) = S.card * d := by simp [hX]
  have hinside : ∑ x ∈ S, ∑ y ∈ T, weight x y ≤ T.card * d := calc
    _ = ∑ y ∈ T, ∑ x ∈ S, weight x y := sum_comm
    _ ≤ ∑ y ∈ T, ∑ x, weight x y :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = _ := by simp [hY]
  have hsmall (x y : Fin n) (hx : x ∈ S) (hy : y ∈ Tᶜ) : weight x y ≤ n := by
    by_contra! hh
    have hmem : y ∈ T := mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hh.le⟩⟩
    exact (mem_compl.mp hy) hmem
  have houtside : ∑ x ∈ S, ∑ y ∈ Tᶜ, weight x y ≤ n ^ 3 := calc
    _ ≤ ∑ _x ∈ S, ∑ _y ∈ Tᶜ, n :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hsmall x y hx hy
    _ = S.card * (Tᶜ).card * n := by simp [Nat.mul_assoc]
    _ ≤ n ^ 3 := by
      have hS : S.card ≤ n := by simpa using card_le_univ S
      have hT : (Tᶜ).card ≤ n := by simpa using card_le_univ (Tᶜ)
      simpa [pow_succ] using Nat.mul_le_mul_right n (Nat.mul_le_mul hS hT)
  have hsplit : (∑ x ∈ S, ∑ y, weight x y) =
      (∑ x ∈ S, ∑ y ∈ T, weight x y) + (∑ x ∈ S, ∑ y ∈ Tᶜ, weight x y) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_add_sum_compl T (weight x)).symm
  by_contra! hh
  have hshort := Nat.mul_le_mul_right d (show T.card + 1 ≤ S.card by omega)
  rw [add_mul, one_mul] at hshort
  omega

end OMA.Mo365706

open OMA.Mo365706 in
theorem OMA.solution : type_of% @OMA.S_mo_365706.main := by
  intro n m hn hm edges d e hX hY hZ
  constructor
  · intro hd
    have hlarge := degree_large hm edges hd hX hZ hn
    obtain ⟨v, hv, hmem⟩ :=
      (all_card_le_biUnion_card_iff_exists_injective
        (fun x => univ.filter fun y => n ≤ (edges x y).card)).mp
          (large_pair_hall (fun x y => (edges x y).card) hlarge hX hY)
    have hchoices (x : Fin n) : n ≤ (edges x (v x)).card := (mem_filter.mp (hmem x)).2
    have hHall (S : Finset (Fin n)) : S.card ≤ (S.biUnion fun x => edges x (v x)).card := by
      by_cases hs : S.Nonempty
      · obtain ⟨x, hx⟩ := hs
        have hcard : S.card ≤ n := by simpa using card_le_univ S
        exact hcard.trans ((hchoices x).trans (card_le_card (subset_biUnion_of_mem (fun i => edges i (v i)) hx)))
      · simp [not_nonempty_iff_eq_empty.mp hs]
    obtain ⟨w, hw, hwchoice⟩ :=
      (all_card_le_biUnion_card_iff_exists_injective (fun x => edges x (v x))).mp hHall
    exact ⟨v, w, hv, hw, hwchoice⟩
  · rintro ⟨v, w, _, _, h⟩
    let x : Fin n := ⟨0, hn⟩
    have hpos : 0 < (edges x (v x)).card := card_pos.mpr ⟨w x, h x⟩
    rw [← hX x]
    exact hpos.trans_le (single_le_sum (f := fun y => (edges x y).card) (fun _ _ => Nat.zero_le _)
      (mem_univ (v x)))
