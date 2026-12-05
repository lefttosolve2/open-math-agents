import OMAStatements.S_mo_289114
open OMA.S_mo_289114
open Finset
namespace OMAAux_S_mo_289114

theorem main_aux : ∀ (q : ℕ) (T : Finset (Finset (Fin (3*q)))), (∀ t ∈ T, t.card = 3) →
 let G := T ∪ (univ.image (fun i : Fin (3*q) => ({i} : Finset _)))
 (∃ C ⊆ T, ∀ i : Fin (3*q), (C.filter (fun t => i ∈ t)).card = 1) ↔
 (∃ S ⊆ G, S.card ≤ q ∧ ∃ a : Finset (Fin (3*q)) → ℤ, ∀ i : Fin (3*q), (∑ t ∈ S, if i ∈ t then a t else 0) = 1)  := by
  intro q T hT G
  have hdc : ∀ S : Finset (Finset (Fin (3*q))),
      ∑ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card = ∑ t ∈ S, t.card := by
    intro S
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_boole, Finset.filter_univ_mem, Nat.cast_id]
  constructor
  · rintro ⟨C, hCT, hC⟩
    refine ⟨C, hCT.trans Finset.subset_union_left, ?_, fun _ => 1, fun i => ?_⟩
    · have h1 := hdc C
      have h2 : ∑ t ∈ C, t.card = 3 * C.card := by
        rw [Finset.sum_congr rfl (fun t ht => hT t (hCT ht)), Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl (fun i _ => hC i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h1
      omega
    · rw [Finset.sum_boole]
      exact_mod_cast hC i
  · rintro ⟨S, hSG, hS, a, ha⟩
    have hcov : ∀ i : Fin (3*q), 1 ≤ (S.filter (fun t => i ∈ t)).card := by
      intro i
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h
      have := ha i
      rw [Finset.sum_eq_zero (fun t ht => if_neg (h ht))] at this
      exact zero_ne_one this
    have hcard : ∀ t ∈ S, t.card ≤ 3 := by
      intro t ht
      rcases Finset.mem_union.mp (hSG ht) with h | h
      · rw [hT t h]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        simp
    have h1 := hdc S
    have h2 : ∑ i : Fin (3*q), 1 ≤ ∑ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card :=
      Finset.sum_le_sum (fun i _ => hcov i)
    have h3 : ∑ t ∈ S, t.card ≤ ∑ t ∈ S, 3 := Finset.sum_le_sum hcard
    have e1 : ∑ i : Fin (3*q), 1 = 3 * q := by simp
    have e2 : ∑ t ∈ S, 3 = S.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
    have hex : ∀ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card = 1 := by
      intro i
      by_contra hne
      have : ∑ i : Fin (3*q), 1 < ∑ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card :=
        Finset.sum_lt_sum (fun i _ => hcov i) ⟨i, Finset.mem_univ _, by have := hcov i; omega⟩
      omega
    have h3card : ∀ t ∈ S, t.card = 3 := by
      intro t ht
      by_contra hne
      have : ∑ t ∈ S, t.card < ∑ t ∈ S, 3 :=
        Finset.sum_lt_sum hcard ⟨t, ht, by have := hcard t ht; omega⟩
      omega
    refine ⟨S, fun t ht => ?_, hex⟩
    rcases Finset.mem_union.mp (hSG ht) with h | h
    · exact h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      have := h3card _ ht
      simp at this
end OMAAux_S_mo_289114

theorem OMA.solution : type_of% @OMA.S_mo_289114.main := by exact @OMAAux_S_mo_289114.main_aux
