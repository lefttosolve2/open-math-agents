import OMAStatements.S_mo_284300
import Mathlib
open OMA.S_mo_284300 Finset

theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  classical
  intro n d m hn hnm hmd H hinj hr
  let P := (univ : Finset (V n)).erase 0
  have h1 : m * (∑ k ∈ Icc m d, t H k) ≤ ∑ x ∈ P, mult H x := by
    simp only [t, card_filter, mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    by_cases h : mult H x ∈ Icc m d
    · simpa [mul_ite, h] using (mem_Icc.mp h).1
    · simp [mul_ite, h]
  apply h1.trans
  simp only [mult, card_filter]
  rw [sum_comm]
  have hc (i : Fin d) : (∑ x ∈ P, if x ∈ H i then 1 else 0) = 2^n - 1 := by
    let S := (univ : Finset (V n)).filter fun x => x ∈ H i
    have he : P.filter (fun x => x ∈ H i) = S.erase 0 := by
      ext x
      simp [P, S, and_comm]
    have hs : S.card = 2^n := by
      have e : Fintype.card (H i) = 2^n := by rw [Module.card_eq_pow_finrank (K := ZMod 2), hr, ZMod.card]
      simpa [S, Fintype.card_subtype] using e
    rw [← card_filter, he, card_erase_of_mem, hs]
    simp [S]
  simp [hc]
