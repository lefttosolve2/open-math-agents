import OMAStatements.S_mo_335360
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  classical
  intro G _ _ _ n hn
  letI := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hn ⊢
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    simp at hn
  let s := univ.filter (fun x : G => x ^ n = 1)
  rw [Fintype.card_of_subtype s]
  · calc
      s.card = ∑ d ∈ n.divisors, (s.filter (fun x => orderOf x = d)).card :=
        card_eq_sum_card_fiberwise (fun x hx => Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (mem_filter.mp hx).2, hn0⟩)
      _ = ∑ d ∈ n.divisors, d.totient := by
        apply sum_congr rfl
        intro d hd
        have h := (Nat.mem_divisors.mp hd).1
        rw [← IsCyclic.card_orderOf_eq_totient (α := G) (h.trans hn)]
        congr 1
        ext x
        simp only [s, mem_filter, mem_univ, true_and]
        constructor
        · exact And.right
        · intro he
          exact ⟨orderOf_dvd_iff_pow_eq_one.mp (he.symm ▸ h), he⟩
      _ = n := Nat.sum_totient n
  · intro x
    simp [s]
