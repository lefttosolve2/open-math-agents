import OMAStatements.S_mo_214954
import Mathlib

/-!
Proof. Group the elements of order `d` by the cyclic subgroup they generate: each such subgroup
has order `d` and exactly `φ(d)` generators (`IsCyclic.card_orderOf_eq_totient`), so `φ(d)`
divides the number of elements of order `d`; take `x d` to be the quotient. Every order divides
`|G|`, so the counts over the divisors of `|G|` add up to `|G|`.
-/

namespace OMA.P214954

open Finset Subgroup

lemma fiber_card {G : Type} [Group G] [Fintype G] [DecidableEq G] [DecidableEq (Subgroup G)] (d : ℕ) (g0 : G)
    (hg0 : orderOf g0 = d) :
    #{g ∈ (univ.filter fun g : G => orderOf g = d) | zpowers g = zpowers g0} = Nat.totient d := by
  classical
  have e : (univ.filter fun g : G => orderOf g = d).filter (fun g => zpowers g = zpowers g0) =
      (univ.filter fun a : zpowers g0 => orderOf a = d).map (Function.Embedding.subtype _) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨g, h2 ▸ mem_zpowers g⟩, ?_, rfl⟩
      rw [← Subgroup.orderOf_coe]
      exact h1
    · rintro ⟨a, ha, rfl⟩
      rw [← Subgroup.orderOf_coe] at ha
      refine ⟨ha, ?_⟩
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.zpowers_le]
        exact a.2
      · rw [Nat.card_zpowers, Nat.card_zpowers, ha, hg0]
  rw [e, card_map]
  apply IsCyclic.card_orderOf_eq_totient
  rw [Fintype.card_zpowers, hg0]

lemma totient_dvd {G : Type} [Group G] [Fintype G] [DecidableEq G] [DecidableEq (Subgroup G)] (d : ℕ) :
    Nat.totient d ∣ #(univ.filter fun g : G => orderOf g = d) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun g => zpowers g)
    (t := (univ.filter fun g : G => orderOf g = d).image fun g => zpowers g)
    (fun g hg => mem_image_of_mem _ hg)]
  apply Finset.dvd_sum
  intro H hH
  obtain ⟨g0, hg0, rfl⟩ := mem_image.1 hH
  rw [fiber_card d g0 (mem_filter.1 hg0).2]

end OMA.P214954

open OMA.P214954 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_214954.main := by
  intro G _ _
  classical
  haveI := Fintype.ofFinite G
  have hc : ∀ d, Nat.card {g : G // orderOf g = d} = #(univ.filter fun g : G => orderOf g = d) := by
    intro d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun d => #(univ.filter fun g : G => orderOf g = d) / Nat.totient d, ?_, ?_⟩
  · intro d _
    rw [hc, Nat.div_mul_cancel (totient_dvd d)]
  · have : ∀ d ∈ (Nat.card G).divisors,
        #(univ.filter fun g : G => orderOf g = d) / Nat.totient d * Nat.totient d =
          #(univ.filter fun g : G => orderOf g = d) := fun d _ => Nat.div_mul_cancel (totient_dvd d)
    rw [Finset.sum_congr rfl this]
    rw [← card_eq_sum_card_fiberwise (s := univ) (f := fun g : G => orderOf g)]
    · rw [card_univ, Nat.card_eq_fintype_card]
    · intro g _
      simp only [coe_univ, Set.mem_univ, mem_coe, Nat.mem_divisors]
      exact ⟨orderOf_dvd_natCard g, Nat.card_pos.ne'⟩
