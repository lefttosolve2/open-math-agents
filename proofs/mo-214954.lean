import OMAStatements.S_mo_214954
import Mathlib

namespace OMA.P_mo_214954
open Finset

theorem tdvd {G : Type} [Group G] [Fintype G] (d : ℕ) :
    Nat.totient d ∣ (Finset.univ.filter fun g : G => orderOf g = d).card := by
  classical
  set s := univ.filter (fun g : G => orderOf g = d)
  rw [Finset.card_eq_sum_card_image (fun g => Subgroup.zpowers g) s]
  apply Finset.dvd_sum
  intro A hA
  obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hA
  have hg0d : orderOf g0 = d := (Finset.mem_filter.mp hg0).2
  have hcard : Fintype.card (Subgroup.zpowers g0) = d := by
    rw [Fintype.card_eq_nat_card, Nat.card_zpowers, hg0d]
  have h1 := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers g0) (d := d) (by rw [hcard])
  rw [← h1]
  apply dvd_of_eq
  apply Finset.card_bij (fun (h : Subgroup.zpowers g0) _ => (h : G))
  · intro h hh
    have hh' : orderOf h = d := (Finset.mem_filter.mp hh).2
    have ho : orderOf (h : G) = d := by rw [Subgroup.orderOf_coe, hh']
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, ?_⟩
    apply Subgroup.eq_of_le_of_card_ge
    · exact (Subgroup.zpowers_le).mpr h.2
    · rw [Nat.card_zpowers, Nat.card_zpowers, ho, hg0d]
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro g hg
    have hg1 := (Finset.mem_filter.mp hg).2
    have hg2 : orderOf g = d := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    have hmem : g ∈ Subgroup.zpowers g0 := by
      rw [← hg1]; exact Subgroup.mem_zpowers g
    refine ⟨⟨g, hmem⟩, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← Subgroup.orderOf_coe]
    exact hg2

end OMA.P_mo_214954

open OMA.P_mo_214954 in
theorem OMA.solution : type_of% @OMA.S_mo_214954.main := by
  intro G _ _
  classical
  have := Fintype.ofFinite G
  have hc : ∀ d, Nat.card {g : G // orderOf g = d} = (Finset.univ.filter fun g : G => orderOf g = d).card := by
    intro d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun d => Nat.card {g : G // orderOf g = d} / Nat.totient d, ?_, ?_⟩
  · intro d _
    exact Nat.div_mul_cancel (by rw [hc]; exact tdvd d)
  · have e : ∀ d ∈ (Nat.card G).divisors,
        Nat.card {g : G // orderOf g = d} / Nat.totient d * Nat.totient d
          = (Finset.univ.filter fun g : G => orderOf g = d).card := by
      intro d _
      rw [Nat.div_mul_cancel (by rw [hc]; exact tdvd d), hc]
    rw [Finset.sum_congr rfl e, Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro g _
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, Finset.card_ne_zero.mpr Finset.univ_nonempty⟩
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact orderOf_dvd_natCard g
