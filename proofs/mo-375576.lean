import OMAStatements.S_mo_375576
import Mathlib

namespace OMA.P_mo_375576
open OMA.S_mo_375576

theorem part1 (A : Type) [CommRing A] (h : ∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) : N A = ⊤ := by
  obtain ⟨u, v, hv⟩ := h
  rw [eq_top_iff]
  intro y _
  apply AddSubgroup.subset_closure
  refine ⟨u, (↑v⁻¹ : A) * y, ?_⟩
  have : (u : A) ^ 2 * ((↑v⁻¹ : A) * y) - (↑v⁻¹ : A) * y = ((u : A) ^ 2 - 1) * ((↑v⁻¹ : A) * y) := by
    ring
  rw [this, ← hv, ← mul_assoc, Units.mul_inv, one_mul]

theorem small (p : ℕ) [NeZero p] (hp : ∀ u : (ZMod p)ˣ, ((u : ZMod p)) ^ 2 = 1) : N (ZMod p) = ⊥ := by
  rw [eq_bot_iff, N, AddSubgroup.closure_le]
  rintro _ ⟨u, a, rfl⟩
  rw [hp u, one_mul, sub_self]
  exact AddSubgroup.zero_mem _

end OMA.P_mo_375576

open OMA.S_mo_375576 OMA.P_mo_375576 in
theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  refine ⟨part1, ?_, small 3 (by decide), small 2 (by decide)⟩
  intro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  classical
  have h4 : ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have h3 : ({0, 1, -1} : Finset (IsLocalRing.ResidueField A)).card ≤ 3 := Finset.card_le_three
  have hex : ∃ e ∈ ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)),
      e ∉ ({0, 1, -1} : Finset (IsLocalRing.ResidueField A)) := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (fun x hx => hcon x hx)
    omega
  obtain ⟨e, -, he⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  obtain ⟨he0, he1, hem1⟩ := he
  have he2 : e ^ 2 - 1 ≠ 0 := by
    intro h
    have : (e - 1) * (e + 1) = 0 := by rw [← h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact he1 (sub_eq_zero.mp h')
    · exact hem1 (eq_neg_of_add_eq_zero_left h')
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective e
  have hxu : IsUnit x := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    exact he0
  apply part1
  refine ⟨hxu.unit, ?_⟩
  rw [IsUnit.unit_spec, ← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
  simpa using he2
