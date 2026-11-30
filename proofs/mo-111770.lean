import OMAStatements.S_mo_111770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_111770.main := by
  intro n z
  classical
  have hshape : ∀ m : Multiset ℕ, m ∈ OMA.S_mo_111770.shapes n ↔
      (m.sum ≤ Fintype.card (Fin n) ∧ ∀ a ∈ m, 2 ≤ a) := by
    intro m
    simp only [OMA.S_mo_111770.shapes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.card_fin]
    constructor
    · rintro ⟨k, hk, p, hp, rfl⟩
      exact ⟨by rw [p.parts_sum]; omega, hp⟩
    · rintro ⟨h1, h2⟩
      exact ⟨m.sum, by omega, ⟨m, fun {i} hi => by have := h2 i hi; omega, rfl⟩, h2, rfl⟩
  have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      σ.cycleType ∈ OMA.S_mo_111770.shapes n := by
    intro σ _
    rw [hshape]
    exact ⟨σ.sum_cycleType_le, fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  unfold OMA.S_mo_111770.appell
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (hshape m).1 hm
  have hcard := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
  rw [if_pos hm', Fintype.card_fin] at hcard
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        (z + Real.eulerMascheroniConstant) ^ (Fintype.card (Function.fixedPoints σ)) *
        (σ.cycleType.map fun j => riemannZeta (j : ℂ)).prod =
      ((((-1 : ℤˣ) ^ (m.sum + m.card) : ℤˣ) : ℤ) : ℂ) *
        (z + Real.eulerMascheroniConstant) ^ (n - m.sum) *
        (m.map fun j => riemannZeta (j : ℂ)).prod := by
    intro σ hσ
    have h := (Finset.mem_filter.1 hσ).2
    rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.card_fixedPoints, h, Fintype.card_fin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hD : (((Nat.factorial (n - m.sum) * m.prod *
      ∏ j ∈ m.toFinset, Nat.factorial (m.count j) : ℕ)) : ℂ) ≠ 0 := by
    intro h0
    have h1 : (Nat.factorial (n - m.sum) * m.prod *
      ∏ j ∈ m.toFinset, Nat.factorial (m.count j) : ℕ) = 0 := by exact_mod_cast h0
    rw [h1, mul_zero] at hcard
    exact (Nat.factorial_pos n).ne hcard
  have hc : ((Finset.card (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m)) : ℕ) : ℂ) =
      (Nat.factorial n : ℂ) / ((Nat.factorial (n - m.sum) * m.prod *
      ∏ j ∈ m.toFinset, Nat.factorial (m.count j) : ℕ) : ℂ) := by
    rw [eq_div_iff hD]
    exact_mod_cast hcard
  rw [hc]
  ring
