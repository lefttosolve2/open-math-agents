import OMAStatements.S_mse_2494916

namespace OMA.P_mse_2494916

open OMA.S_mse_2494916 Equiv.Perm

private def mkP (f : Fin 5 → Fin 5) (g : Fin 5 → Fin 5)
    (h1 : Function.LeftInverse g f) (h2 : Function.RightInverse g f) : P :=
  ⟨f, g, h1, h2⟩

private lemma conj_commutator (r a b h : P) (ha : sign a = 1) (hb : sign b = 1)
    (hab : a * b * a⁻¹ * b⁻¹ = r) :
    ∃ a' b' : P, sign a' = 1 ∧ sign b' = 1 ∧ a' * b' * a'⁻¹ * b'⁻¹ = h * r * h⁻¹ := by
  refine ⟨h * a * h⁻¹, h * b * h⁻¹, ?_, ?_, ?_⟩
  · simp [map_mul, ha]
  · simp [map_mul, hb]
  · rw [← hab]
    group

theorem solution : type_of% @OMA.S_mse_2494916.main := by
  intro g hg
  -- Four cycle-type representatives of A_5:
  let r1 : P := 1
  let r2 : P := Equiv.swap 0 1 * Equiv.swap 1 2 -- 3-cycle (0 1 2): 0↦1, 1↦2, 2↦0
  let r3 : P := Equiv.swap 0 1 * Equiv.swap 2 3 -- (0 1)(2 3)
  let r4 : P := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 -- 5-cycle
  -- Witness commutators for each representative (all checked by decide):
  have hw1 : ∃ a b : P, sign a = 1 ∧ sign b = 1 ∧ a * b * a⁻¹ * b⁻¹ = r1 :=
    ⟨1, 1, by simp, by simp, by simp [r1]⟩
  have hw2 : ∃ a b : P, sign a = 1 ∧ sign b = 1 ∧ a * b * a⁻¹ * b⁻¹ = r2 := by
    refine ⟨Equiv.swap 1 2 * Equiv.swap 3 4, Equiv.swap 0 1 * Equiv.swap 3 4, ?_, ?_, ?_⟩ <;> decide
  have hw3 : ∃ a b : P, sign a = 1 ∧ sign b = 1 ∧ a * b * a⁻¹ * b⁻¹ = r3 := by
    refine ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 2 1, ?_, ?_, ?_⟩ <;> decide
  have hw4 : ∃ a b : P, sign a = 1 ∧ sign b = 1 ∧ a * b * a⁻¹ * b⁻¹ = r4 := by
    -- a = (2 3 4), b = (0 3 4 1 2)
    refine ⟨Equiv.swap 2 3 * Equiv.swap 3 4,
      Equiv.swap 0 3 * Equiv.swap 3 4 * Equiv.swap 4 1 * Equiv.swap 1 2, ?_, ?_, ?_⟩ <;> decide
  -- Show g is conjugate to one of r1, r2, r3, r4 via cycleType!
  have hsum : g.cycleType.sum ≤ 5 := by
    simpa [Fintype.card_fin] using g.sum_cycleType.le.trans (Finset.card_le_univ g.support)
  have hge2 : ∀ m ∈ g.cycleType, 2 ≤ m := fun m hm => g.two_le_of_mem_cycleType hm
  have hpar : Even (g.cycleType.sum + g.cycleType.card) := by
    have hsign := g.sign_of_cycleType
    rw [hg] at hsign
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hneg : (-1 : ℤˣ) ^ (g.cycleType.sum + g.cycleType.card) = -1 := hodd.neg_one_pow
    rw [hneg] at hsign
    exact absurd hsign (by decide)
  -- Classify all multisets s of naturals ≥ 2 with sum ≤ 5 and even (sum + card)
  have hcases : g.cycleType = 0 ∨ g.cycleType = {3} ∨ g.cycleType = {2, 2} ∨ g.cycleType = {5} := by
    generalize hs : g.cycleType = s at hsum hge2 hpar ⊢
    induction s using Multiset.induction_on with
    | empty => left; rfl
    | cons a t _ =>
      have ha : 2 ≤ a := hge2 a (Multiset.mem_cons_self a t)
      induction t using Multiset.induction_on with
      | empty =>
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Multiset.card_cons,
          Multiset.card_zero, zero_add] at hsum hpar
        have : a = 3 ∨ a = 5 := by
          rcases hpar with ⟨k, hk⟩
          omega
        rcases this with rfl | rfl
        · right; left; rfl
        · right; right; right; rfl
      | cons b u _ =>
        have hb : 2 ≤ b := hge2 b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b u))
        have hu0 : u = 0 := by
          by_contra hne
          obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
          have hc2 : 2 ≤ c := hge2 c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
          have hcu : c ≤ u.sum := Multiset.le_sum_of_mem hc
          simp only [Multiset.sum_cons] at hsum
          omega
        subst hu0
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, Multiset.card_cons,
          Multiset.card_zero, zero_add] at hsum hpar
        have hab : a = 2 ∧ b = 2 := by
          rcases hpar with ⟨k, hk⟩
          omega
        rcases hab with ⟨rfl, rfl⟩
        right; right; left; rfl
  have hct1 : r1.cycleType = 0 := by decide
  have hct2 : r2.cycleType = {3} := by decide
  have hct3 : r3.cycleType = {2, 2} := by decide
  have hct4 : r4.cycleType = {5} := by decide
  rcases hcases with h | h | h | h
  · rw [← hct1] at h
    obtain ⟨h_conj, hh⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr h.symm)
    obtain ⟨a, b, ha, hb, hab⟩ := hw1
    exact hh ▸ conj_commutator r1 a b h_conj ha hb hab
  · rw [← hct2] at h
    obtain ⟨h_conj, hh⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr h.symm)
    obtain ⟨a, b, ha, hb, hab⟩ := hw2
    exact hh ▸ conj_commutator r2 a b h_conj ha hb hab
  · rw [← hct3] at h
    obtain ⟨h_conj, hh⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr h.symm)
    obtain ⟨a, b, ha, hb, hab⟩ := hw3
    exact hh ▸ conj_commutator r3 a b h_conj ha hb hab
  · rw [← hct4] at h
    obtain ⟨h_conj, hh⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr h.symm)
    obtain ⟨a, b, ha, hb, hab⟩ := hw4
    exact hh ▸ conj_commutator r4 a b h_conj ha hb hab

end OMA.P_mse_2494916

theorem OMA.solution : type_of% @OMA.S_mse_2494916.main :=
  OMA.P_mse_2494916.solution
