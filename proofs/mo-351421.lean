import OMAStatements.S_mo_351421
import Mathlib

/-!
Let A be the family of subsets S with at least two elements in S and in its complement. Counting
A by cardinality gives #A + 2n + 2 = 2^n. The map S ↦ {S, Sᶜ} is two-to-one on A (its fibre over
{S, Sᶜ} is {S, Sᶜ}, and S ≠ Sᶜ), so #A = 2 #I, which gives #I = 2^(n-1) - n - 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_351421.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  set A : Finset (Finset (Fin (m + 1 + 1 + 1))) :=
    Finset.univ.filter (fun S => 2 ≤ S.card ∧ 2 ≤ Sᶜ.card) with hA
  show (A.image fun S => ({S, Sᶜ} : Finset (Finset (Fin (m + 1 + 1 + 1))))).card
    = 2 ^ (m + 1 + 1 + 1 - 1) - (m + 1 + 1 + 1) - 1
  have hbound : ∀ S : Finset (Fin (m + 1 + 1 + 1)), S.card ≤ m + 1 + 1 + 1 := by
    intro S
    have := S.card_le_univ
    rwa [Fintype.card_fin] at this
  have hmemA : ∀ S : Finset (Fin (m + 1 + 1 + 1)),
      S ∈ A ↔ 2 ≤ S.card ∧ S.card + 2 ≤ m + 1 + 1 + 1 := by
    intro S
    have h1 := hbound S
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_compl,
      Fintype.card_fin]
    omega
  -- counting A by cardinality
  have H1 : ∀ k, 2 ≤ k → k + 2 ≤ m + 1 + 1 + 1 →
      (A.filter fun a => a.card = k).card = (m + 1 + 1 + 1).choose k := by
    intro k hk1 hk2
    have : A.filter (fun a => a.card = k) = Finset.powersetCard k Finset.univ := by
      ext S
      rw [Finset.mem_filter, hmemA, Finset.mem_powersetCard]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨Finset.subset_univ _, h⟩
      · rintro ⟨_, h⟩
        exact ⟨⟨by omega, by omega⟩, h⟩
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have H2 : ∀ k, (k < 2 ∨ m + 1 + 1 + 1 < k + 2) → (A.filter fun a => a.card = k).card = 0 := by
    intro k hk
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun S hS hc => ?_)
    have hc' : S.card = k := hc
    have := (hmemA S).1 hS
    omega
  have peel : ∀ g : ℕ → ℕ, ∑ k ∈ Finset.range (m + 1 + 1 + 1 + 1), g k
      = ∑ k ∈ Finset.range m, g (k + 1 + 1) + g (0 + 1) + g 0 + g (m + 1 + 1)
        + g (m + 1 + 1 + 1) := by
    intro g
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_range_succ']
  have gen : ∀ g h : ℕ → ℕ, (∀ k, 2 ≤ k → k + 2 ≤ m + 1 + 1 + 1 → g k = h k) →
      (∀ k, (k < 2 ∨ m + 1 + 1 + 1 < k + 2) → g k = 0) →
      ∑ k ∈ Finset.range (m + 1 + 1 + 1 + 1), g k + h (0 + 1) + h 0 + h (m + 1 + 1)
        + h (m + 1 + 1 + 1) = ∑ k ∈ Finset.range (m + 1 + 1 + 1 + 1), h k := by
    intro g h G1 G2
    have mid : ∑ k ∈ Finset.range m, g (k + 1 + 1) = ∑ k ∈ Finset.range m, h (k + 1 + 1) :=
      Finset.sum_congr rfl (fun k hk => G1 (k + 1 + 1) (by omega)
        (by have := Finset.mem_range.1 hk; omega))
    rw [peel g, peel h, mid]
    have e0 := G2 0 (by omega)
    have e1 := G2 (0 + 1) (by omega)
    have e2 := G2 (m + 1 + 1) (by omega)
    have e3 := G2 (m + 1 + 1 + 1) (by omega)
    omega
  have hcount : A.card = ∑ k ∈ Finset.range (m + 1 + 1 + 1 + 1),
      (A.filter fun a => a.card = k).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun S _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hbound S))))
  have hsum : A.card + 2 * (m + 1 + 1 + 1) + 2 = 2 ^ (m + 1 + 1 + 1) := by
    have G : ∑ k ∈ Finset.range (m + 1 + 1 + 1 + 1), (A.filter fun a => a.card = k).card
        + (m + 1 + 1 + 1).choose (0 + 1) + (m + 1 + 1 + 1).choose 0
        + (m + 1 + 1 + 1).choose (m + 1 + 1) + (m + 1 + 1 + 1).choose (m + 1 + 1 + 1)
        = ∑ k ∈ Finset.range (m + 1 + 1 + 1 + 1), (m + 1 + 1 + 1).choose k :=
      gen (fun k => (A.filter fun a => a.card = k).card) (fun k => (m + 1 + 1 + 1).choose k)
        H1 H2
    rw [Nat.sum_range_choose, ← hcount, zero_add, Nat.choose_one_right, Nat.choose_zero_right,
      Nat.choose_succ_self_right, Nat.choose_self] at G
    generalize 2 ^ (m + 1 + 1 + 1) = P at G ⊢
    omega
  -- the map S ↦ {S, Sᶜ} is two-to-one on A
  have hfibS : ∀ S ∈ A, A.filter (fun a => ({a, aᶜ} : Finset (Finset (Fin (m + 1 + 1 + 1))))
      = {S, Sᶜ}) = {S, Sᶜ} := by
    intro S hS
    ext T
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hT⟩
      have key : T ∈ ({S, Sᶜ} : Finset (Finset (Fin (m + 1 + 1 + 1)))) := by
        rw [← hT]
        exact Finset.mem_insert_self _ _
      rw [Finset.mem_insert, Finset.mem_singleton] at key
      exact key
    · rintro (rfl | rfl)
      · exact ⟨hS, rfl⟩
      · refine ⟨(hmemA _).2 ?_, by rw [compl_compl, Finset.pair_comm]⟩
        have h1 := (hmemA S).1 hS
        have h2 := hbound S
        rw [Finset.card_compl, Fintype.card_fin]
        omega
  have hne : ∀ S : Finset (Fin (m + 1 + 1 + 1)), S ≠ Sᶜ := by
    intro S h
    have h1 : (0 : Fin (m + 1 + 1 + 1)) ∈ S ↔ (0 : Fin (m + 1 + 1 + 1)) ∈ Sᶜ := by
      rw [← h]
    rw [Finset.mem_compl] at h1
    exact iff_not_self h1
  have hfib2 : ∀ b ∈ A.image (fun S => ({S, Sᶜ} : Finset (Finset (Fin (m + 1 + 1 + 1))))),
      (A.filter fun a => ({a, aᶜ} : Finset (Finset (Fin (m + 1 + 1 + 1)))) = b).card = 2 := by
    intro b hb
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hb
    rw [hfibS S hS]
    exact Finset.card_pair_eq_two_iff.2 (hne S)
  have hpair : (A.image fun S => ({S, Sᶜ} : Finset (Finset (Fin (m + 1 + 1 + 1))))).card * 2
      = A.card := by
    rw [Finset.card_eq_sum_card_image
      (fun S : Finset (Fin (m + 1 + 1 + 1)) => ({S, Sᶜ} : Finset (Finset (Fin (m + 1 + 1 + 1)))))
      A, Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul]
  rw [Nat.add_sub_cancel]
  rw [pow_succ] at hsum
  generalize 2 ^ (m + 1 + 1) = P at hsum ⊢
  omega
