import OMAReductions.R_oeis_a046747_R1_H2_R1_H2_R1

open Finset Filter OMA.S_oeis_a046747
open scoped Classical

private lemma two_mul_choose_two (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

theorem OMA.solution : OMA.R_oeis_a046747_R1_H2_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm1
    norm_num at hm1
  obtain ⟨N₀, hN₀⟩ := h m hm_pos
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hnat := hN₀ n hn
  dsimp only at hnat ⊢
  rw [← two_mul_choose_two n] at hnat
  have hreal : (m : ℝ) * ((∑ B ∈ univ.filter fun B : Fin n → Fin (n + 1) → Bool =>
      LinearIndependent ℝ (fun i => fun j => if B i j then (1 : ℝ) else 0),
      (univ.filter fun y : Fin (n + 1) → Bool =>
        y ≠ (fun _ => false) ∧ (∀ i, y ≠ B i) ∧
        (fun j => if y j then (1 : ℝ) else 0) ∈
          Submodule.span ℝ (Set.range (fun i => fun j => if B i j then (1 : ℝ) else 0)) ∧
        (∀ j, (∀ i, B i j = false) → y j = true) ∧
        ∀ j k, j ≠ k → (∀ i, B i j = B i k) → y j ≠ y k).card : ℕ) : ℝ)
      ≤ ((2 * (n + 2).choose 2 * 2 ^ ((n + 1) * n) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hS : (0 : ℝ) ≤ ((∑ B ∈ univ.filter fun B : Fin n → Fin (n + 1) → Bool =>
      LinearIndependent ℝ (fun i => fun j => if B i j then (1 : ℝ) else 0),
      (univ.filter fun y : Fin (n + 1) → Bool =>
        y ≠ (fun _ => false) ∧ (∀ i, y ≠ B i) ∧
        (fun j => if y j then (1 : ℝ) else 0) ∈
          Submodule.span ℝ (Set.range (fun i => fun j => if B i j then (1 : ℝ) else 0)) ∧
        (∀ j, (∀ i, B i j = false) → y j = true) ∧
        ∀ j k, j ≠ k → (∀ i, B i j = B i k) → y j ≠ y k).card : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith
