import OMAStatements.S_arxiv_2407_18678
import Mathlib


open OMA.S_arxiv_2407_18678 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_18678.main := by
  intro a r ha hr
  classical
  have hex : ∃ s : ℕ, 4 * r < ((s : ℤ) + 1) ^ 2 * (4 * a - 1) := by
    refine ⟨(4 * r).toNat, ?_⟩
    have h1 : (4 * r : ℤ) ≤ ((4 * r).toNat : ℤ) := Int.self_le_toNat _
    have h0 : (0 : ℤ) ≤ ((4 * r).toNat : ℤ) := by positivity
    nlinarith
  set s := Nat.find hex with hs
  have hspec : 4 * r < ((s : ℤ) + 1) ^ 2 * (4 * a - 1) := Nat.find_spec hex
  have hmin : ∀ m < s, ¬ (4 * r < ((m : ℤ) + 1) ^ 2 * (4 * a - 1)) := fun m hm => Nat.find_min hex hm
  -- s ≥ 8a - 1
  have hbig : 8 * a - 1 ≤ (s : ℤ) := by
    by_contra hcon
    push_neg at hcon
    have h1 : (s : ℤ) + 1 ≤ 8 * a - 1 := by omega
    have h2 : 0 ≤ (s : ℤ) + 1 := by positivity
    have : ((s : ℤ) + 1) ^ 2 * (4 * a - 1) ≤ (8 * a - 1) ^ 2 * (4 * a - 1) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith
    linarith
  have hspos : 0 < s := by
    have : (0 : ℤ) < s := by linarith
    exact_mod_cast this
  have hlow : (s : ℤ) ^ 2 * (4 * a - 1) ≤ 4 * r := by
    have := hmin (s - 1) (by omega)
    push_neg at this
    have hc : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ s)]; ring
    rw [hc] at this
    simpa using this
  refine ⟨s, hspos, ?_, ?_⟩
  · -- 4 r ≤ 4 s^2 a - 4
    have hS : (0 : ℤ) ≤ (s : ℤ) - (8 * a - 1) := by linarith
    nlinarith
  · nlinarith
