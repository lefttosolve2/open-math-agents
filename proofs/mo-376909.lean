import OMAStatements.S_mo_376909
import Mathlib

-- Proof against the statement in pull request 129598: mass 9/10 at 1 plus a thin geometric tail.

namespace OMA.S_mo_376909.W

noncomputable def q (n : ℕ) : ℝ := (99 / 100) * (1 / 100) ^ n

noncomputable def p (n : ℕ) : ℝ := (if n = 1 then 9 / 10 else 0) + (1 / 10) * q n

theorem hq : HasSum q 1 := by
  have := (hasSum_geometric_of_lt_one (r := 1 / 100) (by norm_num) (by norm_num)).mul_left (99 / 100)
  have e : (99 / 100 : ℝ) * (1 - 1 / 100)⁻¹ = 1 := by norm_num
  rw [e] at this
  exact this

theorem sq_le (n : ℕ) : (n : ℝ) ^ 2 ≤ 4 ^ n := by
  have h := Nat.lt_two_pow_self (n := n)
  have h' : (n : ℝ) < 2 ^ n := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ n := by positivity
  calc (n : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := by gcongr
    _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem sol : ∃ (p : ℕ → ℝ) (μ m₂ : ℝ),
    (∀ n, 0 < p n) ∧ HasSum p 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * p n) μ ∧
    HasSum (fun n : ℕ => (n : ℝ)^2 * p n) m₂ ∧ m₂ - μ^2 < μ := by
  have hpos : ∀ n, 0 < p n := by
    intro n; unfold p q; split_ifs <;> positivity
  have hp : HasSum p 1 := by
    have h1 : HasSum (fun n : ℕ => if n = 1 then (9 / 10 : ℝ) else 0) (9 / 10) := hasSum_ite_eq 1 _
    have := h1.add (hq.mul_left (1 / 10))
    unfold p
    convert this using 1
    norm_num
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * q n) := by
    unfold q
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 100 : ℝ)) (by norm_num [abs_of_pos])).mul_left (99 / 100)
    exact this.congr (fun n => by ring)
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * q n) := by
    unfold q
    have := (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 100 : ℝ)) (by norm_num [abs_of_pos])).mul_left (99 / 100)
    exact this.congr (fun n => by ring)
  have e1 : (fun n : ℕ => (n : ℝ) * p n) =
      fun n : ℕ => (if n = 1 then (9 / 10 : ℝ) else 0) + (1 / 10) * ((n : ℝ) * q n) := by
    funext n; unfold p; split_ifs with h <;> simp [h]; ring
  have e2 : (fun n : ℕ => (n : ℝ) ^ 2 * p n) =
      fun n : ℕ => (if n = 1 then (9 / 10 : ℝ) else 0) + (1 / 10) * ((n : ℝ) ^ 2 * q n) := by
    funext n; unfold p; split_ifs with h <;> simp [h]; ring
  set S1 := ∑' n : ℕ, (n : ℝ) * q n
  set S2 := ∑' n : ℕ, (n : ℝ) ^ 2 * q n
  have hS1 : 0 ≤ S1 := tsum_nonneg (fun n => by unfold q; positivity)
  have hS2 : S2 ≤ (99 / 100) * (1 - 4 / 100)⁻¹ := by
    have hg := (hasSum_geometric_of_lt_one (r := 4 / 100) (by norm_num) (by norm_num)).mul_left (99 / 100)
    refine hasSum_le (fun n => ?_) hs2.hasSum hg
    unfold q
    have := sq_le n
    have hr : ((1 : ℝ) / 100) ^ n * 4 ^ n = (4 / 100) ^ n := by rw [← mul_pow]; norm_num
    have hpos : (0 : ℝ) ≤ (1 / 100) ^ n := by positivity
    nlinarith
  refine ⟨p, 9 / 10 + (1 / 10) * S1, 9 / 10 + (1 / 10) * S2, hpos, hp, ?_, ?_, ?_⟩
  · rw [e1]; exact (hasSum_ite_eq 1 _).add (hs1.hasSum.mul_left _)
  · rw [e2]; exact (hasSum_ite_eq 1 _).add (hs2.hasSum.mul_left _)
  · nlinarith

end OMA.S_mo_376909.W

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := OMA.S_mo_376909.W.sol
