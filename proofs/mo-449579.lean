import OMAStatements.S_mo_449579
import Mathlib

namespace OMA.Proof_mo_449579

theorem real_bound (x y P : ℝ) (hy : 0 ≤ y) (hyP : y ≤ P) (hP : 0 < P) :
    (x ^ 2 - y ^ 2) * (P - 1) / (2 * P) + y * (y - 1) / 2 ≤ (1 - 1 / P) * x ^ 2 / 2 := by
  have key : (1 - 1 / P) * x ^ 2 / 2 - ((x ^ 2 - y ^ 2) * (P - 1) / (2 * P) + y * (y - 1) / 2)
      = y * (P - y) / (2 * P) := by
    field_simp
    ring
  have : 0 ≤ y * (P - y) / (2 * P) := by
    apply div_nonneg (mul_nonneg hy (by linarith)) (by linarith)
  linarith

theorem main_proof : ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (p : ℕ), 0 < p →
    G.CliqueFree (p + 1) →
    (G.edgeSet.ncard : ℝ) ≤ (1 - 1 / (p : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 := by
  intro V _ G p hp hcf
  classical
  have h1 := hcf.card_edgeFinset_le
  simp only at h1
  set n := Fintype.card V
  set s := n % p
  have hsn : s ≤ n := Nat.mod_le n p
  have hsp : s < p := Nat.mod_lt n hp
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard]
  have h2 : (G.edgeFinset.card : ℝ) ≤
      (((n ^ 2 - s ^ 2) * (p - 1) / (2 * p) : ℕ) : ℝ) + ((s.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : (((n ^ 2 - s ^ 2) * (p - 1) / (2 * p) : ℕ) : ℝ) ≤
      (((n ^ 2 - s ^ 2) * (p - 1) : ℕ) : ℝ) / ((2 * p : ℕ) : ℝ) := Nat.cast_div_le
  have h4 : (((n ^ 2 - s ^ 2) * (p - 1) : ℕ) : ℝ) = ((n : ℝ) ^ 2 - (s : ℝ) ^ 2) * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left hsn 2), Nat.cast_sub hp]
    push_cast
    ring
  have h5 : ((s.choose 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ s
  rw [h4] at h3
  push_cast at h3
  have h6 := real_bound (n : ℝ) (s : ℝ) (p : ℝ) (Nat.cast_nonneg _) (by exact_mod_cast hsp.le)
    (by exact_mod_cast hp)
  linarith

end OMA.Proof_mo_449579

theorem OMA.solution : type_of% @OMA.S_mo_449579.main :=
  OMA.Proof_mo_449579.main_proof
