import OMAStatements.S_oeis_a383440
import Mathlib

/-!
# Proof of A383440 (Main diagonal of the Geode Bi-Tri array)

We define the explicit closed form `g0` of the Geode Bi-Tri array, prove that `IsGeode g0` holds
by direct factorial-ratio algebra, prove that any `g` satisfying `IsGeode g` equals `g0` by
induction on `m3`, and evaluate `g0 n n = a n`.
-/

namespace OMA.A383440Proof

open OMA.S_oeis_a383440

private def g0 (m2 m3 : ℕ) : ℚ :=
  ((2 * m2 + 3 * m3 + 3).factorial : ℚ) /
    (((m2 : ℚ) + m3 + 1) * (2 * (m2 : ℚ) + 2 * m3 + 3) *
      ((m2 + 2 * m3 + 2).factorial : ℚ) * (m2.factorial : ℚ) * (m3.factorial : ℚ))

private lemma g0_isGeode : IsGeode g0 := by
  intro m2 m3 hne
  rcases m2 with _ | k <;> rcases m3 with _ | l
  · exact absurd rfl hne
  · simp only [lt_self_iff_false, ↓reduceIte, zero_add, Nat.succ_pos, Nat.add_sub_cancel,
      hyperCatalan, g0]
    have h1 : 2 * 0 + 3 * (l + 1) = 2 * 0 + 3 * l + 3 := by omega
    have h2 : 1 + 0 + 2 * (l + 1) = (0 + 2 * l + 2) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ (0 + 2 * l + 2), Nat.factorial_succ l]
    push_cast
    have hf1 : ((0 + 2 * l + 2).factorial : ℚ) ≠ 0 := by positivity
    have hf2 : (l.factorial : ℚ) ≠ 0 := by positivity
    have hl1 : (l : ℚ) + 1 ≠ 0 := by positivity
    have hl2 : 2 * (l : ℚ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  · simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, lt_self_iff_false, add_zero,
      hyperCatalan, g0]
    have h1 : 2 * k + 3 * 0 + 3 = (2 * (k + 1) + 3 * 0) + 1 := by omega
    have h2 : 1 + (k + 1) + 2 * 0 = k + 2 * 0 + 2 := by omega
    rw [h1, h2, Nat.factorial_succ (2 * (k + 1) + 3 * 0), Nat.factorial_succ k]
    push_cast
    have hf1 : ((k + 2 * 0 + 2).factorial : ℚ) ≠ 0 := by positivity
    have hf2 : (k.factorial : ℚ) ≠ 0 := by positivity
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hk2 : 2 * (k : ℚ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  · simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, hyperCatalan, g0]
    have h1 : 2 * k + 3 * (l + 1) + 3 = (2 * (k + 1) + 3 * (l + 1)) + 1 := by omega
    have h2 : 2 * (k + 1) + 3 * l + 3 = 2 * (k + 1) + 3 * (l + 1) := by omega
    have h3 : 1 + (k + 1) + 2 * (l + 1) = (k + 1 + 2 * l + 2) + 1 := by omega
    have h4 : k + 2 * (l + 1) + 2 = (k + 1 + 2 * l + 2) + 1 := by omega
    rw [h1, h2, h3, h4, Nat.factorial_succ (2 * (k + 1) + 3 * (l + 1)),
      Nat.factorial_succ (k + 1 + 2 * l + 2), Nat.factorial_succ k, Nat.factorial_succ l]
    push_cast
    have hf1 : ((k + 1 + 2 * l + 2).factorial : ℚ) ≠ 0 := by positivity
    have hf2 : (k.factorial : ℚ) ≠ 0 := by positivity
    have hf3 : (l.factorial : ℚ) ≠ 0 := by positivity
    have hd1 : (k : ℚ) + (l : ℚ) + 2 ≠ 0 := by positivity
    have hd2 : 2 * (k : ℚ) + 2 * (l : ℚ) + 5 ≠ 0 := by positivity
    have hd3 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hd4 : (l : ℚ) + 1 ≠ 0 := by positivity
    have hd5 : (k : ℚ) + 2 * (l : ℚ) + 4 ≠ 0 := by positivity
    field_simp
    ring

private lemma isGeode_unique (g : ℕ → ℕ → ℚ) (hg : IsGeode g) (m2 m3 : ℕ) :
    g m2 m3 = g0 m2 m3 := by
  induction m3 generalizing m2 with
  | zero =>
    have h1 := hg (m2 + 1) 0 (by simp)
    have h2 := g0_isGeode (m2 + 1) 0 (by simp)
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, lt_self_iff_false, add_zero] at h1 h2
    linarith
  | succ m3 ih =>
    have h1 := hg (m2 + 1) (m3 + 1) (by simp)
    have h2 := g0_isGeode (m2 + 1) (m3 + 1) (by simp)
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
    have h3 := ih (m2 + 1)
    linarith

private lemma g0_diag (n : ℕ) : g0 n n = a n := by
  unfold g0 a
  have h1 : 2 * n + 3 * n + 3 = 5 * n + 3 := by omega
  have h2 : n + 2 * n + 2 = 3 * n + 2 := by omega
  rw [h1, h2]
  have hf1 : ((3 * n + 2).factorial : ℚ) ≠ 0 := by positivity
  have hf2 : (n.factorial : ℚ) ≠ 0 := by positivity
  have hd1 : (n : ℚ) + n + 1 ≠ 0 := by positivity
  have hd2 : 2 * (n : ℚ) + 2 * n + 3 ≠ 0 := by positivity
  have hd3 : 8 * (n : ℚ) ^ 2 + 10 * n + 3 ≠ 0 := by positivity
  field_simp
  ring

end OMA.A383440Proof

open OMA.A383440Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a383440.main :=
  ⟨⟨g0, g0_isGeode⟩, fun g hg n => by rw [isGeode_unique g hg n n, g0_diag]⟩
