import OMAStatements.S_arxiv_2509_16868
import Mathlib

-- Problem: arXiv 2509.16868, Corollary generalizedlogconcavity
-- Credit: @yhay81
-- Proof: if an end term is 0 the bound is trivial; otherwise a > 0 on [i-k, i+k] (no internal
-- zeros), and a_j a_{j+d+2} <= a_{j+1} a_{j+d+1} by induction on d (multiply the case d at j+1
-- with log-concavity at j+1 and cancel a_{j+1} a_{j+2} > 0); chain these down to a_i^2.

namespace OMA.PArxiv2509_16868

theorem stepP (a : ℤ → ℝ) (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2) :
    ∀ d : ℕ, ∀ j : ℤ, (∀ t, j ≤ t → t ≤ j + d + 2 → 0 < a t) →
      a j * a (j + d + 2) ≤ a (j + 1) * a (j + d + 1) := by
  intro d
  induction d with
  | zero =>
    intro j _
    have := hlc (j + 1)
    simp only [add_sub_cancel_right] at this
    push_cast
    have e1 : j + 0 + 2 = j + 1 + 1 := by ring
    have e2 : j + 0 + 1 = j + 1 := by ring
    rw [e1, e2]; nlinarith [this]
  | succ d ih =>
    intro j hpos
    have h1 := ih (j + 1) (fun t ht ht' => hpos t (by omega) (by push_cast at ht' ⊢; omega))
    have h2 := hlc (j + 1)
    simp only [add_sub_cancel_right] at h2
    have p1 : 0 < a (j + 1) := hpos _ (by omega) (by omega)
    have p2 : 0 < a (j + 1 + 1) := hpos _ (by omega) (by omega)
    have p3 : 0 ≤ a j := (hpos _ le_rfl (by omega)).le
    have p4 : 0 ≤ a (j + 1 + d + 2) := (hpos _ (by omega) (by push_cast; omega)).le
    have e1 : j + ((d + 1 : ℕ) : ℤ) + 2 = j + 1 + d + 2 := by push_cast; ring
    have e2 : j + ((d + 1 : ℕ) : ℤ) + 1 = j + 1 + d + 1 := by push_cast; ring
    rw [e1, e2]
    have prod : (a j * a (j + 1 + d + 2)) * (a (j + 1) * a (j + 1 + 1)) ≤
        (a (j + 1) * a (j + 1 + d + 1)) * (a (j + 1) * a (j + 1 + 1)) := by
      calc (a j * a (j + 1 + d + 2)) * (a (j + 1) * a (j + 1 + 1))
          = (a j * a (j + 1 + 1)) * (a (j + 1) * a (j + 1 + d + 2)) := by ring
        _ ≤ a (j + 1) ^ 2 * (a (j + 1 + 1) * a (j + 1 + d + 1)) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right prod (by positivity)

theorem stepQ (a : ℤ → ℝ) (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2) (i : ℤ) :
    ∀ k : ℕ, (∀ t, i - k ≤ t → t ≤ i + k → 0 < a t) → a (i - k) * a (i + k) ≤ a i ^ 2 := by
  intro k
  induction k with
  | zero => intro _; simp; nlinarith
  | succ k ih =>
    intro hpos
    have h1 := stepP a hlc (2 * k) (i - (k + 1 : ℕ)) (fun t ht ht' => hpos t ht (by
      push_cast at ht' ⊢; omega))
    have h2 := ih (fun t ht ht' => hpos t (by push_cast; omega) (by push_cast; omega))
    have e1 : i - ((k + 1 : ℕ) : ℤ) + ((2 * k : ℕ) : ℤ) + 2 = i + ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have e2 : i - ((k + 1 : ℕ) : ℤ) + 1 = i - k := by push_cast; ring
    have e3 : i - ((k + 1 : ℕ) : ℤ) + ((2 * k : ℕ) : ℤ) + 1 = i + k := by push_cast; ring
    rw [e1, e2, e3] at h1
    linarith

end OMA.PArxiv2509_16868

open OMA.PArxiv2509_16868 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a hnn hlc hniz i k
  have main : ∀ m : ℕ, a (i - m) * a (i + m) ≤ a i ^ 2 := by
    intro m
    by_cases h0 : a (i - m) = 0 ∨ a (i + m) = 0
    · rcases h0 with h0 | h0 <;> rw [h0] <;> simp <;> positivity
    push Not at h0
    apply stepQ a hlc i m
    intro t ht ht'
    rcases lt_or_eq_of_le ht with h | h
    · rcases lt_or_eq_of_le ht' with h' | h'
      · exact lt_of_le_of_ne (hnn t) (Ne.symm (hniz _ _ _ h h' h0.1 h0.2))
      · rw [h']; exact lt_of_le_of_ne (hnn _) (Ne.symm h0.2)
    · rw [← h]; exact lt_of_le_of_ne (hnn _) (Ne.symm h0.1)
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact main m
  · have := main (-k).toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    have e1 : i - -k = i + k := by ring
    have e2 : i + -k = i - k := by ring
    rw [e1, e2, mul_comm] at this
    exact this
