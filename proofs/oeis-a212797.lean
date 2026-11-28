import OMAStatements.S_oeis_a212797
import Mathlib

/-!
# A212797: Mathar's identities with A001109 and A144133 (claim is true)

Sequences. Let s(n) = A001108: s(0) = 0, s(1) = 1, s(n+2) = 6 s(n+1) - s(n) + 2.
Let c(n) = A001109: c(0) = 0, c(1) = 1, c(n+2) = 6 c(n+1) - c(n).
Let g(n) = A144133: g(0..3) = 1, 12, 106, 828 and g(n+4) = 12 g(n+3) - 38 g(n+2) + 12 g(n+1) - g(n).
Let a(n) = 2 n s(n).

Statement. (a) For all n >= 1: a(n) = 16 c(n+1) + 3 c(n) - 16 (g(n) - 6 g(n-1)) - n.
(b) For all n >= 3: a(n) = 3 g(n-1) - 2 g(n-2) + 3 g(n-3) - n.

Proof.

1. For all n: 2 s(n) = c(n+1) - 3 c(n) - 1. Check n = 0 (0 = 1 - 0 - 1) and n = 1 (2 = 6 - 3 - 1).
   For the step, use the recurrence for s and the two induction hypotheses. Both sides of the
   identity at n+2 reduce to 17 c(n+1) - 3 c(n) - 1 once c(n+2) = 6 c(n+1) - c(n) is substituted.
2. For all n: 16 g(n) = (17 n + 16) c(n+1) - (3 n + 3) c(n). Check n = 0, 1, 2, 3 by direct
   computation with c(1..4) = 1, 6, 35, 204. For the step, the fourth-order recurrence of g with
   coefficients 12, -38, 12, -1 is applied to the four previous instances; the affine coefficients
   in n are absorbed by the linear combination in the Lean proof.
3. Part (a), with n = m+1. Multiply the identity of step 1 at index m+1 by (m+1), so that
   2 (m+1) s(m+1) = (m+1)(c(m+2) - 3 c(m+1) - 1). Substitute 16 g(m+1) and 16 g(m) from step 2
   and use the c recurrence. The two sides then agree, which is a linear identity in the
   hypotheses from steps 1 and 2.
4. Part (b), with n = m+3. Multiply the identity of step 1 at index m+3 by (m+3). Substitute
   16 g(m), 16 g(m+1), 16 g(m+2) from step 2 and use the c recurrence. The identity matches
   3 g(m+2) - 2 g(m+1) + 3 g(m) - (m+3), which is the right side of (b).
   Numerical check at n = 3: a(3) = 294, and 3 g(2) - 2 g(1) + 3 g(0) - 3 = 318 - 24 + 3 - 3 = 294.
-/

namespace OMA.S_oeis_a212797

/-- Step 1: 2 s(n) = c(n+1) - 3 c(n) - 1 for all n, by induction using both recurrences. -/
lemma index_eq : ∀ n, 2*squareTriIndex n = c (n+1) - 3*c n - 1
  | 0 | 1 => by decide
  | n+2 => by
    rw [squareTriIndex]
    -- The two induction hypotheses at n and n+1.
    have h := index_eq n
    have h' := index_eq (n+1)
    -- Unfold c(n+2) and c(n+3) with the recurrence, then the identity is linear.
    simp only [c] at h' ⊢
    linarith

/-- Step 2: 16 g(n) = (17 n + 16) c(n+1) - (3 n + 3) c(n) for all n. The base cases n = 0..3 are
direct computation; the step uses the fourth-order recurrence of g. -/
lemma g_eq : ∀ n, 16*g n = (17*(n:ℤ)+16)*c (n+1) - (3*(n:ℤ)+3)*c n
  | 0 | 1 | 2 | 3 => by decide
  | n+4 => by
    rw [g]
    -- The four previous instances of the identity.
    have h₀ := g_eq n
    have h₁ := g_eq (n+1)
    have h₂ := g_eq (n+2)
    have h₃ := g_eq (n+3)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, c] at h₁ h₂ h₃ ⊢
    -- The step is the combination 12 h3 - 38 h2 + 12 h1 - h0 of the previous instances.
    linear_combination 12*h₃ - 38*h₂ + 12*h₁ - h₀

end OMA.S_oeis_a212797

open OMA.S_oeis_a212797 in
theorem OMA.solution : type_of% @OMA.S_oeis_a212797.main := by
  constructor
  · -- Part (a), with n = m+1 >= 1.
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    -- Step 1 at index m+1, multiplied by m+1 to clear the factor 2 n in a(n).
    have hs := congrArg (fun z : ℤ => ((m:ℤ)+1)*z) (index_eq (m+1))
    -- Step 2 at indices m and m+1.
    have h₀ := g_eq m
    have h₁ := g_eq (m+1)
    -- Unfold a and c, and use the c recurrence; the goal is then a linear consequence of hs, h₀, h₁.
    simp only [a, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, c] at *
    nlinarith only [hs, h₀, h₁]
  · -- Part (b), with n = m+3 >= 3.
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
    -- Step 1 at index m+3, multiplied by m+3 to clear the factor 2 n in a(n).
    have hs := congrArg (fun z : ℤ => ((m:ℤ)+3)*z) (index_eq (m+3))
    -- Step 2 at indices m, m+1, m+2.
    have h₀ := g_eq m
    have h₁ := g_eq (m+1)
    have h₂ := g_eq (m+2)
    -- Simplify the shifted indices n-1, n-2, n-3 and unfold a and c.
    simp only [show m+3-1 = m+2 by omega, show m+3-2 = m+1 by omega,
      Nat.add_sub_cancel, a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, c] at *
    nlinarith only [hs, h₀, h₁, h₂]
