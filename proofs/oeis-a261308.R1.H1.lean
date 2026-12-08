import OMAReductions.R_oeis_a261308_R1

-- Step oeis-a261308.R1.H1
-- Credit: @shingokmg
-- Method: one kernel pass walks the recursion for n ≤ 3000 and confirms that a n = 0 only at
-- n = 2, 20, 188, 1682; there 8n + 7 = 23, 167, 1511, 13463 are prime.

namespace OMA.P_oeis_a261308_R1_H1

open OMA.S_oeis_a261308

def step (n v : ℕ) : ℕ := if n = 0 then 1 else Int.natAbs ((v : ℤ) - (Nat.gcd v (8 * n + 7) : ℤ))

lemma a_succ (n : ℕ) : a (n + 1) = step n (a n) := rfl

def good (n : ℕ) : Bool := n == 2 || n == 20 || n == 188 || n == 1682

def run : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, v => (v != 0 || good n) && run f (n + 1) (step n v)

lemma run_sound : ∀ f n, run f n (a n) = true → ∀ t, t < f → a (n + t) = 0 → good (n + t) = true := by
  intro f
  induction f with
  | zero => intro n _ t ht; omega
  | succ f ih =>
    intro n h t ht hz
    simp only [run, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    rcases t with _ | t
    · simp only [Nat.add_zero] at hz ⊢
      rcases h1 with h1 | h1
      · exact absurd hz h1
      · exact h1
    · rw [← a_succ] at h2
      have := ih (n + 1) h2 t (by omega) (by rwa [show n + 1 + t = n + (t + 1) by omega])
      rwa [show n + 1 + t = n + (t + 1) by omega] at this

lemma table : run 3000 1 1 = true := by decide +kernel

end OMA.P_oeis_a261308_R1_H1

open OMA.S_oeis_a261308 OMA.P_oeis_a261308_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a261308_R1.H1 := by
  intro n h1 h2 hz
  have h := run_sound 3000 1 table (n - 1) (by omega) (by rwa [show 1 + (n - 1) = n by omega])
  rw [show 1 + (n - 1) = n by omega] at h
  simp only [good, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h <;> subst h <;> norm_num
