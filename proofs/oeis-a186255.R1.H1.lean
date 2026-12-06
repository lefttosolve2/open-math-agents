import OMAReductions.R_oeis_a186255_R1

-- Step oeis-a186255.R1.H1: hypothesis H1 of reduction oeis-a186255.R1
-- Credit: @58trgrgy2s-oss
-- Run the recurrence iteratively for n ≤ 3000 (Bool checker, decide +kernel): zeros are 2,5,23,89,337,1335; 3n+2 ∈ {17,71,269,1013,4007} prime by norm_num.

namespace OMA.P_oeis_a186255_R1_H1
open OMA.S_oeis_a186255

/-- One step of the recurrence: value at `n + 1` from value `x` at `n`. -/
def nxt (n x : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * (n + 1) - 1) : ℤ))

theorem u_succ (n : ℕ) (hn : 1 ≤ n) : u (n + 1) = nxt n (u n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [nxt]
  rw [show m + 1 + 1 = m + 2 from rfl, u]

def inZ (n : ℕ) : Bool := n == 2 || n == 5 || n == 23 || n == 89 || n == 337 || n == 1335

def chk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, x => (x != 0 || inZ n) && chk k (n + 1) (nxt n x)

theorem chk_spec : ∀ (k n : ℕ), 1 ≤ n → chk k n (u n) = true →
    ∀ i < k, u (n + i) = 0 → inZ (n + i) = true := by
  intro k
  induction k with
  | zero => intro n _ _ i hi; omega
  | succ k ih =>
    intro n hn h i hi hu
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    rcases i with _ | i
    · simp only [Nat.add_zero] at hu ⊢
      rcases h1 with h1 | h1
      · exact absurd hu h1
      · exact h1
    · rw [← u_succ n hn] at h2
      have := ih (n + 1) (by omega) h2 i (by omega) (by rwa [show n + 1 + i = n + (i + 1) by omega])
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

theorem chk_run : chk 3000 1 1 = true := by decide +kernel

theorem main : OMA.R_oeis_a186255_R1.H1 := by
  intro n h2 h3 h0
  have hZ := chk_spec 3000 1 le_rfl (by simpa [u] using chk_run) (n - 1) (by omega)
    (by rwa [show 1 + (n - 1) = n by omega])
  rw [show 1 + (n - 1) = n by omega] at hZ
  simp only [inZ, Bool.or_eq_true, beq_iff_eq] at hZ
  rcases hZ with ((((h | h) | h) | h) | h) | h <;> subst h <;> first | omega | norm_num

end OMA.P_oeis_a186255_R1_H1

theorem OMA.solution : OMA.R_oeis_a186255_R1.H1 := OMA.P_oeis_a186255_R1_H1.main

