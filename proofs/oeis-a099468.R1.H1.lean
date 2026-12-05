import OMAReductions.R_oeis_a099468_R1

-- Step oeis-a099468.R1.H1: hypothesis H1 of reduction oeis-a099468.R1
-- Credit: @58trgrgy2s-oss
-- Every odd n ≤ 400 not among the listed terms has some k < 10 with m(n,k) = n + 2k(k-1) < 2n prime (trial division), checked by decide +kernel.

namespace OMA.P_oeis_a099468_R1_H1

/-- Trial division: no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

def TL : List ℕ := [1, 21, 45, 51, 81, 213, 249, 315]

def chkB (n : ℕ) : Bool :=
  (n % 2 == 0) || TL.contains n ||
    (List.range 10).any (fun k => decide (OMA.S_oeis_a099468.m n k < 2 * n) &&
      ptest (OMA.S_oeis_a099468.m n k))

theorem all_chk : ∀ n < 401, chkB n = true := by decide +kernel

end OMA.P_oeis_a099468_R1_H1

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := by
  intro n hn hodd hg
  have h := OMA.P_oeis_a099468_R1_H1.all_chk n (by omega)
  simp only [OMA.P_oeis_a099468_R1_H1.chkB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨k, -, hk, hp⟩
  · exact absurd (Nat.even_iff.2 h) (Nat.not_even_iff_odd.2 hodd)
  · have hm : n ∈ OMA.P_oeis_a099468_R1_H1.TL := List.contains_iff_mem.1 h
    simp only [OMA.P_oeis_a099468_R1_H1.TL, List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [OMA.S_oeis_a099468.terms]
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> decide
  · exact absurd (OMA.P_oeis_a099468_R1_H1.ptest_sound _ hp) (hg k hk)
