import OMAStatements.S_oeis_a308092
import Mathlib

-- Adapted from the upstream A308092 proof. This revision uses the empty prefix to make both recurrences uniform.

-- Problem: A308092: The sum of the first n terms of the sequence is the concatenation of the first n bits of the sequence read as binary, with a(1) = 1.
-- Upstream: formal-conjectures statements/oeis-a308092.lean:0 (declaration OMA.S_oeis_a308092.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write S(n) = a(1) + ... + a(n) and c(n) for bit n + 1 of the sequence (0-based index n). Every
term has at least one bit, so `stream a n` has at least n bits and is a prefix of `stream a (n+1)`;
hence the first n + 1 bits are the first n bits followed by c(n), and S(n+1) = 2 S(n) + c(n),
that is a(n+1) = S(n) + c(n), with c(n) ∈ {0, 1}. So a(n+1) = S(n) + c(n) and
a(n+2) = 2 S(n) + c(n) + c(n+1), and the weight of p + b is at most the weight of 2p + b + c for
bits b, c (the lemmas `ones_double`, `ones_double_succ`, `ones_succ_le` and `ones_transition`
below are reused from the merged proof proofs/oeis-a324608.lean on main, which treats the same
conjecture for A324608 = A000120(A308092)). -/

namespace OMA.P_oeis_a308092

open OMA.S_oeis_a308092

private theorem ones_double (n : ℕ) : ones (2*n) = ones n := by
  by_cases hn : n = 0
  · simp [hn, ones]
  · unfold ones
    rw [show 2*n = 0+2*n by omega, Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)]
    simp

private theorem ones_double_succ (n : ℕ) : ones (2*n+1) = ones n + 1 := by
  unfold ones
  rw [show 2*n+1 = 1+2*n by omega, Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))]
  simp

private theorem ones_succ_le (n : ℕ) : ones (n+1) ≤ ones n+1 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ones_double_succ, ones_double]
  · rw [show 2*k+1+1 = 2*(k+1) by omega, ones_double, ones_double_succ]
    have := ih k (by omega)
    omega

private theorem ones_transition (p b c : ℕ) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    ones (p+b) ≤ ones (2*p+b+c) := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · simp only [Nat.add_zero, ones_double, le_refl]
  · simp only [Nat.add_zero, ones_double_succ]
    omega
  · simpa only [Nat.add_zero, ones_double_succ] using ones_succ_le p
  · rw [show 2*p+1+1 = 2*(p+1) by omega, ones_double]

-- Prefix length and validity of every digit are preserved by the same append.
private theorem stream_succ (a : ℕ → ℕ) (n : ℕ) :
    stream a (n+1) = stream a n ++ binary (a (n+1)) := by
  simp [stream, List.range_succ]

private theorem stream_spec (a : ℕ → ℕ) (n : ℕ) :
    n ≤ (stream a n).length ∧ ∀ y ∈ stream a n, y < 2 := by
  induction n with
  | zero => simp [stream]
  | succ n ih =>
    rw [stream_succ]
    obtain ⟨hlen, hbits⟩ := ih
    unfold binary
    split_ifs with h
    · constructor
      · simpa using hlen
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hbits y hy
        · have : y = 0 := by simpa using hy
          omega
    · have hpos := List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero (b := 2) |>.mpr h)
      constructor
      · simp only [List.length_append, List.length_reverse]; omega
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hbits y hy
        · exact Nat.digits_lt_base (by decide : 1 < 2) (List.mem_reverse.mp hy)

theorem readBinary_snoc (l : List ℕ) (b : ℕ) : readBinary (l ++ [b]) = 2 * readBinary l + b := by
  unfold readBinary
  rw [List.reverse_append]
  simp [Nat.ofDigits_cons]
  ring

/-- The bit of index n (0-based) of the sequence. -/
def c (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (stream a (n + 1))[n]'(Nat.lt_of_succ_le ((stream_spec a (n + 1)).1))

theorem c_lt (a : ℕ → ℕ) (n : ℕ) : c a n = 0 ∨ c a n = 1 := by
  have : c a n < 2 := (stream_spec a _).2 _ (List.getElem_mem _)
  omega

private def total (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, a i

private theorem total_eq_read (a : ℕ → ℕ) (h : IsA308092 a) (n : ℕ) :
    total a n = readBinary ((stream a n).take n) := by
  cases n with
  | zero => simp [total, readBinary]
  | succ n => exact h.2 _ (by omega)

private theorem S_succ (a : ℕ → ℕ) (h : IsA308092 a) (n : ℕ) :
    total a (n+1) = 2 * total a n + c a n := by
  rw [total_eq_read a h (n+1), total_eq_read a h n,
    List.take_succ_eq_append_getElem (Nat.lt_of_succ_le (stream_spec a (n+1)).1), readBinary_snoc]
  congr 2
  rw [stream_succ, List.take_append_of_le_length (stream_spec a n).1]

private theorem a_succ (a : ℕ → ℕ) (h : IsA308092 a) (n : ℕ) :
    a (n+1) = total a n + c a n := by
  have hs := S_succ a h n
  unfold total at hs ⊢
  rw [Finset.sum_Icc_succ_top (by omega)] at hs
  omega

end OMA.P_oeis_a308092

open OMA.P_oeis_a308092 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308092.main := by
  intro a h n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  rw [show k+2-1 = k+1 by omega, a_succ a h k, a_succ a h (k+1), S_succ a h k]
  simpa [add_assoc] using ones_transition (total a k) (c a k) (c a (k+1)) (c_lt a k) (c_lt a (k+1))
