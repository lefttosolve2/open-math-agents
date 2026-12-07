import OMAReductions.R_oeis_a280185_R1

namespace A280185Calc

/-- Decimal digits with explicit fuel, by structural recursion. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ f n, n < 10 ^ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n h; simp at h; subst h; simp [dg]
  | succ f ih =>
    intro n h
    simp only [dg]
    split_ifs with h0
    · subst h0; simp
    · rw [ih _ (by rw [pow_succ] at h; omega)]
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)]

/-- Fibonacci pair by structural recursion. -/
def fp : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => ((fp k).2, (fp k).1 + (fp k).2)

theorem fp_eq : ∀ k, fp k = (Nat.fib k, Nat.fib (k + 1)) := by
  intro k
  induction k with
  | zero => simp [fp]
  | succ k ih => simp only [fp, ih, Nat.fib_add_two]

theorem fib_lt : Nat.fib 2619 < 10 ^ 600 := by
  rw [show Nat.fib 2619 = (fp 2619).1 by rw [fp_eq]]
  decide +kernel

theorem sum_eq : ((dg 600 (fp 2619).1).sum : ℤ) = 2711 := by
  have : (dg 600 (fp 2619).1).sum = 2711 := by decide +kernel
  rw [this]; rfl

end A280185Calc

theorem OMA.solution : OMA.R_oeis_a280185_R1.H2 := by
  unfold OMA.R_oeis_a280185_R1.H2 OMA.S_oeis_a280185.a
  rw [← A280185Calc.dg_eq 600 _ A280185Calc.fib_lt]
  have h := A280185Calc.sum_eq
  rw [A280185Calc.fp_eq] at h
  simp only at h
  rw [h]; norm_num
