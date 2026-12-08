import OMAStatements.S_arxiv_2303_14266
import Mathlib

open Polynomial

lemma OMA.S2303.mulEval (p q : ℕ) (x : ℤ) :
    (descPochhammer ℤ p).eval x * (descPochhammer ℤ q).eval (x - p) =
      (descPochhammer ℤ (p + q)).eval x := by
  have := congrArg (fun P => P.eval x) (descPochhammer_mul (R := ℤ) p q)
  simpa [eval_mul, eval_comp] using this

lemma OMA.S2303.fact_choose (y : ℤ) (m : ℕ) :
    (m.factorial : ℤ) * Ring.choose y m = (descPochhammer ℤ m).eval y := by
  rw [eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14266.main := by
  intro n N k r hn hN hk _
  set m := n * N - 1 with hm
  have hnN : 1 ≤ n * N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hmcast : (m : ℤ) = (n : ℤ) * N - 1 := by
    rw [hm, Nat.cast_sub hnN]; push_cast; ring
  have hkcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  set a : ℤ := (n : ℤ) * r - 1 with ha
  have h1 : (n : ℤ) * r - k = a - ((k - 1 : ℕ) : ℤ) := by rw [hkcast, ha]; ring
  have h2 : (n : ℤ) * (r - N) = a - (m : ℤ) := by rw [hmcast, ha]; ring
  rw [h1, h2, ← eval_eq_smeval, ← eval_eq_smeval]
  have hf : (m.factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  apply mul_left_cancel₀ hf
  calc (m.factorial : ℤ) * ((descPochhammer ℤ (k - 1)).eval a * Ring.choose (a - ((k - 1 : ℕ) : ℤ)) m)
      = (descPochhammer ℤ (k - 1)).eval a * ((m.factorial : ℤ) * Ring.choose (a - ((k - 1 : ℕ) : ℤ)) m) := by ring
    _ = (descPochhammer ℤ (k - 1 + m)).eval a := by
        rw [OMA.S2303.fact_choose, OMA.S2303.mulEval]
    _ = (descPochhammer ℤ (m + (k - 1))).eval a := by rw [add_comm]
    _ = (descPochhammer ℤ m).eval a * (descPochhammer ℤ (k - 1)).eval (a - m) :=
        (OMA.S2303.mulEval m (k - 1) a).symm
    _ = (m.factorial : ℤ) * ((descPochhammer ℤ (k - 1)).eval (a - (m : ℤ)) * Ring.choose a m) := by
        rw [← OMA.S2303.fact_choose]; ring
