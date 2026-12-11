import OMAReductions.R_OeisA117545_conjecture_R1_H2_R2
import Mathlib

open Polynomial

namespace A117545H1

/-- Divisor product identity for the normalized values. -/
theorem prod_div (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 0 < k) :
    ∏ d ∈ k.divisors, (|(cyclotomic d ℝ).eval (n : ℝ)| / (n : ℝ) ^ d.totient) =
      ((n : ℝ) ^ k - 1) / (n : ℝ) ^ k := by
  rw [Finset.prod_div_distrib, ← Finset.abs_prod, ← eval_prod,
    prod_cyclotomic_eq_X_pow_sub_one hk, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  rw [abs_of_nonneg (by linarith)]

theorem cyc_ne_zero (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (hd : 0 < d) :
    (cyclotomic d ℝ).eval (n : ℝ) ≠ 0 := by
  have h := congrArg (eval (n : ℝ)) (prod_cyclotomic_eq_X_pow_sub_one hd ℝ)
  rw [eval_prod] at h
  have hne : eval (n : ℝ) (X ^ d - 1 : ℝ[X]) ≠ 0 := by
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (2 : ℝ) ^ d ≤ (n : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) this d
    have : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    linarith
  rw [← h] at hne
  exact (Finset.prod_ne_zero_iff.mp hne) d (Nat.mem_divisors_self d hd.ne')

theorem moeb (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 0 < k) :
    ∏ x ∈ k.divisorsAntidiagonal, (((n : ℝ) ^ x.2 - 1) / (n : ℝ) ^ x.2) ^ (ArithmeticFunction.moebius x.1) =
      |(cyclotomic k ℝ).eval (n : ℝ)| / (n : ℝ) ^ k.totient := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have key := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := fun d => |(cyclotomic d ℝ).eval (n : ℝ)| / (n : ℝ) ^ d.totient)
    (g := fun k => ((n : ℝ) ^ k - 1) / (n : ℝ) ^ k) ?_ ?_).mp (fun k hk => prod_div n hn k hk)
  · exact key k hk
  · intro d hd
    exact div_ne_zero (abs_ne_zero.mpr (cyc_ne_zero n hn d hd)) (pow_ne_zero _ hnpos.ne')
  · intro d hd
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (2 : ℝ) ^ 1 ≤ (n : ℝ) ^ d :=
      le_trans (pow_le_pow_left₀ (by norm_num) this 1) (pow_le_pow_right₀ (by linarith) hd)
    exact div_ne_zero (by linarith) (pow_ne_zero _ hnpos.ne')

theorem prod_one_sub_ge (s : Finset ℕ) (y : ℕ → ℝ) (h0 : ∀ b ∈ s, 0 ≤ y b)
    (h1 : ∀ b ∈ s, y b ≤ 1) :
    1 - ∑ b ∈ s, y b ≤ ∏ b ∈ s, (1 - y b) ∧ ∏ b ∈ s, (1 - y b) ≤ 1 ∧
      0 ≤ ∏ b ∈ s, (1 - y b) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih := ih (fun b hb => h0 b (Finset.mem_insert_of_mem hb))
      (fun b hb => h1 b (Finset.mem_insert_of_mem hb))
    obtain ⟨l, u, p⟩ := ih
    have ya0 := h0 a (Finset.mem_insert_self a s)
    have ya1 := h1 a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · exact mul_nonneg (by linarith) p

theorem div_prod_ge (n : ℕ) (hn : 5 ≤ n) (k : ℕ) :
    (3 : ℝ) / 4 ≤ ∏ b ∈ k.divisors, (1 - (1 / (n : ℝ)) ^ b) ∧
      ∏ b ∈ k.divisors, (1 - (1 / (n : ℝ)) ^ b) ≤ 1 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := 1 / (n : ℝ) with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ 1 / 5 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) hn'
  have xl : x < 1 := by linarith
  obtain ⟨l, u, -⟩ := prod_one_sub_ge k.divisors (fun b => x ^ b)
    (fun b _ => pow_nonneg x0 b) (fun b _ => pow_le_one₀ x0 xl.le)
  refine ⟨?_, u⟩
  have hsub : k.divisors ⊆ Finset.Ico 1 (k + 1) := by
    intro b hb
    have := Nat.mem_divisors.mp hb
    have hb0 := Nat.pos_of_mem_divisors hb
    have := Nat.divisor_le hb
    simp only [Finset.mem_Ico]; omega
  have hs1 : ∑ b ∈ k.divisors, x ^ b ≤ ∑ b ∈ Finset.Ico 1 (k + 1), x ^ b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => pow_nonneg x0 b)
  have hs2 : ∑ b ∈ Finset.Ico 1 (k + 1), x ^ b ≤ x ^ 1 / (1 - x) :=
    geom_sum_Ico_le_of_lt_one x0 xl
  have hs3 : x ^ 1 / (1 - x) ≤ 1 / 4 := by
    rw [pow_one, div_le_iff₀ (by linarith)]; linarith
  linarith

theorem bounds (n : ℕ) (hn : 5 ≤ n) (k : ℕ) (hk : 0 < k) :
    (3 : ℝ) / 4 ≤ |(cyclotomic k ℝ).eval (n : ℝ)| / (n : ℝ) ^ k.totient ∧
      |(cyclotomic k ℝ).eval (n : ℝ)| / (n : ℝ) ^ k.totient ≤ 4 / 3 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  rw [← moeb n (by omega) k hk]
  set g : ℕ → ℝ := fun b => 1 - (1 / (n : ℝ)) ^ b with hg
  have hgeq : ∀ b, ((n : ℝ) ^ b - 1) / (n : ℝ) ^ b = g b := by
    intro b
    rw [hg]; simp only
    rw [sub_div, div_self (pow_ne_zero _ hnpos.ne'), one_div_pow, one_div]
  simp_rw [hgeq]
  obtain ⟨P1, P2⟩ := div_prod_ge n hn k
  have hgpos : ∀ b, 0 < b → 0 < g b ∧ g b ≤ 1 := by
    intro b hb
    have x0 : 0 ≤ 1 / (n : ℝ) := by positivity
    have x1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one hnpos]; linarith
    refine ⟨?_, ?_⟩
    · rw [hg]; simp only; linarith [pow_lt_one₀ x0 x1 hb.ne']
    · rw [hg]; simp only; linarith [pow_nonneg x0 b]
  have hP : ∏ x ∈ k.divisorsAntidiagonal, g x.2 = ∏ b ∈ k.divisors, g b := by
    rw [Nat.prod_divisorsAntidiagonal' (fun _ b => g b)]
  have hPinv : ∏ x ∈ k.divisorsAntidiagonal, (g x.2)⁻¹ = (∏ b ∈ k.divisors, g b)⁻¹ := by
    rw [Finset.prod_inv_distrib, hP]
  have hterm : ∀ x ∈ k.divisorsAntidiagonal,
      0 ≤ g x.2 ∧ g x.2 ≤ g x.2 ^ (ArithmeticFunction.moebius x.1) ∧
        g x.2 ^ (ArithmeticFunction.moebius x.1) ≤ (g x.2)⁻¹ := by
    intro x hx
    have hx2 : 0 < x.2 := by
      have := Nat.mem_divisorsAntidiagonal.mp hx
      rcases Nat.eq_zero_or_pos x.2 with h | h
      · rw [h, mul_zero] at this; omega
      · exact h
    obtain ⟨a, b⟩ := hgpos x.2 hx2
    have hm := ArithmeticFunction.abs_moebius_le_one (n := x.1)
    have hcases : ArithmeticFunction.moebius x.1 = -1 ∨ ArithmeticFunction.moebius x.1 = 0 ∨
        ArithmeticFunction.moebius x.1 = 1 := by
      rw [abs_le] at hm; omega
    have hinv : 1 ≤ (g x.2)⁻¹ := one_le_inv₀ a |>.mpr b
    refine ⟨a.le, ?_, ?_⟩ <;> rcases hcases with h | h | h <;> rw [h] <;> simp <;>
      linarith
  refine ⟨?_, ?_⟩
  · calc (3 : ℝ) / 4 ≤ ∏ b ∈ k.divisors, g b := P1
      _ = ∏ x ∈ k.divisorsAntidiagonal, g x.2 := hP.symm
      _ ≤ _ := Finset.prod_le_prod (fun x hx => (hterm x hx).1) (fun x hx => (hterm x hx).2.1)
  · calc _ ≤ ∏ x ∈ k.divisorsAntidiagonal, (g x.2)⁻¹ :=
          Finset.prod_le_prod (fun x hx => le_trans (hterm x hx).1 (hterm x hx).2.1)
            (fun x hx => (hterm x hx).2.2)
      _ = (∏ b ∈ k.divisors, g b)⁻¹ := hPinv
      _ ≤ 4 / 3 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith

theorem final : ∀ n k : ℕ, 5 ≤ n → 0 < k →
    3 * n ^ k.totient ≤ 4 * ((cyclotomic k ℤ).eval (n : ℤ)).natAbs ∧
    3 * ((cyclotomic k ℤ).eval (n : ℤ)).natAbs ≤ 4 * n ^ k.totient := by
  intro n k hn hk
  obtain ⟨l, u⟩ := bounds n hn k hk
  have hcast : (((cyclotomic k ℤ).eval (n : ℤ)).natAbs : ℝ) = |(cyclotomic k ℝ).eval (n : ℝ)| := by
    rw [Nat.cast_natAbs]
    have h := cyclotomic.eval_apply (n : ℤ) k (Int.castRingHom ℝ)
    simp only [eq_intCast, Int.cast_natCast] at h
    rw [h, Int.cast_abs]
  have hnpos : (0 : ℝ) < (n : ℝ) ^ k.totient := pow_pos (by exact_mod_cast (by omega : 0 < n)) _
  rw [le_div_iff₀ hnpos] at l
  rw [div_le_iff₀ hnpos] at u
  constructor
  · have : (3 * n ^ k.totient : ℝ) ≤ 4 * (((cyclotomic k ℤ).eval (n : ℤ)).natAbs : ℝ) := by
      rw [hcast]; linarith
    exact_mod_cast this
  · have : 3 * (((cyclotomic k ℤ).eval (n : ℤ)).natAbs : ℝ) ≤ (4 * n ^ k.totient : ℝ) := by
      rw [hcast]; linarith
    exact_mod_cast this

end A117545H1

theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1_H2_R2.H1 := A117545H1.final
