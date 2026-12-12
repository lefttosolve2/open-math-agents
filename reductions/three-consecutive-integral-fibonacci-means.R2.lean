import OMAStatements.S_three_consecutive_integral_fibonacci_means

/-!
# Prime-power tests with shorter Fibonacci indices

The multiple p*t can be replaced by t, even for congruences modulo
p^(e+1) as long as p^e divides t. Depending on the Frobenius action,
the new quantity is either F(t+2) or F(t+1)-2F(t). The latter equals
-F(t-2) when t ≥ 2, but is also useful as written for t = 1.

At 5 there is no Fibonacci calculation left: the entire 5-part of
a multiple m of 5 divides F(m+2)-1 exactly when 4 divides m.
H3 asks for three consecutive indices passing all these local tests.
-/

namespace OMA.R_three_consecutive_integral_fibonacci_means_R2

open Nat Finset OMA.S_three_consecutive_integral_fibonacci_means

def H1 : Prop :=
  ∀ p t e : ℕ, p.Prime → p ≠ 5 → p^e ∣ t →
    (p:ℤ)^(e+1) ∣ (fib (p*t+2):ℤ) -
      (if p ≠ 2 ∧ (5:ℕ)^(p/2)%p = 1 then (fib (t+2):ℤ)
       else (fib (t+1):ℤ) - 2 * fib t)

def H2 : Prop :=
  ∀ m e : ℕ, 5^(e+1) ∣ m →
    ((5:ℤ)^(e+1) ∣ (fib (m+2):ℤ) - 1 ↔ 4 ∣ m)

def H3 : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ i : Fin 3, let m := n+i.val
    (5 ∣ m → 4 ∣ m) ∧ ∀ p e : ℕ, p.Prime → p ≠ 5 → p^(e+1) ∣ m →
      let t := m/p
      (p:ℤ)^(e+1) ∣ (if p ≠ 2 ∧ (5:ℕ)^(p/2)%p = 1 then (fib (t+2):ℤ)
       else (fib (t+1):ℤ) - 2 * fib t) - 1

lemma sum_plus (m : ℕ) : (∑ j ∈ Icc 1 m, fib j) + 1 = fib (m+2) := by
  have h : range (m+1) = insert 0 (Icc 1 m) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [fib_succ_eq_succ_sum (m+1), h, sum_insert (by simp), fib_zero, zero_add]

private theorem single (step : H1) (five : H2) (m : ℕ) (hm : 0 < m) :
    HasIntegralFibonacciMean m ↔
      (5 ∣ m → 4 ∣ m) ∧ ∀ p e : ℕ, p.Prime → p ≠ 5 → p^(e+1) ∣ m →
        let t := m/p
        (p:ℤ)^(e+1) ∣ (if p ≠ 2 ∧ (5:ℕ)^(p/2)%p = 1 then (fib (t+2):ℤ)
         else (fib (t+1):ℤ) - 2 * fib t) - 1 := by
  let S := ∑ j ∈ Icc 1 m, fib j
  have eq : (S:ℤ) = (fib (m+2):ℤ) - 1 := by rw [← sum_plus, Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have localTest (p e : ℕ) (hp : p.Prime) (hne : p ≠ 5) (hd : p^(e+1) ∣ m) :
      p^(e+1) ∣ S ↔ (p:ℤ)^(e+1) ∣ (if p ≠ 2 ∧ (5:ℕ)^(p/2)%p = 1 then (fib (m/p+2):ℤ)
        else (fib (m/p+1):ℤ) - 2 * fib (m/p)) - 1 := by
    have hpm : p ∣ m := (dvd_pow_self p (by omega : e+1 ≠ 0)).trans hd
    have hpt : p^e ∣ m/p := by
      apply (mul_dvd_mul_iff_left hp.ne_zero).mp
      rwa [Nat.mul_div_cancel' hpm, ← _root_.pow_succ']
    have r := step p (m/p) e hp hne hpt
    rw [Nat.mul_div_cancel' hpm] at r
    rw [← Int.natCast_dvd_natCast,Nat.cast_pow,eq]
    exact (dvd_iff_dvd_of_dvd_sub (by rw [sub_sub_sub_cancel_right];exact r))
  constructor
  · intro h
    have hS : m ∣ S := h.2
    refine ⟨fun h5 => ?_,fun p e hp hne hd => (localTest p e hp hne hd).mp (hd.trans hS)⟩
    apply (five m 0 (by simpa using h5)).mp
    rw [← eq]
    exact_mod_cast (show 5^(0+1) ∣ S by simpa using h5.trans hS)
  · rintro ⟨h5,h⟩
    refine ⟨hm,(Nat.dvd_iff_prime_pow_dvd_dvd S m).mpr ?_⟩
    rintro p (_|e) hp hd
    · simp
    by_cases hf : p = 5
    · subst p
      rw [← Int.natCast_dvd_natCast,Nat.cast_pow,eq]
      apply (five m e hd).mpr
      exact h5 ((dvd_pow_self 5 (by omega : e+1 ≠ 0)).trans hd)
    exact (localTest p e hp hf hd).mpr (h p e hp hf hd)

theorem criterion (step : H1) (five : H2) :
    (type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main) ↔ H3 := by
  constructor
  · rintro ⟨n,hn,h0,h1,h2⟩
    refine ⟨n,hn,fun i => (single step five (n+i.val) (by omega)).mp ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,(single step five n hn).mpr (h 0),
      (single step five (n+1) (by omega)).mpr (h 1),
      (single step five (n+2) (by omega)).mpr (h 2)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main := by
  intro a b h
  exact (criterion a b).mpr h

end OMA.R_three_consecutive_integral_fibonacci_means_R2
