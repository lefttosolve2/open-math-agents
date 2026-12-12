import OMAStatements.S_three_consecutive_integral_fibonacci_means

/-!
# A prime-square obstruction for odd indices

For an odd index m, every large prime dividing m need only be tested
to the FIRST power against the numerator. For the other powers, use
F(p-1) and F(p+1), independently of m. Thus a repeated prime p > 5
requires p² to divide one of these two Fibonacci numbers.

H1 is the ordinary prime congruence. H2 transfers all higher powers
between the numerator and any suitable Fibonacci number. H3 asks for
a triple using these separate tests. No assumption on exceptional
primes is made.
-/

namespace OMA.R_three_consecutive_integral_fibonacci_means_R3

open Nat Finset OMA.S_three_consecutive_integral_fibonacci_means

def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
    p ∣ fib (p-1) ∨ p ∣ fib (p+1)

def H2 : Prop := ∀ m p t e : ℕ, Odd m → p.Prime → 5 < p → p ∣ m →
    ¬ p ∣ t → p ∣ fib t →
    (p^(e+1) ∣ ∑ i ∈ Icc 1 m, fib i ↔
      p ∣ ∑ i ∈ Icc 1 m, fib i ∧ p^(e+1) ∣ fib t)

def H3 : Prop := ∃ n : ℕ, 0 < n ∧ ∀ i : Fin 3, let m := n+i.val
    ∀ p e : ℕ, p.Prime → p^(e+1) ∣ m →
      if Odd m ∧ 5 < p then
        (p ∣ ∑ j ∈ Icc 1 m, fib j) ∧ (p^(e+1) ∣ fib (p-1) ∨ p^(e+1) ∣ fib (p+1))
      else p^(e+1) ∣ ∑ j ∈ Icc 1 m, fib j

lemma single (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 0 < m) :
    HasIntegralFibonacciMean m ↔ ∀ p e : ℕ, p.Prime → p^(e+1) ∣ m →
      if Odd m ∧ 5 < p then
        (p ∣ ∑ j ∈ Icc 1 m, fib j) ∧ (p^(e+1) ∣ fib (p-1) ∨ p^(e+1) ∣ fib (p+1))
      else p^(e+1) ∣ ∑ j ∈ Icc 1 m, fib j := by
  have left (p : ℕ) (hp : 5 < p) : ¬ p ∣ p-1 :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have right (p : ℕ) (hp : 5 < p) : ¬ p ∣ p+1 := by
    rw [Nat.dvd_add_right (dvd_refl p)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  constructor
  · intro h p e hp hd
    have v := hd.trans h.2
    split
    · next ho =>
      have step (t : ℕ) := h₂ m p t e ho.1 hp ho.2 ((dvd_pow_self p (by omega : e+1 ≠ 0)).trans hd)
      rcases h₁ p hp ho.2 with a|a
      · obtain ⟨b,c⟩ := (step _ (left p ho.2) a).mp v
        exact ⟨b,Or.inl c⟩
      · obtain ⟨b,c⟩ := (step _ (right p ho.2) a).mp v
        exact ⟨b,Or.inr c⟩
    · exact v
  intro h
  refine ⟨hm,(Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_⟩
  rintro p (_|e) hp hd
  · simp
  have a := h p e hp hd
  split at a
  · next ho =>
    have d : p ∣ p^(e+1) := dvd_pow_self p (by omega)
    rcases a with ⟨b,c|c⟩
    · exact (h₂ m p (p-1) e ho.1 hp ho.2 (d.trans hd) (left p ho.2) (d.trans c)).mpr ⟨b,c⟩
    · exact (h₂ m p (p+1) e ho.1 hp ho.2 (d.trans hd) (right p ho.2) (d.trans c)).mpr ⟨b,c⟩
  · exact a

theorem criterion (primeCase : H1) (transfer : H2) :
    (type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main) ↔ H3 := by
  constructor
  · rintro ⟨n,hn,h0,h1,h2⟩
    refine ⟨n,hn,fun i => (single primeCase transfer (n+i.val) (by omega)).mp ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro ⟨n,hn,h⟩
    exact ⟨n,hn,(single primeCase transfer n hn).mpr (h 0),
      (single primeCase transfer (n+1) (by omega)).mpr (h 1),
      (single primeCase transfer (n+2) (by omega)).mpr (h 2)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_three_consecutive_integral_fibonacci_means.main := by
  intro a b h
  exact (criterion a b).mpr h

end OMA.R_three_consecutive_integral_fibonacci_means_R3
