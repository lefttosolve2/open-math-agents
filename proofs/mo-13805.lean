import OMAStatements.S_mo_13805
import Mathlib

lemma OMA.aux13805 (R : Type) [CommRing R] (T : ℕ → R)
    (hT : ∀ m n : ℕ, 0 < m → 0 < n →
        T m * T n = ∑ d ∈ (Nat.gcd m n).divisors, T (m * n / d ^ 2))
    (g m' n' : ℕ) (hg : 0 < g) (hm' : 0 < m') (hn' : 0 < n') (hco : Nat.gcd m' n' = 1) :
    T (m' * g * (n' * g)) = ∑ d ∈ g.divisors,
      (ArithmeticFunction.moebius d : R) * (T (m' * g / d) * T (n' * g / d)) := by
  have step1 : ∀ j > 0, ∑ i ∈ j.divisors, (fun i => T (m' * n' * i ^ 2)) i
      = (fun j => T (m' * j) * T (n' * j)) j := by
    intro j hj
    show ∑ i ∈ j.divisors, T (m' * n' * i ^ 2) = T (m' * j) * T (n' * j)
    rw [hT (m' * j) (n' * j) (Nat.mul_pos hm' hj) (Nat.mul_pos hn' hj), Nat.gcd_mul_right, hco,
      one_mul, ← Nat.sum_div_divisors j (fun i => T (m' * n' * i ^ 2))]
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mem_divisors he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    have e1 : e * c / e = c := Nat.mul_div_cancel_left c he0
    have e2 : m' * (e * c) * (n' * (e * c)) = (m' * n' * c ^ 2) * e ^ 2 := by ring
    show T (m' * n' * (e * c / e) ^ 2) = T (m' * (e * c) * (n' * (e * c)) / e ^ 2)
    rw [e1, e2, Nat.mul_div_cancel _ (pow_pos he0 2)]
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => T (m' * n' * i ^ 2)) (g := fun j => T (m' * j) * T (n' * j))).mp step1 g hg
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun a b => (ArithmeticFunction.moebius a : R) * (T (m' * b) * T (n' * b)))] at key
  have e3 : m' * g * (n' * g) = m' * n' * g ^ 2 := by ring
  rw [e3, ← key]
  apply Finset.sum_congr rfl
  intro d hd
  have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
  rw [Nat.mul_div_assoc m' hdg, Nat.mul_div_assoc n' hdg]

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T hT m n hm hn
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have h1 : m / Nat.gcd m n * Nat.gcd m n = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have h2 : n / Nat.gcd m n * Nat.gcd m n = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hm' : 0 < m / Nat.gcd m n := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hg
  have hn' : 0 < n / Nat.gcd m n := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hg
  have hco : Nat.gcd (m / Nat.gcd m n) (n / Nat.gcd m n) = 1 := Nat.coprime_div_gcd_div_gcd hg
  have := OMA.aux13805 R T hT (Nat.gcd m n) _ _ hg hm' hn' hco
  rw [h1, h2] at this
  exact this
