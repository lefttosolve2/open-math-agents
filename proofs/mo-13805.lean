import OMAStatements.S_mo_13805

-- Problem: What does the incidence algebra of the lattices in C tell us about modular forms?
-- (MathOverflow 13805)
-- Credit: @yhay81
-- Write m = g a, n = g b with g = gcd(m, n). Then P(c) = T(c a) T(c b) equals
-- ∑_{e ∣ c} Q(e) with Q(e) = T(e^2 a b) (the hypothesis, as gcd(c a, c b) = c), and Möbius
-- inversion (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq) gives Q(g) = ∑ μ(d) P(g/d).

namespace OMA.P13805

theorem sol :
    ∀ (R : Type) [CommRing R] (T : ℕ → R),
      (∀ m n : ℕ, 0 < m → 0 < n →
        T m * T n = ∑ d ∈ (Nat.gcd m n).divisors, T (m * n / d ^ 2)) →
      ∀ m n : ℕ, 0 < m → 0 < n →
        T (m * n) = ∑ d ∈ (Nat.gcd m n).divisors,
          (ArithmeticFunction.moebius d : R) * (T (m / d) * T (n / d)) := by
  intro R _ T hT m n hm hn
  set g := Nat.gcd m n with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  obtain ⟨a, ha⟩ : g ∣ m := Nat.gcd_dvd_left m n
  obtain ⟨b, hb⟩ : g ∣ n := Nat.gcd_dvd_right m n
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at ha; omega
    · exact h
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hb; omega
    · exact h
  have hab : Nat.gcd a b = 1 := by
    have h1 : Nat.gcd (g * a) (g * b) = g * Nat.gcd a b := Nat.gcd_mul_left g a b
    rw [← ha, ← hb, ← hg] at h1
    have : g * 1 = g * Nat.gcd a b := by rw [mul_one]; exact h1
    exact (Nat.eq_of_mul_eq_mul_left hgpos this).symm
  let P : ℕ → R := fun c => T (c * a) * T (c * b)
  let Q : ℕ → R := fun e => T (e ^ 2 * (a * b))
  have hPQ : ∀ c > 0, ∑ i ∈ c.divisors, Q i = P c := by
    intro c hc
    simp only [P, Q]
    rw [hT (c * a) (c * b) (Nat.mul_pos hc hapos) (Nat.mul_pos hc hbpos),
      Nat.gcd_mul_left, hab, mul_one, ← Nat.sum_div_divisors c]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors he
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    congr 1
    rw [hk, Nat.mul_div_cancel_left k hepos]
    have : e * k * a * (e * k * b) = e ^ 2 * (k ^ 2 * (a * b)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by positivity)]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.1 hPQ) g hgpos
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (ArithmeticFunction.moebius x : R) * P y)] at hinv
  have hmn : m * n = g ^ 2 * (a * b) := by rw [ha, hb]; ring
  rw [hmn]
  show Q g = _
  rw [← hinv]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  simp only [P]
  have e1 : m / d = g / d * a := by
    rw [ha, hk, Nat.mul_div_cancel_left k hdpos, mul_assoc, Nat.mul_div_cancel_left _ hdpos]
  have e2 : n / d = g / d * b := by
    rw [hb, hk, Nat.mul_div_cancel_left k hdpos, mul_assoc, Nat.mul_div_cancel_left _ hdpos]
  rw [e1, e2]

end OMA.P13805

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := OMA.P13805.sol
