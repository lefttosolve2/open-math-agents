import OMAReductions.R_oeis_a145300_R1

/-!
# The factor-pair criterion for A145300

Vladimir Shevelev's description at https://oeis.org/A145300 uses the strict
square-root gap. For two odd primes, the square in the ceiling test exists
exactly when the ceiling is the arithmetic mean of those primes.
-/

namespace ShevelevFactorPair

/-- The two possible sums of a factor pair of a semiprime, including a prime square. -/
private lemma sums {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (huv : u * v = p * q) :
    u + v = p + q ∨ u + v = 1 + p * q := by
  have left {i j : ℕ} (h : i * j = p * q) (hi : p ∣ i) :
      i + j = p + q ∨ i + j = 1 + p * q := by
    obtain ⟨t, rfl⟩ := hi
    have ht : t * j = q := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [Nat.mul_assoc] using h)
    rcases (Nat.dvd_prime hq).mp ⟨j, ht.symm⟩ with h1 | hq'
    · subst t
      simp_all
    · subst t
      have hj : j = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using ht)
      simp [hj, Nat.add_comm]
  rcases hp.dvd_mul.mp (show p ∣ u * v by rw [huv]; exact dvd_mul_right _ _) with h | h
  · exact left huv h
  · simpa only [Nat.add_comm v u] using left (show v*u=p*q by rwa [Nat.mul_comm v u]) h

end ShevelevFactorPair

theorem OMA.solution : OMA.R_oeis_a145300_R1.H1 := by
  intro p q hp h3 hq hpq
  obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨v, hv⟩ := hq.odd_of_ne_two (by omega)
  let M := u + v + 1
  let d := v - u
  have hdiff : d + u = v := Nat.sub_add_cancel (by omega)
  have hmid : p + q = 2 * M := by dsimp [M]; omega
  have hsq : M ^ 2 = q * p + d * d := by
    dsimp [M]
    rw [hu, hv, ← hdiff]
    ring
  let x : ℝ := Real.sqrt ((q * p : ℕ) : ℝ)
  let m := ⌈x⌉₊
  have xpos : 0 ≤ x := Real.sqrt_nonneg _
  have x2 : x ^ 2 = (q * p : ℕ) := Real.sq_sqrt (by positivity)
  have xm : x ≤ m := Nat.le_ceil _
  have mM : m ≤ M := Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, by
    exact_mod_cast (show q * p ≤ M ^ 2 by omega)⟩)
  have no_trivial : 2 * m < 1 + p * q := by
    have h := Nat.mul_le_mul_right q (show 2 ≤ p by omega)
    omega
  have test : IsSquare (m ^ 2 - q * p) ↔ m = M := by
    constructor
    · rintro ⟨r, hr⟩
      have le_sq : q * p ≤ m ^ 2 := by
        exact_mod_cast (show ((q * p : ℕ) : ℝ) ≤ (m : ℝ)^2 by
          rw [← x2]; exact pow_le_pow_left₀ xpos xm _)
      have hsum := Nat.sub_add_cancel le_sq
      have hr' : r * r + q * p = m ^ 2 := by omega
      have hle : r ≤ m := by
        by_contra! h
        nlinarith only [hr', Nat.mul_self_lt_mul_self h, Nat.zero_le (q*p)]
      have hsub := Nat.sub_add_cancel hle
      have hprod : (m - r) * (m + r) = p * q := by
        nlinarith only [congrArg (fun a : ℕ => a * (m+r)) hsub, hr']
      rcases ShevelevFactorPair.sums hp hq hprod with h | h <;> omega
    · intro hm
      rw [hm]
      exact ⟨d, by omega⟩
  have gap : (Real.sqrt q - Real.sqrt p < Real.sqrt 2) ↔ (M : ℝ) < x + 1 := by
    have hmid' : (p : ℝ) + q = 2 * M := by exact_mod_cast hmid
    have hx : x = Real.sqrt q * Real.sqrt p := by
      dsimp [x]; rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
    rw [← sq_lt_sq₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hpq)))
      (Real.sqrt_nonneg _)]
    have hs := Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ))
    constructor <;> intro h <;>
      nlinarith only [h, hmid', hx, hs, Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ)),
        Real.sq_sqrt (by positivity : 0 ≤ (q : ℝ))]
  change IsSquare (m ^ 2 - q * p) ↔ _
  rw [test, gap]
  constructor
  · intro h
    simpa only [← h] using Nat.ceil_lt_add_one xpos
  · intro h
    have near : (M : ℝ) < (m : ℝ) + 1 := by linarith
    have : M < m + 1 := by exact_mod_cast near
    omega
