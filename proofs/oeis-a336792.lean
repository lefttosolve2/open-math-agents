import OMAStatements.S_oeis_a336792
import Mathlib

/-!
Proof that x^2 - p*y^2 = -2 is solvable for every prime p = 3 (mod 8) (OEIS A336792).

Take the solution (x, y) of the Pell equation x^2 - p*y^2 = 1 with y > 0 minimal and x > 0.
Then (x-1)(x+1) = p*y^2.
* x even: x-1 and x+1 are coprime, so one is a square and the other p times a square.
  x+1 = p*b^2, x-1 = a^2 gives a^2 - p*b^2 = -2. The other order gives a^2 = 2 (mod p),
  impossible since 2 is not a square modulo p.
* x odd: write x = 2m+1, y = 2c, so m(m+1) = p*c^2 with m, m+1 coprime.
  m+1 = p*b^2, m = a^2 gives a^2 = -1 (mod p), impossible since p = 3 (mod 4).
  m = p*b^2, m+1 = a^2 gives a smaller Pell solution (a, b) with 0 < b < y, contradiction.
-/

namespace OMA.A336792Proof

/-- Two positive coprime integers whose product is a square are both squares. -/
theorem split {u v w : ℤ} (hu : 0 < u) (hv : 0 < v) (hc : IsCoprime u v) (h : u * v = w ^ 2) :
    ∃ a b : ℤ, u = a ^ 2 ∧ v = b ^ 2 := by
  obtain ⟨a, ha⟩ := Int.sq_of_isCoprime hc h
  obtain ⟨b, hb⟩ := Int.sq_of_isCoprime hc.symm (by rw [mul_comm]; exact h)
  refine ⟨a, b, ?_, ?_⟩
  · rcases ha with ha | ha
    · exact ha
    · nlinarith [sq_nonneg a]
  · rcases hb with hb | hb
    · exact hb
    · nlinarith [sq_nonneg b]

/-- An integer equation a^2 - p*b^2 = r gives a square root of r modulo p. -/
theorem isSquare_mod {p : ℕ} {a b r : ℤ} (h : a ^ 2 - (p : ℤ) * b ^ 2 = r) :
    IsSquare ((r : ℤ) : ZMod p) := by
  have := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at this
  rw [ZMod.natCast_self, zero_mul, sub_zero] at this
  exact ⟨(a : ZMod p), by rw [← this]; ring⟩

theorem main' (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 3) :
    ∃ x y : ℤ, 0 < y ∧ x ^ 2 - (p : ℤ) * y ^ 2 = -2 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have no2 : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have no1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  -- the set of positive y with a Pell solution
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x : ℤ, x ^ 2 - (p : ℤ) * (n : ℤ) ^ 2 = 1 := by
    obtain ⟨x, y, h, hy⟩ := Pell.exists_of_not_isSquare hp0 hpi.not_isSquare
    refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, x, ?_⟩
    rw [Int.natCast_natAbs, sq_abs]; exact h
  classical
  obtain ⟨hpos, x0, hx0⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  set n := Nat.find hex
  set y : ℤ := (n : ℤ) with hy
  have hy0 : 0 < y := by rw [hy]; exact_mod_cast hpos
  set x : ℤ := |x0|
  have hx : x ^ 2 - (p : ℤ) * y ^ 2 = 1 := by rw [sq_abs]; exact hx0
  have hxn : 0 ≤ x := abs_nonneg _
  have hx2 : 2 ≤ x := by nlinarith
  have key : (x - 1) * (x + 1) = (p : ℤ) * y ^ 2 := by linarith [hx]
  rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨m, hm⟩
  · -- x = 2k even
    have hcop : IsCoprime (x - 1) (x + 1) := ⟨k, 1 - k, by rw [hk]; ring⟩
    rcases hpi.dvd_or_dvd ⟨y ^ 2, key⟩ with ⟨u, hu⟩ | ⟨u, hu⟩
    · -- x - 1 = p*u: gives a^2 - p*b^2 = 2
      have hu0 : 0 < u := by nlinarith
      have e : (x + 1) * u = y ^ 2 := by
        have : (p : ℤ) * ((x + 1) * u) = (p : ℤ) * y ^ 2 := by rw [← key, hu]; ring
        exact mul_left_cancel₀ hp0.ne' this
      have hc : IsCoprime (x + 1) u := by
        have : IsCoprime (x + 1) ((p : ℤ) * u) := by rw [← hu]; exact hcop.symm
        exact this.of_mul_right_right
      obtain ⟨a, b, ha, hb⟩ := split (by linarith) hu0 hc e
      exfalso; apply no2
      have := isSquare_mod (p := p) (a := a) (b := b) (r := 2) (by rw [← ha, ← hb]; linarith)
      simpa using this
    · -- x + 1 = p*u: the solution
      have hu0 : 0 < u := by nlinarith
      have e : (x - 1) * u = y ^ 2 := by
        have : (p : ℤ) * ((x - 1) * u) = (p : ℤ) * y ^ 2 := by rw [← key, hu]; ring
        exact mul_left_cancel₀ hp0.ne' this
      have hc : IsCoprime (x - 1) u := by
        have : IsCoprime (x - 1) ((p : ℤ) * u) := by rw [← hu]; exact hcop
        exact this.of_mul_right_right
      obtain ⟨a, b, ha, hb⟩ := split (by linarith) hu0 hc e
      refine ⟨a, |b|, ?_, ?_⟩
      · rcases (abs_nonneg b).lt_or_eq with h | h
        · exact h
        · exfalso; have : b = 0 := abs_eq_zero.mp h.symm; subst this; simp at hb; omega
      · rw [sq_abs, ← ha, ← hb]; linarith
  · -- x = 2m+1 odd
    obtain ⟨c, hc⟩ : Even y := by
      have : Even ((p : ℤ) * y ^ 2) := by rw [← key, hm]; exact ⟨2 * m * (m + 1), by ring⟩
      rcases (Int.even_mul.mp this) with h | h
      · exfalso
        have : (p : ℤ) % 2 = 1 := by omega
        rw [Int.even_iff] at h; omega
      · exact (Int.even_pow.mp h).1
    have hc0 : 0 < c := by omega
    have key2 : m * (m + 1) = (p : ℤ) * c ^ 2 := by
      have : 4 * (m * (m + 1)) = 4 * ((p : ℤ) * c ^ 2) := by rw [hm, hc] at key; linarith
      linarith
    have hm0 : 0 < m := by nlinarith
    have hcop : IsCoprime m (m + 1) := ⟨-1, 1, by ring⟩
    rcases hpi.dvd_or_dvd ⟨c ^ 2, key2⟩ with ⟨u, hu⟩ | ⟨u, hu⟩
    · -- m = p*u: smaller Pell solution
      have hu0 : 0 < u := by nlinarith
      have e : (m + 1) * u = c ^ 2 := by
        have : (p : ℤ) * ((m + 1) * u) = (p : ℤ) * c ^ 2 := by rw [← key2, hu]; ring
        exact mul_left_cancel₀ hp0.ne' this
      have hcc : IsCoprime (m + 1) u := by
        have : IsCoprime (m + 1) ((p : ℤ) * u) := by rw [← hu]; exact hcop.symm
        exact this.of_mul_right_right
      obtain ⟨a, b, ha, hb⟩ := split (by linarith) hu0 hcc e
      exfalso
      have hb1 : 0 < b ^ 2 := by rw [← hb]; exact hu0
      have hbc : b ^ 2 ≤ c ^ 2 := by
        rw [← e, hb]; nlinarith [sq_nonneg a, sq_nonneg b]
      have hbn : b.natAbs < n := by
        have h1 : |b| ≤ |c| := sq_le_sq.mp hbc
        have h2 : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
        have : (b.natAbs : ℤ) < (n : ℤ) := by rw [h2, ← hy]; rw [abs_of_pos hc0] at h1; omega
        exact_mod_cast this
      apply hmin _ hbn
      refine ⟨Int.natAbs_pos.mpr (by rintro rfl; simp at hb1), a, ?_⟩
      rw [Int.natCast_natAbs, sq_abs, ← ha, ← hb]; linarith
    · -- m + 1 = p*u: gives -1 a square mod p
      have hu0 : 0 < u := by nlinarith
      have e : m * u = c ^ 2 := by
        have : (p : ℤ) * (m * u) = (p : ℤ) * c ^ 2 := by rw [← key2, hu]; ring
        exact mul_left_cancel₀ hp0.ne' this
      have hcc : IsCoprime m u := by
        have : IsCoprime m ((p : ℤ) * u) := by rw [← hu]; exact hcop
        exact this.of_mul_right_right
      obtain ⟨a, b, ha, hb⟩ := split hm0 hu0 hcc e
      exfalso; apply no1
      have := isSquare_mod (p := p) (a := a) (b := b) (r := -1) (by rw [← ha, ← hb]; linarith)
      simpa using this

end OMA.A336792Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a336792.main :=
  fun p hp h8 => OMA.A336792Proof.main' p hp h8
