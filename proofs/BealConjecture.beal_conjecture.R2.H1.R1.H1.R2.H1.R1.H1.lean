import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1
import Mathlib

/-!
# Lebesgue's theorem for a square followed by a perfect power

Factor 1 + X² over the Gaussian integers. An odd power with real
part 1 has a root with real part ±1. After changing signs, write
the root as 1 + 2ti. For n = 2m + 1 and 2^e exactly dividing m,
the real part minus one is 4 · 2^e · t² times an odd integer.
We track that factor by squaring, without binomial coefficients.
-/

namespace LebesgueSquare

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H2.R1.lean#L69-L73 (via LTS Wiki)
private theorem z1_norm_pow (w : GaussianInt) : ∀ n : ℕ, (w ^ n).norm = w.norm ^ n := by
  intro n
  induction n with
  | zero => rw [pow_zero, pow_zero, Zsqrtd.norm_one]
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H2.R1.lean#L75-L97 (via LTS Wiki)
private theorem z1_odd_pow_dvd (X Y : ℤ) : ∀ k : ℕ,
    X ∣ ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).re ∧
    Y ∣ ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).im := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨rx, hrx⟩, ⟨ry, hry⟩⟩ := ih
    set R : ℤ := ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).re
    set I : ℤ := ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).im
    have hpow : (⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * (k + 1) + 1) =
        (⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1) * ((⟨X, Y⟩ : Zsqrtd (-1)) * ⟨X, Y⟩) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, sq]
    rw [hpow]
    constructor
    · refine ⟨rx * (X ^ 2 - Y ^ 2) - 2 * I * Y, ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      dsimp only [R, I] at hrx ⊢
      linear_combination (X ^ 2 - Y ^ 2) * hrx
    · refine ⟨2 * R * X + ry * (X ^ 2 - Y ^ 2), ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      dsimp only [R, I] at hry ⊢
      linear_combination (X ^ 2 - Y ^ 2) * hry

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H2.R1.lean#L99-L124 (via LTS Wiki)
private theorem gaussian_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by rw [Zsqrtd.norm_def] at h1; linarith
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
    by_contra h
    have hge : u.re ≤ -2 ∨ 2 ≤ u.re := by omega
    rcases hge with h' | h' <;> nlinarith [sq_nonneg u.im]
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    by_contra h
    have hge : u.im ≤ -2 ∨ 2 ≤ u.im := by omega
    rcases hge with h' | h' <;> nlinarith [sq_nonneg u.re]
  rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_neg, Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_neg, Zsqrtd.im_one, hi]; ring
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; right; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; left; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_one, hi]
  · rw [hr, hi] at hsq; norm_num at hsq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H2.R1.lean#L126-L138 (via LTS Wiki)
private theorem gaussian_unit_pow4 {u : GaussianInt}
    (hu : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) : u ^ 4 = 1 := by
  have h4 : u ^ 4 = (u * u) * (u * u) := by ring
  rw [h4]
  rcases hu with rfl | rfl | rfl | rfl
  · ring
  · ring
  · apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one]; ring
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.im_one]; ring
  · apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one]; ring
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.im_one]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H2.R1.lean#L140-L240 (via LTS Wiki)
-- Adapted to M = 1. The base p can be composite.
private theorem extractPower {N p k : ℕ} (hp : Odd p) (hk_odd : Odd k)
    (heq : 1 + N ^ 2 = p ^ k) :
    ∃ u v : ℤ, u ^ 2 + v ^ 2 = (p : ℤ) ∧ u ∣ 1 ∧ v ∣ (N : ℤ) ∧
      (⟨u, v⟩ : Zsqrtd (-1)) ^ k = ⟨1, (N : ℤ)⟩ := by
  have hk_pos : 0 < k := hk_odd.pos
  let z : GaussianInt := ⟨1, (N : ℤ)⟩
  have hnorm : z.norm = (p : ℤ) ^ k := by
    rw [Zsqrtd.norm_def]; dsimp only [z]
    have hZ : 1 + (N : ℤ) ^ 2 = (p : ℤ) ^ k := by exact_mod_cast heq
    linarith
  have hprod : z * star z = (p : GaussianInt) ^ k := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm, Int.cast_pow, Int.cast_natCast]
  have hcop_z : IsCoprime z (star z) := by
    have htwo : z + star z = (2 : GaussianInt) := by
      rw [show (2 : GaussianInt) = ((2 : ℤ) : GaussianInt) by norm_num]
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_intCast, z]; ring
      · simp only [Zsqrtd.im_add, Zsqrtd.im_star, Zsqrtd.im_intCast, z]; ring
    obtain ⟨s, hs⟩ := (show Odd (p ^ k) from hp.pow)
    have hps : (p : GaussianInt) ^ k = 2 * s + 1 := by exact_mod_cast hs
    rw [← hprod] at hps
    exact ⟨star z - s, -(s : GaussianInt), by linear_combination hps - (s : GaussianInt) * htwo⟩
  let _ := IsBezout.toGCDDomain GaussianInt
  obtain ⟨w0, eu, heu⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hcop_z.isRelPrime) hprod
  have he := gaussian_unit_cases eu.isUnit
  have he4 := gaussian_unit_pow4 he
  have heN : (eu : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) (eu : GaussianInt)).mpr eu.isUnit
  have hw0N : w0.norm = (p : ℤ) := by
    have h1 := congrArg Zsqrtd.norm heu
    rw [Zsqrtd.norm_mul, z1_norm_pow, heN, mul_one, hnorm] at h1
    have hnat : w0.norm.natAbs ^ k = p ^ k := by
      have h2 := congrArg Int.natAbs h1
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h2
    have habs : w0.norm.natAbs = p := (Nat.pow_left_inj hk_pos.ne').mp hnat
    have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) w0
    omega
  have he_abs : ∃ e0 : GaussianInt, e0.norm = 1 ∧ e0 ^ k = (eu : GaussianInt) := by
    have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by obtain ⟨m, rfl⟩ := hk_odd; omega
    rcases hk4 with h1 | h3
    · refine ⟨(eu : GaussianInt), heN, ?_⟩
      have hk_eq : k = 4 * (k / 4) + 1 := by omega
      rw [hk_eq, pow_add, pow_mul, he4, one_pow, one_mul, pow_one]
    · refine ⟨(eu : GaussianInt) ^ 3, by rw [z1_norm_pow, heN, one_pow], ?_⟩
      have h3k : 3 * k = 4 * (3 * (k / 4) + 2) + 1 := by omega
      rw [← pow_mul, h3k, pow_add, pow_mul, he4, one_pow, one_mul, pow_one]
  obtain ⟨e0, he0N, he0_pow⟩ := he_abs
  set w : GaussianInt := w0 * e0
  have hw_pow : w ^ k = ⟨1, (N : ℤ)⟩ := by
    dsimp only [w]; rw [mul_pow, he0_pow]; exact heu
  have hsq : w.re ^ 2 + w.im ^ 2 = (p : ℤ) := by
    have h1 : w.norm = (p : ℤ) := by
      dsimp only [w]; rw [Zsqrtd.norm_mul, hw0N, he0N, mul_one]
    rw [Zsqrtd.norm_def] at h1; linarith
  have hw_eq : (⟨w.re, w.im⟩ : Zsqrtd (-1)) = w := by apply Zsqrtd.ext <;> rfl
  have hdvd := z1_odd_pow_dvd w.re w.im (k / 2)
  have hk_eq : 2 * (k / 2) + 1 = k := by obtain ⟨m, rfl⟩ := hk_odd; omega
  rw [hk_eq, hw_eq, hw_pow] at hdvd
  exact ⟨w.re, w.im, hsq, hdvd.1, hdvd.2, by rw [hw_eq]; exact hw_pow⟩

-- In (1 + 2ti)^(2m), the coefficient of 4t² in the real-part
-- difference has the parity of m.
private theorem evenPower (t : ℤ) (m : ℕ) :
    ∃ c d : ℤ, c % 2 = (m : ℤ) % 2 ∧
      (⟨1, 2 * t⟩ : Zsqrtd (-1)) ^ (2 * m) = ⟨1 + 4 * t ^ 2 * c, 4 * t * d⟩ := by
  induction m with
  | zero =>
    refine ⟨0, 0, by simp, ?_⟩
    apply Zsqrtd.ext <;> simp
  | succ m ih =>
    obtain ⟨c, d, hc, h⟩ := ih
    refine ⟨c - 1 - 4 * (t ^ 2 * c) - 4 * d, 1 + 4 * t ^ 2 * c + d * (1 - 4 * t ^ 2),
      by omega, ?_⟩
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, h, sq (⟨1, 2 * t⟩ : Zsqrtd (-1))]
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

-- Write m = 2^e q, q odd. Each doubling takes exactly one factor
-- of two out of the new coefficient, leaving an odd quotient.
private theorem exactFactor (t : ℤ) {m : ℕ} (hm : 0 < m) :
    ∃ L c d : ℤ, 0 < L ∧ Odd c ∧
      (⟨1, 2 * t⟩ : Zsqrtd (-1)) ^ (2 * m) =
        ⟨1 + 4 * L * t ^ 2 * c, 4 * L * t * d⟩ := by
  obtain ⟨e, q, hq, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  clear hm
  induction e with
  | zero =>
    obtain ⟨c, d, hc, h⟩ := evenPower t q
    refine ⟨1, c, d, by decide, Int.odd_iff.mpr (by omega), ?_⟩
    simpa using h
  | succ e ih =>
    obtain ⟨L, c, d, hL, ⟨s, hs⟩, h⟩ := ih
    refine ⟨2 * L, c + 2 * L * t ^ 2 * c ^ 2 - 2 * L * d ^ 2,
      d * (1 + 4 * L * t ^ 2 * c), by omega, ?_, ?_⟩
    · exact ⟨s + L * t ^ 2 * c ^ 2 - L * d ^ 2, by linear_combination hs⟩
    · rw [show 2 * (2 ^ (e + 1) * q) = 2 * (2 ^ e * q) * 2 by ring, pow_mul, h, sq]
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private theorem re_ne_unit {t : ℤ} (ht : t ≠ 0) {k : ℕ} (hk : Odd k) (hk2 : 2 ≤ k) :
    let a := ((⟨1, 2 * t⟩ : Zsqrtd (-1)) ^ k).re
    a ≠ 1 ∧ a ≠ -1 := by
  obtain ⟨m, rfl⟩ := hk
  obtain ⟨L, c, d, hL, ⟨s, hs⟩, h⟩ := exactFactor t (show 0 < m by omega)
  have he : ((⟨1, 2 * t⟩ : Zsqrtd (-1)) ^ (2 * m + 1)).re =
      1 + 4 * (L * t ^ 2 * (c - 2 * d)) := by
    rw [pow_succ, h, Zsqrtd.re_mul]
    ring
  have hn : L * t ^ 2 * (c - 2 * d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hL.ne' (pow_ne_zero 2 ht)) (by omega)
  dsimp only
  omega

private theorem oddBase {N p k : ℕ} (hk : 2 ≤ k) (h : 1 + N ^ 2 = p ^ k) : Odd p := by
  rcases Nat.even_or_odd p with ⟨r, hr⟩ | hp
  · have hd : 4 ∣ 1 + N ^ 2 := by
      rw [h, show k = 2 + (k - 2) by omega, pow_add]
      exact dvd_mul_of_dvd_left ⟨r ^ 2, by rw [hr]; ring⟩ _
    rcases Nat.even_or_odd N with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [show 1 + N ^ 2 = 1 + 4 * (s ^ 2) by rw [hs]; ring] at hd
      omega
    · rw [show 1 + N ^ 2 = 2 + 4 * (s ^ 2 + s) by rw [hs]; ring] at hd
      omega
  · exact hp

/-- Lebesgue's theorem. For X positive and k at least two,
the successor of X² cannot be a k-th power. -/
theorem one_add_sq_ne_pow {X p k : ℕ} (hx : 0 < X) (hk : 2 ≤ k) :
    1 + X ^ 2 ≠ p ^ k := by
  intro h
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ho
  · rw [show k = m * 2 by omega, pow_mul] at h
    have hlt : X < p ^ m :=
      (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    nlinarith
  have hp := oddBase hk h
  obtain ⟨u, v, hsq, hu, hv, hw⟩ := extractPower hp ho h
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [hx.ne'] at hv
  have hu1 := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hu)
  have hu2 : u ^ 2 = 1 := by rcases hu1 with rfl | rfl <;> norm_num
  rw [hu2] at hsq
  have hve : Even v := by
    have ho' : Odd (p : ℤ) := by exact_mod_cast hp
    have hev : Even (v * v) := by
      obtain ⟨s, hs⟩ := ho'
      exact ⟨s, by linarith⟩
    exact (Int.even_mul.mp hev).elim id id
  obtain ⟨t, ht⟩ := hve
  have ht2 : v = 2 * t := by omega
  have ht0 : t ≠ 0 := by omega
  rcases hu1 with rfl | rfl
  · rw [ht2] at hw
    exact (re_ne_unit ht0 ho hk).1 (congrArg Zsqrtd.re hw)
  · have hneg : (⟨1, 2 * -t⟩ : Zsqrtd (-1)) = -(⟨-1, v⟩ : Zsqrtd (-1)) := by
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_neg, Zsqrtd.im_neg] <;> omega
    apply (re_ne_unit (neg_ne_zero.mpr ht0) ho hk).2
    rw [hneg, ho.neg_pow, hw, Zsqrtd.re_neg]

end LebesgueSquare

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1.H1 := by
  intro u c z p q hu hc hz
  intros
  have h := LebesgueSquare.one_add_sq_ne_pow (X := u ^ 2) (p := c)
    (pow_pos (by omega) 2) hz.two_le
  rwa [← pow_mul, show 2 * 2 = 4 by decide] at h
