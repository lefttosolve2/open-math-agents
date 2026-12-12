import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
The FermatTriangle namespace below is adapted from yachi/lean-playground,
LeanPlayground/PerfectCuboid/FermatTriangle.lean, commit
fa9f1abf44db835b54667120a3c545a7eb2c30e7, licensed under Apache-2.0.
https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/FermatTriangle.lean
Changes: use the pinned Mathlib imports and retain only the descent and the
square-area theorem needed for the power-mark application. The new application
in BealLayers follows the excerpt.
-/

namespace FermatTriangle

/-- A Pythagorean triangle with integer legs `x, y`, hypotenuse `z` and area `s²`: so
`x² + y² = z²` and `x y / 2 = s²`. Fermat's theorem says there is none. -/
def IsSqAreaTriangle (x y z s : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < s ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y = 2 * s ^ 2

namespace IsSqAreaTriangle

variable {x y z s : ℤ}

theorem swap (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle y x z s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hy, hx, hs, by linear_combination h1, by linear_combination h2⟩

theorem abs_hyp (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle x y |z| s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hx, hy, hs, by rw [sq_abs]; exact h1, h2⟩

theorem hyp_pos (h : IsSqAreaTriangle x y z s) (hz : 0 ≤ z) : 0 < z := by
  obtain ⟨hx, hy, -, h1, -⟩ := h
  rcases hz.lt_or_eq with hz | rfl
  · exact hz
  · nlinarith

end IsSqAreaTriangle

/-! ### Coprime factors of a square are squares -/

/-- If `a b = c²` with `a, b` coprime and `a > 0`, then `a` is the square of a positive integer. -/
theorem exists_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) : ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime h heq
  · refine ⟨|r|, abs_pos.mpr ?_, by rw [sq_abs, hr]⟩
    rintro rfl
    simp at hr
    omega
  · nlinarith [sq_nonneg r]

/-- If `a b = c²` with `a, b` coprime and positive, then both are squares. -/
theorem exists_sq_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) (hb : 0 < b) : ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ a = r ^ 2 ∧ b = t ^ 2 := by
  obtain ⟨r, hr, hr'⟩ := exists_sq_eq_of_isCoprime h heq ha
  obtain ⟨t, ht, ht'⟩ := exists_sq_eq_of_isCoprime h.symm (by rw [mul_comm]; exact heq) hb
  exact ⟨r, t, hr, ht, hr', ht'⟩

/-! ### Coprimality of `m, n, m - n, m + n` -/

theorem isCoprime_left_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, -v, by linear_combination huv⟩

theorem isCoprime_left_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u - v, v, by linear_combination huv⟩

theorem isCoprime_right_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v + u, u, by linear_combination huv⟩

theorem isCoprime_right_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v - u, u, by linear_combination huv⟩

/-- For coprime `m, n` of opposite parity, `m - n` and `m + n` are coprime. -/
theorem isCoprime_sub_add_of_odd {m n : ℤ} (h : IsCoprime m n) (hodd : Odd (m - n)) :
    IsCoprime (m - n) (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hodd
  exact ⟨1 - k * (u - v), -(k * (u + v)), by linear_combination (-2 * k) * huv + hk⟩

/-- Coprime `u + v` and `u - v` force coprime `u` and `v`. -/
theorem isCoprime_of_isCoprime_add_sub {u v : ℤ} (h : IsCoprime (u + v) (u - v)) :
    IsCoprime u v := by
  obtain ⟨α, β, hαβ⟩ := h
  exact ⟨α + β, α - β, by linear_combination hαβ⟩

/-! ### The descent step -/

/-- One step of Fermat's descent, for a primitive triangle whose odd leg is `x`. -/
theorem descent_of_odd {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z)
    (hc : IsCoprime x y) (hx : x % 2 = 1) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  obtain ⟨hx0, hy0, hs0, h1, h2⟩ := h
  have hpt : PythagoreanTriple x y z := by unfold PythagoreanTriple; linear_combination h1
  obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hx hz
  have hm : 0 < m := by
    rcases hm0.lt_or_eq with hm | rfl
    · exact hm
    · simp at hy0
  have hn : 0 < n := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  have hnm : n < m := by
    by_contra hnm
    rw [not_lt] at hnm
    nlinarith
  have hcop : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hodd : Odd (m - n) := by
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hprod : m * (n * ((m - n) * (m + n))) = s ^ 2 := by
    have : 2 * (m * (n * ((m - n) * (m + n)))) = 2 * s ^ 2 := by linear_combination h2
    exact mul_left_cancel₀ two_ne_zero this
  have hsub : 0 < m - n := by omega
  have hadd : 0 < m + n := by omega
  -- the four pairwise coprime factors are squares
  have hc1 : IsCoprime m (n * ((m - n) * (m + n))) :=
    hcop.mul_right ((isCoprime_left_sub hcop).mul_right (isCoprime_left_add hcop))
  obtain ⟨a, e, ha, -, ham, hen⟩ := exists_sq_sq_eq_of_isCoprime hc1 hprod hm (by positivity)
  have hc2 : IsCoprime n ((m - n) * (m + n)) :=
    (isCoprime_right_sub hcop).mul_right (isCoprime_right_add hcop)
  obtain ⟨b, f, hb, -, hbn, hf⟩ := exists_sq_sq_eq_of_isCoprime hc2 hen hn (by positivity)
  have hc3 : IsCoprime (m - n) (m + n) := isCoprime_sub_add_of_odd hcop hodd
  obtain ⟨d, c, hd, hc, hdmn, hcmn⟩ := exists_sq_sq_eq_of_isCoprime hc3 hf hsub hadd
  -- `c` and `d` have the same parity, so `u = (c + d)/2` and `v = (c - d)/2` are integers
  have hcd : Even (c + d) := by
    have h2m : Even (c ^ 2 + d ^ 2) := ⟨m, by linear_combination -hcmn - hdmn⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2m
    exact Int.even_add.mpr h2m
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, c = u + v := ⟨c - u, by ring⟩
  obtain rfl : d = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  -- the new triangle
  have hsq : u ^ 2 + v ^ 2 = a ^ 2 := by
    have : 2 * (u ^ 2 + v ^ 2) = 2 * a ^ 2 := by linear_combination -hcmn - hdmn + 2 * ham
    exact mul_left_cancel₀ two_ne_zero this
  have h2uv : 2 * (u * v) = b ^ 2 := by
    have : 2 * (2 * (u * v)) = 2 * b ^ 2 := by linear_combination hdmn - hcmn + 2 * hbn
    exact mul_left_cancel₀ two_ne_zero this
  have hbe : Even b := by
    rw [← Int.even_pow' two_ne_zero, ← h2uv]
    exact even_two_mul _
  obtain ⟨b', rfl⟩ := hbe
  have hb' : 0 < b' := by omega
  have huv : u * v = 2 * b' ^ 2 := by
    have : 2 * (u * v) = 2 * (2 * b' ^ 2) := by linear_combination h2uv
    exact mul_left_cancel₀ two_ne_zero this
  have hcop' : IsCoprime u v := by
    apply isCoprime_of_isCoprime_add_sub
    have := hc3.symm
    rw [hcmn, hdmn] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)
  have hlt : a < m ^ 2 + n ^ 2 := by
    have h1 : a ≤ a ^ 2 := by rw [sq]; exact le_mul_of_one_le_left ha.le (by omega)
    have h2 : m ≤ m ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hm.le (by omega)
    have h3 : 1 ≤ n ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    linarith
  exact ⟨u, v, a, b', ⟨hu0, hv, hb', hsq, huv⟩, ha, hcop', hlt⟩

/-- One step of Fermat's descent: a primitive triangle with square area and hypotenuse `z`
gives one with hypotenuse `z' < z`. -/
theorem descent {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z) (hc : IsCoprime x y) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · rcases Int.emod_two_eq_zero_or_one y with hy | hy
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy)
      rw [Int.isUnit_iff] at this
      omega
    · exact descent_of_odd h.swap hz hc.symm hy
  · exact descent_of_odd h hz hc hx

/-- No primitive triangle with square area: the descent cannot go on forever. -/
theorem not_isSqAreaTriangle_of_isCoprime :
    ∀ (k : ℕ) {x y z s : ℤ}, 0 < z → z ≤ k → IsSqAreaTriangle x y z s → IsCoprime x y → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z s hz hzk h hc
    obtain ⟨x', y', z', s', h', hz', hc', hlt⟩ := descent h hz hc
    refine ih z'.toNat ?_ hz' (Int.self_le_toNat z') h' hc'
    omega

/-! ### Removing a common factor -/

/-- Dividing a triangle with square area by `gcd (x, y)` gives a primitive one. -/
theorem IsSqAreaTriangle.exists_isCoprime {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ IsCoprime x' y' := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := by
    by_contra hx'
    rw [not_lt] at hx'
    nlinarith
  have hy' : 0 < y' := by
    by_contra hy'
    rw [not_lt] at hy'
    nlinarith
  -- `g ∣ z`
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -h1⟩
  have h1' : x' ^ 2 + y' ^ 2 = z' ^ 2 := by
    have : (g : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2) = (g : ℤ) ^ 2 * z' ^ 2 := by linear_combination h1
    exact mul_left_cancel₀ hg2 this
  -- `g ∣ s`, in two steps: `g ∣ 2 s`, and the quotient is even
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ 2 * s := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨2 * (x' * y'), by linear_combination -2 * h2⟩
  have ht2 : t ^ 2 = 2 * (x' * y') := by
    have : (g : ℤ) ^ 2 * t ^ 2 = (g : ℤ) ^ 2 * (2 * (x' * y')) := by
      linear_combination -(2 * s + g * t) * ht - 2 * h2
    exact mul_left_cancel₀ hg2 this
  have hte : Even t := by
    rw [← Int.even_pow' two_ne_zero, ht2]
    exact even_two_mul _
  obtain ⟨t', rfl⟩ := hte
  have hs' : s = g * t' := by
    have : 2 * s = 2 * (g * t') := by linear_combination ht
    exact mul_left_cancel₀ two_ne_zero this
  have hxy : x' * y' = 2 * t' ^ 2 := by
    have : 2 * (x' * y') = 2 * (2 * t' ^ 2) := by linear_combination -ht2
    exact mul_left_cancel₀ two_ne_zero this
  have ht' : 0 < t' := by
    by_contra ht'
    rw [not_lt] at ht'
    nlinarith
  exact ⟨x', y', z', t', ⟨hx', hy', ht', h1', hxy⟩, Int.isCoprime_iff_gcd_eq_one.mpr hcop⟩

/-! ### Fermat's theorem -/

/-- **Fermat's right triangle theorem.** No Pythagorean triangle with integer sides has an area
that is a perfect square. -/
theorem not_isSqAreaTriangle (x y z s : ℤ) : ¬ IsSqAreaTriangle x y z s := by
  intro h
  obtain ⟨x', y', z', s', h', hc⟩ := h.exists_isCoprime
  have h'' := h'.abs_hyp
  exact not_isSqAreaTriangle_of_isCoprime |z'|.toNat (h''.hyp_pos (abs_nonneg _))
    (Int.self_le_toNat _) h'' hc

/-- The area `m n (m² − n²)` of the Pythagorean triangle `(m² − n², 2mn, m² + n²)` is never a
square. This is the form used in the fiber-by-fiber attacks on the perfect cuboid problem. -/
theorem not_isSquare_mul_mul_sq_sub_sq {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    ¬ IsSquare (m * n * (m ^ 2 - n ^ 2)) := by
  rintro ⟨s, hs⟩
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
  have hlt : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm two_ne_zero
  apply not_isSqAreaTriangle ((m : ℤ) ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) s
  have hs' : (m : ℤ) * n * (m ^ 2 - n ^ 2) = s * s := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub hle]
    exact_mod_cast hs
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hn.trans hnm
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hsub : (0 : ℤ) < m ^ 2 - n ^ 2 := by
    have : (n : ℤ) ^ 2 < m ^ 2 := by exact_mod_cast hlt
    linarith
  have hs0 : (0 : ℤ) < s := by
    have : (0 : ℤ) < m * n * (m ^ 2 - n ^ 2) := mul_pos (mul_pos hm0 hn0) hsub
    rw [hs'] at this
    nlinarith
  exact ⟨hsub, mul_pos (mul_pos two_pos hm0) hn0, hs0, by ring, by linear_combination 2 * hs'⟩

end FermatTriangle

/- The following excerpt of Genocchi.lean and the definition from CongruentNumber.lean
are adapted from yachi/lean-playground, commit fa9f1abf44db835b54667120a3c545a7eb2c30e7,
under Apache-2.0. Only the part required for the noncongruence of 3 is included.
https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/Genocchi.lean
-/

namespace PerfectCuboid.CongruentRank
def IsCongruent (N : ℚ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * N
end PerfectCuboid.CongruentRank

namespace FermatTriangle

/-! ### Splitting `p w²` among coprime factors -/

/-- If `a b = p w²` with `a, b` coprime and positive and `p > 0` prime, then one of `a, b` is
`p` times a square and the other is a square. -/
theorem sq_split {p a b w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hab : IsCoprime a b) (ha : 0 < a)
    (hb : 0 < b) (h : a * b = p * w ^ 2) :
    (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = p * A ^ 2 ∧ b = B ^ 2) ∨
      (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = A ^ 2 ∧ b = p * B ^ 2) := by
  rcases hp.dvd_or_dvd (⟨w ^ 2, h⟩ : p ∣ a * b) with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · have ha' : 0 < a' := pos_of_mul_pos_right ha hp0.le
    have h' : a' * b = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_left_right) h' ha' hb
    exact Or.inl ⟨A, B, hA, hB, rfl, rfl⟩
  · have hb' : 0 < b' := pos_of_mul_pos_right hb hp0.le
    have h' : a * b' = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_right_right) h' ha hb'
    exact Or.inr ⟨A, B, hA, hB, rfl, rfl⟩

/-- Four pairwise coprime positive factors with product `p w²`: `p` divides exactly one of them,
that one is `p` times a square, and the other three are squares. -/
theorem four_factor {p F₁ F₂ F₃ F₄ w : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h12 : IsCoprime F₁ F₂) (h13 : IsCoprime F₁ F₃) (h14 : IsCoprime F₁ F₄)
    (h23 : IsCoprime F₂ F₃) (h24 : IsCoprime F₂ F₄) (h34 : IsCoprime F₃ F₄)
    (h1 : 0 < F₁) (h2 : 0 < F₂) (h3 : 0 < F₃) (h4 : 0 < F₄)
    (h : F₁ * F₂ * F₃ * F₄ = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((F₁ = p * A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = p * B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = p * C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = p * D ^ 2)) := by
  have hc1 : IsCoprime F₁ (F₂ * (F₃ * F₄)) := h12.mul_right (h13.mul_right h14)
  have hc2 : IsCoprime F₂ (F₃ * F₄) := h23.mul_right h24
  rcases sq_split hp hp0 hc1 h1 (by positivity)
      (by rw [← h]; ring : F₁ * (F₂ * (F₃ * F₄)) = p * w ^ 2) with
    ⟨A, R, hA, -, rfl, hR⟩ | ⟨A, R, hA, -, rfl, hR⟩
  · -- `p ∣ F₁`: the rest is a square
    obtain ⟨B, S, hB, -, rfl, hS⟩ :=
      exists_sq_sq_eq_of_isCoprime hc2 hR h2 (by positivity)
    obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
    exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · rcases sq_split hp hp0 hc2 h2 (by positivity) hR with
      ⟨B, S, hB, -, rfl, hS⟩ | ⟨B, S, hB, -, rfl, hS⟩
    · obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
      exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · rcases sq_split hp hp0 h34 h3 h4 hS with
        ⟨C, D, hC, hD, rfl, rfl⟩ | ⟨C, D, hC, hD, rfl, rfl⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩

/-! ### Non-squares modulo `p` -/

/-- If `c` is not a square mod `p` and `p ∣ x² − c y²`, then `p` divides `x` and `y`. -/
theorem dvd_of_dvd_sq_sub_mul_sq {p : ℕ} [Fact p.Prime] {c x y : ℤ}
    (hc : ¬ IsSquare (c : ZMod p)) (h : (p : ℤ) ∣ x ^ 2 - c * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hy : (p : ℤ) ∣ y := by
    by_contra hy
    have hy0 : (y : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : ((x ^ 2 - c * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h0
    apply hc
    refine ⟨(x : ZMod p) / y, ?_⟩
    field_simp
    linear_combination -h0
  refine ⟨hpr.dvd_of_dvd_pow (n := 2) ?_, hy⟩
  obtain ⟨k, hk⟩ := hy
  obtain ⟨l, hl⟩ := h
  exact ⟨l + c * p * k ^ 2, by rw [hk] at hl; linear_combination hl⟩

/-! ### Triangles and the parameters `r, s` -/

/-- A primitive right triangle `(u, v, A)` is `(r² − s², 2rs, r² + s²)` up to order: so
`u v = 2 r s (r − s)(r + s)` and `A = r² + s²`, with `r > s > 0` coprime of opposite parity. -/
theorem exists_rs {u v A : ℤ} (hu : 0 < u) (hv : 0 < v) (hA : 0 < A) (h : u ^ 2 + v ^ 2 = A ^ 2)
    (hc : IsCoprime u v) :
    ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
  -- the case of an odd first leg
  have key : ∀ {u v : ℤ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = A ^ 2 → IsCoprime u v → u % 2 = 1 →
      ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
        u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
    intro u v hu hv h hc hodd
    have hpt : PythagoreanTriple u v A := by unfold PythagoreanTriple; linear_combination h
    obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
      hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hodd hA
    have hm : 0 < m := by
      rcases hm0.lt_or_eq with hm | rfl
      · exact hm
      · simp at hv
    have hn : 0 < n := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have hnm : n < m := by
      by_contra hnm
      rw [not_lt] at hnm
      nlinarith
    refine ⟨m, n, hn, hnm, Int.isCoprime_iff_gcd_eq_one.mpr hmn, ?_, by ring, rfl⟩
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
  · rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hu2) (Int.dvd_of_emod_eq_zero hv2)
      rw [Int.isUnit_iff] at this
      omega
    · obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ :=
        key hv hu (by linear_combination h) hc.symm hv2
      exact ⟨r, s, h1, h2, h3, h4, by rw [mul_comm]; exact h5, h6⟩
  · exact key hu hv h hc hu2

/-- Fermat's halving step. If `r = A²`, `r − s = C²` and `r + s = D²` are coprime squares, then
`u = (D + C)/2` and `v = (D − C)/2` form a primitive triangle with hypotenuse `A` and
`2 u v = s`. -/
theorem exists_half {r s A C D : ℤ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hr : r = A ^ 2)
    (h3 : r - s = C ^ 2) (h4 : r + s = D ^ 2) (hcop : IsCoprime (r - s) (r + s)) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u ^ 2 + v ^ 2 = A ^ 2 ∧ 2 * (u * v) = s ∧ IsCoprime u v := by
  have hcd : Even (C + D) := by
    have h2 : Even (C ^ 2 + D ^ 2) := ⟨r, by linear_combination -h3 - h4⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2
    exact Int.even_add.mpr h2
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, D = u + v := ⟨D - u, by ring⟩
  obtain rfl : C = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  refine ⟨u, v, hu0, hv, ?_, ?_, ?_⟩
  · have : 2 * (u ^ 2 + v ^ 2) = 2 * A ^ 2 := by linear_combination -h3 - h4 + 2 * hr
    exact mul_left_cancel₀ two_ne_zero this
  · have : 2 * (2 * (u * v)) = 2 * s := by linear_combination h3 - h4
    exact mul_left_cancel₀ two_ne_zero this
  · apply isCoprime_of_isCoprime_add_sub
    have := hcop.symm
    rw [h3, h4] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)

/-- The four factors `r, s, r − s, r + s` are pairwise coprime and positive. -/
theorem four_factor_rs {p r s w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hs : 0 < s) (hsr : s < r)
    (hc : IsCoprime r s) (hodd : Odd (r - s)) (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((r = p * A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = p * B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = p * C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = p * D ^ 2)) :=
  four_factor hp hp0 hc (isCoprime_left_sub hc) (isCoprime_left_add hc) (isCoprime_right_sub hc)
    (isCoprime_right_add hc) (isCoprime_sub_add_of_odd hc hodd) (by omega) hs (by omega)
    (by omega) h

/-! ### The descent for `p ≡ 3 (mod 8)` -/

/-- **Genocchi's descent step for `p ≡ 3 (mod 8)`.** If `r s (r − s)(r + s) = p w²`, then the
same holds for a smaller `r`. Of the four places for `p`, three die modulo `p` and the fourth is
Fermat's halving step. -/
theorem descent_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ} (hs : 0 < s)
    (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn1 : ¬ IsSquare (((-1 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor_rs hP hP0 hs hsr hc hodd h
  rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- `r = p A²`: `C² + D² = 2 p A²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨-, k, hk⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨2 * A ^ 2, by linear_combination -h3 - h4 + 2 * h1⟩ : (p : ℤ) ∣ C ^ 2 - -1 * D ^ 2)
    exact hcop ⟨⟨A ^ 2, h1⟩, ⟨p * k ^ 2 - A ^ 2, by linear_combination h4 - h1 + (D + p * k) * hk⟩⟩
  · -- `s = p B²`: Fermat's halving step
    obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ :=
      exists_half hC hD hs h1 h3 h4 (isCoprime_sub_add_of_odd hc hodd)
    obtain ⟨r', s', hs', hsr', hc', hodd', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
    -- `p B² = 2 u v` is even, so `B` is even
    have hBe : Even B := by
      have : Even ((p : ℤ) * B ^ 2) := ⟨u * v, by linear_combination -h2 - h2uv⟩
      rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
      refine this.resolve_left fun hpe ↦ ?_
      have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
      omega
    obtain ⟨B', rfl⟩ := hBe
    refine ⟨r', s', B', hs', hsr', hc', hodd', ?_, ?_⟩
    · have : 4 * (r' * s' * (r' - s') * (r' + s')) = 4 * (p * B' ^ 2) := by
        linear_combination -2 * hprod + h2uv + h2
      exact mul_left_cancel₀ four_ne_zero this
    · have h1 : A ≤ A ^ 2 := by nlinarith
      nlinarith
  · -- `r − s = p C²`: `D² + p C² = 2 A²`, and `2` is not a square mod `p`
    exfalso
    obtain ⟨hD', hA'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
      (⟨-C ^ 2, by linear_combination -h4 - h3 + 2 * h1⟩ : (p : ℤ) ∣ D ^ 2 - 2 * A ^ 2)
    have hr : (p : ℤ) ∣ r := h1 ▸ dvd_pow hA' two_ne_zero
    have hrs : (p : ℤ) ∣ r + s := h4 ▸ dvd_pow hD' two_ne_zero
    exact hcop ⟨hr, by simpa using dvd_sub hrs hr⟩
  · -- `r + s = p D²`: `A² + B² = p D²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨D ^ 2, by linear_combination -h1 - h2 + h4⟩ : (p : ℤ) ∣ A ^ 2 - -1 * B ^ 2)
    exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, h2 ▸ dvd_pow hB' two_ne_zero⟩

/-! ### The descent for `2p`, `p ≡ 5 (mod 8)` -/

/-- The square of an odd integer is `1` modulo `8`. -/
theorem sq_emod_eight_of_odd {X : ℤ} (h : Odd X) : X ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  have : (2 * k + 1) ^ 2 = 8 * j + 1 := by linear_combination 4 * hj
  omega

/-- A square is `0` or `1` modulo `4`. -/
theorem sq_emod_four (X : ℤ) : X ^ 2 % 4 = 0 ∨ X ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd X with ⟨k, rfl⟩ | h
  · left
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have := sq_emod_eight_of_odd h
    omega

/-- An odd number of the form `X²` or `p X²`, `p ≡ 5 (mod 8)`, is `1` modulo `4`. -/
theorem emod_four_of_odd {p Y X : ℤ} (hp : p % 8 = 5) (hY : Odd Y) (h : Y = X ^ 2 ∨ Y = p * X ^ 2) :
    Y % 4 = 1 := by
  have hX : Odd X := by
    rcases h with rfl | rfl
    · exact (Int.odd_pow' two_ne_zero).mp hY
    · exact (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp hY).2
  have hX2 := sq_emod_eight_of_odd hX
  rcases h with rfl | rfl
  · omega
  · have : p * X ^ 2 % 8 = 5 := by rw [Int.mul_emod, hp, hX2]; rfl
    omega

/-- **Genocchi's descent step for `2p`, `p ≡ 5 (mod 8)`.** If `r s (r − s)(r + s) = 2p w²`,
then the same holds for a smaller `r`. The even one of `r, s` must be `s` (modulo `4`); then of
the four places for `p`, one dies modulo `8`, two die modulo `p` (`2` and `−2` are not squares)
and the last is Fermat's halving step. -/
theorem descent_two_mul_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = 2 * p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = 2 * p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP8 : (p : ℤ) % 8 = 5 := by exact_mod_cast h8
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have hn2' : ¬ IsSquare (((-2 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_ofNat, ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  have hsub := isCoprime_sub_add_of_odd hc hodd
  have hodd' : Odd (r + s) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + s, by linear_combination hk⟩
  rcases Int.even_or_odd s with ⟨s₁, hs₁⟩ | hso
  · -- `s = 2 s₁`
    have hs₁0 : 0 < s₁ := by omega
    have hdvd : s₁ ∣ s := ⟨2, by rw [hs₁]; ring⟩
    have h' : r * s₁ * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r * s₁ * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hs₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_right hdvd) (isCoprime_left_sub hc) (isCoprime_left_add hc)
      ((isCoprime_right_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_right_add hc).of_isCoprime_of_dvd_left hdvd)
      hsub (by omega) hs₁0 (by omega) (by omega) h'
    rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · -- `r = p A²`: modulo `8`, `r ≡ 1` but `p A² ≡ 5`
      exfalso
      have hC8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h3 ▸ hodd))
      have hD8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h4 ▸ hodd'))
      have hro : Odd r := by
        rw [Int.odd_iff]
        obtain ⟨k, hk⟩ := hodd
        omega
      have hA8 : (p : ℤ) * A ^ 2 % 8 = 5 := by
        have hAo : Odd A := (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp (h1 ▸ hro)).2
        rw [Int.mul_emod, hP8, sq_emod_eight_of_odd hAo]; rfl
      have hB4 := sq_emod_four B
      generalize C ^ 2 = c at *
      generalize D ^ 2 = d at *
      generalize B ^ 2 = b at *
      generalize (p : ℤ) * A ^ 2 = a at *
      omega
    · -- `s = 2 p B²`: Fermat's halving step
      obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ := exists_half hC hD hs h1 h3 h4 hsub
      obtain ⟨r', s', hs', hsr', hc', hodd'', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
      have huv' : u * v = p * B ^ 2 := by
        have : 2 * (u * v) = 2 * (p * B ^ 2) := by linear_combination h2uv + hs₁ + 2 * h2
        exact mul_left_cancel₀ two_ne_zero this
      -- `p B² = u v` is even, so `B` is even
      have hBe : Even B := by
        have : Even ((p : ℤ) * B ^ 2) :=
          ⟨r' * s' * (r' - s') * (r' + s'), by linear_combination -huv' + hprod⟩
        rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
        refine this.resolve_left fun hpe ↦ ?_
        have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
        omega
      obtain ⟨B', rfl⟩ := hBe
      refine ⟨r', s', B', hs', hsr', hc', hodd'', ?_, ?_⟩
      · have : 2 * (r' * s' * (r' - s') * (r' + s')) = 2 * (2 * p * B' ^ 2) := by
          linear_combination -hprod + huv'
        exact mul_left_cancel₀ two_ne_zero this
      · have h1 : A ≤ A ^ 2 := by nlinarith
        nlinarith
    · -- `r − s = p C²`: `A² − 2 B² = p C²`, and `2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
        (⟨C ^ 2, by linear_combination -h1 + h3 + hs₁ + 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - 2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
    · -- `r + s = p D²`: `A² + 2 B² = p D²`, and `−2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2'
        (⟨D ^ 2, by linear_combination -h1 + h4 - hs₁ - 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - -2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
  · -- `s` odd, so `r = 2 r₁`; but `r ± s ≡ 1 (mod 4)` forces `r` odd
    exfalso
    obtain ⟨r₁, hr₁⟩ : Even r := by
      rw [Int.even_iff]
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := hso
      omega
    have hdvd : r₁ ∣ r := ⟨2, by rw [hr₁]; ring⟩
    have h' : r₁ * s * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r₁ * s * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hr₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, -, -, -, -, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_add hc).of_isCoprime_of_dvd_left hdvd)
      (isCoprime_right_sub hc) (isCoprime_right_add hc) hsub (by omega) hs (by omega) (by omega) h'
    have key : (r - s = C ^ 2 ∨ r - s = p * C ^ 2) → (r + s = D ^ 2 ∨ r + s = p * D ^ 2) →
        False := fun h3 h4 ↦ by
      have := emod_four_of_odd hP8 hodd h3
      have := emod_four_of_odd hP8 hodd' h4
      omega
    rcases H with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    exacts [key (.inl h3) (.inl h4), key (.inl h3) (.inl h4), key (.inr h3) (.inl h4),
      key (.inl h3) (.inr h4)]

/-! ### Infinite descent -/

/-- If every solution of `r s (r − s)(r + s) = m w²` gives one with a smaller `r`, there is none. -/
theorem ne_mul_sq_of_descent {m : ℤ}
    (step : ∀ {r s w : ℤ}, 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) = m * w ^ 2 →
      ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
        r' * s' * (r' - s') * (r' + s') = m * w' ^ 2 ∧ r' < r)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ m * w ^ 2 := by
  suffices ∀ k : ℕ, ∀ {r s w : ℤ}, r ≤ k → 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) ≠ m * w ^ 2 from
    this r.toNat (Int.self_le_toNat r) hs hsr hc hodd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r s w hrk hs hsr hc hodd h
    obtain ⟨r', s', w', hs', hsr', hc', hodd', h', hlt⟩ := step hs hsr hc hodd h
    exact ih r'.toNat (by omega) (Int.self_le_toNat r') hs' hsr' hc' hodd' h'

/-! ### From rational triangles to `r, s` -/

/-- If `R g² = m D²` with `m` squarefree and `g ≠ 0`, then `R = m w²`. -/
theorem eq_mul_sq_of_squarefree {m R g D : ℤ} (hm : Squarefree m) (hg : g ≠ 0)
    (h : R * g ^ 2 = m * D ^ 2) : ∃ w : ℤ, R = m * w ^ 2 := by
  obtain ⟨k, g₁, D₁, hk, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left D hg)
  have hk2 : ((k : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk.ne')
  have h' : R * g₁ ^ 2 = m * D₁ ^ 2 :=
    mul_right_cancel₀ hk2 (by linear_combination h)
  have hdvd : g₁ ^ 2 ∣ m * D₁ ^ 2 := ⟨R, by linear_combination -h'⟩
  have hg₁ : g₁ * g₁ ∣ m := by
    rw [← sq]
    exact ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow).dvd_of_dvd_mul_right hdvd
  rcases Int.isUnit_iff.mp (hm g₁ hg₁) with rfl | rfl <;>
    exact ⟨D₁, by linear_combination h'⟩

/-- A rational right triangle of squarefree area `m` gives coprime `r > s > 0` of opposite parity
with `r s (r − s)(r + s) = m w²`. -/
theorem exists_rs_of_isCongruent {m : ℕ} (hm : Squarefree m)
    (h : PerfectCuboid.CongruentRank.IsCongruent (m : ℚ)) :
    ∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = m * w ^ 2 := by
  obtain ⟨x, y, z, hx, hy, h1, h2⟩ := h
  -- clear denominators
  set D : ℤ := x.den * y.den * z.den with hD
  have hDq : (D : ℚ) = x.den * y.den * z.den := by simp [hD]
  have hD0 : (0 : ℚ) < D := by rw [hDq]; positivity
  have hX : (x.num : ℚ) * y.den * z.den = x * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hY : (y.num : ℚ) * x.den * z.den = y * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hZ : (z.num : ℚ) * x.den * y.den = z * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  set X : ℤ := x.num * y.den * z.den
  set Y : ℤ := y.num * x.den * z.den
  set Z : ℤ := z.num * x.den * y.den
  have hX0 : 0 < X := by
    have : (0 : ℚ) < X := by push_cast [X]; rw [hX]; positivity
    exact_mod_cast this
  have hY0 : 0 < Y := by
    have : (0 : ℚ) < Y := by push_cast [Y]; rw [hY]; positivity
    exact_mod_cast this
  have hXYZ : X ^ 2 + Y ^ 2 = Z ^ 2 := by
    have : (X : ℚ) ^ 2 + (Y : ℚ) ^ 2 = (Z : ℚ) ^ 2 := by
      push_cast [X, Y, Z]; rw [hX, hY, hZ]; linear_combination (D : ℚ) ^ 2 * h1
    exact_mod_cast this
  have hXY : X * Y = 2 * m * D ^ 2 := by
    have : (X : ℚ) * Y = 2 * m * (D : ℚ) ^ 2 := by
      push_cast [X, Y]; rw [hX, hY]; linear_combination (D : ℚ) ^ 2 * h2
    exact_mod_cast this
  clear_value X Y Z D
  -- divide by `g = gcd (X, Y)`
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left Y hX0.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := pos_of_mul_pos_left hX0 hg.le
  have hy' : 0 < y' := pos_of_mul_pos_left hY0 hg.le
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ Z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -hXYZ⟩
  have h1' : x' ^ 2 + y' ^ 2 = |z'| ^ 2 := by
    rw [sq_abs]
    exact mul_right_cancel₀ hg2 (by linear_combination hXYZ)
  have hz' : 0 < |z'| := by
    rcases (abs_nonneg z').lt_or_eq with h | h
    · exact h
    · rw [← h] at h1'; nlinarith
  obtain ⟨r, s, hs, hsr, hc, hodd, hprod, -⟩ :=
    exists_rs hx' hy' hz' h1' (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  obtain ⟨w, hw⟩ := eq_mul_sq_of_squarefree (Int.squarefree_natCast.mpr hm) hg.ne'
    (R := r * s * (r - s) * (r + s)) (D := D)
    (mul_left_cancel₀ two_ne_zero (by linear_combination -(g : ℤ) ^ 2 * hprod + hXY))
  exact ⟨r, s, w, hs, hsr, hc, hodd, hw⟩

/-! ### Genocchi's theorems -/

/-- `r s (r − s)(r + s) ≠ p w²` for a prime `p ≡ 3 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_prime_mul_sq_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_three_mod_eight hp h8) hs hsr hc hodd

/-- `r s (r − s)(r + s) ≠ 2p w²` for a prime `p ≡ 5 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_two_mul_prime_mul_sq_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ 2 * p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_two_mul_five_mod_eight hp h8) hs hsr hc hodd

/-- **Genocchi (1855).** A prime `p ≡ 3 (mod 8)` is not a congruent number. -/
theorem not_isCongruent_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    ¬ PerfectCuboid.CongruentRank.IsCongruent (p : ℚ) := fun h ↦ by
  obtain ⟨r, s, w, hs, hsr, hc, hodd, h⟩ := exists_rs_of_isCongruent hp.prime.squarefree h
  exact ne_prime_mul_sq_three_mod_eight hp h8 hs hsr hc hodd h


end FermatTriangle

namespace BealLayers

/-- Genocchi's noncongruence of 3 excludes a fourth-power gap whenever
its squarefree part is exactly 3. All three roots are positive. -/
theorem no_three_square_between_quartics {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x^4 ≠ y^4+3*z^2 := by
  intro h
  have eqn : (x:ℚ)^4=(y:ℚ)^4+3*(z:ℚ)^2 := by exact_mod_cast h
  have gap : 0 < (x:ℚ)^4-(y:ℚ)^4 := by nlinarith [sq_pos_of_pos (by positivity : 0 < (z:ℚ))]
  let D : ℚ := (x:ℚ)*y*z
  have hd : 0 < D := by dsimp [D]; positivity
  apply FermatTriangle.not_isCongruent_prime_three_mod_eight (p:=3) (by decide) (by decide)
  refine ⟨((x:ℚ)^4-y^4)/D, (2*(x:ℚ)^2*y^2)/D, ((x:ℚ)^4+y^4)/D,
    div_pos gap hd, div_pos (by positivity) hd, ?_, ?_⟩
  · field_simp
    ring
  · change ((x:ℚ)^4-y^4)/D * (2*(x:ℚ)^2*y^2/D) = 2*3
    rw [show (x:ℚ)^4-y^4=3*(z:ℚ)^2 by linarith]
    dsimp [D]
    field_simp

/-- Eliminate the C1 split in which the factors 4 and 243 remain on
the same side. -/
theorem no_united_972_branch {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : 0 < s) : n^8 ≠ s^4 + 972*m^8 := by
  intro h
  apply no_three_square_between_quartics (x:=n^2) (y:=s) (z:=18*m^4) (by positivity) hs (by positivity)
  linear_combination h

end BealLayers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro X Y Z hX hY hZ he
  exact BealLayers.no_three_square_between_quartics hX hY hZ he.symm
