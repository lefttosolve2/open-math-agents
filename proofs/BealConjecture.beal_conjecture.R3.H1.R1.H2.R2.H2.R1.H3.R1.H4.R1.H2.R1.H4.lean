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


/-! A quartic descent for the positive mixed signature A³+B⁴=C³.
The fourth-power condition forces two explicit factorizations at the only
possible common prime, 3. -/

namespace BealLayers

private theorem shared_cubic_gap_prime {a s q : ℕ} (hcop : a.Coprime s)
    (hq : q.Prime) (hs : q ∣ s) (hf : q ∣ 3*a^2+3*a*s+s^2) : q = 3 := by
  have rem : q ∣ 3*a*s + s^2 := dvd_add (dvd_mul_of_dvd_right hs _) (dvd_pow hs (by decide))
  have hd := (Nat.dvd_add_left rem).mp (by simpa only [add_assoc] using hf)
  rcases hq.dvd_mul.mp hd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, hq.dvd_of_dvd_pow h, hs⟩) hcop)

private theorem fourth_roots_of_product {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

/-- The two quartic factorizations, with exactly one 3 in the quadratic
factor in the ramified branch. The signs in the difference of cubes make
the statement apply directly to a mixed (3,4,3) Beal signature. -/
theorem cube_gap_quartic_descent {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
      ((¬ 3 ∣ c-a ∧ c-a = u^4 ∧ c^2+c*a+a^2 = v^4 ∧ b=u*v) ∨
       (3 ∣ c-a ∧ c-a = 27*u^4 ∧ c^2+c*a+a^2 = 3*v^4 ∧ b=3*u*v ∧ ¬ 3 ∣ v)) := by
  have hac : a < c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 3
    have pos := Nat.pow_pos hb (n := 4)
    omega
  let s := c-a
  have hs : 0 < s := Nat.sub_pos_of_lt hac
  have cform : c = a+s := by dsimp [s]; omega
  let F := 3*a^2+3*a*s+s^2
  have hf : F = c^2+c*a+a^2 := by rw [cform]; dsimp [F]; ring
  have fac : s*F=b^4 := by
    dsimp [F]
    rw [cform] at eqn
    nlinarith
  have hcop' : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,cform ▸ dvd_add hqa hqs⟩) hcop
  by_cases h3 : 3 ∣ s
  · obtain ⟨k,hk⟩ := h3
    have h3 : 3 ∣ s := ⟨k,hk⟩
    let G := a^2+3*a*k+3*k^2
    have hg : F=3*G := by dsimp [F,G]; rw [hk]; ring
    have h3a : ¬ 3 ∣ a := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h h3) hcop'
    have h3g : ¬ 3 ∣ G := by
      intro h
      have rem : 3 ∣ 3*a*k+3*k^2 := by use a*k+k^2; ring
      have hd := (Nat.dvd_add_left rem).mp (by simpa [G, add_assoc] using h)
      exact h3a ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
    have cg : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply h3g
      have eq : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hd | hd
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd
        · have hqF : q ∣ F := hg ▸ dvd_mul_of_dvd_right hqg 3
          exact shared_cubic_gap_prime hcop' hq hd hqF
      exact eq ▸ hqg
    have fac' : (3*s)*G=b^4 := by rw [← fac,hg]; ring
    obtain ⟨U,v,hs4,hv,hb'⟩ := fourth_roots_of_product cg fac'
    have h3U : 3 ∣ U := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hs4 ▸ dvd_mul_right 3 s)
    obtain ⟨u,hu⟩ := h3U
    have hs' : s=27*u^4 := by rw [hu] at hs4; nlinarith
    have hF' : F = 3*v^4 := hg.trans (congrArg (fun z => 3*z) hv)
    have cop : u.Coprime v := by
      by_contra h
      obtain ⟨q,hq,hqu,hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hqU : q ∣ U := hu ▸ dvd_mul_of_dvd_right hqu 3
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq, hs4 ▸ dvd_pow hqU (by decide),
        hv ▸ dvd_pow hqv (by decide)⟩) cg
    have hb'' : b=3*u*v := by rw [hb',hu]
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inr ⟨h3,hs',hf.symm.trans hF',hb'',
      fun h => h3g (hv ▸ dvd_pow h (by decide))⟩⟩
  · have cg : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared_cubic_gap_prime hcop' hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hb'⟩ := fourth_roots_of_product cg fac
    have cop : u.Coprime v := by
      rw [hu,hv] at cg
      simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 4),
        Nat.coprime_pow_right_iff (by decide : 0 < 4)] using cg
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inl ⟨h3,hu,hf.symm.trans hv,hb'⟩⟩

private theorem no_even_unramified_quartic_cover {k v t : ℕ} (ht : 0 < t)
    (hcop : k.Coprime v) (hvo : Odd v) (hk3 : ¬ 3 ∣ k) :
    v^4 ≠ (8*k^4)^2 + 3*t^2 := by
  intro eqn
  let M := 8*k^4
  have lt : M < v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    dsimp [M] at h
    nlinarith
  let f := v^2-M
  let g := v^2+M
  have sub : f+M=v^2 := Nat.sub_add_cancel lt.le
  have sum : f+g=2*v^2 := by dsimp [g]; omega
  have diff : f+2*M=g := by dsimp [g]; omega
  have prod : f*g=3*t^2 := by
    change f*(v^2+M)=_
    change v^4=M^2+3*t^2 at eqn
    nlinarith [congrArg (fun x : ℕ => x*(v^2+M)) sub]
  have copfg : f.Coprime g := by
    by_contra h
    obtain ⟨q,hq,hf,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have dsum : q ∣ 2*v^2 := sum ▸ dvd_add hf hg
    have ddiff : q ∣ 2*M := (Nat.dvd_add_iff_right hf).mpr (diff ▸ hg)
    by_cases q2 : q ∣ 2
    · have qeq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2
      subst q
      have em : 2 ∣ M := ⟨4*k^4, by dsimp [M]; ring⟩
      exact (hvo.pow (n := 2)).not_two_dvd_nat ((Nat.dvd_add_left em).mp hg)
    · have hqv := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp dsum).resolve_left q2)
      have hqm : q ∣ M := (hq.dvd_mul.mp ddiff).resolve_left q2
      have hq8 : ¬ q ∣ 8 := fun h => q2 (hq.dvd_of_dvd_pow (n := 3) h)
      have hqk := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hqm).resolve_left hq8)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqk,hqv⟩) hcop
  have kunit : (k : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k 3).mp hk3
  have sq_unit : ∀ w : ZMod 3, w ≠ 0 → w^2=1 := by decide
  have km4 : (k : ZMod 3)^4=1 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_unit _ kunit, one_pow]
  have hM : (M : ZMod 3)=2 := by dsimp [M]; push_cast; rw [km4]; decide
  have zz := congrArg (fun n : ℕ => (n : ZMod 3)) eqn
  push_cast at zz
  rw [km4] at zz
  have vv : (v : ZMod 3) ≠ 0 := by
    intro hv
    rw [hv] at zz
    norm_num at zz
    revert zz
    generalize (t : ZMod 3) = z
    decide +revert
  have hfg := congrArg (fun n : ℕ => (n : ZMod 3)) sub
  push_cast at hfg
  rw [hM, sq_unit _ vv] at hfg
  have f2 : (f : ZMod 3) = 2 :=
    (by decide : ∀ z : ZMod 3, z+2=1 → z=2) _ hfg
  have g3 : 3 ∣ g := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (((v^2+M : ℕ) : ZMod 3)) = 0
    push_cast
    rw [hM, sq_unit _ vv]
    decide
  obtain ⟨G,hG⟩ := g3
  have cop' : f.Coprime G := copfg.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have he : f*G=t^2 := by rw [hG] at prod; nlinarith
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop'.gcd_eq_one) he
  rw [hw] at f2
  push_cast at f2
  exact (by decide : ∀ z : ZMod 3, z^2 ≠ 2) _ f2

/-- A positive primitive even unramified quartic cover is impossible. -/
theorem even_unramified_quartic_factor_impossible {k v t : ℕ} (ht : 0<t)
    (cop : k.Coprime v) (vo : Odd v) (k3 : ¬3∣k) :
    v^4 ≠ (8*k^4)^2+3*t^2 :=
  no_even_unramified_quartic_cover ht cop vo k3

/-- If the primitive endpoints have even difference, the ramified branch
is compulsory. This follows by factoring the unramified quartic cover
over the integers and using the impossible square class 2 modulo 3. -/
theorem even_cube_gap_forces_three {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) (heven : 2 ∣ c-a) : 3 ∣ c-a := by
  obtain ⟨u,v,hu,hv,hcopuv,h | h⟩ := cube_gap_quartic_descent hb hcop eqn
  · obtain ⟨hn,hs,hf,_⟩ := h
    have eu := Nat.prime_two.dvd_of_dvd_pow (hs ▸ heven : 2 ∣ u^4)
    obtain ⟨k,hk⟩ := eu
    have he' : 2 ∣ u := ⟨k,hk⟩
    have vo : Odd v := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) he' (even_iff_two_dvd.mp he)) hcopuv
    have k3 : ¬ 3 ∣ k := fun hd => hn (hs ▸ dvd_pow (hk ▸ dvd_mul_of_dvd_right hd 2) (by decide))
    have ac : a < c := by
      by_contra! hh
      have hle := Nat.pow_le_pow_left hh 3
      have pos := Nat.pow_pos hb (n := 4)
      omega
    have cf : c=a+u^4 := by omega
    have pos : 0 < a+8*k^4 := by
      have kk : 0 < k := by omega
      positivity
    apply False.elim
    apply no_even_unramified_quartic_cover pos
      (hcopuv.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo k3
    rw [cf, hk] at hf
    nlinarith
  · exact h.1

/-- Exact descent to two binary quartic covers. The auxiliary integer
c+a must have the displayed square, so a point on a cover retains the
original scale and recovers the candidate equation in the reverse direction. -/
theorem cube_gap_quartic_covers_iff {a b c : ℕ} (hb : 0 < b) (hac : a < c)
    (hcop : a.Coprime c) : a^3+b^4=c^3 ↔
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
    ((Odd u ∧ ¬ 3 ∣ u ∧ c-a=u^4 ∧ 4*v^4=u^8+3*(c+a)^2 ∧ b=u*v) ∨
     (¬ 3 ∣ v ∧ c-a=27*u^4 ∧ 4*v^4=(c+a)^2+243*u^8 ∧ b=3*u*v)) := by
  constructor
  · intro he
    obtain ⟨u,v,hu,hv,cop,branches⟩ := cube_gap_quartic_descent hb hcop he
    refine ⟨u,v,hu,hv,cop,?_⟩
    rcases branches with ⟨h3,hs,hf,hm⟩ | ⟨_,hs,hf,hm,h3⟩
    · have hodd : Odd u := by
        apply Nat.not_even_iff_odd.mp
        intro e
        exact h3 (even_cube_gap_forces_three hb hcop he
          (hs ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)))
      have cf : c=a+u^4 := by omega
      exact Or.inl ⟨hodd,fun h => h3 (hs ▸ dvd_pow h (by decide)),hs,by
        rw [cf] at hf ⊢; nlinarith,hm⟩
    · have cf : c=a+27*u^4 := by omega
      exact Or.inr ⟨h3,hs,by rw [cf] at hf ⊢; nlinarith,hm⟩
  · rintro ⟨u,v,_,_,_,(⟨_,_,hs,hf,hb'⟩ | ⟨_,hs,hf,hb'⟩)⟩
    · have cf : c=a+u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]
    · have cf : c=a+27*u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]

private theorem separate_coprime_octics {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^8) :
    ∃ u v : ℕ, s=u^8 ∧ f=v^8 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (8:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

lemma three_twisted_octics {x y u : ℕ} (hcop : x.Coprime y) (h3 : ¬ 3 ∣ x)
    (he : x*y = 243*u^8) :
    ∃ s t : ℕ, x=s^8 ∧ y=243*t^8 ∧ u=s*t ∧ s.Coprime t := by
  have cop3 : x.Coprime 3 := Nat.Coprime.symm ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)
  have cop' : x.Coprime (27*y) := (cop3.pow_right 3).mul_right hcop
  have adj : x*(27*y)=(3*u)^8 := by nlinarith [congrArg (fun n : ℕ => 27*n) he]
  obtain ⟨s,T,hx,hy,hu⟩ := separate_coprime_octics cop' adj
  have dd : 3 ∣ T := (by decide : Nat.Prime 3).dvd_of_dvd_pow
    (hy ▸ show 3 ∣ 27*y from ⟨9*y,by ring⟩)
  obtain ⟨t, ht⟩ := dd
  rw [ht] at hy hu
  have hy' : y=243*t^8 := by nlinarith
  refine ⟨s,t,hx,hy',by nlinarith,?_⟩
  by_contra bad
  obtain ⟨q,hq,hqs,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hx ▸ dvd_pow hqs (by decide),
    hy' ▸ dvd_mul_of_dvd_right (dvd_pow hqt (by decide)) 243⟩) hcop

/-- On the odd ramified branch, coprime factorization of the quartic
produces a binary octic, including the square class of its scale. -/
theorem odd_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (huo : Odd u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v)
    (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
      ((2*v^2-d=s^8 ∧ 2*v^2+d=243*t^8) ∨ (2*v^2+d=s^8 ∧ 2*v^2-d=243*t^8)) := by
  have lt : d<2*v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos hu (n := 8)
    nlinarith
  let L := 2*v^2-d
  let R := 2*v^2+d
  have sub : L+d=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have prod : L*R=243*u^8 := by
    change L*(2*v^2+d)=_
    nlinarith [congrArg (fun n : ℕ => n*(2*v^2+d)) sub]
  have copLR : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sum ▸ dvd_add hL hR
    have hd' : q ∣ 243*u^8 := prod ▸ dvd_mul_of_dvd_left hL R
    rcases hq.dvd_mul.mp hd with h4 | hv
    · have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (n := 2) h4
      have qe := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
      subst q
      exact ((by decide : Odd 243).mul (huo.pow (n:=8))).not_two_dvd_nat hd'
    · have hqv := hq.dvd_of_dvd_pow hv
      rcases hq.dvd_mul.mp hd' with h243 | hqu
      · have h3' : q ∣ 3 := hq.dvd_of_dvd_pow (n:=5) h243
        exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h3' ▸ hqv)
      · exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨q,hq,hq.dvd_of_dvd_pow hqu,hqv⟩) hc
  have build {x y : ℕ} (co : x.Coprime y) (hx3 : ¬ 3 ∣ x)
      (fac : x*y=243*u^8) (su : x+y=4*v^2) :
      ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
        x=s^8 ∧ y=243*t^8 := by
    obtain ⟨s,t,hs,ht,hu',cst⟩ := three_twisted_octics co hx3 fac
    have pos : 0<s ∧ 0<t := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨s,t,pos.1,pos.2,cst,hu',by rw [← hs,← ht,su]; ring,hs,ht⟩
  by_cases hL : 3 ∣ L
  · have hR : ¬ 3 ∣ R := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hL h) copLR
    obtain ⟨s,t,hs,ht,cst,eq,he,hR',hL'⟩ := build copLR.symm hR
      ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inr ⟨hR',hL'⟩⟩
  · obtain ⟨s,t,hs,ht,cst,eq,he,hL',hR'⟩ := build copLR hL prod sum
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inl ⟨hL',hR'⟩⟩

/-- At the odd ramified primitive gaps the rational square X=(s/t)² lies
on the explicit genus-two quotient Y²=X⁵+243X of a binary octic. Both
coordinates are reconstructed from the integer factors. -/
theorem odd_ramified_gap_genus_two {a b c : ℕ} (hb : 0<b) (hcop : a.Coprime c)
    (he : a^3+b^4=c^3) (h3 : 3 ∣ c-a) (ho : Odd (c-a)) :
    ∃ s t v : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ c-a=27*(s*t)^4 ∧ b=3*(s*t)*v ∧
      (2*v)^2=s^8+243*t^8 ∧
      let X := ((s:ℚ)/t)^2
      let Y := ((s:ℚ)/t)*(2*(v:ℚ)/t^4)
      Y^2=X^5+243*X := by
  have ac : a<c := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 3
    have pos := Nat.pow_pos hb (n:=4)
    omega
  obtain ⟨u,v,hu,_,cop,h | ⟨hv3,hs,curve,bval⟩⟩ := (cube_gap_quartic_covers_iff hb ac hcop).mp he
  · exact False.elim (h.2.1 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (h.2.2.1 ▸ h3)))
  have uodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact ho.not_two_dvd_nat (hs ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 27)
  obtain ⟨s,t,hs0,ht0,cst,hu',octic,_⟩ := odd_ramified_cube_gap_octic hu uodd hv3 cop curve
  refine ⟨s,t,v,hs0,ht0,cst,hu' ▸ hs,hu' ▸ bval,octic,?_⟩
  have hq : (2*(v:ℚ))^2=(s:ℚ)^8+243*(t:ℚ)^8 := by exact_mod_cast octic
  have t0 : (t:ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
  dsimp only
  field_simp [t0]
  linear_combination hq

end BealLayers

namespace BealLayers

private theorem even_twisted_octic_factors {E O k v : ℕ} (cop : E.Coprime O)
    (ho : Odd O) (fac : E*O=3888*k^8) (sum : E+O=v^2) :
    ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
  have cop16 : (16:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).pow_left 4
  have ed : 16 ∣ E := cop16.dvd_of_dvd_mul_right
    (fac ▸ show 16 ∣ 3888*k^8 from ⟨243*k^8,by ring⟩)
  obtain ⟨W,hW⟩ := ed
  have copW : W.Coprime O := cop.coprime_dvd_left (hW ▸ dvd_mul_left _ _)
  have prod : W*O=243*k^8 := by rw [hW] at fac; nlinarith
  by_cases h3 : 3 ∣ W
  · have no3 : ¬ 3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) copW
    obtain ⟨s,t,hs,ht,hk,hct⟩ := three_twisted_octics copW.symm no3 ((mul_comm ..).trans prod)
    exact ⟨s,t,hct,hk,by rw [hW,hs,ht] at sum; nlinarith⟩
  · obtain ⟨s,t,hs,ht,hk,_⟩ := three_twisted_octics copW h3 prod
    have tOdd : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact ho.not_two_dvd_nat (ht ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    obtain ⟨j,hj⟩ := tOdd
    have sq := congrArg (fun n : ℕ => (n : ZMod 16)) sum
    rw [hW,hs,ht,hj] at sq
    push_cast at sq
    rw [show (16:ZMod 16)=0 by decide,zero_mul,zero_add] at sq
    exact False.elim ((by decide : ∀ j v : ZMod 16, 243*(2*j+1)^8 ≠ v^2) _ _ sq)

/-- The ramified cover with even u has a second binary octic, with a
different coefficient at 2. The other possible distribution of the factors
2 and 3 is impossible modulo 16. -/
theorem even_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (heven : 2 ∣ u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v) (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=2*(s*t) ∧ v^2=s^8+3888*t^8 := by
  obtain ⟨k,hk⟩ := heven
  have hku : k ∣ u := hk ▸ dvd_mul_left _ _
  have hvodd : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ⟨k,hk⟩ (even_iff_two_dvd.mp e)) hc
  have hd2 : 2 ∣ d := by
    apply Nat.prime_two.dvd_of_dvd_pow (n:=2)
    have evenU : 2 ∣ 243*u^8 := dvd_mul_of_dvd_right (dvd_pow (show 2 ∣ u from ⟨k,hk⟩) (by decide)) 243
    exact (Nat.dvd_add_left evenU).mp (eqn ▸ show 2 ∣ 4*v^4 from ⟨2*v^4,by ring⟩)
  obtain ⟨W,hW⟩ := hd2
  have hQ : v^4=W^2+15552*k^8 := by rw [hk,hW] at eqn; nlinarith
  have Wodd : Odd W := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have two : 2 ∣ W^2 := dvd_pow (even_iff_two_dvd.mp e) (by decide)
    have fac : 2 ∣ 15552*k^8 := ⟨7776*k^8,by ring⟩
    exact (hvodd.pow (n:=4)).not_two_dvd_nat (hQ ▸ dvd_add two fac)
  have le : W ≤ v^2 := by
    by_contra! lt
    have hlt := Nat.pow_lt_pow_left lt (by decide : (2:ℕ)≠0)
    rw [← pow_mul] at hlt
    change v^4<W^2 at hlt
    omega
  have odd1 := Nat.odd_iff.mp Wodd
  have odd2 := Nat.odd_iff.mp (hvodd.pow (n:=2))
  have evenGap : 2 ∣ v^2-W := by omega
  obtain ⟨L,hL⟩ := evenGap
  let R := L+W
  have sum : L+R=v^2 := by dsimp [R]; omega
  have prod : L*R=3888*k^8 := by dsimp [R]; dsimp [R] at sum; nlinarith [congrArg (fun n : ℕ => n^2) sum]
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hqL,hqR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hqv := hq.dvd_of_dvd_pow (sum ▸ dvd_add hqL hqR : q ∣ v^2)
    have hd : q ∣ 3888*k^8 := prod ▸ dvd_mul_of_dvd_left hqL R
    rcases hq.dvd_mul.mp hd with h3888 | hqk
    · change q ∣ 2^4*3^5 at h3888
      rcases hq.dvd_mul.mp h3888 with h2 | h3'
      · have qt := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        exact hvodd.not_two_dvd_nat (qt ▸ hqv)
      · have qt := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h3')
        exact h3 (qt ▸ hqv)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,(hq.dvd_of_dvd_pow hqk).trans hku,hqv⟩) hc
  have found : ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
    by_cases hO : Odd R
    · exact even_twisted_octic_factors cop hO prod sum
    · have oddR : ¬R%2=1 := fun h => hO (Nat.odd_iff.mpr h)
      have oddL : Odd L := Nat.odd_iff.mpr (by omega)
      exact even_twisted_octic_factors cop.symm oddL ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
  obtain ⟨s,t,copST,hk',octic⟩ := found
  have pos : 0<s ∧ 0<t := by
    constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
  exact ⟨s,t,pos.1,pos.2,copST,hk ▸ hk' ▸ rfl,octic⟩

end BealLayers

namespace BealLayers

private theorem unramified_quartic_conic {u v d : ℕ} (hd : 0<d) (hu : Odd u)
    (h3 : ¬ 3 ∣ u) (hc : u.Coprime v) (he : 4*v^4=u^8+3*d^2) :
    ∃ P Q : ℕ, Odd P ∧ Odd Q ∧ ¬ 3 ∣ P ∧ P.Coprime (u^2) ∧
      P^2+2*(u^2)^2=3*Q^2 ∧ P^2+(u^2)^2=2*v^2 := by
  have lt : u^4<2*v^2 := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    nlinarith [Nat.pow_pos hd (n:=2)]
  let L := 2*v^2-u^4
  let R := 2*v^2+u^4
  have sub : L+u^4=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have diff : L+2*u^4=R := by dsimp [R]; omega
  have prod : L*R=3*d^2 := by
    dsimp [R]
    nlinarith [congrArg (fun z : ℕ => z*(2*v^2+u^4)) sub]
  have rOdd : Odd R := by
    obtain ⟨n,hn⟩ := hu.pow (n:=4)
    exact ⟨v^2+n,by dsimp [R]; omega⟩
  have cp : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have d1 := sum ▸ dvd_add hL hR
    have d2 := (Nat.dvd_add_iff_right hL).mpr (diff ▸ hR)
    have q2 : ¬ q ∣ 2 := fun h => rOdd.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hR)
    have q4 : ¬ q ∣ 4 := fun h => q2 (hq.dvd_of_dvd_pow (n:=2) h)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d2).resolve_left q2),
      hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d1).resolve_left q4)⟩) hc
  have u0 : (u:ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h3
  have u4 := (by decide : ∀ z : ZMod 3, z≠0 → z^4=1) _ u0
  have v0 : (v:ZMod 3) ≠ 0 := by
    intro ez
    have e := congrArg (fun z : ℕ => (z:ZMod 3)) he
    push_cast at e
    rw [ez,show (3:ZMod 3)=0 by decide,zero_mul,add_zero] at e
    exact u0 (by simpa using e.symm)
  have v2 := (by decide : ∀ z : ZMod 3, z≠0 → z^2=1) _ v0
  have r3 : 3 ∣ R := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [R]; push_cast; rw [u4,v2]; decide
  obtain ⟨G,hG⟩ := r3
  have cop : L.Coprime G := cp.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have fac : L*G=d^2 := by rw [hG] at prod; nlinarith
  obtain ⟨P,hP⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) fac
  obtain ⟨Q,hQ⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    ((mul_comm ..).trans fac)
  have Rq : R=3*Q^2 := hG.trans (congrArg (fun z : ℕ => 3*z) hQ)
  have pOdd : Odd P := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have dL : 2 ∣ L := hP ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)
    exact (hu.pow (n:=4)).not_two_dvd_nat ((Nat.dvd_add_iff_right dL).mpr (sub ▸ dvd_mul_right 2 _))
  have qOdd : Odd Q := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact rOdd.not_two_dvd_nat (Rq ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 3)
  have p3 : ¬ 3 ∣ P := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
    (hP ▸ dvd_pow h (by decide)) (Rq ▸ dvd_mul_right 3 _)) cp
  have pcu : P.Coprime u := by
    by_contra h
    obtain ⟨q,hq,hp,hh⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sub ▸ dvd_add (hP ▸ dvd_pow hp (by decide)) (dvd_pow hh (by decide : (4:ℕ)≠0))
    have q2 : ¬ q ∣ 2 := fun h => hu.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hh)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hh,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hd).resolve_left q2)⟩) hc
  refine ⟨P,Q,pOdd,qOdd,p3,pcu.pow_right 2,?_,?_⟩
  · rw [← hP, ← Rq]; nlinarith
  · rw [← hP]; nlinarith

end BealLayers

namespace BealLayers

private theorem odd_fourth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^4=1 := by
  obtain ⟨j,hj⟩ := h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z+1)^4=1) _

private theorem odd_eighth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^8=1 := by
  rw [show (8:ℕ)=4*2 by decide,pow_mul,odd_fourth_mod16 h,one_pow]

private theorem even_eighth_mod16 {w : ℕ} (h : Even w) : (w:ZMod 16)^8=0 := by
  obtain ⟨j,hj⟩ := even_iff_two_dvd.mp h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z)^8=0) _

private theorem same_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 972*m^8+s^4=n^8 ∨ n^8+s^4=972*m^8) :
    s^4+972*m^8=n^8 ∧ Even m := by
  rcases h with h | h
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have mo := Nat.not_even_iff_odd.mp ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 mo,odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact (by decide : ¬((972:ZMod 16)*1+1=1)) e
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 1+1≠972*w^8) _ e)

private theorem split_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 4*m^8+s^4=243*n^8 ∨ 243*n^8+s^4=4*m^8) :
    s^4+243*n^8=4*m^8 ∧ Odd m := by
  rcases h with h | h
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 4*w^8+1≠243*1) _ e)
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so,even_eighth_mod16 (Nat.not_odd_iff_even.mp ne)] at e
    exact (by decide : ¬((243:ZMod 16)*1+1=4*0)) e

/-- Splitting (v−s⁴)/2 and (v+s⁴)/2 gives two exclusive orientations.
Each retains t=mn, the coprime factors, the parity of both roots, and v. -/
theorem even_ramified_octic_second_split {s t v : ℕ} (ts : 0<t) (so : Odd s)
    (sv : s.Coprime v) (eqn : v^2=s^8+3888*t^8) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ t=m*n ∧ Odd n ∧
      ((Even m ∧ ¬ 3 ∣ n ∧ s^4+972*m^8=n^8 ∧ v=n^8+972*m^8) ∨
       (Odd m ∧ ¬ 3 ∣ m ∧ s^4+243*n^8=4*m^8 ∧ v=4*m^8+243*n^8)) := by
  have lt : s^4<v := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos ts (n:=8)
    nlinarith
  have vo : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have hd := dvd_pow (even_iff_two_dvd.mp e) (by decide : (2:ℕ)≠0)
    have hd' : 2 ∣ 3888*t^8 := ⟨1944*t^8,by ring⟩
    exact (so.pow (n:=8)).not_two_dvd_nat ((Nat.dvd_add_left hd').mp (eqn ▸ hd))
  have o := Nat.odd_iff.mp vo
  have os := Nat.odd_iff.mp (so.pow (n:=4))
  obtain ⟨L,hL⟩ := (show 2 ∣ v-s^4 by omega)
  let R := L+s^4
  have sum : L+R=v := by dsimp [R]; omega
  have mul : L*R=972*t^8 := by dsimp [R] at sum ⊢; rw [←sum] at eqn; nlinarith
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hl,hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hl).mpr hr),sum ▸ dvd_add hl hr⟩) sv
  obtain ⟨E,O,co,hO,prod,total,dirs⟩ : ∃ E O : ℕ, E.Coprime O ∧ Odd O ∧
      E*O=972*t^8 ∧ E+O=v ∧ (E+s^4=O ∨ O+s^4=E) := by
    by_cases oddR : Odd R
    · exact ⟨L,R,cop,oddR,mul,sum,Or.inl rfl⟩
    · have eo := mt Nat.odd_iff.mpr oddR
      exact ⟨R,L,cop.symm,Nat.odd_iff.mpr (by omega),(mul_comm ..).trans mul,
        (add_comm ..).trans sum,Or.inr rfl⟩
  have cop4 : (4:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hO.not_two_dvd_nat).pow_left 2
  obtain ⟨W,hW⟩ := cop4.dvd_of_dvd_mul_right
    (prod ▸ show 4 ∣ 972*t^8 from ⟨243*t^8,by ring⟩)
  have cp := co.coprime_dvd_left (hW ▸ dvd_mul_left _ _ : W ∣ E)
  have fac : W*O=243*t^8 := by rw [hW] at prod; nlinarith
  by_cases h3 : 3 ∣ W
  · have n3 : ¬3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) cp
    obtain ⟨n,m,On,Wm,tnm,nm⟩ := three_twisted_octics cp.symm n3 ((mul_comm ..).trans fac)
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide))
    have Em : E=972*m^8 := by rw [hW,Wm]; ring
    rw [Em,On] at dirs total
    have orien := same_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,nm.symm,tnm.trans (mul_comm ..),no,Or.inl ⟨orien.2,
      fun d => n3 (On ▸ dvd_pow d (by decide)),orien.1,by omega⟩⟩
  · obtain ⟨m,n,Wm,On,tmn,mn⟩ := three_twisted_octics cp h3 fac
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    have Em : E=4*m^8 := hW.trans (congrArg (fun n => 4*n) Wm)
    rw [Em,On] at dirs total
    have orien := split_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,mn,tmn,no,Or.inr ⟨orien.2,
      fun d => h3 (Wm ▸ dvd_pow d (by decide)),orien.1,total.symm⟩⟩

end BealLayers


namespace BealLayers

private theorem diagonal_split_octics {L R N:ℕ} (hc:L.Coprime R)
    (h3:¬3∣L) (he:L*R=243*N^8) :
    ∃ a b:ℕ, L=a^8 ∧ R=243*b^8 ∧ N=a*b ∧ a.Coprime b := by
  have hp := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 5
  have hd : 243 ∣ R := hp.dvd_of_dvd_mul_left (he ▸ dvd_mul_right 243 _)
  obtain ⟨t,ht⟩ := hd
  have hct := hc.coprime_dvd_right (ht ▸ dvd_mul_left t 243)
  have h : L*t=N^8 := by rw [ht] at he; nlinarith
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hct.gcd_eq_one) h
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hct.symm.gcd_eq_one)
    ((mul_comm ..).trans h)
  refine ⟨a,b,ha,by rw [ht,hb],?_,?_⟩
  · apply (Nat.pow_left_inj (by decide : (8:ℕ)≠0)).mp
    rw [mul_pow,←ha,←hb,h]
  · rwa [ha,hb,Nat.coprime_pow_left_iff (by decide : 0<8),
      Nat.coprime_pow_right_iff (by decide : 0<8)] at hct

private theorem diagonal_double_split {A M N:ℕ} (hN:0<N) (hmn:M.Coprime N)
    (ho:Odd A) (hm3:¬3∣M) (ha3:¬3∣A) (he:A^4+243*N^8=4*M^4) :
    ∃ a b:ℕ, a.Coprime b ∧ N=a*b ∧ a^8+A^2=2*M^2 ∧ 2*M^2+A^2=243*b^8 := by
  have hlt : A^2<2*M^2 := by
    by_contra! h
    have hz := Nat.pow_le_pow_left h 2
    nlinarith only [he,hz,Nat.pow_pos (n:=8) hN]
  have hac : A.Coprime M := by
    apply Nat.coprime_of_dvd
    intro q hq hA hM
    have hrr : q∣4*M^4 := dvd_mul_of_dvd_right (dvd_pow hM (by decide)) 4
    have hh := (Nat.dvd_add_right (dvd_pow hA (by decide : (4:ℕ)≠0))).mp (he ▸ hrr)
    rcases hq.dvd_mul.mp hh with hq3|hqn
    · have hd := hq.dvd_of_dvd_pow (show q∣3^5 from hq3)
      exact hm3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd ▸ hM)
    · exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hM (hq.dvd_of_dvd_pow hqn)) hmn
  let L := 2*M^2-A^2
  let R := 2*M^2+A^2
  have hL : L+A^2=2*M^2 := Nat.sub_add_cancel hlt.le
  have hR : R=2*M^2+A^2 := rfl
  have prod : L*R=243*N^8 := by
    rw [hR]; nlinarith only [he,congrArg (fun t:ℕ => t*(2*M^2+A^2)) hL]
  have oddL : ¬2∣L := by have hh := (ho.pow (n:=2)).not_two_dvd_nat; omega
  have cop : L.Coprime R := by
    apply Nat.coprime_of_dvd
    intro q hq hqL hqR
    have q2 : ¬q∣2 := fun h => oddL ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hqL)
    have d : q ∣ 2*A^2 := by
      have dif : R-L=2*A^2 := by omega
      exact dif ▸ Nat.dvd_sub hqR hqL
    have su : q ∣ 4*M^2 := by
      have sum : L+R=4*M^2 := by omega
      exact sum ▸ dvd_add hqL hqR
    have qA := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d).resolve_left q2)
    have qM := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp su).resolve_left (fun h => q2
      (hq.dvd_of_dvd_pow (show q∣2^2 from h))))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qA qM) hac
  have left3 : ¬3∣L := by
    intro hd
    have hZ := congrArg (fun t:ℕ => (t:ZMod 3)) hL
    push_cast at hZ
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add] at hZ
    have hAm : (A:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ 3).mp ha3
    have hMm : (M:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ 3).mp hm3
    exact (by decide : ∀ a m : ZMod 3, a≠0 → m≠0 → a^2 ≠ 2*m^2) _ _ hAm hMm hZ
  obtain ⟨a,b,ha,hb,hn,hc⟩ := diagonal_split_octics cop left3 prod
  exact ⟨a,b,hc,hn,by omega,by omega⟩

private theorem diagonal_mod_seventeen {a c d m : ℕ} (cd:c.Coprime d)
    (h1:c^8+243*d^8=4*m^2) (h2:2*a^4+c^8=243*d^8) : False := by
  have hX := congrArg (fun t:ℕ => (t:ZMod 17)) h1
  have hY := congrArg (fun t:ℕ => (t:ZMod 17)) h2
  push_cast at hX hY
  have h8 : ∀ z:ZMod 17, z^8=0 ∨ z^8=1 ∨ z^8= -1 := by decide
  have hc8 := h8 c
  have hd8 := h8 d
  rcases hc8 with hc|hc|hc <;> rcases hd8 with hd|hd|hd <;> rw [hc,hd] at hX hY
  · have zer : ∀ z:ZMod 17, z^8=0 → z=0 := by decide
    have hc' : 17∣c := (ZMod.natCast_eq_zero_iff _ _).mp (zer _ hc)
    have hd' : 17∣d := (ZMod.natCast_eq_zero_iff _ _).mp (zer _ hd)
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<17) hc' hd') cd
  all_goals first
    | exact (by decide : ∀ w:ZMod 17, _ ≠ 4*w^2) _ hX
    | exact (by decide : ∀ w:ZMod 17, 2*w^4+_ ≠ _) _ hY

/-- The ramified diagonal cover of the primitive cubic/quartic/cubic
signature is empty. Two coprime splittings produce incompatible eighth,
fourth and square residues modulo seventeen. -/
theorem ramified_diagonal_impossible {s m n : ℕ} (hn : 0<n) (hmn : m.Coprime n)
    (hs : Odd s) (hm3 : ¬ 3 ∣ m) (hs3 : ¬ 3 ∣ s) :
    s^4 + 3*(3*n^2)^4 ≠ 4*(m^2)^4 := by
  intro h
  have he : s^4+243*n^8=4*(m^2)^4 := by nlinarith only [h]
  obtain ⟨a,b,hab,hnab,hsub,hadd⟩ := diagonal_double_split hn (hmn.pow_left 2) hs
    (fun h => hm3 (Nat.prime_three.dvd_of_dvd_pow h)) hs3 he
  have hb : 0<b := by
    by_contra! hz
    have hh : b=0 := by omega
    rw [hh,mul_zero] at hnab
    omega
  have haodd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro hv
    have hd := dvd_pow (even_iff_two_dvd.mp hv) (by decide : (8:ℕ)≠0)
    exact (hs.pow (n:=2)).not_two_dvd_nat (by omega)
  have ha3 : ¬3∣a := by
    intro ha
    have hL := congrArg (fun t:ℕ => (t:ZMod 3)) hsub
    push_cast at hL
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr ha,zero_pow (by decide),zero_add] at hL
    have m0 := mt (ZMod.natCast_eq_zero_iff m 3).mp hm3
    have s0 := mt (ZMod.natCast_eq_zero_iff s 3).mp hs3
    exact (by decide : ∀ S M:ZMod 3, S≠0 → M≠0 → S^2 ≠ 2*(M^2)^2) _ _ s0 m0 hL
  have hh : (a^2)^4+243*b^8=4*m^4 := by nlinarith only [hsub,hadd]
  obtain ⟨c,d,hcd,_,hminus,hplus⟩ := diagonal_double_split hb
    (hmn.coprime_dvd_right (hnab ▸ dvd_mul_left b a)) (haodd.pow (n:=2)) hm3
    (fun h => ha3 (Nat.prime_three.dvd_of_dvd_pow h)) hh
  exact diagonal_mod_seventeen hcd (by nlinarith only [hminus,hplus])
    (by nlinarith only [hminus,hplus])

end BealLayers


namespace BealLayers

private theorem conic_split_three {a b c:ℕ} (hc:a.Coprime b) (he:a*b=3*c^2)
    (h3:3∣b) : ∃ s t:ℕ, a=s^2 ∧ b=3*t^2 := by
  obtain ⟨b',hb⟩ := h3
  have hcop := hc.coprime_dvd_right (hb ▸ dvd_mul_left b' 3)
  have h : a*b'=c^2 := by rw [hb] at he; nlinarith
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) h
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans h)
  exact ⟨s,t,hs,by rw [hb,ht]⟩

private theorem square_conic_three_factors {P u v Q:ℕ} (hu:0<u) (hodd:Odd P)
    (hc:P.Coprime (u^2)) (h1:P^2+2*(u^2)^2=3*Q^2) (h2:P^2+(u^2)^2=2*v^2) :
    ∃ a b:ℕ, 0<b ∧ 4*v=3*a^2+b^2 ∧ (2*P+b^2=3*a^2 ∨ 2*P+3*a^2=b^2) := by
  have hlt : P<2*v := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    nlinarith only [hp,h2,Nat.pow_pos (n:=4) hu,Nat.zero_le (v^2)]
  let L := 2*v-P
  let R := 2*v+P
  have hL : L+P=2*v := Nat.sub_add_cancel hlt.le
  have hR : R=2*v+P := rfl
  have hd : R-L=2*P := by omega
  have hs : L+R=4*v := by omega
  have hpv : P.Coprime v := by
    apply Nat.coprime_of_dvd
    intro q hq hp hv
    have hrr : q∣2*v^2 := dvd_mul_of_dvd_right (dvd_pow hv (by decide)) 2
    have hU := (Nat.dvd_add_right (dvd_pow hp (by decide : (2:ℕ)≠0))).mp (h2 ▸ hrr)
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hp (hq.dvd_of_dvd_pow hU)) hc
  have cop : L.Coprime R := by
    apply Nat.coprime_of_dvd
    intro q hq hqL hqR
    have hLo : ¬2∣L := by have ho := hodd.not_two_dvd_nat; omega
    have q2 : ¬q∣2 := fun h => hLo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hqL)
    have qP := (hq.dvd_mul.mp (hd ▸ Nat.dvd_sub hqR hqL)).resolve_left q2
    have qv := (hq.dvd_mul.mp (hs ▸ dvd_add hqL hqR)).resolve_left
      (fun h => q2 (hq.dvd_of_dvd_pow (show q∣2^2 from h)))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qP qv) hpv
  have prod : L*R=3*Q^2 := by
    rw [hR]; nlinarith only [h1,h2,congrArg (fun t:ℕ => t*(2*v+P)) hL]
  have h3 := Nat.prime_three.dvd_mul.mp (show 3∣L*R from prod ▸ dvd_mul_right _ _)
  rcases h3 with h3|h3
  · obtain ⟨b,a,hb,ha⟩ := conic_split_three cop.symm ((mul_comm ..).trans prod) h3
    refine ⟨a,b,?_,by omega,Or.inr (by omega)⟩
    by_contra! hb0; have : b=0 := by omega
    rw [this] at hb; norm_num at hb; omega
  · obtain ⟨b,a,hb,ha⟩ := conic_split_three cop prod h3
    refine ⟨a,b,?_,by omega,Or.inl (by omega)⟩
    by_contra! hb0; have : b=0 := by omega
    rw [this] at hb; norm_num at hb; omega

/-- On the primitive intersection of the two conics, a square in the
middle coordinate forces the diagonal. This homogenizes Meyl's
factorization and uses Fermat's theorem on two fourth powers and a square. -/
theorem unramified_square_conic_rigid {P u v Q:ℕ} (hu:0<u) (hodd:Odd P)
    (hc:P.Coprime (u^2)) (h1:P^2+2*(u^2)^2=3*Q^2) (h2:P^2+(u^2)^2=2*v^2) :
    v=u^2 := by
  obtain ⟨a,b,hb,hs,hd⟩ := square_conic_three_factors hu hodd hc h1 h2
  have hdisc : (3*(a:ℤ)^2-3*(b:ℤ)^2)^2=8*((b:ℤ)^4-(u:ℤ)^4) := by
    have norm : (P:ℤ)^2+((u:ℤ)^2)^2=2*(v:ℤ)^2 := by exact_mod_cast h2
    have sum : 4*(v:ℤ)=3*(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast hs
    have hh := congrArg (fun t:ℤ => t^2) sum
    rcases hd with hd|hd
    · have m : 2*(P:ℤ)+(b:ℤ)^2=3*(a:ℤ)^2 := by exact_mod_cast hd
      have diff : 2*(P:ℤ)=3*(a:ℤ)^2-(b:ℤ)^2 := by linarith only [m]
      have d := congrArg (fun t:ℤ => t^2) diff
      linarith only [norm,hh,d]
    · have m : 2*(P:ℤ)+3*(a:ℤ)^2=(b:ℤ)^2 := by exact_mod_cast hd
      have diff : 2*(P:ℤ)=(b:ℤ)^2-3*(a:ℤ)^2 := by linarith only [m]
      have d := congrArg (fun t:ℤ => t^2) diff
      linarith only [norm,hh,d]
  let T := 3*(a:ℤ)^2-3*(b:ℤ)^2
  have hT : T^2=8*((b:ℤ)^4-(u:ℤ)^4) := hdisc
  have flt : T^4+(4*(b:ℤ)*u)^4=(8*((b:ℤ)^4+(u:ℤ)^4))^2 := by
    rw [show T^4=(T^2)^2 by ring,hT]; ring
  have hzero : T=0 := by by_contra hz; exact not_fermat_42 hz (by positivity) flt
  have ab : a^2=b^2 := by
    have ht : (a:ℤ)^2=(b:ℤ)^2 := by dsimp [T] at hzero; linarith only [hzero]
    exact_mod_cast ht
  have ub : b^4=u^4 := by
    rw [hzero] at hT
    have ht : (b:ℤ)^4=(u:ℤ)^4 := by linarith only [hT]
    exact_mod_cast ht
  have bu := (Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp ub
  rw [ab,bu] at hs
  omega

end BealLayers


namespace BealLayers

/-- The primitive odd unramified cover has just the diagonal possibility.
This formulation applies to either sign of the lower cube. -/
theorem unramified_quartic_cover_rigid {u v d:ℕ} (hu:0<u) (hd:0<d) (uo:Odd u)
    (u3:¬3∣u) (co:u.Coprime v) (eq:4*v^4=u^8+3*d^2) : d=u^4 := by
  obtain ⟨P,Q,Po,_,_,Cop,conic,norm⟩ := unramified_quartic_conic hd uo u3 co eq
  have vEq := unramified_square_conic_rigid hu Po Cop conic norm
  rw [vEq] at eq
  have dsq : d^2=(u^4)^2 := by nlinarith only [eq]
  exact (Nat.pow_left_inj (by decide : (2:ℕ)≠0)).mp dsq

/-- The primitive ramified octic cover is empty for every value of d. -/
theorem ramified_quartic_cover_empty {u v d:ℕ} (hu:0<u) (v3:¬3∣v)
    (co:u.Coprime v) : 4*v^4≠d^2+243*u^8 := by
  intro eqn
  rcases Nat.even_or_odd u with ue|uo
  · have ud := even_iff_two_dvd.mp ue
    obtain ⟨s,t,hs,ht,_,uk,oct⟩ := even_ramified_cube_gap_octic hu ud v3 co eqn
    have sv : s.Coprime v := co.coprime_dvd_left
      (uk ▸ dvd_mul_of_dvd_right (dvd_mul_right s t) 2)
    have vo := Nat.not_even_iff_odd.mp (fun e : Even v =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ud (even_iff_two_dvd.mp e)) co)
    have so : Odd s := by
      apply Nat.not_even_iff_odd.mp
      intro e
      have dd := dvd_pow (even_iff_two_dvd.mp e) (by decide : (8:ℕ)≠0)
      exact (vo.pow (n:=2)).not_two_dvd_nat
        (oct ▸ dvd_add dd (show 2∣3888*t^8 from ⟨1944*t^8,by ring⟩))
    have s3 : ¬3∣s := by
      intro h
      apply v3 (Nat.prime_three.dvd_of_dvd_pow (n:=2) ?_)
      exact oct ▸ dvd_add (dvd_pow h (by decide)) (show 3∣3888*t^8 from ⟨1296*t^8,by ring⟩)
    obtain ⟨m,n,mp,np,mn,_,_,left|right⟩ := even_ramified_octic_second_split ht so sv oct
    · obtain ⟨_,_,h,_⟩ := left
      exact no_three_square_between_quartics (x:=n^2) (y:=s) (z:=18*m^4)
        (by positivity) hs (by positivity) (by nlinarith only [h])
    · obtain ⟨_,m3,h,_⟩ := right
      exact ramified_diagonal_impossible np mn so m3 s3 (by nlinarith only [h])
  · obtain ⟨s,t,_,_,_,ust,oct,_⟩ := odd_ramified_cube_gap_octic hu uo v3 co eqn
    rw [ust] at uo
    obtain ⟨so,hto⟩ := Nat.odd_mul.mp uo
    obtain ⟨j,hj⟩ := so
    obtain ⟨k,hk⟩ := hto
    have h := congrArg (fun n:ℕ => (n:ZMod 32)) oct
    rw [hj,hk] at h; push_cast at h
    have odd8 : ∀ t:ZMod 32, (2*t+1)^8=1 := by decide
    rw [odd8,odd8] at h
    exact (by decide : ∀ z:ZMod 32, z^2≠1+243*1) _ h

/-- Primitive positive cubes cannot differ by a fourth power. -/
theorem primitive_cubic_quartic_difference {a b c:ℕ} (ha:0<a) (hb:0<b) (co:a.Coprime c) :
    a^3+b^4≠c^3 := by
  intro eqn
  have ac : a<c := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    have hp := Nat.pow_pos (n:=4) hb
    omega
  obtain ⟨u,v,hu,_,uv,⟨uo,u3,gap,curve,_⟩|⟨v3,_,curve,_⟩⟩ :=
    (cube_gap_quartic_covers_iff hb ac co).mp eqn
  · have r := unramified_quartic_cover_rigid hu (by omega) uo u3 uv curve
    omega
  · exact ramified_quartic_cover_empty hu v3 uv curve

end BealLayers



/-! Descent for the positive sum-of-two-cubes chamber. The two factors
are s=a+b and F=a²−ab+b²; using b=a+d keeps every calculation in ℕ. -/

namespace BealLayers

private theorem sum_fourth_factor {s f c : ℕ} (hc : s.Coprime f) (eq : s*f=c^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ c=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) eq
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one)
    ((mul_comm ..).trans eq)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp ?_⟩
  rw [mul_pow,←hu,←hv,eq]

set_option maxHeartbeats 1500000 in
/-- For strictly ordered positive inputs, a primitive fourth power
equal to a sum of cubes produces the same two quartic covers as the
difference-of-cubes chamber. Here d=b−a and s=a+b. -/
theorem cube_sum_quartic_covers {a b c : ℕ} (ha : 0<a) (ab : a<b) (cop : a.Coprime b)
    (eq : a^3+b^3=c^4) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u.Coprime v ∧
      ((Odd u ∧ ¬3∣u ∧ a+b=u^4 ∧ 4*v^4=u^8+3*(b-a)^2 ∧ c=u*v) ∨
       (¬3∣v ∧ a+b=27*u^4 ∧ 4*v^4=(b-a)^2+243*u^8 ∧ c=3*u*v)) := by
  let d := b-a
  let s := a+b
  let F := a^2+a*d+d^2
  have bd : b=a+d := by dsimp [d]; omega
  have hd : 0<d := Nat.sub_pos_of_lt ab
  have hs : 0<s := by dsimp [s]; omega
  have hc : 0<c := by
    by_contra! h
    have hh := Nat.pow_pos ha (n:=3)
    rw [show c=0 by omega] at eq; simp at eq; omega
  have sf : s*F=c^4 := by
    dsimp [s,F]; rw [bd] at eq ⊢; nlinarith
  have rel : F+3*a*s=3*a^2+s^2 := by dsimp [s,F]; rw [bd]; ring
  have cv : 4*F=s^2+3*d^2 := by dsimp [s,F]; rw [bd]; ring
  have ac : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,(Nat.dvd_add_iff_right hqa).mpr hqs⟩) cop
  have shared (q : ℕ) (hq : q.Prime) (hqs : q∣s) (hqf : q∣F) : q=3 := by
    have ht : q∣3*a^2+s^2 := rel ▸ dvd_add hqf (dvd_mul_of_dvd_right hqs _)
    have tmp := (Nat.dvd_add_left (dvd_pow hqs (by decide : (2:ℕ)≠0))).mp ht
    rcases hq.dvd_mul.mp tmp with q3|qa
    · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp q3
    · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq.dvd_of_dvd_pow qa,hqs⟩) ac)
  by_cases h3 : 3∣s
  · obtain ⟨k,hk⟩ := h3
    have h3s : 3∣s := ⟨k,hk⟩
    have h3f : 3∣F := by
      have hdiv : 3∣3*a^2+s^2 := dvd_add (dvd_mul_right _ _) (dvd_pow h3s (by decide))
      rw [←rel] at hdiv
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h3s (3*a))).mp hdiv
    obtain ⟨G,hG⟩ := h3f
    have hrel : G+3*a*k=a^2+3*k^2 := by rw [hk,hG] at rel; nlinarith
    have n3 : ¬3∣G := by
      intro dd
      have hg : 3∣a^2+3*k^2 := hrel ▸ dvd_add dd (show 3∣3*a*k from ⟨a*k,by ring⟩)
      have qa := (by decide : Nat.Prime 3).dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_right _ _)).mp hg)
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) qa h3s) ac
    have cp : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply n3
      have q3 : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hqt|hqs
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqt
        · exact shared q hq hqs (hG ▸ dvd_mul_of_dvd_right hqg _)
      exact q3 ▸ hqg
    have fac : (3*s)*G=c^4 := by rw [←sf,hG]; ring
    obtain ⟨U,v,hU,hv,hc'⟩ := sum_fourth_factor cp fac
    obtain ⟨u,hu⟩ := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hU ▸ dvd_mul_right 3 s)
    have su : s=27*u^4 := by rw [hu] at hU; nlinarith
    have pos : 0<u ∧ 0<v := by
      rw [hu] at hc'
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    have co : u.Coprime v := by
      rw [hU,hv] at cp
      have cp'' : U.Coprime v := by
        simpa only [Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] using cp
      exact cp''.coprime_dvd_left (hu ▸ dvd_mul_left _ _)
    refine ⟨u,v,pos.1,pos.2,co,Or.inr ⟨fun h => n3 (hv ▸ dvd_pow h (by decide)),su,?_,?_⟩⟩
    · change 4*v^4=d^2+243*u^8
      rw [su,hG,hv] at cv; nlinarith
    · rw [hc',hu]
  · have cp : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared q hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hc'⟩ := sum_fourth_factor cp sf
    have n3 : ¬3∣u := fun h => h3 (hu ▸ dvd_pow h (by decide))
    have co : u.Coprime v := by
      rw [hu,hv] at cp
      simpa only [Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] using cp
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    have curve : 4*v^4=u^8+3*d^2 := by rw [hu,hv] at cv; nlinarith
    have uo : Odd u := by
      apply Nat.not_even_iff_odd.mp
      intro ev
      obtain ⟨k,hk⟩ := even_iff_two_dvd.mp ev
      have eu : 2∣u := ⟨k,hk⟩
      have vo : Odd v := Nat.not_even_iff_odd.mp (fun e =>
        (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) eu (even_iff_two_dvd.mp e)) co)
      have es : 2∣s := hu ▸ dvd_pow eu (by decide)
      have ed : 2∣d := by
        have hsd : s=2*a+d := by dsimp [s]; rw [bd]; ring
        exact (Nat.dvd_add_iff_right (dvd_mul_right 2 a)).mpr (hsd ▸ es)
      obtain ⟨t,ht⟩ := ed
      have tpos : 0<t := by omega
      apply no_even_unramified_quartic_cover tpos
        (co.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo (fun h => n3 (hk ▸ dvd_mul_of_dvd_right h 2))
      rw [ht,hk] at curve; nlinarith
    exact ⟨u,v,pos.1,pos.2,co,Or.inl ⟨uo,n3,hu,curve,hc'⟩⟩

end BealLayers

namespace BealLayers

private theorem ordered_cube_sum_impossible {a b c : ℕ} (ha : 0<a) (ab : a<b)
    (cop : a.Coprime b) : a^3+b^3≠c^4 := by
  intro h
  obtain ⟨u,v,hu,_,uv,⟨uo,u3,s,curve,_⟩|⟨v3,_,curve,_⟩⟩ := cube_sum_quartic_covers ha ab cop h
  · have d := unramified_quartic_cover_rigid hu (Nat.sub_pos_of_lt ab) uo u3 uv curve
    omega
  · exact ramified_quartic_cover_empty hu v3 uv curve

/-- A fourth power cannot be the sum of two positive coprime cubes. -/
theorem primitive_cubic_quartic_sum {a b c : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) :
    a^3+b^3≠c^4 := by
  rcases lt_trichotomy a b with ab|rfl|ba
  · exact ordered_cube_sum_impossible ha ab cop
  · have one : a=1 := by simpa using cop
    subst a
    intro h
    norm_num at h
    by_cases hc : 2≤c
    · have cl := Nat.pow_le_pow_left hc 4; norm_num at cl; omega
    · interval_cases c <;> norm_num at h
  · rw [add_comm]; exact ordered_cube_sum_impossible hb ba cop.symm

/-- All primitive signed integer solutions of x³+y³=z⁴ have a zero coordinate. -/
theorem signed_primitive_cubic_quartic {x y z : ℤ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (cop : x.natAbs.Coprime y.natAbs) : x^3+y^3≠z^4 := by
  intro eqn
  have pos (t : ℤ) (nz : t≠0) : 0<t.natAbs := Int.natAbs_pos.mpr nz
  have sg (t : ℤ) : t=(t.natAbs:ℤ) ∨ t= -(t.natAbs:ℤ) := by omega
  have z4 : z^4=(z.natAbs:ℤ)^4 := by
    rcases sg z with h|h
    · exact congrArg (fun t:ℤ => t^4) h
    · calc
        z^4 = (-(z.natAbs:ℤ))^4 := congrArg (fun t:ℤ => t^4) h
        _ = _ := by ring
  rw [z4] at eqn
  have ax := pos x hx
  have ay := pos y hy
  have az := pos z hz
  rcases sg x with ex|ex <;> rcases sg y with ey|ey <;> rw [ex,ey] at eqn
  · exact primitive_cubic_quartic_sum ax ay cop (by exact_mod_cast eqn)
  · apply primitive_cubic_quartic_difference ay az cop.symm
    exact_mod_cast (show (y.natAbs:ℤ)^3+(z.natAbs:ℤ)^4=(x.natAbs:ℤ)^3 by nlinarith only [eqn])
  · apply primitive_cubic_quartic_difference ax az cop
    exact_mod_cast (show (x.natAbs:ℤ)^3+(z.natAbs:ℤ)^4=(y.natAbs:ℤ)^3 by nlinarith only [eqn])
  · have p : (0:ℤ)<(z.natAbs:ℤ)^4 := by positivity
    have u : (0:ℤ)≤(x.natAbs:ℤ)^3 := by positivity
    have v : (0:ℤ)≤(y.natAbs:ℤ)^3 := by positivity
    nlinarith only [eqn,p,u,v]

end BealLayers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro A B C ha hb hc
  exact BealLayers.primitive_cubic_quartic_sum ha hb hc
