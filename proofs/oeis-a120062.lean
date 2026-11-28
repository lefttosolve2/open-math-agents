import OMAStatements.S_oeis_a120062
import Mathlib

/-!
# OEIS A120062: the longest side of an integer triangle with inradius n is n^4 + 3n^2 + 1

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Put R = n^2 and x = s-a >= y = s-b >= z = s-c > 0, so c = x + y and the inradius equation is xyz =
R(x+y+z). The perimeter is even (otherwise 2x, 2y, 2z are odd while (2x)(2y)(2z) = 4R(a+b+c) is
even), so x, y, z are positive integers. Let d = yz - R; then d*x = R(y+z) > 0, so d >= 1, and d =
R(y+z)/x <= 2R <= K := R(R+1). From (y-1)(z-1) >= 0, y + z <= yz + 1 = R + d + 1, hence x = R(y+z)/d
<= R + K/d and y <= R + d + 1 - z. From (d-1)(K-d) >= 0, d + K/d <= K + 1. Adding, c = x + y <= 2R +
1 - z + d + K/d <= K + 2R + 2 - z <= R^2 + 3R + 1. Attained by x = R(R+2), y = R+1, z = 1, the
triangle (R+2, (R+1)^2, R^2+3R+1).
-/

open OMA.S_oeis_a120062

namespace OMA.A120062Proof

-- The bound after passing to the integral semiperimeter differences.
lemma integer_bound (R x y z : ℤ) (hR : 1 ≤ R)
    (hz : 1 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x)
    (heq : x * y * z = R * (x + y + z)) :
    x + y ≤ R ^ 2 + 3 * R + 1 := by
  let d := y * z - R
  have hy : 1 ≤ y := le_trans hz hyz
  have hx : 1 ≤ x := le_trans hy hxy
  have hdx : d * x = R * (y + z) := by
    dsimp [d]
    nlinarith only [heq]
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d ≤ 0 := by omega
    have hp := mul_nonpos_of_nonpos_of_nonneg hd0 (show 0 ≤ x by omega)
    have hq := mul_pos (show 0 < R by omega) (show 0 < y + z by omega)
    linarith
  have hd2 : d ≤ 2 * R := by
    have hp := mul_nonneg (show 0 ≤ R by omega) (show 0 ≤ 2 * x - (y + z) by omega)
    nlinarith only [hdx, hp, hx]
  have hK : 2 * R ≤ R ^ 2 + R := by
    nlinarith only [hR]
  have hsum : y + z ≤ R + d + 1 := by
    have hp := mul_nonneg (show 0 ≤ y - 1 by omega) (show 0 ≤ z - 1 by omega)
    dsimp [d]
    nlinarith only [hp]
  have hyupper : y ≤ R + d := by omega
  have hscaled : d * (x + y) ≤ R * (R + d + 1) + d * (R + d) := by
    have hp := mul_le_mul_of_nonneg_left hsum (show 0 ≤ R by omega)
    have hq := mul_le_mul_of_nonneg_left hyupper (show 0 ≤ d by omega)
    nlinarith only [hdx, hp, hq]
  have hproduct : 0 ≤ (d - 1) * (R ^ 2 + R - d) :=
    mul_nonneg (by omega) (by omega)
  have hscaled' : d * (x + y) ≤ d * (R ^ 2 + 3 * R + 1) := by
    nlinarith only [hscaled, hproduct]
  by_contra h
  have hp : 0 < d * (x + y - (R ^ 2 + 3 * R + 1)) :=
    mul_pos (by omega) (by omega)
  nlinarith only [hp, hscaled']

-- The three doubled semiperimeter differences have the same parity.
lemma triangle_bound (n a b c : ℕ) (hn : 1 ≤ n)
    (h : HasInradius n a b c) : c ≤ n ^ 4 + 3 * n ^ 2 + 1 := by
  rcases h with ⟨ha, hab, hbc, htri, heq⟩
  let R : ℤ := (n : ℤ) ^ 2
  let u : ℤ := (b : ℤ) + c - a
  let v : ℤ := (a : ℤ) + c - b
  let w : ℤ := (a : ℤ) + b - c
  have hR : 1 ≤ R := by
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    dsimp [R]
    nlinarith only [hn']
  have huv : v ≤ u := by dsimp [u, v]; omega
  have hvw : w ≤ v := by dsimp [v, w]; omega
  have hwpos : 1 ≤ w := by dsimp [w]; omega
  have heq' : u * v * w = 4 * R * (u + v + w) := by
    dsimp [u, v, w, R]
    convert heq using 1
    ring
  have huvmod : u % 2 = v % 2 := by dsimp [u, v]; omega
  have huwmod : u % 2 = w % 2 := by dsimp [u, w]; omega
  have hu0 : u % 2 = 0 := by
    have hm := congrArg (fun t : ℤ => t % 2) heq'
    rcases Int.emod_two_eq_zero_or_one u with hu | hu
    · exact hu
    · have hv : v % 2 = 1 := by omega
      have hw : w % 2 = 1 := by omega
      norm_num [Int.mul_emod, hu, hv, hw] at hm
  have hv0 : v % 2 = 0 := by omega
  have hw0 : w % 2 = 0 := by omega
  let x := u / 2
  let y := v / 2
  let z := w / 2
  have hux : u = 2 * x := by dsimp [x]; omega
  have hvy : v = 2 * y := by dsimp [y]; omega
  have hwz : w = 2 * z := by dsimp [z]; omega
  have hz : 1 ≤ z := by omega
  have hyz : z ≤ y := by omega
  have hxy : y ≤ x := by omega
  have hc : (c : ℤ) = x + y := by
    have hsum : u + v = 2 * (c : ℤ) := by dsimp [u, v]; ring
    omega
  have hxyz : x * y * z = R * (x + y + z) := by
    rw [hux, hvy, hwz] at heq'
    nlinarith only [heq']
  have hbound := integer_bound R x y z hR hz hyz hxy hxyz
  have hc' : (c : ℤ) ≤ (n : ℤ) ^ 4 + 3 * (n : ℤ) ^ 2 + 1 := by
    rw [hc]
    convert hbound using 1
    dsimp [R]
    ring
  exact_mod_cast hc'

lemma attained (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b : ℕ, HasInradius n a b (n ^ 4 + 3 * n ^ 2 + 1) := by
  refine ⟨n ^ 2 + 2, n ^ 4 + 2 * n ^ 2 + 1, ?_⟩
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hn4 : 1 ≤ n ^ 4 := by nlinarith [sq_nonneg (n ^ 2 - 1 : ℤ)]
  refine ⟨by positivity, by omega, by omega, by omega, ?_⟩
  push_cast
  ring

end OMA.A120062Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a120062.main := by
  intro n hn
  exact ⟨OMA.A120062Proof.attained n hn, fun a b c h =>
    OMA.A120062Proof.triangle_bound n a b c hn h⟩
