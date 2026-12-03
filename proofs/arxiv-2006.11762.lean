import OMAStatements.S_arxiv_2006_11762

/-!
The entire algebraic root/interval/Q identity family in arxiv-2006.11762.

Source: Eunhee Jeong, Sanghyuk Lee, Jaehyeon Ryu, "Hermite spectral projection
operator", arXiv:2006.11762v3, Section 3.3, Lemmas 3.11 and 3.12,
https://doi.org/10.48550/arXiv.2006.11762.
Unpublished manuscript according to the author's publication page; refereed
publication of this exact manuscript not verified. It is distinct from
arXiv:2210.03385, "Bounds on the Hermite spectral projection operator".
Statement and definitions: @ignaciobernardo, PR #130477.
Uses: #130477 (definitions only).

Fresh argument/code: set a=norm(x+y), b=norm(x-y). The parallelogram and
polarization identities give 4p=a²-b² and 2s=a²+b². All six clauses then
follow from the proved scalar calculation below. The cleared Q identity
includes zero-denominator cases; the literal quotient uses its explicit guard.
No external proof code is copied. No spectral operator estimate is claimed.
-/

namespace OMA.Tau200611762

 theorem scalar (a b p s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 4 * p = a ^ 2 - b ^ 2) (hs : 2 * s = a ^ 2 + b ^ 2) :
    let t := 2 * p / (s + b * a)
    (p ≠ 0 → t = (s - a * b) / (2 * p) ∧ t ^ 2 - p⁻¹ * s * t + 1 = 0) ∧
    (-1 < t ∧ t < 1) ∧
    1 - t = 2 * b / (a + b) ∧
    1 + t = 2 * a / (a + b) ∧
    ((t - p) ^ 2 - (1 + p ^ 2 - s)) * (b * a + s - 2 * p ^ 2) =
      -(2 * b * a) * (1 + p ^ 2 - s) ∧
    (b * a + s - 2 * p ^ 2 ≠ 0 →
      ((t - p) ^ 2 - (1 + p ^ 2 - s)) =
        -(2 * b * a) / (b * a + s - 2 * p ^ 2) * (1 + p ^ 2 - s)) := by
  dsimp only
  have hab : 0 < a + b := add_pos ha hb
  have hs' : s = (a ^ 2 + b ^ 2) / 2 := by linarith
  have hp' : p = (a ^ 2 - b ^ 2) / 4 := by linarith
  have hden : 0 < s + b * a := by nlinarith [sq_pos_of_pos ha, sq_nonneg b, mul_pos hb ha]
  have ht : 2 * p / (s + b * a) = (a - b) / (a + b) := by
    apply (div_eq_div_iff (ne_of_gt hden) (ne_of_gt hab)).2
    rw [hs', hp']
    ring
  have hclear : (((a - b) / (a + b) - p) ^ 2 - (1 + p ^ 2 - s)) *
      (b * a + s - 2 * p ^ 2) = -(2 * b * a) * (1 + p ^ 2 - s) := by
    rw [hp', hs']
    field_simp [ne_of_gt hab]
    ring
  rw [ht]
  refine ⟨?_, ?_, ?_, ?_, hclear, ?_⟩
  · intro hpn
    constructor
    · apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hpn)).2
      rw [hp', hs']
      field_simp [ne_of_gt hab]
      ring
    · field_simp [hpn, ne_of_gt hab]
      rw [hp', hs']
      ring
  · constructor
    · apply (lt_div_iff₀ hab).2
      linarith
    · apply (div_lt_iff₀ hab).2
      linarith
  · field_simp [ne_of_gt hab]
    ring
  · field_simp [ne_of_gt hab]
    ring
  · intro hd
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hd).2 hclear

end OMA.Tau200611762

open OMA.S_arxiv_2006_11762 OMA.Tau200611762

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11762.main := by
  intro d x y hxy hxyneg
  have ha : 0 < ‖x + y‖ := norm_pos_iff.mpr (by
    intro h
    exact hxyneg (add_eq_zero_iff_eq_neg.mp h))
  have hb : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hp : 4 * inner ℝ x y = ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 := by
    nlinarith [norm_add_sq_real x y, norm_sub_sq_real x y]
  have hs : 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) = ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
    nlinarith [norm_add_sq_real x y, norm_sub_sq_real x y]
  have h := scalar ‖x + y‖ ‖x - y‖ (inner ℝ x y) (‖x‖ ^ 2 + ‖y‖ ^ 2) ha hb hp hs
  simpa only [tauMinus, calR, calQ, calD, sub_add_eq_sub_sub, add_assoc] using h
