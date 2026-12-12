import OMAStatements.S_mo_485417
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open OMA.S_mo_485417

namespace OMA.P_mo_485417

private lemma comparison (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hab : a ≤ b + c) (hba : b ≤ a + c) (hcab : c ≤ a + b) :
    -1 ≤ compCos a b c ∧ compCos a b c ≤ 1 ∧
    0 ≤ compAngle a b c ∧ compAngle a b c ≤ Real.pi ∧
    ∃ P Q : ℝ × ℝ, euclidDist2 (0, 0) P = a ∧ euclidDist2 (0, 0) Q = b ∧
      euclidDist2 P Q = c := by
  have hden : 0 < 2 * a * b := by positivity
  have hupper := pow_le_pow_left₀ hc hcab 2
  have hlower := pow_le_pow_left₀ (abs_nonneg (a - b))
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |a - b| ≤ c) 2
  rw [sq_abs] at hlower
  have hmin : -1 ≤ compCos a b c := (le_div_iff₀ hden).2 (by nlinarith only [hupper])
  have hmax : compCos a b c ≤ 1 := (div_le_iff₀ hden).2 (by nlinarith only [hlower])
  let t := compAngle a b c
  have htcos : Real.cos t = compCos a b c := Real.cos_arccos hmin hmax
  have hcos_mul : Real.cos t * (2 * a * b) = a ^ 2 + b ^ 2 - c ^ 2 :=
    (eq_div_iff hden.ne').mp htcos
  refine ⟨hmin, hmax, Real.arccos_nonneg _, Real.arccos_le_pi _,
    (a, 0), (b * Real.cos t, b * Real.sin t), ?_, ?_, ?_⟩
  · have hzero : (0 : ℝ) ^ 2 = 0 := by norm_num
    simp only [euclidDist2, zero_sub, neg_sq, sub_self, hzero, add_zero]
    exact Real.sqrt_sq ha.le
  · change Real.sqrt ((0 - b * Real.cos t) ^ 2 + (0 - b * Real.sin t) ^ 2) = b
    rw [show (0 - b * Real.cos t) ^ 2 + (0 - b * Real.sin t) ^ 2 = b ^ 2 by
      calc
        _ = b ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
        _ = b ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]]
    exact Real.sqrt_sq hb.le
  · change Real.sqrt ((a - b * Real.cos t) ^ 2 + (0 - b * Real.sin t) ^ 2) = c
    rw [show (a - b * Real.cos t) ^ 2 + (0 - b * Real.sin t) ^ 2 = c ^ 2 by
      calc
        _ = a ^ 2 + b ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) -
            Real.cos t * (2 * a * b) := by ring
        _ = c ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one, hcos_mul]; ring]
    exact Real.sqrt_sq hc

private lemma unit_dot (u : Fin 3 → ℝ) (hu : euclidNorm3 u = 1) : dot3 u u = 1 := by
  have hnonneg : 0 ≤ dot3 u u := by
    unfold dot3
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  change Real.sqrt (dot3 u u) = 1 at hu
  simpa only [hu, one_pow] using (Real.sq_sqrt hnonneg).symm

private lemma sphere_chord (u v : Fin 3 → ℝ) (hu : euclidNorm3 u = 1) (hv : euclidNorm3 v = 1) :
    -1 ≤ dot3 u v ∧ dot3 u v ≤ 1 ∧
    euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (sphereDist u v / 2) ∧
    0 ≤ sphereDist u v - euclidNorm3 (fun i => u i - v i) ∧
    sphereDist u v - euclidNorm3 (fun i => u i - v i) ≤ sphereDist u v ^ 3 / 24 := by
  have hplus : dot3 u u + dot3 v v + 2 * dot3 u v =
      (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 + (u 2 + v 2) ^ 2 := by
    unfold dot3
    ring
  have hminus : dot3 u u + dot3 v v - 2 * dot3 u v =
      (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
    unfold dot3
    ring
  rw [unit_dot u hu, unit_dot v hv] at hplus hminus
  have hmin : -1 ≤ dot3 u v := by
    linarith only [hplus, sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
  have hmax : dot3 u v ≤ 1 := by
    linarith only [hminus, sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]
  let d := sphereDist u v
  have hd : 0 ≤ d := Real.arccos_nonneg _
  have hdpi : d ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos d = dot3 u v := Real.cos_arccos hmin hmax
  have htrig := Real.cos_two_mul_eq_one_sub (d / 2)
  rw [show 2 * (d / 2) = d by ring, hcos] at htrig
  have hchord : euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (d / 2) := by
    change Real.sqrt ((u 0 - v 0) * (u 0 - v 0) + (u 1 - v 1) * (u 1 - v 1) +
      (u 2 - v 2) * (u 2 - v 2)) = _
    simp only [← sq, ← hminus, htrig]
    rw [show 1 + 1 - 2 * (1 - 2 * Real.sin (d / 2) ^ 2) =
      (2 * Real.sin (d / 2)) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
  refine ⟨hmin, hmax, hchord, ?_, ?_⟩
  · change 0 ≤ d - _
    rw [hchord]
    linarith only [Real.sin_le (show 0 ≤ d / 2 by linarith)]
  · change d - _ ≤ d ^ 3 / 24
    rw [hchord]
    nlinarith only [Real.sin_ge_sub_cube (show 0 ≤ d / 2 by linarith)]

end OMA.P_mo_485417

open OMA.P_mo_485417

theorem OMA.solution : type_of% @OMA.S_mo_485417.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, sphere_chord⟩
  · intro X _ x y z hxy hxz
    have hay := dist_triangle x z y
    rw [dist_comm z y] at hay
    have hcz := dist_triangle_right y z x
    rw [dist_comm y x, dist_comm z x] at hcz
    exact comparison _ _ _ (dist_pos.mpr hxy) (dist_pos.mpr hxz) dist_nonneg
      hay (dist_triangle x y z) hcz
  · intro a b c' c ha hb hc' hcc
    apply Real.arccos_le_arccos
    unfold compCos
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ hc' hcc 2) _) (by positivity)
  · intro X _ k hk o p α hangle hsum
    apply sub_nonneg.mpr
    exact (Finset.sum_le_sum fun i _ => hangle i).trans hsum
  · intro X V _ _ ι ε η hε _ hnet hdist
    refine ⟨{p : X × V | dist p.1 (ι p.2) ≤ ε}, hnet, ?_, ?_⟩
    · intro v
      exact ⟨ι v, by simpa using hε⟩
    · intro x x' v v' hx hx'
      change dist x (ι v) ≤ ε at hx
      change dist x' (ι v') ≤ ε at hx'
      have hforward := dist_triangle4_right x x' (ι v) (ι v')
      have hback := dist_triangle4_left x x' (ι v) (ι v')
      obtain ⟨hl, hu⟩ := abs_le.mp (hdist v v')
      exact abs_le.mpr ⟨by linarith only [hback, hx, hx', hu],
        by linarith only [hforward, hx, hx', hl]⟩
