import OMAStatements.S_mo_43552
import Mathlib

theorem aux43552 (R r s z : ℝ) (hr : 0 < r) (hrR : r < R) (hs0 : 0 ≤ s) :
    (s-R)^2+z^2 = r^2 ↔ (s^2+z^2+R^2-r^2)^2 - 4*R^2*s^2 = 0 := by
  constructor
  · intro h
    have : s^2 + z^2 + R^2 - r^2 = 2*R*s := by linear_combination h
    rw [this]; ring
  · intro h
    have hpos : 0 < s^2 + z^2 + R^2 - r^2 + 2*R*s := by
      have : s^2 + z^2 + R^2 - r^2 + 2*R*s = (s+R)^2 - r^2 + z^2 := by ring
      rw [this]
      have : r^2 < (s+R)^2 := by nlinarith
      nlinarith [sq_nonneg z]
    have h2 : (s^2 + z^2 + R^2 - r^2 - 2*R*s) * (s^2 + z^2 + R^2 - r^2 + 2*R*s) = 0 := by
      rw [← h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linear_combination h3
    · linarith

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_43552.main := by
  intro R r hr hrR p d hd ray
  have key : ∀ t : ℝ, OMA.S_mo_43552.onTorus R r (OMA.S_mo_43552.atParam p d t) ↔
      (OMA.S_mo_43552.quartic R r p d).eval t = 0 := by
    intro t
    have hev : (OMA.S_mo_43552.quartic R r p d).eval t =
        (((p.x+t*d.x)^2 + (p.y+t*d.y)^2 + (p.z+t*d.z)^2) + R^2 - r^2)^2
          - 4*R^2*((p.x+t*d.x)^2 + (p.y+t*d.y)^2) := by
      simp only [OMA.S_mo_43552.quartic, OMA.S_mo_43552.dot, eval_add, eval_mul, eval_C,
        eval_pow, eval_X]
      ring
    rw [hev]
    simp only [OMA.S_mo_43552.onTorus, OMA.S_mo_43552.atParam]
    have hu0 : 0 ≤ (p.x+t*d.x)^2 + (p.y+t*d.y)^2 := by positivity
    have hs := Real.sq_sqrt hu0
    have hs0 := Real.sqrt_nonneg ((p.x+t*d.x)^2 + (p.y+t*d.y)^2)
    rw [aux43552 R r _ (p.z+t*d.z) hr hrR hs0, hs]
  have hne : OMA.S_mo_43552.quartic R r p d ≠ 0 := by
    intro h
    have h4 := congrArg (fun P => Polynomial.coeff P 4) h
    simp only [OMA.S_mo_43552.quartic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      coeff_zero] at h4
    norm_num at h4
    exact (ne_of_gt hd) h4
  have nec : ∀ t : ℝ, OMA.S_mo_43552.onTorus R r (OMA.S_mo_43552.atParam p d t) →
      OMA.S_mo_43552.mayHit R r p d := by
    intro t ht
    simp only [OMA.S_mo_43552.onTorus, OMA.S_mo_43552.atParam] at ht
    simp only [OMA.S_mo_43552.mayHit, OMA.S_mo_43552.dot]
    set u := (p.x+t*d.x)^2 + (p.y+t*d.y)^2 with hu
    have hu0 : 0 ≤ u := by positivity
    have hs := Real.sq_sqrt hu0
    have hs0 := Real.sqrt_nonneg u
    set s := Real.sqrt u
    set a := d.x*d.x + d.y*d.y + d.z*d.z with ha
    set B := p.x*d.x + p.y*d.y + p.z*d.z with hB
    have ha0 : 0 < a := hd
    set disc := B^2 - a*(p.x*p.x + p.y*p.y + p.z*p.z - (R+r)^2) with hdisc
    have hz : |p.z + t*d.z| ≤ r := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s-R)]
    have hsR : s ≤ R + r := by nlinarith [sq_nonneg (p.z+t*d.z)]
    have hq : u + (p.z+t*d.z)^2 ≤ (R+r)^2 := by nlinarith
    have hdisc' : (a*t+B)^2 ≤ disc := by
      have : (a*t+B)^2 - disc = a*(u + (p.z+t*d.z)^2 - (R+r)^2) := by
        rw [hdisc, ha, hB, hu]; ring
      have : a*(u + (p.z+t*d.z)^2 - (R+r)^2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0.le (by linarith)
      linarith
    have hdisc0 : 0 ≤ disc := le_trans (sq_nonneg _) hdisc'
    refine ⟨hdisc0, ?_⟩
    have h1 : |a*t+B| ≤ Real.sqrt disc := Real.abs_le_sqrt hdisc'
    have heq : a*p.z - B*d.z = a*(p.z+t*d.z) - (a*t+B)*d.z := by ring
    rw [heq]
    calc |a*(p.z+t*d.z) - (a*t+B)*d.z| ≤ |a*(p.z+t*d.z)| + |(a*t+B)*d.z| := abs_sub _ _
      _ = a*|p.z+t*d.z| + |a*t+B| * |d.z| := by rw [abs_mul, abs_mul, abs_of_pos ha0]
      _ ≤ a*r + Real.sqrt disc * |d.z| := by
          gcongr
      _ = a*r + |d.z| * Real.sqrt disc := by ring
  ext t
  simp only [OMA.S_mo_43552.hits]
  split_ifs with hm
  · simp only [Set.mem_ofPred_eq]
    rw [Polynomial.mem_roots hne, IsRoot.def, ← key]
  · simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
    intro ht _
    exact hm (nec t ht)
