import OMAStatements.S_mo_57962
import Mathlib

open OMA.S_mo_57962 in
-- 2x2 Sinkhorn balancing: the cross ratio p s / (q r) = a d / (b c) is invariant, and p = s, q = r.
theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  set k := Real.sqrt (b * c / (d * a)) with hkdef
  have hkpos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hk2 : k ^ 2 = b * c / (d * a) := Real.sq_sqrt (by positivity)
  have hk2' : k ^ 2 * (d * a) = b * c := by rw [hk2]; field_simp
  constructor
  · refine ⟨1 / (2 * (1 + k)) / a, 1 / (2 * (1 + k)) * k / c, 1, k * a / b,
      by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      nlinarith [hk2']
    · field_simp
    · field_simp
      nlinarith [hk2']
  · rintro l m α β hl hm hα hβ ⟨h1, h2, h3, h4⟩
    set p := l * α * a with hp
    set q := l * β * b with hq
    set r := m * α * c with hr
    set s := m * β * d with hs
    have hqr : q = r := by linarith
    have hps : p = s := by linarith
    have hppos : 0 < p := by rw [hp]; positivity
    have hqpos : 0 < q := by rw [hq]; positivity
    have hcross : p * s * (b * c) = q * r * (a * d) := by
      rw [hp, hq, hr, hs]; ring
    rw [← hps, ← hqr] at hcross
    have hratio : (q / p) ^ 2 = b * c / (d * a) := by
      rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
      nlinarith [hcross]
    have hk : k = q / p := by
      rw [hkdef, ← hratio, Real.sqrt_sq (by positivity)]
    refine ⟨?_, hqr, hps⟩
    rw [hk, eq_div_iff (by positivity)]
    field_simp
    linarith
