import OMAReductions.R_mo_196609_R1
import Mathlib

namespace OMAResearch.MO196609

private theorem correction_bounds
    {r x y u α β : ℝ} (hr : 3 ≤ r) (hx : 0 < x)
    (hα : r < α) (hβ : (8 / 9 : ℝ) * r < β) (hy : α * x < y) (hu : u < β * x)
    (hu₀ : 0 ≤ u) (hySq : y ^ 2 - (α * x) ^ 2 = r ^ 2 - 3)
    (huSq : (β * x) ^ 2 - u ^ 2 = r ^ 2 - 5) :
    x * (y - α * x) < r / 2 ∧ x * (β * x - u) < (9 / 8 : ℝ) * r := by
  have hr₀ : 0 < r := by linarith
  have hyDiff : 0 < y - α * x := sub_pos.mpr hy
  have huDiff : 0 < β * x - u := sub_pos.mpr hu
  have hySum : 2 * r * x < y + α * x := by
    linarith [mul_lt_mul_of_pos_right hα hx]
  have huSum : (8 / 9 : ℝ) * r * x < β * x + u := by
    linarith [mul_lt_mul_of_pos_right hβ hx]
  constructor
  · have hmul := mul_lt_mul_of_pos_left hySum hyDiff
    have hsame : 2 * r * (x * (y - α * x)) < 2 * r * (r / 2) := by
      nlinarith [hySq, hmul]
    exact lt_of_mul_lt_mul_left hsame (by positivity)
  · have hmul := mul_lt_mul_of_pos_left huSum huDiff
    have hsame : ((8 / 9 : ℝ) * r) * (x * (β * x - u)) <
        ((8 / 9 : ℝ) * r) * ((9 / 8 : ℝ) * r) := by
      nlinarith [huSq, hmul]
    exact lt_of_mul_lt_mul_left hsame (by positivity)

private theorem first_ideal_bound
    {r A α β : ℝ} (hr : 3 ≤ r) (hA : A = r ^ 2)
    (hα : 0 < α) (hβ : 0 < β) (hαSq : α ^ 2 = A + 1) (hβSq : β ^ 2 = A - 1) :
    let d := (2 * A + 1) * α - (2 * A - 1) * β
    0 < d - 4 * r ∧ d - 4 * r < 1 / (28 * r ^ 7) := by
  dsimp only
  have hr₀ : 0 < r := by linarith
  have hAge : 9 ≤ A := by
    rw [hA]
    have H := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3) hr₀.le).2 hr
    norm_num at H
    exact H
  have hA₀ : 0 < A := by linarith
  let h := α * β
  let l := (4 * A ^ 2 - 3) * A
  let m := (4 * A ^ 2 - 1) * h
  let d := (2 * A + 1) * α - (2 * A - 1) * β
  change 0 < d - 4 * r ∧ d - 4 * r < 1 / (28 * r ^ 7)
  have hh₀ : 0 < h := by dsimp [h]; positivity
  have hhSq : h ^ 2 = A ^ 2 - 1 := by
    dsimp [h]
    rw [mul_pow, hαSq, hβSq]
    ring
  have hCoeff : 0 < 4 * A ^ 2 - 1 := by nlinarith
  have hl₀ : 0 < l := by dsimp [l]; exact mul_pos (by nlinarith) hA₀
  have hm₀ : 0 < m := by dsimp [m]; exact mul_pos hCoeff hh₀
  have hlmSq : l ^ 2 - m ^ 2 = 1 := by
    dsimp [l, m]
    rw [mul_pow, mul_pow, hhSq]
    ring
  have hml : m < l := (sq_lt_sq₀ hm₀.le hl₀.le).1 (by linarith)
  have hba : β < α := (sq_lt_sq₀ hβ.le hα.le).1 (by linarith)
  have hd₀ : 0 < d := by
    dsimp [d]
    nlinarith [mul_pos (show 0 < 2 * A - 1 by linarith) (sub_pos.mpr hba)]
  have hdSq : d ^ 2 - 16 * A = 2 * (l - m) := by
    calc
      d ^ 2 - 16 * A = (2 * A + 1) ^ 2 * α ^ 2 + (2 * A - 1) ^ 2 * β ^ 2 -
          2 * (4 * A ^ 2 - 1) * h - 16 * A := by dsimp [d, h]; ring
      _ = 2 * (l - m) := by rw [hαSq, hβSq]; dsimp [l, m]; ring
  have hdr : 4 * r < d := (sq_lt_sq₀ (by positivity) hd₀.le).1 (by
    rw [hA] at hdSq
    nlinarith)
  have hhLower : A - 1 < h := (sq_lt_sq₀ (by linarith) hh₀.le).1 (by
    rw [hhSq]
    nlinarith)
  have hlmLower : 7 * A ^ 3 < l + m := by
    have hmul := mul_lt_mul_of_pos_left hhLower hCoeff
    have hcubic : 0 < A ^ 3 - 4 * A ^ 2 - 4 * A + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hAge) (sq_nonneg A), sq_nonneg (A - 1)]
    dsimp [l, m]
    nlinarith [hmul, hcubic]
  have hproduct : (d - 4 * r) * ((d + 4 * r) * (l + m)) = 2 := by
    calc
      (d - 4 * r) * ((d + 4 * r) * (l + m)) = (d ^ 2 - 16 * A) * (l + m) := by
        rw [hA]
        ring
      _ = 2 := by rw [hdSq]; nlinarith [hlmSq]
  have hlarge : 56 * r ^ 7 < (d + 4 * r) * (l + m) := by
    have hdlarge : 8 * r < d + 4 * r := by linarith
    have H := mul_lt_mul hdlarge hlmLower.le (by positivity : 0 < 7 * A ^ 3) (by linarith)
    rw [hA] at H
    nlinarith only [H]
  have hprodLt := mul_lt_mul_of_pos_left hlarge (sub_pos.mpr hdr)
  refine ⟨sub_pos.mpr hdr, (lt_div_iff₀ (by positivity)).2 ?_⟩
  nlinarith only [hprodLt, hproduct]

private theorem second_ideal_bound
    {r A α β : ℝ} (hr : 3 ≤ r) (hA : A = r ^ 2)
    (hα : r < α) (hβ : (8 / 9 : ℝ) * r < β)
    (hαSq : α ^ 2 = A + 1) (hβSq : β ^ 2 = A - 1) :
    let l := 8 * A ^ 3 - 4 * A ^ 2 - 12 * A - 3
    let m := 8 * A ^ 3 + 4 * A ^ 2 - 12 * A + 3
    0 < 16 * r + l * α - m * β ∧ 16 * r + l * α - m * β < 1 / (16 * r ^ 11) := by
  let l := 8 * A ^ 3 - 4 * A ^ 2 - 12 * A - 3
  let m := 8 * A ^ 3 + 4 * A ^ 2 - 12 * A + 3
  change 0 < 16 * r + l * α - m * β ∧ 16 * r + l * α - m * β < 1 / (16 * r ^ 11)
  have hr₀ : 0 < r := by linarith
  have hα₀ : 0 < α := by linarith
  have hβ₀ : 0 < β := by linarith
  have hβα : β < α := (sq_lt_sq₀ hβ₀.le hα₀.le).1 (by linarith)
  let s := α + β
  let t := α - β
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := sub_pos.mpr hβα
  have hts : t < s := by dsimp [s, t]; linarith
  have hst : s * t = 2 := by dsimp [s, t]; nlinarith [hαSq, hβSq]
  have hstSq : s ^ 2 + t ^ 2 = 4 * r ^ 2 := by
    dsimp [s, t]
    nlinarith [hαSq, hβSq, hA]
  let z := (t / s) ^ 2
  let v := 2 * r / s
  let p := 1 + z / 2 - z ^ 2 / 8
  have hz₀ : 0 < z := by dsimp [z]; positivity
  have hz₁ : z < 1 := by
    have H : (t / s) ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ (by positivity) (by norm_num)).2 ((div_lt_one hs).2 hts)
    simpa [z] using H
  have hv₀ : 0 < v := by dsimp [v]; positivity
  have hvSq : v ^ 2 = 1 + z := by
    dsimp [v, z]
    field_simp
    nlinarith [hstSq]
  have hp₁ : 1 < p := by
    dsimp [p]
    nlinarith [mul_pos hz₀ (show 0 < 4 - z by linarith)]
  have hgapSq : v ^ 2 - p ^ 2 = z ^ 3 / 8 - z ^ 4 / 64 := by
    rw [hvSq]
    dsimp [p]
    ring
  have hpv : p < v := (sq_lt_sq₀ (by linarith) hv₀.le).1 (by
    nlinarith [mul_pos (pow_pos hz₀ 3) (show 0 < 8 - z by linarith)])
  have hvp : 2 < v + p := by linarith
  have hgap : v - p < z ^ 3 / 16 := by
    have H := mul_lt_mul_of_pos_left hvp (sub_pos.mpr hpv)
    nlinarith [hgapSq, pow_pos hz₀ 4]
  have hsz : s * z = t ^ 3 / 2 := by
    calc
      s * z = t ^ 2 / s := by dsimp [z]; field_simp [ne_of_gt hs]
      _ = t ^ 3 / 2 := by
        apply (div_eq_div_iff (ne_of_gt hs) (by norm_num)).2
        calc
          t ^ 2 * 2 = t ^ 2 * (s * t) := by rw [hst]
          _ = t ^ 3 * s := by ring
  have hszSq : s * z ^ 2 = t ^ 7 / 8 := by
    have H : s ^ 3 * t ^ 3 = 8 := by rw [← mul_pow, hst]; norm_num
    calc
      s * z ^ 2 = t ^ 4 / s ^ 3 := by dsimp [z]; field_simp [ne_of_gt hs]
      _ = t ^ 7 / 8 := by
        apply (div_eq_div_iff (ne_of_gt (pow_pos hs 3)) (by norm_num)).2
        calc
          t ^ 4 * 8 = t ^ 4 * (s ^ 3 * t ^ 3) := by rw [H]
          _ = t ^ 7 * s ^ 3 := by ring
  have htCube : t ^ 3 = (4 * A - 2) * α - (4 * A + 2) * β := by
    calc
      t ^ 3 = α * (α ^ 2 + 3 * β ^ 2) - β * (3 * α ^ 2 + β ^ 2) := by dsimp [t]; ring
      _ = _ := by rw [hαSq, hβSq]; ring
  have htSeventh : t ^ 7 = (64 * A ^ 3 - 32 * A ^ 2 - 32 * A + 8) * α -
      (64 * A ^ 3 + 32 * A ^ 2 - 32 * A - 8) * β := by
    calc
      t ^ 7 = α * ((α ^ 2) ^ 3 + 21 * (α ^ 2) ^ 2 * β ^ 2 + 35 * α ^ 2 * (β ^ 2) ^ 2 + 7 * (β ^ 2) ^ 3) -
          β * (7 * (α ^ 2) ^ 3 + 35 * (α ^ 2) ^ 2 * β ^ 2 + 21 * α ^ 2 * (β ^ 2) ^ 2 + (β ^ 2) ^ 3) := by
        dsimp [t]
        ring
      _ = _ := by rw [hαSq, hβSq]; ring
  have hsp : 8 * s * p = -l * α + m * β := by
    calc
      8 * s * p = 8 * s + 4 * (s * z) - s * z ^ 2 := by dsimp [p]; ring
      _ = -l * α + m * β := by rw [hsz, hszSq, htCube, htSeventh]; dsimp [s, l, m]; ring
  have hsv : 8 * s * v = 16 * r := by dsimp [v]; field_simp; norm_num
  have hmain : 16 * r + l * α - m * β = 8 * s * (v - p) := by rw [mul_sub, hsv, hsp]; ring
  have hlast : s * z ^ 3 / 2 = 32 / s ^ 11 := by
    have H : s ^ 6 * t ^ 6 = 64 := by rw [← mul_pow, hst]; norm_num
    calc
      s * z ^ 3 / 2 = t ^ 6 / (2 * s ^ 5) := by dsimp [z]; field_simp [ne_of_gt hs]
      _ = 32 / s ^ 11 := by
        apply (div_eq_div_iff (by positivity) (by positivity)).2
        calc
          t ^ 6 * s ^ 11 = s ^ 5 * (s ^ 6 * t ^ 6) := by ring
          _ = 32 * (2 * s ^ 5) := by rw [H]; ring
  have hsLower : (9 / 5 : ℝ) * r < s := by dsimp [s]; linarith
  have hsPower : 512 * r ^ 11 < s ^ 11 := by
    have H := pow_lt_pow_left₀ hsLower (by positivity : 0 ≤ (9 / 5 : ℝ) * r) (by norm_num : 11 ≠ 0)
    rw [mul_pow] at H
    have hconst : (512 : ℝ) < (9 / 5 : ℝ) ^ 11 := by norm_num
    linarith [mul_lt_mul_of_pos_right hconst (pow_pos hr₀ 11)]
  have hquot : 32 / s ^ 11 < 1 / (16 * r ^ 11) :=
    (div_lt_div_iff₀ (pow_pos hs 11) (by positivity)).2 (by linarith)
  rw [hmain]
  refine ⟨mul_pos (by positivity) (sub_pos.mpr hpv), ?_⟩
  have H := mul_lt_mul_of_pos_left hgap (show 0 < 8 * s by positivity)
  have hbound : 8 * s * (v - p) < s * z ^ 3 / 2 := by nlinarith only [H]
  exact hbound.trans (hlast ▸ hquot)

private def firstForm {S : Type*} [Ring S] (r x y u : S) : S :=
  (2 * r ^ 2 + 1) * y - (2 * r ^ 2 - 1) * u - 4 * r * x

private def secondForm {S : Type*} [Ring S] (r x y u : S) : S :=
  16 * r * x + (8 * r ^ 6 - 4 * r ^ 4 - 12 * r ^ 2 - 3) * y -
    (8 * r ^ 6 + 4 * r ^ 4 - 12 * r ^ 2 + 3) * u

set_option maxHeartbeats 600000 in
private theorem form_windows {r x y u : ℝ} (hr : 3 ≤ r) (hx : 4 * r ^ 3 < x)
    (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hySq : y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3)
    (huSq : u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5) :
    (x ≤ 28 * r ^ 7 → 0 < firstForm r x y u ∧ firstForm r x y u < 2) ∧
    (16 * r ^ 7 ≤ x → x ≤ 16 * r ^ 11 → 0 < secondForm r x y u ∧ secondForm r x y u < 2) := by
  have hr₀ : 0 < r := by linarith
  have hx₀ : 0 < x := lt_trans (by positivity) hx
  let A := r ^ 2
  have hAge : 9 ≤ A := by
    change 9 ≤ r ^ 2
    have H := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3) hr₀.le).2 hr
    norm_num at H
    exact H
  have hA₀ : 0 < A := by linarith
  let α := Real.sqrt (A + 1)
  let β := Real.sqrt (A - 1)
  have hα₀ : 0 ≤ α := Real.sqrt_nonneg _
  have hβ₀ : 0 ≤ β := Real.sqrt_nonneg _
  have hαSq : α ^ 2 = A + 1 := Real.sq_sqrt (by linarith)
  have hβSq : β ^ 2 = A - 1 := Real.sq_sqrt (by linarith)
  have hαr : r < α := (sq_lt_sq₀ hr₀.le hα₀).1 (by rw [hαSq]; dsimp [A]; linarith)
  have hβr : (8 / 9 : ℝ) * r < β := (sq_lt_sq₀ (by positivity) hβ₀).1 (by
    rw [hβSq]
    change (8 / 9 * r) ^ 2 < r ^ 2 - 1
    have H : 9 ≤ r ^ 2 := hAge
    nlinarith only [H])
  have hαpos : 0 < α := lt_trans hr₀ hαr
  have hβpos : 0 < β := lt_trans (by positivity) hβr
  have hyGap : y ^ 2 - (α * x) ^ 2 = r ^ 2 - 3 := by rw [mul_pow, hαSq, hySq]; dsimp [A]; ring
  have huGap : (β * x) ^ 2 - u ^ 2 = r ^ 2 - 5 := by rw [mul_pow, hβSq, huSq]; dsimp [A]; ring
  have hyg : α * x < y := (sq_lt_sq₀ (by positivity) hy).1 (by linarith [hyGap, show 9 ≤ r ^ 2 from hAge])
  have hug : u < β * x := (sq_lt_sq₀ hu (by positivity)).1 (by linarith [huGap, show 9 ≤ r ^ 2 from hAge])
  obtain ⟨hyErr, huErr⟩ := correction_bounds hr hx₀ hαr hβr hyg hug hu hyGap huGap
  let ey := y - α * x
  let eu := β * x - u
  have hey : 0 < ey := sub_pos.mpr hyg
  have heu : 0 < eu := sub_pos.mpr hug
  change x * ey < r / 2 at hyErr
  change x * eu < (9 / 8 : ℝ) * r at huErr
  let d := (2 * A + 1) * α - (2 * A - 1) * β - 4 * r
  have hd : 0 < d ∧ d < 1 / (28 * r ^ 7) := first_ideal_bound hr rfl hαpos hβpos hαSq hβSq
  let c₁ := (2 * A + 1) * ey + (2 * A - 1) * eu
  have hc₁pos : 0 < c₁ := add_pos
    (mul_pos (by linarith) hey) (mul_pos (by linarith) heu)
  have hc₁ : x * c₁ < 4 * r ^ 3 := by
    calc
      x * c₁ = (2 * A + 1) * (x * ey) + (2 * A - 1) * (x * eu) := by dsimp [c₁]; ring
      _ < (2 * A + 1) * (r / 2) + (2 * A - 1) * (9 / 8 * r) :=
        add_lt_add (mul_lt_mul_of_pos_left hyErr (by linarith)) (mul_lt_mul_of_pos_left huErr (by linarith))
      _ < 4 * r ^ 3 := by dsimp [A]; nlinarith only [hr₀, pow_pos hr₀ 3]
  have hf₁ : firstForm r x y u = x * d + c₁ := by dsimp [firstForm, d, c₁, ey, eu, A]; ring
  constructor
  · intro hxUpper
    have hc₁One : c₁ < 1 := lt_of_mul_lt_mul_left (by nlinarith only [hc₁, hx]) hx₀.le
    have hdOne : x * d < 1 := by
      calc
        x * d < x * (1 / (28 * r ^ 7)) := mul_lt_mul_of_pos_left hd.2 hx₀
        _ = x / (28 * r ^ 7) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).2 hxUpper
    rw [hf₁]
    exact ⟨add_pos (mul_pos hx₀ hd.1) hc₁pos, by linarith only [hc₁One, hdOne]⟩
  · intro hxLower hxUpper
    let l := 8 * A ^ 3 - 4 * A ^ 2 - 12 * A - 3
    let m := 8 * A ^ 3 + 4 * A ^ 2 - 12 * A + 3
    let e := 16 * r + l * α - m * β
    have he : 0 < e ∧ e < 1 / (16 * r ^ 11) := second_ideal_bound hr rfl hαr hβr hαSq hβSq
    have hAcompare : 9 * A ^ 2 ≤ A ^ 3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hAge) (sq_nonneg A)]
    have hl : 0 < l := by dsimp [l]; nlinarith [sq_nonneg (A - 1)]
    have hm : 0 < m := by dsimp [m]; nlinarith [sq_nonneg (A - 1)]
    have hlBound : l ≤ 8 * A ^ 3 := by dsimp [l]; nlinarith
    have hmBound : m ≤ 9 * A ^ 3 := by dsimp [m]; nlinarith
    let c₂ := l * ey + m * eu
    have hc₂pos : 0 < c₂ := add_pos (mul_pos hl hey) (mul_pos hm heu)
    have hc₂ : x * c₂ < 15 * r ^ 7 := by
      calc
        x * c₂ = l * (x * ey) + m * (x * eu) := by dsimp [c₂]; ring
        _ < l * (r / 2) + m * (9 / 8 * r) :=
          add_lt_add (mul_lt_mul_of_pos_left hyErr hl) (mul_lt_mul_of_pos_left huErr hm)
        _ ≤ (8 * A ^ 3) * (r / 2) + (9 * A ^ 3) * (9 / 8 * r) := by
          have hleft : l * (r / 2) ≤ (8 * A ^ 3) * (r / 2) := mul_le_mul_of_nonneg_right hlBound (by positivity)
          have hright : m * (9 / 8 * r) ≤ (9 * A ^ 3) * (9 / 8 * r) := mul_le_mul_of_nonneg_right hmBound (by positivity)
          exact add_le_add hleft hright
        _ < 15 * r ^ 7 := by
          have H : (8 * A ^ 3) * (r / 2) + (9 * A ^ 3) * (9 / 8 * r) = (113 / 8 : ℝ) * r ^ 7 := by
            dsimp [A]
            ring
          rw [H]
          nlinarith only [pow_pos hr₀ 7]
    have hf₂ : secondForm r x y u = x * e + c₂ := by dsimp [secondForm, e, c₂, l, m, ey, eu, A]; ring
    have hc₂One : c₂ < 1 := lt_of_mul_lt_mul_left (by nlinarith only [hc₂, hxLower, pow_pos hr₀ 7]) hx₀.le
    have heOne : x * e < 1 := by
      calc
        x * e < x * (1 / (16 * r ^ 11)) := mul_lt_mul_of_pos_left he.2 hx₀
        _ = x / (16 * r ^ 11) := by ring
        _ ≤ 1 := (div_le_one (by positivity)).2 hxUpper
    rw [hf₂]
    exact ⟨add_pos (mul_pos hx₀ he.1) hc₂pos, by linarith only [hc₂One, heOne]⟩

theorem size_restriction {r x y u : ℤ} (hr : 3 ≤ r) (hx : 4 * r ^ 3 < x)
    (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hySq : y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3)
    (huSq : u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5)
    (hyMod : y % 4 = 0) (huMod : u % 4 = 2) : 16 * r ^ 11 < x := by
  have HR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have HX : 4 * (r : ℝ) ^ 3 < (x : ℝ) := by exact_mod_cast hx
  have HY : 0 ≤ (y : ℝ) := by exact_mod_cast hy
  have HU : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have HYsq : (y : ℝ) ^ 2 = ((r : ℝ) ^ 2 + 1) * (x : ℝ) ^ 2 + (r : ℝ) ^ 2 - 3 := by exact_mod_cast hySq
  have HUsq : (u : ℝ) ^ 2 = ((r : ℝ) ^ 2 - 1) * (x : ℝ) ^ 2 - (r : ℝ) ^ 2 + 5 := by exact_mod_cast huSq
  obtain ⟨hfirst, hsecond⟩ := form_windows HR HX HY HU HYsq HUsq
  have hyRep : y = 4 * (y / 4) := by omega
  have huRep : u = 4 * (u / 4) + 2 := by omega
  have hf₁ : firstForm r x y u =
      4 * ((2 * r ^ 2 + 1) * (y / 4) - (2 * r ^ 2 - 1) * (u / 4) - r * x - r ^ 2) + 2 := by
    conv_lhs => rw [firstForm, hyRep, huRep]
    ring
  have hf₂ : secondForm r x y u =
      4 * (4 * r * x + (8 * r ^ 6 - 4 * r ^ 4 - 12 * r ^ 2 - 3) * (y / 4) -
        (8 * r ^ 6 + 4 * r ^ 4 - 12 * r ^ 2 + 3) * (u / 4) - 4 * r ^ 6 - 2 * r ^ 4 + 6 * r ^ 2 - 2) + 2 := by
    conv_lhs => rw [secondForm, hyRep, huRep]
    ring
  have hnotF₁ : ¬ (0 < firstForm r x y u ∧ firstForm r x y u < 2) := by omega
  have hnotF₂ : ¬ (0 < secondForm r x y u ∧ secondForm r x y u < 2) := by omega
  have hxLarge : 28 * (r : ℝ) ^ 7 < (x : ℝ) := by
    apply lt_of_not_ge
    intro H
    apply hnotF₁
    obtain ⟨h₀, h₂⟩ := hfirst H
    unfold firstForm at h₀ h₂ ⊢
    exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₂⟩
  have hxLarger : 16 * (r : ℝ) ^ 11 < (x : ℝ) := by
    apply lt_of_not_ge
    intro H
    apply hnotF₂
    have hxLower : 16 * (r : ℝ) ^ 7 ≤ (x : ℝ) := by
      linarith only [hxLarge, pow_pos (show 0 < (r : ℝ) by linarith) 7]
    obtain ⟨h₀, h₂⟩ := hsecond hxLower H
    unfold secondForm at h₀ h₂ ⊢
    exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₂⟩
  exact_mod_cast hxLarger

private theorem nonnegative_root {n : ℤ} (h : IsSquare n) : ∃ r : ℤ, 0 ≤ r ∧ r ^ 2 = n := by
  obtain ⟨t, ht⟩ := h
  refine ⟨|t|, abs_nonneg _, ?_⟩
  rw [sq_abs]
  nlinarith only [ht]

private theorem coefficient_mod_four {r b : ℤ} (hr : r ^ 2 = 2 * b - 1) : b % 4 = 1 := by
  have hOdd : Odd (r ^ 2) := ⟨b - 1, by linarith only [hr]⟩
  obtain ⟨k, hk⟩ := (Int.odd_pow' (by norm_num : 2 ≠ 0)).mp hOdd
  obtain ⟨j, hj⟩ := Int.two_dvd_mul_add_one k
  have heq : r ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
  rw [hj] at heq
  omega

theorem normalized_large_pair {b c : ℤ} (hb : 2 < b) (hc : 64 * b ^ 3 < c)
    (hbSq : IsSquare (2 * b - 1)) (hcSq : IsSquare (2 * c - 1))
    (hbcs : IsSquare (b * c - 1)) (hbcm : IsSquare (b * c - b - c + 2)) :
    ∃ r x y u : ℤ, 3 ≤ r ∧ 16 * r ^ 11 < x ∧ 0 ≤ y ∧ 0 ≤ u ∧
      r ^ 2 = 2 * b - 1 ∧ x ^ 2 = 2 * c - 1 ∧
      y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 ∧
      u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5 ∧ y % 4 = 0 ∧ u % 4 = 2 := by
  obtain ⟨r, hr₀, hrSq⟩ := nonnegative_root hbSq
  obtain ⟨x, hx₀, hxSq⟩ := nonnegative_root hcSq
  obtain ⟨t, ht₀, htSq⟩ := nonnegative_root hbcs
  obtain ⟨v, hv₀, hvSq⟩ := nonnegative_root hbcm
  have hr : 3 ≤ r := by
    by_contra! H
    have H₂ : r ≤ 2 := by omega
    have H₃ := (sq_le_sq₀ hr₀ (by norm_num : (0 : ℤ) ≤ 2)).2 H₂
    omega
  have hx : 4 * r ^ 3 < x := (sq_lt_sq₀ (by positivity) hx₀).1 (by
    have hCube : 128 * b ^ 3 = 16 * (r ^ 2 + 1) ^ 3 := by rw [hrSq]; ring
    nlinarith only [hCube, hc, hxSq, sq_nonneg (r ^ 2), sq_nonneg r])
  have hBmod := coefficient_mod_four hrSq
  have hCmod := coefficient_mod_four hxSq
  have hbRep : b = 4 * (b / 4) + 1 := by omega
  have hcRep : c = 4 * (c / 4) + 1 := by omega
  have htEven : Even t := by
    by_contra H
    have htOdd := Int.not_even_iff_odd.mp H
    have hmod := Int.sq_mod_four_eq_one_of_odd htOdd
    have htRep : t ^ 2 = 4 * (4 * (b / 4) * (c / 4) + b / 4 + c / 4) := by
      conv_lhs => rw [htSq, hbRep, hcRep]
      ring
    omega
  have hvOdd : Odd v := (Int.odd_pow' (by norm_num : 2 ≠ 0)).mp (by
    refine ⟨8 * (b / 4) * (c / 4), ?_⟩
    conv_lhs => rw [hvSq, hbRep, hcRep]
    ring)
  have htMod : 2 * t % 4 = 0 := by obtain ⟨j, hj⟩ := htEven; omega
  have hvMod : 2 * v % 4 = 2 := by obtain ⟨j, hj⟩ := hvOdd; omega
  have htNew : (2 * t) ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 := by rw [hrSq, hxSq]; nlinarith only [htSq]
  have hvNew : (2 * v) ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5 := by rw [hrSq, hxSq]; nlinarith only [hvSq]
  have hlarge := size_restriction hr hx (by positivity : 0 ≤ 2 * t) (by positivity : 0 ≤ 2 * v)
      htNew hvNew htMod hvMod
  exact ⟨r, x, 2 * t, 2 * v, hr, hlarge, by positivity, by positivity, hrSq, hxSq, htNew, hvNew, htMod, hvMod⟩

end OMAResearch.MO196609

namespace OMAResearch.MO196609

private def plusStep (r : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((2 * r ^ 2 + 1) * z.1 + 2 * r * z.2,
    2 * r * (r ^ 2 + 1) * z.1 + (2 * r ^ 2 + 1) * z.2)

private def plusBack (r : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  ((2 * r ^ 2 + 1) * z.1 - 2 * r * z.2,
    (2 * r ^ 2 + 1) * z.2 - 2 * r * (r ^ 2 + 1) * z.1)

private def plusNorm (r : ℤ) (z : ℤ × ℤ) : Prop :=
  z.2 ^ 2 = (r ^ 2 + 1) * z.1 ^ 2 + r ^ 2 - 3

private def plusSeed (r : ℤ) (z : ℤ × ℤ) : Prop :=
  |z.1| < r ∧ 0 < z.2 ∧ plusNorm r z ∧ Odd z.1 ∧ z.2 % 4 = 0

private theorem plus_inverse (r x y : ℤ) : plusStep r (plusBack r (x, y)) = (x, y) := by
  ext <;> simp only [plusStep, plusBack] <;> ring

private theorem plus_back_norm {r x y : ℤ} (h : plusNorm r (x, y)) :
    plusNorm r (plusBack r (x, y)) := by
  change y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 at h
  have H : (plusBack r (x, y)).2 ^ 2 - (r ^ 2 + 1) * (plusBack r (x, y)).1 ^ 2 =
      y ^ 2 - (r ^ 2 + 1) * x ^ 2 := by simp only [plusBack]; ring
  change (plusBack r (x, y)).2 ^ 2 = (r ^ 2 + 1) * (plusBack r (x, y)).1 ^ 2 + r ^ 2 - 3
  linarith only [H, h]

private theorem plus_step_norm {r x y : ℤ} (h : plusNorm r (x, y)) :
    plusNorm r (plusStep r (x, y)) := by
  change y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 at h
  have H : (plusStep r (x, y)).2 ^ 2 - (r ^ 2 + 1) * (plusStep r (x, y)).1 ^ 2 =
      y ^ 2 - (r ^ 2 + 1) * x ^ 2 := by simp only [plusStep]; ring
  change (plusStep r (x, y)).2 ^ 2 = (r ^ 2 + 1) * (plusStep r (x, y)).1 ^ 2 + r ^ 2 - 3
  linarith only [H, h]

private theorem square_parameter {r : ℤ} (hr : 3 ≤ r) : 9 ≤ r ^ 2 := by
  have H := (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 3) (by omega : 0 ≤ r)).2 hr
  norm_num at H
  exact H

private theorem plus_back_y_pos {r x y : ℤ} (hr : 3 ≤ r) (hx : 0 ≤ x) (hy : 0 < y)
    (hn : plusNorm r (x, y)) : 0 < (plusBack r (x, y)).2 := by
  have hA := square_parameter hr
  have hr₀ : 0 < r := by omega
  change y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 at hn
  have hsq : ((2 * r ^ 2 + 1) * y) ^ 2 - (2 * r * (r ^ 2 + 1) * x) ^ 2 =
      y ^ 2 + 4 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 - 3) := by
    calc
      _ = (2 * r ^ 2 + 1) ^ 2 * y ^ 2 - (2 * r * (r ^ 2 + 1)) ^ 2 * x ^ 2 := by ring
      _ = _ := by rw [hn]; ring
  have hpos : 0 < 4 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 - 3) := by
    exact mul_pos (by positivity) (by omega)
  have h := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * r * (r ^ 2 + 1) * x)
      (by positivity : 0 ≤ (2 * r ^ 2 + 1) * y)).1 (by linarith only [hsq, hpos, sq_nonneg y])
  exact sub_pos.mpr h

private theorem plus_back_x_bounds {r x y : ℤ} (hr : 3 ≤ r) (hx : r ≤ x) (hy : 0 < y)
    (hn : plusNorm r (x, y)) : -x < (plusBack r (x, y)).1 ∧ (plusBack r (x, y)).1 < x := by
  have hr₀ : 0 < r := by omega
  have hx₀ : 0 ≤ x := by omega
  change y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 at hn
  have hA := square_parameter hr
  have hxy₁ : r * x < y := (sq_lt_sq₀ (by positivity) hy.le).1 (by
    have H : y ^ 2 - (r * x) ^ 2 = x ^ 2 + r ^ 2 - 3 := by rw [hn]; ring
    linarith only [H, hA, sq_nonneg x])
  have hxy₂ : r * y < (r ^ 2 + 1) * x := (sq_lt_sq₀ (by positivity) (by positivity)).1 (by
    have H : ((r ^ 2 + 1) * x) ^ 2 - (r * y) ^ 2 =
        (r ^ 2 + 1) * x ^ 2 - r ^ 2 * (r ^ 2 - 3) := by
      rw [mul_pow, mul_pow, hn]
      ring
    have hmono := (sq_le_sq₀ hr₀.le hx₀).2 hx
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ r ^ 2 + 1)
    nlinarith only [H, hA, hmul])
  constructor
  · have H := mul_lt_mul_of_pos_left hxy₂ (by norm_num : (0 : ℤ) < 2)
    simp only [plusBack]
    nlinarith only [H]
  · have H := mul_lt_mul_of_pos_left hxy₁ (by positivity : 0 < 2 * r)
    simp only [plusBack]
    nlinarith only [H]

private theorem plus_back_parity {r x y : ℤ} (hr : Odd r) (hx : Odd x) (hy : y % 4 = 0) :
    Odd (plusBack r (x, y)).1 ∧ (plusBack r (x, y)).2 % 4 = 0 := by
  have hs : (r ^ 2 + 1) % 2 = 0 := by
    have H := Int.odd_iff.mp (hr.pow (n := 2))
    omega
  have hsRep : r ^ 2 + 1 = 2 * ((r ^ 2 + 1) / 2) := by omega
  have hyRep : y = 4 * (y / 4) := by omega
  have hxRep := Int.odd_iff.mp hx
  have hxStep : (plusBack r (x, y)).1 = x + 2 * (r ^ 2 * x - r * y) := by simp only [plusBack]; ring
  have hyStep : (plusBack r (x, y)).2 =
      4 * ((2 * r ^ 2 + 1) * (y / 4) - r * ((r ^ 2 + 1) / 2) * x) := by
    conv_lhs => rw [plusBack, hsRep, hyRep]
    ring
  exact ⟨Int.odd_iff.mpr (by omega), by omega⟩

theorem plus_generated {r x y : ℤ} (hr : 3 ≤ r) (hro : Odd r) (hx : 0 ≤ x) (hy : 0 < y)
    (hn : plusNorm r (x, y)) (hxo : Odd x) (hym : y % 4 = 0) :
    ∃ z : ℤ × ℤ, plusSeed r z ∧ ∃ j : ℕ, (plusStep r)^[j] z = (x, y) := by
  suffices H : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs = n → 0 ≤ x → 0 < y → plusNorm r (x, y) →
      Odd x → y % 4 = 0 → ∃ z : ℤ × ℤ, plusSeed r z ∧ ∃ j : ℕ, (plusStep r)^[j] z = (x, y) by
    exact H _ _ _ rfl hx hy hn hxo hym
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hxn hx hy hn hxo hym
    by_cases hsmall : x < r
    · refine ⟨(x, y), ⟨?_, hy, hn, hxo, hym⟩, 0, rfl⟩
      simpa [abs_of_nonneg hx] using hsmall
    have hlarge : r ≤ x := le_of_not_gt hsmall
    let w := plusBack r (x, y)
    have hw := plus_back_norm hn
    have hwy := plus_back_y_pos hr hx hy hn
    have hwBounds := plus_back_x_bounds hr hlarge hy hn
    have hwParity := plus_back_parity hro hxo hym
    change plusNorm r w at hw
    change 0 < w.2 at hwy
    change -x < w.1 ∧ w.1 < x at hwBounds
    change Odd w.1 ∧ w.2 % 4 = 0 at hwParity
    have hI : plusStep r w = (x, y) := plus_inverse r x y
    by_cases hw₀ : 0 ≤ w.1
    · have hwN : w.1.natAbs < n := by omega
      obtain ⟨z, hz, j, hj⟩ := ih _ hwN w.1 w.2 rfl hw₀ hwy hw hwParity.1 hwParity.2
      refine ⟨z, hz, j + 1, ?_⟩
      rw [Function.iterate_succ_apply', hj]
      exact hI
    have hwNeg : 0 < -w.1 := by omega
    have hwSmall : |w.1| < r := by
      by_contra! H
      rw [abs_of_neg (by omega : w.1 < 0)] at H
      have hn' : plusNorm r (-w.1, w.2) := by simp only [plusNorm, neg_sq] at hw ⊢; exact hw
      have hb := (plus_back_x_bounds hr H hwy hn').1
      have hX : (plusBack r (-w.1, w.2)).1 = -x := by
        have Hx := congrArg Prod.fst hI
        change (2 * r ^ 2 + 1) * w.1 + 2 * r * w.2 = x at Hx
        change (2 * r ^ 2 + 1) * -w.1 - 2 * r * w.2 = -x
        linarith only [Hx]
      rw [hX] at hb
      omega
    exact ⟨w, ⟨hwSmall, hwy, hw, hwParity.1, hwParity.2⟩, 1, by simpa using hI⟩

private theorem first_pos {r : ℤ} (hr : 3 ≤ r) {z : ℤ × ℤ} (hz : plusSeed r z) :
    0 < (plusStep r z).1 ∧ 0 < (plusStep r z).2 := by
  obtain ⟨x, y⟩ := z
  obtain ⟨hxsmall, hy, hn, _, _⟩ := hz
  change |x| < r at hxsmall
  change 0 < y at hy
  have hr₀ : 0 < r := by omega
  by_cases hx : 0 ≤ x
  · simp only [plusStep]
    constructor <;> positivity
  have hneg : 0 < -x := by omega
  have hy' : 0 < (plusBack r (-x, y)).2 := plus_back_y_pos hr hneg.le hy (by simpa [plusNorm] using hn)
  have hA := square_parameter hr
  have hxr : -x < r := by simpa [abs_of_neg (by omega : x < 0)] using hxsmall
  change y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 at hn
  have hCompare : (2 * r ^ 2 + 1) * (-x) < 2 * r * y :=
    (sq_lt_sq₀ (by positivity) (by positivity)).1 (by
      have H : (2 * r * y) ^ 2 - ((2 * r ^ 2 + 1) * (-x)) ^ 2 =
          4 * r ^ 2 * (r ^ 2 - 3) - x ^ 2 := by
        calc
          _ = 4 * r ^ 2 * y ^ 2 - (2 * r ^ 2 + 1) ^ 2 * x ^ 2 := by ring
          _ = _ := by rw [hn]; ring
      have hsmallSq := (sq_lt_sq₀ hneg.le hr₀.le).2 hxr
      nlinarith only [H, hsmallSq, hA, mul_nonneg (sq_nonneg r) (show 0 ≤ r ^ 2 - 9 by omega)])
  simp only [plusBack] at hy'
  simp only [plusStep]
  constructor
  · linarith only [hCompare]
  · linarith only [hy']

theorem plus_index_growth {r : ℤ} (hr : 3 ≤ r) {z : ℤ × ℤ} (hz : plusSeed r z) (j : ℕ) :
    (2 : ℤ) ^ j ≤ ((plusStep r)^[j + 1] z).1 ∧ 0 < ((plusStep r)^[j + 1] z).2 := by
  have hr₀ : 0 < r := by omega
  have hA := square_parameter hr
  induction j with
  | zero =>
    obtain ⟨hx, hy⟩ := first_pos hr hz
    simpa using And.intro (show 1 ≤ (plusStep r z).1 by omega) hy
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    set w := (plusStep r)^[j + 1] z
    have hx : 0 < w.1 := lt_of_lt_of_le (by positivity) ih.1
    change (2 : ℤ) ^ (j + 1) ≤ (plusStep r w).1 ∧ 0 < (plusStep r w).2
    constructor
    · have hstep : 2 * w.1 ≤ (plusStep r w).1 := by
        simp only [plusStep]
        nlinarith only [mul_nonneg (show 0 ≤ 2 * r ^ 2 - 1 by omega) hx.le,
          mul_nonneg (show 0 ≤ 2 * r by omega) ih.2.le]
      rw [pow_succ]
      linarith only [hstep, ih.1]
    · simp only [plusStep]
      have hy : 0 < w.2 := ih.2
      exact add_pos (by positivity) (by positivity)

private def minusStep (r : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (r * z.1 + z.2, (r ^ 2 - 1) * z.1 + r * z.2)

private def minusBack (r : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (r * z.1 - z.2, r * z.2 - (r ^ 2 - 1) * z.1)

private def minusNorm (r : ℤ) (z : ℤ × ℤ) : Prop :=
  z.2 ^ 2 = (r ^ 2 - 1) * z.1 ^ 2 - r ^ 2 + 5

private def minusSeed (r : ℤ) (z : ℤ × ℤ) : Prop :=
  0 ≤ z.1 ∧ z.1 < r ∧ 0 < z.2 ∧ minusNorm r z ∧ Odd z.1 ∧ z.2 % 4 = 2

private theorem minus_inverse (r x u : ℤ) : minusStep r (minusBack r (x, u)) = (x, u) := by
  ext <;> simp only [minusStep, minusBack] <;> ring

private theorem minus_back_norm {r x u : ℤ} (h : minusNorm r (x, u)) :
    minusNorm r (minusBack r (x, u)) := by
  change u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5 at h
  have H : (minusBack r (x, u)).2 ^ 2 - (r ^ 2 - 1) * (minusBack r (x, u)).1 ^ 2 =
      u ^ 2 - (r ^ 2 - 1) * x ^ 2 := by simp only [minusBack]; ring
  change (minusBack r (x, u)).2 ^ 2 = (r ^ 2 - 1) * (minusBack r (x, u)).1 ^ 2 - r ^ 2 + 5
  linarith only [H, h]

private theorem minus_back_bounds {r x u : ℤ} (hr : 3 ≤ r) (hx : r ≤ x) (hu : 0 < u)
    (hn : minusNorm r (x, u)) :
    0 < (minusBack r (x, u)).1 ∧ (minusBack r (x, u)).1 < x ∧ 0 < (minusBack r (x, u)).2 := by
  have hr₀ : 0 < r := by omega
  have hx₀ : 0 < x := by omega
  have hA := square_parameter hr
  have hxSq := (sq_le_sq₀ hr₀.le hx₀.le).2 hx
  change u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5 at hn
  have huUpper : u < r * x := (sq_lt_sq₀ hu.le (by positivity)).1 (by
    have H : (r * x) ^ 2 - u ^ 2 = x ^ 2 + r ^ 2 - 5 := by rw [hn]; ring
    linarith only [H, hxSq, hA])
  have huLower : (r - 1) * x < u :=
    (sq_lt_sq₀ (mul_nonneg (by omega) hx₀.le) hu.le).1 (by
      have H : u ^ 2 - ((r - 1) * x) ^ 2 = 2 * (r - 1) * x ^ 2 - r ^ 2 + 5 := by rw [hn]; ring
      have hmul := mul_le_mul_of_nonneg_left hxSq (by omega : 0 ≤ 2 * (r - 1))
      have hmul' := mul_nonneg (show 0 ≤ r - 3 by omega) (sq_nonneg r)
      nlinarith only [H, hmul, hmul', hA])
  have huPos : (r ^ 2 - 1) * x < r * u :=
    (sq_lt_sq₀ (mul_nonneg (by omega) hx₀.le) (by positivity)).1 (by
      have H : (r * u) ^ 2 - ((r ^ 2 - 1) * x) ^ 2 =
          (r ^ 2 - 1) * x ^ 2 - r ^ 2 * (r ^ 2 - 5) := by rw [mul_pow, mul_pow, hn]; ring
      have hmul := mul_le_mul_of_nonneg_left hxSq (by omega : 0 ≤ r ^ 2 - 1)
      nlinarith only [H, hmul, hA])
  simp only [minusBack]
  exact ⟨sub_pos.mpr huUpper, by linarith only [huLower], sub_pos.mpr huPos⟩

private theorem minus_back_parity {r x u : ℤ} (hr : Odd r) (hx : Odd x) (hu : u % 4 = 2) :
    Odd (minusBack r (x, u)).1 ∧ (minusBack r (x, u)).2 % 4 = 2 := by
  have hrRep := Int.two_mul_ediv_two_add_one_of_odd hr
  have hrMod := Int.sq_mod_four_eq_one_of_odd hr
  have hARep : r ^ 2 - 1 = 4 * ((r ^ 2 - 1) / 4) := by omega
  have huRep : u = 4 * (u / 4) + 2 := by omega
  have hOdd := Int.odd_iff.mp (Int.odd_mul.mpr ⟨hr, hx⟩)
  have huStep : (minusBack r (x, u)).2 = 4 * (r * (u / 4) + r / 2 - ((r ^ 2 - 1) / 4) * x) + 2 := by
    calc
      _ = 4 * (r * (u / 4) - ((r ^ 2 - 1) / 4) * x) + 2 * r := by
        conv_lhs => rw [minusBack, hARep, huRep]
        ring
      _ = _ := by linarith only [hrRep]
  have huEven : u % 2 = 0 := by omega
  constructor
  · simp only [minusBack]
    exact Int.odd_iff.mpr (by omega)
  · rw [huStep]
    omega

theorem minus_generated {r x u : ℤ} (hr : 3 ≤ r) (hro : Odd r) (hx : 0 ≤ x) (hu : 0 < u)
    (hn : minusNorm r (x, u)) (hxo : Odd x) (hum : u % 4 = 2) :
    ∃ z : ℤ × ℤ, minusSeed r z ∧ ∃ j : ℕ, (minusStep r)^[j] z = (x, u) := by
  suffices H : ∀ n : ℕ, ∀ x u : ℤ, x.natAbs = n → 0 ≤ x → 0 < u → minusNorm r (x, u) →
      Odd x → u % 4 = 2 → ∃ z : ℤ × ℤ, minusSeed r z ∧ ∃ j : ℕ, (minusStep r)^[j] z = (x, u) by
    exact H _ _ _ rfl hx hu hn hxo hum
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x u hxn hx hu hn hxo hum
    by_cases hsmall : x < r
    · exact ⟨(x, u), ⟨hx, hsmall, hu, hn, hxo, hum⟩, 0, rfl⟩
    let w := minusBack r (x, u)
    obtain ⟨hWx₀, hWx, hWu⟩ := minus_back_bounds hr (le_of_not_gt hsmall) hu hn
    obtain ⟨hWOdd, hWmod⟩ := minus_back_parity hro hxo hum
    change 0 < w.1 at hWx₀
    change w.1 < x at hWx
    have hwN : w.1.natAbs < n := by omega
    obtain ⟨z, hz, j, hj⟩ := ih _ hwN w.1 w.2 rfl hWx₀.le hWu (minus_back_norm hn) hWOdd hWmod
    refine ⟨z, hz, j + 1, ?_⟩
    rw [Function.iterate_succ_apply', hj]
    exact minus_inverse r x u

end OMAResearch.MO196609
namespace OMA.R_mo_196609_R1_H2_R1

open OMAResearch.MO196609

/-- The `(-1,0,1)` instance of Bennett's simultaneous approximation estimate, expressed
using only powers of integers. See On the Number of Solutions of Simultaneous Pell
Equations, Theorem 3.2. -/
def H1 : Prop :=
  ∀ r x y u : ℤ, 11 ≤ r → 16 * r ^ 11 < x → 0 ≤ y → 0 ≤ u →
    y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 →
    u ^ 2 = (r ^ 2 - 1) * x ^ 2 - r ^ 2 + 5 →
    ∀ m l : ℕ, l < m → (44 * r ^ 2) ^ m * 40 ^ l ≤ (17 * r ^ 4) ^ l →
      (r * x) ^ (m - l) < (174 * r ^ 4) ^ m

/-- The bounded case of the two square tests, after enumerating the signed Pell seeds.
The exponent comparison chooses the smallest integer power bound available from the
near-unity estimate. -/
def H2 : Prop :=
  ∀ (r : ℤ) (m j : ℕ) (seed : ℤ × ℤ), 11 ≤ r → r < 6000 → Odd r →
    2 ≤ m → m ≤ 64 → j ≤ 3840 →
    (44 * r ^ 2) ^ m * 40 ^ (m - 1) ≤ (17 * r ^ 4) ^ (m - 1) →
    (∀ i : ℕ, 2 ≤ i → i < m → (17 * r ^ 4) ^ (i - 1) < (44 * r ^ 2) ^ i * 40 ^ (i - 1)) →
    (|seed.1| < r ∧ 0 < seed.2 ∧ seed.2 ^ 2 = (r ^ 2 + 1) * seed.1 ^ 2 + r ^ 2 - 3 ∧
      Odd seed.1 ∧ seed.2 % 4 = 0) →
    let step (z : ℤ × ℤ) :=
      ((2 * r ^ 2 + 1) * z.1 + 2 * r * z.2,
        2 * r * (r ^ 2 + 1) * z.1 + (2 * r ^ 2 + 1) * z.2)
    let z := step^[j] seed
    let b := (r ^ 2 + 1) / 2
    let c := (z.1 ^ 2 + 1) / 2
    (¬ IsSquare b ∧ ¬ IsSquare (b - 1)) → r * z.1 < (174 * r ^ 4) ^ m →
    64 * b ^ 3 < c → IsSquare (b + c - 2) → IsSquare (b * c - b - c + 2) → False

/-- An inhomogeneous linear-forms bound for the remaining two pairs of Pell fields.
The restriction on the positive-norm index is the output of Matveev's theorem and
the exact simultaneous log-separation certificate. -/
def H3 : Prop :=
  let p (r : ℤ) (z : ℤ × ℤ) :=
    ((2 * r ^ 2 + 1) * z.1 + 2 * r * z.2,
      2 * r * (r ^ 2 + 1) * z.1 + (2 * r ^ 2 + 1) * z.2)
  let q (r : ℤ) (z : ℤ × ℤ) :=
    (r * z.1 + z.2, (r ^ 2 - 1) * z.1 + r * z.2)
  let bound (r : ℤ) (z w : ℤ × ℤ) (j k : ℕ) :=
    0 < ((p r)^[j] z).1 → ((p r)^[j] z).1 = ((q r)^[k] w).1 → j < 21
  (∀ (z w : ℤ × ℤ) (j k : ℕ), (z = (-3, 16) ∨ z = (3, 16)) →
    (w = (1, 2) ∨ w = (3, 14)) → bound 5 z w j k) ∧
  (∀ (z w : ℤ × ℤ) (j k : ℕ), (z = (-7, 64) ∨ z = (7, 64)) →
    (w = (1, 2) ∨ w = (7, 62)) → bound 9 z w j k)

section

private theorem exponent64 {r : ℤ} (hr : 11 ≤ r) :
    (44 * r ^ 2) ^ 64 * 40 ^ 63 ≤ (17 * r ^ 4) ^ 63 := by
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 11) hr 124
  calc
    _ = (44 ^ 64 * 40 ^ 63) * r ^ 128 := by ring
    _ ≤ (17 ^ 63 * 11 ^ 124) * r ^ 128 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (17 ^ 63 * r ^ 124) * r ^ 128 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = (17 * r ^ 4) ^ 63 := by ring

private theorem exponent8 {r : ℤ} (hr : 6000 ≤ r) :
    (44 * r ^ 2) ^ 8 * 40 ^ 5 ≤ (17 * r ^ 4) ^ 5 := by
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 6000) hr 4
  calc
    _ = (44 ^ 8 * 40 ^ 5) * r ^ 16 := by ring
    _ ≤ (17 ^ 5 * 6000 ^ 4) * r ^ 16 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ (17 ^ 5 * r ^ 4) * r ^ 16 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = (17 * r ^ 4) ^ 5 := by ring

private theorem large_case (h : H1) {r x y u : ℤ} (hr : 6000 ≤ r) (hx : 16 * r ^ 11 < x)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hn : plusNorm r (x, y)) (hm : minusNorm r (x, u)) : False := by
  have hr₀ : 0 < r := by omega
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 6000) hr 4
  have hconst : (174 * r ^ 4) ^ 8 ≤ (16 * r ^ 12) ^ 3 := by
    calc
      _ = 174 ^ 8 * r ^ 32 := by ring
      _ ≤ (16 ^ 3 * 6000 ^ 4) * r ^ 32 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (16 ^ 3 * r ^ 4) * r ^ 32 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = (16 * r ^ 12) ^ 3 := by ring
  have hB := h r x y u (by omega) hx hy hu hn hm 8 5 (by norm_num) (exponent8 hr)
  have hX : 16 * r ^ 12 < r * x := by
    calc
      _ = r * (16 * r ^ 11) := by ring
      _ < _ := mul_lt_mul_of_pos_left hx hr₀
  have hPow := pow_lt_pow_left₀ hX (by positivity) (by norm_num : 3 ≠ 0)
  exact not_lt_of_ge (hconst.trans hPow.le) hB

private theorem exponent_exists {r : ℤ} (hr : 11 ≤ r) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ 64 ∧ (44 * r ^ 2) ^ m * 40 ^ (m - 1) ≤ (17 * r ^ 4) ^ (m - 1) ∧
      (∀ i : ℕ, 2 ≤ i → i < m → (17 * r ^ 4) ^ (i - 1) < (44 * r ^ 2) ^ i * 40 ^ (i - 1)) := by
  let P (m : ℕ) := 2 ≤ m ∧ (44 * r ^ 2) ^ m * 40 ^ (m - 1) ≤ (17 * r ^ 4) ^ (m - 1)
  have h64 : P 64 := ⟨by norm_num, exponent64 hr⟩
  have hExists : ∃ m, P m := ⟨64, h64⟩
  let m := Nat.find hExists
  have hm : P m := Nat.find_spec hExists
  refine ⟨m, hm.1, Nat.find_min' hExists h64, hm.2, ?_⟩
  intro i hi hlt
  exact lt_of_not_ge (fun H => not_lt_of_ge (Nat.find_min' hExists (show P i from ⟨hi, H⟩)) hlt)

private theorem exponent_index_le {r : ℤ} (hr : 11 ≤ r) (hrUpper : r < 6000)
    {seed : ℤ × ℤ} (hseed : plusSeed r seed) {j m : ℕ} (hm : m ≤ 64)
    (hB : r * ((plusStep r)^[j] seed).1 < (174 * r ^ 4) ^ m) : j ≤ 3840 := by
  have hr₀ : 0 ≤ r := by omega
  have hbase : 1 ≤ 174 * r ^ 4 := by
    have H := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) (show 1 ≤ r by omega) 4
    norm_num at H
    linarith only [H]
  have hr₂ : r ^ 4 < (2 : ℤ) ^ 52 := by
    calc
      _ < ((2 : ℤ) ^ 13) ^ 4 := pow_lt_pow_left₀ (by omega) hr₀ (by norm_num)
      _ = _ := by rw [← pow_mul]
  have hb₂ : 174 * r ^ 4 < (2 : ℤ) ^ 60 := by
    calc
      _ < 174 * (2 : ℤ) ^ 52 := mul_lt_mul_of_pos_left hr₂ (by norm_num)
      _ ≤ (2 : ℤ) ^ 8 * 2 ^ 52 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by rw [← pow_add]
  have hbound : (174 * r ^ 4) ^ m < (2 : ℤ) ^ 3840 := by
    calc
      _ ≤ (174 * r ^ 4) ^ 64 := pow_le_pow_right₀ hbase hm
      _ < ((2 : ℤ) ^ 60) ^ 64 := pow_lt_pow_left₀ hb₂ (by positivity) (by norm_num)
      _ = _ := by rw [← pow_mul]
  cases j with
  | zero => norm_num
  | succ j =>
    have hG := (plus_index_growth (by omega : 3 ≤ r) hseed j).1
    have hlo : 0 ≤ ((plusStep r)^[j + 1] seed).1 := le_trans (by positivity) hG
    have hrMul := mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) hlo
    rw [one_mul] at hrMul
    have hpow : (2 : ℤ) ^ j < (2 : ℤ) ^ 3840 := hG.trans_lt (hrMul.trans_lt (hB.trans hbound))
    by_contra! H
    have hj : 3840 ≤ j := by omega
    exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hj)) hpow

set_option maxRecDepth 12000 in
private theorem plus_seeds_five_check :
    ∀ (i : Fin 9) (j : Fin 26),
      let x : ℤ := (i.val : ℤ) - 4
      let y : ℤ := j.val
      y ^ 2 = 26 * x ^ 2 + 22 → Odd x → y % 4 = 0 → (x, y) = (-3, 16) ∨ (x, y) = (3, 16) := by
  decide

set_option maxRecDepth 12000 in
private theorem plus_seeds_nine_check :
    ∀ (i : Fin 17) (j : Fin 82),
      let x : ℤ := (i.val : ℤ) - 8
      let y : ℤ := j.val
      y ^ 2 = 82 * x ^ 2 + 78 → Odd x → y % 4 = 0 → (x, y) = (-7, 64) ∨ (x, y) = (7, 64) := by
  decide

private theorem plus_seeds_five {z : ℤ × ℤ} (hz : plusSeed 5 z) : z = (-3, 16) ∨ z = (3, 16) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨habs, hy, hn, hxOdd, hym⟩ := hz
  change |x| < 5 at habs
  change 0 < y at hy
  change y ^ 2 = (5 ^ 2 + 1) * x ^ 2 + 5 ^ 2 - 3 at hn
  have hBounds := abs_lt.mp habs
  have hxSq : x ^ 2 ≤ 16 := by
    have h := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℤ) ≤ 4)).2 (by omega : |x| ≤ 4)
    rw [sq_abs] at h
    norm_num at h
    exact h
  have hySmall : y ≤ 25 := by
    by_contra! H
    have h := (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 26) hy.le).2 (by omega : 26 ≤ y)
    nlinarith only [h, hn, hxSq]
  let i : Fin 9 := ⟨(x + 4).toNat, by omega⟩
  let j : Fin 26 := ⟨y.toNat, by omega⟩
  have hi : (i.val : ℤ) - 4 = x := by dsimp [i]; omega
  have hj : (j.val : ℤ) = y := by dsimp [j]; omega
  have h := plus_seeds_five_check i j
  dsimp only at h
  rw [hi, hj] at h
  exact h (by nlinarith only [hn]) hxOdd hym

private theorem plus_seeds_nine {z : ℤ × ℤ} (hz : plusSeed 9 z) : z = (-7, 64) ∨ z = (7, 64) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨habs, hy, hn, hxOdd, hym⟩ := hz
  change |x| < 9 at habs
  change 0 < y at hy
  change y ^ 2 = (9 ^ 2 + 1) * x ^ 2 + 9 ^ 2 - 3 at hn
  have hBounds := abs_lt.mp habs
  have hxSq : x ^ 2 ≤ 64 := by
    have h := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℤ) ≤ 8)).2 (by omega : |x| ≤ 8)
    rw [sq_abs] at h
    norm_num at h
    exact h
  have hySmall : y ≤ 81 := by
    by_contra! H
    have h := (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 82) hy.le).2 (by omega : 82 ≤ y)
    nlinarith only [h, hn, hxSq]
  let i : Fin 17 := ⟨(x + 8).toNat, by omega⟩
  let j : Fin 82 := ⟨y.toNat, by omega⟩
  have hi : (i.val : ℤ) - 8 = x := by dsimp [i]; omega
  have hj : (j.val : ℤ) = y := by dsimp [j]; omega
  have h := plus_seeds_nine_check i j
  dsimp only at h
  rw [hi, hj] at h
  exact h (by nlinarith only [hn]) hxOdd hym

set_option maxRecDepth 12000 in
private theorem minus_seeds_five_check :
    ∀ (i : Fin 5) (j : Fin 26),
      let x : ℤ := i.val
      let u : ℤ := j.val
      u ^ 2 = 24 * x ^ 2 - 20 → Odd x → u % 4 = 2 → (x, u) = (1, 2) ∨ (x, u) = (3, 14) := by
  decide

set_option maxRecDepth 12000 in
private theorem minus_seeds_nine_check :
    ∀ (i : Fin 9) (j : Fin 82),
      let x : ℤ := i.val
      let u : ℤ := j.val
      u ^ 2 = 80 * x ^ 2 - 76 → Odd x → u % 4 = 2 → (x, u) = (1, 2) ∨ (x, u) = (7, 62) := by
  decide

private theorem minus_seeds_five {z : ℤ × ℤ} (hz : minusSeed 5 z) : z = (1, 2) ∨ z = (3, 14) := by
  obtain ⟨x, u⟩ := z
  obtain ⟨hx₀, hx, hu, hn, hxOdd, hum⟩ := hz
  change 0 ≤ x at hx₀
  change x < 5 at hx
  change 0 < u at hu
  change u ^ 2 = (5 ^ 2 - 1) * x ^ 2 - 5 ^ 2 + 5 at hn
  have hxSq := (sq_le_sq₀ hx₀ (by norm_num : (0 : ℤ) ≤ 4)).2 (by omega : x ≤ 4)
  have huSmall : u ≤ 25 := by
    by_contra! H
    have h := (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 26) hu.le).2 (by omega : 26 ≤ u)
    nlinarith only [h, hn, hxSq]
  let i : Fin 5 := ⟨x.toNat, by omega⟩
  let j : Fin 26 := ⟨u.toNat, by omega⟩
  have hi : (i.val : ℤ) = x := by dsimp [i]; omega
  have hj : (j.val : ℤ) = u := by dsimp [j]; omega
  have h := minus_seeds_five_check i j
  dsimp only at h
  rw [hi, hj] at h
  exact h (by nlinarith only [hn]) hxOdd hum

private theorem minus_seeds_nine {z : ℤ × ℤ} (hz : minusSeed 9 z) : z = (1, 2) ∨ z = (7, 62) := by
  obtain ⟨x, u⟩ := z
  obtain ⟨hx₀, hx, hu, hn, hxOdd, hum⟩ := hz
  change 0 ≤ x at hx₀
  change x < 9 at hx
  change 0 < u at hu
  change u ^ 2 = (9 ^ 2 - 1) * x ^ 2 - 9 ^ 2 + 5 at hn
  have hxSq := (sq_le_sq₀ hx₀ (by norm_num : (0 : ℤ) ≤ 8)).2 (by omega : x ≤ 8)
  have huSmall : u ≤ 81 := by
    by_contra! H
    have h := (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 82) hu.le).2 (by omega : 82 ≤ u)
    nlinarith only [h, hn, hxSq]
  let i : Fin 9 := ⟨x.toNat, by omega⟩
  let j : Fin 82 := ⟨u.toNat, by omega⟩
  have hi : (i.val : ℤ) = x := by dsimp [i]; omega
  have hj : (j.val : ℤ) = u := by dsimp [j]; omega
  have h := minus_seeds_nine_check i j
  dsimp only at h
  rw [hi, hj] at h
  exact h (by nlinarith only [hn]) hxOdd hum

private theorem square_residue {m : ℕ} (hm : 0 < m) {a : ℤ} (ha : IsSquare a) :
    ∃ k : Fin m, a % m = ((k.val : ℤ) ^ 2) % m := by
  obtain ⟨x, rfl⟩ := ha
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  have hn := Int.emod_nonneg x (ne_of_gt hm')
  have hp := Int.emod_lt_of_pos x hm'
  refine ⟨⟨(x % m).toNat, by omega⟩, ?_⟩
  dsimp
  rw [Int.toNat_of_nonneg hn, pow_two, ← Int.mul_emod]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem fixed_residue_five (s : Bool) :
    ∀ j : Fin 21, let x := ((plusStep 5)^[j.val] ((if s then 3 else -3), 16)).1
      let c := (x ^ 2 + 1) / 2
      let a := 13 + c - 2
      let d := 13 * c - 13 - c + 2
      64 * 13 ^ 3 < c →
        ¬ ((∃ k : Fin 107, a % 107 = ((k.val : ℤ) ^ 2) % 107) ∧
           (∃ k : Fin 107, d % 107 = ((k.val : ℤ) ^ 2) % 107) ∧
           (∃ k : Fin 127, a % 127 = ((k.val : ℤ) ^ 2) % 127) ∧
           (∃ k : Fin 127, d % 127 = ((k.val : ℤ) ^ 2) % 127)) := by
  cases s <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem fixed_residue_nine (s : Bool) :
    ∀ j : Fin 21, let x := ((plusStep 9)^[j.val] ((if s then 7 else -7), 64)).1
      let c := (x ^ 2 + 1) / 2
      let a := 41 + c - 2
      let d := 41 * c - 41 - c + 2
      64 * 41 ^ 3 < c →
        ¬ ((∃ k : Fin 107, a % 107 = ((k.val : ℤ) ^ 2) % 107) ∧
           (∃ k : Fin 107, d % 107 = ((k.val : ℤ) ^ 2) % 107) ∧
           (∃ k : Fin 127, a % 127 = ((k.val : ℤ) ^ 2) % 127) ∧
           (∃ k : Fin 127, d % 127 = ((k.val : ℤ) ^ 2) % 127)) := by
  cases s <;> decide

private theorem check_five (s : Bool) :
    ∀ j : Fin 21, let x := ((plusStep 5)^[j.val] ((if s then 3 else -3), 16)).1
      let c := (x ^ 2 + 1) / 2
      64 * 13 ^ 3 < c → ¬ (IsSquare (13 + c - 2) ∧ IsSquare (13 * c - 13 - c + 2)) := by
  intro j x c h ⟨ha, hd⟩
  exact fixed_residue_five s j h ⟨square_residue (by decide) ha, square_residue (by decide) hd,
    square_residue (by decide) ha, square_residue (by decide) hd⟩

private theorem check_nine (s : Bool) :
    ∀ j : Fin 21, let x := ((plusStep 9)^[j.val] ((if s then 7 else -7), 64)).1
      let c := (x ^ 2 + 1) / 2
      64 * 41 ^ 3 < c → ¬ (IsSquare (41 + c - 2) ∧ IsSquare (41 * c - 41 - c + 2)) := by
  intro j x c h ⟨ha, hd⟩
  exact fixed_residue_nine s j h ⟨square_residue (by decide) ha, square_residue (by decide) hd,
    square_residue (by decide) ha, square_residue (by decide) hd⟩

private theorem five_case (h : H3) {x y u c : ℤ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hn : plusNorm 5 (x, y)) (hm : minusNorm 5 (x, u)) (hxo : Odd x)
    (hym : y % 4 = 0) (hum : u % 4 = 2) (hcEq : c = (x ^ 2 + 1) / 2)
    (hc : 64 * 13 ^ 3 < c) (he : IsSquare (13 + c - 2)) (hf : IsSquare (13 * c - 13 - c + 2)) :
    False := by
  obtain ⟨z, hz, j, hJ⟩ := plus_generated (by norm_num : 3 ≤ (5 : ℤ)) (by decide : Odd (5 : ℤ))
    hx.le hy hn hxo hym
  obtain ⟨w, hw, k, hK⟩ := minus_generated (by norm_num : 3 ≤ (5 : ℤ)) (by decide : Odd (5 : ℤ))
    hx.le hu hm hxo hum
  have hZ := plus_seeds_five hz
  have hX := congrArg Prod.fst hJ
  have hU := congrArg Prod.fst hK
  have hPositive : 0 < ((plusStep 5)^[j] z).1 := lt_of_lt_of_eq hx hX.symm
  have hj := h.1 z w j k hZ (minus_seeds_five hw) hPositive (hX.trans hU.symm)
  obtain rfl | rfl := hZ
  · have hCheck := check_five false ⟨j, hj⟩
    simp only [Bool.false_eq_true, if_false] at hCheck
    rw [hX, ← hcEq] at hCheck
    exact hCheck hc ⟨he, hf⟩
  · have hCheck := check_five true ⟨j, hj⟩
    simp only [if_true] at hCheck
    rw [hX, ← hcEq] at hCheck
    exact hCheck hc ⟨he, hf⟩

private theorem nine_case (h : H3) {x y u c : ℤ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hn : plusNorm 9 (x, y)) (hm : minusNorm 9 (x, u)) (hxo : Odd x)
    (hym : y % 4 = 0) (hum : u % 4 = 2) (hcEq : c = (x ^ 2 + 1) / 2)
    (hc : 64 * 41 ^ 3 < c) (he : IsSquare (41 + c - 2)) (hf : IsSquare (41 * c - 41 - c + 2)) :
    False := by
  obtain ⟨z, hz, j, hJ⟩ := plus_generated (by norm_num : 3 ≤ (9 : ℤ)) (by decide : Odd (9 : ℤ))
    hx.le hy hn hxo hym
  obtain ⟨w, hw, k, hK⟩ := minus_generated (by norm_num : 3 ≤ (9 : ℤ)) (by decide : Odd (9 : ℤ))
    hx.le hu hm hxo hum
  have hZ := plus_seeds_nine hz
  have hX := congrArg Prod.fst hJ
  have hU := congrArg Prod.fst hK
  have hPositive : 0 < ((plusStep 9)^[j] z).1 := lt_of_lt_of_eq hx hX.symm
  have hj := h.2 z w j k hZ (minus_seeds_nine hw) hPositive (hX.trans hU.symm)
  obtain rfl | rfl := hZ
  · have hCheck := check_nine false ⟨j, hj⟩
    simp only [Bool.false_eq_true, if_false] at hCheck
    rw [hX, ← hcEq] at hCheck
    exact hCheck hc ⟨he, hf⟩
  · have hCheck := check_nine true ⟨j, hj⟩
    simp only [if_true] at hCheck
    rw [hX, ← hcEq] at hCheck
    exact hCheck hc ⟨he, hf⟩

/-- The reduction proves the stronger version without the prime-power exclusion. -/
theorem staged (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    ∀ b c : ℤ, 2 < b → 64 * b ^ 3 < c → (¬ IsSquare b ∧ ¬ IsSquare (b - 1)) →
    IsSquare (2 * b - 1) → IsSquare (2 * c - 1) → IsSquare (b * c - 1) →
    IsSquare (b + c - 2) → IsSquare (b * c - b - c + 2) → False := by
  intro b c hb hc hns hbSq hcSq hbcSq he hf
  obtain ⟨r, x, y, u, hr, hx, hy, hu, hrSq, hxSq, hn, hm, hym, hum⟩ :=
    normalized_large_pair hb hc hbSq hcSq hbcSq hf
  change plusNorm r (x, y) at hn
  change minusNorm r (x, u) at hm
  have hr₀ : 0 < r := by omega
  have hx₀ : 0 < x := lt_trans (by positivity) hx
  have hro : Odd r := (Int.odd_pow' (by norm_num : (2 : ℕ) ≠ 0)).mp
    ⟨b - 1, by linarith only [hrSq]⟩
  have hxo : Odd x := (Int.odd_pow' (by norm_num : (2 : ℕ) ≠ 0)).mp
    ⟨c - 1, by linarith only [hxSq]⟩
  have hr₂ : 9 ≤ r ^ 2 := by
    exact (sq_le_sq₀ (by norm_num : (0 : ℤ) ≤ 3) hr₀.le).2 hr
  have hy₀ : 0 < y := by
    by_contra! h
    have hzero : y = 0 := le_antisymm h hy
    have hN : y ^ 2 = (r ^ 2 + 1) * x ^ 2 + r ^ 2 - 3 := hn
    rw [hzero] at hN
    have hP : 0 ≤ (r ^ 2 + 1) * x ^ 2 := by positivity
    nlinarith only [hN, hP, hr₂]
  have hu₀ : 0 < u := by omega
  have hbEq : b = (r ^ 2 + 1) / 2 := by omega
  have hcEq : c = (x ^ 2 + 1) / 2 := by omega
  by_cases hLarge : 6000 ≤ r
  · exact large_case h₁ hLarge hx hy hu hn hm
  by_cases hMid : 11 ≤ r
  · obtain ⟨m, hm₀, hm₁, hmB, hmMin⟩ := exponent_exists hMid
    have hM := h₁ r x y u hMid hx hy hu hn hm m (m - 1) (by omega) hmB
    have hs : m - (m - 1) = 1 := by omega
    rw [hs, pow_one] at hM
    obtain ⟨z, hz, j, hJ⟩ := plus_generated hr hro hx₀.le hy₀ hn hxo hym
    have hj : j ≤ 3840 := exponent_index_le hMid (by omega) hz hm₁ (by rw [hJ]; exact hM)
    have hLeaf := h₂ r m j z hMid (by omega) hro hm₀ hm₁ hj hmB hmMin hz
    change
      let b := (r ^ 2 + 1) / 2
      let c := ((((plusStep r)^[j] z).1) ^ 2 + 1) / 2
      (¬ IsSquare b ∧ ¬ IsSquare (b - 1)) → r * ((plusStep r)^[j] z).1 < (174 * r ^ 4) ^ m →
      64 * b ^ 3 < c → IsSquare (b + c - 2) → IsSquare (b * c - b - c + 2) → False at hLeaf
    dsimp only at hLeaf
    have hX := congrArg Prod.fst hJ
    rw [hX, ← hbEq, ← hcEq] at hLeaf
    exact hLeaf hns hM hc he hf
  have hSmall : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 := by
    obtain ⟨k, hk⟩ := hro
    omega
  rcases hSmall with rfl | rfl | rfl | rfl
  · have hb5 : b = 5 := by norm_num at hrSq; omega
    exact hns.2 ⟨2, by norm_num [hb5]⟩
  · have hb13 : b = 13 := by norm_num at hrSq; omega
    subst b
    exact five_case h₃ hx₀ hy₀ hu₀ hn hm hxo hym hum hcEq hc he hf
  · have hb25 : b = 25 := by norm_num at hrSq; omega
    exact hns.1 ⟨5, by norm_num [hb25]⟩
  · have hb41 : b = 41 := by norm_num at hrSq; omega
    subst b
    exact nine_case h₃ hx₀ hy₀ hu₀ hn hm hxo hym hum hcEq hc he hf

end

theorem main : H1 → H2 → H3 → OMA.R_mo_196609_R1.H2 := by
  intro h1 h2 h3 b c hb _ hc hn _ hs
  obtain ⟨hbSq, hbcSq, hcSq, hFirst, hSecond, _⟩ := hs
  have hc' : IsSquare (2 * c - 1) := by simpa only [mul_comm c 2] using hcSq
  have he : IsSquare (b + c - 2) := by
    convert hFirst using 1
    ring
  exact staged h1 h2 h3 b c hb hc hn hbSq hc' hbcSq he hSecond

end OMA.R_mo_196609_R1_H2_R1
