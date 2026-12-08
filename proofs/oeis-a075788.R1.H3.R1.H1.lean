import OMAReductions.R_oeis_a075788_R1_H3_R1

-- Step oeis-a075788.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a075788.R1.H3.R1
-- Credit: @zepedroc
-- H1 := ∀ k ∈ {14, 34, 42, 50, 58, 70, 78, 86, 90}, ∀ x y : ℕ, x ^ 2 ≠ y ^ 3 + k

private theorem residue {m k x y : ℕ} (hm : 0 < m) (h : x ^ 2 = y ^ 3 + k)
    (P : ℕ → Prop)
    (table : ∀ i j : Fin m, i.val ^ 2 % m = (j.val ^ 3 + k) % m → P j.val) :
    P (y % m) := by
  refine table ⟨x % m, Nat.mod_lt _ hm⟩ ⟨y % m, Nat.mod_lt _ hm⟩ ?_
  have hx := (Nat.mod_modEq x m).pow 2
  have hy := ((Nat.mod_modEq y m).pow 3).add_right k
  rw [h] at hx
  exact hx.trans hy.symm

private def quad (t b : ℤ) : ℤ := t ^ 2 - t * b + b ^ 2

private theorem quad_nonneg (t b : ℤ) : 0 ≤ quad t b := by
  unfold quad
  nlinarith [sq_nonneg t, sq_nonneg b, sq_nonneg (t - b)]

private theorem quad_residue (a b : ℤ) (y m r : ℕ) (h : y % m = r) :
    (quad (a * y) b).toNat % m = (quad (a * r) b % m).toNat := by
  have hr : (y : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)] := Int.natCast_modEq_iff.mpr (by
    unfold Nat.ModEq
    rw [← h, Nat.mod_mod])
  have ht := Int.ModEq.refl a |>.mul hr
  have hq : quad (a * y) b ≡ quad (a * r) b [ZMOD (m : ℤ)] :=
    ((ht.pow 2).sub (ht.mul (Int.ModEq.refl b))).add_right (b ^ 2)
  change quad (a * y) b % m = _ at hq
  rw [← Int.toNat_of_nonneg (quad_nonneg (a * y) b), ← Int.natCast_mod] at hq
  exact congrArg Int.toNat hq

private theorem quad_avoids (a b : ℤ) (p y : ℕ) (hp : p.Prime)
    (table : ∀ j : Fin p, (quad (a * j.val) b % p).toNat ≠ 0) :
    p.Coprime (quad (a * y) b).toNat := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  apply table ⟨y % p, Nat.mod_lt _ hp.pos⟩
  exact (quad_residue a b y p (y % p) rfl).symm.trans (Nat.mod_eq_zero_of_dvd hd)

private theorem jacobi_obstruction (x c : ℤ) (d s : ℕ)
    (hdiv : (d : ℤ) ∣ x ^ 2 - c * (s : ℤ) ^ 2) (hs : s.Coprime d)
    (hodd : d % 2 = 1) (hj : jacobiSym c (d % (4 * c.natAbs)) = -1) : False := by
  have hc : jacobiSym c d = -1 :=
    (jacobiSym.mod_right c (Nat.odd_iff.mpr hodd)).trans hj
  have hs' : jacobiSym ((s : ℤ) ^ 2) d = 1 :=
    jacobiSym.sq_one' (by simpa [Int.gcd_eq_natAbs] using hs)
  have hmod : c * (s : ℤ) ^ 2 ≡ x ^ 2 [ZMOD (d : ℤ)] := Int.modEq_iff_dvd.mpr hdiv
  have hsq := jacobiSym.mod_left' (b := d) hmod
  rw [jacobiSym.mul_left, hc, hs', mul_one, jacobiSym.pow_left] at hsq
  nlinarith [sq_nonneg (jacobiSym x d)]

-- The two factors of `(a*y)^3 + b^3` carry a square congruent to a constant.
private theorem linear_obstruction {k x y : ℕ} (h : x ^ 2 = y ^ 3 + k) (b : ℕ)
    (hodd : (y + b) % 2 = 1)
    (hj : jacobiSym ((k : ℤ) - (b : ℤ) ^ 3)
      ((y + b) % (4 * ((k : ℤ) - (b : ℤ) ^ 3).natAbs)) = -1) : False := by
  apply jacobi_obstruction x ((k : ℤ) - (b : ℤ) ^ 3) (y + b) 1 ?_ (Nat.coprime_one_left _) hodd hj
  refine ⟨quad y b, ?_⟩
  have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + k := by exact_mod_cast h
  push_cast
  rw [hz]
  unfold quad
  ring

private theorem quadratic_obstruction {k x y : ℕ} (h : x ^ 2 = y ^ 3 + k)
    (a b c : ℤ) (s : ℕ) (hc : a * (a ^ 3 * k - b ^ 3) = c * (s : ℤ) ^ 2)
    (hs : s.Coprime (quad (a * y) b).toNat)
    (hodd : (quad (a * y) b).toNat % 2 = 1)
    (hj : jacobiSym c ((quad (a * y) b).toNat % (4 * c.natAbs)) = -1) : False := by
  apply jacobi_obstruction (a ^ 2 * x) c _ s ?_ hs hodd hj
  rw [Int.toNat_of_nonneg (quad_nonneg (a * y) b), ← hc]
  refine ⟨a * (a * y + b), ?_⟩
  have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + k := by exact_mod_cast h
  rw [mul_pow, hz]
  unfold quad
  ring

private theorem mordell14 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 14 := by
  intro h
  have h8 := residue (by decide : 0 < 8) h (· = 3) (by decide)
  have h3 := residue (by decide : 0 < 9) h (fun j => j % 3 = 2) (by decide)
  apply linear_obstruction h 2 (by omega)
  change jacobiSym 6 ((y + 2) % 24) = -1
  rw [show (y + 2) % 24 = 13 by omega]
  norm_num

private theorem mordell58 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 58 := by
  intro h
  have h8 := residue (by decide : 0 < 8) h (· = 7) (by decide)
  have h3 := residue (by decide : 0 < 9) h (fun j => j % 3 = 0) (by decide)
  apply linear_obstruction h 4 (by omega)
  change jacobiSym (-6) ((y + 4) % 24) = -1
  rw [show (y + 4) % 24 = 19 by omega]
  norm_num

private theorem mordell70 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 70 := by
  intro h
  have h8 := residue (by decide : 0 < 8) h (· = 3) (by decide)
  have h3 := residue (by decide : 0 < 9) h (fun j => j % 3 = 0) (by decide)
  apply linear_obstruction h 4 (by omega)
  change jacobiSym 6 ((y + 4) % 24) = -1
  rw [show (y + 4) % 24 = 7 by omega]
  norm_num

private theorem mordell34 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 34 := by
  intro h
  have h8 := residue (by decide : 0 < 8) h (· = 7) (by decide)
  let d := (quad (5 * y) (-18)).toNat
  have hd8 : d % 8 = 3 := quad_residue 5 (-18) y 8 7 h8
  have hd5 : d % 5 = 4 := by
    have hr := quad_residue 5 (-18) y 5 (y % 5) rfl
    have lt := Nat.mod_lt y (by decide : 0 < 5)
    interval_cases y % 5 <;> exact hr
  have hs : Nat.Coprime 71 d := quad_avoids 5 (-18) 71 y (by decide) (by decide)
  apply quadratic_obstruction h 5 (-18) 10 71 (by norm_num) hs (by change d % 2 = 1; omega)
  change jacobiSym 10 (d % 40) = -1
  rw [show d % 40 = 19 by omega]
  norm_num

private theorem mordell42 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 42 := by
  intro h
  have h8 := residue (by decide : 0 < 8) h (· = 7) (by decide)
  let d := (quad (1 * y) (-2)).toNat
  have hd8 : d % 8 = 3 := quad_residue 1 (-2) y 8 7 h8
  have hs : Nat.Coprime 5 d := quad_avoids 1 (-2) 5 y (by decide) (by decide)
  apply quadratic_obstruction h 1 (-2) 2 5 (by norm_num) hs (by change d % 2 = 1; omega)
  change jacobiSym 2 (d % 8) = -1
  rw [hd8]
  norm_num

private theorem mordell78 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 78 := by
  intro h
  have h8 := residue (by decide : 0 < 8) h (· = 3) (by decide)
  let d := (quad (2 * y) (-1)).toNat
  have hd8 : d % 8 = 3 := quad_residue 2 (-1) y 8 3 h8
  have hs : Nat.Coprime 25 d := (quad_avoids 2 (-1) 5 y (by decide) (by decide)).pow_left 2
  apply quadratic_obstruction h 2 (-1) 2 25 (by norm_num) hs (by change d % 2 = 1; omega)
  change jacobiSym 2 (d % 8) = -1
  rw [hd8]
  norm_num

private theorem mordell86 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 86 := by
  intro h
  have h8 := residue (by decide : 0 < 8) h (· = 3) (by decide)
  have h3 := residue (by decide : 0 < 9) h (fun j => j % 3 = 2) (by decide)
  let d := (quad (1 * y) (-4)).toNat
  have hd8 : d % 8 = 5 := quad_residue 1 (-4) y 8 3 h8
  have hd3 : d % 3 = 1 := quad_residue 1 (-4) y 3 2 (by omega)
  have hs : Nat.Coprime 5 d := quad_avoids 1 (-4) 5 y (by decide) (by decide)
  apply quadratic_obstruction h 1 (-4) 6 5 (by norm_num) hs (by change d % 2 = 1; omega)
  change jacobiSym 6 (d % 24) = -1
  rw [show d % 24 = 13 by omega]
  norm_num

private theorem mordell90 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 90 := by
  intro h
  have h8 := residue (by decide : 0 < 8) h (· = 7) (by decide)
  have h7 := residue (by decide : 0 < 7) h (fun j => j = 1 ∨ j = 2 ∨ j = 4) (by decide)
  rcases h7 with h7 | h7 | h7
  · let d := (quad (4 * y) 17).toNat
    have hd16 : d % 16 = 5 := by
      rcases (show y % 16 = 7 ∨ y % 16 = 15 by omega) with hr | hr
      · exact quad_residue 4 17 y 16 7 hr
      · exact quad_residue 4 17 y 16 15 hr
    have hd7 : d % 7 = 6 := quad_residue 4 17 y 7 1 h7
    have hs : Nat.Coprime 11 d := quad_avoids 4 17 11 y (by decide) (by decide)
    apply quadratic_obstruction h 4 17 28 11 (by norm_num) hs (by change d % 2 = 1; omega)
    change jacobiSym 28 (d % 112) = -1
    rw [show d % 112 = 69 by omega]
    norm_num
  · let d := (quad (1 * y) 5).toNat
    have hd8 : d % 8 = 7 := quad_residue 1 5 y 8 7 h8
    have hd7 : d % 7 = 5 := quad_residue 1 5 y 7 2 h7
    have h5 := residue (by decide : 0 < 25) h (fun j => j % 5 = 1 ∨ j % 5 = 4) (by decide)
    have hd5 : d % 5 = 1 := by
      rcases h5 with hr | hr
      · exact quad_residue 1 5 y 5 1 (by omega)
      · exact quad_residue 1 5 y 5 4 (by omega)
    apply quadratic_obstruction h 1 5 (-35) 1 (by norm_num) (Nat.coprime_one_left _)
      (by change d % 2 = 1; omega)
    change jacobiSym (-35) (d % 140) = -1
    rw [show d % 140 = 131 by omega]
    norm_num
  · let d := (quad (3 * y) 37).toNat
    have hd8 : d % 8 = 1 := quad_residue 3 37 y 8 7 h8
    have hd7 : d % 7 = 5 := quad_residue 3 37 y 7 4 h7
    have hd3 : d % 3 = 1 := by
      have hr := quad_residue 3 37 y 3 (y % 3) rfl
      have lt := Nat.mod_lt y (by decide : 0 < 3)
      interval_cases y % 3 <;> exact hr
    have hs : Nat.Coprime 83 d := quad_avoids 3 37 83 y (by decide) (by decide)
    apply quadratic_obstruction h 3 37 (-21) 83 (by norm_num) hs (by change d % 2 = 1; omega)
    change jacobiSym (-21) (d % 84) = -1
    rw [show d % 84 = 61 by omega]
    norm_num

-- Euclidean division and units adapted from BealConjecture.beal_conjecture.R2.H2.R1.H4.
namespace MordellSqrtTwo

open Zsqrtd

private theorem rounded_square (a : ℤ) (m : ℕ) (hm : 0 < m) :
    4 * (a - (m : ℤ) * a.bdiv m) ^ 2 ≤ (m : ℤ) ^ 2 := by
  rw [← Int.bmod_eq_self_sub_mul_bdiv]
  have lo := Int.le_bmod (x := a) hm
  have hi := Int.bmod_le (x := a) hm
  have h1 : 0 ≤ (m : ℤ) - 2 * a.bmod m := by omega
  have h2 : 0 ≤ (m : ℤ) + 2 * a.bmod m := by omega
  nlinarith only [mul_nonneg h1 h2]

private theorem even_of_sq_even {z : ℤ} (hz : 2 ∣ z ^ 2) : 2 ∣ z :=
  Int.prime_two.dvd_of_dvd_pow hz

private theorem eq_zero_of_norm_zero (x : Zsqrtd 2) (hx : x.norm = 0) : x = 0 := by
  rw [Zsqrtd.norm_def] at hx
  have ha : 2 ∣ x.re := even_of_sq_even ⟨x.im ^ 2, by nlinarith only [hx]⟩
  obtain ⟨u, hu⟩ := ha
  have hb : 2 ∣ x.im := even_of_sq_even ⟨u ^ 2, by
    have hx' := hx; rw [hu] at hx'; nlinarith only [hx']⟩
  obtain ⟨v, hv⟩ := hb
  by_cases h : u = 0 ∧ v = 0
  · rcases h with ⟨rfl, rfl⟩; apply Zsqrtd.ext <;> simp [hu, hv]
  · have hy : (⟨u, v⟩ : Zsqrtd 2).norm = 0 := by
      simp [Zsqrtd.norm_def]
      have hx' := hx; rw [hu, hv] at hx'; nlinarith only [hx']
    have hsmall : u.natAbs + v.natAbs < x.re.natAbs + x.im.natAbs := by
      rw [hu, hv, Int.natAbs_mul, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
      omega
    have he := eq_zero_of_norm_zero ⟨u, v⟩ hy
    exact False.elim (h ⟨congrArg Zsqrtd.re he, congrArg Zsqrtd.im he⟩)
termination_by x.re.natAbs + x.im.natAbs
decreasing_by exact hsmall

private theorem division (x y : Zsqrtd 2) (hy : y ≠ 0) :
    ∃ q : Zsqrtd 2, |(x - y * q).norm| < |y.norm| := by
  let s := y.norm
  let m := s.natAbs
  have hs0 : s ≠ 0 := fun h => hy (eq_zero_of_norm_zero y h)
  have hm0 : 0 < m := Int.natAbs_pos.mpr hs0
  let e := x * star y
  let q' : Zsqrtd 2 := ⟨e.re.bdiv m, e.im.bdiv m⟩
  let q : Zsqrtd 2 := if 0 ≤ s then q' else -q'
  refine ⟨q, ?_⟩
  have hsq : (s : Zsqrtd 2) * q = (m : Zsqrtd 2) * q' := by
    by_cases hs : 0 ≤ s
    · have hm : (m : ℤ) = s := by dsimp [m]; omega
      simp [q, ← hm]
    · have hm : (m : ℤ) = -s := by dsimp [m]; omega
      simp only [q, if_neg hs, mul_neg]
      rw [show (m : Zsqrtd 2) = -(s : Zsqrtd 2) by ext <;> simp [hm]]
      ring
  have hf : (x - y * q) * star y = e - (m : Zsqrtd 2) * q' := by
    dsimp only [e]
    rw [sub_mul, mul_assoc, mul_comm q (star y), ← mul_assoc, ← norm_eq_mul_conj]
    change e - (s : Zsqrtd 2) * q = e - (m : Zsqrtd 2) * q'
    rw [hsq]
  have h := congrArg Zsqrtd.norm hf
  rw [Zsqrtd.norm_mul, norm_conj] at h
  have rb := rounded_square e.re m hm0
  have ib := rounded_square e.im m hm0
  have h' : (e - (m : Zsqrtd 2) * q').norm =
      (e.re - m * e.re.bdiv m) ^ 2 - 2 * (e.im - m * e.im.bdiv m) ^ 2 := by
    simp [norm_def, q']; ring
  rw [h'] at h
  have hlo : -2 * (m : ℤ) ^ 2 ≤ 4 * ((x - y * q).norm * s) := by
    rw [h]
    nlinarith [sq_nonneg (e.re - m * e.re.bdiv m), ib]
  have hhi : 4 * ((x - y * q).norm * s) ≤ (m : ℤ) ^ 2 := by
    rw [h]
    nlinarith [rb, sq_nonneg (e.im - m * e.im.bdiv m)]
  have habs : 4 * |(x - y * q).norm * s| ≤ 2 * (m : ℤ) ^ 2 := by
    rcases abs_choice ((x - y * q).norm * s) with hs_eq | hs_eq <;> rw [hs_eq] <;>
      linarith only [hlo, hhi]
  have hm2 : 0 < (m : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hm0)
  have hlt : |(x - y * q).norm| * |s| < |s| * |s| := by
    rw [← abs_mul, show |s| * |s| = (m : ℤ) ^ 2 by
      dsimp [m]; rw [← Int.natCast_natAbs s]; ring]
    linarith only [habs, hm2]
  exact (mul_lt_mul_iff_of_pos_right (abs_pos.mpr hs0)).mp hlt

private noncomputable def quotient (x y : Zsqrtd 2) : Zsqrtd 2 :=
  if h : y = 0 then 0 else (division x y h).choose

noncomputable local instance : EuclideanDomain (Zsqrtd 2) where
  quotient := quotient
  quotient_zero _ := dif_pos rfl
  remainder x y := x - y * quotient x y
  quotient_mul_add_remainder_eq x y := by ring
  r x y := x.norm.natAbs < y.norm.natAbs
  r_wellFounded := (measure fun x : Zsqrtd 2 => x.norm.natAbs).wf
  remainder_lt x y hy := by
    rw [quotient, dif_neg hy]
    have transfer (a b : ℤ) (h : |a| < |b|) : a.natAbs < b.natAbs := by
      simp only [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    exact transfer _ _ (division x y hy).choose_spec
  mul_left_not_lt x y hy := by
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]
    have hb := Nat.pos_of_ne_zero (fun h => hy (eq_zero_of_norm_zero _ (Int.natAbs_eq_zero.mp h)))
    nlinarith only [Nat.mul_le_mul_left x.norm.natAbs hb]

private noncomputable def rt2 : ℝ := Real.sqrt 2

private theorem rt2_sq : rt2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem rt2_bounds : 1 < rt2 ∧ rt2 < 3 / 2 := by
  have h1 : (1 : ℝ) ^ 2 < rt2 ^ 2 := by rw [rt2_sq]; norm_num
  have h2 : rt2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [rt2_sq]; norm_num
  have hnn : 0 ≤ rt2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def val2 : Zsqrtd 2 →+* ℝ where
  toFun z := z.re + z.im * rt2
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intro x y; simp; ring
  map_mul' := by
    intro x y
    simp only [re_mul, im_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(x.im : ℝ) * y.im * rt2_sq

private def normHom2 : Zsqrtd 2 →* ℤ where
  toFun := Zsqrtd.norm
  map_one' := Zsqrtd.norm_one
  map_mul' := Zsqrtd.norm_mul

private def eps2 : (Zsqrtd 2)ˣ := ⟨⟨1, 1⟩, ⟨-1, 1⟩, by decide, by decide⟩

private theorem eps2_val : val2 (eps2 : Zsqrtd 2) = 1 + rt2 := by simp [val2, eps2]

private theorem unit_in_interval2 (u : (Zsqrtd 2)ˣ) (hl : 1 ≤ val2 (u : Zsqrtd 2))
    (hh : val2 (u : Zsqrtd 2) < val2 (eps2 : Zsqrtd 2)) : u = 1 := by
  let x : Zsqrtd 2 := u
  have hnorm : x.norm = 1 ∨ x.norm = -1 := Int.isUnit_iff.mp (u.isUnit.map normHom2)
  have hprod : val2 x * val2 (star x) = (x.norm : ℝ) := by
    simp only [val2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, re_star, im_star, norm_def,
      Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(x.im : ℝ) ^ 2 * rt2_sq
  have hstar_abs : -1 ≤ val2 (star x) ∧ val2 (star x) ≤ 1 := by
    have h1 : |val2 x * val2 (star x)| = 1 := by
      rw [hprod]
      rcases hnorm with hn | hn <;> simp [hn]
    rw [abs_mul] at h1
    have hvx : 1 ≤ |val2 x| := le_trans hl (le_abs_self _)
    have hvs : |val2 (star x)| ≤ 1 := by nlinarith [abs_nonneg (val2 (star x))]
    exact abs_le.mp hvs
  rw [eps2_val] at hh
  have hvx_val : val2 x = x.re + x.im * rt2 := rfl
  have hvs_val : val2 (star x) = x.re - x.im * rt2 := by simp [val2]; ring
  have hre : (0 : ℝ) ≤ 2 * x.re ∧ 2 * (x.re : ℝ) < 7 / 2 := by
    have := rt2_bounds
    constructor <;> linarith
  have him : (0 : ℝ) ≤ 2 * (x.im : ℝ) * rt2 ∧ 2 * (x.im : ℝ) * rt2 < 7 / 2 := by
    have := rt2_bounds
    constructor <;> linarith
  have hxre : x.re = 0 ∨ x.re = 1 := by
    have h0 : (0 : ℝ) ≤ x.re := by linarith
    have h2 : (x.re : ℝ) < 2 := by linarith
    have : (0 : ℤ) ≤ x.re := by exact_mod_cast h0
    have : x.re < 2 := by exact_mod_cast h2
    omega
  have hxim : x.im = 0 ∨ x.im = 1 := by
    have := rt2_bounds
    have h0 : (0 : ℝ) ≤ x.im := by nlinarith
    have h2 : (x.im : ℝ) < 2 := by nlinarith
    have : (0 : ℤ) ≤ x.im := by exact_mod_cast h0
    have : x.im < 2 := by exact_mod_cast h2
    omega
  apply Units.ext
  change x = 1
  rcases hxre with hre0 | hre1 <;> rcases hxim with him0 | him1
  · exfalso; simp [norm_def, hre0, him0] at hnorm
  · exfalso; simp [norm_def, hre0, him1] at hnorm
  · exact Zsqrtd.ext hre1 him0
  · exfalso; rw [hvx_val, hre1, him1] at hh; push_cast at hh; linarith

private theorem val2_zpow (u : (Zsqrtd 2)ˣ) (n : ℤ) :
    val2 ((u ^ n : (Zsqrtd 2)ˣ) : Zsqrtd 2) = val2 (u : Zsqrtd 2) ^ n := by
  change ((Units.map val2.toMonoidHom (u ^ n) : ℝˣ) : ℝ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem positive_units2 (u : (Zsqrtd 2)ˣ) (hu : 0 < val2 (u : Zsqrtd 2)) :
    ∃ n : ℤ, u = eps2 ^ n := by
  have hegt : 1 < val2 (eps2 : Zsqrtd 2) := by rw [eps2_val]; linarith [rt2_bounds.1]
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow hu hegt
  let v : (Zsqrtd 2)ˣ := u / eps2 ^ n
  have epos : 0 < val2 (eps2 : Zsqrtd 2) := lt_trans zero_lt_one hegt
  have vp : val2 (v : Zsqrtd 2) = val2 (u : Zsqrtd 2) / val2 (eps2 : Zsqrtd 2) ^ n := by
    change val2 ((u : Zsqrtd 2) * ↑((eps2 ^ n)⁻¹ : (Zsqrtd 2)ˣ)) = _
    rw [map_mul, map_units_inv, val2_zpow, div_eq_mul_inv]
  have hvl : 1 ≤ val2 (v : Zsqrtd 2) := by
    rw [vp, le_div_iff₀ (zpow_pos epos _), one_mul]
    exact hn
  have hvh : val2 (v : Zsqrtd 2) < val2 (eps2 : Zsqrtd 2) := by
    rw [vp, div_lt_iff₀ (zpow_pos epos _)]
    rwa [zpow_add_one₀ epos.ne', mul_comm] at hn'
  exact ⟨n, div_eq_one.mp (unit_in_interval2 v hvl hvh)⟩

private theorem all_units2 (u : (Zsqrtd 2)ˣ) : ∃ n : ℤ, u = eps2 ^ n ∨ u = -(eps2 ^ n) := by
  have hne : val2 (u : Zsqrtd 2) ≠ 0 := (u.isUnit.map val2).ne_zero
  rcases lt_or_gt_of_ne hne with h | h
  · have hn : 0 < val2 ((-u : (Zsqrtd 2)ˣ) : Zsqrtd 2) := by simpa using h
    obtain ⟨n, hn⟩ := positive_units2 (-u) hn
    exact ⟨n, Or.inr (by rw [← hn, neg_neg])⟩
  · exact (positive_units2 u h).imp (fun _ hm => Or.inl hm)

private theorem unit_mod_cubes2 (u : (Zsqrtd 2)ˣ) :
    ∃ t : (Zsqrtd 2)ˣ, u = t ^ 3 ∨ u = eps2 * t ^ 3 ∨ u = eps2⁻¹ * t ^ 3 := by
  obtain ⟨n, hn | hn⟩ := all_units2 u
  · rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
    · refine ⟨eps2 ^ (n / 3), Or.inl ?_⟩
      conv_lhs => rw [hn, show n = (n / 3) * 3 by omega, zpow_mul, zpow_ofNat]
    · refine ⟨eps2 ^ (n / 3), Or.inr (Or.inl ?_)⟩
      conv_lhs => rw [hn, show n = 1 + (n / 3) * 3 by omega, zpow_add, zpow_one, zpow_mul, zpow_ofNat]
    · refine ⟨eps2 ^ (n / 3 + 1), Or.inr (Or.inr ?_)⟩
      conv_lhs => rw [hn, show n = -1 + (n / 3 + 1) * 3 by omega, zpow_add, zpow_neg_one, zpow_mul, zpow_ofNat]
  · rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
    · refine ⟨-(eps2 ^ (n / 3)), Or.inl ?_⟩
      conv_lhs => rw [hn, show n = (n / 3) * 3 by omega, zpow_mul, zpow_ofNat]
      rw [(by decide : Odd 3).neg_pow]
    · refine ⟨-(eps2 ^ (n / 3)), Or.inr (Or.inl ?_)⟩
      conv_lhs => rw [hn, show n = 1 + (n / 3) * 3 by omega, zpow_add, zpow_one, zpow_mul, zpow_ofNat]
      rw [(by decide : Odd 3).neg_pow, mul_neg]
    · refine ⟨-(eps2 ^ (n / 3 + 1)), Or.inr (Or.inr ?_)⟩
      conv_lhs => rw [hn, show n = -1 + (n / 3 + 1) * 3 by omega, zpow_add, zpow_neg_one, zpow_mul, zpow_ofNat]
      rw [(by decide : Odd 3).neg_pow, mul_neg]

-- The coefficient of √2 in `(1 + √2) * (a + b*√2)^3` cannot equal 5.
private theorem thue50 (a b : ℤ) (h : a ^ 3 + 3 * a ^ 2 * b + 6 * a * b ^ 2 + 2 * b ^ 3 = 5) :
    False := by
  have hmod : (a : ZMod 5) ^ 3 + 3 * (a : ZMod 5) ^ 2 * b +
      6 * (a : ZMod 5) * (b : ZMod 5) ^ 2 + 2 * (b : ZMod 5) ^ 3 = 0 := by
    have hc := congrArg (Int.castRingHom (ZMod 5)) h
    simpa [show (5 : ZMod 5) = 0 by decide] using hc
  have test : ∀ a b : ZMod 5, a ^ 3 + 3 * a ^ 2 * b + 6 * a * b ^ 2 + 2 * b ^ 3 = 0 →
      a = 0 ∧ b = 0 := by decide
  obtain ⟨ha, hb⟩ := test _ _ hmod
  obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha
  obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb
  have hd : (125 : ℤ) ∣ 5 := ⟨a' ^ 3 + 3 * a' ^ 2 * b' + 6 * a' * b' ^ 2 + 2 * b' ^ 3, by
    rw [← h]
    ring⟩
  norm_num at hd

private theorem mordell50 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 50 := by
  intro h
  have hy8 := residue (by decide : 0 < 8) h (· = 7) (by decide)
  have hy2 : y % 2 = 1 := by
    omega
  have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 50 := by exact_mod_cast h
  have prime5 : Prime (5 : ℤ) := by decide
  have hy5 : ¬ (5 : ℤ) ∣ (y : ℤ) := by
    intro hd
    obtain ⟨v, hv⟩ := hd
    have hx5 : (5 : ℤ) ∣ (x : ℤ) ^ 2 := ⟨25 * v ^ 3 + 10, by rw [hz, hv]; ring⟩
    obtain ⟨u, hu⟩ := prime5.dvd_of_dvd_pow hx5
    have he : u ^ 2 = 5 * v ^ 3 + 2 := by rw [hu, hv] at hz; nlinarith only [hz]
    have he' : (u : ZMod 5) ^ 2 = 2 := by
      have hc := congrArg (Int.castRingHom (ZMod 5)) he
      simpa [show (5 : ZMod 5) = 0 by decide] using hc
    exact (by decide : ∀ u : ZMod 5, u ^ 2 ≠ 2) _ he'
  have hcop2 : IsCoprime (y : ℤ) 2 := by
    symm
    apply Int.prime_two.irreducible.coprime_iff_not_dvd.mpr
    exact_mod_cast (show ¬ 2 ∣ y by omega)
  have hcop5 : IsCoprime (y : ℤ) 5 :=
    (prime5.irreducible.coprime_iff_not_dvd.mpr hy5).symm
  have hic : IsCoprime (((y : ℤ) : Zsqrtd 2) ^ 3) (100 : Zsqrtd 2) := by
    have hi := ((hcop2.mul_right hcop5).pow_left (m := 3)).pow_right (n := 2)
    have hj := hi.map (Int.castRingHom (Zsqrtd 2))
    norm_num at hj ⊢
    exact hj
  -- The conjugate factors are coprime since their product divides a power of y,
  -- and every common divisor divides 100.
  let z : Zsqrtd 2 := ⟨x, 5⟩
  have hzn : z.norm = (y : ℤ) ^ 3 := by
    simp [z, Zsqrtd.norm_def]
    nlinarith only [hz]
  have hprod : z * star z = (((y : ℤ) : Zsqrtd 2)) ^ 3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hzn, Int.cast_pow]
  have hdiff : (z - star z) * (⟨0, 5⟩ : Zsqrtd 2) = 100 := by
    apply Zsqrtd.ext <;> simp [z, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hrel : IsRelPrime z (star z) := by
    intro g hg hg'
    apply hic.isRelPrime
    · rw [← hprod]; exact hg.trans (dvd_mul_right _ _)
    · rw [← hdiff]; exact (dvd_sub hg hg').trans (dvd_mul_right _ _)
  let _ := IsBezout.toGCDDomain (Zsqrtd 2)
  obtain ⟨w, u, hw⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hrel) hprod
  obtain ⟨t, ht0 | ht1 | htm1⟩ := unit_mod_cubes2 u
  · let v : Zsqrtd 2 := w * (t : Zsqrtd 2)
    have hcube : z = v ^ 3 := by
      rw [← hw, ht0, Units.val_pow_eq_pow_val]
      dsimp [v]
      ring
    have hn : v.norm = (y : ℤ) := (show Odd 3 by decide).strictMono_pow.injective (by
      have hn := congrArg normHom2 hcube.symm
      rw [map_pow] at hn
      exact hn.trans hzn)
    have him : 5 = v.im * (3 * v.re ^ 2 + 2 * v.im ^ 2) := by
      have hi := congrArg Zsqrtd.im hcube
      simp only [z, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hi
      ring_nf at hi ⊢
      exact hi
    have hb : 0 < v.im := by
      by_contra! hle
      nlinarith only [him, mul_nonpos_of_nonpos_of_nonneg hle
        (show 0 ≤ 3 * v.re ^ 2 + 2 * v.im ^ 2 by positivity)]
    have hb1 : v.im = 1 := by
      by_contra hne
      have hb2 : 2 ≤ v.im := by omega
      have hb4 : 4 ≤ v.im ^ 2 := by nlinarith [sq_nonneg (v.im - 2)]
      have hfactor : 8 ≤ 3 * v.re ^ 2 + 2 * v.im ^ 2 := by nlinarith [sq_nonneg v.re]
      have := mul_le_mul hb2 hfactor (by decide) hb.le
      omega
    have ha1 : v.re ^ 2 = 1 := by rw [hb1] at him; norm_num at him; omega
    rw [Zsqrtd.norm_def, hb1, ← pow_two, ha1] at hn
    omega
  · let v : Zsqrtd 2 := w * (t : Zsqrtd 2)
    have hcube : z = (eps2 : Zsqrtd 2) * v ^ 3 := by
      rw [← hw, ht1, Units.val_mul, Units.val_pow_eq_pow_val]
      dsimp [v]
      ring
    apply thue50 v.re v.im
    have hi := congrArg Zsqrtd.im hcube
    simp only [z, eps2, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hi
    change 5 = _ at hi
    ring_nf at hi ⊢
    exact hi.symm
  · let v : Zsqrtd 2 := w * (t : Zsqrtd 2)
    have hcube : z = (eps2⁻¹ : (Zsqrtd 2)ˣ) * v ^ 3 := by
      rw [← hw, htm1, Units.val_mul, Units.val_pow_eq_pow_val]
      dsimp [v]
      ring
    apply thue50 v.re (-v.im)
    have hi := congrArg Zsqrtd.im hcube
    have hinv : ((eps2⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2) = ⟨-1, 1⟩ := rfl
    rw [hinv] at hi
    simp only [z, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hi
    change 5 = _ at hi
    ring_nf at hi ⊢
    exact hi.symm

end MordellSqrtTwo

theorem OMA.solution : OMA.R_oeis_a075788_R1_H3_R1.H1 := by
  intro k hk x y
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mordell14 x y
  · exact mordell34 x y
  · exact mordell42 x y
  · exact MordellSqrtTwo.mordell50 x y
  · exact mordell58 x y
  · exact mordell70 x y
  · exact mordell78 x y
  · exact mordell86 x y
  · exact mordell90 x y
