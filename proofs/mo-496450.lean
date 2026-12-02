import OMAStatements.S_mo_496450
import Mathlib

namespace OMA.W286

open WeierstrassCurve WeierstrassCurve.Affine

lemma vsum {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) (h : padicValRat 2 q < padicValRat 2 r) :
    q + r ≠ 0 ∧ padicValRat 2 (q + r) = padicValRat 2 q := by
  have hne : q + r ≠ 0 := by
    intro h0
    have : q = -r := by linarith
    rw [this, padicValRat.neg] at h
    exact lt_irrefl _ h
  exact ⟨hne, padicValRat.add_eq_of_lt hne hq hr h⟩

lemma vnat (n : ℕ) : 0 ≤ padicValRat 2 (n : ℚ) := by
  rw [padicValRat.of_nat]; exact Int.natCast_nonneg _

lemma v4 : padicValRat 2 (4 : ℚ) = 2 := by
  have : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
  rw [this, padicValRat.pow]
  have h2 : padicValRat 2 ((2 : ℕ) : ℚ) = 1 := padicValRat.self (by norm_num)
  simp only [Nat.cast_ofNat] at h2
  rw [h2]; norm_num

lemma pell_pos (k : ℕ) : 1 ≤ (OMA.S_mo_496450.pell k).1 := by
  induction k with
  | zero => simp [OMA.S_mo_496450.pell]
  | succ k ih => simp only [OMA.S_mo_496450.pell]; omega

lemma pell_b_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (OMA.S_mo_496450.pell k).2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [OMA.S_mo_496450.pell]
  have := pell_pos j; omega

lemma pell_eq (k : ℕ) : ((OMA.S_mo_496450.pell k).1 : ℚ) ^ 2 =
    3 * ((OMA.S_mo_496450.pell k).2 : ℚ) ^ 2 + 1 := by
  induction k with
  | zero => simp [OMA.S_mo_496450.pell]
  | succ k ih =>
    simp only [OMA.S_mo_496450.pell]; push_cast
    linear_combination ih

lemma eqn {k : ℕ} {x y : ℚ} (h : (OMA.S_mo_496450.E k).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - ((OMA.S_mo_496450.pell k).1 : ℚ) ^ 2 := by
  have := (equation_iff _ _).1 h.1
  simp only [OMA.S_mo_496450.E] at this
  linear_combination this

lemma dbl {k : ℕ} {x y : ℚ} (h : (OMA.S_mo_496450.E k).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h' : (OMA.S_mo_496450.E k).toAffine.Nonsingular
      (x * (x ^ 3 + 8 * ((OMA.S_mo_496450.pell k).1 : ℚ) ^ 2) / (4 * y ^ 2))
      ((OMA.S_mo_496450.E k).toAffine.addY x x y ((OMA.S_mo_496450.E k).toAffine.slope x x y y)),
    (Point.some x y h + Point.some x y h) = Point.some _ _ h' := by
  have hne : y ≠ (OMA.S_mo_496450.E k).toAffine.negY x y := by
    simp only [negY, OMA.S_mo_496450.E]
    intro h0; apply hy; linarith
  rw [Point.add_self_of_Y_ne hne]
  have hx : (OMA.S_mo_496450.E k).toAffine.addX x x ((OMA.S_mo_496450.E k).toAffine.slope x x y y)
      = x * (x ^ 3 + 8 * ((OMA.S_mo_496450.pell k).1 : ℚ) ^ 2) / (4 * y ^ 2) := by
    rw [slope_of_Y_ne rfl hne]
    simp only [addX, negY, OMA.S_mo_496450.E]
    have e := eqn h
    have hy2 : y - -y ≠ 0 := by intro h0; apply hy; linarith
    rw [show y - (-y - 0 * x - 0) = 2 * y by ring,
      show 3 * x ^ 2 + 2 * 0 * x + 0 - 0 * y = 3 * x ^ 2 by ring]
    have h4 : (4 : ℚ) * y ^ 2 ≠ 0 := by positivity
    have hT : (3 * x ^ 2 / (2 * y)) ^ 2 = 9 * x ^ 4 / (4 * y ^ 2) := by rw [div_pow]; ring
    have hc : 9 * x ^ 4 / (4 * y ^ 2) * (4 * y ^ 2) = 9 * x ^ 4 := div_mul_cancel₀ _ h4
    rw [hT, eq_div_iff h4]
    linear_combination hc - 8 * x * e
  have := nonsingular_add h h (fun hxy => hne hxy.2)
  rw [hx] at this
  exact ⟨this, by congr 1⟩

lemma step {k : ℕ} {x y : ℚ} (h : (OMA.S_mo_496450.E k).toAffine.Nonsingular x y)
    (hv : padicValRat 2 x < 0) :
    ∃ x' y' h', (Point.some x y h + Point.some x y h : (OMA.S_mo_496450.E k).toAffine.Point)
      = Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 := by
  set A : ℚ := ((OMA.S_mo_496450.pell k).1 : ℚ) ^ 2 with hA
  have hA0 : A ≠ 0 := by
    have := pell_pos k
    rw [hA]; positivity
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have e := eqn h
  have vx3 : padicValRat 2 (x ^ 3) = 3 * padicValRat 2 x := by
    rw [padicValRat.pow]; push_cast; ring
  have vA : 0 ≤ padicValRat 2 A := by
    have : A = ((((OMA.S_mo_496450.pell k).1) ^ 2 : ℕ) : ℚ) := by rw [hA]; push_cast; ring
    rw [this]; exact vnat _
  have v8A : 0 ≤ padicValRat 2 (8 * A) := by
    have : 8 * A = (((8 * ((OMA.S_mo_496450.pell k).1) ^ 2) : ℕ) : ℚ) := by rw [hA]; push_cast; ring
    rw [this]; exact vnat _
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx0
  obtain ⟨hs1, vs1⟩ := vsum hx3 (by simpa using hA0 : -A ≠ 0) (by rw [padicValRat.neg]; omega)
  obtain ⟨hs2, vs2⟩ := vsum hx3 (by positivity : 8 * A ≠ 0) (by omega)
  have hy2 : y ^ 2 = x ^ 3 + -A := by rw [e]; ring
  have hy : y ≠ 0 := by
    intro h0; rw [h0] at hy2; exact hs1 (by simpa using hy2.symm)
  obtain ⟨h', hh⟩ := dbl h hy
  refine ⟨_, _, h', hh, ?_⟩
  have h4 : (4 : ℚ) * y ^ 2 ≠ 0 := by positivity
  rw [padicValRat.div (mul_ne_zero hx0 hs2) h4, padicValRat.mul hx0 hs2,
    padicValRat.mul (by norm_num) (pow_ne_zero _ hy), v4, hy2, vs1, vs2]
  ring

lemma iter {k : ℕ} (Q : (OMA.S_mo_496450.E k).toAffine.Point) (x y : ℚ)
    (h : (OMA.S_mo_496450.E k).toAffine.Nonsingular x y) (hQ : Q = Point.some x y h)
    (hv : padicValRat 2 x < 0) (m : ℕ) :
    ∃ x' y' h', (2 ^ m) • Q = Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 * m := by
  induction m with
  | zero => exact ⟨x, y, h, by simp [hQ], by simp⟩
  | succ m ih =>
    obtain ⟨x1, y1, h1, e1, v1⟩ := ih
    obtain ⟨x2, y2, h2, e2, v2⟩ := step h1 (by rw [v1]; omega)
    refine ⟨x2, y2, h2, ?_, by rw [v2, v1]; push_cast; ring⟩
    rw [show 2 ^ (m+1) • Q = 2 • (2 ^ m • Q) by rw [pow_succ, mul_comm, mul_smul], two_nsmul, e1, e2]

end OMA.W286

open WeierstrassCurve WeierstrassCurve.Affine in
theorem OMA.solution : type_of% @OMA.S_mo_496450.main := by
  intro k hk
  set a : ℕ := (OMA.S_mo_496450.pell k).1 with ha
  set b : ℕ := (OMA.S_mo_496450.pell k).2 with hb
  have pe := OMA.W286.pell_eq k
  rw [← ha, ← hb] at pe
  have hb1 : 1 ≤ b := OMA.W286.pell_b_pos k hk
  have hP : (OMA.S_mo_496450.E k).toAffine.Nonsingular ((a : ℚ) ^ 2 + (b : ℚ) ^ 2)
      ((b : ℚ) * (3 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2)) := by
    rw [nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [equation_iff]
      simp only [OMA.S_mo_496450.E, ← ha]
      linear_combination (-(a:ℚ) ^ 2 * ((a:ℚ) ^ 2 - 3 * (b:ℚ) ^ 2 + 1)) * pe
    · simp only [OMA.S_mo_496450.E]
      have : (3 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2) = ((3 + 8 * b ^ 2 : ℕ) : ℚ) := by
        push_cast; linear_combination 3 * pe
      rw [this]
      have : (1 : ℚ) ≤ b := by exact_mod_cast hb1
      have : (0 : ℚ) < ((3 + 8 * b ^ 2 : ℕ) : ℚ) := by positivity
      intro h0
      nlinarith
  have hy0 : (b : ℚ) * (3 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2) ≠ 0 := by
    have : (3 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2) = ((3 + 8 * b ^ 2 : ℕ) : ℚ) := by
      push_cast; linear_combination 3 * pe
    rw [this]
    have : (1 : ℚ) ≤ b := by exact_mod_cast hb1
    positivity
  obtain ⟨h2, e2⟩ := OMA.W286.dbl hP hy0
  set X := (a : ℚ) ^ 2 + (b : ℚ) ^ 2 with hX
  set Y := (b : ℚ) * (3 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2) with hY
  have hv : padicValRat 2 (X * (X ^ 3 + 8 * ((OMA.S_mo_496450.pell k).1 : ℚ) ^ 2) / (4 * Y ^ 2))
      < 0 := by
    have hXn : X = ((4 * b ^ 2 + 1 : ℕ) : ℚ) := by
      rw [hX]; push_cast; linear_combination pe
    have hZn : X ^ 3 + 8 * ((OMA.S_mo_496450.pell k).1 : ℚ) ^ 2 =
        (((4 * b ^ 2 + 1) ^ 3 + 8 * a ^ 2 : ℕ) : ℚ) := by
      rw [hXn, ← ha]; push_cast; ring
    have hYn : Y ^ 2 = (((b * (3 + 8 * b ^ 2)) ^ 2 : ℕ) : ℚ) := by
      rw [hY]; push_cast
      have : (3 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2) = 3 + 8 * (b : ℚ) ^ 2 := by
        linear_combination 3 * pe
      rw [this]
    have hodd1 : ¬ 2 ∣ (4 * b ^ 2 + 1) := by omega
    have hodd2 : ¬ 2 ∣ ((4 * b ^ 2 + 1) ^ 3 + 8 * a ^ 2) := by
      intro hd
      have : 2 ∣ (4 * b ^ 2 + 1) ^ 3 := by
        have h8 : 2 ∣ 8 * a ^ 2 := ⟨4 * a ^ 2, by ring⟩
        exact (Nat.dvd_add_right h8).1 (by rwa [add_comm] at hd)
      exact hodd1 (Nat.prime_two.dvd_of_dvd_pow this)
    have v1 : padicValRat 2 X = 0 := by
      rw [hXn, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hodd1]; rfl
    have v2 : padicValRat 2 (X ^ 3 + 8 * ((OMA.S_mo_496450.pell k).1 : ℚ) ^ 2) = 0 := by
      rw [hZn, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hodd2]; rfl
    have v3 : 0 ≤ padicValRat 2 (Y ^ 2) := by rw [hYn]; exact OMA.W286.vnat _
    have hX0 : X ≠ 0 := by rw [hXn]; positivity
    have hZ0 : X ^ 3 + 8 * ((OMA.S_mo_496450.pell k).1 : ℚ) ^ 2 ≠ 0 := by
      rw [hZn]; positivity
    rw [padicValRat.div (mul_ne_zero hX0 hZ0) (by positivity), padicValRat.mul hX0 hZ0,
      padicValRat.mul (by norm_num) (pow_ne_zero _ hy0), OMA.W286.v4, v1, v2]
    linarith
  set Q0 : (OMA.S_mo_496450.E k).toAffine.Point := Point.some _ _ h2 with hQ0
  have it := OMA.W286.iter Q0 _ _ h2 rfl hv
  set P : (OMA.S_mo_496450.E k).toAffine.Point := Point.some _ _ hP with hPdef
  have hQP : Q0 = 2 • P := by rw [two_nsmul, hPdef, e2]
  have inj : Function.Injective (fun m : ℕ => (2 ^ m) • Q0) := by
    intro m n hmn
    obtain ⟨x1, y1, h1, e1, v1⟩ := it m
    obtain ⟨x2, y2, h2', e2', v2⟩ := it n
    simp only at hmn
    rw [e1, e2'] at hmn
    simp only [Point.some.injEq] at hmn
    rw [hmn.1] at v1
    rw [v1] at v2
    have : (m : ℤ) = n := by linarith
    exact_mod_cast this
  refine ⟨P, ?_⟩
  by_contra hne
  have hfin : IsOfFinAddOrder P := by
    by_contra h'; exact hne (addOrderOf_eq_zero_iff.2 h')
  have hfin2 : IsOfFinAddOrder Q0 := by rw [hQP]; exact hfin.nsmul
  have hpos := hfin2.addOrderOf_pos
  obtain ⟨m, n, hmn, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ℕ => (⟨2 ^ m % addOrderOf Q0, Nat.mod_lt _ hpos⟩ : Fin (addOrderOf Q0)))
  apply hmn
  apply inj
  simp only [Fin.mk.injEq] at hf
  simp only
  rw [← mod_addOrderOf_nsmul, hf, mod_addOrderOf_nsmul]
