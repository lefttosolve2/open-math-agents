import OMAReductions.R_oeis_a384132_R1_H2_R1

-- Credit: @para1lel

namespace CubeFour

open OMA.S_oeis_a384132

variable {R : Type*}

def sectorK [Ring R] (a b : R) : R := a ^ 2 + 3 * a * b + 3 * b ^ 2

def sectorX [Ring R] (a b : R) : R := a ^ 2 - 3 * a * b + 3 * b ^ 2

def sectorY [Ring R] (a b : R) : R := 3 * a * b - (a ^ 2 - 3 * b ^ 2)

def sectorZ [Ring R] (a b : R) : R := 3 * a * b + (a ^ 2 - 3 * b ^ 2)

def sectorW [Ring R] (a b : R) : R := 6 * a * b

theorem sector_cube_identity [CommRing R] (a b : R) :
    sectorX a b ^ 3 + sectorY a b ^ 3 + sectorZ a b ^ 3 + sectorW a b ^ 3 =
      sectorK a b ^ 3 := by
  unfold sectorX sectorY sectorZ sectorW sectorK
  ring

section Ordered

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a b : R}

theorem sector_x_pos (hb : b ≠ 0) : 0 < sectorX a b := by
  unfold sectorX
  nlinarith only [sq_nonneg (2 * a - 3 * b), sq_pos_of_ne_zero hb]

/-- The three inequalities describe exactly when all four coordinates are positive. -/
theorem sector_positive_iff :
    (0 < sectorX a b ∧ 0 < sectorY a b ∧ 0 < sectorZ a b ∧ 0 < sectorW a b) ↔
      (0 < a * b ∧ 3 * b ^ 2 - 3 * a * b < a ^ 2 ∧ a ^ 2 < 3 * a * b + 3 * b ^ 2) := by
  constructor
  · rintro ⟨_, hy, hz, hw⟩
    unfold sectorY at hy
    unfold sectorZ at hz
    unfold sectorW at hw
    exact ⟨by nlinarith only [hw], by nlinarith only [hz], by nlinarith only [hy]⟩
  · rintro ⟨hab, hlo, hhi⟩
    have hb : b ≠ 0 := by rintro rfl; simp at hab
    refine ⟨sector_x_pos hb, ?_, ?_, ?_⟩
    · unfold sectorY
      nlinarith only [hhi]
    · unfold sectorZ
      nlinarith only [hlo]
    · unfold sectorW
      nlinarith only [hab]

theorem sector_x_lt_y_iff : sectorX a b < sectorY a b ↔ a ^ 2 < 3 * a * b := by
  unfold sectorX sectorY
  constructor <;> intro h <;> nlinarith only [h]

theorem sector_x_lt_z_iff : sectorX a b < sectorZ a b ↔ b ^ 2 < a * b := by
  unfold sectorX sectorZ
  constructor <;> intro h <;> nlinarith only [h]

theorem sector_y_lt_z_iff : sectorY a b < sectorZ a b ↔ 3 * b ^ 2 < a ^ 2 := by
  unfold sectorY sectorZ
  constructor <;> intro h <;> nlinarith only [h]

private theorem sector_x_lt_y_of_ab_le_bsq (hab : 0 < a * b) (h : a * b ≤ b ^ 2) :
    sectorX a b < sectorY a b := by
  have hmul : a ^ 2 * (a * b) ≤ (a * b) * (a * b) := calc
    _ ≤ a ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_left h (sq_nonneg a)
    _ = _ := by ring
  have ha : a ^ 2 ≤ a * b := (mul_le_mul_iff_left₀ hab).mp hmul
  exact sector_x_lt_y_iff.mpr (by nlinarith only [hab, ha])

theorem sector_w_largest (hab : 0 < a * b) (hy : 0 < sectorY a b) (hz : 0 < sectorZ a b) :
    sectorX a b < sectorW a b ∧ sectorY a b < sectorW a b ∧ sectorZ a b < sectorW a b := by
  have hsum : sectorY a b + sectorZ a b = sectorW a b := by
    unfold sectorY sectorZ sectorW
    ring
  have hyw : sectorY a b < sectorW a b := by linarith only [hsum, hz]
  have hzw : sectorZ a b < sectorW a b := by linarith only [hsum, hy]
  refine ⟨?_, hyw, hzw⟩
  rcases lt_or_ge (b ^ 2) (a * b) with h | h
  · exact (sector_x_lt_z_iff.mpr h).trans hzw
  · exact (sector_x_lt_y_of_ab_le_bsq hab h).trans hyw

theorem sector_x_eq_y_iff (ha : a ≠ 0) : sectorX a b = sectorY a b ↔ a = 3 * b := by
  constructor
  · intro h
    unfold sectorX sectorY at h
    have hprod : a * (a - 3 * b) = 0 := by nlinarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ha)
  · intro h
    subst a
    unfold sectorX sectorY
    ring

theorem sector_x_eq_z_iff (hb : b ≠ 0) : sectorX a b = sectorZ a b ↔ a = b := by
  constructor
  · intro h
    unfold sectorX sectorZ at h
    have hprod : (a - b) * b = 0 := by nlinarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hb)
  · rintro rfl
    unfold sectorX sectorZ
    ring

theorem sector_y_eq_z_iff : sectorY a b = sectorZ a b ↔ a ^ 2 = 3 * b ^ 2 := by
  unfold sectorY sectorZ
  constructor <;> intro h <;> nlinarith only [h]

theorem sector_distinct_iff (hab : 0 < a * b) (hy : 0 < sectorY a b) (hz : 0 < sectorZ a b) :
    [sectorX a b, sectorY a b, sectorZ a b, sectorW a b].Nodup ↔
      a ≠ b ∧ a ≠ 3 * b ∧ a ^ 2 ≠ 3 * b ^ 2 := by
  have ha : a ≠ 0 := by rintro rfl; simp at hab
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  obtain ⟨hxw, hyw, hzw⟩ := sector_w_largest hab hy hz
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, hxw.ne, hyw.ne, hzw.ne, sector_x_eq_y_iff ha,
    sector_x_eq_z_iff hb, sector_y_eq_z_iff]
  tauto

/-- Exact criterion for the coordinates in the displayed order. -/
theorem sector_sorted_iff :
    (0 < sectorX a b ∧ sectorX a b < sectorY a b ∧ sectorY a b < sectorZ a b ∧
      sectorZ a b < sectorW a b) ↔
    (0 < a * b ∧ 3 * b ^ 2 < a ^ 2 ∧ a ^ 2 < 3 * a * b) := by
  have hzw : sectorZ a b < sectorW a b ↔ 0 < sectorY a b := by
    unfold sectorY sectorZ sectorW
    constructor <;> intro h <;> nlinarith only [h]
  rw [sector_x_lt_y_iff, sector_y_lt_z_iff, hzw]
  constructor
  · rintro ⟨_, hxy, hyz, _⟩
    exact ⟨by nlinarith only [hxy, sq_nonneg a], hyz, hxy⟩
  · rintro ⟨hab, hyz, hxy⟩
    have hb : b ≠ 0 := by rintro rfl; simp at hab
    refine ⟨sector_x_pos hb, hxy, hyz, ?_⟩
    unfold sectorY
    nlinarith only [hxy, sq_nonneg b]

end Ordered

private theorem sector_ratio_products {a b : ℝ} (hb : b ≠ 0) :
    (a / b) * b ^ 2 = a * b ∧ (a / b) ^ 2 * b ^ 2 = a ^ 2 := by
  have h := div_mul_cancel₀ a hb
  exact ⟨by rw [pow_two, ← mul_assoc, h], by rw [← mul_pow, h]⟩

/-- The open ratio interval for positivity, including simultaneous negative parameters. -/
theorem sector_real_positive_iff (a b : ℝ) :
    (0 < sectorX a b ∧ 0 < sectorY a b ∧ 0 < sectorZ a b ∧ 0 < sectorW a b) ↔
    (b ≠ 0 ∧ (Real.sqrt 21 - 3) / 2 < a / b ∧ a / b < (Real.sqrt 21 + 3) / 2) := by
  rw [sector_positive_iff]
  by_cases hb : b = 0
  · simp [hb]
  let t := a / b
  obtain ⟨hprod, hsq⟩ := sector_ratio_products (a := a) hb
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have h3prod : 3 * a * b = (3 * t) * b ^ 2 := by
    change 3 * a * b = (3 * (a / b)) * b ^ 2
    calc
      _ = 3 * (a * b) := by ring
      _ = 3 * ((a / b) * b ^ 2) := by rw [hprod]
      _ = _ := by ring
  have hab : 0 < a * b ↔ 0 < t := by
    rw [← hprod]
    exact mul_pos_iff_of_pos_right hb2
  have hlo : 3 * b ^ 2 - 3 * a * b < a ^ 2 ↔ 3 - 3 * t < t ^ 2 := by
    rw [h3prod, ← hsq, ← sub_mul]
    exact mul_lt_mul_iff_left₀ hb2
  have hhi : a ^ 2 < 3 * a * b + 3 * b ^ 2 ↔ t ^ 2 < 3 * t + 3 := by
    rw [h3prod, ← hsq, ← add_mul]
    exact mul_lt_mul_iff_left₀ hb2
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hroot : (3 : ℝ) < Real.sqrt 21 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    norm_num [h21]
  have hy : t ^ 2 < 3 * t + 3 ↔ (3 - Real.sqrt 21) / 2 < t ∧
      t < (Real.sqrt 21 + 3) / 2 := by
    calc
      _ ↔ (2 * t - 3) ^ 2 < Real.sqrt 21 ^ 2 := by
        rw [h21]
        constructor <;> intro h <;> nlinarith only [h]
      _ ↔ _ := by
        rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_lt]
        constructor <;> rintro ⟨h₁, h₂⟩ <;>
          exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  have hz (ht : 0 < t) : 3 - 3 * t < t ^ 2 ↔ (Real.sqrt 21 - 3) / 2 < t := by
    calc
      _ ↔ Real.sqrt 21 ^ 2 < (2 * t + 3) ^ 2 := by
        rw [h21]
        constructor <;> intro h <;> nlinarith only [h]
      _ ↔ _ := by
        rw [sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith only [ht])]
        constructor <;> intro h <;> linarith only [h]
  rw [hab, hlo, hhi, hy]
  constructor
  · rintro ⟨ht, hlow, _, hupp⟩
    exact ⟨hb, (hz ht).mp hlow, hupp⟩
  · rintro ⟨_, hlow, hupp⟩
    have ht : 0 < t := by linarith only [hlow, hroot]
    exact ⟨ht, (hz ht).mpr hlow, by linarith only [ht, hroot], hupp⟩

/-- The comparisons that determine the four increasing orders as the ratio crosses
`1`, `√3`, and `3`. The coordinate `w` is greatest throughout the positivity interval. -/
theorem sector_real_orders {a b : ℝ} (hb : b ≠ 0) (ht : 0 < a / b) :
    (sectorX a b < sectorZ a b ↔ 1 < a / b) ∧
    (sectorY a b < sectorZ a b ↔ Real.sqrt 3 < a / b) ∧
    (sectorX a b < sectorY a b ↔ a / b < 3) := by
  obtain ⟨hprod, hsq⟩ := sector_ratio_products (a := a) hb
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [sector_x_lt_z_iff, ← hprod]
    simpa only [one_mul] using (mul_lt_mul_iff_left₀ hb2 (b := 1) (c := a / b))
  · rw [sector_y_lt_z_iff, ← hsq, mul_lt_mul_iff_left₀ hb2]
    calc
      _ ↔ Real.sqrt 3 ^ 2 < (a / b) ^ 2 := by rw [hsq3]
      _ ↔ _ := sq_lt_sq₀ (Real.sqrt_nonneg _) ht.le
  · have h3 : 3 * a * b = (3 * (a / b)) * b ^ 2 := calc
      _ = 3 * (a * b) := by ring
      _ = 3 * ((a / b) * b ^ 2) := by rw [hprod]
      _ = _ := by ring
    rw [sector_x_lt_y_iff, ← hsq, h3, mul_lt_mul_iff_left₀ hb2]
    simpa only [pow_two] using (mul_lt_mul_iff_left₀ ht (b := a / b) (c := 3))

/-- The displayed order `x < y < z < w` holds with positive coordinates precisely for
`√3 < a / b < 3`. -/
theorem sector_real_sorted_iff (a b : ℝ) :
    (0 < sectorX a b ∧ sectorX a b < sectorY a b ∧ sectorY a b < sectorZ a b ∧
      sectorZ a b < sectorW a b) ↔
    (b ≠ 0 ∧ Real.sqrt 3 < a / b ∧ a / b < 3) := by
  constructor
  · intro hs
    have hab := (sector_sorted_iff.mp hs).1
    have hb : b ≠ 0 := by rintro rfl; simp at hab
    have hprod := (sector_ratio_products (a := a) hb).1
    have ht := (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hb)).mp (hprod ▸ hab)
    obtain ⟨_, hyz, hxy⟩ := sector_real_orders hb ht
    exact ⟨hb, hyz.mp hs.2.2.1, hxy.mp hs.2.1⟩
  · rintro ⟨hb, hlo, hhi⟩
    have ht := (Real.sqrt_nonneg 3).trans_lt hlo
    have hprod := (sector_ratio_products (a := a) hb).1
    have hab : 0 < a * b := hprod ▸ mul_pos ht (sq_pos_of_ne_zero hb)
    obtain ⟨_, hyz, hxy⟩ := sector_real_orders hb ht
    exact sector_sorted_iff.mpr
      ⟨hab, sector_y_lt_z_iff.mp (hyz.mpr hlo), sector_x_lt_y_iff.mp (hxy.mpr hhi)⟩

/-- Within the positivity interval, the ratios `1`, `√3`, and `3` are precisely the collisions. -/
theorem sector_real_distinct_iff {a b : ℝ} (hlo : (Real.sqrt 21 - 3) / 2 < a / b)
    (hhi : a / b < (Real.sqrt 21 + 3) / 2) (hb : b ≠ 0) :
    [sectorX a b, sectorY a b, sectorZ a b, sectorW a b].Nodup ↔
      a / b ≠ 1 ∧ a / b ≠ Real.sqrt 3 ∧ a / b ≠ 3 := by
  have hp := (sector_real_positive_iff a b).mpr ⟨hb, hlo, hhi⟩
  have hab := (sector_positive_iff.mp hp).1
  obtain ⟨hprod, hsq⟩ := sector_ratio_products (a := a) hb
  have ht : 0 < a / b := (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hb)).mp (hprod ▸ hab)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hthree : a ^ 2 = 3 * b ^ 2 ↔ a / b = Real.sqrt 3 := by
    calc
      _ ↔ (a / b) ^ 2 = 3 := by rw [← hsq, mul_left_inj' (pow_ne_zero _ hb)]
      _ ↔ (a / b) ^ 2 = Real.sqrt 3 ^ 2 := by rw [hsq3]
      _ ↔ _ := by
        rw [sq_eq_sq_iff_eq_or_eq_neg]
        have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
        constructor
        · rintro (h | h)
          · exact h
          · linarith only [h, ht, hs]
        · exact Or.inl
  have hone : a / b = 1 ↔ a = b := by rw [div_eq_iff hb, one_mul]
  have hlast : a / b = 3 ↔ a = 3 * b := div_eq_iff hb
  simp only [sector_distinct_iff hab hp.2.1 hp.2.2.1, ne_eq, hthree, hone, hlast]
  tauto

private theorem sector_int_square_ne {a b : ℤ} (hb : b ≠ 0) : a ^ 2 ≠ 3 * b ^ 2 := by
  intro h
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hR : (a : ℝ) ^ 2 = 3 * (b : ℝ) ^ 2 := by exact_mod_cast h
  have hirr : Irrational (Real.sqrt 3) := by
    exact_mod_cast (show Nat.Prime 3 by norm_num).irrational_sqrt
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hq : (q : ℝ) ^ 2 = Real.sqrt 3 ^ 2 := by
    dsimp [q]
    push_cast
    rw [Real.sq_sqrt (by norm_num), div_pow, div_eq_iff (pow_ne_zero _ hbR)]
    exact hR
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with hpos | hneg
  · exact hirr.ne_rat q hpos.symm
  · apply hirr.ne_rat (-q)
    push_cast
    linarith only [hneg]

/-- For integer parameters in the positivity sector, the only collisions are `a = b` and
`a = 3 * b`. -/
theorem sector_int_distinct_iff {a b : ℤ} (hab : 0 < a * b) (hy : 0 < sectorY a b)
    (hz : 0 < sectorZ a b) :
    [sectorX a b, sectorY a b, sectorZ a b, sectorW a b].Nodup ↔ a ≠ b ∧ a ≠ 3 * b := by
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  rw [sector_distinct_iff hab hy hz, and_iff_left (sector_int_square_ne (a := a) hb)]

private theorem sector_int_witness {k x y z w : ℤ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hzw : z < w) (heq : x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 = k ^ 3) :
    IsSumOfFourDistinctCubes k.toNat := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hw := hz.trans hzw
  have hk : 0 ≤ k := by
    by_contra! hn
    have hk3 : k ^ 3 < 0 := (show Odd 3 by decide).pow_neg hn
    linarith only [heq, hk3, pow_pos hx 3, pow_pos hy 3, pow_pos hz 3, pow_pos hw 3]
  refine ⟨x.toNat, y.toNat, z.toNat, w.toNat, ?_, (Int.toNat_lt_toNat hy).mpr hxy,
    (Int.toNat_lt_toNat hz).mpr hyz, (Int.toNat_lt_toNat hw).mpr hzw, ?_⟩
  · exact (Int.toNat_lt_toNat hx).mpr hx
  · apply Int.ofNat_injective
    change ((x.toNat ^ 3 + y.toNat ^ 3 + z.toNat ^ 3 + w.toNat ^ 3 : ℕ) : ℤ) =
      ((k.toNat ^ 3 : ℕ) : ℤ)
    simp only [Int.natCast_add, Int.natCast_pow]
    rwa [Int.toNat_of_nonneg hx.le, Int.toNat_of_nonneg hy.le, Int.toNat_of_nonneg hz.le,
      Int.toNat_of_nonneg hw.le, Int.toNat_of_nonneg hk]

/-- Integer construction with the four coordinates already in the displayed order. -/
theorem sector_int_sorted {a b : ℤ} (hab : 0 < a * b)
    (hlo : 3 * b ^ 2 < a ^ 2) (hhi : a ^ 2 < 3 * a * b) :
    IsSumOfFourDistinctCubes (sectorK a b).toNat := by
  obtain ⟨hx, hxy, hyz, hzw⟩ := sector_sorted_iff.mpr ⟨hab, hlo, hhi⟩
  exact sector_int_witness hx hxy hyz hzw (sector_cube_identity a b)

/-- Integer construction in every viable sector. The hypotheses are division-free. -/
theorem sector_int_criterion {a b : ℤ} (hab : 0 < a * b)
    (hlo : 3 * b ^ 2 - 3 * a * b < a ^ 2) (hhi : a ^ 2 < 3 * a * b + 3 * b ^ 2)
    (hab_ne : a ≠ b) (ha3b : a ≠ 3 * b) : IsSumOfFourDistinctCubes (sectorK a b).toNat := by
  obtain ⟨hx, hy, hz, _⟩ := sector_positive_iff.mpr ⟨hab, hlo, hhi⟩
  have ha : a ≠ 0 := by rintro rfl; simp at hab
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  obtain ⟨_, hyw, hzw⟩ := sector_w_largest hab hy hz
  have hxy : sectorX a b ≠ sectorY a b := fun h ↦ ha3b ((sector_x_eq_y_iff ha).mp h)
  have hxz : sectorX a b ≠ sectorZ a b := fun h ↦ hab_ne ((sector_x_eq_z_iff hb).mp h)
  have hyz : sectorY a b ≠ sectorZ a b := fun h ↦ sector_int_square_ne hb (sector_y_eq_z_iff.mp h)
  have heq := sector_cube_identity a b
  rcases lt_or_gt_of_ne hxz with hxz | hzx
  · rcases lt_or_gt_of_ne hxy with hxy | hyx
    · rcases lt_or_gt_of_ne hyz with hyz | hzy
      · exact sector_int_witness hx hxy hyz hzw heq
      · exact sector_int_witness hx hxz hzy hyw (by linarith only [heq])
    · exact sector_int_witness hy hyx hxz hzw (by linarith only [heq])
  · have hxy := sector_x_lt_y_of_ab_le_bsq hab (le_of_not_gt fun h ↦
      hzx.not_gt (sector_x_lt_z_iff.mpr h))
    exact sector_int_witness hz hzx hxy hyw (by linarith only [heq])

/-- On `9 / 5 ≤ a / b ≤ 2`, the coordinates are already in increasing order. -/
theorem sector_of_nine_fifths_to_two {a b : ℤ} (hb : 0 < b) (hlo : 9 * b ≤ 5 * a)
    (hhi : a ≤ 2 * b) : IsSumOfFourDistinctCubes (sectorK a b).toNat := by
  have ha : 0 < a := by linarith only [hb, hlo]
  have hab := mul_pos ha hb
  have hlow := mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 5 * a + 9 * b by positivity)
  have hupp := mul_nonneg ha.le (sub_nonneg.mpr hhi)
  exact sector_int_sorted hab (by nlinarith only [hlow, sq_pos_of_ne_zero hb.ne'])
    (by nlinarith only [hupp, hab])

end CubeFour

theorem OMA.solution : OMA.R_oeis_a384132_R1_H2_R1.H1 := by
  intro a b hp hl hh h₁ h₃
  exact CubeFour.sector_int_criterion hp hl hh h₁ h₃
