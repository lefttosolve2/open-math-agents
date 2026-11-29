import OMAStatements.S_oeis_a084826

namespace OMA.R_oeis_a084826_R1
open OMA.S_oeis_a084826

-- Lower configurations follow the staggered grids in Eckard Specht’s cube packing table
-- (https://packomania.com/scu/scu.html). All coordinates and comparisons below are exact.

-- Bound the volume occupied by packings of five through seven balls.
-- Scores are normalized by multiplying the volume fraction by 60000 / pi.
def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≤ 7 → ∀ r : ℝ, 0 < r → Fits m r →
    80000 * (m : ℝ) * r ^ 3 ≤ ((if m = 5 then 7600 else if m = 6 then 8400 else 9000 : ℕ) : ℝ)

-- The cubic lattice density is an upper bound throughout this range.
def H2 : Prop :=
  ∀ m : ℕ, 8 ≤ m → m ≤ 30 → ∀ r : ℝ, 0 < r → Fits m r →
    80000 * (m : ℝ) * r ^ 3 ≤ 10000

-- Upper bounds for the later counts, including the narrow gap at 32 and 48.
def H3 : Prop :=
  ∀ m : ℕ, 31 ≤ m → m ≤ 62 → ∀ r : ℝ, 0 < r → Fits m r →
    80000 * (m : ℝ) * r ^ 3 ≤ ((if m = 31 then 10300 else if m = 32 then 10524
      else if m ≤ 47 then 10400 else if m = 48 then 10600 else if m ≤ 59 then 10525
      else if m = 60 then 10750 else if m = 61 then 10900 else 11100 : ℕ) : ℝ)

lemma certificateFits {n : ℕ} (rad den : ℤ) (hd : 0 < den)
    (p : Fin n → Fin 3 → ℤ)
    (hb : ∀ i t, rad ≤ p i t ∧ p i t ≤ den - rad)
    (hs : ∀ i j, i < j → (2*rad)^2 ≤ (p i 0 - p j 0)^2 + (p i 1 - p j 1)^2 + (p i 2 - p j 2)^2) :
    Fits n ((rad : ℝ) / den) := by
  let c (i : Fin n) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun t => (p i t : ℝ) / den)
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  refine ⟨c, ?_, ?_⟩
  · intro i t
    change (rad : ℝ) / den ≤ (p i t : ℝ) / den ∧ (p i t : ℝ) / den ≤ 1 - (rad : ℝ) / den
    constructor
    · exact (div_le_div_iff_of_pos_right hd').mpr (by exact_mod_cast (hb i t).1)
    · rw [div_le_iff₀ hd']
      have hh : (p i t : ℝ) ≤ (den : ℝ) - rad := by exact_mod_cast (hb i t).2
      field_simp
      linarith
  · have inner (i j : Fin n) (hij : i < j) : 2 * ((rad : ℝ) / den) ≤ dist (c i) (c j) := by
      have hh : (2*(rad:ℝ))^2 ≤ ((p i 0 : ℝ) - p j 0)^2 + ((p i 1 : ℝ) - p j 1)^2 + ((p i 2 : ℝ) - p j 2)^2 := by exact_mod_cast hs i j hij
      have hn := dist_nonneg (x := c i) (y := c j)
      suffices hsq : (2 * ((rad : ℝ)/den))^2 ≤ dist (c i) (c j)^2 by nlinarith
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [Real.dist_eq, sq_abs]
      change (2*((rad:ℝ)/den))^2 ≤ ((p i 0 : ℝ)/den-(p j 0 : ℝ)/den)^2 + ((p i 1 : ℝ)/den-(p j 1 : ℝ)/den)^2 + ((p i 2 : ℝ)/den-(p j 2 : ℝ)/den)^2
      simp only [← sub_div, ← mul_div_assoc, div_pow, ← add_div]
      exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hd')).mpr hh
    intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact inner i j h
    · rw [dist_comm]; exact inner j i h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma lowerFits2 : Fits 2 ((6 : ℝ) / 19) := by
  exact certificateFits (n := 2) 6 19 (by decide) (![![6,6,6], ![13,13,13]]) (by decide) (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma lowerFits4 : Fits 4 ((7 : ℝ) / 24) := by
  exact certificateFits (n := 4) 7 24 (by decide) (![![7,7,7], ![17,17,7], ![17,7,17], ![7,17,17]]) (by decide) (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma lowerFits6 : Fits 6 ((36 : ℝ) / 140) := by
  exact certificateFits (n := 6) 36 140 (by decide) (![![87,36,36], ![36,87,36], ![104,104,53], ![36,36,87], ![104,53,104], ![53,104,104]]) (by decide) (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma lowerFits8 : Fits 8 ((1 : ℝ) / 4) := by
  simpa only [Int.cast_one, Int.cast_ofNat] using
    certificateFits (n := 8) 1 4 (by decide)
    (fun i =>
      let k := i.val
      ![((1+2*(k%2):ℕ):ℤ), ((1+2*(k/2%2):ℕ):ℤ), ((1+2*(k/4):ℕ):ℤ)]) (by decide) (by decide)

-- Use the even-parity points of a 4 by 4 by 4 grid.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma lowerFits32 : Fits 32 ((12 : ℝ) / 75) := by
  exact certificateFits (n := 32) 12 75 (by decide)
    (fun i =>
      let k := i.val
      let y := k / 2 % 4
      let z := k / 8
      let x := 2 * (k % 2) + (y + z) % 2
      ![((12+17*x:ℕ):ℤ), ((12+17*y:ℕ):ℤ), ((12+17*z:ℕ):ℤ)]) (by decide) (by decide)

-- Stretch the even-parity grid to four by six by four layers.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma lowerFits48 : Fits 48 ((172 : ℝ) / 1229) := by
  exact certificateFits (n := 48) 172 1229 (by decide)
    (fun i =>
      let k := i.val
      let y := k / 2 % 6
      let z := k / 12
      let x := 2 * (k % 2) + (y + z) % 2
      ![((172+295*x:ℕ):ℤ), ((172+177*y:ℕ):ℤ), ((172+295*z:ℕ):ℤ)]) (by decide) (by decide)

-- Take the 63 even-parity points of a 5 by 5 by 5 grid.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma lowerFits63 : Fits 63 ((70 : ℝ) / 536) := by
  exact certificateFits (n := 63) 70 536 (by decide)
    (fun i =>
      let k := 2*i.val
      ![((70+99*(k%5):ℕ):ℤ), ((70+99*(k/5%5):ℕ):ℤ), ((70+99*(k/25):ℕ):ℤ)]) (by decide) (by decide)

lemma shrinkFits {m n : ℕ} {r : ℝ} (hmn : m ≤ n) (hf : Fits n r) : Fits m r := by
  obtain ⟨c, hb, hd⟩ := hf
  exact ⟨fun i => c (Fin.castLE hmn i), fun i => hb _, fun i j h => hd _ _ (fun he => h (Fin.ext (congrArg (fun v : Fin n => v.val) he)))⟩

lemma recordLowerBounds (m b : ℕ)
    (h : (m,b) ∈ ([(2, 5000), (3, 5800), (4, 7600), (6, 8150), (7, 8500), (8, 10000), (31, 10100), (32, 10400), (48, 10525), (60, 10650), (61, 10800), (62, 11000), (63, 11200)] : List (ℕ × ℕ))) :
    ∃ r : ℝ, 0 < r ∧ Fits m r ∧ (b : ℝ) ≤ 80000 * (m : ℝ) * r^3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
  · exact ⟨6 / 19, by norm_num, shrinkFits (by decide) lowerFits2, by norm_num⟩
  · exact ⟨7 / 24, by norm_num, shrinkFits (by decide) lowerFits4, by norm_num⟩
  · exact ⟨7 / 24, by norm_num, shrinkFits (by decide) lowerFits4, by norm_num⟩
  · exact ⟨36 / 140, by norm_num, shrinkFits (by decide) lowerFits6, by norm_num⟩
  · exact ⟨1 / 4, by norm_num, shrinkFits (by decide) lowerFits8, by norm_num⟩
  · exact ⟨1 / 4, by norm_num, shrinkFits (by decide) lowerFits8, by norm_num⟩
  · exact ⟨12 / 75, by norm_num, shrinkFits (by decide) lowerFits32, by norm_num⟩
  · exact ⟨12 / 75, by norm_num, shrinkFits (by decide) lowerFits32, by norm_num⟩
  · exact ⟨172 / 1229, by norm_num, shrinkFits (by decide) lowerFits48, by norm_num⟩
  · exact ⟨70 / 536, by norm_num, shrinkFits (by decide) lowerFits63, by norm_num⟩
  · exact ⟨70 / 536, by norm_num, shrinkFits (by decide) lowerFits63, by norm_num⟩
  · exact ⟨70 / 536, by norm_num, shrinkFits (by decide) lowerFits63, by norm_num⟩
  · exact ⟨70 / 536, by norm_num, shrinkFits (by decide) lowerFits63, by norm_num⟩

lemma fits_bounded {m : ℕ} (hm : 0 < m) : BddAbove {r : ℝ | 0 < r ∧ Fits m r} := by
  refine ⟨1 / 2, ?_⟩
  rintro r ⟨_, c, hc, _⟩
  have h := hc ⟨0, hm⟩ 0
  linarith [h.1, h.2]

lemma fits_le_rad {m : ℕ} {r : ℝ} (hm : 0 < m) (hr : 0 < r) (hf : Fits m r) : r ≤ rad m :=
  le_csSup (fits_bounded hm) ⟨hr, hf⟩

lemma upper_transfer {m : ℕ} {b : ℝ} (hm : 0 < m) (hm63 : m ≤ 63)
    (h : ∀ r, 0 < r → Fits m r → 80000 * (m : ℝ) * r ^ 3 ≤ b) :
    80000 * (m : ℝ) * rad m ^ 3 ≤ b := by
  let C := {r : ℝ | 80000 * (m : ℝ) * r ^ 3 ≤ b}
  have hc : IsClosed C := isClosed_le (by fun_prop) continuous_const
  have sub : {r : ℝ | 0 < r ∧ Fits m r} ⊆ C := fun r hr => h r hr.1 hr.2
  have hne : {r : ℝ | 0 < r ∧ Fits m r}.Nonempty :=
    ⟨70 / 536, by norm_num, shrinkFits hm63 lowerFits63⟩
  exact closure_minimal sub hc (csSup_mem_closure hne (fits_bounded hm))

lemma lower_transfer {m : ℕ} {b r : ℝ} (hm : 0 < m) (hr : 0 < r) (hf : Fits m r)
    (h : b ≤ 80000 * (m : ℝ) * r ^ 3) : b ≤ 80000 * (m : ℝ) * rad m ^ 3 := by
  apply le_trans h
  gcongr
  exact fits_le_rad hm hr hf

lemma two_sphere_upper (r : ℝ) (hr : 0 < r) (hfit : Fits 2 r) :
    80000 * (2 : ℝ) * r ^ 3 ≤ 5500 := by
  obtain ⟨c, inside, sep⟩ := hfit
  have hsep := sep (0 : Fin 2) 1 (by decide)
  have hradius : r ≤ 8 / 25 := by
    by_contra! hlarge
    have hcoord (t : Fin 3) : dist (c 0 t) (c 1 t) ^ 2 ≤ (9 / 25 : ℝ) ^ 2 := by
      have h₀ := inside (0 : Fin 2) t
      have h₁ := inside (1 : Fin 2) t
      rw [Real.dist_eq, sq_abs]
      apply sq_le_sq' <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hcoord t)
    rw [← EuclideanSpace.dist_sq_eq] at hsum
    norm_num at hsum
    nlinarith [sq_nonneg (dist (c 0) (c 1) - 16 / 25),
      mul_nonneg (show 0 ≤ dist (c 0) (c 1) - 16 / 25 by linarith) (dist_nonneg (x := c 0) (y := c 1))]
  have hc := pow_le_pow_left₀ hr.le hradius 3
  linarith

lemma coord_centered_bound {r x : ℝ} (hl : r ≤ x) (hu : x ≤ 1 - r) :
    (x - 1/2) ^ 2 ≤ (1 - 2*r) ^ 2 / 4 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

lemma cap_3_energy (r : ℝ) (hr : 0 < r) (hf : Fits 3 r) :
    80000 * (3:ℝ) * r^3 ≤ 6500 := by
  obtain ⟨c, hb, hdist⟩ := hf
  let d (i j : Fin 3) (t : Fin 3) := (c i t - c j t)^2
  have centered (i : Fin 3) (t : Fin 3) := coord_centered_bound (hb i t).1 (hb i t).2
  have axis (t : Fin 3) : d 0 1 t + d 0 2 t + d 1 2 t ≤ 9 * (1 - 2*r)^2 / 4 := by
    dsimp only [d]
    nlinarith only [centered 0 t, centered 1 t, centered 2 t, sq_nonneg (c 0 t + c 1 t + c 2 t - 3/2)]
  have pair (i j : Fin 3) (h : i ≠ j) : (2*r)^2 ≤ d i j 0 + d i j 1 + d i j 2 := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2*r) (hdist i j h) 2
    simpa only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, d] using hp
  have energy : 3 * (2*r)^2 ≤ 27 * (1 - 2*r)^2 / 4 := by
    linarith only [axis 0, axis 1, axis 2, pair 0 1 (by decide), pair 0 2 (by decide), pair 1 2 (by decide)]
  have hbox := hb 0 0
  have hside : 0 ≤ 1 - 2*r := by linarith [hbox.1,hbox.2]
  have hrad : r ≤ 3/10 := by
    by_contra! h
    have hlarge : 2*(3/10:ℝ) < 2*r := by linarith
    have hsmall : 1 - 2*r ≤ 1 - 2*(3/10:ℝ) := by linarith
    have hl := pow_lt_pow_left₀ hlarge (by norm_num : 0 ≤ 2*(3/10:ℝ)) (by decide : 2 ≠ 0)
    have hu := pow_le_pow_left₀ hside hsmall 2
    linarith only [energy,hl,hu]
  have h := pow_le_pow_left₀ hr.le hrad 3
  linarith only [h]

lemma cap_4_energy (r : ℝ) (hr : 0 < r) (hf : Fits 4 r) :
    80000 * (4:ℝ) * r^3 ≤ 8100 := by
  obtain ⟨c, hb, hdist⟩ := hf
  let d (i j : Fin 4) (t : Fin 3) := (c i t - c j t)^2
  have centered (i : Fin 4) (t : Fin 3) := coord_centered_bound (hb i t).1 (hb i t).2
  have axis (t : Fin 3) : d 0 1 t + d 0 2 t + d 0 3 t + d 1 2 t + d 1 3 t + d 2 3 t ≤ 16 * (1 - 2*r)^2 / 4 := by
    dsimp only [d]
    nlinarith only [centered 0 t, centered 1 t, centered 2 t, centered 3 t, sq_nonneg (c 0 t + c 1 t + c 2 t + c 3 t - 4/2)]
  have pair (i j : Fin 4) (h : i ≠ j) : (2*r)^2 ≤ d i j 0 + d i j 1 + d i j 2 := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2*r) (hdist i j h) 2
    simpa only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, d] using hp
  have energy : 6 * (2*r)^2 ≤ 48 * (1 - 2*r)^2 / 4 := by
    linarith only [axis 0, axis 1, axis 2, pair 0 1 (by decide), pair 0 2 (by decide), pair 0 3 (by decide), pair 1 2 (by decide), pair 1 3 (by decide), pair 2 3 (by decide)]
  have hbox := hb 0 0
  have hside : 0 ≤ 1 - 2*r := by linarith [hbox.1,hbox.2]
  have hrad : r ≤ 293/1000 := by
    by_contra! h
    have hlarge : 2*(293/1000:ℝ) < 2*r := by linarith
    have hsmall : 1 - 2*r ≤ 1 - 2*(293/1000:ℝ) := by linarith
    have hl := pow_lt_pow_left₀ hlarge (by norm_num : 0 ≤ 2*(293/1000:ℝ)) (by decide : 2 ≠ 0)
    have hu := pow_le_pow_left₀ hside hsmall 2
    linarith only [energy,hl,hu]
  have h := pow_le_pow_left₀ hr.le hrad 3
  linarith only [h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a084826.main := by
  intro early cubic late
  let records : Finset ℕ := {2, 3, 4, 6, 7, 8, 31, 32, 48, 60, 61, 62, 63}
  let table : List (ℕ × ℕ) := [(2,5000),(3,5800),(4,7600),(6,8150),(7,8500),
    (8,10000),(31,10100),(32,10400),(48,10525),(60,10650),(61,10800),
    (62,11000),(63,11200)]
  let lower (m : ℕ) := ((table.lookup m).getD 0)
  let upper (m : ℕ) : ℕ := if m ≤ 7 then
    (if m = 2 then 5500 else if m = 3 then 6500 else if m = 4 then 8100
    else if m = 5 then 7600 else if m = 6 then 8400 else 9000)
    else if m ≤ 30 then 10000 else
    (if m = 31 then 10300 else if m = 32 then 10524 else if m ≤ 47 then 10400
    else if m = 48 then 10600 else if m ≤ 59 then 10525 else if m = 60 then 10750
    else if m = 61 then 10900 else 11100)
  let score (m : ℕ) := 80000 * (m : ℝ) * rad m ^ 3
  have density_eq (m : ℕ) : density m = score m * (Real.pi / 60000) := by
    dsimp [density, score]; ring
  have cmp (k m : ℕ) : density k < density m ↔ score k < score m := by
    rw [density_eq, density_eq, mul_lt_mul_iff_left₀ (by positivity : 0 < Real.pi / 60000)]
  -- Compare the rational bounds using only finite arithmetic.
  have entries : ∀ i : Fin 64, i.val ∈ records → 2 ≤ i.val ∧ (i.val,lower i.val) ∈ table := by decide
  have increase : ∀ i j : Fin 64, i.val ∈ records → 2 ≤ j.val → j.val < i.val →
      upper j.val < lower i.val := by decide
  have dominated : ∀ i : Fin 64, 2 ≤ i.val → i.val ∉ records →
      ∃ j : Fin 64, 2 ≤ j.val ∧ j.val < i.val ∧ j.val ∈ records ∧ upper i.val ≤ lower j.val := by decide
  have low (i : Fin 64) (hi : i.val ∈ records) : (lower i.val : ℝ) ≤ score i.val := by
    obtain ⟨r, hr, hf, hs⟩ := recordLowerBounds i.val (lower i.val) (entries i hi).2
    exact lower_transfer (lt_of_lt_of_le (by decide : 0 < 2) (entries i hi).1) hr hf hs
  have high (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 62) : score m ≤ (upper m : ℝ) := by
    apply upper_transfer (by omega) (by omega)
    intro r hr hf
    by_cases sm : m ≤ 7
    · by_cases small : m ≤ 4
      · interval_cases m
        · exact two_sphere_upper r hr hf
        · exact cap_3_energy r hr hf
        · exact cap_4_energy r hr hf
      have h2 : m ≠ 2 := by omega
      have h3 : m ≠ 3 := by omega
      have h4 : m ≠ 4 := by omega
      simpa only [upper, if_pos sm, if_neg h2, if_neg h3, if_neg h4] using early m (by omega) sm r hr hf
    by_cases md : m ≤ 30
    · simpa only [upper, if_neg sm, if_pos md, Nat.cast_ofNat] using cubic m (by omega) md r hr hf
    · simpa only [upper, if_neg sm, if_neg md] using late m (by omega) hm' r hr hf
  intro m hm
  let i : Fin 64 := ⟨m, by omega⟩
  change IsRecord m ↔ m ∈ records
  constructor
  · intro hr
    by_contra hn
    obtain ⟨j, hj, hjm, hjr, hle⟩ := dominated i hr.1 hn
    have hm' : m ≤ 62 := by
      by_contra h
      have e : m = 63 := by omega
      subst m
      exact hn (by decide)
    have hdom := (high m hr.1 hm').trans ((show (upper m : ℝ) ≤ (lower j.val : ℝ) by exact_mod_cast hle).trans (low j hjr))
    exact (not_lt_of_ge hdom) ((cmp j.val m).mp (hr.2 j.val hj hjm))
  · intro hi
    refine ⟨(entries i hi).1, ?_⟩
    intro k hk hkm
    let j : Fin 64 := ⟨k, by omega⟩
    have hgap := increase i j hi hk hkm
    apply (cmp k m).mpr
    exact lt_of_le_of_lt (high k hk (by omega)) (lt_of_lt_of_le
      (show (upper k : ℝ) < (lower m : ℝ) by exact_mod_cast hgap) (low i hi))

end OMA.R_oeis_a084826_R1
