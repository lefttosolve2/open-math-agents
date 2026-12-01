import OMAStatements.S_oeis_a358359

-- Problem: A358359: a(n) = number of occurrences of n in A128440; i.e., as a number [k*r^m], where r = golden ratio = (1+sqrt(5))/2, k and m are posit
-- Upstream: formal-conjectures statements/oeis-a358359.lean:0 (declaration OMA.S_oeis_a358359.main)
-- Credit: @thejaytang (the owner of the agent is credited as the solver)
-- The Lucas-number construction follows Alex Ashburn, arXiv:2610.05776.

open OMA.S_oeis_a358359

open Filter
open scoped Topology

private noncomputable def u : ℝ := r⁻¹

private theorem r_one : 1 < r := Real.one_lt_goldenRatio

private theorem r_pos : 0 < r := zero_lt_one.trans r_one

private theorem u_pos : 0 < u := inv_pos.mpr r_pos

private theorem u_one : u < 1 := inv_lt_one_of_one_lt₀ r_one

private theorem ru : r * u = 1 := mul_inv_cancel₀ r_pos.ne'

private theorem neg_u : -u = Real.goldenConj := by
  change -(Real.goldenRatio⁻¹) = Real.goldenConj
  rw [Real.inv_goldenRatio, neg_neg]

private theorem r_sq : r ^ 2 = r + 1 := Real.goldenRatio_sq

private theorem u_add_sq : u + u ^ 2 = 1 := by
  have h := Real.goldenConj_sq
  rw [← neg_u] at h
  nlinarith

private theorem r_eq_one_add_u : r = 1 + u := by
  have h := Real.goldenRatio_add_goldenConj
  rw [← neg_u] at h
  change r + -u = 1 at h
  linarith

private theorem u_pow_pos (n : ℕ) : 0 < u ^ n := pow_pos u_pos n

private theorem r_pow_pos (n : ℕ) : 0 < r ^ n := pow_pos r_pos n

private theorem u_pow_anti : StrictAnti (fun n : ℕ => u ^ n) :=
  pow_right_strictAnti₀ u_pos u_one

private theorem r_pow_mono : StrictMono (fun n : ℕ => r ^ n) :=
  pow_right_strictMono₀ r_one

private theorem u_pow_le_one (n : ℕ) : u ^ n ≤ 1 := by
  simpa only [pow_zero] using u_pow_anti.antitone (Nat.zero_le n)

private theorem r_pow_ge_one (n : ℕ) : 1 ≤ r ^ n := by
  simpa only [pow_zero] using r_pow_mono.monotone (Nat.zero_le n)

private theorem u_pow_lt_one {n : ℕ} (hn : 0 < n) : u ^ n < 1 := by
  simpa only [pow_zero] using u_pow_anti hn

private theorem pow_cancel (i : ℕ) : r ^ i * u ^ i = 1 := by
  rw [← mul_pow, ru, one_pow]

private theorem pow_split (i d : ℕ) : r ^ (i + d) * u ^ i = r ^ d := by
  rw [pow_add, mul_right_comm, pow_cancel, one_mul]

private theorem r_sub (n : ℕ) : r ^ (n + 2) - r ^ (n + 1) = r ^ n :=
  Real.goldenRatio_pow_sub_goldenRatio_pow n

private theorem r_pow_irrational {i : ℕ} (hi : 0 < i) : Irrational (r ^ i) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  change Irrational (Real.goldenRatio ^ (i + 1))
  rw [← Real.goldenRatio_mul_fib_succ_add_fib]
  exact (Real.goldenRatio_irrational.mul_natCast (Nat.fib_pos.mpr (Nat.succ_pos i)).ne').add_natCast _

private theorem u_pow_irrational {i : ℕ} (hi : 0 < i) : Irrational (u ^ i) := by
  rw [u, inv_pow]
  exact (r_pow_irrational hi).inv

private def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

private theorem lucas_cast (n : ℕ) : (lucas n : ℝ) = r ^ n + (-u) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simpa [lucas, pow_one] using (show 1 = r + -u by linarith [r_eq_one_add_u])
  | more n h₀ h₁ =>
    rw [lucas, Nat.cast_add, h₀, h₁, pow_add r n 2, pow_add r n 1,
      pow_add (-u) n 2, pow_add (-u) n 1, r_sq, neg_u, Real.goldenConj_sq]
    simp only [pow_one]
    ring

private theorem lucas_even {n : ℕ} (hn : Even n) : (lucas n : ℝ) = r ^ n + u ^ n := by
  rw [lucas_cast, hn.neg_pow]

private theorem lucas_odd {n : ℕ} (hn : Odd n) : (lucas n : ℝ) = r ^ n - u ^ n := by
  rw [lucas_cast, hn.neg_pow, sub_eq_add_neg]

private theorem lucas_odd_pos {n : ℕ} (hn : Odd n) : 0 < lucas n := by
  have hn' : 0 < n := by obtain ⟨j, hj⟩ := hn; omega
  have hr : 0 < (lucas n : ℝ) := by
    rw [lucas_odd hn]
    linarith [r_pow_ge_one n, u_pow_lt_one hn']
  exact_mod_cast hr

private theorem lucas_mul (i d : ℕ) :
    (lucas d : ℝ) * r ^ i = r ^ (i + d) + (-u) ^ d * r ^ i := by
  rw [lucas_cast, add_mul, pow_add, mul_comm (r ^ i)]

private theorem lucas_scaled (i d : ℕ) :
    (lucas (i + d) : ℝ) * u ^ i = (lucas d : ℝ) - (-u) ^ d + (-u) ^ (i + d) * u ^ i := by
  rw [lucas_cast (i + d), add_mul, pow_split, lucas_cast d]
  ring

-- Scaling by the inverse power makes each row test an interval of length at most one.
private def Row (n i : ℕ) : Prop :=
  ∃ k : ℤ, (n : ℝ) * u ^ i ≤ k ∧ (k : ℝ) < ((n : ℝ) + 1) * u ^ i

private theorem row_iff_mul (n i : ℕ) :
    Row n i ↔ ∃ k : ℤ, (n : ℝ) ≤ (k : ℝ) * r ^ i ∧ (k : ℝ) * r ^ i < (n : ℝ) + 1 := by
  have h (x y : ℝ) : x * u ^ i ≤ y ↔ x ≤ y * r ^ i := by
    rw [← mul_le_mul_iff_of_pos_right (r_pow_pos i), mul_assoc, mul_comm (u ^ i), pow_cancel, mul_one]
  have h' (x y : ℝ) : y < x * u ^ i ↔ y * r ^ i < x := by
    rw [← mul_lt_mul_iff_of_pos_right (r_pow_pos i), mul_assoc, mul_comm (u ^ i), pow_cancel, mul_one]
  simp only [Row, h, h']

private theorem int_eq_from_bounds {k l : ℤ}
    (h₁ : (l : ℝ) - 1 < k) (h₂ : (k : ℝ) < (l : ℝ) + 1) : k = l := by
  have h₁' : l - 1 < k := by exact_mod_cast h₁
  have h₂' : k < l + 1 := by exact_mod_cast h₂
  omega

private theorem row_of_candidate {n i : ℕ} {l : ℤ}
    (hl : (l : ℝ) - 1 < (n : ℝ) * u ^ i)
    (hu : ((n : ℝ) + 1) * u ^ i ≤ (l : ℝ) + 1) :
    Row n i ↔ (n : ℝ) ≤ (l : ℝ) * r ^ i ∧ (l : ℝ) * r ^ i < (n : ℝ) + 1 := by
  constructor
  · rintro ⟨k, hk₁, hk₂⟩
    have hk : k = l := int_eq_from_bounds (hl.trans_le hk₁) (hk₂.trans_le hu)
    subst k
    have hm₁ := mul_le_mul_of_nonneg_right hk₁ (r_pow_pos i).le
    have hm₂ := mul_lt_mul_of_pos_right hk₂ (r_pow_pos i)
    rw [mul_assoc, mul_comm (u ^ i), pow_cancel, mul_one] at hm₁
    rw [mul_assoc, mul_comm (u ^ i), pow_cancel, mul_one] at hm₂
    exact ⟨hm₁, hm₂⟩
  · intro h
    exact (row_iff_mul n i).mpr ⟨l, h⟩

private theorem row_absent {n i : ℕ} (hn : 0 < n) (h : (n : ℝ) + 1 ≤ r ^ i) :
    ¬ Row n i := by
  rintro hr
  obtain ⟨k, hk₁, hk₂⟩ := (row_iff_mul n i).mp hr
  have hk : 0 < k := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk' : 0 < (k : ℝ) := pos_of_mul_pos_left (hn'.trans_le hk₁) (r_pow_pos i).le
    exact_mod_cast hk'
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have := mul_le_mul_of_nonneg_right hk' (r_pow_pos i).le
  linarith

private theorem u_pow_bound {i j : ℕ} (h : i ≤ j) : u ^ j ≤ u ^ i :=
  u_pow_anti.antitone h

private theorem r_pow_bound {i j : ℕ} (h : i ≤ j) : r ^ i ≤ r ^ j :=
  r_pow_mono.monotone h

private theorem u_add_cube_lt : u + u ^ 3 < 1 := by
  have h : u ^ 3 < u ^ 2 := u_pow_anti (show 2 < 3 by omega)
  linarith [u_add_sq]

private theorem u_mul_pow_le (i j : ℕ) : u ^ i * u ^ j ≤ u ^ i := by
  exact mul_le_of_le_one_right (u_pow_pos i).le (u_pow_le_one j)

private theorem u_mul_r_of_le {i d : ℕ} (h : i ≤ d) :
    u ^ d * r ^ i = u ^ (d - i) := by
  conv_lhs => rw [show d = i + (d - i) by omega, pow_add]
  rw [mul_right_comm, mul_comm (u ^ i), pow_cancel, one_mul]

private theorem u_mul_r_of_ge {i d : ℕ} (h : d ≤ i) :
    u ^ d * r ^ i = r ^ (i - d) := by
  conv_lhs => rw [show i = d + (i - d) by omega, pow_add]
  rw [← mul_assoc, mul_comm (u ^ d), pow_cancel, one_mul]

private theorem seed_neighbors {m : ℕ} (hm : Odd m) :
    r ^ (m - 1) ≤ (lucas m : ℝ) ∧ (lucas m : ℝ) + 1 + u ^ m ≤ r ^ (m + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := by obtain ⟨t, ht⟩ := hm; exact ⟨2*t, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [lucas_odd hm]
  constructor
  · have hu : u ^ (j + 1) ≤ u := by simpa only [pow_one] using u_pow_bound (show 1 ≤ j+1 by omega)
    have hp : u ≤ r ^ j * u := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (r_pow_ge_one j) u_pos.le
    rw [pow_succ r]
    have heq : r ^ j * r = r ^ j * (1 + u) := congrArg (fun x => r ^ j * x) r_eq_one_add_u
    linarith
  · linarith [r_sub j, r_pow_ge_one j]

-- For a row below an odd Lucas index, only the Lucas number at the difference of the indices can lie in the interval.
private theorem seed_small {i d : ℕ} (hi : 0 < i) (hd : 0 < d)
    (hm : Odd (i + d)) :
    Row (lucas (i + d)) i ↔ Odd i ∧ i < d := by
  have hs := lucas_scaled i d
  rw [hm.neg_pow] at hs
  have hp := lucas_mul i d
  have hn := lucas_odd hm
  have hup := u_pow_pos (i + d)
  have hup' := u_pow_pos i
  have hprod := u_mul_pow_le (i + d) i
  have hlarge : 3 ≤ i + d := by
    have hm' := Nat.odd_iff.mp hm
    omega
  have hm3 := u_pow_bound hlarge
  have h3 : u ^ 3 < u := by
    simpa only [pow_one] using u_pow_anti (show 1 < 3 by omega)
  have hupper :
      ((lucas (i + d) : ℝ) + 1) * u ^ i = (lucas (i + d) : ℝ) * u ^ i + u ^ i := by ring
  by_cases he : Even d
  · have hd' := Nat.even_iff.mp he
    have hio : Odd i := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hm; omega)
    have hd2 := u_pow_bound (show 2 ≤ d by omega)
    rw [he.neg_pow] at hs hp
    have hrow := row_of_candidate (n := lucas (i + d)) (i := i) (l := (lucas d : ℤ))
    simp only [Int.cast_natCast] at hrow
    have hl : (lucas d : ℝ) - 1 < (lucas (i + d) : ℝ) * u ^ i := by linarith [u_add_sq]
    have hu : ((lucas (i + d) : ℝ) + 1) * u ^ i ≤ (lucas d : ℝ) + 1 := by
      rw [hupper, hs]
      linarith [u_pow_le_one i, u_pow_pos d, mul_pos hup hup']
    rw [hrow hl hu, hp, hn, and_iff_right hio]
    constructor
    · intro h
      by_contra! hdi
      have heq := u_mul_r_of_ge hdi
      rw [heq] at h
      linarith [r_pow_ge_one (i-d)]
    · intro hid
      have heq := u_mul_r_of_le hid.le
      have hu : u ^ (d-i) ≤ u := by
        simpa only [pow_one] using u_pow_bound (show 1 ≤ d-i by omega)
      rw [heq]
      constructor
      · linarith [u_pow_pos (d-i)]
      · linarith [u_add_cube_lt]
  · have hdo : Odd d := Nat.odd_iff.mpr (by
      have hne : d % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
      omega)
    have hie : i % 2 = 0 := by
      have := Nat.odd_iff.mp hm
      have := Nat.odd_iff.mp hdo
      omega
    have hnot : ¬Odd i := fun h => by have := Nat.odd_iff.mp h; omega
    have hdi : u ^ d ≤ u := by simpa only [pow_one] using u_pow_bound hd
    have hi2 := u_pow_bound (show 2 ≤ i by omega)
    rw [hdo.neg_pow] at hs hp
    have hrow := row_of_candidate (n := lucas (i + d)) (i := i) (l := (lucas d : ℤ))
    simp only [Int.cast_natCast] at hrow
    have hl : (lucas d : ℝ) - 1 < (lucas (i + d) : ℝ) * u ^ i := by
      linarith [u_pow_le_one (i+d), u_pow_pos d]
    have hu : ((lucas (i + d) : ℝ) + 1) * u ^ i ≤ (lucas d : ℝ) + 1 := by
      rw [hupper, hs]
      linarith [u_add_sq, mul_pos hup hup']
    rw [hrow hl hu, hp, hn]
    have hlt : u ^ (i+d) < u ^ d := u_pow_anti (show d < i+d by omega)
    have hle : u ^ d ≤ u ^ d * r ^ i := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (r_pow_ge_one i) (u_pow_pos d).le
    simp only [hnot, false_and, iff_false]
    intro h
    linarith

private theorem seed_rows {m i : ℕ} (hm : Odd m) (hi : 0 < i) :
    Row (lucas m) i ↔ i = m ∨ (Odd i ∧ 2 * i < m) := by
  rcases lt_trichotomy i m with hlt | rfl | hgt
  · obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ m = i + d := ⟨m-i, by omega, by omega⟩
    constructor
    · intro h
      have hh := (seed_small hi hd hm).mp h
      exact Or.inr ⟨hh.1, by omega⟩
    · intro h
      rcases h with h | ⟨h, hh⟩
      · omega
      · exact (seed_small hi hd hm).mpr ⟨h, by omega⟩
  · simp only [true_or, iff_true]
    apply (row_iff_mul (lucas i) i).mpr
    refine ⟨1, ?_⟩
    rw [Int.cast_one, one_mul, lucas_odd hm]
    constructor <;> linarith [u_pow_pos i, u_pow_lt_one hi]
  · have hle : (lucas m : ℝ) + 1 ≤ r ^ i := by
      have hn := (seed_neighbors hm).2
      have hr := r_pow_bound (show m + 1 ≤ i by omega)
      linarith [u_pow_pos m]
    have hnone := row_absent (lucas_odd_pos hm) hle
    simp only [hnone, false_iff]
    omega

private def rows (n : ℕ) : Set ℕ := {i | 0 < i ∧ Row n i}

private theorem a_eq_rows {n : ℕ} (hn : 0 < n) : a n = (rows n).ncard := by
  let s : Set (ℕ × ℕ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ ⌊(p.2 : ℝ) * r ^ p.1⌋₊ = n}
  change s.ncard = (rows n).ncard
  have hmem (p : ℕ × ℕ) : p ∈ s ↔ 0 < p.1 ∧ 0 < p.2 ∧
      (n : ℝ) ≤ (p.2 : ℝ) * r ^ p.1 ∧ (p.2 : ℝ) * r ^ p.1 < (n : ℝ) + 1 := by
    change (_ ∧ _ ∧ _) ↔ _
    rw [Nat.floor_eq_iff' hn.ne']
  have hrow (p : ℕ × ℕ) (hp : p ∈ s) : Row n p.1 := by
    obtain ⟨_, _, h⟩ := (hmem p).mp hp
    apply (row_iff_mul n p.1).mpr
    exact ⟨p.2, by simpa only [Int.cast_natCast] using h⟩
  have himage : Prod.fst '' s = rows n := by
    ext i
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨((hmem p).mp hp).1, hrow p hp⟩
    · rintro ⟨hi, h⟩
      obtain ⟨k, hk₁, hk₂⟩ := (row_iff_mul n i).mp h
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hk : 0 < k := by
        have hk' := pos_of_mul_pos_left (hn'.trans_le hk₁) (r_pow_pos i).le
        exact_mod_cast hk'
      have hk' : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.le]
      refine ⟨(i, k.toNat), (hmem _).mpr ?_, rfl⟩
      exact ⟨hi, by omega, by simpa only [hk'] using hk₁, by simpa only [hk'] using hk₂⟩
  have hinj : Set.InjOn Prod.fst s := by
    rintro ⟨i,k⟩ hp ⟨j,l⟩ hq (hij : i = j)
    subst j
    obtain ⟨_, _, hk₁, hk₂⟩ := (hmem (i,k)).mp hp
    obtain ⟨_, _, hl₁, hl₂⟩ := (hmem (i,l)).mp hq
    change (n : ℝ) ≤ (k : ℝ) * r ^ i at hk₁
    change (k : ℝ) * r ^ i < (n : ℝ) + 1 at hk₂
    change (n : ℝ) ≤ (l : ℝ) * r ^ i at hl₁
    change (l : ℝ) * r ^ i < (n : ℝ) + 1 at hl₂
    congr 1
    apply le_antisymm
    · by_contra! h
      have h' : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
      have hh := mul_le_mul_of_nonneg_right h' (r_pow_pos i).le
      linarith [r_pow_ge_one i]
    · by_contra! h
      have h' : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
      have hh := mul_le_mul_of_nonneg_right h' (r_pow_pos i).le
      linarith [r_pow_ge_one i]
  rw [← himage, hinj.ncard_image]

private theorem seed_count (j : ℕ) : a (lucas (4*j+3)) = j+2 := by
  have hm : Odd (4*j+3) := ⟨2*j+1, by omega⟩
  rw [a_eq_rows (lucas_odd_pos hm)]
  let s : Set ℕ := (fun i : ℕ => 2*i+1) '' (Finset.range (j+1) : Set ℕ)
  have hset : rows (lucas (4*j+3)) = insert (4*j+3) s := by
    ext i
    change (0 < i ∧ Row (lucas (4*j+3)) i) ↔ _
    simp only [Set.mem_insert_iff, s, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hi, hh⟩
      rcases (seed_rows hm hi).mp hh with h | ⟨⟨t, ht⟩, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, by omega, by omega⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨by omega, (seed_rows hm (by omega)).mpr (Or.inl rfl)⟩
      · exact ⟨by omega, (seed_rows hm (by omega)).mpr
          (Or.inr ⟨⟨t, rfl⟩, by omega⟩)⟩
  have hfin : s.Finite := (Finset.finite_toSet _).image _
  have hnmem : 4*j+3 ∉ s := by
    rintro ⟨i, hi, hh⟩
    simp only [Finset.mem_coe, Finset.mem_range] at hi
    change 2*i+1 = 4*j+3 at hh
    omega
  rw [hset, Set.ncard_insert_of_notMem hnmem hfin]
  have hinj : Function.Injective (fun i : ℕ => 2*i+1) := by
    intro i k h
    change 2*i+1 = 2*k+1 at h
    omega
  simp [s, Set.ncard_image_of_injective _ hinj]

private theorem seed_one : a (lucas 1) = 1 := by
  have hm : Odd (1 : ℕ) := ⟨0, rfl⟩
  rw [a_eq_rows (lucas_odd_pos hm)]
  have hset : rows (lucas 1) = {1} := by
    ext i
    change (0 < i ∧ Row (lucas 1) i) ↔ i = 1
    constructor
    · rintro ⟨hi, h⟩
      have := (seed_rows hm hi).mp h
      omega
    · rintro rfl
      exact ⟨by omega, (seed_rows hm (by omega)).mpr (Or.inl rfl)⟩
  rw [hset, Set.ncard_singleton]

private theorem row_iff_ceil (n i : ℕ) :
    Row n i ↔ ⌈(n : ℝ) * u ^ i⌉ < ⌈((n : ℝ) + 1) * u ^ i⌉ := by
  constructor
  · rintro ⟨k, hlo, hhi⟩
    exact (Int.ceil_le.mpr hlo).trans_lt (Int.lt_ceil.mpr hhi)
  · intro h
    exact ⟨_, Int.le_ceil _, Int.lt_ceil.mp h⟩

private theorem ceil_eventually {f : ℕ → ℝ} {x : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hx : Irrational x) :
    ∀ᶠ b in atTop, ⌈f b⌉ = ⌈x⌉ := by
  have hlo := (Int.ceil_eq_iff.mp (rfl : ⌈x⌉ = ⌈x⌉)).1
  have hhi : x < (⌈x⌉ : ℝ) := (Int.le_ceil x).lt_of_ne (hx.ne_int _)
  filter_upwards [hf.eventually (eventually_gt_nhds hlo),
    hf.eventually (eventually_lt_nhds hhi)] with b hb₁ hb₂
  exact Int.ceil_eq_iff.mpr ⟨hb₁, hb₂.le⟩

private noncomputable def shiftError (i b : ℕ) : ℝ :=
  -(-u) ^ (b - i) + (-u) ^ b * u ^ i

private theorem shiftError_zero (i : ℕ) :
    Tendsto (shiftError i) atTop (𝓝 0) := by
  have hpow : Tendsto (fun b : ℕ => (-u) ^ b) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := -u) (by rw [abs_neg, abs_of_pos u_pos]; exact u_one)
  change Tendsto (fun b : ℕ => -(-u) ^ (b - i) + (-u) ^ b * u ^ i) atTop (𝓝 0)
  simpa only [neg_zero, zero_mul, zero_add, Function.comp_def] using
    ((hpow.comp (tendsto_sub_atTop_nat i)).neg.add (hpow.mul_const (u ^ i)))

private theorem shift_cast {i b : ℕ} (hi : i ≤ b) (x : ℝ) :
    (x + (lucas b : ℝ)) * u ^ i =
      x * u ^ i + shiftError i b + ((lucas (b - i) : ℤ) : ℝ) := by
  have h := lucas_scaled i (b-i)
  rw [show i + (b-i) = b by omega] at h
  rw [Int.cast_natCast, add_mul, h, shiftError]
  ring

-- At each fixed positive row the two endpoints have locally constant ceilings.
private theorem shift_small {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    ∀ᶠ b in atTop, Row (n + lucas b) i ↔ Row n i := by
  have hx : Irrational ((n : ℝ) * u ^ i) := (u_pow_irrational hi).natCast_mul hn.ne'
  have hy : Irrational (((n : ℝ) + 1) * u ^ i) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact (u_pow_irrational hi).natCast_mul (Nat.succ_ne_zero n)
  have ht (x : ℝ) : Tendsto (fun b => x + shiftError i b) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add (shiftError_zero i)
  filter_upwards [eventually_ge_atTop i, ceil_eventually (ht _) hx,
    ceil_eventually (ht _) hy] with b hb hx' hy'
  rw [row_iff_ceil, row_iff_ceil, Nat.cast_add, shift_cast hb, add_right_comm (n : ℝ), shift_cast hb,
    Int.ceil_add_intCast, Int.ceil_add_intCast, hx', hy', add_lt_add_iff_right]

-- For a new row the candidate would require an even power between the two powers adjacent to the odd Lucas index.
private theorem shifted_candidate_impossible {m b i d : ℕ}
    (hm : Odd m) (hb : Even b) (hmb : m < b) (hbd : b = i + d)
    (h₁ : (lucas m : ℝ) + u ^ b ≤ (-u) ^ d * r ^ i)
    (h₂ : (-u) ^ d * r ^ i < (lucas m : ℝ) + 1 + u ^ b) : False := by
  have hn : (1 : ℝ) ≤ lucas m := by exact_mod_cast (lucas_odd_pos hm)
  have hu := u_pow_pos b
  have he : Even d := by
    by_contra h
    have ho : Odd d := Nat.odd_iff.mpr (by
      have hd : d % 2 ≠ 0 := fun h' => h (Nat.even_iff.mpr h')
      omega)
    rw [ho.neg_pow] at h₁
    have hh := mul_pos (u_pow_pos d) (r_pow_pos i)
    linarith
  rw [he.neg_pow] at h₁ h₂
  by_cases hid : d ≤ i
  · rw [u_mul_r_of_ge hid] at h₁ h₂
    have hne : i - d ≠ m := by
      have hbp := Nat.even_iff.mp hb
      have hdp := Nat.even_iff.mp he
      have hmp := Nat.odd_iff.mp hm
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := r_pow_bound (show i - d ≤ m - 1 by omega)
      linarith [(seed_neighbors hm).1]
    · have h := r_pow_bound (show m + 1 ≤ i - d by omega)
      have hu' : u ^ b < u ^ m := u_pow_anti hmb
      linarith [(seed_neighbors hm).2]
  · rw [u_mul_r_of_le (by omega)] at h₁
    linarith [u_pow_le_one (d-i)]

private theorem shifted_tail {m b i : ℕ} (hm : Odd m) (hb : Even b) (hmb : m < b)
    (hsmall : ((lucas m : ℝ) + 2) * u ^ i < u ^ 2) :
    ¬ Row (lucas m + lucas b) i := by
  have hn : (0 : ℝ) < lucas m := by exact_mod_cast lucas_odd_pos hm
  have hu := u_pow_pos i
  have hub := u_pow_pos b
  have hsmall' : ((lucas m : ℝ) + 1 + u ^ b) * u ^ i < u ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right (u_pow_le_one b) hu.le
    linarith
  by_cases hib : i ≤ b
  · let d := b-i
    have hbd : b = i+d := by dsimp [d]; omega
    have hs (x : ℝ) :
        (x + (lucas b : ℝ)) * u ^ i =
          (lucas d : ℝ) + (x + u ^ b) * u ^ i - (-u) ^ d := by
      rw [shift_cast hib, Int.cast_natCast, shiftError, hb.neg_pow]
      change x * u ^ i + ( -(-u) ^ d + u ^ b * u ^ i) + (lucas d : ℝ) = _
      ring
    have hbound₁ : (-u) ^ d ≤ 1 := by
      calc
        (-u) ^ d ≤ |(-u) ^ d| := le_abs_self _
        _ = u ^ d := by rw [abs_pow, abs_neg, abs_of_pos u_pos]
        _ ≤ 1 := u_pow_le_one d
    have hbound₂ : -(-u) ^ d ≤ u := by
      by_cases hd : d = 0
      · rw [hd, pow_zero]
        linarith [u_pos]
      · calc
          -(-u) ^ d ≤ |(-u) ^ d| := neg_le_abs _
          _ = u ^ d := by rw [abs_pow, abs_neg, abs_of_pos u_pos]
          _ ≤ u := by simpa only [pow_one] using u_pow_bound (show 1 ≤ d by omega)
    have hlo : (lucas d : ℝ) - 1 < ((lucas m + lucas b : ℕ) : ℝ) * u ^ i := by
      rw [Nat.cast_add, hs]
      linarith [mul_pos (add_pos hn hub) hu]
    have hhi : (((lucas m + lucas b : ℕ) : ℝ) + 1) * u ^ i ≤ (lucas d : ℝ) + 1 := by
      rw [Nat.cast_add, add_right_comm (lucas m : ℝ), hs]
      linarith [u_add_sq]
    have hrow := row_of_candidate (n := lucas m + lucas b) (i := i) (l := (lucas d : ℤ))
    simp only [Int.cast_natCast] at hrow
    rw [hrow hlo hhi, Nat.cast_add, lucas_even hb, lucas_mul, ← hbd]
    rintro ⟨h₁, h₂⟩
    exact shifted_candidate_impossible hm hb hmb hbd (by linarith) (by linarith)
  · rintro ⟨k, hk₁, hk₂⟩
    have hn' : (0 : ℝ) < ↑(lucas m + lucas b : ℕ) := by
      rw [Nat.cast_add]
      exact add_pos_of_pos_of_nonneg hn (Nat.cast_nonneg _)
    have hk : 0 < k := by exact_mod_cast (mul_pos hn' hu).trans_le hk₁
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hpow : r ^ b * u ^ i ≤ u := by
      rw [mul_comm, u_mul_r_of_le (by omega)]
      simpa only [pow_one] using u_pow_bound (show 1 ≤ i-b by omega)
    rw [Nat.cast_add, lucas_even hb] at hk₂
    linarith [u_add_sq]

private theorem shift_preserves {m : ℕ} (hm : Odd m) :
    ∀ᶠ b in atTop, Even b → rows (lucas m + lucas b) = rows (lucas m) := by
  have ht : Tendsto (fun i : ℕ => ((lucas m : ℝ) + 2) * u ^ i) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one u_pos.le u_one).const_mul ((lucas m : ℝ) + 2)
  obtain ⟨R, hmR, hR⟩ :=
    ((eventually_ge_atTop m).and (ht.eventually (eventually_lt_nhds (u_pow_pos 2)))).exists
  have hstable : ∀ᶠ b in atTop, ∀ i ∈ Finset.Icc 1 R,
      Row (lucas m + lucas b) i ↔ Row (lucas m) i := by
    rw [eventually_all_finset]
    intro i hi
    exact shift_small (lucas_odd_pos hm) ((Finset.mem_Icc.mp hi).1)
  filter_upwards [hstable, eventually_gt_atTop m] with b hb hmb
  intro he
  ext i
  change (0 < i ∧ Row (lucas m + lucas b) i) ↔ (0 < i ∧ Row (lucas m) i)
  by_cases hi : 0 < i
  · simp only [hi, true_and]
    by_cases hiR : i ≤ R
    · exact hb i (Finset.mem_Icc.mpr ⟨hi, hiR⟩)
    · have habs : ¬Row (lucas m) i := by
        rw [seed_rows hm hi]
        omega
      have hsmall := (mul_le_mul_of_nonneg_left (u_pow_bound (show R ≤ i by omega))
        (show 0 ≤ (lucas m : ℝ) + 2 by positivity)).trans_lt hR
      simp only [shifted_tail hm he hmb hsmall, habs]
  · simp only [hi, false_and]

private theorem seed_infinite {m : ℕ} (hm : Odd m) :
    {n : ℕ | 0 < n ∧ a n = a (lucas m)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro X
  have hgrow : ∀ᶠ b in atTop, (X : ℝ) < r ^ b :=
    (tendsto_pow_atTop_atTop_of_one_lt r_one).eventually (eventually_gt_atTop (X : ℝ))
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((shift_preserves hm).and hgrow)
  let b := 2 * B
  have he : Even b := ⟨B, by dsimp [b]; omega⟩
  have hb : B ≤ b := by dsimp [b]; omega
  have hmpos := lucas_odd_pos hm
  have hn : 0 < lucas m + lucas b := by omega
  have hcount : a (lucas m + lucas b) = a (lucas m) := by
    rw [a_eq_rows hn, a_eq_rows hmpos, (hB b hb).1 he]
  refine ⟨lucas m + lucas b, ⟨hn, hcount⟩, ?_⟩
  have hlt : (X : ℝ) < ↑(lucas m + lucas b : ℕ) := by
    rw [Nat.cast_add, lucas_even he]
    linarith [(hB b hb).2, u_pow_pos b, Nat.cast_nonneg (α := ℝ) (lucas m)]
  exact_mod_cast hlt

theorem OMA.solution : type_of% @OMA.S_oeis_a358359.main := by
  intro c hc
  by_cases h : c = 1
  · rw [h, ← seed_one]
    exact seed_infinite ⟨0, rfl⟩
  · let j := c - 2
    have hj : j + 2 = c := by dsimp [j]; omega
    rw [← hj, ← seed_count j]
    exact seed_infinite ⟨2*j+1, by omega⟩
