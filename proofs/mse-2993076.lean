import OMAStatements.S_mse_2993076
import Mathlib

open OMA.S_mse_2993076

lemma alpha_irr_2993076 : Irrational alpha := by
  have h5 : Irrational √5 := by
    have := Nat.Prime.irrational_sqrt Nat.prime_five; simpa using this
  rintro ⟨q, hq⟩
  apply h5
  refine ⟨5 - 10 * q, ?_⟩
  push_cast; rw [hq]; unfold alpha; ring

lemma sqrt5_bounds_2993076 : 2 < √5 ∧ √5 < 3 := by
  constructor
  · rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma alpha_pos_2993076 : 0 < alpha ∧ alpha < 1 := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds_2993076
  unfold alpha; constructor <;> linarith

lemma rates_2993076 : thinRate = alpha ∧ fatRate = 1 - alpha := by
  have hc : Real.cos (2 * (Real.pi / 5)) = (√5 - 1) / 4 := by
    rw [Real.cos_two_mul, Real.cos_pi_div_five]
    have : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hf : -Real.cos (Real.pi - Real.pi / 5) = (1 + √5) / 4 := by
    rw [Real.cos_pi_sub, neg_neg, Real.cos_pi_div_five]
  have hs : (0 : ℝ) < √5 := by positivity
  have hs2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : (√5 - 1) / 4 + (1 + √5) / 4 = √5 / 2 := by ring
  unfold thinRate fatRate thinProjection fatProjection alpha
  rw [hc, hf, hden]
  constructor
  · rw [div_eq_iff (by positivity)]; nlinarith
  · rw [div_eq_iff (by positivity)]; nlinarith

/-- A crossing in `(m, m+1)` means an integer strictly between the two endpoint values. -/
lemma crosses_iff_2993076 (r ph : ℝ) (hr : 0 < r) (m : ℤ) :
    crosses r ph m ↔ ∃ k : ℤ, r * m + ph < k ∧ (k : ℝ) < r * (m + 1) + ph := by
  constructor
  · rintro ⟨t, h1, h2, k, hk⟩
    refine ⟨k, ?_, ?_⟩ <;> rw [← hk] <;> nlinarith
  · rintro ⟨k, h1, h2⟩
    refine ⟨(k - ph) / r, ?_, ?_, k, ?_⟩
    · rw [lt_div_iff₀ hr]; linarith
    · rw [div_lt_iff₀ hr]; linarith
    · field_simp; ring

lemma between_2993076 (x y : ℝ) (hy : ∀ k : ℤ, y ≠ k) :
    (∃ k : ℤ, x < k ∧ (k : ℝ) < y) ↔ ⌊x⌋ < ⌊y⌋ := by
  constructor
  · rintro ⟨k, h1, h2⟩
    have a1 : ⌊x⌋ < k := by
      have := Int.floor_le x
      exact_mod_cast lt_of_le_of_lt this h1
    have a2 : k ≤ ⌊y⌋ := Int.le_floor.mpr h2.le
    omega
  · intro h
    refine ⟨⌊y⌋, ?_, ?_⟩
    · have h1 := Int.lt_floor_add_one x
      have h2 : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ⌊y⌋ := by exact_mod_cast h
      push_cast at h2; linarith
    · exact lt_of_le_of_ne (Int.floor_le y) (fun h' => hy ⌊y⌋ h'.symm)

lemma floor_shift_2993076 (x η : ℝ) (K : ℤ) (h1 : |η| < Int.fract x) (h2 : |η| < 1 - Int.fract x) :
    ⌊x + K + η⌋ = ⌊x⌋ + K := by
  rw [show x + K + η = (x + η) + K by ring, Int.floor_add_intCast]
  congr 1
  rw [Int.floor_eq_iff]
  have := Int.floor_add_fract x
  have a := abs_lt.mp h1; have b := abs_lt.mp h2
  constructor <;> linarith [a.1, b.2]

/-- Positive multiples of an irrational number are dense modulo one. -/
lemma approx_2993076 (a : ℝ) (ha : Irrational a) (ρ : ℝ) (hρ : ∀ k : ℤ, ρ ≠ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℕ, ∃ K : ℤ, |a * ((s : ℝ) + 1) - ρ - K| < δ := by
  set N : ℕ := ⌈1 / δ⌉₊ + 1 with hN
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le a (n := N) (by omega)
  have hNd : 1 / ((N : ℝ) + 1) < δ := by
    have h1 : 1 / δ ≤ ⌈1 / δ⌉₊ := Nat.le_ceil _
    have h2 : (1 : ℝ) / δ < N + 1 := by rw [hN]; push_cast; linarith
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at h2; linarith
  set d := (k : ℝ) * a - j with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have : (k : ℝ) * a = j := by linarith
    exact (ha.intCast_mul (m := k) (by omega)).ne_int j this
  have hdδ : |d| < δ := lt_of_le_of_lt hjk hNd
  set f := Int.fract ρ with hf
  have hf0 : 0 < f := by
    rw [hf, Int.fract_pos]; exact fun h => hρ ⌊ρ⌋ h
  have hf1 : f < 1 := Int.fract_lt_one ρ
  have hfl := Int.floor_add_fract ρ
  set k' := k.toNat with hk'
  have hkk : ((k' : ℤ) : ℝ) = (k : ℝ) := by rw [hk', Int.toNat_of_nonneg hk0.le]
  have hk'1 : 1 ≤ k' := by omega
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · -- d < 0
    set q := ⌈(1 - f) / (-d)⌉₊ with hq
    have hq1 : (1 - f) / (-d) ≤ q := Nat.le_ceil _
    have hpq : 0 < (1 - f) / (-d) := div_pos (by linarith) (by linarith)
    have hq2 : (q : ℝ) < (1 - f) / (-d) + 1 := Nat.ceil_lt_add_one hpq.le
    have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [h0] at hq1; simp at hq1
      linarith)
    refine ⟨q * k' - 1, q * j - ⌊ρ⌋ - 1, ?_⟩
    have hs : ((q * k' - 1 : ℕ) : ℝ) + 1 = (q : ℝ) * k := by
      rw [Nat.cast_sub (by nlinarith), ← hkk]; push_cast; ring
    rw [hs]
    have e1 : (1 - f) ≤ q * (-d) := by rwa [div_le_iff₀ (by linarith)] at hq1
    have e2 : (q : ℝ) * (-d) < 1 - f + (-d) := by
      have := mul_lt_mul_of_pos_right hq2 (show 0 < -d by linarith)
      rwa [add_mul, div_mul_cancel₀ _ (show -d ≠ 0 by linarith), one_mul] at this
    rw [abs_lt]; push_cast
    have hδ' : -d < δ := by rw [abs_of_neg hneg] at hdδ; exact hdδ
    constructor <;> nlinarith
  · -- d > 0
    set q := ⌈f / d⌉₊ with hq
    have hq1 : f / d ≤ q := Nat.le_ceil _
    have hpq : 0 < f / d := div_pos hf0 hpos
    have hq2 : (q : ℝ) < f / d + 1 := Nat.ceil_lt_add_one hpq.le
    have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [h0] at hq1; simp at hq1
      linarith)
    refine ⟨q * k' - 1, q * j - ⌊ρ⌋, ?_⟩
    have hs : ((q * k' - 1 : ℕ) : ℝ) + 1 = (q : ℝ) * k := by
      rw [Nat.cast_sub (by nlinarith), ← hkk]; push_cast; ring
    rw [hs]
    have e1 : f ≤ q * d := by rwa [div_le_iff₀ hpos] at hq1
    have e2 : (q : ℝ) * d < f + d := by
      have : (q : ℝ) * d < (f / d + 1) * d := mul_lt_mul_of_pos_right hq2 hpos
      rwa [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
    rw [abs_lt]; push_cast
    have hδ' : d < δ := by rw [abs_of_pos hpos] at hdδ; exact hdδ
    constructor <;> nlinarith

/-- Proof.  With `α = (5 - √5)/10`, the two rates are `α` and `1 - α`.  A thin crossing in
`(m, m+1)` happens iff `⌊α(m+1)+g⌋ > ⌊αm+g⌋`, and a fat crossing iff not, so the crossing word is the
Sturmian word of slope `α` and intercept `αm + g`, while `fibonacciDigit` is the Sturmian word
of slope `α` and intercept `α`.  None of the points `αm + g + jα` is an integer (α irrational,
`0 < g < 1` rational), and positive multiples of `α` are dense modulo one (Dirichlet), so some
`α(start+1)` lies so close to `αm + g` modulo one that the floors of the first `length+1`
shifted points differ by one common integer; then the words agree on the window. -/
theorem OMA.solution : type_of% @OMA.S_mse_2993076.main := by
  intro g hg0 hg1 m L
  obtain ⟨hthin, hfat⟩ := rates_2993076
  rw [hthin, hfat]
  have hα := alpha_irr_2993076
  obtain ⟨ha0, ha1⟩ := alpha_pos_2993076
  set α := alpha with hαdef
  set ρ : ℝ := α * m + g with hρ
  have hg0' : (0 : ℝ) < g := by exact_mod_cast hg0
  have hg1' : (g : ℝ) < 1 := by exact_mod_cast hg1
  have hni : ∀ j : ℕ, ∀ K : ℤ, ρ + j * α ≠ K := by
    intro j K h
    have h' : α * ((m + j : ℤ) : ℝ) + (g : ℝ) = K := by push_cast; rw [hρ] at h; linarith
    by_cases hz : m + (j : ℤ) = 0
    · rw [hz] at h'; push_cast at h'
      have k0 : (0 : ℝ) < K := by linarith
      have k1 : (K : ℝ) < 1 := by linarith
      have : (0 : ℤ) < K := by exact_mod_cast k0
      have : K < (1 : ℤ) := by exact_mod_cast k1
      omega
    · exact ((hα.mul_intCast hz).add_ratCast (q := g)).ne_int K h'
  set w : ℕ → ℝ := fun j => min (Int.fract (ρ + j * α)) (1 - Int.fract (ρ + j * α)) with hw
  have hne : (Finset.range (L + 2)).Nonempty := ⟨0, by simp⟩
  set δ := (Finset.range (L + 2)).inf' hne w with hδ
  have hδpos : 0 < δ := by
    rw [hδ, Finset.lt_inf'_iff]
    intro j _
    refine lt_min ?_ (sub_pos.mpr (Int.fract_lt_one _))
    rw [Int.fract_pos]; exact fun h => hni j _ h
  have hδle : ∀ j, j ≤ L + 1 → δ ≤ w j := fun j hj =>
    Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  obtain ⟨s, K, hsK⟩ := approx_2993076 α hα ρ (fun k => by simpa using hni 0 k) δ hδpos
  have hfl : ∀ j, j ≤ L + 1 → ⌊α * (((s + j : ℕ) : ℝ) + 1)⌋ = ⌊ρ + j * α⌋ + K := by
    intro j hj
    have hwj := hδle j hj
    have e : α * (((s + j : ℕ) : ℝ) + 1) =
        (ρ + j * α) + K + (α * ((s : ℝ) + 1) - ρ - K) := by push_cast; ring
    rw [e]
    apply floor_shift_2993076
    · exact lt_of_lt_of_le hsK (hwj.trans (min_le_left _ _))
    · exact lt_of_lt_of_le hsK (hwj.trans (min_le_right _ _))
  refine ⟨s, fun i hi => ?_⟩
  set A := ρ + (i : ℕ) * α with hA
  set B := ρ + ((i + 1 : ℕ) : ℝ) * α with hB
  have hAB : B = A + α := by rw [hA, hB]; push_cast; ring
  have hdig : fibonacciDigit (s + i) = ⌊B⌋ - ⌊A⌋ := by
    unfold fibonacciDigit
    have e1 : alpha * (((s + i : ℕ) : ℝ) + 2) = α * (((s + (i + 1) : ℕ) : ℝ) + 1) := by
      push_cast; ring
    have e2 : alpha * (((s + i : ℕ) : ℝ) + 1) = α * (((s + i : ℕ) : ℝ) + 1) := rfl
    rw [e1, e2, hfl (i + 1) (by omega), hfl i (by omega)]
    ring
  have hD0 : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_mono (by rw [hAB]; linarith)
  have hD1 : ⌊B⌋ ≤ ⌊A⌋ + 1 := by
    rw [← Int.floor_add_one]; exact Int.floor_mono (by rw [hAB]; linarith)
  have hAni : ∀ k : ℤ, A ≠ k := hni i
  have hBni : ∀ k : ℤ, B ≠ k := hni (i + 1)
  have hthin' : crosses α g (m + i) ↔ ⌊A⌋ < ⌊B⌋ := by
    rw [crosses_iff_2993076 α g ha0, ← between_2993076 A B hBni]
    have e1 : α * ((m + i : ℤ) : ℝ) + g = A := by rw [hA, hρ]; push_cast; ring
    have e2 : α * (((m + i : ℤ) : ℝ) + 1) + g = B := by rw [hB, hρ]; push_cast; ring
    rw [e1, e2]
  have hfat' : crosses (1 - α) (-g) (m + i) ↔ ⌊B⌋ ≤ ⌊A⌋ := by
    rw [crosses_iff_2993076 (1 - α) (-g) (by linarith)]
    have e1 : (1 - α) * ((m + i : ℤ) : ℝ) + -g = ((m + i : ℤ) : ℝ) - A := by
      rw [hA, hρ]; push_cast; ring
    have e2 : (1 - α) * (((m + i : ℤ) : ℝ) + 1) + -g = ((m + i : ℤ) : ℝ) + 1 - B := by
      rw [hB, hρ]; push_cast; ring
    rw [e1, e2]
    have : (∃ k : ℤ, ((m + i : ℤ) : ℝ) - A < k ∧ (k : ℝ) < ((m + i : ℤ) : ℝ) + 1 - B) ↔
        (∃ j : ℤ, B - 1 < j ∧ (j : ℝ) < A) := by
      constructor
      · rintro ⟨k, h1, h2⟩
        refine ⟨m + i - k, ?_, ?_⟩ <;> push_cast at h1 h2 ⊢ <;> linarith
      · rintro ⟨j, h1, h2⟩
        refine ⟨m + i - j, ?_, ?_⟩ <;> push_cast at h1 h2 ⊢ <;> linarith
    rw [this, between_2993076 (B - 1) A hAni, Int.floor_sub_one]
    omega
  rw [hdig]
  rw [hthin', hfat']
  constructor <;> omega
