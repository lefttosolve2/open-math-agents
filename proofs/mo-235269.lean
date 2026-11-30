import OMAStatements.S_mo_235269

namespace OMA.Sturmian
open OMA.S_mo_235269

theorem word_length (θ x : ℝ) (m : ℕ) : (rotationWord θ x m).length = m := by
  simp [rotationWord]

theorem word_get (θ x : ℝ) (m i : ℕ) (hi : i < (rotationWord θ x m).length) :
    (rotationWord θ x m)[i] =
      ⌊x + ((i + 1 : ℕ) : ℝ) * θ⌋ - ⌊x + (i : ℝ) * θ⌋ := by
  simp [rotationWord]

theorem word_append (θ x : ℝ) (m n : ℕ) :
    rotationWord θ x (m + n) =
      rotationWord θ x m ++ rotationWord θ (x + (m : ℝ) * θ) n := by
  apply List.ext_getElem (by simp [word_length])
  intro i hi hj
  by_cases h : i < m
  · have hm : i < (rotationWord θ x m).length := by simpa [word_length]
    rw [List.getElem_append_left hm, word_get, word_get]
  · have hm : (rotationWord θ x m).length ≤ i := by simpa [word_length] using Nat.le_of_not_gt h
    rw [List.getElem_append_right hm, word_get, word_get]
    simp only [word_length]
    have he : m + (i - m) = i := by omega
    have he' : m + (i - m + 1) = i + 1 := by omega
    have H : (m : ℝ) + ((i - m : ℕ) : ℝ) = i := by exact_mod_cast he
    have H' : (m : ℝ) + ((i - m + 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) := by exact_mod_cast he'
    rw [show x + (m : ℝ) * θ + ((i - m : ℕ) : ℝ) * θ = x + (i : ℝ) * θ by
      rw [← H]; ring,
      show x + (m : ℝ) * θ + ((i - m + 1 : ℕ) : ℝ) * θ =
        x + ((i + 1 : ℕ) : ℝ) * θ by rw [← H']; ring]

theorem word_int_shift (θ x : ℝ) (z : ℤ) (m : ℕ) :
    rotationWord θ (x + z) m = rotationWord θ x m := by
  apply List.ext_getElem (by simp [word_length])
  intro i hi hj
  rw [word_get, word_get, add_right_comm x (z : ℝ), add_right_comm x (z : ℝ),
    Int.floor_add_intCast, Int.floor_add_intCast]
  omega

-- Summing the letters of a prefix telescopes to a floor difference.
theorem word_prefix (θ x y : ℝ) {m : ℕ}
    (he : rotationWord θ x m = rotationWord θ y m) :
    ∀ i ≤ m, ⌊x + (i : ℝ) * θ⌋ - ⌊x⌋ = ⌊y + (i : ℝ) * θ⌋ - ⌊y⌋ := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hg : (rotationWord θ x m)[i]? = (rotationWord θ y m)[i]? := by rw [he]
    rw [List.getElem?_eq_getElem (by simp [word_length]; omega),
      List.getElem?_eq_getElem (by simp [word_length]; omega),
      Option.some.injEq, word_get, word_get] at hg
    have hp := ih (by omega)
    omega

theorem floor_cross {x y z : ℝ} {k : ℤ} (hx : x < z) (hy : z ≤ y) :
    ⌊x + ((k : ℝ) - z)⌋ ≠ ⌊y + ((k : ℝ) - z)⌋ := by
  have ha : ⌊x + ((k : ℝ) - z)⌋ < k := Int.floor_lt.mpr (by linarith)
  have hb : k ≤ ⌊y + ((k : ℝ) - z)⌋ := Int.le_floor.mpr (by linarith)
  omega

-- The first half of the phase interval uses cuts at even indices. The second uses odd indices.
theorem floor_gap {ε x y : ℝ} {m : ℕ} (he : 0 < ε)
    (hm : 1 / 2 + 3 * ε ≤ (m : ℝ) * ε)
    (hx : 0 ≤ x) (hy : y < 1)
    (hp : ∀ i ≤ m, ⌊x + (i : ℝ) * (1 / 2 - ε)⌋ =
      ⌊y + (i : ℝ) * (1 / 2 - ε)⌋) : y - x < 4 * ε := by
  by_contra! hg
  let b : ℕ := if x < 1 / 2 then 0 else 1
  have hb : b = 0 ∨ b = 1 := by unfold b; split <;> simp
  have hr : 0 ≤ x - (b : ℝ) / 2 := by
    unfold b
    split <;> simp_all
  let r := (x - (b : ℝ) / 2) / (2 * ε)
  have hr0 : 0 ≤ r := div_nonneg hr (by positivity)
  let a : ℕ := ⌊r⌋₊ + 1
  have ha₁ : r < (a : ℝ) := by
    simpa [a, Nat.cast_add] using Nat.lt_floor_add_one r
  have ha₂ : (a : ℝ) ≤ r + 1 := by
    simpa [a, Nat.cast_add] using add_le_add_right (Nat.floor_le hr0) (1 : ℝ)
  have hc₁ := (div_lt_iff₀ (show 0 < 2 * ε by positivity)).mp ha₁
  have hc₂ : (a : ℝ) * (2 * ε) ≤ x - (b : ℝ) / 2 + 2 * ε := by
    calc
      _ ≤ (r + 1) * (2 * ε) := mul_le_mul_of_nonneg_right ha₂ (by positivity)
      _ = _ := by dsimp [r]; field_simp
  let i := 2 * a + b
  let z := (b : ℝ) / 2 + (i : ℝ) * ε
  have hiz : (i : ℝ) * (1 / 2 - ε) = (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) - z := by
    dsimp [z, i]; push_cast; ring
  have hb0 : 0 ≤ (b : ℝ) := by positivity
  have hb1 : (b : ℝ) ≤ 1 := by rcases hb with h | h <;> simp [h]
  have hz₁ : x < z := by
    dsimp [z, i]; push_cast
    nlinarith
  have hz₂ : z ≤ x + 3 * ε := by
    dsimp [z, i]; push_cast
    nlinarith
  have hi : i ≤ m := by
    have hr' : (i : ℝ) * ε ≤ 1 / 2 + 3 * ε := by
      rcases hb with h | h
      · have hhalf : x < (1 : ℝ) / 2 := by
          by_contra! hh
          simp [b] at h
          linarith
        simp only [z, h, Nat.cast_zero, zero_div, zero_add] at hz₂
        linarith
      · simp only [z, h, Nat.cast_one] at hz₂
        linarith
    exact_mod_cast (le_of_mul_le_mul_right (hr'.trans hm) he)
  exact floor_cross hz₁ (by linarith : z ≤ y) (by simpa only [hiz] using hp i hi)

theorem digit_step (a : ℕ → Fin 4) :
    4 * Real.ofDigits a = ((a 0).val : ℝ) + Real.ofDigits (fun i => a (i + 1)) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits a 1]
  norm_num [Real.ofDigitsTerm]
  ring

theorem digit_bounds {a : ℕ → Fin 4} (ha : ∀ i, (a i).val = 1 ∨ (a i).val = 2) :
    1 / 4 ≤ Real.ofDigits a ∧ Real.ofDigits a ≤ 3 / 4 := by
  have hs := digit_step a
  have hl := Real.ofDigits_nonneg (fun i => a (i + 1))
  have hu := Real.ofDigits_le_one (fun i => a (i + 1))
  rcases ha 0 with h | h <;> rw [h] at hs <;> push_cast at hs <;> constructor <;> linarith

theorem digit_first {a : ℕ → Fin 4} (ha : ∀ i, (a i).val = 1 ∨ (a i).val = 2) :
    ((a 0).val = 1 ∧ 5 / 16 ≤ Real.ofDigits a ∧ Real.ofDigits a ≤ 7 / 16) ∨
    ((a 0).val = 2 ∧ 9 / 16 ≤ Real.ofDigits a ∧ Real.ofDigits a ≤ 11 / 16) := by
  have hs := digit_step a
  obtain ⟨hl, hu⟩ := digit_bounds (a := fun i => a (i + 1)) (fun i => ha (i + 1))
  rcases ha 0 with h | h
  · left
    rw [h] at hs
    push_cast at hs
    exact ⟨h, by linarith, by linarith⟩
  · right
    rw [h] at hs
    push_cast at hs
    exact ⟨h, by linarith, by linarith⟩

theorem first_digit_eq {a b : ℕ → Fin 4}
    (ha : ∀ i, (a i).val = 1 ∨ (a i).val = 2)
    (hb : ∀ i, (b i).val = 1 ∨ (b i).val = 2)
    (he : Real.ofDigits a = Real.ofDigits b) : (a 0).val = (b 0).val := by
  rcases digit_first ha with ⟨ha', ha₁, ha₂⟩ | ⟨ha', ha₁, ha₂⟩ <;>
    rcases digit_first hb with ⟨hb', hb₁, hb₂⟩ | ⟨hb', hb₁, hb₂⟩
  · omega
  · exfalso; linarith
  · exfalso; linarith
  · omega

theorem digit_eq {a b : ℕ → Fin 4}
    (ha : ∀ i, (a i).val = 1 ∨ (a i).val = 2)
    (hb : ∀ i, (b i).val = 1 ∨ (b i).val = 2)
    (he : Real.ofDigits a = Real.ofDigits b) (k : ℕ) : a k = b k := by
  induction k generalizing a b with
  | zero => exact Fin.ext (first_digit_eq ha hb he)
  | succ k ih =>
    have h₁ := digit_step a
    have h₂ := digit_step b
    rw [he, first_digit_eq ha hb he] at h₁
    exact ih (fun i => ha (i + 1)) (fun i => hb (i + 1)) (by linarith)

theorem digit_split (a : ℕ → Fin 4) (k : ℕ) :
    ∃ p : ℤ, (4 : ℝ) ^ k * Real.ofDigits a = p + Real.ofDigits (fun i => a (i + k)) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨4 * p + (a k).val, ?_⟩
    have hs := digit_step (fun i => a (i + k))
    simp only [zero_add, Nat.add_assoc, Nat.add_comm 1 k] at hs
    rw [pow_succ', mul_assoc, hp, mul_add, hs]
    push_cast
    ring

theorem distance_from_half {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hs : t ≤ 7 / 16 ∨ 9 / 16 ≤ t) (p q : ℤ) :
    1 / 16 ≤ |(p : ℝ) + t - ((q : ℝ) + 1 / 2)| := by
  by_contra! h
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  rcases lt_trichotomy p q with hp | rfl | hp
  · have hh : (p : ℝ) + 1 ≤ q := by exact_mod_cast (show p + 1 ≤ q by omega)
    linarith
  · rcases hs with hs | hs <;> linarith
  · have hh : (q : ℝ) + 1 ≤ p := by exact_mod_cast (show q + 1 ≤ p by omega)
    linarith

-- Even exponents leave a base-four tail. Odd exponents double that tail modulo one.
theorem dyadic_distance {a : ℕ → Fin 4} (ha : ∀ i, (a i).val = 1 ∨ (a i).val = 2)
    (k : ℕ) (q : ℤ) :
    1 / 16 ≤ |(2 : ℝ) ^ k * Real.ofDigits a - ((q : ℝ) + 1 / 2)| := by
  let n := k / 2
  obtain ⟨p, hp⟩ := digit_split a n
  let t := Real.ofDigits (fun i => a (i + n))
  change (4 : ℝ) ^ n * Real.ofDigits a = p + t at hp
  have hl : 0 ≤ t := Real.ofDigits_nonneg _
  have hu : t ≤ 1 := Real.ofDigits_le_one _
  have hs := digit_first (a := fun i => a (i + n)) (fun i => ha (i + n))
  have hpow : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rcases (show k = 2 * n ∨ k = 2 * n + 1 by dsimp [n]; omega) with hk | hk
  · rw [hk, hpow, hp]
    refine distance_from_half ⟨hl, hu⟩ ?_ p q
    rcases hs with ⟨_, _, h⟩ | ⟨_, h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · rw [hk, pow_succ', hpow, mul_assoc, hp]
    rcases hs with ⟨_, ha₁, ha₂⟩ | ⟨_, ha₁, ha₂⟩
    · change 5 / 16 ≤ t at ha₁
      change t ≤ 7 / 16 at ha₂
      rw [show 2 * ((p : ℝ) + t) = ((2 * p : ℤ) : ℝ) + 2 * t by push_cast; ring]
      exact distance_from_half ⟨by linarith, by linarith⟩ (Or.inr (by linarith)) (2 * p) q
    · change 9 / 16 ≤ t at ha₁
      change t ≤ 11 / 16 at ha₂
      rw [show 2 * ((p : ℝ) + t) = ((2 * p + 1 : ℤ) : ℝ) + (2 * t - 1) by push_cast; ring]
      exact distance_from_half ⟨by linarith, by linarith⟩ (Or.inl (by linarith)) (2 * p + 1) q

theorem exists_digits : ∃ a : ℕ → Fin 4, (∀ i, (a i).val = 1 ∨ (a i).val = 2) ∧
    (a 0).val = 2 ∧ (a 1).val = 1 ∧ Irrational (Real.ofDigits a) := by
  classical
  let digits (s : Set ℕ) : ℕ → Fin 4
    | 0 => 2
    | 1 => 1
    | i + 2 => if i ∈ s then 2 else 1
  have hd (s : Set ℕ) (i : ℕ) : ((digits s) i).val = 1 ∨ ((digits s) i).val = 2 := by
    rcases i with _ | _ | i
    · exact Or.inr rfl
    · exact Or.inl rfl
    · by_cases h : i ∈ s <;> simp [digits, h]
  have hi : Function.Injective (fun s => Real.ofDigits (digits s)) := by
    intro s t he
    ext i
    have h := digit_eq (hd s) (hd t) he (i + 2)
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [digits]
  by_contra! h
  have hr (s : Set ℕ) : ∃ q : ℚ, (q : ℝ) = Real.ofDigits (digits s) := by
    simpa [Irrational] using h (digits s) (hd s) rfl rfl
  choose q hq using hr
  have hqi : Function.Injective q := by
    intro s t he
    apply hi
    change Real.ofDigits (digits s) = Real.ofDigits (digits t)
    rw [← hq s, ← hq t, he]
  -- An injection from subsets of the naturals into the rationals would give a diagonal contradiction.
  obtain ⟨f, hf⟩ := exists_injective_nat ℚ
  let g := f ∘ q
  have hg : Function.Injective g := hf.comp hqi
  have hsurj := Function.leftInverse_invFun hg
  let diag : Set ℕ := {i | i ∉ Function.invFun g i}
  have hc := hsurj diag
  have hm := Set.ext_iff.mp hc (g diag)
  change (g diag ∈ Function.invFun g (g diag)) ↔
    ¬ (g diag ∈ Function.invFun g (g diag)) at hm
  exact iff_not_self hm

theorem word_fract (θ x : ℝ) (m : ℕ) :
    rotationWord θ (Int.fract x) m = rotationWord θ x m := by
  rw [← Int.self_sub_floor, sub_eq_add_neg, ← Int.cast_neg, word_int_shift]

theorem word_prefix_unit (θ x y : ℝ) {m : ℕ} (hx : 0 ≤ x ∧ x < 1)
    (hy : 0 ≤ y ∧ y < 1) (he : rotationWord θ x m = rotationWord θ y m) :
    ∀ i ≤ m, ⌊x + (i : ℝ) * θ⌋ = ⌊y + (i : ℝ) * θ⌋ := by
  simpa only [Int.floor_eq_zero_iff.mpr hx, Int.floor_eq_zero_iff.mpr hy, sub_zero]
    using word_prefix θ x y he

theorem half_words {θ x y : ℝ} {m : ℕ}
    (hne : (rotationWord θ x (m + m)).take m ≠ (rotationWord θ x (m + m)).drop m)
    (hs : rotationWord θ y (m + m) =
      (rotationWord θ x (m + m)).drop m ++ (rotationWord θ x (m + m)).take m) :
    rotationWord θ x m ≠ rotationWord θ y m ∧
      rotationWord θ (x + (m : ℝ) * θ) m = rotationWord θ y m ∧
      rotationWord θ (y + (m : ℝ) * θ) m = rotationWord θ x m := by
  have take_half (a b : List ℤ) (ha : a.length = m) : (a ++ b).take m = a := by
    rw [← ha, List.take_append_of_le_length le_rfl, List.take_length]
  have drop_half (a b : List ℤ) (ha : a.length = m) : (a ++ b).drop m = b := by
    rw [← ha, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
  rw [word_append θ x] at hne hs
  rw [take_half _ _ (word_length ..), drop_half _ _ (word_length ..)] at hne hs
  rw [word_append θ y] at hs
  have h₁ := congrArg (List.take m) hs
  have h₂ := congrArg (List.drop m) hs
  simp only [take_half _ _ (word_length ..)] at h₁
  simp only [drop_half _ _ (word_length ..)] at h₂
  exact ⟨h₁ ▸ hne, h₁.symm, h₂⟩

-- Equal endpoint floors and the swap identities would force every prefix floor to agree.
theorem consecutive_floors {θ x y : ℝ} {m : ℕ}
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1) (hyx : y ≤ x)
    (hne : rotationWord θ x m ≠ rotationWord θ y m)
    (h₁ : rotationWord θ (x + (m : ℝ) * θ) m = rotationWord θ y m)
    (h₂ : rotationWord θ (y + (m : ℝ) * θ) m = rotationWord θ x m) :
    ⌊x + (m : ℝ) * θ⌋ = ⌊y + (m : ℝ) * θ⌋ + 1 := by
  have hxf := Int.floor_eq_zero_iff.mpr hx
  have hyf := Int.floor_eq_zero_iff.mpr hy
  have hb : ⌊y + (m : ℝ) * θ⌋ ≤ ⌊x + (m : ℝ) * θ⌋ :=
    Int.floor_mono (by linarith)
  have hc : ⌊x + (m : ℝ) * θ⌋ < ⌊y + (m : ℝ) * θ⌋ + 2 := by
    have hh := Int.lt_floor_add_one (y + (m : ℝ) * θ)
    apply Int.floor_lt.mpr
    push_cast
    linarith [hx.2, hy.1]
  by_contra! h
  have he : ⌊x + (m : ℝ) * θ⌋ = ⌊y + (m : ℝ) * θ⌋ := by omega
  have hp (i : ℕ) (hi : i ≤ m) :
      ⌊x + (i : ℝ) * θ⌋ = ⌊y + (i : ℝ) * θ⌋ := by
    have ha := word_prefix _ _ _ h₁ i hi
    have hb' := word_prefix _ _ _ h₂ i hi
    rw [hyf, sub_zero, he] at ha
    rw [hxf, sub_zero] at hb'
    have hd : ⌊y + (m : ℝ) * θ + (i : ℝ) * θ⌋ ≤
        ⌊x + (m : ℝ) * θ + (i : ℝ) * θ⌋ := Int.floor_mono (by linarith)
    have hg : ⌊y + (i : ℝ) * θ⌋ ≤ ⌊x + (i : ℝ) * θ⌋ :=
      Int.floor_mono (by linarith)
    omega
  apply hne
  apply List.ext_getElem (by simp [word_length])
  intro i hi hj
  rw [word_get, word_get, hp i (by simp [word_length] at hi; omega),
    hp (i + 1) (by simp [word_length] at hi; omega)]

theorem short_floor {x δ : ℝ} (c : ℤ) (hx : 0 ≤ x ∧ x < 1) (hd : 0 < δ ∧ δ < 1) :
    ⌊x + ((c : ℝ) - δ)⌋ = if δ ≤ x then c else c - 1 := by
  split_ifs with h
  · apply Int.floor_eq_iff.mpr
    constructor <;> linarith [hx.2, hd.1]
  · apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [hx.1, hd.2, not_le.mp h]

theorem early_no_swap {ε x y : ℝ} {c : ℕ} (hc : 1 ≤ c) (he : 0 < ε)
    (he' : ε < 1 / 128) (hd : ((2 * c : ℕ) : ℝ) * ε ≤ 5 / 16)
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (hcount : ⌊x + ((2 * c : ℕ) : ℝ) * (1 / 2 - ε)⌋ =
      ⌊y + ((2 * c : ℕ) : ℝ) * (1 / 2 - ε)⌋ + 1)
    (h₁ : rotationWord (1 / 2 - ε) (x + ((2 * c : ℕ) : ℝ) * (1 / 2 - ε)) (2 * c) =
      rotationWord (1 / 2 - ε) y (2 * c))
    (h₂ : rotationWord (1 / 2 - ε) (y + ((2 * c : ℕ) : ℝ) * (1 / 2 - ε)) (2 * c) =
      rotationWord (1 / 2 - ε) x (2 * c)) : False := by
  let m := 2 * c
  let δ : ℝ := (m : ℝ) * ε
  let θ : ℝ := 1 / 2 - ε
  change δ ≤ 5 / 16 at hd
  have hd₀ : 0 < δ := by dsimp [δ, m]; positivity
  have hm : (m : ℝ) * θ = ((c : ℤ) : ℝ) - δ := by
    dsimp [m, θ, δ]
    push_cast
    ring
  change ⌊x + (m : ℝ) * θ⌋ = ⌊y + (m : ℝ) * θ⌋ + 1 at hcount
  have hfx := short_floor (c : ℤ) hx ⟨hd₀, by linarith⟩
  have hfy := short_floor (c : ℤ) hy ⟨hd₀, by linarith⟩
  have hcuts : δ ≤ x ∧ y < δ := by
    rw [hm, hfx, hfy] at hcount
    by_cases ha : δ ≤ x <;> by_cases hb : δ ≤ y
    · simp [ha, hb] at hcount
    · exact ⟨ha, lt_of_not_ge hb⟩
    · simp only [if_neg ha, if_pos hb] at hcount
      omega
    · simp [ha, hb] at hcount
  obtain ⟨hxδ, hyδ⟩ := hcuts
  have hx' : Int.fract (x + (m : ℝ) * θ) = x - δ := by
    rw [← Int.self_sub_floor, hm, hfx, if_pos hxδ]
    ring
  have hy' : Int.fract (y + (m : ℝ) * θ) = y + 1 - δ := by
    rw [← Int.self_sub_floor, hm, hfy, if_neg (not_le.mpr hyδ)]
    push_cast
    ring
  have h₁' : rotationWord θ (x - δ) m = rotationWord θ y m := by
    rwa [← hx', word_fract]
  have h₂' : rotationWord θ (y + 1 - δ) m = rotationWord θ x m := by
    rwa [← hy', word_fract]
  have hxu : 0 ≤ x - δ ∧ x - δ < 1 := by
    rw [← hx']
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hyu : 0 ≤ y + 1 - δ ∧ y + 1 - δ < 1 := by
    rw [← hy']
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hxb : x < 2 * δ := by
    by_contra! hh
    have hf := word_prefix_unit θ y (x - δ) hy hxu h₁'.symm m le_rfl
    rw [hm] at hf
    exact floor_cross hyδ (by linarith : δ ≤ x - δ) hf
  -- An odd index near the middle separates the phases of the other equal half-word.
  let o := c / 2
  let j := 2 * o + 1
  have hjm : j ≤ m := by dsimp [j, m, o]; omega
  have hjc : c ≤ j := by dsimp [j, o]; omega
  have hjc' : j ≤ c + 1 := by dsimp [j, o]; omega
  let z : ℝ := 1 / 2 + (j : ℝ) * ε
  have hz₀ : (j : ℝ) * θ = (((o : ℤ) + 1 : ℤ) : ℝ) - z := by
    dsimp [θ, z, j]
    push_cast
    ring
  have hj₁ := mul_le_mul_of_nonneg_right
    (show (c : ℝ) ≤ j by exact_mod_cast hjc) he.le
  have hj₂ := mul_le_mul_of_nonneg_right
    (show (j : ℝ) ≤ (c : ℝ) + 1 by exact_mod_cast hjc') he.le
  have hδ : δ = 2 * (c : ℝ) * ε := by simp [δ, m]
  have hzx : x < z := by dsimp [z]; linarith
  have hzy : z ≤ y + 1 - δ := by dsimp [z]; nlinarith [hy.1]
  have hf := word_prefix_unit θ x (y + 1 - δ) hx hyu h₂'.symm j hjm
  exact floor_cross hzx hzy (by simpa only [hz₀] using hf)

theorem late_no_swap {ε x y : ℝ} {c : ℕ} (he : 0 < ε) (he' : ε < 1 / 128)
    (hd : 1 / 2 + 3 * ε ≤ ((2 * c : ℕ) : ℝ) * ε)
    (hs : ∀ q : ℤ, 1 / 16 ≤ |((2 * c : ℕ) : ℝ) * ε - ((q : ℝ) + 1 / 2)|)
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (hcount : ⌊x + ((2 * c : ℕ) : ℝ) * (1 / 2 - ε)⌋ =
      ⌊y + ((2 * c : ℕ) : ℝ) * (1 / 2 - ε)⌋ + 1)
    (h₁ : rotationWord (1 / 2 - ε) (x + ((2 * c : ℕ) : ℝ) * (1 / 2 - ε)) (2 * c) =
      rotationWord (1 / 2 - ε) y (2 * c))
    (h₂ : rotationWord (1 / 2 - ε) (y + ((2 * c : ℕ) : ℝ) * (1 / 2 - ε)) (2 * c) =
      rotationWord (1 / 2 - ε) x (2 * c)) : False := by
  let m := 2 * c
  let θ : ℝ := 1 / 2 - ε
  have gap {a b : ℝ} (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1)
      (hab : rotationWord θ a m = rotationWord θ b m) : |a - b| < 4 * ε := by
    have hba := floor_gap he hd ha.1 hb.2 (word_prefix_unit θ a b ha hb hab)
    have hab' := floor_gap he hd hb.1 ha.2 (word_prefix_unit θ b a hb ha hab.symm)
    exact abs_lt.mpr ⟨by linarith, hab'⟩
  have frac_gap {a b : ℝ} (hb : 0 ≤ b ∧ b < 1)
      (hab : rotationWord θ (a + (m : ℝ) * θ) m = rotationWord θ b m) :
      |Int.fract (a + (m : ℝ) * θ) - b| < 4 * ε :=
    gap ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hb ((word_fract ..).trans hab)
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp (frac_gap hy h₁)
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp (frac_gap hx h₂)
  -- Adding the two phase errors cancels the starting phases and leaves an odd integer shift.
  have hb := hs ((c : ℤ) - ⌊y + (m : ℝ) * θ⌋ - 1)
  have hc' : (m : ℝ) = 2 * (c : ℝ) := by simp [m]
  change ⌊x + (m : ℝ) * θ⌋ = ⌊y + (m : ℝ) * θ⌋ + 1 at hcount
  rw [← Int.self_sub_floor] at hx₁ hx₂ hy₁ hy₂
  rw [hcount] at hx₁ hx₂
  push_cast at hx₁ hx₂
  change 1 / 16 ≤ |(m : ℝ) * ε - _| at hb
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one] at hb
  have hm : (m : ℝ) * θ = (c : ℝ) - (m : ℝ) * ε := by dsimp [θ]; linarith
  exact (not_lt_of_ge hb) (abs_lt.mpr ⟨by linarith, by linarith⟩)

end OMA.Sturmian

open OMA.S_mo_235269 OMA.Sturmian

theorem OMA.solution : type_of% @OMA.S_mo_235269.main := by
  obtain ⟨a, ha, ha₀, ha₁, hir⟩ := exists_digits
  let α := Real.ofDigits a
  let ε : ℝ := α / 1024
  let θ : ℝ := 1 / 2 - ε
  have hα₁ : 9 / 16 ≤ α := by
    rcases digit_first ha with ⟨hf, _, _⟩ | ⟨_, h, _⟩
    · omega
    · exact h
  have hα₂ : α ≤ 5 / 8 := by
    have h := digit_step a
    have h' := digit_step (fun i => a (i + 1))
    rw [ha₀] at h
    simp only [zero_add, ha₁] at h'
    have ht := Real.ofDigits_le_one (fun i => a (i + 1 + 1))
    change 4 * α = _ at h
    push_cast at h h'
    linarith
  have he : 0 < ε := by dsimp [ε]; linarith
  have he' : ε < 1 / 128 := by dsimp [ε]; linarith
  have hεirr : Irrational ε := by
    simpa only [Rat.cast_ofNat] using hir.div_ratCast (q := 1024) (by norm_num)
  refine ⟨θ, ?_, by dsimp [θ]; linarith, by dsimp [θ]; linarith, ?_⟩
  · simpa [θ] using hεirr.ratCast_sub (1 / 2 : ℚ)
  intro n hn
  let k := n - 1
  let c : ℕ := 2 ^ (k - 1)
  let m := 2 * c
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hc : 1 ≤ c := Nat.succ_le_of_lt (by dsimp [c]; positivity)
  have hm : 2 ^ k = m := by
    change 2 ^ k = 2 * 2 ^ (k - 1)
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hlen : 2 ^ n = m + m := by
    rw [show n = k + 1 by dsimp [k]; omega, pow_succ, hm]
    omega
  have hpow : (m : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast hm.symm
  have reject {u v : ℝ} (hu : 0 ≤ u ∧ u < 1) (hv : 0 ≤ v ∧ v < 1) (hvu : v ≤ u)
      (hne : rotationWord θ u m ≠ rotationWord θ v m)
      (h₁ : rotationWord θ (u + (m : ℝ) * θ) m = rotationWord θ v m)
      (h₂ : rotationWord θ (v + (m : ℝ) * θ) m = rotationWord θ u m) : False := by
    have hcount := consecutive_floors hu hv hvu hne h₁ h₂
    by_cases hsmall : k < 10
    · have hp : (m : ℝ) ≤ 512 := by
        rw [hpow, show (512 : ℝ) = 2 ^ 9 by norm_num]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hd : (m : ℝ) * ε ≤ 5 / 16 := by
        calc
          _ ≤ 512 * ε := mul_le_mul_of_nonneg_right hp he.le
          _ ≤ _ := by dsimp [ε]; linarith
      exact early_no_swap hc he he' hd hu hv hcount h₁ h₂
    · have hscale : (m : ℝ) * ε = (2 : ℝ) ^ (k - 10) * α := by
        rw [hpow]
        conv_lhs => rw [show k = 10 + (k - 10) by omega, pow_add]
        norm_num
        dsimp [ε]
        ring
      have hlarge : α ≤ (m : ℝ) * ε := by
        rw [hscale]
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
      have hd : 1 / 2 + 3 * ε ≤ (m : ℝ) * ε := by linarith
      have hs (q : ℤ) : 1 / 16 ≤ |(m : ℝ) * ε - ((q : ℝ) + 1 / 2)| := by
        rw [hscale]
        exact dyadic_distance ha (k - 10) q
      exact late_no_swap he he' hd hs hu hv hcount h₁ h₂
  rintro ⟨x, y, h⟩
  unfold BadAtPhases at h
  rw [hlen, hm, ← word_fract θ x, ← word_fract θ y] at h
  obtain ⟨hne, h₁, h₂⟩ := half_words h.1 h.2
  have hx : 0 ≤ Int.fract x ∧ Int.fract x < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hy : 0 ≤ Int.fract y ∧ Int.fract y < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rcases le_total (Int.fract y) (Int.fract x) with hxy | hyx
  · exact reject hx hy hxy hne h₁ h₂
  · exact reject hy hx hyx (Ne.symm hne) h₂ h₁
