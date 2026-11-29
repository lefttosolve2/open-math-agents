import OMAStatements.S_oeis_a091524

-- Problem: A091524, Kurkov's conjecture a(n) = sqrt(A028982(n)/A006337(n)), for the sequence
-- determined by a(floor(k(1+sqrt 2))) = k and a(floor(k(1+1/sqrt 2))) = k.
-- Upstream: statements/oeis-a091524.lean (declaration OMA.S_oeis_a091524.main)
--
-- Proof outline. Let x = A028982(n). Below x there are s squares and t twice-squares, where
-- s^2 < x <= (s+1)^2 and 2t^2 < x <= 2(t+1)^2 (the two families are disjoint since 2 is not a
-- rational square), so n - 1 = s + t.
-- If x = k^2 then s = k - 1 and t = m with 2m^2 < k^2 < 2(m+1)^2, so n = k + m
-- = floor(k(1+1/sqrt 2)), a(n) = k, and floor(n sqrt 2) = 2m + k, floor((n+1) sqrt 2) = 2m + k + 1,
-- so A006337(n) = 1.
-- If x = 2k^2 then t = k - 1 and s = m with m^2 < 2k^2 < (m+1)^2, so n = k + m
-- = floor(k(1+sqrt 2)), a(n) = k, and floor(n sqrt 2) = m + 2k - 1, floor((n+1) sqrt 2) = m + 2k + 1,
-- so A006337(n) = 2. All floors are certified by integer inequalities between squares.

namespace OMA.P091524

open OMA.S_oeis_a091524

/-- `2` is not the square of a rational: `m^2 = 2 k^2` is impossible for `k > 0`. -/
lemma sq_ne (m k : ℕ) (hk : 0 < k) : m ^ 2 ≠ 2 * k ^ 2 := by
  intro h
  have hm : m ≠ 0 := by
    rintro rfl
    have : 0 < k ^ 2 := by positivity
    omega
  have hv := congrArg (padicValNat 2) h
  have hk0 : k ≠ 0 := by omega
  have hk2 : k ^ 2 ≠ 0 := by positivity
  rw [padicValNat.pow, padicValNat.mul, padicValNat.pow, padicValNat.self] at hv
  · omega
  all_goals first | exact hm | exact hk0 | exact hk2 | norm_num

open Classical in
/-- The number of squares and twice-squares below `x`. -/
lemma count_eq (x s t : ℕ) (hs1 : s ^ 2 < x) (hs2 : x ≤ (s + 1) ^ 2) (ht1 : 2 * t ^ 2 < x)
    (ht2 : x ≤ 2 * (t + 1) ^ 2) : Nat.count IsSquareOrTwiceSquare x = s + t := by
  rw [Nat.count_eq_card_filter_range]
  have hset : (Finset.range x).filter IsSquareOrTwiceSquare =
      (Finset.Icc 1 s).image (fun j => j ^ 2) ∪ (Finset.Icc 1 t).image (fun j => 2 * j ^ 2) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hm, j, hj, rfl | rfl⟩
      · left
        refine ⟨j, ⟨hj, ?_⟩, rfl⟩
        by_contra hcon
        have : (s + 1) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · right
        refine ⟨j, ⟨hj, ?_⟩, rfl⟩
        by_contra hcon
        have : (t + 1) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
    · rintro (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · have : j ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hj2 2
        exact ⟨by omega, j, hj1, Or.inl rfl⟩
      · have : j ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hj2 2
        exact ⟨by omega, j, hj1, Or.inr rfl⟩
  have hd : Disjoint ((Finset.Icc 1 s).image (fun j => j ^ 2))
      ((Finset.Icc 1 t).image (fun j => 2 * j ^ 2)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
    obtain ⟨i, _, rfl⟩ := h1
    obtain ⟨j, ⟨hj, _⟩, hji⟩ := h2
    exact sq_ne i j hj hji.symm
  have hi1 : Function.Injective (fun j : ℕ => j ^ 2) := by
    intro i j h
    exact Nat.pow_left_injective (by norm_num) h
  have hi2 : Function.Injective (fun j : ℕ => 2 * j ^ 2) := by
    intro i j h
    have h0 : 2 * i ^ 2 = 2 * j ^ 2 := h
    have h' : i ^ 2 = j ^ 2 := by omega
    exact Nat.pow_left_injective (by norm_num) h'
  rw [hset, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hi1,
    Finset.card_image_of_injective _ hi2]
  simp

lemma inf : (setOf IsSquareOrTwiceSquare).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j + 1) ^ 2)
  · intro i j h
    have h' : (i + 1) ^ 2 = (j + 1) ^ 2 := h
    have := Nat.pow_left_injective (by norm_num) h'
    omega
  · intro j
    exact ⟨j + 1, by omega, Or.inl rfl⟩

/-- `floor(N sqrt 2) = M` from `M^2 ≤ 2 N^2 < (M+1)^2`. -/
lemma floor_sqrt2 (N M : ℕ) (h1 : M ^ 2 ≤ 2 * N ^ 2) (h2 : 2 * N ^ 2 < (M + 1) ^ 2) :
    ⌊(N : ℝ) * Real.sqrt 2⌋₊ = M := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hy0 : 0 ≤ (N : ℝ) * Real.sqrt 2 := by positivity
  have hyy : ((N : ℝ) * Real.sqrt 2) * ((N : ℝ) * Real.sqrt 2) = 2 * (N : ℝ) ^ 2 := by
    rw [mul_mul_mul_comm, hs]
    ring
  have c1 : (M : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast h1
  have c2 : 2 * (N : ℝ) ^ 2 < ((M : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  generalize (N : ℝ) * Real.sqrt 2 = y at hy0 hyy ⊢
  rw [Nat.floor_eq_iff hy0]
  constructor
  · by_contra hcon
    push Not at hcon
    have := mul_self_lt_mul_self hy0 hcon
    nlinarith
  · by_contra hcon
    push Not at hcon
    have := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1) hcon
    nlinarith

lemma floorA (k m : ℕ) (h1 : m ^ 2 ≤ 2 * k ^ 2) (h2 : 2 * k ^ 2 < (m + 1) ^ 2) :
    ⌊(k : ℝ) * (1 + Real.sqrt 2)⌋₊ = k + m := by
  have e : (k : ℝ) * (1 + Real.sqrt 2) = (k : ℝ) * Real.sqrt 2 + ((k : ℕ) : ℝ) := by ring
  rw [e, Nat.floor_add_natCast (by positivity), floor_sqrt2 k m h1 h2]
  omega

lemma floorB (k m : ℕ) (h1 : 2 * m ^ 2 ≤ k ^ 2) (h2 : k ^ 2 < 2 * (m + 1) ^ 2) :
    ⌊(k : ℝ) * (1 + 1 / Real.sqrt 2)⌋₊ = k + m := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hpos.ne' (by norm_num)]
    linarith
  have e : (k : ℝ) * (1 + 1 / Real.sqrt 2) = (k : ℝ) * Real.sqrt 2 / 2 + ((k : ℕ) : ℝ) := by
    rw [hinv]
    ring
  have hy0 : 0 ≤ (k : ℝ) * Real.sqrt 2 := by positivity
  have hyy : ((k : ℝ) * Real.sqrt 2) * ((k : ℝ) * Real.sqrt 2) = 2 * (k : ℝ) ^ 2 := by
    rw [mul_mul_mul_comm, hs]
    ring
  have c1 : 2 * (m : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by exact_mod_cast h1
  have c2 : (k : ℝ) ^ 2 < 2 * ((m : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [e]
  generalize (k : ℝ) * Real.sqrt 2 = y at hy0 hyy ⊢
  have hfl : ⌊y / 2⌋₊ = m := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · by_contra hcon
      push Not at hcon
      have hlt : y < 2 * (m : ℝ) := by linarith
      have := mul_self_lt_mul_self hy0 hlt
      nlinarith
    · by_contra hcon
      push Not at hcon
      have hle : 2 * ((m : ℝ) + 1) ≤ y := by linarith
      have := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1)) hle
      nlinarith
  rw [Nat.floor_add_natCast (by positivity), hfl]
  omega

/-- `A006337(k + m) = 1` when `2 m^2 < k^2 < 2 (m+1)^2`. -/
lemma eta_one (k m : ℕ) (hk : 1 ≤ k) (b1 : 2 * m ^ 2 ≤ k ^ 2) (b2 : k ^ 2 < 2 * (m + 1) ^ 2) :
    A006337 (k + m) = 1 := by
  have f1 := floor_sqrt2 (k + m) (2 * m + k) (by nlinarith) (by nlinarith)
  have f2 := floor_sqrt2 (k + m + 1) (2 * m + k + 1) (by nlinarith) (by nlinarith)
  rw [Nat.cast_add_one] at f2
  unfold A006337
  rw [f1, f2]
  omega

/-- `A006337(k + m) = 2` when `m^2 < 2 k^2 < (m+1)^2`. -/
lemma eta_two (k m : ℕ) (hk : 1 ≤ k) (b1 : m ^ 2 < 2 * k ^ 2) (b2 : 2 * k ^ 2 < (m + 1) ^ 2) :
    A006337 (k + m) = 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have f1 := floor_sqrt2 (j + 1 + m) (m + 2 * j + 1) (by nlinarith) (by nlinarith)
  have f2 := floor_sqrt2 (j + 1 + m + 1) (m + 2 * j + 3) (by nlinarith) (by nlinarith)
  rw [Nat.cast_add_one] at f2
  unfold A006337
  rw [f1, f2]
  omega

open Classical in
theorem core (a : ℕ → ℕ)
    (ha : ∀ k : ℕ, 1 ≤ k →
      a ⌊(k : ℝ) * (1 + Real.sqrt 2)⌋₊ = k ∧ a ⌊(k : ℝ) * (1 + 1 / Real.sqrt 2)⌋₊ = k)
    (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) = Real.sqrt ((A028982 n : ℝ) / (A006337 n : ℝ)) := by
  have hP : IsSquareOrTwiceSquare (A028982 n) := Nat.nth_mem_of_infinite inf (n - 1)
  have hc : Nat.count IsSquareOrTwiceSquare (A028982 n) = n - 1 :=
    Nat.count_nth_of_infinite inf (n - 1)
  obtain ⟨k, hk, hx | hx⟩ := hP
  · -- x = k^2
    have m1 := Nat.sqrt_le' (k ^ 2 / 2)
    have m2 : k ^ 2 / 2 < (Nat.sqrt (k ^ 2 / 2) + 1) ^ 2 := Nat.lt_succ_sqrt' (k ^ 2 / 2)
    generalize Nat.sqrt (k ^ 2 / 2) = m at m1 m2
    have b1 : 2 * m ^ 2 ≤ k ^ 2 := by omega
    have b2 : k ^ 2 < 2 * (m + 1) ^ 2 := by omega
    have b1' : 2 * m ^ 2 < k ^ 2 := by
      have hne : k ^ 2 ≠ 2 * m ^ 2 := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0
          have : 0 < k ^ 2 := by positivity
          omega
        · exact sq_ne k m h0
      omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hcnt := count_eq ((j + 1) ^ 2) j m (by nlinarith) le_rfl b1' (by omega)
    rw [hx, hcnt] at hc
    have hnk : n = j + 1 + m := by omega
    have hfl := floorB (j + 1) m b1 b2
    have han := (ha (j + 1) (by omega)).2
    rw [hfl, ← hnk] at han
    have heta := eta_one (j + 1) m (by omega) b1 b2
    rw [← hnk] at heta
    rw [han, hx, heta]
    push_cast
    rw [div_one, Real.sqrt_sq (by positivity)]
  · -- x = 2 k^2
    have m1 := Nat.sqrt_le' (2 * k ^ 2)
    have m2 : 2 * k ^ 2 < (Nat.sqrt (2 * k ^ 2) + 1) ^ 2 := Nat.lt_succ_sqrt' (2 * k ^ 2)
    generalize Nat.sqrt (2 * k ^ 2) = m at m1 m2
    have b1' : m ^ 2 < 2 * k ^ 2 := by
      have hne := sq_ne m k hk
      omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hcnt := count_eq (2 * (j + 1) ^ 2) m j b1' (by omega) (by nlinarith) le_rfl
    rw [hx, hcnt] at hc
    have hnk : n = j + 1 + m := by omega
    have hfl := floorA (j + 1) m m1 m2
    have han := (ha (j + 1) (by omega)).1
    rw [hfl, ← hnk] at han
    have heta := eta_two (j + 1) m (by omega) b1' m2
    rw [← hnk] at heta
    rw [han, hx, heta]
    push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.sqrt_sq (by positivity)]

end OMA.P091524

theorem OMA.solution : type_of% @OMA.S_oeis_a091524.main := by
  intro a ha n hn
  exact OMA.P091524.core a ha n hn
