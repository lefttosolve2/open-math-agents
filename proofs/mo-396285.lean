import OMAStatements.S_mo_396285

-- Proof of mo-396285: Infinitely many nonempty Seiberg-Witten moduli spaces

namespace OMA.P_mo_396285

open OMA.S_mo_396285

private lemma int_mul_le_mul_of_nonneg {a b c d : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    a * b ≤ c * d := by
  have ha' : a = (a.toNat : ℤ) := by omega
  have hb' : b = (b.toNat : ℤ) := by omega
  have hc' : c = (c.toNat : ℤ) := by omega
  have hd' : d = (d.toNat : ℤ) := by omega
  have hnat : a.toNat * b.toNat ≤ c.toNat * d.toNat :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [ha', hb', hc', hd']
  have h1 : (a.toNat : ℤ) * (b.toNat : ℤ) = ((a.toNat * b.toNat : ℕ) : ℤ) := by push_cast; rfl
  have h2 : (c.toNat : ℤ) * (d.toNat : ℤ) = ((c.toNat * d.toNat : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, h2]
  omega

private lemma int_sq_nonneg (a : ℤ) : 0 ≤ a ^ 2 := by
  have hcases : 0 ≤ a ∨ 0 ≤ -a := by omega
  rcases hcases with ha | hna
  · have h := int_mul_le_mul_of_nonneg (le_refl 0) (le_refl 0) ha ha
    have hEq : a ^ 2 = a * a := by ring
    omega
  · have h := int_mul_le_mul_of_nonneg (le_refl 0) (le_refl 0) hna hna
    have hEq : a ^ 2 = (-a) * (-a) := by ring
    omega

private lemma int_abs_le_sq (a : ℤ) : -a ^ 2 ≤ a ∧ a ≤ a ^ 2 := by
  have hcases : a = 0 ∨ 1 ≤ a ∨ 1 ≤ -a := by omega
  rcases hcases with rfl | hpos | hneg
  · simp
  · have h1 : a ≤ a * a := by
      have := int_mul_le_mul_of_nonneg (by omega : 0 ≤ a) (by omega : (0 : ℤ) ≤ 1) (le_refl a) hpos
      simpa using this
    have hEq : a ^ 2 = a * a := by ring
    omega
  · have h1 : -a ≤ (-a) * (-a) := by
      have := int_mul_le_mul_of_nonneg (by omega : 0 ≤ -a) (by omega : (0 : ℤ) ≤ 1) (le_refl (-a)) hneg
      simpa using this
    have hEq : a ^ 2 = (-a) * (-a) := by ring
    omega

private lemma sumSq_nonneg (v : ℕ → ℤ) : ∀ n : ℕ, 0 ≤ sumSq v n
  | 0 => le_refl 0
  | n + 1 => by
    simp only [sumSq]
    have h1 := sumSq_nonneg v n
    have h2 := int_sq_nonneg (v n)
    omega

private lemma sq_le_sumSq (v : ℕ → ℤ) : ∀ {n i : ℕ}, i < n → v i ^ 2 ≤ sumSq v n
  | 0, _, hi => by omega
  | n + 1, i, hi => by
    simp only [sumSq]
    by_cases h : i = n
    · subst h
      have h1 := sumSq_nonneg v i
      omega
    · have h1 := sq_le_sumSq v (by omega : i < n)
      have h2 := int_sq_nonneg (v n)
      omega

private lemma dotN_zero_right (x : ℕ → ℤ) : ∀ n : ℕ, dotN x (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [dotN, mul_zero, add_zero]
    exact dotN_zero_right x n

private lemma sumSq_zero : ∀ n : ℕ, sumSq (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumSq, zero_pow (by omega : 2 ≠ 0), add_zero]
    exact sumSq_zero n

private lemma dotN_basis (x : ℕ → ℤ) (i : ℕ) :
    ∀ n : ℕ, dotN x (fun t => if t = i then 1 else 0) n = if i < n then x i else 0
  | 0 => by simp [dotN]
  | n + 1 => by
    simp only [dotN, dotN_basis x i n]
    by_cases h1 : n = i
    · subst h1
      simp only [↓reduceIte, mul_one, lt_self_iff_false, zero_add, Nat.lt_succ_self]
    · have hiff : i < n + 1 ↔ i < n := by omega
      simp only [h1, ↓reduceIte, mul_zero, add_zero, hiff]

private lemma sumSq_basis (i : ℕ) :
    ∀ n : ℕ, sumSq (fun t => if t = i then 1 else 0) n = if i < n then 1 else 0
  | 0 => by simp [sumSq]
  | n + 1 => by
    simp only [sumSq, sumSq_basis i n]
    by_cases h1 : n = i
    · subst h1
      simp only [↓reduceIte, one_pow, lt_self_iff_false, zero_add, Nat.lt_succ_self]
    · have hiff : i < n + 1 ↔ i < n := by omega
      simp only [h1, ↓reduceIte, zero_pow (by omega : 2 ≠ 0), add_zero, hiff]

private lemma dotN_sub_sumSq_even (x u : ℕ → ℤ) :
    ∀ n : ℕ, (∀ i, i < n → ∃ m : ℤ, x i = 2 * m + 1) → 2 ∣ (dotN x u n - sumSq u n)
  | 0, _ => ⟨0, by simp [dotN, sumSq]⟩
  | n + 1, hx => by
    rcases dotN_sub_sumSq_even x u n (fun i hi => hx i (Nat.lt_succ_of_lt hi)) with ⟨q₁, hq₁⟩
    rcases hx n (Nat.lt_succ_self n) with ⟨m, hm⟩
    have hstep : ∃ q₂ : ℤ, x n * u n - u n ^ 2 = 2 * q₂ := by
      obtain ⟨t, ht⟩ : ∃ t : ℤ, u n = 2 * t ∨ u n = 2 * t + 1 := ⟨u n / 2, by omega⟩
      rcases ht with hu | hu
      · refine ⟨2 * m * t + t - 2 * t ^ 2, ?_⟩
        rw [hm, hu]
        ring
      · refine ⟨2 * m * t + m - t - 2 * t ^ 2, ?_⟩
        rw [hm, hu]
        ring
    rcases hstep with ⟨q₂, hq₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    simp only [dotN, sumSq]
    calc
      dotN x u n + x n * u n - (sumSq u n + u n ^ 2) =
          (dotN x u n - sumSq u n) + (x n * u n - u n ^ 2) := by ring
      _ = 2 * q₁ + 2 * q₂ := by rw [hq₁, hq₂]
      _ = 2 * (q₁ + q₂) := by ring

private lemma part1_wu_characteristic (bp bm : ℕ) (x y : ℕ → ℤ) :
    isCharacteristic bp bm x y ↔ allOdd bp bm x y := by
  constructor
  · intro hchar
    constructor
    · intro i hi
      rcases hchar (fun t => if t = i then 1 else 0) (fun _ => 0) with ⟨q, hq⟩
      simp only [interPair, interSq, dotN_basis, sumSq_basis, dotN_zero_right, sumSq_zero,
        hi, ↓reduceIte, sub_zero] at hq
      exact ⟨q, by omega⟩
    · intro j hj
      rcases hchar (fun _ => 0) (fun t => if t = j then 1 else 0) with ⟨q, hq⟩
      simp only [interPair, interSq, dotN_basis, sumSq_basis, dotN_zero_right, sumSq_zero,
        hj, ↓reduceIte, zero_sub] at hq
      exact ⟨-q, by omega⟩
  · rintro ⟨hx, hy⟩ u w
    rcases dotN_sub_sumSq_even x u bp hx with ⟨q₁, hq₁⟩
    rcases dotN_sub_sumSq_even y w bm hy with ⟨q₂, hq₂⟩
    refine ⟨q₁ - q₂, ?_⟩
    unfold interPair interSq
    calc
      dotN x u bp - dotN y w bm - (sumSq u bp - sumSq w bm) =
          (dotN x u bp - sumSq u bp) - (dotN y w bm - sumSq w bm) := by ring
      _ = 2 * q₁ - 2 * q₂ := by rw [hq₁, hq₂]
      _ = 2 * (q₁ - q₂) := by ring

private lemma part2_generic_finiteness_box (bp bm : ℕ) (x y : ℕ → ℤ) (B D : ℤ)
    (hB : sumSq x bp ≤ B) (hD : D ≤ swVirtDim4 bp bm x y) :
    let C : ℤ := 4 + 5 * (bp : ℤ) - (bm : ℤ) + D
    sumSq y bm ≤ B - C ∧
    totalEnergy bp bm x y ≤ 2 * B - C ∧
    (∀ i, i < bp → x i ^ 2 ≤ B ∧ -B ≤ x i ∧ x i ≤ B) ∧
    (∀ j, j < bm → y j ^ 2 ≤ B - C ∧ -(B - C) ≤ y j ∧ y j ≤ B - C) := by
  intro C
  have hQ : C ≤ interSq bp bm x y := by
    unfold swVirtDim4 at hD
    dsimp only [C]
    omega
  have hEm : sumSq y bm ≤ B - C := by
    unfold interSq at hQ
    omega
  refine ⟨hEm, ?_, ?_, ?_⟩
  · unfold totalEnergy
    omega
  · intro i hi
    have hsq := sq_le_sumSq x hi
    have habs := int_abs_le_sq (x i)
    omega
  · intro j hj
    have hsq := sq_le_sumSq y hj
    have habs := int_abs_le_sq (y j)
    omega

private lemma sumSq_shiftASD0 (y₀ : ℕ → ℤ) (k : ℤ) :
    ∀ bm : ℕ, 1 ≤ bm →
      sumSq (shiftASD0 y₀ k) bm = sumSq y₀ bm + 4 * k * y₀ 0 + 4 * k ^ 2
  | 0, h => by omega
  | 1, _ => by
    simp only [sumSq, shiftASD0, ↓reduceIte, zero_add]
    ring
  | bm + 2, _ => by
    have ih := sumSq_shiftASD0 y₀ k (bm + 1) (by omega)
    simp only [sumSq] at ih ⊢
    rw [ih]
    have hne : bm + 1 ≠ 0 := by omega
    simp only [shiftASD0, hne, ↓reduceIte]
    ring

private lemma part3_nongeneric_dichotomy :
    (∀ (bp : ℕ) (x y : ℕ → ℤ) (B : ℤ),
      sumSq x bp ≤ B →
      sumSq y 0 = 0 ∧ (∀ i, i < bp → x i ^ 2 ≤ B ∧ -B ≤ x i ∧ x i ≤ B)) ∧
    (∀ (bp bm : ℕ), 1 ≤ bm →
      ∀ (x₀ y₀ : ℕ → ℤ) (B : ℤ),
        isCharacteristic bp bm x₀ y₀ → sumSq x₀ bp ≤ B →
        (∀ k : ℤ, isCharacteristic bp bm x₀ (shiftASD0 y₀ k)) ∧
        (∀ k₁ k₂ : ℤ, shiftASD0 y₀ k₁ = shiftASD0 y₀ k₂ → k₁ = k₂) ∧
        (∀ k : ℤ, interSq bp bm x₀ (shiftASD0 y₀ k) =
          interSq bp bm x₀ y₀ - 4 * k * y₀ 0 - 4 * k ^ 2) ∧
        (∀ T : ℤ, ∃ k : ℤ, swVirtDim4 bp bm x₀ (shiftASD0 y₀ k) < T)) := by
  constructor
  · intro bp x y B hB
    refine ⟨rfl, ?_⟩
    intro i hi
    have hsq := sq_le_sumSq x hi
    have habs := int_abs_le_sq (x i)
    omega
  · intro bp bm hbm x₀ y₀ B hchar _
    have hodd : allOdd bp bm x₀ y₀ := (part1_wu_characteristic bp bm x₀ y₀).mp hchar
    have hsq_shift : ∀ k : ℤ,
        interSq bp bm x₀ (shiftASD0 y₀ k) = interSq bp bm x₀ y₀ - 4 * k * y₀ 0 - 4 * k ^ 2 := by
      intro k
      unfold interSq
      rw [sumSq_shiftASD0 y₀ k bm hbm]
      ring
    refine ⟨?_, ?_, hsq_shift, ?_⟩
    · intro k
      rw [part1_wu_characteristic]
      refine ⟨hodd.1, ?_⟩
      intro j hj
      rcases hodd.2 j hj with ⟨m, hm⟩
      by_cases hj0 : j = 0
      · subst hj0
        exact ⟨m + k, by simp [shiftASD0, hm]; ring⟩
      · exact ⟨m, by simp [shiftASD0, hj0, hm]⟩
    · intro k₁ k₂ heq
      have h0 := congrFun heq 0
      simp only [shiftASD0, ↓reduceIte] at h0
      omega
    · intro T
      let S : ℤ := interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T
      let k : ℤ := ((y₀ 0).natAbs : ℤ) + (S.natAbs : ℤ) + 1
      refine ⟨k, ?_⟩
      unfold swVirtDim4
      rw [hsq_shift k]
      have hk1 : 1 ≤ k := by omega
      have hky : 1 ≤ k + y₀ 0 := by omega
      have hprod : k ≤ k * (k + y₀ 0) := by
        have := int_mul_le_mul_of_nonneg (by omega : 0 ≤ k) (by omega : (0 : ℤ) ≤ 1) (le_refl k) hky
        simpa using this
      have hquad : 4 * k * y₀ 0 + 4 * k ^ 2 = 4 * (k * (k + y₀ 0)) := by ring
      have hSk : S < k := by omega
      dsimp only [S] at hSk
      omega

private lemma dotN_kahlerTwist_tail (ωm y₀ : ℕ → ℤ) (k : ℤ) :
    ∀ n : ℕ, 2 ≤ n →
      dotN ωm (kahlerTwistASD y₀ k) n - ωm 0 * (y₀ 0 + 2 * k) - ωm 1 * (y₀ 1 - 2 * k) =
        dotN ωm y₀ n - ωm 0 * y₀ 0 - ωm 1 * y₀ 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    simp only [dotN, kahlerTwistASD, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, zero_add]
    ring
  | n + 3, _ => by
    have ih := dotN_kahlerTwist_tail ωm y₀ k (n + 2) (by omega)
    have h0 : n + 2 ≠ 0 := by omega
    have h1 : n + 2 ≠ 1 := by omega
    have hval : kahlerTwistASD y₀ k (n + 2) = y₀ (n + 2) := by
      simp only [kahlerTwistASD, h0, h1, ↓reduceIte]
    change dotN ωm (kahlerTwistASD y₀ k) (n + 2) + ωm (n + 2) * kahlerTwistASD y₀ k (n + 2) -
      ωm 0 * (y₀ 0 + 2 * k) - ωm 1 * (y₀ 1 - 2 * k) =
      dotN ωm y₀ (n + 2) + ωm (n + 2) * y₀ (n + 2) - ωm 0 * y₀ 0 - ωm 1 * y₀ 1
    rw [hval]
    omega

private lemma sumSq_kahlerTwistASD (y₀ : ℕ → ℤ) (k : ℤ) :
    ∀ bm : ℕ, 2 ≤ bm →
      sumSq (kahlerTwistASD y₀ k) bm = sumSq y₀ bm + 4 * k * (y₀ 0 - y₀ 1) + 8 * k ^ 2
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    simp only [sumSq, kahlerTwistASD, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, zero_add]
    ring
  | bm + 3, _ => by
    have ih := sumSq_kahlerTwistASD y₀ k (bm + 2) (by omega)
    simp only [sumSq] at ih ⊢
    rw [ih]
    have h0 : bm + 2 ≠ 0 := by omega
    have h1 : bm + 2 ≠ 1 := by omega
    simp only [kahlerTwistASD, h0, h1, ↓reduceIte]
    ring

private lemma part4_kahler_asd_twist (bp bm : ℕ) (_hbp : 2 ≤ bp) (hbm : 2 ≤ bm)
    (x₀ y₀ ωp ωm : ℕ → ℤ) (α : ℤ) (hchar : isCharacteristic bp bm x₀ y₀) :
    (∀ k : ℤ, isCharacteristic bp bm x₀ (kahlerTwistASD y₀ k)) ∧
    (∀ k₁ k₂ : ℤ, kahlerTwistASD y₀ k₁ = kahlerTwistASD y₀ k₂ → k₁ = k₂) ∧
    (∀ k : ℤ, kahlerPairingEqualArea bp bm ωp ωm α x₀ (kahlerTwistASD y₀ k) =
      kahlerPairingEqualArea bp bm ωp ωm α x₀ y₀) ∧
    (∀ k : ℤ, interSq bp bm x₀ (kahlerTwistASD y₀ k) =
      interSq bp bm x₀ y₀ - 4 * k * (y₀ 0 - y₀ 1) - 8 * k ^ 2) ∧
    (∀ T : ℤ, ∃ k : ℤ, swVirtDim4 bp bm x₀ (kahlerTwistASD y₀ k) < T) := by
  have hodd : allOdd bp bm x₀ y₀ := (part1_wu_characteristic bp bm x₀ y₀).mp hchar
  have hsq_twist : ∀ k : ℤ,
      interSq bp bm x₀ (kahlerTwistASD y₀ k) =
        interSq bp bm x₀ y₀ - 4 * k * (y₀ 0 - y₀ 1) - 8 * k ^ 2 := by
    intro k
    unfold interSq
    rw [sumSq_kahlerTwistASD y₀ k bm hbm]
    ring
  refine ⟨?_, ?_, ?_, hsq_twist, ?_⟩
  · intro k
    rw [part1_wu_characteristic]
    refine ⟨hodd.1, ?_⟩
    intro j hj
    rcases hodd.2 j hj with ⟨m, hm⟩
    by_cases hj0 : j = 0
    · subst hj0
      exact ⟨m + k, by simp [kahlerTwistASD, hm]; ring⟩
    · by_cases hj1 : j = 1
      · subst hj1
        exact ⟨m - k, by simp [kahlerTwistASD, hm]; ring⟩
      · exact ⟨m, by simp [kahlerTwistASD, hj0, hj1, hm]⟩
  · intro k₁ k₂ heq
    have h0 := congrFun heq 0
    simp only [kahlerTwistASD, ↓reduceIte] at h0
    omega
  · intro k
    unfold kahlerPairingEqualArea
    simp only [hbm, ↓reduceIte, kahlerTwistASD, show (1 : ℕ) ≠ 0 by omega]
    have htail := dotN_kahlerTwist_tail ωm y₀ k bm hbm
    have hα : α * (y₀ 0 + 2 * k) + α * (y₀ 1 - 2 * k) = α * y₀ 0 + α * y₀ 1 := by ring
    omega
  · intro T
    let S : ℤ := interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T
    let k : ℤ := ((y₀ 0 - y₀ 1).natAbs : ℤ) + (S.natAbs : ℤ) + 1
    refine ⟨k, ?_⟩
    unfold swVirtDim4
    rw [hsq_twist k]
    have hk1 : 1 ≤ k := by omega
    have hky : 1 ≤ 2 * k + (y₀ 0 - y₀ 1) := by omega
    have hprod : k ≤ k * (2 * k + (y₀ 0 - y₀ 1)) := by
      have := int_mul_le_mul_of_nonneg (by omega : 0 ≤ k) (by omega : (0 : ℤ) ≤ 1) (le_refl k) hky
      simpa using this
    have hquad : 4 * k * (y₀ 0 - y₀ 1) + 8 * k ^ 2 = 4 * (k * (2 * k + (y₀ 0 - y₀ 1))) := by ring
    have hSk : S < k := by omega
    dsimp only [S] at hSk
    omega

end OMA.P_mo_396285

theorem OMA.solution : type_of% @OMA.S_mo_396285.main := by
  exact ⟨OMA.P_mo_396285.part1_wu_characteristic,
    OMA.P_mo_396285.part2_generic_finiteness_box,
    OMA.P_mo_396285.part3_nongeneric_dichotomy,
    OMA.P_mo_396285.part4_kahler_asd_twist⟩
