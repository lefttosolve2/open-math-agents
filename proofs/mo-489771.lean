import OMAStatements.S_mo_489771

namespace OMA.S_mo_489771

private lemma sumUpTo_congr {n : ℕ} {f g : ℕ → ℚ} (h : ∀ i, i ≤ n → f i = g i) :
    sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
      simp only [sumUpTo]
      rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _)]

private lemma sumUpTo_add (n : ℕ) (f g : ℕ → ℚ) :
    sumUpTo n (fun i => f i + g i) = sumUpTo n f + sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumUpTo]
      rw [ih]
      ring

private lemma sumUpTo_mul_left (n : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    sumUpTo n (fun i => a * f i) = a * sumUpTo n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumUpTo]
      rw [ih]
      ring

private lemma sumUpTo_shift (n : ℕ) (f : ℕ → ℚ) :
    sumUpTo (n + 1) f = f 0 + sumUpTo n (fun i => f (i + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change sumUpTo (k + 1) f + f (k + 1 + 1) =
        f 0 + (sumUpTo k (fun i => f (i + 1)) + f (k + 1 + 1))
      rw [ih]
      ring

private lemma binom_gt : ∀ {n k : ℕ}, n < k → binom n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
      simp only [binom]
      rw [binom_gt (Nat.lt_of_succ_lt_succ h), binom_gt (Nat.lt_trans (Nat.lt_succ_self n) h)]
  | _, 0, h => absurd h (Nat.not_lt_zero _)

private lemma binom_self : ∀ n : ℕ, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [binom]
      rw [binom_self n, binom_gt (Nat.lt_succ_self n)]

private lemma binom_theorem (n : ℕ) (a b : ℚ) :
    sumUpTo n (fun i => (binom n i : ℚ) * a ^ i * b ^ (n - i)) = (a + b) ^ n := by
  induction n with
  | zero =>
      simp only [sumUpTo, binom, Nat.sub_zero, pow_zero, Nat.cast_one, mul_one]
  | succ k ih =>
      cases k with
      | zero =>
          simp only [sumUpTo, binom, Nat.sub_zero, Nat.sub_self, pow_zero, Nat.cast_one]
          ring
      | succ m =>
          have hsplit : (a + b) ^ (m + 2) = a * (a + b) ^ (m + 1) + b * (a + b) ^ (m + 1) := by ring
          rw [hsplit, ← ih, ← sumUpTo_mul_left, ← sumUpTo_mul_left]
          have hB : sumUpTo (m + 1) (fun i => b * ((binom (m + 1) i : ℚ) * a ^ i * b ^ (m + 1 - i))) =
              b ^ (m + 2) +
                sumUpTo m (fun j => (binom (m + 1) (j + 1) : ℚ) * a ^ (j + 1) * b ^ (m + 1 - j)) := by
            rw [sumUpTo_shift]
            have h0 : b * ((binom (m + 1) 0 : ℚ) * a ^ 0 * b ^ (m + 1 - 0)) = b ^ (m + 2) := by
              simp only [binom, Nat.cast_one, pow_zero, Nat.sub_zero]
              ring
            rw [h0]
            congr 1
            apply sumUpTo_congr
            intro j hj
            have hexp : m + 1 - (j + 1) + 1 = m + 1 - j := by omega
            calc b * ((binom (m + 1) (j + 1) : ℚ) * a ^ (j + 1) * b ^ (m + 1 - (j + 1)))
                = (binom (m + 1) (j + 1) : ℚ) * a ^ (j + 1) * (b ^ (m + 1 - (j + 1)) * b) := by ring
              _ = (binom (m + 1) (j + 1) : ℚ) * a ^ (j + 1) * b ^ (m + 1 - (j + 1) + 1) := by rw [← pow_succ b]
              _ = (binom (m + 1) (j + 1) : ℚ) * a ^ (j + 1) * b ^ (m + 1 - j) := by rw [hexp]
          have hA : sumUpTo (m + 1) (fun i => a * ((binom (m + 1) i : ℚ) * a ^ i * b ^ (m + 1 - i))) =
              sumUpTo m (fun j => (binom (m + 1) j : ℚ) * a ^ (j + 1) * b ^ (m + 1 - j)) +
              a ^ (m + 2) := by
            simp only [sumUpTo]
            have hlastA : a * ((binom (m + 1) (m + 1) : ℚ) * a ^ (m + 1) * b ^ (m + 1 - (m + 1))) =
                a ^ (m + 2) := by
              rw [binom_self, Nat.sub_self]
              simp only [Nat.cast_one, pow_zero, one_mul, mul_one]
              rw [pow_succ]
              ring
            rw [hlastA]
            congr 1
            apply sumUpTo_congr
            intro j _
            rw [pow_succ]
            ring
          rw [sumUpTo_shift]
          have hfirst : (binom (m + 2) 0 : ℚ) * a ^ 0 * b ^ (m + 2 - 0) = b ^ (m + 2) := by
            simp only [binom, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
          rw [hfirst]
          have hmid : sumUpTo (m + 1) (fun j =>
              (binom (m + 2) (j + 1) : ℚ) * a ^ (j + 1) * b ^ (m + 2 - (j + 1))) =
              sumUpTo m (fun j =>
                (binom (m + 1) j : ℚ) * a ^ (j + 1) * b ^ (m + 1 - j) +
                (binom (m + 1) (j + 1) : ℚ) * a ^ (j + 1) * b ^ (m + 1 - j)) +
              a ^ (m + 2) := by
            simp only [sumUpTo]
            have hlast : (binom (m + 2) (m + 2) : ℚ) * a ^ (m + 2) * b ^ (m + 2 - (m + 2)) =
                a ^ (m + 2) := by
              rw [binom_self, Nat.sub_self]
              simp only [Nat.cast_one, pow_zero, one_mul, mul_one]
            rw [hlast]
            congr 1
            apply sumUpTo_congr
            intro j _
            have hsub : m + 2 - (j + 1) = m + 1 - j := by omega
            rw [hsub]
            simp only [binom, Nat.cast_add]
            ring
          rw [hmid, sumUpTo_add, hA, hB]
          ring

private lemma evalPoly_basis_of_gt {N k : ℕ} (hk : N < k) (x : ℚ) :
    evalPoly N (basis k) x = 0 := by
  induction N with
  | zero =>
      have hne : (0 : ℕ) ≠ k := by omega
      simp only [evalPoly, sumUpTo, basis, hne, ↓reduceIte, zero_mul]
  | succ m ih =>
      have hne : m + 1 ≠ k := by omega
      simp only [evalPoly, sumUpTo]
      have hprev : sumUpTo m (fun n => basis k n * x ^ n) = 0 :=
        ih (Nat.lt_trans (Nat.lt_succ_self m) hk)
      rw [hprev]
      simp only [basis, hne, ↓reduceIte, zero_mul, add_zero]

private lemma evalPoly_basis_of_le {N k : ℕ} (hk : k ≤ N) (x : ℚ) :
    evalPoly N (basis k) x = x ^ k := by
  induction N with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [evalPoly, sumUpTo, basis, ↓reduceIte, pow_zero, mul_one]
  | succ m ih =>
      by_cases h : k = m + 1
      · subst h
        simp only [evalPoly, sumUpTo]
        have hprev : sumUpTo m (fun n => basis (m + 1) n * x ^ n) = 0 :=
          evalPoly_basis_of_gt (Nat.lt_succ_self m) x
        rw [hprev]
        simp only [basis, ↓reduceIte, one_mul, zero_add]
      · have hle : k ≤ m := by omega
        simp only [evalPoly, sumUpTo]
        have hprev : sumUpTo m (fun n => basis k n * x ^ n) = x ^ k := ih hle
        rw [hprev]
        have hne : m + 1 ≠ k := fun heq => h heq.symm
        simp only [basis, hne, ↓reduceIte, zero_mul, add_zero]

private lemma part1_w :
    ∀ u m v : ℚ, u ≠ 0 → m ≠ 0 →
      wGen u v = wGen u m * wGen m v ∧
      ∀ n : ℕ, (wGen u v) ^ n = (wGen u m) ^ n * (wGen m v) ^ n := by
  intro u m v _ hm
  have h1 : wGen u v = wGen u m * wGen m v := by
    unfold wGen
    have hinv : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
    calc u⁻¹ * v = u⁻¹ * (m * m⁻¹) * v := by rw [hinv, mul_one]
      _ = (u⁻¹ * m) * (m⁻¹ * v) := by ring
  refine ⟨h1, ?_⟩
  intro n
  rw [h1, mul_pow]

private lemma part1_t :
    ∀ u m v : ℚ,
      tGen u v = tGen u m + tGen m v ∧
      ∀ n : ℕ, (tGen u v) ^ n =
        sumUpTo n (fun i => (binom n i : ℚ) * (tGen u m) ^ i * (tGen m v) ^ (n - i)) := by
  intro u m v
  have h1 : tGen u v = tGen u m + tGen m v := by
    unfold tGen
    ring
  refine ⟨h1, ?_⟩
  intro n
  rw [h1, ← binom_theorem]

private lemma part2_w :
    ∀ u m₁ m₂ v : ℚ, u ≠ 0 → m₁ ≠ 0 → m₂ ≠ 0 →
      wGen u m₁ * (wGen m₁ m₂ * wGen m₂ v) = wGen u v ∧
      (wGen u m₁ * wGen m₁ m₂) * wGen m₂ v = wGen u v ∧
      wGen u u = 1 := by
  intro u m₁ m₂ v hu hm₁ hm₂
  have h12 : wGen m₁ v = wGen m₁ m₂ * wGen m₂ v := (part1_w m₁ m₂ v hm₁ hm₂).1
  have h01 : wGen u v = wGen u m₁ * wGen m₁ v := (part1_w u m₁ v hu hm₁).1
  have hL : wGen u m₁ * (wGen m₁ m₂ * wGen m₂ v) = wGen u v := by
    rw [← h12, ← h01]
  have hR : (wGen u m₁ * wGen m₁ m₂) * wGen m₂ v = wGen u v := by
    rw [mul_assoc, hL]
  have hε : wGen u u = 1 := by
    unfold wGen
    exact inv_mul_cancel₀ hu
  exact ⟨hL, hR, hε⟩

private lemma part2_t :
    ∀ u m₁ m₂ v : ℚ,
      tGen u m₁ + (tGen m₁ m₂ + tGen m₂ v) = tGen u v ∧
      (tGen u m₁ + tGen m₁ m₂) + tGen m₂ v = tGen u v ∧
      tGen u u = 0 := by
  intro u m₁ m₂ v
  unfold tGen
  refine ⟨by ring, by ring, by ring⟩

private lemma part3_mul :
    ∀ (N : ℕ) (c : ℕ → ℚ) (k ℓ : ℚ),
      convMul N (fun f => evalPoly N f k) (fun f => evalPoly N f ℓ) c = evalPoly N c (k * ℓ) := by
  intro N c k ℓ
  change sumUpTo N (fun n => c n * evalPoly N (basis n) k * evalPoly N (basis n) ℓ) =
    sumUpTo N (fun n => c n * (k * ℓ) ^ n)
  apply sumUpTo_congr
  intro n hn
  rw [evalPoly_basis_of_le hn k, evalPoly_basis_of_le hn ℓ, mul_pow]
  ring

private lemma part3_add :
    ∀ (N : ℕ) (c : ℕ → ℚ) (k ℓ : ℚ),
      convAdd N (fun f => evalPoly N f k) (fun f => evalPoly N f ℓ) c = evalPoly N c (k + ℓ) := by
  intro N c k ℓ
  change sumUpTo N (fun n => c n * sumUpTo n (fun i =>
      (binom n i : ℚ) * evalPoly N (basis i) k * evalPoly N (basis (n - i)) ℓ)) =
    sumUpTo N (fun n => c n * (k + ℓ) ^ n)
  apply sumUpTo_congr
  intro n hn
  have hinner : sumUpTo n (fun i =>
      (binom n i : ℚ) * evalPoly N (basis i) k * evalPoly N (basis (n - i)) ℓ) =
      (k + ℓ) ^ n := by
    rw [← binom_theorem n k ℓ]
    apply sumUpTo_congr
    intro i hi
    rw [evalPoly_basis_of_le (Nat.le_trans hi hn) k,
        evalPoly_basis_of_le (Nat.le_trans (Nat.sub_le n i) hn) ℓ]
  rw [hinner]

private lemma part3_sep :
    convMul 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1) = 6 ∧
    convAdd 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1) = 5 ∧
    convMul 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1) ≠
    convAdd 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1) := by
  have hm : convMul 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1) = 6 := by
    rw [part3_mul, evalPoly_basis_of_le (Nat.le_refl 1)]
    ring
  have ha : convAdd 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1) = 5 := by
    rw [part3_add, evalPoly_basis_of_le (Nat.le_refl 1)]
    ring
  refine ⟨hm, ha, ?_⟩
  rw [hm, ha]
  decide

private lemma not_dvd_one_of_two_le {p : ℕ} (hp : 2 ≤ p) : ¬ ((p : ℤ) ∣ (1 : ℤ)) := by
  rintro ⟨k, hk⟩
  have h1 : (p : ℤ).natAbs * k.natAbs = 1 := by
    have := congrArg Int.natAbs hk
    rw [Int.natAbs_mul] at this
    exact this.symm
  have hpabs : (p : ℤ).natAbs = p := Int.natAbs_natCast p
  rw [hpabs] at h1
  have hle : p ≤ 1 := by
    cases hk0 : k.natAbs with
    | zero => rw [hk0, mul_zero] at h1; omega
    | succ m =>
        rw [hk0] at h1
        have : p * 1 ≤ p * (m + 1) := Nat.mul_le_mul_left p (Nat.succ_pos m)
        omega
  omega

private lemma part4 :
    ∀ p : ℕ, IsEuclidPrime p →
      IsPLocalUnit p 1 ∧
      (∀ x y : ℚ, IsPLocalUnit p x → IsPLocalUnit p y → IsPLocalUnit p (x * y)) ∧
      (∀ x : ℚ, IsPLocalUnit p x → IsPLocalUnit p x⁻¹) ∧
      (∀ (N : ℕ) (c : ℕ → ℚ),
        (∀ x : ℚ, IsPLocalUnit p x → IsPLocal p (evalPoly N c x)) →
        ∀ x y : ℚ, IsPLocalUnit p x → IsPLocalUnit p y →
          IsPLocal p (evalPoly N c (x * y))) := by
  intro p ⟨hp2, hpPrime⟩
  have hmul : ∀ x y : ℚ, IsPLocalUnit p x → IsPLocalUnit p y → IsPLocalUnit p (x * y) := by
    rintro x y ⟨a₁, b₁, ha₁, hb₁, hpa₁, hpb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hpa₂, hpb₂, rfl⟩
    refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero ha₁ ha₂, Nat.mul_ne_zero hb₁ hb₂, ?_, ?_, ?_⟩
    · intro hdvd
      rcases hpPrime a₁ a₂ hdvd with h | h
      · exact hpa₁ h
      · exact hpa₂ h
    · intro hdvd
      rw [Nat.cast_mul] at hdvd
      rcases hpPrime (b₁ : ℤ) (b₂ : ℤ) hdvd with h | h
      · exact hpb₁ h
      · exact hpb₂ h
    · push_cast
      rw [div_mul_div_comm]
  refine ⟨?_, hmul, ?_, ?_⟩
  · refine ⟨1, 1, by decide, by decide, not_dvd_one_of_two_le hp2, not_dvd_one_of_two_le hp2, ?_⟩
    simp
  · rintro x ⟨a, b, ha, hb, hpa, hpb, rfl⟩
    by_cases hpos : 0 ≤ a
    · have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hpos
      have habs_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
      refine ⟨(b : ℤ), a.natAbs, Int.ofNat_ne_zero.mpr hb, habs_ne, hpb, ?_, ?_⟩
      · rw [ha_eq]; exact hpa
      · have haq : (a : ℚ) = (a.natAbs : ℚ) := by
          rw [← ha_eq]; simp
        rw [inv_div, haq]
        simp
    · have hneg : a < 0 := Int.not_le.mp hpos
      have ha_eq : -((a.natAbs : ℤ)) = a := by rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)]; ring
      have habs_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
      refine ⟨-(b : ℤ), a.natAbs, Int.neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr hb), habs_ne, ?_, ?_, ?_⟩
      · intro hdvd
        rcases hdvd with ⟨k, hk⟩
        apply hpb
        refine ⟨-k, ?_⟩
        have h1 : (b : ℤ) = -(-(b : ℤ)) := by ring
        rw [h1, hk]
        ring
      · intro hdvd
        rcases hdvd with ⟨k, hk⟩
        apply hpa
        refine ⟨-k, ?_⟩
        rw [← ha_eq, hk]
        ring
      · have haq : (a : ℚ) = -(a.natAbs : ℚ) := by
          rw [← ha_eq]; simp
        rw [inv_div, haq]
        simp only [Int.cast_neg, Int.cast_natCast, div_neg, neg_div]
  · intro N c hloc x y hx hy
    exact hloc (x * y) (hmul x y hx hy)

end OMA.S_mo_489771

theorem OMA.solution : type_of% @OMA.S_mo_489771.main :=
  ⟨OMA.S_mo_489771.part1_w,
   OMA.S_mo_489771.part1_t,
   OMA.S_mo_489771.part2_w,
   OMA.S_mo_489771.part2_t,
   OMA.S_mo_489771.part3_mul,
   OMA.S_mo_489771.part3_add,
   OMA.S_mo_489771.part3_sep,
   OMA.S_mo_489771.part4⟩
