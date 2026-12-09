import OMAStatements.S_mo_271482

open Filter Finset Function MeasureTheory Set
open scoped NNReal ENNReal Topology

private def radix (n : ℕ) : ℕ := 2 ^ (2 * n + 2)

private noncomputable def place (offset n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n * (n + offset))

private abbrev Digits := (n : ℕ) → Fin (radix n)
private abbrev Bits := ℕ → Bool
private abbrev Code := Digits × Bits

private lemma radix_pos (n : ℕ) : 0 < radix n := by
  unfold radix
  positivity

private lemma place_pos (offset n : ℕ) : 0 < place offset n := by
  unfold place
  positivity

private lemma place_le_one (offset n : ℕ) : place offset n ≤ 1 := by
  unfold place
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma place_antitone (offset : ℕ) : Antitone (place offset) := by
  intro m n h
  unfold place
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.mul_le_mul h (Nat.add_le_add_right h _))

private lemma place_summable (offset : ℕ) : Summable (place offset) := by
  refine Summable.of_nonneg_of_le (fun n ↦ (place_pos offset n).le) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  unfold place
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  cases n with
  | zero => simp
  | succ n =>
    exact le_mul_of_one_le_right' (by omega)

private lemma place_step (offset n : ℕ) :
    place offset n = (2 : ℝ) ^ (2 * n + offset + 1) * place offset (n + 1) := by
  have he : (n + 1) * (n + 1 + offset) = n * (n + offset) + (2 * n + offset + 1) := by ring
  simp only [place, he, pow_add, one_div, inv_pow]
  have hn : (2 : ℝ) ^ (2 * n + offset + 1) ≠ 0 := by positivity
  field_simp

private lemma place_y_step (n : ℕ) : place 1 n = (radix n : ℝ) * place 1 (n + 1) := by
  simpa only [radix, Nat.cast_pow, Nat.cast_ofNat, Nat.add_assoc] using place_step 1 n

private lemma place_x_step (n : ℕ) : place 3 n = (4 * (radix n : ℝ)) * place 3 (n + 1) := by
  rw [place_step 3 n, show 2 * n + 3 + 1 = 2 + (2 * n + 2) by omega, pow_add]
  norm_num [radix]

private def horizontalDigit (p : Code) (n : ℕ) : ℕ :=
  2 * ((p.1 n).val + radix n * (p.2 n).toNat)

private noncomputable def weighted (offset : ℕ) (d : ℕ → ℕ) (n : ℕ) : ℝ :=
  (d n : ℝ) * place offset (n + 1)

private noncomputable def horizontal (p : Code) : ℝ :=
  ∑' n, weighted 3 (horizontalDigit p) n

private noncomputable def vertical (a : Digits) : ℝ :=
  ∑' n, weighted 1 (fun i ↦ (a i).val) n

private lemma y_term_le (a : Digits) (n : ℕ) :
    weighted 1 (fun i ↦ (a i).val) n ≤ place 1 n - place 1 (n + 1) := by
  have h : ((a n).val : ℝ) + 1 ≤ radix n := by exact_mod_cast (a n).isLt
  rw [place_y_step n, weighted, ← sub_one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (place_pos _ _).le

private lemma x_term_le (p : Code) (n : ℕ) :
    weighted 3 (horizontalDigit p) n ≤ place 3 n - place 3 (n + 1) := by
  have hbit : (p.2 n).toNat ≤ 1 := by cases p.2 n <;> decide
  have hd := (p.1 n).isLt
  have h : horizontalDigit p n + 1 ≤ 4 * radix n := by
    have hh : radix n * (p.2 n).toNat ≤ radix n * 1 :=
      Nat.mul_le_mul_left _ hbit
    unfold horizontalDigit
    omega
  have h' : (horizontalDigit p n : ℝ) + 1 ≤ 4 * (radix n : ℝ) := by exact_mod_cast h
  rw [place_x_step n, weighted, ← sub_one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (place_pos _ _).le

private lemma weighted_nonneg (offset : ℕ) (d : ℕ → ℕ) (n : ℕ) :
    0 ≤ weighted offset d n := mul_nonneg (Nat.cast_nonneg _) (place_pos _ _).le

private lemma weighted_summable {offset : ℕ} {d : ℕ → ℕ}
    (hd : ∀ n, weighted offset d n ≤ place offset n - place offset (n + 1)) :
    Summable (weighted offset d) :=
  Summable.of_nonneg_of_le (weighted_nonneg _ _) (fun n ↦
    (hd n).trans (sub_le_self _ (place_pos _ _).le)) (place_summable offset)

private lemma tail_bound {offset : ℕ} {d : ℕ → ℕ}
    (hd : ∀ n, weighted offset d n ≤ place offset n - place offset (n + 1)) (n : ℕ) :
    (∑' i : ℕ, weighted offset d (i + n)) ∈ Icc 0 (place offset n) := by
  refine ⟨tsum_nonneg (fun i ↦ weighted_nonneg _ _ _), ?_⟩
  have hs : Summable (fun i : ℕ ↦ weighted offset d (i + n)) :=
    (weighted_summable hd).comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun k ↦ ?_
  calc
    _ ≤ ∑ i ∈ range k, (place offset (i + n) - place offset (i + n + 1)) :=
      sum_le_sum fun i _ ↦ hd (i + n)
    _ = place offset n - place offset (k + n) := by
      simpa only [Nat.add_right_comm, zero_add] using
        sum_range_sub' (fun i ↦ place offset (i + n)) k
    _ ≤ place offset n := sub_le_self _ (place_pos _ _).le

private lemma prefix_eq {offset n : ℕ} {a b : ℕ → ℕ} (h : ∀ i < n, a i = b i) :
    (∑ i ∈ range n, weighted offset a i) = ∑ i ∈ range n, weighted offset b i := by
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [weighted, h i (Finset.mem_range.mp hi)]

private lemma horizontalDigit_eq {a b : Code} {n : ℕ}
    (h : horizontalDigit a n = horizontalDigit b n) : a.1 n = b.1 n ∧ a.2 n = b.2 n := by
  have ha := (a.1 n).isLt
  have hb := (b.1 n).isLt
  unfold horizontalDigit at h
  cases hA : a.2 n <;> cases hB : b.2 n <;> simp [hA, hB] at h ⊢
  all_goals first | exact Fin.ext h | omega

private lemma first_difference {a b : Code} (hab : a ≠ b) :
    ∃ n, place 3 (n + 1) ≤ dist (horizontal a) (horizontal b) ∧
      dist (vertical a.1) (vertical b.1) ≤ place 1 n := by
  classical
  have hex : ∃ n, horizontalDigit a n ≠ horizontalDigit b n := by
    by_contra h
    push Not at h
    apply hab
    exact Prod.ext (funext fun n ↦ (horizontalDigit_eq (h n)).1)
      (funext fun n ↦ (horizontalDigit_eq (h n)).2)
  let n := Nat.find hex
  have hdiff : horizontalDigit a n ≠ horizontalDigit b n := Nat.find_spec hex
  have hprev : ∀ i < n, horizontalDigit a i = horizontalDigit b i :=
    fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  have hyPrev : ∀ i < n, (a.1 i).val = (b.1 i).val :=
    fun i hi ↦ congrArg Fin.val (horizontalDigit_eq (hprev i hi)).1
  have hyA := tail_bound (y_term_le a.1) n
  have hyB := tail_bound (y_term_le b.1) n
  have hxA := tail_bound (x_term_le a) (n + 1)
  have hxB := tail_bound (x_term_le b) (n + 1)
  refine ⟨n, ?_, ?_⟩
  · simp only [horizontal, ← (weighted_summable (x_term_le a)).sum_add_tsum_nat_add (n + 1),
      ← (weighted_summable (x_term_le b)).sum_add_tsum_nat_add (n + 1)]
    rw [sum_range_succ, sum_range_succ, prefix_eq hprev, Real.dist_eq]
    simp only [weighted] at hxA hxB ⊢
    have hgap : horizontalDigit a n + 2 ≤ horizontalDigit b n ∨
        horizontalDigit b n + 2 ≤ horizontalDigit a n := by
      unfold horizontalDigit at *
      omega
    rcases hgap with h | h
    · apply le_trans _ (neg_le_abs _)
      have h' : (horizontalDigit a n : ℝ) + 2 ≤ horizontalDigit b n := by exact_mod_cast h
      have hp := mul_le_mul_of_nonneg_right h' (place_pos 3 (n + 1)).le
      linarith [hxA.2, hxB.1]
    · apply le_trans _ (le_abs_self _)
      have h' : (horizontalDigit b n : ℝ) + 2 ≤ horizontalDigit a n := by exact_mod_cast h
      have hp := mul_le_mul_of_nonneg_right h' (place_pos 3 (n + 1)).le
      linarith [hxA.1, hxB.2]
  · simp only [vertical, ← (weighted_summable (y_term_le a.1)).sum_add_tsum_nat_add n,
      ← (weighted_summable (y_term_le b.1)).sum_add_tsum_nat_add n]
    rw [prefix_eq hyPrev, Real.dist_eq, abs_le]
    exact ⟨by linarith [hyA.1, hyB.2], by linarith [hyA.2, hyB.1]⟩

private lemma horizontal_injective : Injective horizontal := by
  intro a b h
  by_contra hab
  obtain ⟨n, hn, _⟩ := first_difference hab
  rw [h, dist_self] at hn
  exact (place_pos _ _).not_ge hn

private lemma vertical_mem (a : Digits) : vertical a ∈ Set.Icc 0 1 := by
  simpa [place, vertical] using tail_bound (y_term_le a) 0

private lemma vertical_covers : Set.Ico (0 : ℝ) 1 ⊆ Set.range vertical := by
  intro y hy
  let digitPrefix (n : ℕ) : ℤ := ⌊y / place 1 n⌋
  let digit (n : ℕ) : ℤ := digitPrefix (n + 1) - (radix n : ℤ) * digitPrefix n
  have hfloor (n : ℕ) : (digitPrefix n : ℝ) * place 1 n ≤ y :=
    (le_div_iff₀ (place_pos _ _)).mp (Int.floor_le _)
  have hceil (n : ℕ) : y < ((digitPrefix n : ℝ) + 1) * place 1 n :=
    (div_lt_iff₀ (place_pos _ _)).mp (Int.lt_floor_add_one _)
  have hzero : digitPrefix 0 = 0 := by
    have h₀ := hfloor 0
    have h₁ := hceil 0
    simp only [place, zero_mul, pow_zero, mul_one] at h₀ h₁
    have hLower : (-1 : ℝ) < (digitPrefix 0 : ℝ) := by linarith [hy.1]
    have hUpper : (digitPrefix 0 : ℝ) < 1 := h₀.trans_lt hy.2
    have hLower' : (-1 : ℤ) < digitPrefix 0 := by exact_mod_cast hLower
    have hUpper' : digitPrefix 0 < 1 := by exact_mod_cast hUpper
    omega
  have hterm (n : ℕ) : (digit n : ℝ) * place 1 (n + 1) =
      (digitPrefix (n + 1) : ℝ) * place 1 (n + 1) - (digitPrefix n : ℝ) * place 1 n := by
    unfold digit
    push_cast
    rw [place_y_step n]
    ring
  have hDigit (n : ℕ) : 0 ≤ digit n ∧ digit n < radix n := by
    have h₁ : ((-1 : ℤ) : ℝ) * place 1 (n + 1) < (digit n : ℝ) * place 1 (n + 1) := by
      push_cast
      rw [hterm]
      linarith [hfloor n, hceil (n + 1)]
    have h₂ : (digit n : ℝ) * place 1 (n + 1) <
        (radix n : ℝ) * place 1 (n + 1) := by
      rw [hterm, ← place_y_step n]
      linarith [hfloor (n + 1), hceil n]
    have hl : (-1 : ℤ) < digit n := by
      exact_mod_cast (lt_of_mul_lt_mul_right h₁ (place_pos _ _).le)
    have hu : digit n < (radix n : ℤ) := by
      exact_mod_cast (lt_of_mul_lt_mul_right h₂ (place_pos _ _).le)
    exact ⟨by omega, hu⟩
  let a : Digits := fun n ↦ ⟨(digit n).toNat, by
    have h := (hDigit n).2
    rw [← Int.toNat_of_nonneg (hDigit n).1] at h
    exact_mod_cast h⟩
  refine ⟨a, ?_⟩
  have hPartial (n : ℕ) :
      (∑ i ∈ range n, weighted 1 (fun i ↦ (a i).val) i) = (digitPrefix n : ℝ) * place 1 n := by
    have hw (i : ℕ) : weighted 1 (fun i ↦ (a i).val) i =
        (digitPrefix (i + 1) : ℝ) * place 1 (i + 1) - (digitPrefix i : ℝ) * place 1 i := by
      unfold weighted
      have hCast : ((a i).val : ℝ) = (digit i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hDigit i).1
      rw [hCast, hterm]
    simp_rw [hw]
    rw [sum_range_sub (fun i ↦ (digitPrefix i : ℝ) * place 1 i), hzero]
    simp
  have hLimit : Tendsto (fun n ↦ (digitPrefix n : ℝ) * place 1 n) atTop (𝓝 y) := by
    have hLower : Tendsto (fun n ↦ y - place 1 n) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.sub (place_summable 1).tendsto_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLower tendsto_const_nhds
      (fun n ↦ ?_) hfloor
    linarith [hceil n]
  exact tendsto_nhds_unique (weighted_summable (y_term_le a)).hasSum.tendsto_sum_nat
    (hLimit.congr fun n ↦ (hPartial n).symm)

private lemma horizontal_slice_continuous (z : Bits) :
    Continuous (fun a : Digits ↦ horizontal (a, z)) := by
  apply continuous_tsum (u := place 3)
  · intro n
    have hc : Continuous (fun a : Digits ↦ a n) := continuous_apply n
    exact ((continuous_of_discreteTopology (f := fun k : Fin (radix n) ↦
      weighted 3 (fun _ ↦ 2 * (k.val + radix n * (z n).toNat)) n))).comp hc
  · exact place_summable 3
  · intro n a
    rw [Real.norm_of_nonneg (weighted_nonneg _ _ _)]
    exact (x_term_le (a, z) n).trans (sub_le_self _ (place_pos _ _).le)

private lemma vertical_continuous : Continuous vertical := by
  apply continuous_tsum (u := place 1)
  · intro n
    have hc : Continuous (fun a : Digits ↦ a n) := continuous_apply n
    exact ((continuous_of_discreteTopology (f := fun k : Fin (radix n) ↦
      weighted 1 (fun _ ↦ k.val) n))).comp hc
  · exact place_summable 1
  · intro n a
    rw [Real.norm_of_nonneg (weighted_nonneg _ _ _)]
    exact (y_term_le a n).trans (sub_le_self _ (place_pos _ _).le)

private lemma scale_comparison (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, place 1 n ≤ C * place 3 (n + 1) ^ r := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 / (1 - r))
  have hpr : 0 < place 3 (N + 1) ^ r := Real.rpow_pos_of_pos (place_pos _ _) _
  have hqr : place 3 (N + 1) ^ r ≤ 1 := Real.rpow_le_one (place_pos _ _).le
    (place_le_one _ _) hr.le
  refine ⟨(place 3 (N + 1) ^ r)⁻¹, by positivity, fun n ↦ ?_⟩
  have hInv : 1 ≤ (place 3 (N + 1) ^ r)⁻¹ := by
    rw [← one_div, le_div_iff₀ hpr, one_mul]
    exact hqr
  by_cases hn : n ≤ N
  · calc
      place 1 n ≤ 1 := place_le_one _ _
      _ = (place 3 (N + 1) ^ r)⁻¹ * place 3 (N + 1) ^ r := (inv_mul_cancel₀ hpr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (place_pos _ _).le (place_antitone 3 (Nat.add_le_add_right hn 1)) hr.le)
        (by positivity)
  · have hn' : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    have hb : 4 ≤ (n : ℝ) * (1 - r) := (div_le_iff₀ (by linarith : 0 < 1 - r)).mp
      (hN.trans hn')
    have hexp : r * (↑n + 4) * (↑n + 1) ≤ (↑n : ℝ) * (↑n + 1) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hPow : place 1 n ≤ place 3 (n + 1) ^ r := by
      simp only [place, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      push_cast
      apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      nlinarith
    exact hPow.trans (le_mul_of_one_le_left (Real.rpow_nonneg (place_pos _ _).le _) hInv)

private lemma vertical_holder (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : Code,
      dist (vertical a.1) (vertical b.1) ≤ C * dist (horizontal a) (horizontal b) ^ r := by
  obtain ⟨C, hC, hScale⟩ := scale_comparison r hr hr'
  refine ⟨C, hC, fun a b ↦ ?_⟩
  by_cases h : a = b
  · subst b
    rw [dist_self]
    exact mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)
  · obtain ⟨n, hX, hY⟩ := first_difference h
    refine hY.trans ((hScale n).trans (mul_le_mul_of_nonneg_left ?_ hC))
    exact Real.rpow_le_rpow (place_pos _ _).le hX hr.le

private def ValidBound (r C : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ a b : Code,
    dist (vertical a.1) (vertical b.1) ≤ C * dist (horizontal a) (horizontal b) ^ r

private abbrev Bounds := { p : ℝ × ℝ // ValidBound p.1 p.2 }

private instance : Nonempty Bounds := by
  obtain ⟨C, hC, h⟩ := vertical_holder (1 / 2) (by norm_num) (by norm_num)
  exact ⟨⟨(1 / 2, C), by norm_num [ValidBound, hC, h]⟩⟩

-- The infimum of all available Hölder power bounds gives a common modulus.
private noncomputable def modulus (t : ℝ) : ℝ :=
  ⨅ p : Bounds, p.val.2 * t ^ p.val.1

private lemma modulus_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ modulus t :=
  le_ciInf fun p : Bounds ↦ mul_nonneg p.property.2.2.1 (Real.rpow_nonneg ht _)

private lemma modulus_le {t : ℝ} (ht : 0 ≤ t) (p : Bounds) :
    modulus t ≤ p.val.2 * t ^ p.val.1 :=
  ciInf_le ⟨0, by
    rintro _ ⟨q, rfl⟩
    exact mul_nonneg q.property.2.2.1 (Real.rpow_nonneg ht _)⟩ p

private lemma modulus_zero : modulus 0 = 0 := by
  obtain ⟨p⟩ : Nonempty Bounds := inferInstance
  apply le_antisymm _ (modulus_nonneg 0 le_rfl)
  exact (modulus_le le_rfl p).trans_eq (by rw [Real.zero_rpow p.property.1.ne', mul_zero])

private lemma modulus_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    modulus s ≤ modulus t :=
  le_ciInf fun p : Bounds ↦ (modulus_le hs p).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hs hst p.property.1.le) p.property.2.2.1)

private lemma modulus_vertical (a b : Code) :
    dist (vertical a.1) (vertical b.1) ≤ modulus (dist (horizontal a) (horizontal b)) :=
  le_ciInf fun p : Bounds ↦ p.property.2.2.2 a b

private lemma modulus_scale {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    s / t * modulus t ≤ modulus s := by
  have hratio : 0 ≤ s / t := div_nonneg hs ht.le
  have hratio₁ : s / t ≤ 1 := (div_le_iff₀ ht).mpr (by simpa using hst)
  apply le_ciInf
  intro p
  have hpow : s / t ≤ (s / t) ^ p.val.1 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hratio hratio₁ p.property.1.le p.property.2.1.le
  calc
    s / t * modulus t ≤ s / t * (p.val.2 * t ^ p.val.1) :=
      mul_le_mul_of_nonneg_left (modulus_le ht.le p) hratio
    _ ≤ (s / t) ^ p.val.1 * (p.val.2 * t ^ p.val.1) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg p.property.2.2.1 (Real.rpow_nonneg ht.le _))
    _ = p.val.2 * ((s / t) ^ p.val.1 * t ^ p.val.1) := by ring
    _ = _ := by rw [← Real.mul_rpow hratio ht.le, div_mul_cancel₀ _ ht.ne']

private lemma modulus_subadd {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    modulus (s + t) ≤ modulus s + modulus t := by
  by_cases h : 0 < s + t
  · calc
      modulus (s + t) = s / (s + t) * modulus (s + t) + t / (s + t) * modulus (s + t) := by
        rw [← add_mul, ← add_div, div_self h.ne', one_mul]
      _ ≤ _ := add_le_add (modulus_scale hs (by linarith) h) (modulus_scale ht (by linarith) h)
  · have h₁ : s = 0 := by linarith
    have h₂ : t = 0 := by linarith
    simp [h₁, h₂, modulus_zero]

private instance : Nonempty Code :=
  ⟨(fun n ↦ ⟨0, radix_pos n⟩, fun _ ↦ false)⟩

private noncomputable def extension (x : ℝ) : ℝ :=
  ⨅ a : Code, vertical a.1 + modulus (dist x (horizontal a))

private lemma extension_le (x : ℝ) (a : Code) :
    extension x ≤ vertical a.1 + modulus (dist x (horizontal a)) :=
  ciInf_le ⟨0, by
    rintro _ ⟨b, rfl⟩
    exact add_nonneg (vertical_mem b.1).1 (modulus_nonneg _ dist_nonneg)⟩ a

private lemma extension_at_code (a : Code) : extension (horizontal a) = vertical a.1 := by
  apply le_antisymm
  · simpa [modulus_zero] using extension_le (horizontal a) a
  · apply le_ciInf
    intro b
    have h := modulus_vertical a b
    rw [Real.dist_eq] at h
    linarith [le_abs_self (vertical a.1 - vertical b.1)]

private lemma extension_difference_le (x y : ℝ) :
    extension x - extension y ≤ modulus (dist x y) := by
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply le_ciInf
  intro a
  have hTri := dist_triangle x y (horizontal a)
  have hMono := (modulus_mono dist_nonneg hTri).trans (modulus_subadd dist_nonneg dist_nonneg)
  linarith [extension_le x a]

private lemma extension_holder (r : ℝ≥0) (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ≥0, HolderWith C r extension := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hr₁ : (r : ℝ) < 1 := by exact_mod_cast hr'
  obtain ⟨C, hC, hb⟩ := vertical_holder r hr₀ hr₁
  refine ⟨Real.toNNReal C, fun x y ↦ ?_⟩
  change edist (extension x) (extension y) ≤ ENNReal.ofReal C * edist x y ^ (r : ℝ)
  have hdist : dist (extension x) (extension y) ≤ modulus (dist x y) := by
    rw [Real.dist_eq, abs_le]
    have hxy := extension_difference_le x y
    have hyx := extension_difference_le y x
    rw [dist_comm y x] at hyx
    exact ⟨by linarith, hxy⟩
  have hBound := modulus_le (t := dist x y) dist_nonneg (⟨(r, C), hr₀, hr₁, hC, hb⟩ : Bounds)
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hdist.trans hBound)

private noncomputable def boundedExtension (x : ℝ) : ℝ :=
  min (max (extension x) 0) 1

private lemma boundedExtension_at_code (a : Code) :
    boundedExtension (horizontal a) = vertical a.1 := by
  rw [boundedExtension, extension_at_code, max_eq_left (vertical_mem a.1).1,
    min_eq_left (vertical_mem a.1).2]

private lemma boundedExtension_holder (r : ℝ≥0) (hr : 0 < r) (hr' : r < 1) :
    ∃ C : ℝ≥0, HolderWith C r boundedExtension := by
  obtain ⟨C, h⟩ := extension_holder r hr hr'
  have hClamp : LipschitzWith 1 (fun x : ℝ ↦ min (max x 0) 1) :=
    (LipschitzWith.id.max_const 0).min_const 1
  refine ⟨C, fun x y ↦ ?_⟩
  have hDist : edist (boundedExtension x) (boundedExtension y) ≤ edist (extension x) (extension y) := by
    simpa only [boundedExtension, ENNReal.coe_one, one_mul] using
      hClamp (extension x) (extension y)
  exact hDist.trans (h x y)

private noncomputable def graphLayer (z : Bits) : Set (ℝ × ℝ) :=
  Set.range fun a : Digits ↦ (horizontal (a, z), vertical a)

private lemma graphLayer_measurable (z : Bits) : MeasurableSet (graphLayer z) :=
  (isCompact_range ((horizontal_slice_continuous z).prodMk vertical_continuous)).isClosed.measurableSet

private lemma graphLayer_disjoint : Pairwise (Disjoint on graphLayer) := by
  intro u v huv
  refine Set.disjoint_left.mpr ?_
  rintro p ⟨a, ha⟩ ⟨b, hb⟩
  have h : horizontal (a, u) = horizontal (b, v) := congrArg Prod.fst (ha.trans hb.symm)
  exact huv (congrArg Prod.snd (horizontal_injective h))

private lemma graphLayer_pos (z : Bits) : 0 < μH[1] (graphLayer z) := by
  have hProj : Set.Ico (0 : ℝ) 1 ⊆ Prod.snd '' graphLayer z := by
    intro y hy
    obtain ⟨a, rfl⟩ := vertical_covers hy
    exact ⟨(horizontal (a, z), vertical a), ⟨a, rfl⟩, rfl⟩
  have hLip : μH[1] (Prod.snd '' graphLayer z) ≤ μH[1] (graphLayer z) := by
    simpa only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] using
      (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).hausdorffMeasure_image_le
        (d := 1) (by norm_num) (graphLayer z)
  have hInterval : 0 < μH[1] (Set.Ico (0 : ℝ) 1) := by
    rw [hausdorffMeasure_real, Real.volume_Ico]
    norm_num
  exact hInterval.trans_le ((measure_mono hProj).trans hLip)

private lemma graphLayer_subset (z : Bits) :
    graphLayer z ⊆ Set.range fun x ↦ (x, boundedExtension x) := by
  rintro p ⟨a, rfl⟩
  exact ⟨horizontal (a, z), Prod.ext rfl (boundedExtension_at_code (a, z))⟩

private lemma bits_not_countable : ¬ Countable Bits := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat Bits
  obtain ⟨n, hn⟩ := hf (fun k ↦ !(f k k))
  have hc := congrFun hn n
  cases hBit : f n n <;> simp only [hBit, Bool.not_false, Bool.not_true] at hc <;> cases hc

theorem OMA.solution : type_of% @OMA.S_mo_271482.main := by
  refine ⟨boundedExtension, boundedExtension_holder, ?_⟩
  let μ := (μH[1] : Measure (ℝ × ℝ)).restrict (Set.range fun x ↦ (x, boundedExtension x))
  intro h
  let _ : SigmaFinite μ := h
  have hCount := Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := μ) graphLayer_measurable graphLayer_disjoint
  apply bits_not_countable
  apply Set.countable_univ_iff.mp
  refine hCount.mono fun z _ ↦ ?_
  change 0 < ((μH[1] : Measure (ℝ × ℝ)).restrict
    (Set.range fun x ↦ (x, boundedExtension x))) (graphLayer z)
  rw [Measure.restrict_apply (graphLayer_measurable z), inter_eq_left.mpr (graphLayer_subset z)]
  exact graphLayer_pos z
