import OMAStatements.S_oeis_a359264

open OMA.S_oeis_a359264 Finset PowerSeries

private def ok (n : ℕ) := n != 3 * 2 ^ Nat.log 2 (n / 3)

private lemma ok_iff (n : ℕ) : ok n = true ↔ allowed n := by
  simp [ok, allowed]
  constructor
  · rintro h k rfl
    simp [Nat.log_pow] at h
  · exact fun h => h _

private def g (n : ℕ) : ℤ := if ok n then 1 else 0
private def f (n : ℕ) : ℤ := if ok n then 0 else 1
private abbrev S := PowerSeries ℤ
private def U : S := PowerSeries.mk fun _ => 1
private def F : S := PowerSeries.mk f
private def G : S := PowerSeries.mk g

private lemma coeff_product (A B : S) (n : ℕ) :
    coeff n (A * B) = ∑ i ∈ range (n + 1), coeff i A * coeff (n - i) B := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j B) n

private def count (n : ℕ) : ℤ :=
  ∑ x ∈ range (n + 1), ∑ y ∈ range (n - x + 1), g x * g y * g (n - x - y)

private lemma coeff_cube (n : ℕ) : coeff n (G ^ 3) = count n := by
  rw [show G ^ 3 = G * (G * G) by ring, coeff_product]
  simp [coeff_product, G, count, mul_sum, mul_assoc]

-- Each ordered pair of indices determines the third summand uniquely.
private lemma count_eq (n : ℕ) : count n = c n := by
  classical
  let s := (range (n + 1)).sigma fun x => range (n - x + 1)
  have h : count n = ∑ p ∈ s, if
      allowed p.1 ∧ allowed p.2 ∧ allowed (n - p.1 - p.2) then (1 : ℤ) else 0 := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp only [g, ok_iff]
    split_ifs <;> simp_all
  rw [h, sum_boole]
  congr 1
  apply card_bij (fun p _ => (p.1, p.2, n - p.1 - p.2))
  · intro p hp
    simp [s] at hp
    simp [hp]
    omega
  · rintro ⟨x, y⟩ _ ⟨u, v⟩ _ h
    simp at h ⊢
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨x, y, z⟩ ht
    simp at ht
    refine ⟨⟨x, y⟩, ?_, ?_⟩ <;> simp [s] <;> grind

private lemma coeff_difference (A : S) (n : ℕ) :
    coeff (n + 1) ((1 - X) * A) = coeff (n + 1) A - coeff n A := by
  rw [sub_mul, map_sub, one_mul]
  simp

private lemma geometric : (1 - X) * U = 1 := by
  ext n
  cases n <;> simp [sub_mul, U, constantCoeff_mk, coeff_one]

private lemma good : G = U - F := by
  ext n
  simp [G, U, F, g, f]
  split <;> decide

private def excludedCount (n : ℕ) : ℤ := ∑ i ∈ range (n + 1), f i

private lemma bounds (n : ℕ) : 0 ≤ f n ∧ f n ≤ 1 := by unfold f; split <;> decide

private lemma pairBounds (n : ℕ) : 0 ≤ coeff n (F ^ 2) ∧ coeff n (F ^ 2) ≤ excludedCount n := by
  rw [pow_two, coeff_product]
  simp only [F, coeff_mk]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (bounds _).1 (bounds _).1,
    sum_le_sum fun i _ => mul_le_of_le_one_right (bounds _).1 (bounds _).2⟩

private lemma tripleBounds (n : ℕ) : 0 ≤ coeff n (F ^ 3) ∧ coeff n (F ^ 3) ≤ excludedCount n ^ 2 := by
  have hm : Monotone excludedCount := fun i j hij =>
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun k _ _ => (bounds k).1)
  rw [show F ^ 3 = F * F ^ 2 by ring, coeff_product]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (bounds _).1 (pairBounds _).1, ?_⟩
  rw [sq (excludedCount n), excludedCount, sum_mul]
  simp only [F, coeff_mk]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((pairBounds _).2.trans (hm (Nat.sub_le _ _))) (bounds _).1

-- Multiplication by 1 - X takes the first difference of the triple counts.
-- Expand the cube and bound the contribution of the excluded indices.
private lemma differenceBound (n : ℕ) :
    (n : ℤ) + 2 - 3 * excludedCount (n + 1) - excludedCount (n + 1) ^ 2 ≤ a n := by
  have h : (1 - X) * G ^ 3 = U ^ 2 - 3 * (U * F) + 3 * F ^ 2 - (1 - X) * F ^ 3 := by
    rw [good]
    linear_combination (U ^ 2 - 3 * (U * F) + 3 * F ^ 2) * geometric
  have hc := congrArg (coeff (n + 1)) h
  have hs (A : S) : coeff (n + 1) (3 * A) = 3 * coeff (n + 1) A := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul (coeff (n + 1)) 3 A
  have hu (m : ℕ) : coeff m (U ^ 2) = (m : ℤ) + 1 := by simp [pow_two, coeff_product, U]
  have hf (m : ℕ) : coeff m (U * F) = excludedCount m := by
    rw [mul_comm, coeff_product]
    simp [U, F, excludedCount]
  simp only [coeff_difference, coeff_cube, count_eq, map_sub, map_add, hs, hu, hf,
    Nat.cast_add, Nat.cast_one] at hc
  unfold a
  linarith [(pairBounds (n + 1)).1, (tripleBounds (n + 1)).2, (tripleBounds n).1]

-- Every excluded index up to n is the image of an exponent at most log₂ (n / 3).
private lemma excludedBound (n : ℕ) : excludedCount n ≤ (Nat.log 2 (n / 3) : ℤ) + 1 := by
  classical
  let s := (range (n + 1)).filter fun i => ¬ allowed i
  have h : excludedCount n = (#s : ℤ) := by
    unfold excludedCount s
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    cases e : ok i <;> simp [f, ← ok_iff, e]
  let t := range (Nat.log 2 (n / 3) + 1)
  have hs : s ⊆ t.image (fun j => 3 * 2 ^ j) := by
    intro i hi
    obtain ⟨hi, j, rfl⟩ : i ≤ n ∧ ∃ j, i = 3 * 2 ^ j := by simpa [s, allowed] using hi
    refine mem_image.mpr ⟨j, ?_, rfl⟩
    exact mem_range_succ_iff.mpr (Nat.le_log_of_pow_le (by decide) (by omega))
  have hc := (card_le_card hs).trans card_image_le
  rw [h]
  simpa [t] using (Int.ofNat_le.mpr hc)

private lemma exponentialBound (k : ℕ) (hk : 4 ≤ k) :
    3 * ((k : ℤ) + 1) + ((k : ℤ) + 1) ^ 2 ≤ 3 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2 : ℤ)]
    push_cast
    have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith [sq_nonneg ((k : ℤ) - 2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private lemma smallCheck : ∀ n : Fin 47, count (n.val + 1) > count n.val := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a359264.main := by
  intro n
  by_cases h : 48 ≤ n + 1
  · let k := Nat.log 2 ((n + 1) / 3)
    have hk : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    have hp : 3 * 2 ^ k ≤ n + 1 := by
      have h := Nat.pow_log_le_self 2 (show (n + 1) / 3 ≠ 0 by omega)
      change 2 ^ k ≤ _ at h
      omega
    have hp' : (3 : ℤ) * 2 ^ k ≤ (n : ℤ) + 1 := by exact_mod_cast hp
    have he : excludedCount (n + 1) ≤ (k : ℤ) + 1 := excludedBound _
    have hn : 0 ≤ excludedCount (n + 1) := sum_nonneg fun i _ => (bounds i).1
    linarith [differenceBound n, exponentialBound k hk, pow_le_pow_left₀ hn he 2]
  · have hs := smallCheck ⟨n, by omega⟩
    change count (n + 1) > count n at hs
    rw [count_eq, count_eq] at hs
    exact sub_pos.mpr hs
