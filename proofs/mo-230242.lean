import OMAStatements.S_mo_230242
import Mathlib

/-- Identify the convolution conditions with `mk w * mk wbar = 1` in `R⟦X⟧`; the inverse exists
and is unique, its coefficients are polynomial in the `w i` (strong induction on the recursion),
and products of inverse pairs are inverse pairs. -/
theorem OMA.solution : type_of% @OMA.S_mo_230242.main := by
  have conv : ∀ {R : Type} [CommRing R] (P Q : PowerSeries R) (k : ℕ),
      ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i P * PowerSeries.coeff (k - i) Q =
        PowerSeries.coeff k (P * Q) := by
    intro R _ P Q k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have convmk : ∀ {R : Type} [CommRing R] (u v : ℕ → R) (k : ℕ),
      ∑ i ∈ Finset.range (k + 1), u i * v (k - i) =
        PowerSeries.coeff k (PowerSeries.mk u * PowerSeries.mk v) := by
    intro R _ u v k
    rw [← conv]
    simp
  have hprod : ∀ {R : Type} [CommRing R] (u v : ℕ → R), u 0 = 1 → v 0 = 1 →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), u i * v (k - i) = 0) →
      PowerSeries.mk u * PowerSeries.mk v = 1 := by
    intro R _ u v hu hv hc
    ext k
    rw [← convmk, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hu, hv]
    · rw [if_neg (by omega)]
      exact hc k hk
  have hcoef : ∀ {R : Type} [CommRing R] (u v : ℕ → R),
      PowerSeries.mk u * PowerSeries.mk v = 1 →
      ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), u i * v (k - i) = 0 := by
    intro R _ u v h k hk
    rw [convmk, h, PowerSeries.coeff_one, if_neg (by omega)]
  have recEq : ∀ {R : Type} [CommRing R] (w wbar : ℕ → R), w 0 = 1 →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) →
      ∀ k, wbar (k + 1) = -∑ i ∈ Finset.range (k + 1), w (i + 1) * wbar (k - i) := by
    intro R _ w wbar hw0 hc k
    have h := hc (k + 1) (by omega)
    rw [Finset.sum_range_succ'] at h
    simp only [hw0, one_mul, Nat.sub_zero, Nat.add_sub_add_right] at h
    linear_combination h
  have clos : ∀ {R : Type} [CommRing R] (w wbar : ℕ → R), w 0 = 1 → wbar 0 = 1 →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) →
      ∀ k : ℕ, wbar k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i} := by
    intro R _ w wbar hw0 hwb0 hc k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => rw [hwb0]; exact Subring.one_mem _
      | succ k =>
        rw [recEq w wbar hw0 hc k]
        apply neg_mem
        apply Subring.sum_mem
        intro i hi
        rw [Finset.mem_range] at hi
        apply mul_mem
        · exact Subring.subset_closure ⟨i + 1, by omega, by omega, rfl⟩
        · exact Subring.closure_mono (by rintro x ⟨j, hj1, hj2, hx⟩; exact ⟨j, hj1, by omega, hx⟩)
            (ih (k - i) (by omega))
  have swap : ∀ {R : Type} [CommRing R] (w wbar : ℕ → R), w 0 = 1 → wbar 0 = 1 →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), wbar i * w (k - i) = 0) := by
    intro R _ w wbar hw0 hwb0 hc
    apply hcoef
    rw [mul_comm]
    exact hprod w wbar hw0 hwb0 hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ w hw0
    set W := PowerSeries.invOfUnit (PowerSeries.mk w) 1 with hW
    have hWm : PowerSeries.mk w * W = 1 :=
      PowerSeries.mul_invOfUnit _ _ (by simp [hw0])
    have hcW : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1),
        w i * (fun j => PowerSeries.coeff j W) (k - i) = 0 := by
      refine hcoef w (fun j => PowerSeries.coeff j W) ?_
      have hmk : PowerSeries.mk (fun j => PowerSeries.coeff j W) = W := by ext; simp
      rw [hmk]
      exact hWm
    have hW0 : PowerSeries.coeff 0 W = 1 := by
      have := congrArg (PowerSeries.coeff 0) hWm
      rw [← conv] at this
      simpa [hw0] using this
    refine ⟨fun j => PowerSeries.coeff j W, ⟨hW0, hcW⟩, ?_⟩
    rintro y ⟨hy0, hy⟩
    have hy' := hprod w y hw0 hy0 hy
    have : PowerSeries.mk y = W := by
      calc PowerSeries.mk y = PowerSeries.mk y * (PowerSeries.mk w * W) := by rw [hWm, mul_one]
        _ = (PowerSeries.mk w * PowerSeries.mk y) * W := by ring
        _ = W := by rw [hy', one_mul]
    funext j
    rw [← this, PowerSeries.coeff_mk]
  · intro R _ w wbar hw0 hwb0 hc
    have hc' := swap w wbar hw0 hwb0 hc
    refine ⟨clos w wbar hw0 hwb0 hc, clos wbar w hwb0 hw0 hc', ?_⟩
    intro n m hwn hwbm
    have AB : Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} ≤
        Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} := by
      rw [Subring.closure_le]
      rintro x ⟨i, hi1, hin, rfl⟩
      refine (Subring.closure_le.mpr ?_) (clos wbar w hwb0 hw0 hc' i)
      rintro y ⟨j, hj1, hji, rfl⟩
      by_cases hjm : j ≤ m
      · exact Subring.subset_closure ⟨j, hj1, hjm, rfl⟩
      · rw [hwbm j (by omega)]; exact Subring.zero_mem _
    have BA : Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} ≤
        Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} := by
      rw [Subring.closure_le]
      rintro x ⟨j, hj1, hjm, rfl⟩
      refine (Subring.closure_le.mpr ?_) (clos w wbar hw0 hwb0 hc j)
      rintro y ⟨i, hi1, hij, rfl⟩
      by_cases hin : i ≤ n
      · exact Subring.subset_closure ⟨i, hi1, hin, rfl⟩
      · rw [hwn i (by omega)]; exact Subring.zero_mem _
    refine ⟨le_antisymm AB BA, le_antisymm (Subring.closure_mono Set.subset_union_left) ?_⟩
    rw [Subring.closure_le]
    exact Set.union_subset Subring.subset_closure (fun x hx => BA (Subring.subset_closure hx))
  · intro R _ n m w wbar hw0 hwb0 hwn hc
    constructor
    · intro h j hj1 _
      exact h j (by omega)
    · intro h j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        by_cases hjn : j ≤ m + n
        · exact h j (by omega) hjn
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          rw [recEq w wbar hw0 hc k, Finset.sum_eq_zero, neg_zero]
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hin : i + 1 ≤ n
          · rw [ih (k - i) (by omega) (by omega), mul_zero]
          · rw [hwn (i + 1) (by omega), zero_mul]
  · intro R _ w₁ wb₁ w₂ wb₂ h10 hb10 h20 hb20 hc1 hc2
    refine ⟨by simp [h10, h20], by simp [hb10, hb20], fun k hk => ?_⟩
    have e1 : ∀ i, ∑ a ∈ Finset.range (i + 1), w₁ a * w₂ (i - a) =
        PowerSeries.coeff i (PowerSeries.mk w₁ * PowerSeries.mk w₂) := fun i => convmk _ _ i
    have e2 : ∀ j, ∑ b ∈ Finset.range (j + 1), wb₁ b * wb₂ (j - b) =
        PowerSeries.coeff j (PowerSeries.mk wb₁ * PowerSeries.mk wb₂) := fun j => convmk _ _ j
    simp only [e1, e2]
    rw [conv, mul_mul_mul_comm, hprod w₁ wb₁ h10 hb10 hc1, hprod w₂ wb₂ h20 hb20 hc2, one_mul,
      PowerSeries.coeff_one, if_neg (by omega)]
  · intro R _ x k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
    ring
