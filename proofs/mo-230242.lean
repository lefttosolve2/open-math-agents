import OMAStatements.S_mo_230242
import Mathlib

/-!
The duality relations say exactly that the power series with coefficients w and w̄ multiply
to 1. Existence comes from the inverse of a power series with unit constant term, uniqueness from
uniqueness of inverses, and the Whitney sum statement from multiplicativity. Isolating the i = 0
term of the relation expresses w̄ k through w 1, ..., w k and earlier w̄ j, which gives the
subring statements by strong induction (and symmetrically, since the relation is symmetric) and
the finite vanishing criterion. The line bundle case is a direct computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230242.main := by
  have hprod : ∀ {R : Type} [CommRing R] (w v : ℕ → R) (k : ℕ),
      PowerSeries.coeff k (PowerSeries.mk w * PowerSeries.mk v) =
        ∑ i ∈ Finset.range (k + 1), w i * v (k - i) := by
    intro R _ w v k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk, Nat.succ_eq_add_one]
  have H2 : ∀ {R : Type} [CommRing R] (w v : ℕ → R), w 0 = 1 → v 0 = 1 →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * v (k - i) = 0) →
      PowerSeries.mk w * PowerSeries.mk v = 1 := by
    intro R _ w v hw hv hrel
    ext k
    rw [hprod, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, hw, hv,
        mul_one, if_pos rfl]
    · rw [hrel k hk, if_neg (by omega)]
  have H3 : ∀ {R : Type} [CommRing R] (w v : ℕ → R),
      PowerSeries.mk w * PowerSeries.mk v = 1 →
      ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * v (k - i) = 0 := by
    intro R _ w v h k hk
    rw [← hprod, h, PowerSeries.coeff_one, if_neg (by omega)]
  have G : ∀ {R : Type} [CommRing R] (a b : ℕ → R), a 0 = 1 →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), a i * b (k - i) = 0) → b 0 = 1 →
      ∀ k : ℕ, b k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = a i} := by
    intro R _ a b ha hrel hb k
    refine Nat.strong_induction_on k ?_
    intro k ih
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hb]
      exact Subring.one_mem _
    · have h := hrel k hk
      rw [Finset.sum_range_succ', ha, one_mul, Nat.sub_zero] at h
      have hbk : b k = -∑ i ∈ Finset.range k, a (i + 1) * b (k - (i + 1)) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact h
      rw [hbk]
      refine Subring.neg_mem _ (Subring.sum_mem _ (fun i hi => Subring.mul_mem _ ?_ ?_))
      · have hi' := Finset.mem_range.mp hi
        exact Subring.subset_closure ⟨i + 1, by omega, by omega, rfl⟩
      · have hi' := Finset.mem_range.mp hi
        exact Subring.closure_mono (by rintro x ⟨j, h1, h2, h3⟩; exact ⟨j, h1, by omega, h3⟩)
          (ih (k - (i + 1)) (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ w hw
    have hc : PowerSeries.constantCoeff (PowerSeries.mk w) = ((1 : Rˣ) : R) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hw,
        Units.val_one]
    let v : ℕ → R := fun n => PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.mk w) 1)
    have hψ : PowerSeries.mk v = PowerSeries.invOfUnit (PowerSeries.mk w) 1 := by
      ext n
      rw [PowerSeries.coeff_mk]
    have hmul : PowerSeries.mk w * PowerSeries.mk v = 1 := by
      rw [hψ]
      exact PowerSeries.mul_invOfUnit _ _ hc
    have hv0 : v 0 = 1 := by
      have h := congrArg (PowerSeries.coeff 0) hmul
      rw [hprod, PowerSeries.coeff_one, if_pos rfl, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, Nat.sub_zero, hw, one_mul] at h
      exact h
    refine ⟨v, ⟨hv0, H3 w v hmul⟩, ?_⟩
    rintro y ⟨hy0, hy⟩
    have h2 := H2 w y hw hy0 hy
    have e : PowerSeries.mk y = PowerSeries.mk v := by
      calc PowerSeries.mk y = PowerSeries.mk y * (PowerSeries.mk w * PowerSeries.mk v) := by
            rw [hmul, mul_one]
        _ = (PowerSeries.mk w * PowerSeries.mk y) * PowerSeries.mk v := by ring
        _ = PowerSeries.mk v := by rw [h2, one_mul]
    funext n
    have h := congrArg (PowerSeries.coeff n) e
    rwa [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h
  · intro R _ w wbar hw hb hrel
    have hm : PowerSeries.mk w * PowerSeries.mk wbar = 1 := H2 w wbar hw hb hrel
    have hrel' := H3 wbar w (by rw [mul_comm]; exact hm)
    have hi := G w wbar hw hrel hb
    have hii := G wbar w hb hrel' hw
    refine ⟨hi, hii, ?_⟩
    intro n m hn hm'
    have Aw : ∀ k : ℕ, Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i} ≤
        Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} := by
      intro k
      rw [Subring.closure_le]
      rintro x ⟨i, h1, h2, rfl⟩
      by_cases hin : i ≤ n
      · exact Subring.subset_closure ⟨i, h1, hin, rfl⟩
      · rw [hn i (by omega)]
        exact Subring.zero_mem _
    have Ab : ∀ k : ℕ, Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ x = wbar j} ≤
        Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} := by
      intro k
      rw [Subring.closure_le]
      rintro x ⟨j, h1, h2, rfl⟩
      by_cases hjm : j ≤ m
      · exact Subring.subset_closure ⟨j, h1, hjm, rfl⟩
      · rw [hm' j (by omega)]
        exact Subring.zero_mem _
    have eq1 : Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
        Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} := by
      apply le_antisymm
      · rw [Subring.closure_le]
        rintro x ⟨i, _, _, rfl⟩
        exact Ab i (hii i)
      · rw [Subring.closure_le]
        rintro x ⟨j, _, _, rfl⟩
        exact Aw j (hi j)
    refine ⟨eq1, le_antisymm (Subring.closure_mono Set.subset_union_left) ?_⟩
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact Subring.subset_closure hx
    · rw [eq1]
      exact Subring.subset_closure hx
  · intro R _ n m w wbar hw hb hn hrel
    constructor
    · intro h j h1 _
      exact h j (by omega)
    · intro h j
      refine Nat.strong_induction_on j ?_
      intro j ih hj
      by_cases hjn : j ≤ m + n
      · exact h j (by omega) hjn
      · have hk := hrel j (by omega)
        rw [Finset.sum_range_succ', hw, one_mul, Nat.sub_zero] at hk
        have hs : ∑ i ∈ Finset.range j, w (i + 1) * wbar (j - (i + 1)) = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have hi' := Finset.mem_range.mp hi
          by_cases hin : i + 1 ≤ n
          · rw [ih (j - (i + 1)) (by omega) (by omega), mul_zero]
          · rw [hn (i + 1) (by omega), zero_mul]
        rw [hs, zero_add] at hk
        exact hk
  · intro R _ w1 wb1 w2 wb2 h1 hb1 h2 hb2 hr1 hr2
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_range_one, Nat.sub_zero, h1, h2, one_mul]
    · rw [Finset.sum_range_one, Nat.sub_zero, hb1, hb2, one_mul]
    · intro k hk
      have m1 := H2 w1 wb1 h1 hb1 hr1
      have m2 := H2 w2 wb2 h2 hb2 hr2
      have e1 : PowerSeries.mk (fun i => ∑ a ∈ Finset.range (i + 1), w1 a * w2 (i - a)) =
          PowerSeries.mk w1 * PowerSeries.mk w2 := by
        ext i
        rw [PowerSeries.coeff_mk, hprod]
      have e2 : PowerSeries.mk (fun j => ∑ b ∈ Finset.range (j + 1), wb1 b * wb2 (j - b)) =
          PowerSeries.mk wb1 * PowerSeries.mk wb2 := by
        ext i
        rw [PowerSeries.coeff_mk, hprod]
      have key := hprod (fun i => ∑ a ∈ Finset.range (i + 1), w1 a * w2 (i - a))
        (fun j => ∑ b ∈ Finset.range (j + 1), wb1 b * wb2 (j - b)) k
      rw [e1, e2, mul_mul_mul_comm, m1, m2, mul_one, PowerSeries.coeff_one,
        if_neg (show k ≠ 0 by omega)] at key
      exact key.symm
  · intro R _ x k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
    · show (0 : R) + x * (-x) ^ (j + 1 - (0 + 1)) + 1 * (-x) ^ (j + 1 - 0) = 0
      rw [show j + 1 - (0 + 1) = j by omega, Nat.sub_zero, pow_succ]
      ring
    · intro i _
      exact zero_mul _
