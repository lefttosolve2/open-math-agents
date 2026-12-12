import OMAStatements.S_mo_230242
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal

-- Crux
-- ∀ {R : Type} [CommRing R] (w v : ℕ → R) (k : ℕ),
--   PowerSeries.coeff k (PowerSeries.mk w * PowerSeries.mk v) =
--     ∑ i ∈ Finset.range (k + 1), w i * v (k - i)

open scoped BigOperators

private def convolution {R : Type} [CommRing R] (w v : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), w i * v (k - i)

private theorem coeff_mul_mk {R : Type} [CommRing R] (w v : ℕ → R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.mk w * PowerSeries.mk v) = convolution w v k := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, convolution]

private theorem mk_convolution {R : Type} [CommRing R] (w v : ℕ → R) :
    PowerSeries.mk (convolution w v) = PowerSeries.mk w * PowerSeries.mk v := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_mk, coeff_mul_mk]

private theorem convolution_zero {R : Type} [CommRing R] (w v : ℕ → R) :
    convolution w v 0 = w 0 * v 0 := by
  simp [convolution]

private theorem inverse_iff {R : Type} [CommRing R] (w v : ℕ → R) (hw : w 0 = 1) :
    (v 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → convolution w v k = 0) ↔
      PowerSeries.mk w * PowerSeries.mk v = 1 := by
  constructor
  · rintro ⟨hv, h⟩
    apply PowerSeries.ext
    intro k
    rw [coeff_mul_mk, PowerSeries.coeff_one]
    cases k with
    | zero => simp [convolution_zero, hw, hv]
    | succ k => simpa using h (k + 1) (by omega)
  · intro h
    constructor
    · have h₀ := congrArg (PowerSeries.coeff 0) h
      simpa [coeff_mul_mk, convolution_zero, PowerSeries.coeff_one, hw] using h₀
    · intro k hk
      rw [← coeff_mul_mk, h, PowerSeries.coeff_one, if_neg (by omega)]

private theorem inverse_recurrence {R : Type} [CommRing R] (w v : ℕ → R)
    (hw : w 0 = 1) (h : ∀ k : ℕ, 1 ≤ k → convolution w v k = 0) (k : ℕ) :
    v (k + 1) = -∑ i ∈ Finset.range (k + 1), w (i + 1) * v (k - i) := by
  have hsum := h (k + 1) (by omega)
  rw [convolution, Finset.sum_range_succ'] at hsum
  simp only [hw, Nat.sub_zero, one_mul, Nat.succ_sub_succ_eq_sub] at hsum
  exact (add_eq_zero_iff_neg_eq.mp hsum).symm

private def generated {R : Type} [CommRing R] (w : ℕ → R) (k : ℕ) : Subring R :=
  Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i}

private theorem generated_mono {R : Type} [CommRing R] (w : ℕ → R) {j k : ℕ}
    (h : j ≤ k) : generated w j ≤ generated w k := by
  apply Subring.closure_mono
  rintro x ⟨i, hi, hij, rfl⟩
  exact ⟨i, hi, hij.trans h, rfl⟩

private theorem inverse_mem_generated {R : Type} [CommRing R] (w v : ℕ → R)
    (hw : w 0 = 1) (hv : v 0 = 1)
    (h : ∀ k : ℕ, 1 ≤ k → convolution w v k = 0) (k : ℕ) :
    v k ∈ generated w k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa only [hv] using (generated w 0).one_mem
    | succ k =>
      rw [inverse_recurrence w v hw h]
      apply (generated w (k + 1)).neg_mem
      apply (generated w (k + 1)).sum_mem
      intro i hi
      have hi' := Finset.mem_range.mp hi
      apply (generated w (k + 1)).mul_mem
      · exact Subring.subset_closure ⟨i + 1, by omega, by omega, rfl⟩
      · exact generated_mono w (by omega) (ih (k - i) (by omega))

private theorem generated_le_of_support {R : Type} [CommRing R] (w v : ℕ → R)
    (n m : ℕ) (hw : ∀ i : ℕ, n < i → w i = 0)
    (h : ∀ k : ℕ, v k ∈ generated w k) : generated v m ≤ generated w n := by
  apply Subring.closure_le.mpr
  rintro x ⟨j, _, _, rfl⟩
  have hle : generated w j ≤ generated w n := by
    apply Subring.closure_le.mpr
    change {y : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ y = w i} ⊆ (generated w n : Set R)
    rintro y ⟨i, hi, hij, rfl⟩
    by_cases hin : i ≤ n
    · exact Subring.subset_closure ⟨i, hi, hin, rfl⟩
    · rw [hw i (by omega)]
      exact (generated w n).zero_mem
  exact hle (h j)

theorem OMA.solution : type_of% @OMA.S_mo_230242.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ w hw
    let inverse := PowerSeries.invOfUnit (PowerSeries.mk w) (1 : Rˣ)
    let v : ℕ → R := fun k => PowerSeries.coeff k inverse
    have hmk : PowerSeries.mk v = inverse := by
      apply PowerSeries.ext
      intro k
      exact PowerSeries.coeff_mk k v
    have hinverse : PowerSeries.mk w * PowerSeries.mk v = 1 := by
      rw [hmk]
      apply PowerSeries.mul_invOfUnit
      simpa only [PowerSeries.constantCoeff_mk, Units.val_one] using hw
    refine ⟨v, (inverse_iff w v hw).mpr hinverse, ?_⟩
    intro u hu
    have heq : PowerSeries.mk u = PowerSeries.mk v :=
      inv_unique ((inverse_iff w u hw).mp hu) hinverse
    funext k
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff k) heq
  · intro R _ w v hw hv h
    have hseries := (inverse_iff w v hw).mp ⟨hv, h⟩
    have hreverse := ((inverse_iff v w hv).mpr ((mul_comm _ _).trans hseries)).2
    have hvw := inverse_mem_generated w v hw hv h
    have hwv := inverse_mem_generated v w hv hw hreverse
    refine ⟨hvw, hwv, ?_⟩
    intro n m hn hm
    have hle := generated_le_of_support v w m n hm hwv
    have hge := generated_le_of_support w v n m hn hvw
    refine ⟨le_antisymm hle hge, le_antisymm ?_ ?_⟩
    · exact Subring.closure_mono Set.subset_union_left
    · apply Subring.closure_le.mpr
      intro x hx
      rcases hx with hx | hx
      · exact Subring.subset_closure hx
      · exact hge (Subring.subset_closure hx)
  · intro R _ n m w v hw _hv hn h
    constructor
    · intro htail j hj _
      exact htail j (by omega)
    · intro hgap j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hmj
        by_cases hj : j ≤ m + n
        · exact hgap j (by omega) hj
        · cases j with
          | zero => omega
          | succ k =>
            rw [inverse_recurrence w v hw h]
            suffices hsum : (∑ i ∈ Finset.range (k + 1), w (i + 1) * v (k - i)) = 0 by
              rw [hsum, neg_zero]
            apply Finset.sum_eq_zero
            intro i hi
            have hi₀ := Finset.mem_range.mp hi
            by_cases hi' : n < i + 1
            · rw [hn (i + 1) hi', zero_mul]
            · rw [ih (k - i) (by omega) (by omega), mul_zero]
  · intro R _ w₁ v₁ w₂ v₂ hw₁ hv₁ hw₂ hv₂ h₁ h₂
    change convolution w₁ w₂ 0 = 1 ∧ convolution v₁ v₂ 0 = 1 ∧
      ∀ k : ℕ, 1 ≤ k → convolution (convolution w₁ w₂) (convolution v₁ v₂) k = 0
    have hw : convolution w₁ w₂ 0 = 1 := by simp [convolution_zero, hw₁, hw₂]
    have hs₁ := (inverse_iff w₁ v₁ hw₁).mp ⟨hv₁, h₁⟩
    have hs₂ := (inverse_iff w₂ v₂ hw₂).mp ⟨hv₂, h₂⟩
    refine ⟨hw, (inverse_iff _ _ hw).mpr ?_⟩
    rw [mk_convolution, mk_convolution, mul_mul_mul_comm, hs₁, hs₂, mul_one]
  · intro R _ x k hk
    let f : ℕ → R := fun i =>
      (match i with | 0 => (1 : R) | 1 => x | _ + 2 => 0) * (-x) ^ (k - i)
    change ∑ i ∈ Finset.range (k + 1), f i = 0
    have hsubset : Finset.range 2 ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    have hsum : (∑ i ∈ Finset.range 2, f i) = ∑ i ∈ Finset.range (k + 1), f i := by
      apply Finset.sum_subset hsubset
      intro i _ hi
      cases i with
      | zero => simp at hi
      | succ i =>
        cases i with
        | zero => simp at hi
        | succ i => simp [f]
    rw [← hsum]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [f, pow_succ, mul_comm]
