import OMAStatements.S_mo_370511

open Finset PowerSeries
open scoped ArithmeticFunction.Moebius

namespace OMA.S_mo_370511

lemma labels_mul (A B : Series) (k : ℕ) :
    labels (A * B) k = split (labels A) (labels B) k := by
  unfold labels split
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h := Nat.choose_mul_factorial_mul_factorial hsk
  have h' : ((k.choose s : ℕ) : ℚ) * (s.factorial : ℚ) * ((k - s).factorial : ℚ) = k.factorial := by
    exact_mod_cast h
  rw [← h']
  ring

lemma labels_pow (A : Series) (j : ℕ) : ∀ k, labels (A ^ j) k = lists (labels A) j k := by
  induction j with
  | zero =>
    intro k
    simp only [pow_zero, labels, lists, coeff_one]
    split_ifs <;> simp_all
  | succ j ih =>
    intro k
    rw [pow_succ, labels_mul]
    have : labels (A ^ j) = lists (labels A) j := funext ih
    rw [this]
    rfl

lemma lists_eq_zero (f : ℕ → ℚ) (hf : f 0 = 0) (j : ℕ) : ∀ r, r < j → lists f j r = 0 := by
  induction j with
  | zero => intro r hr; omega
  | succ j ih =>
    intro r hr
    show split (lists f j) f r = 0
    unfold split
    apply Finset.sum_eq_zero
    intro s hs
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rcases Nat.lt_or_ge s r with h | h
    · rw [ih s (by omega)]; ring
    · have : r - s = 0 := by omega
      rw [this, hf]; ring

lemma split_congr (f f' g g' : ℕ → ℚ) (k : ℕ) (hf : ∀ s ≤ k, f s = f' s)
    (hg : ∀ s ≤ k, g s = g' s) : split f g k = split f' g' k := by
  unfold split
  apply Finset.sum_congr rfl
  intro s hs
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [hf s hsk, hg (k - s) (by omega)]

lemma labels_sum {ι : Type*} (s : Finset ι) (F : ι → Series) (k : ℕ) :
    labels (∑ i ∈ s, F i) k = ∑ i ∈ s, labels (F i) k := by
  unfold labels
  rw [map_sum, Finset.mul_sum]

lemma labels_removeT_gap (e : ℚ) (r : ℕ) : labels (removeT (gap e)) r = distinguished e r := by
  unfold labels removeT gap distinguished
  rw [coeff_mk, map_sub, coeff_mk, coeff_one, if_neg (by omega), Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma labels_gap (e : ℚ) (r : ℕ) : labels (gap e) r = firstBlock e r := by
  unfold labels gap firstBlock
  rw [map_sub, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; simp
  · rw [if_neg (by omega), if_neg (by omega)]
    field_simp
    ring

lemma labels_polylog (m : ℤ) (e : ℚ) (k r : ℕ) (hr : r ≤ k) :
    labels (polylogFactor m (gap e)) r
      = ∑ j ∈ range (k+1), lists (firstBlock e) j r / ((j+1 : ℕ) : ℚ)^m := by
  have hg : labels (gap e) = firstBlock e := funext (labels_gap e)
  have h1 : labels (polylogFactor m (gap e)) r
      = ∑ j ∈ range (r+1), lists (firstBlock e) j r / ((j+1 : ℕ) : ℚ)^m := by
    unfold polylogFactor
    rw [labels, coeff_mk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hg, ← labels_pow, labels]
    ring
  rw [h1]
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [lists_eq_zero _ (by simp [firstBlock]) j r (by omega)]
    simp

lemma labels_inv (d : ℚ) (hd : d ≠ 0) (k r : ℕ) (hr : r ≤ k) :
    labels ((removeT (gap d))⁻¹) r
      = (∑ h ∈ range (k+1), lists (correctionBlock d) h r) / d := by
  set U := removeT (gap d) with hU
  set C : Series := PowerSeries.mk fun r => correctionBlock d r / r.factorial with hC
  have hlC : labels C = correctionBlock d := by
    funext r
    simp only [labels, hC, coeff_mk]
    field_simp
  have hUC : U = PowerSeries.C d * (1 - C) := by
    ext r
    rw [coeff_C_mul, map_sub, coeff_one]
    simp only [hU, hC, removeT, gap, coeff_mk, map_sub, coeff_one, if_neg (Nat.succ_ne_zero r)]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp [correctionBlock]
    · rw [if_neg (by omega), correctionBlock, if_neg (by omega), Nat.factorial_succ]
      push_cast
      field_simp
      ring
  have hU0 : constantCoeff U ≠ 0 := by
    rw [hUC]; simp [hC, correctionBlock, hd]
  set S := ∑ h ∈ range (k+1), C ^ h with hS
  have key : PowerSeries.C d * (U⁻¹ - U⁻¹ * C ^ (k+1)) = S := by
    have : U⁻¹ * U = 1 := PowerSeries.inv_mul_cancel U hU0
    calc PowerSeries.C d * (U⁻¹ - U⁻¹ * C ^ (k+1))
        = U⁻¹ * (PowerSeries.C d * (1 - C)) * S := by
          rw [mul_assoc, mul_assoc, hS, mul_neg_geom_sum C (k+1)]; ring
      _ = S := by rw [← hUC, this, one_mul]
  have hz : coeff r (U⁻¹ * C ^ (k+1)) = 0 := by
    have : labels (U⁻¹ * C ^ (k+1)) r = 0 := by
      rw [labels_mul]
      unfold split
      apply Finset.sum_eq_zero
      intro s hs
      rw [labels_pow, hlC, lists_eq_zero _ (by simp [correctionBlock]) _ _ (by omega)]
      ring
    unfold labels at this
    have hf : (r.factorial : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left hf
  have hc := congrArg (coeff r) key
  rw [coeff_C_mul, map_sub, hz, sub_zero] at hc
  have : labels U⁻¹ r = labels S r / d := by
    unfold labels; rw [← hc]; field_simp
  rw [this, hS, labels_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [labels_pow, hlC]

theorem keyIdentity : ∀ (m : ℤ) (n k : ℕ), 0 < n →
    labels (generatingSeries m n) k = ∑ d ∈ n.divisors, countOne m (μ d) d k := by
  intro m n k hn
  unfold generatingSeries
  rw [labels_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : (d : ℚ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    exact_mod_cast this.ne'
  unfold divisorSeries countOne
  rw [labels_mul]
  have hin : labels (removeT (gap (μ d : ℚ)) * polylogFactor m (gap (μ d : ℚ)))
      = split (labels (removeT (gap (μ d : ℚ)))) (labels (polylogFactor m (gap (μ d : ℚ)))) :=
    funext (labels_mul _ _)
  rw [hin]
  apply split_congr
  · intro s hs
    apply split_congr
    · intro r _; exact labels_removeT_gap _ r
    · intro r hr; exact labels_polylog m _ k r (by omega)
  · intro s hs
    exact labels_inv _ hd0 k s hs

end OMA.S_mo_370511

theorem OMA.solution : type_of% @OMA.S_mo_370511.main := OMA.S_mo_370511.keyIdentity
