import OMAStatements.S_mo_370511

namespace OMA.X_mo_370511

open Finset PowerSeries OMA.S_mo_370511

noncomputable def egf (f : ℕ → ℚ) : PowerSeries ℚ := PowerSeries.mk fun k => f k / (k.factorial : ℚ)

theorem coeff_egf (f : ℕ → ℚ) (k : ℕ) : coeff k (egf f) = f k / (k.factorial : ℚ) := by
  simp [egf]

theorem egf_split (f g : ℕ → ℚ) : egf (split f g) = egf f * egf g := by
  ext k
  rw [coeff_egf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold split
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : s ≤ k := by simpa [Nat.lt_succ_iff] using hs
  simp only [coeff_egf]
  rw [Nat.cast_choose ℚ hs']
  have h1 : (s.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((k - s).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem egf_lists (f : ℕ → ℚ) (j : ℕ) : egf (lists f j) = egf f ^ j := by
  induction j with
  | zero =>
    ext k
    rw [coeff_egf]
    simp only [lists, pow_zero, coeff_one]
    split_ifs with h <;> simp [h]
  | succ j ih =>
    simp only [lists]
    rw [egf_split, ih, pow_succ]

theorem lists_vanish (f : ℕ → ℚ) (hf : f 0 = 0) (j r : ℕ) (h : r < j) : lists f j r = 0 := by
  induction j generalizing r with
  | zero => omega
  | succ j ih =>
    simp only [lists, split]
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_range] at hs
    by_cases hsj : s < j
    · rw [ih s hsj]; ring
    · have : r - s = 0 := by omega
      rw [this, hf]; ring

theorem split_congr (f f' g g' : ℕ → ℚ) (k : ℕ) (hf : ∀ s ≤ k, f s = f' s)
    (hg : ∀ s ≤ k, g s = g' s) : split f g k = split f' g' k := by
  unfold split
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  rw [hf s (by omega), hg (k - s) (by omega)]

theorem coeff_gap (a : ℚ) (k : ℕ) :
    coeff k (gap a) = (if k = 0 then 1 else 0) - (-a) ^ k / (k.factorial : ℚ) := by
  simp [gap, coeff_one]

theorem e1 (e : ℚ) : egf (distinguished e) = removeT (gap e) := by
  ext r
  rw [coeff_egf]
  simp only [removeT, coeff_mk, coeff_gap, distinguished, Nat.succ_ne_zero, if_false,
    Nat.factorial_succ]
  have h1 : (r.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem egf_firstBlock (e : ℚ) : egf (firstBlock e) = gap e := by
  ext r
  rw [coeff_egf, coeff_gap]
  unfold firstBlock
  split_ifs with h
  · subst h; simp
  · have h1 : (r.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

def Bp (m : ℤ) (e : ℚ) (r : ℕ) : ℚ :=
  ∑ j ∈ range (r + 1), lists (firstBlock e) j r / ((j + 1 : ℕ) : ℚ) ^ m

def Cp (d : ℚ) (r : ℕ) : ℚ := (∑ h ∈ range (r + 1), lists (correctionBlock d) h r) / d

theorem e2 (m : ℤ) (e : ℚ) : egf (Bp m e) = polylogFactor m (gap e) := by
  ext r
  rw [coeff_egf]
  simp only [polylogFactor, coeff_mk, Bp, ← egf_firstBlock, ← egf_lists, coeff_egf]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coeff_pow_vanish (u : PowerSeries ℚ) (hu : constantCoeff u = 0) (i h : ℕ) (hih : i < h) :
    coeff i (u ^ h) = 0 := by
  obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr hu
  rw [hv, mul_pow, coeff_X_pow_mul']
  rw [if_neg (by omega)]

theorem rt (d : ℚ) : removeT (gap d) = C d * (1 - egf (correctionBlock d)) := by
  ext r
  simp only [removeT, coeff_mk, coeff_gap, Nat.succ_ne_zero, if_false, coeff_C_mul, map_sub,
    coeff_one, coeff_egf, correctionBlock, Nat.factorial_succ]
  have h1 : (r.factorial : ℚ) ≠ 0 := by positivity
  split_ifs with h
  · subst h; simp
  · push_cast
    field_simp
    ring

theorem e3 (d : ℚ) (hd : d ≠ 0) : egf (Cp d) = (removeT (gap d))⁻¹ := by
  set u := egf (correctionBlock d) with hu_def
  have hu : constantCoeff u = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hu_def, coeff_egf]; simp [correctionBlock]
  have hcc : constantCoeff (removeT (gap d)) ≠ 0 := by
    rw [rt, map_mul, map_sub, hu, constantCoeff_C, map_one]; simpa using hd
  rw [PowerSeries.eq_inv_iff_mul_eq_one hcc, rt]
  set G : PowerSeries ℚ := PowerSeries.mk fun r => ∑ h ∈ range (r + 1), coeff r (u ^ h) with hG
  have hEG : egf (Cp d) * C d = G := by
    ext r
    rw [coeff_mul_C, coeff_egf, hG, coeff_mk]
    simp only [Cp, hu_def, ← egf_lists, coeff_egf]
    have h1 : (r.factorial : ℚ) ≠ 0 := by positivity
    rw [← Finset.sum_div]
    field_simp
  have hmain : G * (1 - u) = 1 := by
    ext r
    have key : ∀ i ≤ r, coeff i G = coeff i (∑ h ∈ range (r + 1), u ^ h) := by
      intro i hi
      rw [hG, coeff_mk, map_sum]
      apply Finset.sum_subset
      · intro h hh; simp only [Finset.mem_range] at hh ⊢; omega
      · intro h hh hnot
        simp only [Finset.mem_range] at hh hnot
        exact coeff_pow_vanish u hu i h (by omega)
    rw [coeff_mul, show coeff r (1 : PowerSeries ℚ) =
      coeff r ((∑ h ∈ range (r + 1), u ^ h) * (1 - u) + u ^ (r + 1)) by
        rw [geom_sum_mul_neg]; ring_nf]
    rw [map_add, coeff_pow_vanish u hu r (r + 1) (by omega), add_zero, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [key p.1 (by omega)]
  rw [← mul_assoc, hEG, hmain]

theorem countOne_eq (m : ℤ) (e d : ℚ) (k : ℕ) :
    countOne m e d k = split (split (distinguished e) (Bp m e)) (Cp d) k := by
  unfold countOne
  apply split_congr
  · intro s hs
    apply split_congr
    · intro _ _; rfl
    · intro s' hs'
      unfold Bp
      symm
      apply Finset.sum_subset
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j hj hnot
        simp only [Finset.mem_range] at hj hnot
        rw [lists_vanish _ (by simp [firstBlock]) j s' (by omega), zero_div]
  · intro s hs
    unfold Cp
    congr 1
    symm
    apply Finset.sum_subset
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j hj hnot
      simp only [Finset.mem_range] at hj hnot
      exact lists_vanish _ (by simp [correctionBlock]) j s (by omega)

theorem per_d (m : ℤ) (e d : ℚ) (hd : d ≠ 0) (k : ℕ) :
    (k.factorial : ℚ) * coeff k (divisorSeries m e d) = countOne m e d k := by
  have h : divisorSeries m e d = egf (split (split (distinguished e) (Bp m e)) (Cp d)) := by
    rw [egf_split, egf_split, e1, e2, e3 d hd]
    rfl
  rw [h, coeff_egf, countOne_eq]
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

end OMA.X_mo_370511

open OMA.S_mo_370511 OMA.X_mo_370511 in
theorem OMA.solution : type_of% @OMA.S_mo_370511.main := by
  intro m n k hn
  unfold labels generatingSeries
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply per_d
  have := Nat.pos_of_mem_divisors hd
  exact_mod_cast this.ne'
