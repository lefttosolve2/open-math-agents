import OMAStatements.S_mo_370511
import Mathlib

namespace Aux370511

open Finset PowerSeries
open OMA.S_mo_370511

/-- Product of exponential generating functions is the binomial split. -/
lemma labels_mul (f g : Series) (k : ℕ) :
    labels (f * g) k = OMA.S_mo_370511.split (labels f) (labels g) k := by
  unfold labels OMA.S_mo_370511.split
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h := Nat.choose_mul_factorial_mul_factorial hs'
  have h' : (k.factorial : ℚ)
      = (k.choose s : ℚ) * (s.factorial : ℚ) * ((k - s).factorial : ℚ) := by
    exact_mod_cast h.symm
  rw [h']
  ring

lemma split_congr {f f' g g' : ℕ → ℚ} {k : ℕ} (hf : ∀ s ≤ k, f s = f' s)
    (hg : ∀ s ≤ k, g s = g' s) :
    OMA.S_mo_370511.split f g k = OMA.S_mo_370511.split f' g' k := by
  unfold OMA.S_mo_370511.split
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [hf s hs', hg (k - s) (Nat.sub_le k s)]

lemma labels_one (k : ℕ) : labels (1 : Series) k = if k = 0 then 1 else 0 := by
  unfold labels
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

lemma labels_pow (f : Series) (j : ℕ) : labels (f ^ j) = lists (labels f) j := by
  induction j with
  | zero =>
    funext k
    rw [pow_zero, labels_one]
    rfl
  | succ j ih =>
    funext k
    rw [pow_succ, labels_mul, ih]
    rfl

lemma labels_sum {ι : Type} (s : Finset ι) (f : ι → Series) (k : ℕ) :
    labels (∑ i ∈ s, f i) k = ∑ i ∈ s, labels (f i) k := by
  unfold labels
  rw [map_sum, Finset.mul_sum]

lemma labels_gap (e : ℚ) : labels (gap e) = firstBlock e := by
  funext r
  unfold labels gap firstBlock
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  have hr : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  split_ifs with h
  · subst h; simp
  · field_simp
    ring

lemma constCoeff_gap (e : ℚ) : constantCoeff (gap e) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold gap
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  simp

lemma coeff_pow_of_lt (z : Series) (hz : constantCoeff z = 0) {r j : ℕ} (h : r < j) :
    coeff r (z ^ j) = 0 := by
  have h1 : (X : Series) ∣ z := PowerSeries.X_dvd_iff.mpr hz
  have h2 : (X : Series) ^ j ∣ z ^ j := pow_dvd_pow_of_dvd h1 j
  exact (PowerSeries.X_pow_dvd_iff.mp h2) r h

lemma labels_removeT_gap (e : ℚ) : labels (removeT (gap e)) = distinguished e := by
  funext r
  unfold labels removeT gap distinguished
  rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk,
    if_neg (Nat.succ_ne_zero r), Nat.factorial_succ]
  have hr : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma labels_polylog (m : ℤ) (e : ℚ) (k r : ℕ) (hr : r ≤ k) :
    labels (polylogFactor m (gap e)) r
      = ∑ j ∈ range (k + 1), lists (firstBlock e) j r / ((j + 1 : ℕ) : ℚ) ^ m := by
  have key : ∀ j : ℕ, lists (firstBlock e) j r
      = (r.factorial : ℚ) * coeff r (gap e ^ j) := by
    intro j
    rw [← labels_gap, ← labels_pow]
    rfl
  unfold labels polylogFactor
  rw [PowerSeries.coeff_mk, Finset.mul_sum]
  have hsub : range (r + 1) ⊆ range (k + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro j _
    rw [key j]
    ring
  · intro j _ hj'
    rw [Finset.mem_range] at hj'
    rw [key j, coeff_pow_of_lt _ (constCoeff_gap e) (by omega)]
    simp

/-- The correction series: `removeT (gap d) = d * (1 - corr d)`. -/
noncomputable def corr (d : ℚ) : Series :=
  PowerSeries.mk fun r => if r = 0 then 0 else -(-d) ^ r / ((r + 1).factorial : ℚ)

lemma labels_corr (d : ℚ) : labels (corr d) = correctionBlock d := by
  funext r
  unfold labels corr correctionBlock
  rw [PowerSeries.coeff_mk]
  split_ifs with h
  · simp
  · rw [Nat.factorial_succ]
    have hr : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

lemma constCoeff_corr (d : ℚ) : constantCoeff (corr d) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold corr
  rw [PowerSeries.coeff_mk]
  simp

lemma removeT_gap_eq (d : ℚ) : removeT (gap d) = C d * (1 - corr d) := by
  ext r
  unfold removeT gap corr
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_one, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    if_neg (Nat.succ_ne_zero r)]
  have hf : ((r + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (r + 1).factorial_ne_zero
  split_ifs with h
  · subst h; simp
  · field_simp
    ring

lemma constCoeff_removeT_gap (d : ℚ) : constantCoeff (removeT (gap d)) = d := by
  rw [removeT_gap_eq, map_mul, map_sub, constCoeff_corr]
  simp

lemma coeff_inv_removeT_gap (d : ℚ) (hd : d ≠ 0) (k r : ℕ) (hr : r ≤ k) :
    coeff r (removeT (gap d))⁻¹ = d⁻¹ * ∑ h ∈ range (k + 1), coeff r (corr d ^ h) := by
  have hA0 : constantCoeff (removeT (gap d)) ≠ 0 := by
    rw [constCoeff_removeT_gap]; exact hd
  have hinv : (removeT (gap d))⁻¹ * removeT (gap d) = 1 := PowerSeries.inv_mul_cancel _ hA0
  have hCC : (C d : Series) * C d⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hd, map_one]
  have hgeom : removeT (gap d) * (C d⁻¹ * ∑ h ∈ range (k + 1), corr d ^ h)
      = 1 - corr d ^ (k + 1) := by
    rw [← mul_neg_geom_sum (corr d) (k + 1)]
    calc removeT (gap d) * (C d⁻¹ * ∑ h ∈ range (k + 1), corr d ^ h)
        = (C d * C d⁻¹) * ((1 - corr d) * ∑ h ∈ range (k + 1), corr d ^ h) := by
          rw [removeT_gap_eq]; ring
      _ = (1 - corr d) * ∑ h ∈ range (k + 1), corr d ^ h := by rw [hCC, one_mul]
  have key : C d⁻¹ * ∑ h ∈ range (k + 1), corr d ^ h
      = (removeT (gap d))⁻¹ - (removeT (gap d))⁻¹ * corr d ^ (k + 1) := by
    calc C d⁻¹ * ∑ h ∈ range (k + 1), corr d ^ h
        = ((removeT (gap d))⁻¹ * removeT (gap d))
            * (C d⁻¹ * ∑ h ∈ range (k + 1), corr d ^ h) := by rw [hinv, one_mul]
      _ = (removeT (gap d))⁻¹
            * (removeT (gap d) * (C d⁻¹ * ∑ h ∈ range (k + 1), corr d ^ h)) := by ring
      _ = (removeT (gap d))⁻¹ - (removeT (gap d))⁻¹ * corr d ^ (k + 1) := by
          rw [hgeom]; ring
  have hz : coeff r ((removeT (gap d))⁻¹ * corr d ^ (k + 1)) = 0 := by
    have h1 : (X : Series) ∣ corr d := PowerSeries.X_dvd_iff.mpr (constCoeff_corr d)
    have h2 : (X : Series) ^ (k + 1) ∣ (removeT (gap d))⁻¹ * corr d ^ (k + 1) :=
      Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h1 _) _
    exact (PowerSeries.X_pow_dvd_iff.mp h2) r (by omega)
  have h3 := congrArg (coeff r) key
  rw [map_sub, hz, sub_zero, PowerSeries.coeff_C_mul, map_sum] at h3
  exact h3.symm

lemma labels_inv (d : ℚ) (hd : d ≠ 0) (k r : ℕ) (hr : r ≤ k) :
    labels (removeT (gap d))⁻¹ r
      = (∑ h ∈ range (k + 1), lists (correctionBlock d) h r) / d := by
  have key : ∀ h : ℕ, lists (correctionBlock d) h r
      = (r.factorial : ℚ) * coeff r (corr d ^ h) := by
    intro h
    rw [← labels_corr, ← labels_pow]
    rfl
  rw [Finset.sum_congr rfl (fun h _ => key h), ← Finset.mul_sum]
  unfold labels
  rw [coeff_inv_removeT_gap d hd k r hr]
  field_simp

lemma labels_divisorSeries (m : ℤ) (e d : ℚ) (hd : d ≠ 0) (k : ℕ) :
    labels (divisorSeries m e d) k = countOne m e d k := by
  unfold divisorSeries countOne
  rw [labels_mul]
  apply split_congr
  · intro s hs
    rw [labels_mul, labels_removeT_gap]
    apply split_congr
    · intro _ _; rfl
    · intro r hr
      exact labels_polylog m e k r (le_trans hr hs)
  · intro s hs
    exact labels_inv d hd k s hs

end Aux370511

theorem OMA.solution : type_of% @OMA.S_mo_370511.main := by
  intro m n k hn
  unfold OMA.S_mo_370511.generatingSeries
  rw [Aux370511.labels_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Aux370511.labels_divisorSeries
  have h0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  exact_mod_cast h0
