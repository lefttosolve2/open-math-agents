import OMAStatements.S_mo_453452
import Mathlib

open OMA.S_mo_453452 Filter

private theorem expanded {p : ℕ} [Fact p.Prime] (f : PowerSeries (ZMod p)) :
    f ^ p = PowerSeries.expand p (Fact.out : p.Prime).ne_zero f := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod p) p (Fact.out : p.Prime).ne_zero (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

private theorem repeatedCoeff {p : ℕ} [Fact p.Prime] (f : PowerSeries (ZMod p)) (n : ℕ) :
    ((∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ p).coeff n = f.coeff (n / p) := by
  have hp := (Fact.out : p.Prime).pos
  rw [expanded f, Finset.sum_mul, map_sum, Finset.sum_eq_single (n % p)]
  · rw [PowerSeries.coeff_X_pow_mul']
    rw [if_pos (Nat.mod_le _ _), PowerSeries.coeff_expand]
    have hsub : n - n % p = p * (n / p) := by
      have := Nat.mod_add_div n p
      omega
    rw [hsub, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp]
  · intro j hj hne
    simp only [PowerSeries.coeff_X_pow_mul']
    split_ifs with hjn
    · rw [PowerSeries.coeff_expand, if_neg]
      intro hd
      have hjp := Finset.mem_range.mp hj
      obtain ⟨k, hk⟩ := hd
      have hk' : n = j + p * k := by omega
      exact hne (by rw [hk', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjp])
    · rfl
  · exact fun hk => (hk (Finset.mem_range.mpr (Nat.mod_lt _ hp))).elim

private theorem countMultiple {p : ℕ} (hp : 0 < p) (f b : PowerSeries (ZMod p))
    (he : ∀ n, b.coeff n = f.coeff (n / p)) (a : ZMod p) (m : ℕ) :
    countValue b a (p * m) = p * countValue f a m := by
  induction m with
  | zero => simp [countValue]
  | succ m ih =>
    have heq (j : ℕ) (hj : j ∈ Finset.range p) : b.coeff (p * m + j) = f.coeff m := by
      rw [he, Nat.mul_add_div hp, Nat.div_eq_of_lt (Finset.mem_range.mp hj),
        add_zero]
    have hsum : (∑ j ∈ Finset.range p, if b.coeff (p * m + j) = a then (1 : ℝ) else 0)
        = p * (if f.coeff m = a then 1 else 0) := by
      calc
        _ = ∑ j ∈ Finset.range p, (if f.coeff m = a then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [heq j hj]
        _ = _ := by simp
    unfold countValue at ih ⊢
    rw [Nat.mul_succ, Finset.sum_range_add, ih, hsum, Finset.sum_range_succ, mul_add]

private theorem countMono {p : ℕ} (f : PowerSeries (ZMod p)) (a : ZMod p) :
    Monotone (countValue f a) := by
  intro m n hmn
  unfold countValue
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
  intro _ _ _
  split_ifs <;> norm_num

private theorem repeatEquidist {p : ℕ} (hp : 0 < p) (f b : PowerSeries (ZMod p))
    (he : ∀ n, b.coeff n = f.coeff (n / p)) (hf : Equidistributed f) : Equidistributed b := by
  intro a
  have hdiv : Tendsto (fun N : ℕ => N / p) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun m => ⟨p * m, fun N hN => ?_⟩)
    exact (Nat.le_div_iff_mul_le hp).2 (by simpa [mul_comm] using hN)
  have hnext : Tendsto (fun N : ℕ => N / p + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) hdiv
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tiny : Tendsto (fun N : ℕ => (p : ℝ) / N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hN
  have hlc : Tendsto (fun N : ℕ => (p : ℝ) * (N / p : ℕ) / N) atTop (nhds 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ => 1 - (p : ℝ) / N)
      (h := fun _ : ℕ => (1 : ℝ))
    · simpa using tendsto_const_nhds.sub tiny
    · exact tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N h
      have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hl : N ≤ p * (N / p) + p := by
        have := Nat.mod_add_div N p
        have := Nat.mod_lt N hp
        omega
      rw [sub_div' (ne_of_gt hn)]
      apply div_le_div_of_nonneg_right _ hn.le
      have hcast : (N : ℝ) ≤ (p : ℝ) * (N / p : ℕ) + p := by exact_mod_cast hl
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N h
      have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [div_le_iff₀ hn, one_mul]
      exact_mod_cast Nat.mul_div_le N p
  have huc : Tendsto (fun N : ℕ => (p : ℝ) * (N / p + 1 : ℕ) / N) atTop (nhds 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div, add_zero] using hlc.add tiny
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ => (countValue f a (N / p) / (N / p : ℕ)) * ((p : ℝ) * (N / p : ℕ) / N))
    (h := fun N : ℕ => (countValue f a (N / p + 1) / (N / p + 1 : ℕ)) *
      ((p : ℝ) * (N / p + 1 : ℕ) / N))
  · simpa only [mul_one, Function.comp_apply] using ((hf a).comp hdiv).mul hlc
  · simpa only [mul_one, Function.comp_apply] using ((hf a).comp hnext).mul huc
  · filter_upwards [eventually_ge_atTop p] with N hN
    have hn : (0 : ℝ) < (N / p : ℕ) := by exact_mod_cast (show (0 : ℕ) < N / p from Nat.div_pos hN hp)
    rw [show countValue f a (N / p) / (N / p : ℕ) * ((p : ℝ) * (N / p : ℕ) / N) =
        ((p : ℝ) * countValue f a (N / p)) / N by field_simp,
      ← countMultiple hp f b he a]
    exact div_le_div_of_nonneg_right (countMono b a (Nat.mul_div_le N p)) (by positivity)
  · filter_upwards [] with N
    have hn : (0 : ℝ) < (N / p + 1 : ℕ) := by positivity
    rw [show countValue f a (N / p + 1) / (N / p + 1 : ℕ) *
        ((p : ℝ) * (N / p + 1 : ℕ) / N) =
        ((p : ℝ) * countValue f a (N / p + 1)) / N by
      by_cases hz : (N : ℝ) = 0
      · simp [hz]
      · field_simp,
      ← countMultiple hp f b he a]
    have hupper : N ≤ p * (N / p + 1) := by
      rw [Nat.mul_succ]
      have := Nat.mod_add_div N p
      have := Nat.mod_lt N hp
      omega
    exact div_le_div_of_nonneg_right (countMono b a hupper) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  intro p hp f g hf _ hg
  have : Fact p.Prime := ⟨hp⟩
  rw [hg, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.pos]
  exact repeatEquidist hp.pos f _ (repeatedCoeff f) hf
