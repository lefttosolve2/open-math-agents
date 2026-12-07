import FormalConjectures.GreensOpenProblems.«35»

open MeasureTheory Finset Set
open scoped Convolution ENNReal

namespace G35

def wl : List ℕ := [121174638, 0, 0, 25997048, 47606812, 62295219, 32965860, 0, 29734381, 0, 0, 0, 0, 0, 0, 0, 846453, 5731673, 0, 13014906, 0, 8357863, 5268549, 6456956, 6158231, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2396999, 0, 0, 5846552, 0, 0, 0, 0, 0, 263320, 5098350, 0, 12833130, 9049240, 21232176, 24866151, 9933512, 1963586, 1363895, 32389841, 0, 0, 14467517, 1297520, 0, 0, 16299837, 38329665, 11361262, 32074656, 17344291, 33181372, 24357561, 25770030, 20567824, 13085743, 17116496, 14349025, 7019695, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1317410, 3425410, 4275650, 3045044, 7900079, 7020678, 8528342, 9705597, 9328960, 9360206, 6227754, 7943462, 8176106, 10667185, 10178412, 11421821, 7773213, 11021377, 12190377, 6572457, 7494855, 0, 0, 2140202, 0, 0, 2314780, 127997, 0, 4672881, 3886266, 11141784, 695668, 4662240, 3543131, 8803511, 4165729, 10785652, 6747342, 18785215, 31908323, 32497050, 9824861, 23309878, 12428441, 3200975, 9331630, 9527521, 12202693, 13179059, 9266878, 2013746, 16448047, 20324945, 21810431, 27321179, 25242816, 19993811, 13683837, 13304836, 8794214, 12893672, 16904485, 22510883, 26079786, 27367504, 26271896, 20457964, 15073917, 11014028, 9896000, 9260690, 13269111, 17329988, 20761774, 21707182, 18933169, 14601258, 8531506, 6187865, 6100211, 9064962, 12781018, 17038096, 18576600, 17345010, 14667009, 9569536, 6092822, 3219067, 4955870, 9657756, 16382398, 22606693, 22230709, 19833621, 16155032, 9330751, 2838363, 2769322, 3349924, 9448887, 20517242, 22849741, 24175836, 19700135, 18168723]

def w (j : ℕ) : ℕ := wl.getD j 0
def S : ℕ := ∑ j ∈ range 208, w j
theorem S_eq : S = 2039607811 := by decide +kernel
def dd1 (m : ℕ) : ℕ := ∑ i ∈ range 208, if i + 1 ≤ m ∧ m - (i + 1) < 208 then w i * w (m - (i + 1)) else 0
theorem dd_ok : ∀ m ∈ range 419, 2080000 * dd1 m ≤ 7549 * S ^ 2 := by decide +kernel

noncomputable section

def cc (j : ℕ) : ℝ := 208 * (w j : ℝ) / S
def ind (j : ℕ) (t : ℝ) : ℝ := (Icc ((j : ℝ) / 208) (((j : ℝ) + 1) / 208)).indicator (fun _ => (1 : ℝ)) t
def gf (t : ℝ) : ℝ := ∑ j ∈ range 208, cc j * ind j t
def Lam (d : ℝ) : ℝ := max 0 (1 / 208 - |d|)

lemma int_Icc (a b : ℝ) : Integrable ((Icc a b).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))

lemma integral_Icc (a b : ℝ) : ∫ t, (Icc a b).indicator (fun _ => (1 : ℝ)) t = max 0 (b - a) := by
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]

lemma prod_ind (i j : ℕ) (x t : ℝ) : ind i t * ind j (x - t) =
    (Icc (max ((i : ℝ) / 208) (x - ((j : ℝ) + 1) / 208))
      (min (((i : ℝ) + 1) / 208) (x - (j : ℝ) / 208))).indicator (fun _ => (1 : ℝ)) t := by
  have hc : t ∈ Icc (max ((i : ℝ) / 208) (x - ((j : ℝ) + 1) / 208)) (min (((i : ℝ) + 1) / 208) (x - (j : ℝ) / 208)) ↔
      t ∈ Icc ((i : ℝ) / 208) (((i : ℝ) + 1) / 208) ∧ x - t ∈ Icc ((j : ℝ) / 208) (((j : ℝ) + 1) / 208) := by
    simp only [Set.mem_Icc, max_le_iff, le_min_iff]; constructor <;> grind
  simp only [ind, indicator_apply, hc]; split_ifs <;> simp_all

lemma integral_prod (i j : ℕ) (x : ℝ) : ∫ t, ind i t * ind j (x - t) = Lam (x - ((i : ℝ) + j + 1) / 208) := by
  simp_rw [prod_ind]; rw [integral_Icc, Lam]
  congr 1; rw [min_def, max_def, abs_eq_max_neg, max_def]; split_ifs <;> linarith

lemma gf_nonneg (t : ℝ) : 0 ≤ gf t :=
  sum_nonneg fun j _ => mul_nonneg (by unfold cc; positivity) (indicator_nonneg (fun _ _ => zero_le_one) t)

lemma gf_support (t : ℝ) (ht : gf t ≠ 0) : t ∈ Icc (0 : ℝ) 1 := by
  by_contra hn; apply ht; apply sum_eq_zero; intro j hj
  have hj' : (j : ℝ) + 1 ≤ 208 := by exact_mod_cast mem_range.1 hj
  have : ind j t = 0 := indicator_of_notMem (fun hm => hn ⟨by linarith [hm.1, show (0 : ℝ) ≤ (j : ℝ) / 208 by positivity], by linarith [hm.2]⟩) _
  rw [this, mul_zero]

lemma partition (x : ℝ) (h0 : 0 ≤ x) (h2 : x ≤ 2) : ∑ m ∈ range 419, Lam (x - (m : ℝ) / 208) = 1 / 208 := by
  let q := ⌊x * 208⌋₊
  have hq1 : (q : ℝ) ≤ x * 208 := Nat.floor_le (by positivity)
  have hq2 : x * 208 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq3 : q ≤ 416 := by exact_mod_cast (show (q : ℝ) ≤ 416 by linarith)
  have hsub : ({q, q + 1} : Finset ℕ) ⊆ range 419 := fun m hm => mem_range.2 (by simp at hm; omega)
  have hzero : ∀ m ∈ range 419, m ∉ ({q, q + 1} : Finset ℕ) → Lam (x - (m : ℝ) / 208) = 0 := fun m _ hnm => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnm
    apply max_eq_left; rw [sub_nonpos]
    rcases lt_or_gt_of_ne hnm.1 with h | h
    · have : (m : ℝ) + 1 ≤ q := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have : (q : ℝ) + 2 ≤ m := by exact_mod_cast (show q + 2 ≤ m by omega)
      exact le_abs.2 (Or.inr (by linarith))
  rw [← sum_subset hsub hzero, sum_pair (by omega : q ≠ q + 1)]
  simp only [Lam, Nat.cast_add, Nat.cast_one, abs_of_nonneg (show 0 ≤ x - (q : ℝ) / 208 by linarith),
    abs_of_nonpos (show x - ((q : ℝ) + 1) / 208 ≤ 0 by linarith)]
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

end
end G35

open G35 in
theorem OMA.solution : type_of% @Green35.variants.c_inf_upper := by
  have hg : Green35.IsUnitIntervalDensity gf :=
    ⟨integrable_finset_sum _ fun j _ => (int_Icc _ _).const_mul _, gf_nonneg, gf_support, by
      rw [show (∫ t, gf t) = ∑ j ∈ range 208, cc j * ∫ t, ind j t by
        simp only [gf]; rw [integral_finset_sum _ fun j _ => (show Integrable (fun t => cc j * ind j t) from (int_Icc _ _).const_mul _)]
        exact sum_congr rfl fun j _ => integral_const_mul _ _]
      simp_rw [ind, integral_Icc, show ∀ j : ℕ, ((j : ℝ) + 1) / 208 - (j : ℝ) / 208 = 1 / 208 by intro; ring,
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 208), cc]
      rw [← sum_mul, ← sum_div, ← mul_sum, ← Nat.cast_sum, show ∑ j ∈ range 208, w j = S from rfl]; norm_num [S_eq]⟩
  refine le_trans (sInf_le ⟨gf, hg, rfl⟩) ?_
  rw [eLpNorm_exponent_top]
  have hC : ∀ᵐ x ∂(volume : Measure ℝ), ‖(gf ⋆ gf) x‖ ≤ 7549 / 10000 := Filter.Eventually.of_forall fun x => by
    change ‖∫ t, gf t * gf (x - t)‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun t => mul_nonneg (gf_nonneg t) (gf_nonneg _))]
    change (gf ⋆ gf) x ≤ _
    by_cases hx : x ∈ Icc (0 : ℝ) 2
    · have h1 : ∀ t, gf t * gf (x - t) = ∑ i ∈ range 208, ∑ j ∈ range 208, cc i * cc j * (ind i t * ind j (x - t)) :=
        fun t => by unfold gf; rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      have hc : (gf ⋆ gf) x = ∑ i ∈ range 208, ∑ j ∈ range 208, cc i * cc j * Lam (x - ((i : ℝ) + j + 1) / 208) := by
        change ∫ t, gf t * gf (x - t) = _; simp_rw [h1]
        rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by simp_rw [prod_ind]; exact (int_Icc _ _).const_mul _]
        refine sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum _ fun j _ => by simp_rw [prod_ind]; exact (int_Icc _ _).const_mul _]
        exact sum_congr rfl fun j _ => by rw [integral_const_mul, G35.integral_prod]
      have hre : (gf ⋆ gf) x = ∑ m ∈ range 419, (43264 / (S : ℝ) ^ 2 * (dd1 m : ℝ)) * Lam (x - (m : ℝ) / 208) := by
        rw [hc]
        have hdd m : (dd1 m : ℝ) = ∑ i ∈ range 208, ∑ j ∈ range 208, if i + j + 1 = m then (w i : ℝ) * w j else 0 := by
          have hn : dd1 m = ∑ i ∈ range 208, ∑ j ∈ range 208, if i + j + 1 = m then w i * w j else 0 := sum_congr rfl fun i _ => by
            split_ifs with h
            · rw [sum_eq_single (m - (i + 1)) (fun _ _ hb => if_neg (by omega)) fun hn => (hn (Finset.mem_range.2 h.2)).elim, if_pos (by omega)]
            · exact (sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)).symm
          rw [hn]; push_cast; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp
        simp_rw [hdd, mul_sum, sum_mul]
        symm; rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
        rw [sum_comm]; refine sum_congr rfl fun j hj => ?_
        simp_rw [mul_ite, mul_zero, ite_mul, zero_mul]
        rw [sum_ite_eq, if_pos (Finset.mem_range.2 (by rw [Finset.mem_range] at hi hj; omega))]
        push_cast; unfold cc; ring
      rw [hre]
      have hD m (hm : m ∈ range 419) : 43264 / (S : ℝ) ^ 2 * (dd1 m : ℝ) ≤ 157.0192 := by
        have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by rw [S_eq]; positivity
        have hcast : (2080000 : ℝ) * (dd1 m : ℝ) ≤ 7549 * (S : ℝ) ^ 2 := by exact_mod_cast dd_ok m hm
        rw [div_mul_eq_mul_div, div_le_iff₀ hS2]; linarith
      calc _ ≤ ∑ m ∈ range 419, (157.0192 : ℝ) * Lam (x - (m : ℝ) / 208) :=
            sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hD m hm) (le_max_left _ _)
        _ = 157.0192 * (1 / 208) := by rw [← mul_sum, partition x hx.1 hx.2]
        _ = 7549 / 10000 := by norm_num
    · have : (gf ⋆ gf) x = 0 := by
        change ∫ t, gf t * gf (x - t) = 0
        have hz t : gf t * gf (x - t) = 0 := by
          by_cases h1 : gf t = 0
          · rw [h1, zero_mul]
          · by_cases h2 : gf (x - t) = 0
            · rw [h2, mul_zero]
            · have s1 := gf_support t h1; have s2 := gf_support (x - t) h2
              exact (hx ⟨by linarith [s1.1, s2.1], by linarith [s1.2, s2.2]⟩).elim
        simp [hz]
      rw [this]; norm_num
  refine le_trans (eLpNormEssSup_le_of_ae_bound hC) ?_
  change ENNReal.ofReal (7549 / 10000) ≤ ((0.7549 : NNReal) : ℝ≥0∞)
  rw [ENNReal.ofReal, ENNReal.coe_le_coe, Real.toNNReal_le_iff_le_coe, NNReal.coe_ofScientific]; norm_num
