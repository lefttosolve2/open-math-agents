import OMAStatements.S_mo_191274

/-!
Uniform eventual bounds for the registered conditional inequalities.
Statement: @marcusbuffett, PR #126894. Source: Vincenzo Oliva,
https://mathoverflow.net/questions/191274.
Independent argument: a(m)>=2^m, each rhs>=1, and logarithmic denominators tend to infinity.
-/

namespace GrowingProducts191274
open Filter Finset OMA.S_mo_191274
open scoped Topology

lemma prime_lower (i : ℕ) : (2 : ℝ) ≤ p i := by
  dsimp [p]
  exact_mod_cast (Nat.prime_nth_prime i).two_le

lemma b_positive (i : ℕ) : 0 < b i := by
  unfold b
  split <;> norm_num

lemma a_lower (m : ℕ) : (2 : ℝ) ^ m ≤ a m := by
  unfold a
  calc
    (2 : ℝ) ^ m = ∏ i ∈ range m, (2 : ℝ) := by simp
    _ ≤ ∏ i ∈ range m, p i ^ b i := by
      apply Finset.prod_le_prod
      · intros; norm_num
      · intro i hi
        have hp := prime_lower i
        exact hp.trans (le_self_pow₀ (by linarith) (Nat.ne_of_gt (b_positive i)))

lemma product_lower (m : ℕ) (j : Option ℕ) : (1 : ℝ) ≤ product m j := by
  unfold product
  apply Finset.one_le_prod
  intro i hi
  have hp := prime_lower i
  have he : b i + 1 + (if j = some i then 1 else 0) ≠ 0 := by omega
  have ht := hp.trans (le_self_pow₀ (by linarith : (1 : ℝ) ≤ p i) he)
  linarith

lemma rhs_lower (m : ℕ) (hm : 0 < m) (j : Option ℕ) : (1 : ℝ) ≤ rhs m j := by
  have hp := product_lower m j
  have hy : (product m j ^ (1 / (m : ℝ))) ^ m = product m j := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow (by linarith : 0 ≤ product m j) hm.ne'
  have ht : product m j ≤ (1 + product m j ^ (1 / (m : ℝ))) ^ m := by
    calc
      product m j = (product m j ^ (1 / (m : ℝ))) ^ m := hy.symm
      _ ≤ (1 + product m j ^ (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by linarith : 0 ≤ product m j) _) (by linarith) _
  unfold rhs
  dsimp
  exact (le_div_iff₀ (by linarith : 0 < product m j)).mpr (by simpa using ht)

lemma eventual_result (c : ℝ) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    ∀ᶠ n in atTop, ∀ q < m n - 1,
      c / Real.log (Real.log (a (m n))) < rhs (m n) none →
      c / Real.log (Real.log (a (m n)) + Real.log (p q)) < rhs (m n) (some q) ∧
      (p (m n) / (p (m n) - 1)) * c /
        Real.log (Real.log (a (m n)) + Real.log (p (m n))) < rhs (m n + 1) none := by
  have hpows : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ha : Tendsto (fun n => a (m n)) atTop atTop :=
    tendsto_atTop_mono (fun n => a_lower (m n)) (hpows.comp hm)
  have hla : Tendsto (fun n => Real.log (a (m n))) atTop atTop :=
    Real.tendsto_log_atTop.comp ha
  have hlogs : Tendsto (fun n => Real.log (Real.log (a (m n)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hla
  have hpos := hla.eventually (eventually_gt_atTop 0)
  have hd := hlogs.eventually (eventually_gt_atTop (2 * |c| + 1))
  have hmn : ∀ᶠ n in atTop, 1 ≤ m n := (tendsto_atTop.1 hm) 1
  filter_upwards [hd, hmn, hpos] with n hn hmn hpos
  intro q hq hante
  have hlog (i : ℕ) : 0 ≤ Real.log (p i) :=
    Real.log_nonneg (by linarith [prime_lower i])
  have hD : 0 < Real.log (Real.log (a (m n))) := by linarith [abs_nonneg c]
  have hmono (i : ℕ) : Real.log (Real.log (a (m n))) ≤
      Real.log (Real.log (a (m n)) + Real.log (p i)) :=
    Real.log_le_log hpos (by linarith [hlog i])
  have hden (i : ℕ) : 0 < Real.log (Real.log (a (m n)) + Real.log (p i)) :=
    lt_of_lt_of_le hD (hmono i)
  constructor
  · apply lt_of_lt_of_le _ (rhs_lower (m n) (by omega) (some q))
    apply (div_lt_one (hden q)).mpr
    linarith [hmono q, le_abs_self c, abs_nonneg c]
  · have hp := prime_lower (m n)
    have hf0 : 0 ≤ p (m n) / (p (m n) - 1) := div_nonneg (by linarith) (by linarith)
    have hf2 : p (m n) / (p (m n) - 1) ≤ 2 :=
      (div_le_iff₀ (by linarith : 0 < p (m n) - 1)).mpr (by linarith)
    have hnum : (p (m n) / (p (m n) - 1)) * c ≤ 2 * |c| := by
      calc
        _ ≤ (p (m n) / (p (m n) - 1)) * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hf0
        _ ≤ 2 * |c| := mul_le_mul_of_nonneg_right hf2 (abs_nonneg c)
    apply lt_of_lt_of_le _ (rhs_lower (m n + 1) (by omega) none)
    apply (div_lt_one (hden (m n))).mpr
    linarith [hmono (m n)]

end GrowingProducts191274

theorem OMA.solution : type_of% @OMA.S_mo_191274.main := by
  intro c m hm _ _
  exact GrowingProducts191274.eventual_result c m hm
