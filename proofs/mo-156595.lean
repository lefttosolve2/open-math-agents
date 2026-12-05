import OMAStatements.S_mo_156595
import Mathlib.Data.Nat.Choose.Cast

open Filter OMA.S_mo_156595
open scoped Topology

private lemma tb (m t s : ℕ) (hm : 0 < m) (ht : TriRep m t s) :
    |(TriCount t s : ℝ) - (Real.sqrt (2 * (m : ℝ))) ^ 3 / 6| ≤ 12 * (m : ℝ) := by
  rcases ht with ⟨hm_eq, hst⟩
  have ht2 : 2 ≤ t := by
    rcases t with _ | _ | t
    · omega
    · have : s = 0 := by omega
      subst this; simp at hm_eq; omega
    · omega
  have hT2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hS0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hST : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
  have hc2 := Nat.cast_choose_two ℝ s
  have hc3 : 6 * (t.choose 3 : ℝ) = t * (t - 1) * (t - 2) := by
    have : (t.choose 3 : ℝ) * 3 = (t.choose 2 : ℝ) * ((t - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq t 2
    rw [Nat.cast_choose_two, Nat.cast_sub ht2, Nat.cast_ofNat] at this; nlinarith only [this]
  have hmR : 2 * (m : ℝ) = t * (t - 1) + 2 * s := by
    have : (m : ℝ) = t.choose 2 + s := by exact_mod_cast hm_eq
    rw [Nat.cast_choose_two] at this; linarith only [this]
  have htc : 6 * (TriCount t s : ℝ) = t * (t - 1) * (t - 2) + 3 * (s * (s - 1)) := by
    unfold TriCount; push_cast; linarith only [hc3, hc2]
  set r : ℝ := Real.sqrt (2 * m)
  have hrl : (t : ℝ) - 1 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hrh : r ≤ t + 1 := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have h3l := pow_le_pow_left₀ (by linarith) hrl 3
  have h3h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrh 3
  have : 0 ≤ (s : ℝ) * (s - 1) := by linarith [show (0 : ℝ) ≤ s.choose 2 from Nat.cast_nonneg _]
  have : (s : ℝ) * (s - 1) ≤ t ^ 2 := by nlinarith
  have : (t : ℝ) ^ 2 ≤ 4 * m := by nlinarith
  have h6 : |6 * (TriCount t s : ℝ) - r ^ 3| ≤ 72 * (m : ℝ) := by rw [abs_le]; constructor <;> nlinarith
  rw [show |(TriCount t s : ℝ) - r ^ 3 / 6| = |6 * (TriCount t s : ℝ) - r ^ 3| / 6 by
    rw [show (TriCount t s : ℝ) - r ^ 3 / 6 = (6 * (TriCount t s : ℝ) - r ^ 3) / 6 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_156595.main := ⟨tb, fun T S hTS => Metric.tendsto_atTop.mpr fun ε hε => by
  obtain ⟨N, hN⟩ := exists_nat_gt ((6 / ε) ^ 2)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hmp : 0 < m := le_trans (le_max_right N 1) hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hmp
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_left N 1) hm
  set r : ℝ := Real.sqrt (2 * m)
  have hrp : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrs : r ^ 2 = 2 * m := Real.sq_sqrt (by linarith)
  have hrg : 6 / ε < r := by rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 / ε)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hdl : 6 / r < ε := by rw [div_lt_iff₀ hrp]; linarith [(div_lt_iff₀ hε).mp hrg]
  have hd : dist ((TriCount (T m) (S m) : ℝ) / r ^ 3) (1 / 6 : ℝ) ≤ 6 / r := by
    rw [Real.dist_eq, show (TriCount (T m) (S m) : ℝ) / r ^ 3 - 1 / 6 = ((TriCount (T m) (S m) : ℝ) - r ^ 3 / 6) / r ^ 3 by field_simp,
      abs_div, abs_of_pos (pow_pos hrp 3)]
    have := div_le_div_of_nonneg_right (tb m (T m) (S m) hmp (hTS m)) (pow_pos hrp 3).le
    rw [show 12 * (m : ℝ) / r ^ 3 = 6 / r by rw [show r ^ 3 = 2 * m * r by rw [show r ^ 3 = r ^ 2 * r by ring, hrs]]; field_simp; ring] at this
    linarith
  exact hd.trans_lt hdl⟩
