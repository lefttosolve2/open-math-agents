import OMAStatements.S_mo_426874

open OMA.S_mo_426874
open MeasureTheory
open scoped NNReal ENNReal

namespace OMA.P_mo_426874

lemma integral_lower (n : ℕ) (hn : 2 ≤ n) :
    ENNReal.ofReal (((2 : ℝ) ^ (n - 1) / 8) ^ n) ≤
      diagonalIntegral n (1 / 8) (1 / 2) (1 / 2) := by
  classical
  let S : Set (Fin n → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1 / 8)
  have bounds (x : Fin n → ℝ) (hx : x ∈ S) (i : Fin n) :
      0 ≤ x i ∧ x i ≤ 1 / 8 := ⟨hx.1 i, hx.2 i⟩
  have dist (x : Fin n → ℝ) (hx : x ∈ S) (i j : Fin n) :
      |x i - x j| ≤ 1 / 8 := by
    rw [abs_le]
    have hi := bounds x hx i
    have hj := bounds x hx j
    constructor <;> linarith
  have hsub : S ⊆ neighborRegion n (1 / 2) := by
    intro x hx
    constructor
    · intro i
      have hi := bounds x hx i
      exact ⟨hi.1, by linarith [hi.2]⟩
    · intro i
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      have hab : a ≠ b := by
        intro h
        have hh := congrArg Fin.val h
        simp [a, b] at hh
      by_cases h : a = i
      · exact ⟨b, fun hb => hab (h.trans hb.symm), by linarith [dist x hx i b]⟩
      · exact ⟨a, h, by linarith [dist x hx i a]⟩
  have hval (x : Fin n → ℝ) (hx : x ∈ S) :
      integrand n (1 / 8) (1 / 2) (1 / 2) x =
        ENNReal.ofReal (((2 : ℝ) ^ (n - 1)) ^ n) := by
    unfold integrand
    congr 1
    have hf (i j : Fin n) :
        ((1 / 2 : ℝ) / min (max (1 / 8) |x i - x j|) (1 / 2)) ^
            (1 / 2 : ℝ) = 2 := by
      rw [max_eq_left (dist x hx i j), min_eq_left (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)]
      norm_num [← Real.sqrt_eq_rpow]
    simp only [hf, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hvol : volume S = (ENNReal.ofReal (1 / 8)) ^ n := by
    unfold S
    rw [Real.volume_Icc_pi]
    simp [Finset.prod_const]
  calc
    _ = ENNReal.ofReal (((2 : ℝ) ^ (n - 1)) ^ n) * volume S := by
      rw [hvol, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 8),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← mul_pow]
      ring
    _ = ∫⁻ _ in S, ENNReal.ofReal (((2 : ℝ) ^ (n - 1)) ^ n) ∂volume :=
      (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in S, integrand n (1 / 8) (1 / 2) (1 / 2) x ∂volume := by
      apply setLIntegral_mono' measurableSet_Icc
      intro x hx
      rw [hval x hx]
    _ ≤ _ := lintegral_mono_set hsub

end OMA.P_mo_426874

theorem OMA.solution : type_of% @OMA.S_mo_426874.main := by
  intro c K
  have hc : 0 ≤ (c : ℝ) := c.coe_nonneg
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (8 * ((K : ℝ) + 1) * ((c : ℝ) + 1))
    (by norm_num : (1 : ℝ) < 2)
  let n := m + 2
  have hn : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hp : (2 : ℝ) ^ m ≤ 2 ^ (n - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hbig : ((K : ℝ) + 1) * ((c : ℝ) + 1) < (2 : ℝ) ^ (n - 1) / 8 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2
    nlinarith
  have hbase : (0 : ℝ) ≤ ((K : ℝ) + 1) * ((c : ℝ) + 1) := by positivity
  have h1 : (K : ℝ) ≤ ((K : ℝ) + 1) ^ n :=
    (by linarith : (K : ℝ) ≤ (K : ℝ) + 1).trans
      (le_self_pow₀ (by linarith) hn0)
  have h2 : (c : ℝ) ^ n ≤ ((c : ℝ) + 1) ^ n := by gcongr; linarith
  have hstrict : (K : ℝ) * (c : ℝ) ^ n < ((2 : ℝ) ^ (n - 1) / 8) ^ n := by
    calc
      _ ≤ ((K : ℝ) + 1) ^ n * ((c : ℝ) + 1) ^ n := by gcongr
      _ = (((K : ℝ) + 1) * ((c : ℝ) + 1)) ^ n := by rw [mul_pow]
      _ < _ := pow_lt_pow_left₀ hbig hbase hn0
  refine ⟨n, hn, lt_of_lt_of_le ?_ (OMA.P_mo_426874.integral_lower n hn)⟩
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hstrict
