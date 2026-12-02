import OMAStatements.S_mo_231517
import Mathlib

namespace OMA.MO231517X
open MeasureTheory Filter Real OMA.S_mo_231517
open scoped ENNReal Nat

noncomputable def L : ℝ := liouvilleNumber 2

noncomputable def R (n : ℕ) : ℝ := LiouvilleNumber.remainder 2 n

lemma bp_succ (ε : ℕ → Bool) (i : ℕ) :
    bitPrefix ε (i+1) = bitPrefix ε i + (if ε i then 2^i else 0) := by
  unfold bitPrefix; rw [Finset.sum_range_succ]

lemma bp_lt (ε : ℕ → Bool) (i : ℕ) : bitPrefix ε i < 2^i := by
  induction i with
  | zero => simp [bitPrefix]
  | succ i ih => rw [bp_succ, pow_succ]; split_ifs <;> omega

lemma bp_split (ε : ℕ → Bool) (A i : ℕ) (h : A ≤ i) :
    ∃ E, bitPrefix ε i = bitPrefix ε A + 2^A * E := by
  induction i, h using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ i hi ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨if ε i then E + 2^(i-A) else E, ?_⟩
    rw [bp_succ, hE]
    split_ifs
    · rw [mul_add, ← pow_add, Nat.add_sub_cancel' hi]; ring
    · ring

lemma cos_lip (p q : ℝ) : |cos p - cos q| ≤ |p - q| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  have h1 := abs_sin_le_one ((p+q)/2)
  have h2 := Real.abs_sin_le_abs (x := (p-q)/2)
  have h3 : |(p-q)/2| = |p-q|/2 := by rw [abs_div]; norm_num
  rw [h3] at h2
  have h4 : |(-2:ℝ)| = 2 := by norm_num
  rw [h4]
  nlinarith [mul_le_mul h1 h2 (abs_nonneg _) zero_le_one, abs_nonneg (sin ((p+q)/2)),
    abs_nonneg (sin ((p-q)/2))]

lemma R_pos (n : ℕ) : 0 < R n := LiouvilleNumber.remainder_pos (by norm_num) n

lemma R_lt (n : ℕ) : R n < 1 / (2 ^ n !) ^ n := LiouvilleNumber.remainder_lt n (by norm_num)

lemma L_split (n : ℕ) : LiouvilleNumber.partialSum 2 n + R n = L :=
  LiouvilleNumber.partialSum_add_remainder (by norm_num) n

lemma P_rat (n : ℕ) : ∃ p : ℕ, LiouvilleNumber.partialSum 2 n = p / (2:ℝ) ^ n ! := by
  obtain ⟨p, hp⟩ := LiouvilleNumber.partialSum_eq_rat (m := 2) (by norm_num) n
  exact ⟨p, by simpa using hp⟩

lemma term_bound (ε : ℕ → Bool) (x : ℝ) (n i : ℕ) (hi : n ! ≤ i) :
    |cos (2*π*(x + (bitPrefix ε i : ℝ) * L)) - cos (2*π*(x + (bitPrefix ε n ! : ℝ) * L))|
      ≤ 2*π*2^i*R n := by
  obtain ⟨E, hE⟩ := bp_split ε n ! i hi
  obtain ⟨p, hp⟩ := P_rat n
  have key : 2*π*(x + (bitPrefix ε i : ℝ) * L)
      = 2*π*(x + (bitPrefix ε n ! : ℝ) * L) + 2*π*(2^(n !)*E*R n) + ((E*p : ℕ) : ℝ) * (2*π) := by
    rw [hE, ← L_split n, hp]; push_cast; field_simp; ring
  rw [key, Real.cos_add_nat_mul_two_pi]
  refine (cos_lip _ _).trans ?_
  have hR := R_pos n
  have hK : (2:ℝ)^(n !) * E ≤ bitPrefix ε i := by rw [hE]; push_cast; linarith [(Nat.cast_nonneg (bitPrefix ε n !) : (0:ℝ) ≤ _)]
  have hK2 : (bitPrefix ε i : ℝ) < 2^i := by exact_mod_cast bp_lt ε i
  have hE0 : (0:ℝ) ≤ 2^(n !) * E := by positivity
  rw [show 2*π*(x + (bitPrefix ε n ! : ℝ) * L) + 2*π*(2^(n !)*E*R n) - 2*π*(x + (bitPrefix ε n ! : ℝ) * L)
      = 2*π*(2^(n !)*E*R n) by ring]
  rw [abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_right (hK.trans hK2.le) hR.le
  nlinarith [pi_pos]

lemma avg_bound (ε : ℕ → Bool) (x : ℝ) (n N : ℕ) (hAN : n ! ≤ N) (hN : 0 < N) :
    |weightedAverage L (fun y => cos (2*π*y)) ε x N - cos (2*π*(x + (bitPrefix ε n ! : ℝ) * L))|
      ≤ (2*(n ! : ℝ) + N * (2*π*2^N*R n)) / N := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  set g := cos (2*π*(x + (bitPrefix ε n ! : ℝ) * L))
  have hB : 0 ≤ 2*π*2^N*R n := by have := R_pos n; positivity
  have e : weightedAverage L (fun y => cos (2*π*y)) ε x N - g
      = (∑ i ∈ Finset.range N, (cos (2*π*(x + (bitPrefix ε i : ℝ) * L)) - g)) / N := by
    rw [weightedAverage]; beta_reduce
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      eq_div_iff hNr.ne', sub_mul, div_mul_cancel₀ _ hNr.ne', mul_comm g]
  rw [e, abs_div, abs_of_pos hNr]
  apply div_le_div_of_nonneg_right _ hNr.le
  calc _ ≤ ∑ i ∈ Finset.range N, |cos (2*π*(x + (bitPrefix ε i : ℝ) * L)) - g| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range n !, |cos (2*π*(x + (bitPrefix ε i : ℝ) * L)) - g|
        + ∑ i ∈ Finset.Ico n ! N, |cos (2*π*(x + (bitPrefix ε i : ℝ) * L)) - g| :=
        (Finset.sum_range_add_sum_Ico _ hAN).symm
    _ ≤ ∑ i ∈ Finset.range n !, (2:ℝ) + ∑ i ∈ Finset.Ico n ! N, (2*π*2^N*R n) := by
        gcongr with i hi i hi
        · refine (abs_sub _ _).trans ?_
          linarith [abs_cos_le_one (2*π*(x + (bitPrefix ε i : ℝ) * L)), abs_cos_le_one (2*π*(x + (bitPrefix ε n ! : ℝ) * L))]
        · rw [Finset.mem_Ico] at hi
          refine (term_bound ε x n i hi.1).trans ?_
          have h2i : (2:ℝ)^i ≤ 2^N := pow_le_pow_right₀ (by norm_num) hi.2.le
          have := mul_le_mul_of_nonneg_right h2i (R_pos n).le
          nlinarith [pi_pos]
    _ ≤ 2*(n ! : ℝ) + N * (2*π*2^N*R n) := by
        simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul]
        have : ((N - n ! : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
        nlinarith [mul_le_mul_of_nonneg_right this hB]

lemma conv (ε : ℕ → Bool) (y : ℝ)
    (hT : Tendsto (weightedAverage L (fun y => cos (2*π*y)) ε y) atTop (nhds 0)) :
    Tendsto (fun m : ℕ => cos (2*π*(y + (bitPrefix ε (Nat.factorial (m+2)) : ℝ) * L))) atTop (nhds 0) := by
  set N : ℕ → ℕ := fun m => (m+1)*(Nat.factorial (m+2))
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_id
    have := Nat.factorial_pos (m+2)
    show m ≤ (m+1)*(Nat.factorial (m+2))
    nlinarith
  have h1 := hT.comp hN
  have hbd : ∀ m : ℕ, ‖weightedAverage L (fun y => cos (2*π*y)) ε y (N m)
      - cos (2*π*(y + (bitPrefix ε (Nat.factorial (m+2)) : ℝ) * L))‖ ≤ 2 * (1 / ((m:ℝ)+1)) + 2*π * (1/2)^m := by
    intro m
    rw [Real.norm_eq_abs]
    have hA := Nat.factorial_pos (m+2)
    have hAN : (Nat.factorial (m+2)) ≤ N m := by show _ ≤ (m+1)*_; nlinarith
    refine (avg_bound ε y (m+2) (N m) hAN (by omega)).trans ?_
    have hNr : (N m : ℝ) = (m+1) * ((Nat.factorial (m+2)) : ℝ) := by simp [N]
    have hAr : (0:ℝ) < ((Nat.factorial (m+2)) : ℝ) := by exact_mod_cast hA
    rw [add_div, mul_div_cancel_left₀ _ (by positivity : (N m : ℝ) ≠ 0)]
    have hfirst : 2 * ((Nat.factorial (m+2)) : ℝ) / N m = 2 * (1 / ((m:ℝ)+1)) := by
      rw [hNr]; field_simp
    rw [hfirst]
    have hR := R_lt (m+2)
    have hpow : ((2:ℝ) ^ (Nat.factorial (m+2))) ^ (m+2) = 2 ^ (N m) * 2 ^ (Nat.factorial (m+2)) := by
      rw [← pow_mul, ← pow_add]; congr 1; simp only [N]; ring
    rw [hpow] at hR
    have h2N : (0:ℝ) < 2 ^ (N m) := by positivity
    have hlt : 2 ^ (N m) * R (m+2) < 1 / 2 ^ (Nat.factorial (m+2)) := by
      rw [lt_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hR
      nlinarith
    have hm : (m:ℕ) ≤ (Nat.factorial (m+2)) := by have := Nat.self_le_factorial (m+2); omega
    have hle : (1:ℝ) / 2 ^ (Nat.factorial (m+2)) ≤ (1/2)^m := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    nlinarith [pi_pos]
  have hlim : Tendsto (fun m : ℕ => 2 * (1 / ((m:ℝ)+1)) + 2*π * (1/2)^m) atTop (nhds 0) := by
    have a := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2:ℝ)
    have b := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (2*π)
    simpa using a.add b
  have h2 := squeeze_zero_norm hbd hlim
  have h3 := h1.sub h2
  simp only [sub_zero] at h3
  refine h3.congr (fun m => ?_)
  simp [Function.comp]

lemma cosIntZero : ∫ y in Set.Ico (0:ℝ) 1, cos (2*π*y) ∂volume = 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_mul_left (fun y => cos y) (by positivity)]
  simp [integral_cos]

end OMA.MO231517X

open MeasureTheory Filter Real OMA.S_mo_231517 OMA.MO231517X in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231517.main) := by
  intro h
  have hirr : Irrational L := by
    have := liouville_liouvilleNumber (m := 2) (by norm_num)
    simpa [L] using this.irrational
  have hper : OnePeriodic (fun y => cos (2*π*y)) := by
    intro x; simp only; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hint : IntegrableOn (fun y => cos (2*π*y)) (Set.Ico (0:ℝ) 1) :=
    ((show Continuous (fun y : ℝ => cos (2*π*y)) by fun_prop).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have H := h L hirr _ hper hint
  rw [cosIntZero] at H
  haveI : ∀ i : ℕ, IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    fun _ => ProbabilityTheory.uniformOn_isProbabilityMeasure Set.finite_univ Set.univ_nonempty
  haveI : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance
  obtain ⟨ε, hε⟩ := H.exists
  have hx' := (ae_restrict_iff' measurableSet_Ico).1 hε
  have hx'' := (measurePreserving_add_right volume (1/4:ℝ)).quasiMeasurePreserving.ae hx'
  have hall : ∀ᵐ x ∂(volume.restrict (Set.Ico (0:ℝ) (1/2))), x ∈ Set.Ico (0:ℝ) (1/2) ∧
      (x ∈ Set.Ico (0:ℝ) 1 → Tendsto (weightedAverage L (fun y => cos (2*π*y)) ε x) atTop (nhds 0)) ∧
      (x + 1/4 ∈ Set.Ico (0:ℝ) 1 → Tendsto (weightedAverage L (fun y => cos (2*π*y)) ε (x + 1/4)) atTop (nhds 0)) :=
    (ae_restrict_mem measurableSet_Ico).and (ae_restrict_of_ae (hx'.and hx''))
  haveI : NeBot (ae (volume.restrict (Set.Ico (0:ℝ) (1/2)))) := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ico]; norm_num
  obtain ⟨x, hx0, ha, hb⟩ := hall.exists
  rw [Set.mem_Ico] at hx0
  have t1 := conv ε x (ha (by constructor <;> linarith [hx0.1, hx0.2]))
  have t2 := conv ε (x + 1/4) (hb (by constructor <;> linarith [hx0.1, hx0.2]))
  have t3 := (t1.pow 2).add (t2.pow 2)
  have : ∀ m : ℕ, cos (2*π*(x + (bitPrefix ε (Nat.factorial (m+2)) : ℝ) * L)) ^ 2
      + cos (2*π*(x + 1/4 + (bitPrefix ε (Nat.factorial (m+2)) : ℝ) * L)) ^ 2 = 1 := by
    intro m
    rw [show 2*π*(x + 1/4 + (bitPrefix ε (Nat.factorial (m+2)) : ℝ) * L)
        = 2*π*(x + (bitPrefix ε (Nat.factorial (m+2)) : ℝ) * L) + π/2 by ring, Real.cos_add_pi_div_two]
    rw [neg_sq, cos_sq_add_sin_sq]
  simp only [this] at t3
  have := tendsto_nhds_unique t3 tendsto_const_nhds
  norm_num at this
