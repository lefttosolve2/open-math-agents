import OMAStatements.S_oeis_a339744
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/- Problem: OEIS A339744, Bernard Schott. Statement: Alireza Karimi.
Proof formalization: Hermes (gpt-6.2-astra), using Mathlib squarefree decomposition. -/
open OMA.S_oeis_a339744
section
private theorem bridge {k : ℕ} (hk : 0 < k) : ∃ s : ℕ, 0 < s ∧ s^2 ∣ k ∧ k ≤ rad k * s^2 := by
  obtain ⟨a,s,ha,hs,he,hf⟩ := Nat.sq_mul_squarefree_of_pos hk
  have hd : a ∣ k := he ▸ dvd_mul_left a _
  have hm := Finset.prod_dvd_prod_of_subset (f := id) _ _ (Nat.primeFactors_mono hd hk.ne')
  have hr : 0 < rad k := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hle : a ≤ rad k := by
    apply Nat.le_of_dvd hr
    simpa [rad, Nat.prod_primeFactors_of_squarefree hf] using hm
  exact ⟨s,hs,⟨a,he.symm⟩,calc k = a * s^2 := by simpa [Nat.mul_comm] using he.symm
                         _ ≤ _ := Nat.mul_le_mul_right _ hle⟩
private theorem sigmaBound (k t : ℕ) (ht : 0 < t) : ArithmeticFunction.sigma 1 k ≤ t*k + k*(k/t) := by
  rw [ArithmeticFunction.sigma_eq_sum_div]
  simp only [pow_one]
  let U := k.divisors.filter (· ≤ t)
  have hU : U ⊆ Finset.Icc 1 t := by
    intro d hd
    obtain ⟨hd,ht⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,ht⟩
  have hc : U.card ≤ t := by simpa using Finset.card_le_card hU
  calc
    _ = (∑ d ∈ U, k/d) + ∑ d ∈ k.divisors.filter (fun d => ¬d ≤ t), k/d :=
      (Finset.sum_filter_add_sum_filter_not ..).symm
    _ ≤ (∑ _d ∈ U, k) + ∑ _d ∈ k.divisors.filter (fun d => ¬d ≤ t), k/t := by
      apply Nat.add_le_add
      · exact Finset.sum_le_sum fun _ _ => Nat.div_le_self ..
      · apply Finset.sum_le_sum
        intro d hd
        exact Nat.div_le_div_left (by have := (Finset.mem_filter.mp hd).2; omega) (by omega)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply Nat.add_le_add (Nat.mul_le_mul_right _ hc)
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le ..).trans (Nat.card_divisors_le_self k)
private theorem splitTerm {k B : ℕ} (hk : isTerm k) (hB : 0 < B) : k ≤ 4*B^8 ∨ ∃ s ∈ Finset.Ioc B k, s^2 ∣ k := by
  obtain ⟨s,hs,hd,hle⟩ := bridge hk.1
  by_cases hb : s ≤ B
  · left
    let C := B^4
    let t := 2*C
    have ht : 0 < t := by dsimp [t,C]; positivity
    have h1 : k ≤ rad k * B^2 := hle.trans (by gcongr)
    have h2 := Nat.pow_le_pow_left h1 2
    have h3 := hk.2.trans_le (sigmaBound k t ht)
    have h4 : k*k < k*((t+k/t)*C) := calc
      k*k ≤ rad k ^2 * C := by dsimp [C]; nlinarith only [h2]
      _ < (t*k+k*(k/t))*C := Nat.mul_lt_mul_of_pos_right h3 (by dsimp [C]; positivity)
      _ = _ := by ring
    have h5 := Nat.lt_of_mul_lt_mul_left h4
    have h6 := Nat.div_mul_le_self k t
    dsimp [t,C] at h5 h6
    nlinarith only [h5,h6]
  · right
    exact ⟨s,Finset.mem_Ioc.mpr ⟨by omega, (by nlinarith : s ≤ s^2).trans (Nat.le_of_dvd hk.1 hd)⟩,hd⟩
private def mults (N d : ℕ) := (Finset.Icc 1 (N/d)).image (fun j => d*j)
private theorem count (N B : ℕ) (hB : 0 < B) :
    ((Finset.Icc 1 N).filter isTerm).card ≤ 4*B^8 + ∑ s ∈ Finset.Ioc B N, N/s^2 := by
  let U := (Finset.Ioc B N).biUnion (fun s => mults N (s^2))
  have hsub : (Finset.Icc 1 N).filter isTerm ⊆ Finset.Icc 1 (4*B^8) ∪ U := by
    intro k hk
    obtain ⟨hI,hk⟩ := Finset.mem_filter.mp hk
    obtain ⟨h1,hN⟩ := Finset.mem_Icc.mp hI
    rcases splitTerm hk hB with h | ⟨s,hs,j,hj⟩
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h1,h⟩)
    · obtain ⟨hb,hk'⟩ := Finset.mem_Ioc.mp hs
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨s,Finset.mem_Ioc.mpr ⟨hb,hk'.trans hN⟩,Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨?_,?_⟩,hj.symm⟩⟩
      · by_contra! hz
        simp_all
      · have hsp : 0 < s := by omega
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        calc j*s^2 = s^2*j := Nat.mul_comm ..
             _ = k := hj.symm
             _ ≤ N := hN
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ _ := by
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      apply Nat.add_le_add_left
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun s _ => ?_)
      exact (Finset.card_image_le).trans (by simp)
private theorem tailBound (X : ℕ) {B m : ℕ} (hb : 0 < B) (hm : B ≤ m) :
    (∑ s ∈ Finset.Ioc B m, (↑(X/s^2) : ℝ)) ≤ X/B - X/m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm]
    have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hu : (↑(X/(m+1)^2 : ℕ) : ℝ) ≤ (X:ℝ)/(m+1)^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self X ((m+1)^2)
    push_cast
    have hx : (0:ℝ) ≤ X := by positivity
    have hh : (X:ℝ)/(m+1)^2 ≤ X/m - X/(m+1) := by
      field_simp
      nlinarith
    linarith
theorem OMA.solution : type_of% @OMA.S_oeis_a339744.main := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨B,hB⟩ := exists_nat_gt (2/ε)
  have hb : 0 < B := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2/ε) hB)
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(4*(B:ℝ)^8)/ε)
  filter_upwards [Filter.eventually_ge_atTop (max B K)] with N hN
  have hBN := (le_max_left B K).trans hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast hb.trans_le hBN
  have hKn : (K:ℝ) ≤ N := by exact_mod_cast (le_max_right B K).trans hN
  have hcount := count N B hb
  have hc : (((Finset.Icc 1 N).filter isTerm).card : ℝ) ≤ 4*(B:ℝ)^8 + ∑ s ∈ Finset.Ioc B N, (↑(N/s^2 : ℕ) : ℝ) := by exact_mod_cast hcount
  have htail := tailBound N hb hBN
  have hsmall := (div_lt_iff₀ he).mp (hK.trans_le hKn)
  have hb' := (div_lt_iff₀ he).mp hB
  have hbR : 0 < (B:ℝ) := by exact_mod_cast hb
  have hh : (N:ℝ)/B < ε*N/2 := by
    apply (div_lt_iff₀ hbR).mpr
    nlinarith [mul_lt_mul_of_pos_right hb' hn]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hn).mpr
  have : (0:ℝ) ≤ (N:ℝ)/N := by positivity
  linarith
end
