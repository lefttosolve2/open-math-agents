import OMAStatements.S_mo_88044

namespace OMA.S_mo_88044

open Polynomial MeasureTheory

/- At step j the new Hasse derivative kills all earlier polynomials
and sends the current polynomial to its nonzero leading coefficient. -/
private noncomputable def weights (P : ℕ → ℝ[X]) (j : ℕ) : ℝ[X] :=
  Nat.strongRecOn (motive := fun _ => ℝ[X]) j fun n prev =>
    C (P n).leadingCoeff⁻¹ *
      (P (n+1) - ∑ i ∈ (Finset.range n).attach,
        prev i.val (Finset.mem_range.mp i.property) * hasseDeriv i.val (P n))

private lemma weights_eq (P : ℕ → ℝ[X]) (j : ℕ) :
    weights P j = C (P j).leadingCoeff⁻¹ *
      (P (j+1) - ∑ i ∈ Finset.range j, weights P i * hasseDeriv i (P j)) := by
  rw [weights, Nat.strongRecOn_eq]
  rw [← Finset.sum_attach (Finset.range j) (fun i => weights P i * hasseDeriv i (P j))]
  rfl

private lemma weight_bound (P : ℕ → ℝ[X]) (h : ∀ i, (P i).natDegree = i) (j : ℕ) :
    (weights P j).natDegree ≤ j + 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [weights_eq]
    refine (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (max_le (h _).le ?_))
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hij := Finset.mem_range.mp hi
    have h1 := ih i hij
    have h2 := natDegree_hasseDeriv_le (P j) i
    rw [h] at h2
    exact (natDegree_mul_le).trans (by omega)

private lemma raise_basis (P : ℕ → ℝ[X]) (p : P 0 = 1) (h : ∀ i, (P i).natDegree = i)
    (N j : ℕ) (hj : j ≤ N) : raising (weights P) N (P j) = P (j+1) := by
  have hn : (P j).leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro he
    have h0 : j = 0 := by simpa [he] using (h j).symm
    rw [h0, p] at he
    exact one_ne_zero he
  have hd : hasseDeriv j (P j) = C (P j).leadingCoeff := by
    simpa only [h] using hasseDeriv_natDegree_eq_C (P j)
  unfold raising
  rw [LinearMap.sum_apply]
  change ∑ i ∈ Finset.range (N + 1), weights P i * hasseDeriv i (P j) = _
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hj)]
  have hz : ∑ i ∈ Finset.Ico (j+1) (N+1), weights P i * hasseDeriv i (P j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw [h]; exact (Finset.mem_Ico.mp hi).1),
      mul_zero]
  rw [hz, add_zero, Finset.sum_range_succ, hd, weights_eq P j, mul_right_comm,
    ← C_mul, inv_mul_cancel₀ hn, map_one, one_mul, add_sub_cancel]

section Series

open PowerSeries
open Finset.HasAntidiagonal

private lemma formal_log (F : PowerSeries ℝ) (hF : F.constantCoeff = 1) :
    ∃! K : PowerSeries ℝ, K.constantCoeff = 0 ∧
      PowerSeries.subst K (PowerSeries.exp ℝ) = F := by
  let E := PowerSeries.exp ℝ - 1
  have hE : E.constantCoeff = 0 := by simp [E, constantCoeff_exp]
  have unit : IsUnit (PowerSeries.coeff 1 E) := by simp [E, coeff_exp, PowerSeries.coeff_one]
  let L := E.substInvOfIsUnit unit
  have hl : L.constantCoeff = 0 := constantCoeff_substInvOfIsUnit E unit
  have hf : (F - 1).constantCoeff = 0 := by simp [hF]
  have hs := HasSubst.of_constantCoeff_zero' hf
  have reduce (B : PowerSeries ℝ) (hb : HasSubst B) :
      PowerSeries.subst B E = PowerSeries.subst B (PowerSeries.exp ℝ) - 1 := by
    unfold E
    rw [subst_sub hb]
    change _ - PowerSeries.subst B (PowerSeries.C (1 : ℝ)) = _
    rw [subst_C, map_one]
  refine ⟨PowerSeries.subst (F - 1) L, ⟨?_, ?_⟩, ?_⟩
  · exact constantCoeff_subst_eq_zero hf L hl
  · suffices he : PowerSeries.subst (PowerSeries.subst (F - 1) L) (PowerSeries.exp ℝ) - 1 =
        F - 1 from sub_left_inj.mp he
    have hL : HasSubst (PowerSeries.subst (F - 1) L) :=
      HasSubst.of_constantCoeff_zero' (constantCoeff_subst_eq_zero hf L hl)
    rw [← reduce _ hL,
      ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hl) hs,
      show PowerSeries.subst L E = PowerSeries.X from subst_substInvOfIsUnit_right E hE unit, subst_X hs]
  · rintro G ⟨hg, he⟩
    have sg := HasSubst.of_constantCoeff_zero' hg
    have gh : PowerSeries.subst G E = F - 1 := by rw [reduce G sg, he]
    rw [← gh, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hE) sg,
      show PowerSeries.subst E L = PowerSeries.X from subst_substInvOfIsUnit_left E hE unit, subst_X sg]

private lemma generator_pow (R : Module.End ℝ ℝ[X]) (K : PowerSeries ℝ) (m n : ℕ) :
    PowerSeries.coeff n (generator K R ^ m) =
      PowerSeries.coeff n (K ^ m) • R ^ n := by
  induction m generalizing n with
  | zero =>
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  | succ m ih =>
    rw [pow_succ, pow_succ K, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hij' : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
    rw [ih, generator, PowerSeries.coeff_mk, smul_mul_assoc, mul_smul_comm, ← pow_add, hij', mul_smul]

private lemma exp_action (K : PowerSeries ℝ) (hk : K.constantCoeff = 0)
    (R : Module.End ℝ ℝ[X]) (n : ℕ) :
    term K R n =
      PowerSeries.coeff n (PowerSeries.subst K (PowerSeries.exp ℝ)) • (R ^ n) (1 : ℝ[X]) := by
  rw [PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' hk)]
  have hs : Function.support (fun m : ℕ =>
      PowerSeries.coeff m (PowerSeries.exp ℝ) • PowerSeries.coeff n (K ^ m)) ⊆
      (Finset.range (n+1) : Set ℕ) := by
    intro m hm
    change m ∈ Finset.range (n+1)
    rw [Finset.mem_range]
    by_contra! h
    have hd := PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd
      (PowerSeries.X_dvd_iff.mpr hk) m) n h
    exact hm (by simp only [hd, smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_smul]
  unfold term
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [generator_pow, coeff_exp]
  simp [LinearMap.smul_apply, smul_smul, div_eq_mul_inv]

end Series

private lemma series_for (P : ℕ → ℝ[X]) (p : P 0 = 1) (h : ∀ i, (P i).natDegree = i)
    (c : ℕ → ℝ) (hc : c 0 = 1) : ∃! K, Expansion P (weights P) c K := by
  have h0 : (PowerSeries.mk c).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hc]
  obtain ⟨K, ⟨hk, he⟩, hu⟩ := formal_log _ h0
  refine ⟨K, ⟨hk, he, ?_⟩, fun G hg => hu G ⟨hg.1, hg.2.1⟩⟩
  intro N n hn
  rw [exp_action K hk, he, PowerSeries.coeff_mk]
  have hr : (raising (weights P) N ^ n) (1 : ℝ[X]) = P n := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih (by omega), raise_basis P p h N n (by omega)]
  rw [hr]

private lemma all_expansions (P : ℕ → ℝ[X]) (p : P 0 = 1) (h : ∀ i, (P i).natDegree = i) :
    AdmitsExpansion P := by
  refine ⟨weights P, weight_bound P h, raise_basis P p h, series_for P p h, ?_⟩
  intro μ ν _ _ hμ orth pos _hν
  have h0 : moments P μ ν 0 = 1 := by simp [moments, p]
  obtain ⟨K, hK⟩ := (series_for P p h _ h0).exists
  refine ⟨K, hK, ?_⟩
  intro N j hj
  have hterm (n : ℕ) (hn : n ∈ Finset.range (N+1)) (x : ℝ) :
      (term K (raising (weights P) N) n).eval x * (P j).eval x =
        moments P μ ν n * ((P n).eval x * (P j).eval x) := by
    rw [hK.2.2 N n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)), ← C_mul', eval_mul,
      eval_C, mul_assoc]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    · simp_rw [hterm j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
      rw [integral_const_mul, moments, div_mul_cancel₀ _ (pos j).ne']
    · intro i hi hij
      simp_rw [hterm i hi]
      rw [integral_const_mul, orth i j hij, mul_zero]
  · intro i hi
    simp_rw [hterm i hi]
    exact (hμ i j).const_mul _

end OMA.S_mo_88044

open OMA.S_mo_88044

theorem OMA.solution : type_of% @OMA.S_mo_88044.main := by
  exact ⟨all_expansions, all_expansions _ (by simp)
    (fun n => Polynomial.Chebyshev.natDegree_U_natCast ℝ n)⟩
