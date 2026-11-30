import OMAStatements.S_mo_223335
import Mathlib

namespace OMA.S_mo_223335_proof

open OMA.S_mo_223335
open scoped InnerProductSpace

private noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

private noncomputable def e (n : ℕ) : H := lp.single 2 n (1 : ℂ)

private lemma two_ne_zero_ennreal : (2 : ENNReal) ≠ 0 := by norm_num
private lemma two_toReal_pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num

private noncomputable def eval0 : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm two_ne_zero_ennreal x 0)

private noncomputable def proj0 : H →L[ℂ] H :=
  eval0.smulRight (e 0)

private lemma proj0_apply (x : H) : proj0 x = (x 0) • e 0 := rfl

private lemma proj0_apply_coord (x : H) (n : ℕ) :
    (proj0 x) n = if n = 0 then x 0 else 0 := by
  rw [proj0_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  unfold e
  by_cases hn : n = 0
  · subst hn; simp [lp.single_apply]
  · simp [lp.single_apply, hn]

private lemma proj0_norm_le (x : H) : ‖proj0 x‖ ≤ ‖x‖ := by
  rw [proj0_apply, norm_smul]
  have he : ‖e 0‖ = 1 := by
    unfold e
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
    simp
  rw [he, mul_one]
  exact lp.norm_apply_le_norm two_ne_zero_ennreal x 0

private lemma proj0_idem : proj0 * proj0 = proj0 := by
  ext x n
  change (proj0 (proj0 x)) n = (proj0 x) n
  rw [proj0_apply_coord, proj0_apply_coord, proj0_apply_coord]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private lemma inner_e0_left (y : H) : ⟪e 0, y⟫_ℂ = y 0 := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single 0]
  · unfold e
    simp [lp.single_apply]
  · intro n hn
    unfold e
    simp [lp.single_apply, hn]

private lemma inner_e0_right (x : H) : ⟪x, e 0⟫_ℂ = star (x 0) := by
  rw [← inner_conj_symm, inner_e0_left]
  rfl

private lemma proj0_selfAdjoint : IsSelfAdjoint proj0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪proj0 x, y⟫_ℂ = ⟪x, proj0 y⟫_ℂ
  rw [proj0_apply, proj0_apply, inner_smul_left, inner_smul_right, inner_e0_left, inner_e0_right]
  simp [mul_comm]

private noncomputable def U (t : ℝ) : H →L[ℂ] H :=
  1 + (Complex.exp (Complex.I * (t : ℂ)) - 1) • proj0

private lemma U_apply (t : ℝ) (x : H) :
    U t x = x + (Complex.exp (Complex.I * (t : ℂ)) - 1) • proj0 x := rfl

private lemma U_apply_coord (t : ℝ) (x : H) (n : ℕ) :
    (U t x) n = if n = 0 then Complex.exp (Complex.I * (t : ℂ)) * x 0 else x n := by
  rw [U_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    proj0_apply_coord]
  by_cases hn : n = 0
  · subst hn; simp; ring
  · simp [hn]

private lemma norm_sq_eq_tsum (y : H) : ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := by
  rw [lp.norm_eq_tsum_rpow two_toReal_pos]
  have hnn : 0 ≤ ∑' n : ℕ, ‖y n‖ ^ (2 : ℝ) := tsum_nonneg (fun _ => by positivity)
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num

private lemma U_isUnitaryGroup : IsUnitaryGroupFor proj0 U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x n
    change (U 0 x) n = x n
    rw [U_apply_coord]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  · intro s t
    ext x n
    change (U (s + t) x) n = (U s (U t x)) n
    rw [U_apply_coord, U_apply_coord]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, if_pos rfl, U_apply_coord, if_pos rfl]
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    · rw [if_neg hn, if_neg hn, U_apply_coord, if_neg hn]
  · intro t x
    have hsq : ‖U t x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_tsum (U t x), norm_sq_eq_tsum x]
      congr 1
      ext n
      rw [U_apply_coord]
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte, norm_mul]
        have hexp : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
          rw [mul_comm]
          exact Complex.norm_exp_ofReal_mul_I t
        rw [hexp, one_mul]
      · simp [hn]
    nlinarith [norm_nonneg (U t x), norm_nonneg x]
  · intro x
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) - 1)
        Complex.I 0 := by
      have hmul : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
      have hexp := hmul.cexp
      simpa using hexp.sub_const (1 : ℂ)
    have h2 : HasDerivAt (fun t : ℝ => (Complex.exp (Complex.I * (t : ℂ)) - 1) • proj0 x)
        (Complex.I • proj0 x) 0 := h1.smul_const (proj0 x)
    have h3 : HasDerivAt (fun t : ℝ => x + (Complex.exp (Complex.I * (t : ℂ)) - 1) • proj0 x)
        (0 + Complex.I • proj0 x) 0 :=
      (hasDerivAt_const (0 : ℝ) x).add h2
    rw [zero_add] at h3
    exact h3

private lemma memLp_v : Memℓp (fun n : ℕ => ((2 : ℂ)⁻¹) ^ n) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  have hterm : (fun n : ℕ => ‖((2 : ℂ)⁻¹) ^ n‖ ^ (2 : ℝ)) = fun n : ℕ => (1 / 4 : ℝ) ^ n := by
    ext n
    rw [norm_pow, norm_inv, Complex.norm_ofNat, Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hterm]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private noncomputable def v : H := ⟨fun n => ((2 : ℂ)⁻¹) ^ n, memLp_v⟩

private lemma v_apply (n : ℕ) : v n = ((2 : ℂ)⁻¹) ^ n := rfl

private noncomputable def tailSpan : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun k : ℕ => e (k + 1))

private noncomputable def D : Submodule ℂ H :=
  Submodule.span ℂ (insert v (Set.range fun k : ℕ => e (k + 1)))

private lemma tailSpan_props {w : H} (hw : w ∈ tailSpan) :
    w 0 = 0 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → w n = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      refine ⟨?_, k + 2, fun n hn => ?_⟩
      · unfold e; simp [lp.single_apply]
      · unfold e
        have hne : n ≠ k + 1 := by omega
        simp [lp.single_apply, hne]
  | zero => exact ⟨rfl, 0, fun _ _ => rfl⟩
  | add x y _ _ hx hy =>
      rcases hx with ⟨hx0, Nx, hNx⟩
      rcases hy with ⟨hy0, Ny, hNy⟩
      refine ⟨by simp [hx0, hy0], max Nx Ny, fun n hn => ?_⟩
      simp [hNx n (le_trans (le_max_left _ _) hn), hNy n (le_trans (le_max_right _ _) hn)]
  | smul c x _ hx =>
      rcases hx with ⟨hx0, Nx, hNx⟩
      refine ⟨by simp [hx0], Nx, fun n hn => ?_⟩
      simp [hNx n hn]

private lemma e0_not_mem_D : e 0 ∉ D := by
  intro he0
  unfold D at he0
  rw [Submodule.mem_span_insert] at he0
  rcases he0 with ⟨c, w, hw, heq⟩
  rcases tailSpan_props hw with ⟨hw0, N, hNw⟩
  have hc : c = 0 := by
    have hcoord := congr_arg (fun y : H => y (max N 1)) heq
    have h1 : (e 0) (max N 1) = 0 := by
      unfold e
      have hne : max N 1 ≠ 0 := by omega
      simp [lp.single_apply, hne]
    rw [h1, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v_apply,
      hNw (max N 1) (le_max_left _ _), add_zero] at hcoord
    have hpow : ((2 : ℂ)⁻¹) ^ (max N 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hcoord.symm).resolve_right hpow
  have h0 := congr_arg (fun y : H => y 0) heq
  rw [hc, zero_smul, zero_add] at h0
  have he00 : (e 0) 0 = 1 := by unfold e; simp [lp.single_apply]
  rw [he00, hw0] at h0
  exact one_ne_zero h0

private lemma lp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → H) (n : ℕ) :
    (∑ k ∈ s, f k) n = ∑ k ∈ s, (f k) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma e0_mem_closure_D : e 0 ∈ closure (D : Set H) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  let y : H := v - ∑ k ∈ Finset.range N, (((2 : ℂ)⁻¹) ^ (k + 1)) • e (k + 1)
  have hyD : y ∈ D := by
    apply Submodule.sub_mem
    · exact Submodule.subset_span (Set.mem_insert v _)
    · apply Submodule.sum_mem
      intro k _
      apply Submodule.smul_mem
      exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  refine ⟨y, hyD, ?_⟩
  rw [dist_eq_norm]
  have hcoord : ∀ n : ℕ, (e 0 - y) n = if n ≤ N then 0 else -(((2 : ℂ)⁻¹) ^ n) := by
    intro n
    have hsum : (∑ k ∈ Finset.range N, (((2 : ℂ)⁻¹) ^ (k + 1)) • e (k + 1)) n =
        if 1 ≤ n ∧ n ≤ N then ((2 : ℂ)⁻¹) ^ n else 0 := by
      rw [lp_finset_sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h1 : 1 ≤ n ∧ n ≤ N
      · rw [if_pos h1]
        rw [Finset.sum_eq_single (n - 1)]
        · have hkn : n - 1 + 1 = n := by omega
          unfold e
          rw [hkn]
          simp [lp.single_apply]
        · intro k _ hkne
          unfold e
          have hne : n ≠ k + 1 := by omega
          simp [lp.single_apply, hne]
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_range]
          omega
      · rw [if_neg h1]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range] at hk
        unfold e
        have hne : n ≠ k + 1 := by omega
        simp [lp.single_apply, hne]
    simp only [y, lp.coeFn_sub, Pi.sub_apply, hsum, v_apply]
    by_cases hn0 : n = 0
    · subst hn0
      unfold e
      simp [lp.single_apply]
    · have hge1 : 1 ≤ n := by omega
      have he0n : (e 0) n = 0 := by unfold e; simp [lp.single_apply, hn0]
      rw [he0n]
      by_cases hle : n ≤ N
      · simp [hle, hge1]
      · simp [hle]
  have hsq : ‖e 0 - y‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ N) ^ 2 := by
    rw [norm_sq_eq_tsum]
    have hfn : (fun n : ℕ => ‖(e 0 - y) n‖ ^ 2) =
        fun n : ℕ => if n ≤ N then (0 : ℝ) else (1 / 4 : ℝ) ^ n := by
      ext n
      rw [hcoord n]
      split_ifs
      · simp
      · rw [norm_neg, norm_pow, norm_inv, Complex.norm_ofNat, ← pow_mul, mul_comm, pow_mul]
        norm_num
    rw [hfn]
    have htsum : (∑' n : ℕ, if n ≤ N then (0 : ℝ) else (1 / 4 : ℝ) ^ n) =
        (1 / 4 : ℝ) ^ (N + 1) * (∑' m : ℕ, (1 / 4 : ℝ) ^ m) := by
      have hsum_range := Summable.sum_add_tsum_nat_add (N + 1)
        (f := fun n : ℕ => if n ≤ N then (0 : ℝ) else (1 / 4 : ℝ) ^ n)
        (Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> first | positivity | exact le_rfl)
          (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)))
      have hzero : (∑ i ∈ Finset.range (N + 1), if i ≤ N then (0 : ℝ) else (1 / 4 : ℝ) ^ i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [if_pos (by omega)]
      rw [hzero, zero_add] at hsum_range
      rw [← hsum_range]
      have htail : (fun m : ℕ => if m + (N + 1) ≤ N then (0 : ℝ) else (1 / 4 : ℝ) ^ (m + (N + 1))) =
          fun m : ℕ => (1 / 4 : ℝ) ^ (N + 1) * (1 / 4 : ℝ) ^ m := by
        ext m
        rw [if_neg (by omega), pow_add, mul_comm]
      rw [htail, tsum_mul_left]
    rw [htsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hpow : ((1 / 2 : ℝ) ^ N) ^ 2 = (1 / 4 : ℝ) ^ N := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hpow, pow_succ]
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ N := by positivity
    nlinarith
  have hnorm_le : ‖e 0 - y‖ ≤ (1 / 2 : ℝ) ^ N := by
    nlinarith [norm_nonneg (e 0 - y), show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]
  exact lt_of_le_of_lt hnorm_le hN

private lemma single_eq_smul_e (n : ℕ) (c : ℂ) : lp.single 2 n c = c • e n := by
  ext m
  unfold e
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : m = n
  · subst h; simp [lp.single_apply]
  · simp [lp.single_apply, h]

private lemma dense_D : Dense (D : Set H) := by
  have hcl : D.topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsum : HasSum (fun n : ℕ => (x n) • e n) x := by
      have hs := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
      simpa only [single_eq_smul_e] using hs
    have hmem : ∀ n : ℕ, (x n) • e n ∈ D.topologicalClosure := by
      intro n
      apply Submodule.smul_mem
      cases n with
      | zero => exact e0_mem_closure_D
      | succ k =>
          exact Submodule.le_topologicalClosure D
            (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩))
    have hclosed : IsClosed (D.topologicalClosure : Set H) := isClosed_closure
    exact hclosed.mem_of_tendsto hsum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun n _ => hmem n)
  intro x
  have : x ∈ D.topologicalClosure := by rw [hcl]; trivial
  exact this

private lemma D_isCore : IsCore proj0 D := by
  intro x ε hε
  obtain ⟨y, hyD, hdist⟩ := Metric.mem_closure_iff.mp (dense_D x) ε hε
  rw [dist_eq_norm] at hdist
  refine ⟨y, hyD, hdist, ?_⟩
  rw [← map_sub]
  exact lt_of_le_of_lt (proj0_norm_le (x - y)) hdist

end OMA.S_mo_223335_proof

theorem OMA.solution : type_of% @OMA.S_mo_223335.main := by
  intro hall
  obtain ⟨ε, hε, hpres⟩ :=
    hall OMA.S_mo_223335_proof.H OMA.S_mo_223335_proof.proj0
      OMA.S_mo_223335_proof.U OMA.S_mo_223335_proof.D
      OMA.S_mo_223335_proof.proj0_selfAdjoint
      OMA.S_mo_223335_proof.U_isUnitaryGroup
      OMA.S_mo_223335_proof.D_isCore
  let t : ℝ := min (ε / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hε) one_pos
  have ht_lt_eps : |t| < ε := by
    rw [abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have ht_le_one : t ≤ 1 := min_le_right _ _
  have hvD : OMA.S_mo_223335_proof.v ∈ OMA.S_mo_223335_proof.D :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hUtv : OMA.S_mo_223335_proof.U t OMA.S_mo_223335_proof.v ∈ OMA.S_mo_223335_proof.D :=
    hpres t ht_lt_eps OMA.S_mo_223335_proof.v hvD
  have hsub : OMA.S_mo_223335_proof.U t OMA.S_mo_223335_proof.v - OMA.S_mo_223335_proof.v ∈
      OMA.S_mo_223335_proof.D :=
    Submodule.sub_mem _ hUtv hvD
  have hAv : OMA.S_mo_223335_proof.proj0 OMA.S_mo_223335_proof.v = OMA.S_mo_223335_proof.e 0 := by
    rw [OMA.S_mo_223335_proof.proj0_apply, OMA.S_mo_223335_proof.v_apply]
    simp
  have hsmul : (Complex.exp (Complex.I * (t : ℂ)) - 1) • OMA.S_mo_223335_proof.e 0 ∈
      OMA.S_mo_223335_proof.D := by
    have hdiff : OMA.S_mo_223335_proof.U t OMA.S_mo_223335_proof.v - OMA.S_mo_223335_proof.v =
        (Complex.exp (Complex.I * (t : ℂ)) - 1) • OMA.S_mo_223335_proof.e 0 := by
      rw [OMA.S_mo_223335_proof.U_apply, hAv, add_sub_cancel_left]
    rwa [← hdiff]
  have hscalar_ne : Complex.exp (Complex.I * (t : ℂ)) - 1 ≠ 0 := by
    intro hzero
    have hexp1 : Complex.exp (Complex.I * (t : ℂ)) = 1 := sub_eq_zero.mp hzero
    rw [Complex.exp_eq_one_iff] at hexp1
    rcases hexp1 with ⟨n, hn⟩
    have hmul : (t : ℂ) = (n : ℂ) * (2 * Real.pi) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      calc Complex.I * (t : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = Complex.I * ((n : ℂ) * (2 * Real.pi)) := by ring
    have hreal : t = (n : ℝ) * (2 * Real.pi) := by
      exact_mod_cast hmul
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
    have hn_ge1 : (1 : ℤ) ≤ n := by
      have : (0 : ℤ) < n := by exact_mod_cast hn_pos
      omega
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    nlinarith
  have he0D : OMA.S_mo_223335_proof.e 0 ∈ OMA.S_mo_223335_proof.D := by
    have hinv := Submodule.smul_mem OMA.S_mo_223335_proof.D
      (Complex.exp (Complex.I * (t : ℂ)) - 1)⁻¹ hsmul
    rwa [smul_smul, inv_mul_cancel₀ hscalar_ne, one_smul] at hinv
  exact OMA.S_mo_223335_proof.e0_not_mem_D he0D
