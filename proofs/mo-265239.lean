import OMAStatements.S_mo_265239

open Classical

namespace MO265239Proof

open OMA.S_mo_265239 MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

/-! ### Section 1: Pointwise and Measurable Gram–Schmidt & Parseval -/

section PointwiseGS

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private lemma inner_self_re_eq_sq (x : F) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Prefix of normalized Gram–Schmidt vectors up to index `n` (structural recursion). -/
noncomputable def gsVecPrefix (v : ℕ → F) : (n : ℕ) → Fin n → F
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    Fin.lastCases
      (let w := v n - ∑ j : Fin n, ⟪gsVecPrefix v n j, v n⟫_ℂ • gsVecPrefix v n j
       if ‖w‖ = 0 then 0 else ((‖w‖ : ℂ)⁻¹) • w)
      (gsVecPrefix v n)
      i

/-- Unnormalized Gram–Schmidt residual at step `n`. -/
noncomputable def gsRes (v : ℕ → F) (n : ℕ) : F :=
  v n - ∑ j : Fin n, ⟪gsVecPrefix v n j, v n⟫_ℂ • gsVecPrefix v n j

/-- Normalized Gram–Schmidt vector at step `n` (either `0` or unit norm). -/
noncomputable def gsVecPt (v : ℕ → F) (n : ℕ) : F :=
  if ‖gsRes v n‖ = 0 then 0 else ((‖gsRes v n‖ : ℂ)⁻¹) • gsRes v n

private lemma gsVecPrefix_castSucc (v : ℕ → F) (n : ℕ) (i : Fin n) :
    gsVecPrefix v (n + 1) i.castSucc = gsVecPrefix v n i := by
  simp [gsVecPrefix]

private lemma gsVecPrefix_eq_gsVecPt (v : ℕ → F) :
    ∀ (n : ℕ) (i : Fin n), gsVecPrefix v n i = gsVecPt v i.1
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [gsVecPrefix, Fin.lastCases_last, Fin.val_last, gsVecPt, gsRes]
    · simp only [gsVecPrefix_castSucc, Fin.val_castSucc]
      exact gsVecPrefix_eq_gsVecPt v n j

private lemma gsRes_zero (v : ℕ → F) : gsRes v 0 = v 0 := by
  simp [gsRes]

private lemma gsRes_succ (v : ℕ → F) (n : ℕ) :
    gsRes v (n + 1) =
      v (n + 1) - ∑ i ∈ Finset.range (n + 1), ⟪gsVecPt v i, v (n + 1)⟫_ℂ • gsVecPt v i := by
  unfold gsRes
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gsVecPrefix_eq_gsVecPt v (n + 1) j]

private lemma gsVecPt_norm_zero_or_one (v : ℕ → F) (n : ℕ) :
    ‖gsVecPt v n‖ = 0 ∨ ‖gsVecPt v n‖ = 1 := by
  unfold gsVecPt
  split_ifs with h
  · left; exact norm_zero
  · right
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ h

private lemma gsVecPt_inner_self (v : ℕ → F) (n : ℕ) :
    ⟪gsVecPt v n, gsVecPt v n⟫_ℂ = if gsVecPt v n = 0 then 0 else 1 := by
  split_ifs with h
  · simp [h]
  · have hn : ‖gsVecPt v n‖ = 1 := by
      rcases gsVecPt_norm_zero_or_one v n with h0 | h1
      · exact False.elim (h (norm_eq_zero.mp h0))
      · exact h1
    rw [inner_self_eq_norm_sq_to_K, hn]
    simp

private lemma gsVecPt_ortho_lt (v : ℕ → F) :
    ∀ n i, i < n → ⟪gsVecPt v i, gsVecPt v n⟫_ℂ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero i hi)
    | succ m =>
      have hres : ⟪gsVecPt v i, gsRes v (m + 1)⟫_ℂ = 0 := by
        rw [gsRes_succ, inner_sub_right, inner_sum]
        have hsum : ∑ j ∈ Finset.range (m + 1),
            ⟪gsVecPt v i, ⟪gsVecPt v j, v (m + 1)⟫_ℂ • gsVecPt v j⟫_ℂ =
            ⟪gsVecPt v i, v (m + 1)⟫_ℂ := by
          rw [Finset.sum_eq_single i]
          · rw [inner_smul_right, gsVecPt_inner_self]
            split_ifs with hz
            · simp [hz]
            · simp
          · intro j hj hji
            rw [inner_smul_right]
            have ho : ⟪gsVecPt v i, gsVecPt v j⟫_ℂ = 0 := by
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · have := ih i hi j hlt
                rw [← inner_conj_symm, this, map_zero]
              · exact ih j (Finset.mem_range.mp hj) i hgt
            simp [ho]
          · intro hi'
            exact False.elim (hi' (Finset.mem_range.mpr hi))
        rw [hsum, sub_self]
      change ⟪gsVecPt v i,
        if ‖gsRes v (m + 1)‖ = 0 then 0 else ((‖gsRes v (m + 1)‖ : ℂ)⁻¹) • gsRes v (m + 1)⟫_ℂ = 0
      split_ifs with h0
      · simp
      · rw [inner_smul_right, hres, mul_zero]

private lemma gsVecPt_ortho (v : ℕ → F) {i j : ℕ} (hij : i ≠ j) :
    ⟪gsVecPt v i, gsVecPt v j⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact gsVecPt_ortho_lt v j i hlt
  · rw [← inner_conj_symm, gsVecPt_ortho_lt v i j hgt, map_zero]

private lemma mem_span_gsVecPt (v : ℕ → F) (n : ℕ) :
    v n ∈ Submodule.span ℂ (Set.range (gsVecPt v)) := by
  have hres_mem : gsRes v n ∈ Submodule.span ℂ (Set.range (gsVecPt v)) := by
    by_cases h0 : ‖gsRes v n‖ = 0
    · rw [norm_eq_zero.mp h0]; exact Submodule.zero_mem _
    · have heq : gsRes v n = (‖gsRes v n‖ : ℂ) • gsVecPt v n := by
        unfold gsVecPt
        rw [if_neg h0, smul_smul]
        have hc : (‖gsRes v n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        rw [mul_inv_cancel₀ hc, one_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  cases n with
  | zero => rw [← gsRes_zero v]; exact hres_mem
  | succ m =>
    have hsum_mem : ∑ i ∈ Finset.range (m + 1), ⟪gsVecPt v i, v (m + 1)⟫_ℂ • gsVecPt v i ∈
        Submodule.span ℂ (Set.range (gsVecPt v)) :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hv : v (m + 1) = gsRes v (m + 1) +
        ∑ i ∈ Finset.range (m + 1), ⟪gsVecPt v i, v (m + 1)⟫_ℂ • gsVecPt v i := by
      rw [gsRes_succ, sub_add_cancel]
    rw [hv]
    exact Submodule.add_mem _ hres_mem hsum_mem

private lemma dense_span_gsVecPt (v : ℕ → F)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set F)) :
    Dense (Submodule.span ℂ (Set.range (gsVecPt v)) : Set F) := by
  have hsub : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range (gsVecPt v)) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact mem_span_gsVecPt v n
  exact hd.mono hsub

/-- An orthonormal-or-zero sequence `u : ℕ → F` with dense span. -/
structure IsOrthoBasisSeq (u : ℕ → F) : Prop where
  norm_zero_or_one : ∀ n, ‖u n‖ = 0 ∨ ‖u n‖ = 1
  ortho : ∀ {i j}, i ≠ j → ⟪u i, u j⟫_ℂ = 0
  dense_span : Dense (Submodule.span ℂ (Set.range u) : Set F)

private lemma isOrthoBasisSeq_gsVecPt (v : ℕ → F)
    (hd : Dense (Submodule.span ℂ (Set.range v) : Set F)) :
    IsOrthoBasisSeq (gsVecPt v) :=
  ⟨gsVecPt_norm_zero_or_one v, fun h => gsVecPt_ortho v h, dense_span_gsVecPt v hd⟩

private lemma IsOrthoBasisSeq.inner_self {u : ℕ → F} (hu : IsOrthoBasisSeq u) (n : ℕ) :
    ⟪u n, u n⟫_ℂ = if u n = 0 then 0 else 1 := by
  split_ifs with h
  · simp [h]
  · rcases hu.norm_zero_or_one n with h0 | h1
    · exact False.elim (h (norm_eq_zero.mp h0))
    · rw [inner_self_eq_norm_sq_to_K, h1]; simp

private lemma IsOrthoBasisSeq.norm_sum_sq {u : ℕ → F} (hu : IsOrthoBasisSeq u)
    (s : Finset ℕ) (c : ℕ → ℂ) (hc : ∀ i ∈ s, u i = 0 → c i = 0) :
    ‖∑ i ∈ s, c i • u i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have hinner : ⟪∑ i ∈ s, c i • u i, ∑ j ∈ s, c j • u j⟫_ℂ =
      ∑ i ∈ s, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, hu.inner_self]
      split_ifs with hz
      · simp [hc i hi hz]
      · rw [mul_one, RCLike.conj_mul]
        norm_cast
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, hu.ortho (Ne.symm hji), mul_zero, mul_zero]
    · intro hi'; exact False.elim (hi' hi)
  have hre := congrArg Complex.re hinner
  rw [inner_self_re_eq_sq] at hre
  simpa [← Complex.ofReal_pow] using hre

private lemma IsOrthoBasisSeq.proj_sub_inner {u : ℕ → F} (hu : IsOrthoBasisSeq u)
    (y : F) (N : ℕ) {i : ℕ} (hi : i < N) :
    ⟪u i, y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, hu.inner_self]
    split_ifs with hz
    · simp [hz]
    · simp
  · intro j _ hji
    rw [inner_smul_right, hu.ortho (Ne.symm hji), mul_zero]
  · intro hi'; exact False.elim (hi' (Finset.mem_range.mpr hi))

private lemma IsOrthoBasisSeq.proj_pythag {u : ℕ → F} (hu : IsOrthoBasisSeq u)
    (y : F) (N : ℕ) :
    ‖y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j‖ ^ 2 +
      ∑ j ∈ Finset.range N, ‖⟪u j, y⟫_ℂ‖ ^ 2 = ‖y‖ ^ 2 := by
  set p := ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j
  have hp_orth : ⟪p, y - p⟫_ℂ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_left, hu.proj_sub_inner y N (Finset.mem_range.mp hj), mul_zero]
  have hy : y = (y - p) + p := (sub_add_cancel y p).symm
  have hpy : ‖(y - p) + p‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p‖ ^ 2 := by
    have h1 : ⟪(y - p) + p, (y - p) + p⟫_ℂ = ⟪y - p, y - p⟫_ℂ + ⟪p, p⟫_ℂ := by
      rw [inner_add_left, inner_add_right, inner_add_right, hp_orth]
      have hp2 : ⟪y - p, p⟫_ℂ = 0 := by rw [← inner_conj_symm, hp_orth, map_zero]
      rw [hp2, add_zero, zero_add]
    have hre := congrArg Complex.re h1
    rw [inner_self_re_eq_sq, Complex.add_re, inner_self_re_eq_sq, inner_self_re_eq_sq] at hre
    exact hre
  have hpn : ‖p‖ ^ 2 = ∑ j ∈ Finset.range N, ‖⟪u j, y⟫_ℂ‖ ^ 2 :=
    hu.norm_sum_sq (Finset.range N) (fun j => ⟪u j, y⟫_ℂ) (fun j _ hz => by simp [hz])
  rw [← hpn, ← hpy, ← hy]

private lemma IsOrthoBasisSeq.bessel {u : ℕ → F} (hu : IsOrthoBasisSeq u) (y : F) (N : ℕ) :
    ∑ j ∈ Finset.range N, ‖⟪u j, y⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  linarith [hu.proj_pythag y N, sq_nonneg ‖y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j‖]

private lemma IsOrthoBasisSeq.proj_sub_norm_le {u : ℕ → F} (hu : IsOrthoBasisSeq u)
    (y : F) (N : ℕ) :
    ‖y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j‖ ≤ ‖y‖ := by
  have hsq : ‖y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hsum : 0 ≤ ∑ j ∈ Finset.range N, ‖⟪u j, y⟫_ℂ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hu.proj_pythag y N]
  nlinarith [norm_nonneg (y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j), norm_nonneg y]

private lemma IsOrthoBasisSeq.proj_eq_self_of_mem_span {u : ℕ → F} (hu : IsOrthoBasisSeq u)
    {w : F} (hw : w ∈ Submodule.span ℂ (Set.range u)) :
    ∃ M : ℕ, ∀ N ≥ M, ∑ j ∈ Finset.range N, ⟪u j, w⟫_ℂ • u j = w := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨k, rfl⟩
    refine ⟨k + 1, fun N hN => ?_⟩
    rw [Finset.sum_eq_single k]
    · rw [hu.inner_self]
      split_ifs with hz
      · simp [hz]
      · simp
    · intro j _ hjk
      rw [hu.ortho hjk, zero_smul]
    · intro hk
      exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN)))
  · exact ⟨0, fun N _ => by simp⟩
  · rintro a b _ _ ⟨Ma, hMa⟩ ⟨Mb, hMb⟩
    refine ⟨max Ma Mb, fun N hN => ?_⟩
    simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [hMa N (le_trans (le_max_left _ _) hN), hMb N (le_trans (le_max_right _ _) hN)]
  · rintro c a _ ⟨Ma, hMa⟩
    refine ⟨Ma, fun N hN => ?_⟩
    simp_rw [inner_smul_right, mul_smul, ← Finset.smul_sum]
    rw [hMa N hN]

private lemma IsOrthoBasisSeq.proj_tendsto {u : ℕ → F} (hu : IsOrthoBasisSeq u) (y : F) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w, hw_mem, hdist⟩ := Metric.mem_closure_iff.mp (hu.dense_span y) ε hε
  obtain ⟨M, hM⟩ := hu.proj_eq_self_of_mem_span hw_mem
  refine ⟨M, fun N hN => ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hlin : ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j - w =
      ∑ j ∈ Finset.range N, ⟪u j, y - w⟫_ℂ • u j := by
    calc ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j - w
        = ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j - ∑ j ∈ Finset.range N, ⟪u j, w⟫_ℂ • u j := by
          rw [hM N hN]
      _ = ∑ j ∈ Finset.range N, (⟪u j, y⟫_ℂ • u j - ⟪u j, w⟫_ℂ • u j) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ j ∈ Finset.range N, ⟪u j, y - w⟫_ℂ • u j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_sub_right, sub_smul]
  have hsub : y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j =
      (y - w) - ∑ j ∈ Finset.range N, ⟪u j, y - w⟫_ℂ • u j := by
    rw [← hlin]; abel
  rw [hsub]
  calc ‖(y - w) - ∑ j ∈ Finset.range N, ⟪u j, y - w⟫_ℂ • u j‖
      ≤ ‖y - w‖ := hu.proj_sub_norm_le (y - w) N
    _ = dist y w := (dist_eq_norm y w).symm
    _ < ε := hdist

private lemma IsOrthoBasisSeq.parseval_inner {u : ℕ → F} (hu : IsOrthoBasisSeq u)
    (y₁ y₂ : F) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, starRingEnd ℂ ⟪u j, y₁⟫_ℂ * ⟪u j, y₂⟫_ℂ)
      atTop (𝓝 ⟪y₁, y₂⟫_ℂ) := by
  have hcont : Continuous (fun z : F => ⟪z, y₂⟫_ℂ) := continuous_id.inner continuous_const
  have ht := (hcont.tendsto y₁).comp (hu.proj_tendsto y₁)
  refine ht.congr fun N => ?_
  simp only [Function.comp_apply, sum_inner, inner_smul_left]

private lemma IsOrthoBasisSeq.parseval_hasSum {u : ℕ → F} (hu : IsOrthoBasisSeq u) (y : F) :
    HasSum (fun j => ‖⟪u j, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => sq_nonneg _)]
  have h0 : Tendsto (fun N => ‖y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j‖ ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := y)).sub (hu.proj_tendsto y)
      rwa [sub_self] at hsub
    simpa using (h1.norm.pow 2)
  have h2 : Tendsto (fun N => ‖y‖ ^ 2 - ‖y - ∑ j ∈ Finset.range N, ⟪u j, y⟫_ℂ • u j‖ ^ 2)
      atTop (𝓝 (‖y‖ ^ 2 - 0)) := tendsto_const_nhds.sub h0
  rw [sub_zero] at h2
  refine h2.congr fun N => ?_
  linarith [hu.proj_pythag y N]

private lemma IsOrthoBasisSeq.reconstruct [CompleteSpace F] {u : ℕ → F} (hu : IsOrthoBasisSeq u)
    (c : lp (fun _ : ℕ => ℂ) 2) (hc : ∀ n, u n = 0 → (c : ℕ → ℂ) n = 0) :
    ∃ y : F, (∀ n, ⟪u n, y⟫_ℂ = (c : ℕ → ℂ) n) ∧ ‖y‖ = ‖c‖ := by
  have hsum : Summable (fun n : ℕ => ‖(c : ℕ → ℂ) n‖ ^ 2) := by
    have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp c.2
    simpa [Real.rpow_two] using hm
  have hcauchy : CauchySeq (fun N => ∑ i ∈ Finset.range N, (c : ℕ → ℂ) i • u i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun N => ∑ i ∈ Finset.range N, ‖(c : ℕ → ℂ) i‖ ^ 2)
        atTop (𝓝 (∑' i, ‖(c : ℕ → ℂ) i‖ ^ 2)) := hsum.hasSum.tendsto_sum_nat
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨M, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm]
    have hdiff : ∑ i ∈ Finset.range n, (c : ℕ → ℂ) i • u i -
        ∑ i ∈ Finset.range m, (c : ℕ → ℂ) i • u i =
        ∑ i ∈ Finset.Ico m n, (c : ℕ → ℂ) i • u i := by
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    rw [norm_sub_rev, hdiff]
    have hsq : ‖∑ i ∈ Finset.Ico m n, (c : ℕ → ℂ) i • u i‖ ^ 2 =
        ∑ i ∈ Finset.Ico m n, ‖(c : ℕ → ℂ) i‖ ^ 2 :=
      hu.norm_sum_sq (Finset.Ico m n) (fun i => (c : ℕ → ℂ) i) (fun i _ hz => hc i hz)
    have hdist_sum : ∑ i ∈ Finset.Ico m n, ‖(c : ℕ → ℂ) i‖ ^ 2 < ε ^ 2 := by
      have hd := hM n hn m hm
      rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hd
      exact hd
    have hsq_lt : ‖∑ i ∈ Finset.Ico m n, (c : ℕ → ℂ) i • u i‖ ^ 2 < ε ^ 2 := by
      rw [hsq]; exact hdist_sum
    nlinarith [norm_nonneg (∑ i ∈ Finset.Ico m n, (c : ℕ → ℂ) i • u i)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcoord : ∀ k, ⟪u k, y⟫_ℂ = (c : ℕ → ℂ) k := by
    intro k
    have hcont : Continuous (fun z : F => ⟪u k, z⟫_ℂ) := continuous_const.inner continuous_id
    have ht1 := (hcont.tendsto y).comp hy
    have ht2 : Tendsto (fun N => ⟪u k, ∑ i ∈ Finset.range N, (c : ℕ → ℂ) i • u i⟫_ℂ)
        atTop (𝓝 ((c : ℕ → ℂ) k)) := by
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN => ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_right, hu.inner_self]
        split_ifs with hz
        · simp [hc k hz]
        · simp
      · intro i _ hik
        rw [inner_smul_right, hu.ortho (Ne.symm hik), mul_zero]
      · intro hk'
        exact False.elim (hk' (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN)))
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨y, hcoord, ?_⟩
  have hnsq : ‖y‖ ^ 2 = ‖c‖ ^ 2 := by
    have h1 : ‖y‖ ^ 2 = ∑' i, ‖⟪u i, y⟫_ℂ‖ ^ 2 := (hu.parseval_hasSum y).tsum_eq.symm
    have h2 : ‖c‖ ^ 2 = ∑' i, ‖(c : ℕ → ℂ) i‖ ^ 2 := by
      have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
      simpa [Real.rpow_two] using hr
    rw [h1, h2]
    exact tsum_congr fun i => by rw [hcoord i]
  nlinarith [norm_nonneg y, norm_nonneg c]

end PointwiseGS

section MeasurableGS

variable {X : Type} [MeasurableSpace X]
variable {fiber : X → Type}
variable [∀ x, NormedAddCommGroup (fiber x)]
variable [∀ x, InnerProductSpace ℂ (fiber x)]

/-- Measurable Gram–Schmidt basis sequence associated to a sequence of sections `e`. -/
noncomputable def gsVec (e : ℕ → ∀ x, fiber x) (n : ℕ) (x : X) : fiber x :=
  gsVecPt (fun k => e k x) n

private lemma measurable_gsRes_inner_of_measurable (e : ℕ → ∀ x, fiber x)
    (he : ∀ m k, Measurable (fun x => ⟪e m x, e k x⟫_ℂ)) :
    ∀ n, (∀ k, Measurable (fun x => ⟪gsVec e n x, e k x⟫_ℂ)) ∧
      Measurable (fun x => ‖gsRes (fun k => e k x) n‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hnorm : Measurable (fun x => ‖gsRes (fun k => e k x) n‖) := by
      cases n with
      | zero =>
        have heq : (fun x => ‖gsRes (fun k => e k x) 0‖) =
            fun x => Real.sqrt (⟪e 0 x, e 0 x⟫_ℂ).re := by
          ext x
          rw [gsRes_zero, inner_self_re_eq_sq, Real.sqrt_sq (norm_nonneg _)]
        rw [heq]
        exact (Complex.continuous_re.measurable.comp (he 0 0)).sqrt
      | succ m =>
        have heq : (fun x => ‖gsRes (fun k => e k x) (m + 1)‖) =
            fun x => Real.sqrt ((⟪e (m + 1) x, e (m + 1) x⟫_ℂ).re -
              ∑ i ∈ Finset.range (m + 1), ‖⟪gsVec e i x, e (m + 1) x⟫_ℂ‖ ^ 2) := by
          ext x
          have horth : ∀ i < m + 1, ⟪gsVec e i x, gsRes (fun k => e k x) (m + 1)⟫_ℂ = 0 := by
            intro i hi
            change ⟪gsVecPt (fun k => e k x) i, gsRes (fun k => e k x) (m + 1)⟫_ℂ = 0
            rw [gsRes_succ, inner_sub_right, inner_sum, Finset.sum_eq_single i]
            · rw [inner_smul_right, gsVecPt_inner_self]
              split_ifs with hz
              · simp [hz]
              · simp
            · intro j _ hji
              rw [inner_smul_right, gsVecPt_ortho _ (Ne.symm hji), mul_zero]
            · intro hi'; exact False.elim (hi' (Finset.mem_range.mpr hi))
          set w := gsRes (fun k => e k x) (m + 1)
          set p := ∑ i ∈ Finset.range (m + 1), ⟪gsVec e i x, e (m + 1) x⟫_ℂ • gsVec e i x
          have hpw : ⟪p, w⟫_ℂ = 0 := by
            rw [sum_inner]
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [inner_smul_left, horth i (Finset.mem_range.mp hi), mul_zero]
          have he_eq : e (m + 1) x = w + p := by
            have hw_def : w = e (m + 1) x - p := gsRes_succ (fun k => e k x) m
            rw [hw_def]; abel
          have hpy : ‖e (m + 1) x‖ ^ 2 = ‖w‖ ^ 2 + ‖p‖ ^ 2 := by
            have h1 : ⟪w + p, w + p⟫_ℂ = ⟪w, w⟫_ℂ + ⟪p, p⟫_ℂ := by
              rw [inner_add_left, inner_add_right, inner_add_right, hpw]
              have hwp : ⟪w, p⟫_ℂ = 0 := by rw [← inner_conj_symm, hpw, map_zero]
              rw [hwp, add_zero, zero_add]
            rw [he_eq]
            have hre := congrArg Complex.re h1
            rw [inner_self_re_eq_sq, Complex.add_re,
              inner_self_re_eq_sq, inner_self_re_eq_sq] at hre
            exact hre
          have hpn : ‖p‖ ^ 2 =
              ∑ i ∈ Finset.range (m + 1), ‖⟪gsVec e i x, e (m + 1) x⟫_ℂ‖ ^ 2 := by
            have h1 : ⟪p, p⟫_ℂ =
                ∑ i ∈ Finset.range (m + 1), ((‖⟪gsVec e i x, e (m + 1) x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              rw [sum_inner]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [inner_sum, Finset.sum_eq_single i]
              · rw [inner_smul_left, inner_smul_right]
                have hself : ⟪gsVec e i x, gsVec e i x⟫_ℂ =
                    if gsVec e i x = 0 then 0 else 1 := gsVecPt_inner_self (fun k => e k x) i
                rw [hself]
                split_ifs with hz
                · simp [hz]
                · rw [mul_one, RCLike.conj_mul]; norm_cast
              · intro j _ hji
                rw [inner_smul_left, inner_smul_right]
                have ho : ⟪gsVec e i x, gsVec e j x⟫_ℂ = 0 :=
                  gsVecPt_ortho (fun k => e k x) (Ne.symm hji)
                rw [ho, mul_zero, mul_zero]
              · intro hi'; exact False.elim (hi' hi)
            have hre := congrArg Complex.re h1
            rw [inner_self_re_eq_sq] at hre
            simpa [← Complex.ofReal_pow] using hre
          have hwsq : ‖w‖ ^ 2 = (⟪e (m + 1) x, e (m + 1) x⟫_ℂ).re -
              ∑ i ∈ Finset.range (m + 1), ‖⟪gsVec e i x, e (m + 1) x⟫_ℂ‖ ^ 2 := by
            rw [inner_self_re_eq_sq, ← hpn]; linarith
          rw [← hwsq, Real.sqrt_sq (norm_nonneg _)]
        rw [heq]
        refine Measurable.sqrt ?_
        refine (Complex.continuous_re.measurable.comp (he (m + 1) (m + 1))).sub ?_
        refine Finset.measurable_sum _ fun i hi => ?_
        exact ((ih i (Finset.mem_range.mp hi)).1 (m + 1)).norm.pow_const 2
    refine ⟨?_, hnorm⟩
    intro k
    have hres_inner : Measurable (fun x => ⟪gsRes (fun j => e j x) n, e k x⟫_ℂ) := by
      cases n with
      | zero =>
        simpa only [gsRes_zero] using he 0 k
      | succ m =>
        have heq : (fun x => ⟪gsRes (fun j => e j x) (m + 1), e k x⟫_ℂ) =
            fun x => ⟪e (m + 1) x, e k x⟫_ℂ -
              ∑ i ∈ Finset.range (m + 1),
                starRingEnd ℂ ⟪gsVec e i x, e (m + 1) x⟫_ℂ * ⟪gsVec e i x, e k x⟫_ℂ := by
          ext x
          rw [gsRes_succ, inner_sub_left, sum_inner]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_left]
          rfl
        rw [heq]
        refine (he (m + 1) k).sub (Finset.measurable_sum _ fun i hi => ?_)
        exact (Complex.continuous_conj.measurable.comp
          ((ih i (Finset.mem_range.mp hi)).1 (m + 1))).mul ((ih i (Finset.mem_range.mp hi)).1 k)
    have hvec : (fun x => ⟪gsVec e n x, e k x⟫_ℂ) =
        fun x => if ‖gsRes (fun j => e j x) n‖ = 0 then 0 else
          ((‖gsRes (fun j => e j x) n‖ : ℂ)⁻¹) * ⟪gsRes (fun j => e j x) n, e k x⟫_ℂ := by
      ext x
      unfold gsVec gsVecPt
      split_ifs with h0
      · simp
      · rw [inner_smul_left]; simp
    rw [hvec]
    exact Measurable.ite (measurableSet_eq_fun hnorm measurable_const) measurable_const
      (((Complex.continuous_ofReal.measurable.comp hnorm).inv).mul hres_inner)

private lemma measurable_gsVec_inner (e : ℕ → ∀ x, fiber x)
    (he : ∀ m k, Measurable (fun x => ⟪e m x, e k x⟫_ℂ))
    {ζ : ∀ x, fiber x} (hζ : ∀ k, Measurable (fun x => ⟪e k x, ζ x⟫_ℂ)) :
    ∀ n, Measurable (fun x => ⟪gsVec e n x, ζ x⟫_ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hnorm := (measurable_gsRes_inner_of_measurable e he n).2
    have hres_inner : Measurable (fun x => ⟪gsRes (fun j => e j x) n, ζ x⟫_ℂ) := by
      cases n with
      | zero => simpa only [gsRes_zero] using hζ 0
      | succ m =>
        have heq : (fun x => ⟪gsRes (fun j => e j x) (m + 1), ζ x⟫_ℂ) =
            fun x => ⟪e (m + 1) x, ζ x⟫_ℂ -
              ∑ i ∈ Finset.range (m + 1),
                starRingEnd ℂ ⟪gsVec e i x, e (m + 1) x⟫_ℂ * ⟪gsVec e i x, ζ x⟫_ℂ := by
          ext x
          rw [gsRes_succ, inner_sub_left, sum_inner]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_left]
          rfl
        rw [heq]
        refine (hζ (m + 1)).sub (Finset.measurable_sum _ fun i hi => ?_)
        exact (Complex.continuous_conj.measurable.comp
          ((measurable_gsRes_inner_of_measurable e he i).1 (m + 1))).mul
          (ih i (Finset.mem_range.mp hi))
    have hvec : (fun x => ⟪gsVec e n x, ζ x⟫_ℂ) =
        fun x => if ‖gsRes (fun j => e j x) n‖ = 0 then 0 else
          ((‖gsRes (fun j => e j x) n‖ : ℂ)⁻¹) * ⟪gsRes (fun j => e j x) n, ζ x⟫_ℂ := by
      ext x
      unfold gsVec gsVecPt
      split_ifs with h0
      · simp
      · rw [inner_smul_left]; simp
    rw [hvec]
    exact Measurable.ite (measurableSet_eq_fun hnorm measurable_const) measurable_const
      (((Complex.continuous_ofReal.measurable.comp hnorm).inv).mul hres_inner)

private lemma measurableSet_gsVec_eq_zero (e : ℕ → ∀ x, fiber x)
    (he : ∀ m k, Measurable (fun x => ⟪e m x, e k x⟫_ℂ)) (n : ℕ) :
    MeasurableSet {x : X | gsVec e n x = 0} := by
  have hnorm := (measurable_gsRes_inner_of_measurable e he n).2
  have heq : {x : X | gsVec e n x = 0} = {x : X | ‖gsRes (fun j => e j x) n‖ = 0} := by
    ext x
    change gsVec e n x = 0 ↔ ‖gsRes (fun j => e j x) n‖ = 0
    unfold gsVec gsVecPt
    split_ifs with h0
    · simp [h0]
    · simp only [smul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero, h0, false_or]
      exact ⟨fun h => h0 (by simp [h]), False.elim⟩
  rw [heq]
  exact measurableSet_eq_fun hnorm measurable_const

private lemma isMeasurableField_of_fundamentalSeq [∀ x, CompleteSpace (fiber x)]
    (isMeas : (∀ x, fiber x) → Prop)
    (e : ℕ → ∀ x, fiber x)
    (he_inner : ∀ m k, Measurable (fun x => ⟪e m x, e k x⟫_ℂ))
    (he_dense : ∀ x, Dense (Submodule.span ℂ (Set.range (fun n => e n x)) : Set (fiber x)))
    (hisMeas_iff : ∀ ζ, isMeas ζ ↔ ∀ k, Measurable (fun x => ⟪e k x, ζ x⟫_ℂ)) :
    IsMeasurableField fiber isMeas := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hisMeas_iff]; intro k; simp [measurable_const]
  · intro ξ η hξ hη
    rw [hisMeas_iff] at hξ hη ⊢
    intro k
    have heq : (fun x => ⟪e k x, ξ x + η x⟫_ℂ) =
        fun x => ⟪e k x, ξ x⟫_ℂ + ⟪e k x, η x⟫_ℂ := by
      ext x; exact inner_add_right _ _ _
    rw [heq]
    exact (hξ k).add (hη k)
  · intro c ξ hξ
    rw [hisMeas_iff] at hξ ⊢
    intro k
    have heq : (fun x => ⟪e k x, c • ξ x⟫_ℂ) =
        fun x => c * ⟪e k x, ξ x⟫_ℂ := by
      ext x; exact inner_smul_right _ _ _
    rw [heq]
    exact measurable_const.mul (hξ k)
  · intro ξ η hξ hη
    rw [hisMeas_iff] at hξ hη
    have huξ := measurable_gsVec_inner e he_inner hξ
    have huη := measurable_gsVec_inner e he_inner hη
    refine measurable_of_tendsto_metrizable
      (f := fun N x => ∑ j ∈ Finset.range N,
        starRingEnd ℂ ⟪gsVec e j x, ξ x⟫_ℂ * ⟪gsVec e j x, η x⟫_ℂ)
      (fun N => Finset.measurable_sum _ fun j _ =>
        (Complex.continuous_conj.measurable.comp (huξ j)).mul (huη j))
      (tendsto_pi_nhds.mpr fun x =>
        (isOrthoBasisSeq_gsVecPt (fun k => e k x) (he_dense x)).parseval_inner (ξ x) (η x))
  · intro ζ hζ
    rw [hisMeas_iff]
    intro k
    exact hζ (e k) ((hisMeas_iff (e k)).mpr (fun m => he_inner m k))
  · exact ⟨e, fun n => (hisMeas_iff (e n)).mpr (fun m => he_inner m n), he_dense⟩

end MeasurableGS

/-! ### Section 2: Direct Integral Hilbert Space Existence & Uniqueness -/

section DirectIntegralConstruction

noncomputable abbrev Ell2 := lp (fun _ : ℕ => ℂ) 2

private lemma continuous_ell2_apply (n : ℕ) : Continuous (fun c : Ell2 => (c : ℕ → ℂ) n) := by
  have hlip : LipschitzWith 1 (fun c : Ell2 => (c : ℕ → ℂ) n) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x - y) n
    simpa [lp.coeFn_sub] using h
  exact hlip.continuous

section Coords

variable {X : Type}
variable {fiber : X → Type}
variable [∀ x, NormedAddCommGroup (fiber x)]
variable [∀ x, InnerProductSpace ℂ (fiber x)]

private lemma memℓp_coords {u : ℕ → ∀ x, fiber x}
    (hu : ∀ x, IsOrthoBasisSeq (fun n => u n x))
    (ξ : ∀ x, fiber x) (x : X) :
    Memℓp (fun n => ⟪u n x, ξ x⟫_ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa [Real.rpow_two] using ((hu x).parseval_hasSum (ξ x)).summable

noncomputable def toEll2 {u : ℕ → ∀ x, fiber x}
    (hu : ∀ x, IsOrthoBasisSeq (fun n => u n x))
    (ξ : ∀ x, fiber x) (x : X) : Ell2 :=
  ⟨fun n => ⟪u n x, ξ x⟫_ℂ, memℓp_coords hu ξ x⟩

private lemma norm_toEll2 {u : ℕ → ∀ x, fiber x}
    (hu : ∀ x, IsOrthoBasisSeq (fun n => u n x))
    (ξ : ∀ x, fiber x) (x : X) :
    ‖toEll2 hu ξ x‖ = ‖ξ x‖ := by
  have hsq : ‖toEll2 hu ξ x‖ ^ 2 = ‖ξ x‖ ^ 2 := by
    have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (toEll2 hu ξ x)
    have hr2 : ‖toEll2 hu ξ x‖ ^ 2 = ∑' i : ℕ, ‖⟪u i x, ξ x⟫_ℂ‖ ^ 2 := by
      simpa [Real.rpow_two, toEll2] using hr
    exact hr2.trans ((hu x).parseval_hasSum (ξ x)).tsum_eq
  nlinarith [norm_nonneg (toEll2 hu ξ x), norm_nonneg (ξ x)]

private lemma inner_toEll2 {u : ℕ → ∀ x, fiber x}
    (hu : ∀ x, IsOrthoBasisSeq (fun n => u n x))
    (ξ η : ∀ x, fiber x) (x : X) :
    ⟪toEll2 hu ξ x, toEll2 hu η x⟫_ℂ = ⟪ξ x, η x⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ n : ℕ, ⟪(toEll2 hu ξ x : ℕ → ℂ) n, (toEll2 hu η x : ℕ → ℂ) n⟫_ℂ =
      starRingEnd ℂ ⟪u n x, ξ x⟫_ℂ * ⟪u n x, η x⟫_ℂ := by
    intro n
    change ⟪⟪u n x, ξ x⟫_ℂ, ⟪u n x, η x⟫_ℂ⟫_ℂ = _
    rw [RCLike.inner_apply, mul_comm]
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ => starRingEnd ℂ ⟪u n x, ξ x⟫_ℂ * ⟪u n x, η x⟫_ℂ) := by
    have h1 := ((hu x).parseval_hasSum (ξ x)).summable
    have h2 := ((hu x).parseval_hasSum (η x)).summable
    refine Summable.of_norm_bounded
      (g := fun n => (‖⟪u n x, ξ x⟫_ℂ‖ ^ 2 + ‖⟪u n x, η x⟫_ℂ‖ ^ 2) / 2)
      ((h1.add h2).div_const 2) fun n => ?_
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖⟪u n x, ξ x⟫_ℂ‖ - ‖⟪u n x, η x⟫_ℂ‖)]
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ((hu x).parseval_inner (ξ x) (η x))

end Coords

variable {X : Type} [MeasurableSpace X]
variable {fiber : X → Type}
variable [∀ x, NormedAddCommGroup (fiber x)]
variable [∀ x, InnerProductSpace ℂ (fiber x)]

private lemma stronglyMeasurable_toEll2 {u : ℕ → ∀ x, fiber x}
    (hu : ∀ x, IsOrthoBasisSeq (fun n => u n x))
    {ξ : ∀ x, fiber x} (hξ : ∀ n, Measurable (fun x => ⟪u n x, ξ x⟫_ℂ)) :
    StronglyMeasurable (toEll2 hu ξ) := by
  let approx : ℕ → X → Ell2 := fun N x =>
    ∑ i ∈ Finset.range N, ⟪u i x, ξ x⟫_ℂ • lp.single 2 i (1 : ℂ)
  have hmeas : ∀ N, StronglyMeasurable (approx N) := fun N =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (hξ i).stronglyMeasurable.smul stronglyMeasurable_const
  refine stronglyMeasurable_of_tendsto atTop hmeas (tendsto_pi_nhds.mpr fun x => ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum := ((hu x).parseval_hasSum (ξ x)).tendsto_sum_nat
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsum (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨M, fun N hN => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hsq : ‖toEll2 hu ξ x - approx N x‖ ^ 2 =
      ‖ξ x‖ ^ 2 - ∑ i ∈ Finset.range N, ‖⟪u i x, ξ x⟫_ℂ‖ ^ 2 := by
    have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (toEll2 hu ξ x - approx N x)
    have hcoeff : ∀ n : ℕ, ((toEll2 hu ξ x - approx N x : Ell2) : ℕ → ℂ) n =
        if n < N then 0 else ⟪u n x, ξ x⟫_ℂ := by
      intro n
      simp only [approx, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
        lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
      by_cases hn : n < N
      · rw [if_pos hn, Finset.sum_eq_single n]
        · simp [toEll2]
        · intro i _ hin; simp [hin]
        · intro hn'; exact False.elim (hn' (Finset.mem_range.mpr hn))
      · rw [if_neg hn, Finset.sum_eq_zero]
        · simp [toEll2]
        · intro i hi
          have hin : i ≠ n := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) (not_lt.mp hn))
          simp [hin]
    have hsplit : ∑' n : ℕ, ‖((toEll2 hu ξ x - approx N x : Ell2) : ℕ → ℂ) n‖ ^ 2 +
        ∑ i ∈ Finset.range N, ‖⟪u i x, ξ x⟫_ℂ‖ ^ 2 = ‖ξ x‖ ^ 2 := by
      have hsumm := ((hu x).parseval_hasSum (ξ x)).summable
      rw [← ((hu x).parseval_hasSum (ξ x)).tsum_eq, ← hsumm.sum_add_tsum_nat_add N, add_comm]
      congr 1
      have hite : (fun n : ℕ => ‖((toEll2 hu ξ x - approx N x : Ell2) : ℕ → ℂ) n‖ ^ 2) =
          fun n => if n < N then 0 else ‖⟪u n x, ξ x⟫_ℂ‖ ^ 2 := by
        ext n; rw [hcoeff n]; split_ifs <;> simp
      rw [hite]
      have hsum_ite : Summable (fun n : ℕ => if n < N then (0 : ℝ) else ‖⟪u n x, ξ x⟫_ℂ‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsumm
      rw [← hsum_ite.sum_add_tsum_nat_add N]
      have hzero : ∑ i ∈ Finset.range N,
          (if i < N then (0 : ℝ) else ‖⟪u i x, ξ x⟫_ℂ‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
      rw [hzero, zero_add]
      refine tsum_congr fun k => ?_
      rw [if_neg (by omega)]
    have hr2 : ‖toEll2 hu ξ x - approx N x‖ ^ 2 =
        ∑' n : ℕ, ‖((toEll2 hu ξ x - approx N x : Ell2) : ℕ → ℂ) n‖ ^ 2 := by
      simpa [Real.rpow_two] using hr
    linarith
  have hlt : ‖toEll2 hu ξ x - approx N x‖ ^ 2 < ε ^ 2 := by
    have hd := hM N hN
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg] at hd
    · linarith
    · linarith [(hu x).bessel (ξ x) N]
  nlinarith [norm_nonneg (toEll2 hu ξ x - approx N x)]

private lemma memLp_toEll2 {μ : Measure X}
    {u : ℕ → ∀ x, fiber x}
    (hu : ∀ x, IsOrthoBasisSeq (fun n => u n x))
    {ξ : ∀ x, fiber x}
    (hξ_meas : ∀ n, Measurable (fun x => ⟪u n x, ξ x⟫_ℂ))
    (hξ_sq : ∫⁻ x, ENNReal.ofReal (‖ξ x‖ ^ 2) ∂μ < ⊤) :
    MemLp (toEll2 hu ξ) 2 μ := by
  refine ⟨(stronglyMeasurable_toEll2 hu hξ_meas).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have hlt : ∫⁻ x, ‖toEll2 hu ξ x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ < ⊤ := by
    have heq : (fun x => ‖toEll2 hu ξ x‖ₑ ^ (2 : ℝ≥0∞).toReal) =
        fun x => ENNReal.ofReal (‖ξ x‖ ^ 2) := by
      ext x
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
        norm_toEll2, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [heq]
    exact hξ_sq
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne

lemma exists_directIntegral [∀ x, CompleteSpace (fiber x)]
    (isMeas : (∀ x, fiber x) → Prop)
    (hF : IsMeasurableField fiber isMeas) (μ : Measure X) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (q : (∀ x, fiber x) → E),
      IsDirectIntegral fiber isMeas μ E q := by
  rcases hF with ⟨_, hadd, hsmul, hinner, hmax, e, he_meas, he_dense⟩
  have he_inner : ∀ m k, Measurable (fun x => ⟪e m x, e k x⟫_ℂ) :=
    fun m k => hinner (e m) (e k) (he_meas m) (he_meas k)
  let u := gsVec e
  have hu : ∀ x, IsOrthoBasisSeq (fun n => u n x) :=
    fun x => isOrthoBasisSeq_gsVecPt (fun k => e k x) (he_dense x)
  have hu_zero_meas : ∀ n, MeasurableSet {x : X | u n x = 0} :=
    measurableSet_gsVec_eq_zero e he_inner
  let M : Submodule ℂ (Lp Ell2 2 μ) :=
    { carrier := {F : Lp Ell2 2 μ | ∀ n : ℕ, ∀ᵐ x ∂μ, u n x = 0 → ((F x : Ell2) : ℕ → ℂ) n = 0}
      add_mem' := fun {F G} hF hG n => by
        filter_upwards [Lp.coeFn_add F G, hF n, hG n] with x haddx hFx hGx hux
        rw [haddx, Pi.add_apply, lp.coeFn_add, Pi.add_apply, hFx hux, hGx hux, add_zero]
      zero_mem' := fun n => by
        filter_upwards [Lp.coeFn_zero Ell2 2 μ] with x hzx _
        rw [hzx, Pi.zero_apply]
        rfl
      smul_mem' := fun c {F} hF n => by
        filter_upwards [Lp.coeFn_smul c F, hF n] with x hsmx hFx hux
        rw [hsmx, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, hFx hux, smul_zero] }
  have hM_closed : IsClosed (M : Set (Lp Ell2 2 μ)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq F hseq htend n
    have ht_eLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' seq F).mp htend
    have htm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (fun k => Lp.aestronglyMeasurable (seq k)) (Lp.aestronglyMeasurable F) ht_eLp
    obtain ⟨ns, _, hae⟩ := htm.exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ i, u n x = 0 → ((seq (ns i) x : Ell2) : ℕ → ℂ) n = 0 :=
      ae_all_iff.mpr fun i => hseq (ns i) n
    filter_upwards [hae, hall] with x hx hxi hux
    have ht_coord := ((continuous_ell2_apply n).tendsto (F x)).comp hx
    have hconst : Tendsto (fun i => ((seq (ns i) x : Ell2) : ℕ → ℂ) n) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun i => (hxi i hux).symm
    exact tendsto_nhds_unique ht_coord hconst
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let hmem : ∀ {ξ : ∀ x, fiber x}, IsSquareIntegrable fiber isMeas μ ξ →
      MemLp (toEll2 hu ξ) 2 μ := fun hξ =>
    memLp_toEll2 hu (measurable_gsVec_inner e he_inner
      (fun k => hinner (e k) _ (he_meas k) hξ.1)) hξ.2
  let q : (∀ x, fiber x) → M := fun ξ =>
    if h : IsSquareIntegrable fiber isMeas μ ξ then
      ⟨(hmem h).toLp (toEll2 hu ξ), fun n => by
        filter_upwards [(hmem h).coeFn_toLp] with x hx hux
        rw [hx]
        change ⟪u n x, ξ x⟫_ℂ = 0
        simp [hux]⟩
    else 0
  refine ⟨M, inferInstance, inferInstance, inferInstance, q, ?_, ?_, ?_, ?_⟩
  · -- Surjectivity of q
    intro v
    let G0 : X → Ell2 := (Lp.aestronglyMeasurable v.1).mk (v.1 : X → Ell2)
    have hG0_sm : StronglyMeasurable G0 := (Lp.aestronglyMeasurable v.1).stronglyMeasurable_mk
    have hG0_ae : (v.1 : X → Ell2) =ᵐ[μ] G0 := (Lp.aestronglyMeasurable v.1).ae_eq_mk
    have hG'_mem : ∀ x, Memℓp (fun n => if u n x = 0 then 0 else (G0 x : ℕ → ℂ) n) 2 := by
      intro x
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have h0 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (G0 x).2
      refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (fun n => ?_) h0
      split_ifs
      · rw [norm_zero, Real.zero_rpow (by norm_num)]
        exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
    let G' : X → Ell2 := fun x =>
      ⟨fun n => if u n x = 0 then 0 else (G0 x : ℕ → ℂ) n, hG'_mem x⟩
    have hG'_ae : G' =ᵐ[μ] (v.1 : X → Ell2) := by
      have hall : ∀ᵐ x ∂μ, ∀ n, u n x = 0 → ((v.1 x : Ell2) : ℕ → ℂ) n = 0 :=
        ae_all_iff.mpr v.2
      filter_upwards [hG0_ae, hall] with x hx hvn
      apply lp.ext
      ext n
      change (if u n x = 0 then 0 else (G0 x : ℕ → ℂ) n) = ((v.1 x : Ell2) : ℕ → ℂ) n
      rw [← hx]
      split_ifs with hux
      · exact (hvn n hux).symm
      · rfl
    have hrec : ∀ x, ∃ y : fiber x, (∀ n, ⟪u n x, y⟫_ℂ = (G' x : ℕ → ℂ) n) ∧ ‖y‖ = ‖G' x‖ :=
      fun x => (hu x).reconstruct (G' x)
        (fun n hux => by change (if u n x = 0 then 0 else _) = 0; simp [hux])
    let ξ : ∀ x, fiber x := fun x => (hrec x).choose
    have hξ_coord : ∀ x n, ⟪u n x, ξ x⟫_ℂ = (G' x : ℕ → ℂ) n := fun x => (hrec x).choose_spec.1
    have hξ_norm : ∀ x, ‖ξ x‖ = ‖G' x‖ := fun x => (hrec x).choose_spec.2
    have hξ_u_meas : ∀ n, Measurable (fun x => ⟪u n x, ξ x⟫_ℂ) := by
      intro n
      have heq : (fun x => ⟪u n x, ξ x⟫_ℂ) =
          fun x => if u n x = 0 then 0 else (G0 x : ℕ → ℂ) n := by
        ext x; exact hξ_coord x n
      rw [heq]
      exact Measurable.ite (hu_zero_meas n) measurable_const
        ((continuous_ell2_apply n).comp_stronglyMeasurable hG0_sm).measurable
    have hξ_meas : isMeas ξ := by
      refine hmax ξ fun η hη => ?_
      have hη_u := measurable_gsVec_inner e he_inner (fun k => hinner (e k) η (he_meas k) hη)
      refine measurable_of_tendsto_metrizable
        (f := fun N x => ∑ j ∈ Finset.range N, starRingEnd ℂ ⟪u j x, η x⟫_ℂ * ⟪u j x, ξ x⟫_ℂ)
        (fun N => Finset.measurable_sum _ fun j _ =>
          (Complex.continuous_conj.measurable.comp (hη_u j)).mul (hξ_u_meas j))
        (tendsto_pi_nhds.mpr fun x => (hu x).parseval_inner (η x) (ξ x))
    have hξ_sq : ∫⁻ x, ENNReal.ofReal (‖ξ x‖ ^ 2) ∂μ < ⊤ := by
      have hv_lt := (Lp.memLp v.1).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hv_lt
      have hlint : ∫⁻ x, ENNReal.ofReal (‖ξ x‖ ^ 2) ∂μ =
          ∫⁻ x, ‖(v.1 : X → Ell2) x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hG'_ae] with x hx
        rw [hξ_norm x, hx, ENNReal.toReal_ofNat, ENNReal.rpow_two,
          ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hlint]
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hv_lt
      exact lt_irrefl ⊤ hv_lt
    refine ⟨ξ, ⟨hξ_meas, hξ_sq⟩, ?_⟩
    apply Subtype.ext
    simp only [q, dif_pos (show IsSquareIntegrable fiber isMeas μ ξ from ⟨hξ_meas, hξ_sq⟩)]
    apply Lp.ext
    refine ((hmem ⟨hξ_meas, hξ_sq⟩).coeFn_toLp).trans ?_
    have hto : toEll2 hu ξ = G' := by
      ext x n
      exact hξ_coord x n
    rw [hto]
    exact hG'_ae
  · -- Additivity of q
    intro ξ η hξ hη
    have hmeas_norm_sq : Measurable (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2)) := by
      have heq : (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2)) =
          fun x => ENNReal.ofReal (⟪ξ x, ξ x⟫_ℂ).re := by
        ext x; rw [inner_self_re_eq_sq]
      rw [heq]
      exact ENNReal.continuous_ofReal.measurable.comp
        (Complex.continuous_re.measurable.comp (hinner ξ ξ hξ.1 hξ.1))
    have hadd_sq : IsSquareIntegrable fiber isMeas μ (fun x => ξ x + η x) := by
      refine ⟨hadd ξ η hξ.1 hη.1, ?_⟩
      have hle : ∫⁻ x, ENNReal.ofReal (‖ξ x + η x‖ ^ 2) ∂μ ≤
          2 * ∫⁻ x, ENNReal.ofReal (‖ξ x‖ ^ 2) ∂μ + 2 * ∫⁻ x, ENNReal.ofReal (‖η x‖ ^ 2) ∂μ := by
        rw [← lintegral_const_mul' 2 _ (by norm_num), ← lintegral_const_mul' 2 _ (by norm_num),
          ← lintegral_add_left (hmeas_norm_sq.const_mul 2)]
        refine lintegral_mono fun x => ?_
        have h1 : ‖ξ x + η x‖ ^ 2 ≤ 2 * ‖ξ x‖ ^ 2 + 2 * ‖η x‖ ^ 2 := by
          have ht := norm_add_le (ξ x) (η x)
          nlinarith [sq_nonneg (‖ξ x‖ - ‖η x‖), norm_nonneg (ξ x + η x)]
        calc ENNReal.ofReal (‖ξ x + η x‖ ^ 2)
            ≤ ENNReal.ofReal (2 * ‖ξ x‖ ^ 2 + 2 * ‖η x‖ ^ 2) := ENNReal.ofReal_le_ofReal h1
          _ = 2 * ENNReal.ofReal (‖ξ x‖ ^ 2) + 2 * ENNReal.ofReal (‖η x‖ ^ 2) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
      exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) hξ.2, ENNReal.mul_lt_top (by norm_num) hη.2⟩)
    apply Subtype.ext
    simp only [q, dif_pos hadd_sq, dif_pos hξ, dif_pos hη, Submodule.coe_add]
    apply Lp.ext
    filter_upwards [(hmem hadd_sq).coeFn_toLp,
      Lp.coeFn_add ((hmem hξ).toLp (toEll2 hu ξ)) ((hmem hη).toLp (toEll2 hu η)),
      (hmem hξ).coeFn_toLp, (hmem hη).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    apply lp.ext
    ext n
    change ⟪u n x, ξ x + η x⟫_ℂ = ⟪u n x, ξ x⟫_ℂ + ⟪u n x, η x⟫_ℂ
    exact inner_add_right _ _ _
  · -- Scalar multiplication of q
    intro c ξ hξ
    have hsm_sq : IsSquareIntegrable fiber isMeas μ (fun x => c • ξ x) := by
      refine ⟨hsmul c ξ hξ.1, ?_⟩
      have heq : (fun x => ENNReal.ofReal (‖c • ξ x‖ ^ 2)) =
          fun x => ENNReal.ofReal (‖c‖ ^ 2) * ENNReal.ofReal (‖ξ x‖ ^ 2) := by
        ext x
        rw [norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ.2
    apply Subtype.ext
    simp only [q, dif_pos hsm_sq, dif_pos hξ, Submodule.coe_smul]
    apply Lp.ext
    filter_upwards [(hmem hsm_sq).coeFn_toLp,
      Lp.coeFn_smul c ((hmem hξ).toLp (toEll2 hu ξ)),
      (hmem hξ).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]
    apply lp.ext
    ext n
    change ⟪u n x, c • ξ x⟫_ℂ = c * ⟪u n x, ξ x⟫_ℂ
    exact inner_smul_right _ _ _
  · -- Inner product preservation of q
    intro ξ η hξ hη
    simp only [q, dif_pos hξ, dif_pos hη, Submodule.coe_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem hξ).coeFn_toLp, (hmem hη).coeFn_toLp] with x hx hy
    rw [hx, hy, inner_toEll2]

end DirectIntegralConstruction

/-! ### Section 3: Countable Bump Family, Haar System Measurability, and L² Density -/

section BumpAndDensity

variable {G : Type} [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
private lemma exists_precompact_basis :
    ∃ U : ℕ → Set G,
      (∀ i, IsOpen (U i)) ∧
      (∀ i, IsCompact (closure (U i))) ∧
      TopologicalSpace.IsTopologicalBasis (Set.range U) := by
  obtain ⟨b₀, hb₀_cnt, _, hb₀_basis⟩ := TopologicalSpace.exists_countable_basis G
  let b : Set (Set G) := insert ∅ {V ∈ b₀ | IsCompact (closure V)}
  have hb_cnt : b.Countable := (hb₀_cnt.mono (Set.sep_subset _ _)).insert ∅
  obtain ⟨U, hU_range⟩ := hb_cnt.exists_eq_range (Set.insert_nonempty _ _)
  have hU_open : ∀ i, IsOpen (U i) := by
    intro i
    have hmem : U i ∈ b := hU_range ▸ Set.mem_range_self i
    rcases Set.mem_insert_iff.mp hmem with h0 | ⟨hb0, _⟩
    · rw [h0]; exact isOpen_empty
    · exact hb₀_basis.isOpen hb0
  have hU_comp : ∀ i, IsCompact (closure (U i)) := by
    intro i
    have hmem : U i ∈ b := hU_range ▸ Set.mem_range_self i
    rcases Set.mem_insert_iff.mp hmem with h0 | ⟨_, hc⟩
    · rw [h0, closure_empty]; exact isCompact_empty
    · exact hc
  have hU_basis : TopologicalSpace.IsTopologicalBasis (Set.range U) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨i, hi⟩ => hi ▸ hU_open i) ?_
    intro x V hxV hV
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x
    have hnhds : V ∩ interior K ∈ 𝓝 x :=
      Filter.inter_mem (hV.mem_nhds hxV) (interior_mem_nhds.mpr hK_nhds)
    obtain ⟨W, hW_b0, hxW, hW_sub⟩ := hb₀_basis.mem_nhds_iff.mp hnhds
    have hW_comp : IsCompact (closure W) := by
      refine hK_comp.of_isClosed_subset isClosed_closure ?_
      exact closure_minimal (hW_sub.trans (Set.inter_subset_right.trans interior_subset))
        hK_comp.isClosed
    have hW_mem : W ∈ Set.range U := by
      rw [← hU_range]
      exact Set.mem_insert_of_mem _ ⟨hW_b0, hW_comp⟩
    exact ⟨W, hW_mem, hxW, hW_sub.trans Set.inter_subset_left⟩
  exact ⟨U, hU_open, hU_comp, hU_basis⟩

omit [MeasurableSpace G] [BorelSpace G] in
private lemma exists_bump_family :
    ∃ (g : ℕ → G → ℂ) (Wseq : ℕ → Set G),
      (∀ k, Continuous (g k)) ∧
      (∀ k, HasCompactSupport (g k)) ∧
      (∀ k γ, 0 ≤ (g k γ).re ∧ (g k γ).re ≤ 1 ∧ (g k γ).im = 0) ∧
      (∀ m, IsOpen (Wseq m) ∧ IsCompact (closure (Wseq m))) ∧
      Monotone Wseq ∧
      (⋃ m, Wseq m) = Set.univ ∧
      ∀ W : Set G, IsOpen W → IsCompact (closure W) →
        ∃ idx : ℕ → ℕ,
          (∀ m γ, ‖g (idx m) γ‖ ≤ W.indicator (fun _ => (1 : ℝ)) γ) ∧
          (∀ γ, Tendsto (fun m => g (idx m) γ) atTop (𝓝 (W.indicator (fun _ => (1 : ℂ)) γ))) := by
  obtain ⟨U, hU_open, hU_comp, hU_basis⟩ := exists_precompact_basis (G := G)
  let Us : Finset ℕ → Set G := fun s => ⋃ i ∈ s, U i
  have hUs_open : ∀ s, IsOpen (Us s) :=
    fun s => isOpen_biUnion fun i _ => hU_open i
  have hUs_comp : ∀ s, IsCompact (closure (Us s)) := by
    intro s
    have hsub : closure (Us s) ⊆ ⋃ i ∈ s, closure (U i) := by
      refine closure_minimal ?_ (isClosed_biUnion_finset fun i _ => isClosed_closure)
      exact Set.iUnion₂_mono fun i _ => subset_closure
    exact (s.isCompact_biUnion fun i _ => hU_comp i).of_isClosed_subset isClosed_closure hsub
  have hbump_pair : ∀ (s t : Finset ℕ),
      ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧
        (∀ γ, f γ ∈ Set.Icc (0 : ℝ) 1) ∧
        (closure (Us s) ⊆ Us t →
          (∀ γ ∈ closure (Us s), f γ = 1) ∧ (∀ γ, γ ∉ Us t → f γ = 0)) := by
    intro s t
    by_cases h : closure (Us s) ⊆ Us t
    · have hdisj : Disjoint (closure (Us s)) (Us t)ᶜ :=
        Set.disjoint_compl_right_iff_subset.mpr h
      obtain ⟨φ, hφ0, hφ1, hφIcc⟩ := exists_continuous_zero_one_of_isCompact
        (hUs_comp s) (hUs_open t).isClosed_compl hdisj
      refine ⟨fun γ => 1 - φ γ, continuous_const.sub φ.continuous, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
      · refine HasCompactSupport.of_support_subset_isCompact (hUs_comp t) ?_
        intro γ hγ
        by_contra hnt
        have hnotU : γ ∉ Us t := fun hu => hnt (subset_closure hu)
        have h1 : φ γ = 1 := hφ1 hnotU
        simp only [Function.mem_support, h1, sub_self, ne_eq, not_true_eq_false] at hγ
      · intro γ
        have ⟨h0, h1⟩ := hφIcc γ
        exact ⟨by linarith, by linarith⟩
      · intro γ hγ; simp [hφ0 hγ]
      · intro γ hγ; simp [hφ1 hγ]
    · refine ⟨fun _ => 0, continuous_const, HasCompactSupport.zero,
        fun _ => ⟨le_rfl, zero_le_one⟩, fun hc => False.elim (h hc)⟩
  obtain ⟨enc, henc_surj⟩ := exists_surjective_nat (Finset ℕ × Finset ℕ)
  let gReal : ℕ → G → ℝ := fun k => (hbump_pair (enc k).1 (enc k).2).choose
  let g : ℕ → G → ℂ := fun k γ => ((gReal k γ : ℝ) : ℂ)
  let Wseq : ℕ → Set G := fun m => Us (Finset.range (m + 1))
  have hg_cont : ∀ k, Continuous (g k) :=
    fun k => Complex.continuous_ofReal.comp (hbump_pair (enc k).1 (enc k).2).choose_spec.1
  have hg_comp : ∀ k, HasCompactSupport (g k) := by
    intro k
    have hc : HasCompactSupport (gReal k) := (hbump_pair (enc k).1 (enc k).2).choose_spec.2.1
    refine HasCompactSupport.of_support_subset_isCompact hc fun γ hγ => subset_closure ?_
    simp only [Function.mem_support, g] at hγ ⊢
    exact Complex.ofReal_ne_zero.mp hγ
  have hg_bounds : ∀ k γ, 0 ≤ (g k γ).re ∧ (g k γ).re ≤ 1 ∧ (g k γ).im = 0 := by
    intro k γ
    have hIcc := (hbump_pair (enc k).1 (enc k).2).choose_spec.2.2.1 γ
    exact ⟨by simpa [g] using hIcc.1, by simpa [g] using hIcc.2, by simp [g]⟩
  have hW_mono : Monotone Wseq := by
    intro m n hmn
    exact Set.iUnion₂_mono' fun i hi =>
      ⟨i, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right hmn 1)),
        Set.Subset.rfl⟩
  have hW_univ : (⋃ m, Wseq m) = Set.univ := by
    ext γ
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨V, ⟨i, rfl⟩, hγV, _⟩ := hU_basis.mem_nhds_iff.mp (isOpen_univ.mem_nhds (Set.mem_univ γ))
    exact ⟨i, Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self i)) hγV⟩
  refine ⟨g, Wseq, hg_cont, hg_comp, hg_bounds,
    fun m => ⟨hUs_open _, hUs_comp _⟩, hW_mono, hW_univ, ?_⟩
  intro W hW_open _
  let sm : ℕ → Finset ℕ := fun m => (Finset.range (m + 1)).filter (fun i => closure (U i) ⊆ W)
  have hsm_sub : ∀ m, closure (Us (sm m)) ⊆ W := by
    intro m
    have h1 : closure (Us (sm m)) ⊆ ⋃ i ∈ sm m, closure (U i) :=
      closure_minimal (Set.iUnion₂_mono fun i _ => subset_closure)
        (isClosed_biUnion_finset fun i _ => isClosed_closure)
    refine h1.trans (Set.iUnion₂_subset fun i hi => ?_)
    exact (Finset.mem_filter.mp hi).2
  have htm_ex : ∀ m, ∃ t : Finset ℕ, closure (Us (sm m)) ⊆ Us t ∧ Us t ⊆ W := by
    intro m
    have hcov : closure (Us (sm m)) ⊆ ⋃ (i : {i : ℕ // U i ⊆ W}), U i.1 := by
      intro γ hγ
      obtain ⟨V, ⟨i, rfl⟩, hγi, hiW⟩ := hU_basis.mem_nhds_iff.mp (hW_open.mem_nhds (hsm_sub m hγ))
      exact Set.mem_iUnion.mpr ⟨⟨i, hiW⟩, hγi⟩
    obtain ⟨F, hF⟩ := (hUs_comp (sm m)).elim_finite_subcover (fun i : {i : ℕ // U i ⊆ W} => U i.1)
      (fun i => hU_open i.1) hcov
    refine ⟨F.image Subtype.val, ?_, ?_⟩
    · intro γ hγ
      obtain ⟨i, hiF, hγi⟩ := Set.mem_iUnion₂.mp (hF hγ)
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ hiF) hγi
    · refine Set.iUnion₂_subset fun j hj => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact i.2
  let tm : ℕ → Finset ℕ := fun m => (htm_ex m).choose
  have htm_cov : ∀ m, closure (Us (sm m)) ⊆ Us (tm m) := fun m => (htm_ex m).choose_spec.1
  have htm_sub : ∀ m, Us (tm m) ⊆ W := fun m => (htm_ex m).choose_spec.2
  let idx : ℕ → ℕ := fun m => (henc_surj (sm m, tm m)).choose
  have hidx_eq : ∀ m, enc (idx m) = (sm m, tm m) := fun m => (henc_surj (sm m, tm m)).choose_spec
  refine ⟨idx, ?_, ?_⟩
  · intro m γ
    have hspec := (hbump_pair (enc (idx m)).1 (enc (idx m)).2).choose_spec
    have h01 := hspec.2.2.1 γ
    have hnorm : ‖g (idx m) γ‖ = gReal (idx m) γ := by
      change ‖(gReal (idx m) γ : ℂ)‖ = gReal (idx m) γ
      rw [Complex.norm_real, Real.norm_of_nonneg h01.1]
    rw [hnorm]
    by_cases hγW : γ ∈ W
    · rw [Set.indicator_of_mem hγW]; exact h01.2
    · simp only [Set.indicator_of_notMem hγW]
      have hnot : γ ∉ Us (tm m) := fun h => hγW (htm_sub m h)
      have hcov' : closure (Us (enc (idx m)).1) ⊆ Us (enc (idx m)).2 := by
        rw [hidx_eq m]; exact htm_cov m
      have hnot' : γ ∉ Us (enc (idx m)).2 := by rw [hidx_eq m]; exact hnot
      have h0 : gReal (idx m) γ = 0 := (hspec.2.2.2 hcov').2 γ hnot'
      linarith
  · intro γ
    by_cases hγW : γ ∈ W
    · rw [Set.indicator_of_mem hγW]
      obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hC_sub⟩ :=
        closed_nhds_basis γ |>.mem_iff.mp (hW_open.mem_nhds hγW)
      obtain ⟨V, ⟨i, rfl⟩, hγi, hiC⟩ := hU_basis.mem_nhds_iff.mp hC_nhds
      have hcl_sub : closure (U i) ⊆ W := (closure_minimal hiC hC_closed).trans hC_sub
      refine tendsto_atTop_of_eventually_const (i₀ := i) fun m hm => ?_
      have hi_sm : i ∈ sm m := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hcl_sub⟩
      have hγ_cl : γ ∈ closure (Us (sm m)) :=
        subset_closure (Set.mem_biUnion hi_sm hγi)
      have hspec := (hbump_pair (enc (idx m)).1 (enc (idx m)).2).choose_spec.2.2.2
      have hcov' : closure (Us (enc (idx m)).1) ⊆ Us (enc (idx m)).2 := by
        rw [hidx_eq m]; exact htm_cov m
      have hγ_cl' : γ ∈ closure (Us (enc (idx m)).1) := by rw [hidx_eq m]; exact hγ_cl
      have h1 : gReal (idx m) γ = 1 := (hspec hcov').1 γ hγ_cl'
      simp [g, h1]
    · rw [Set.indicator_of_notMem hγW]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ => ?_
      have hnot : γ ∉ Us (tm m) := fun h => hγW (htm_sub m h)
      have hspec := (hbump_pair (enc (idx m)).1 (enc (idx m)).2).choose_spec.2.2.2
      have hcov' : closure (Us (enc (idx m)).1) ⊆ Us (enc (idx m)).2 := by
        rw [hidx_eq m]; exact htm_cov m
      have hnot' : γ ∉ Us (enc (idx m)).2 := by rw [hidx_eq m]; exact hnot
      have h0 : gReal (idx m) γ = 0 := (hspec hcov').2 γ hnot'
      simp [g, h0]

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
private lemma memLp_of_continuous_hasCompactSupport {m : Measure G}
    [IsFiniteMeasureOnCompacts m] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : G → ℂ} (hf : Continuous f) (hcs : HasCompactSupport f) (v : F) :
    MemLp (fun γ => f γ • v) 2 m := by
  have hcont : Continuous (fun γ => f γ • v) := hf.smul continuous_const
  have hcomp : HasCompactSupport (fun γ => f γ • v) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs fun γ hγ => subset_closure ?_
    simp only [Function.mem_support] at hγ ⊢
    intro h0; exact hγ (by simp [h0])
  exact hcont.memLp_of_hasCompactSupport hcomp

private lemma measurable_haarSystem {G0 : Type} [TopologicalSpace G0]
    [MeasurableSpace G0] [BorelSpace G0]
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam) :
    Measurable lam := by
  obtain ⟨g, Wseq, hg_cont, hg_comp, _, hW_oc, hW_mono, hW_univ, happrox⟩ :=
    exists_bump_family (G := G)
  have hmeas_precomp : ∀ W : Set G, IsOpen W → IsCompact (closure W) →
      Measurable (fun x : G0 => lam x W) := by
    intro W hW_open hW_comp
    obtain ⟨idx, hbound, htend⟩ := happrox W hW_open hW_comp
    have hlim : ∀ x : G0, Tendsto (fun m => ∫ γ, g (idx m) γ ∂(lam x)) atTop
        (𝓝 (∫ γ, W.indicator (fun _ => (1 : ℂ)) γ ∂(lam x))) := by
      intro x
      have := hlam.finiteOnCompacts x
      have hfin : lam x W < ⊤ :=
        lt_of_le_of_lt (measure_mono subset_closure) hW_comp.measure_lt_top
      have hbound_int : Integrable (W.indicator (fun _ => (1 : ℝ))) (lam x) :=
        (integrable_indicator_iff hW_open.measurableSet).mpr (integrableOn_const hfin.ne)
      refine tendsto_integral_of_dominated_convergence (W.indicator (fun _ => (1 : ℝ)))
        (fun m => (hg_cont (idx m)).aestronglyMeasurable) hbound_int
        (fun m => Eventually.of_forall fun γ => hbound m γ)
        (Eventually.of_forall htend)
    have hmeas_int : Measurable (fun x : G0 => ∫ γ, W.indicator (fun _ => (1 : ℂ)) γ ∂(lam x)) :=
      measurable_of_tendsto_metrizable
        (fun m => (hlam.continuous_integral
          (g (idx m)) (hg_cont (idx m)) (hg_comp (idx m))).measurable)
        (tendsto_pi_nhds.mpr hlim)
    have heq : (fun x : G0 => lam x W) =
        fun x => ENNReal.ofReal (∫ γ, W.indicator (fun _ => (1 : ℂ)) γ ∂(lam x)).re := by
      ext x
      have := hlam.finiteOnCompacts x
      have hfin : lam x W < ⊤ :=
        lt_of_le_of_lt (measure_mono subset_closure) hW_comp.measure_lt_top
      rw [integral_indicator_const _ hW_open.measurableSet, Measure.real_def,
        Complex.real_smul, mul_one, Complex.ofReal_re, ENNReal.ofReal_toReal hfin.ne]
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp
      (Complex.continuous_re.measurable.comp hmeas_int)
  have hmeas_inter : ∀ m (E : Set G), MeasurableSet E →
      Measurable (fun x : G0 => lam x (E ∩ Wseq m)) := by
    intro m
    have hWm_open := (hW_oc m).1
    have hWm_comp := (hW_oc m).2
    refine MeasurableSpace.induction_on_inter
      (s := {U : Set G | IsOpen U})
      BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_
    · simp [measurable_const]
    · intro U hU
      have hcl_comp : IsCompact (closure (U ∩ Wseq m)) :=
        hWm_comp.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_right)
      exact hmeas_precomp (U ∩ Wseq m) (hU.inter hWm_open) hcl_comp
    · intro E hE ih
      have hsub_eq : (fun x : G0 => lam x (Eᶜ ∩ Wseq m)) =
          fun x => lam x (Wseq m) - lam x (E ∩ Wseq m) := by
        ext x
        have := hlam.finiteOnCompacts x
        have hfin : lam x (E ∩ Wseq m) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (Set.inter_subset_right.trans subset_closure))
            hWm_comp.measure_lt_top).ne
        have hadd : lam x (Eᶜ ∩ Wseq m) + lam x (E ∩ Wseq m) = lam x (Wseq m) := by
          rw [← measure_union (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
            disjoint_compl_left) (hE.inter hWm_open.measurableSet)]
          congr 1
          ext γ; by_cases hγ : γ ∈ E <;> simp [hγ]
        exact ENNReal.eq_sub_of_add_eq hfin hadd
      rw [hsub_eq]
      exact (hmeas_precomp (Wseq m) hWm_open hWm_comp).sub ih
    · intro f hdisj hf_meas ih
      have heq : (fun x : G0 => lam x ((⋃ i, f i) ∩ Wseq m)) =
          fun x => ∑' i, lam x (f i ∩ Wseq m) := by
        ext x
        rw [Set.iUnion_inter, measure_iUnion]
        · intro i j hij
          exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
        · intro i; exact (hf_meas i).inter hWm_open.measurableSet
      rw [heq]
      exact Measurable.tsum ih
  refine Measure.measurable_of_measurable_coe lam fun E hE => ?_
  have heq : (fun x : G0 => lam x E) = fun x => ⨆ m, lam x (E ∩ Wseq m) := by
    ext x
    have hmon : Monotone (fun m => E ∩ Wseq m) := fun a b hab =>
      Set.inter_subset_inter_right E (hW_mono hab)
    have hun : (⋃ m, E ∩ Wseq m) = E := by
      rw [← Set.inter_iUnion, hW_univ, Set.inter_univ]
    nth_rw 1 [← hun]
    exact hmon.measure_iUnion
  rw [heq]
  exact Measurable.iSup fun m => hmeas_inter m E hE

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
private lemma dense_span_bump_smul
    (g : ℕ → G → ℂ) (Wseq : ℕ → Set G)
    (hg_cont : ∀ k, Continuous (g k))
    (hg_comp : ∀ k, HasCompactSupport (g k))
    (hW_oc : ∀ m, IsOpen (Wseq m) ∧ IsCompact (closure (Wseq m)))
    (hW_mono : Monotone Wseq)
    (hW_univ : (⋃ m, Wseq m) = Set.univ)
    (happrox : ∀ W : Set G, IsOpen W → IsCompact (closure W) →
      ∃ idx : ℕ → ℕ,
        (∀ m γ, ‖g (idx m) γ‖ ≤ W.indicator (fun _ => (1 : ℝ)) γ) ∧
        (∀ γ, Tendsto (fun m => g (idx m) γ) atTop (𝓝 (W.indicator (fun _ => (1 : ℂ)) γ))))
    (m : Measure G) [IsFiniteMeasureOnCompacts m]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (d : ℕ → F) (hd : Dense (Submodule.span ℂ (Set.range d) : Set F)) :
    Dense (Submodule.span ℂ (Set.range (fun p : ℕ =>
      (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont (Nat.unpair p).1)
        (hg_comp (Nat.unpair p).1) (d (Nat.unpair p).2)).toLp
        (fun γ => g (Nat.unpair p).1 γ • d (Nat.unpair p).2))) : Set (Lp F 2 m)) := by
  let S : Submodule ℂ (Lp F 2 m) :=
    (Submodule.span ℂ (Set.range (fun p : ℕ =>
      (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont (Nat.unpair p).1)
        (hg_comp (Nat.unpair p).1) (d (Nat.unpair p).2)).toLp
        (fun γ => g (Nat.unpair p).1 γ • d (Nat.unpair p).2)))).topologicalClosure
  have hS_closed : IsClosed (S : Set (Lp F 2 m)) := Submodule.isClosed_topologicalClosure _
  have hmem_gk_d : ∀ k n,
      (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) (d n)).toLp
        (fun γ => g k γ • d n) ∈ S := by
    intro k n
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨Nat.pair k n, ?_⟩
    simp [Nat.unpair_pair]
  have hmem_gk_v : ∀ k (v : F),
      (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) v).toLp
        (fun γ => g k γ • v) ∈ S := by
    intro k v
    have hmem_span : ∀ w ∈ Submodule.span ℂ (Set.range d),
        (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w).toLp
          (fun γ => g k γ • w) ∈ S := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨n, rfl⟩; exact hmem_gk_d k n
      · have h0 :
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) (0 : F)).toLp
            (fun γ => g k γ • (0 : F)) = 0 := by
          apply Lp.ext
          refine ((memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k)
            (0 : F)).coeFn_toLp).trans ?_
          filter_upwards [Lp.coeFn_zero F 2 m] with γ hγ
          rw [hγ, Pi.zero_apply, smul_zero]
        rw [h0]; exact S.zero_mem
      · rintro a b _ _ ha hb
        have hadd :
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) (a + b)).toLp
            (fun γ => g k γ • (a + b)) =
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) a).toLp
              (fun γ => g k γ • a) +
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) b).toLp
              (fun γ => g k γ • b) := by
          apply Lp.ext
          filter_upwards [(memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k)
              (a + b)).coeFn_toLp,
            Lp.coeFn_add
              ((memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) a).toLp
                (fun γ => g k γ • a))
              ((memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) b).toLp
                (fun γ => g k γ • b)),
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) a).coeFn_toLp,
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) b).coeFn_toLp]
            with γ h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4, smul_add]
        rw [hadd]; exact S.add_mem ha hb
      · rintro c a _ ha
        have hsm :
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) (c • a)).toLp
            (fun γ => g k γ • (c • a)) =
            c • (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) a).toLp
              (fun γ => g k γ • a) := by
          apply Lp.ext
          filter_upwards [(memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k)
              (c • a)).coeFn_toLp,
            Lp.coeFn_smul c
              ((memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) a).toLp
                (fun γ => g k γ • a)),
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) a).coeFn_toLp]
            with γ h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3, smul_comm]
        rw [hsm]; exact S.smul_mem c ha
    have hcont_map : Continuous (fun w : F =>
        (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w).toLp
          (fun γ => g k γ • w)) := by
      have hg_lp : MemLp (g k) 2 m := (hg_cont k).memLp_of_hasCompactSupport (hg_comp k)
      have hlip : LipschitzWith (eLpNorm (g k) 2 m).toNNReal (fun w : F =>
          (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w).toLp
            (fun γ => g k γ • w)) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro w₁ w₂
        rw [dist_eq_norm, dist_eq_norm, Lp.norm_def]
        have hsub_ae :
            (((memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w₁).toLp
            (fun γ => g k γ • w₁) -
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w₂).toLp
              (fun γ => g k γ • w₂) : Lp F 2 m) : G → F) =ᵐ[m]
            fun γ => g k γ • (w₁ - w₂) := by
          filter_upwards [Lp.coeFn_sub
              ((memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w₁).toLp
                (fun γ => g k γ • w₁))
              ((memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w₂).toLp
                (fun γ => g k γ • w₂)),
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w₁).coeFn_toLp,
            (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w₂).coeFn_toLp]
            with γ h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, ← smul_sub]
        rw [eLpNorm_congr_ae hsub_ae]
        have heq : eLpNorm (fun γ => g k γ • (w₁ - w₂)) 2 m =
            ‖w₁ - w₂‖ₑ * eLpNorm (g k) 2 m := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          have hl : (fun γ => ‖g k γ • (w₁ - w₂)‖ₑ ^ (2 : ℝ≥0∞).toReal) =
              fun γ => (‖w₁ - w₂‖ₑ ^ (2 : ℝ≥0∞).toReal) * (‖g k γ‖ₑ ^ (2 : ℝ≥0∞).toReal) := by
            ext γ; rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
          rw [hl, lintegral_const_mul' _ _
              (ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top).ne,
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
        rw [heq, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), mul_comm]
        exact le_rfl
      exact hlip.continuous
    have hv_cl : v ∈ closure (Submodule.span ℂ (Set.range d) : Set F) := hd v
    have hmap_sub : (fun w : F =>
        (memLp_of_continuous_hasCompactSupport (m := m) (hg_cont k) (hg_comp k) w).toLp
          (fun γ => g k γ • w)) '' (Submodule.span ℂ (Set.range d) : Set F) ⊆
        (S : Set (Lp F 2 m)) := by
      rintro _ ⟨w, hw, rfl⟩; exact hmem_span w hw
    exact hS_closed.closure_subset_iff.mpr hmap_sub
      (image_closure_subset_closure_image hcont_map ⟨v, hv_cl, rfl⟩)
  -- Helper: MemLp for finite-measure Borel indicator
  have hmemLp_ind : ∀ {E : Set G} (hE : MeasurableSet E) (hfin : m E < ⊤) (v : F),
      MemLp (E.indicator (fun _ => v)) 2 m := by
    intro E hE hfin v
    exact (memLp_indicator_const 2 hE v (Or.inr hfin.ne))
  -- Step 1: Every precompact open indicator 1_W • v lies in S
  have hmem_precomp : ∀ (W : Set G) (hW_open : IsOpen W) (hW_comp : IsCompact (closure W)) (v : F),
      (hmemLp_ind hW_open.measurableSet
        (lt_of_le_of_lt (measure_mono subset_closure) hW_comp.measure_lt_top) v).toLp
        (W.indicator (fun _ => v)) ∈ S := by
    intro W hW_open hW_comp v
    have hfin : m W < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hW_comp.measure_lt_top
    obtain ⟨idx, hbound, htend⟩ := happrox W hW_open hW_comp
    suffices ht_lp : Tendsto (fun k => (memLp_of_continuous_hasCompactSupport (m := m)
        (hg_cont (idx k)) (hg_comp (idx k)) v).toLp (fun γ => g (idx k) γ • v))
        atTop (𝓝 ((hmemLp_ind hW_open.measurableSet hfin v).toLp
          (W.indicator (fun _ => v)))) from
      hS_closed.mem_of_tendsto ht_lp (Eventually.of_forall fun k => hmem_gk_v (idx k) v)
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hcongr : ∀ k, eLpNorm ((((memLp_of_continuous_hasCompactSupport (m := m)
        (hg_cont (idx k)) (hg_comp (idx k)) v).toLp (fun γ => g (idx k) γ • v) : Lp F 2 m) :
        G → F) - (((hmemLp_ind hW_open.measurableSet hfin v).toLp
          (W.indicator (fun _ => v)) : Lp F 2 m) : G → F)) 2 m =
        (∫⁻ γ, ‖g (idx k) γ • v - W.indicator (fun _ => v) γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m) ^
          (1 / (2 : ℝ≥0∞).toReal) := by
      intro k
      have hae : ((((memLp_of_continuous_hasCompactSupport (m := m) (hg_cont (idx k))
          (hg_comp (idx k)) v).toLp (fun γ => g (idx k) γ • v) : Lp F 2 m) : G → F) -
          (((hmemLp_ind hW_open.measurableSet hfin v).toLp
            (W.indicator (fun _ => v)) : Lp F 2 m) : G → F)) =ᵐ[m]
          fun γ => g (idx k) γ • v - W.indicator (fun _ => v) γ := by
        filter_upwards [(memLp_of_continuous_hasCompactSupport (m := m) (hg_cont (idx k))
            (hg_comp (idx k)) v).coeFn_toLp,
          (hmemLp_ind hW_open.measurableSet hfin v).coeFn_toLp] with γ h1 h2
        simp [Pi.sub_apply, h1, h2]
      rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp_rw [hcongr]
    have hlint_zero : Tendsto (fun k => ∫⁻ γ,
        ‖g (idx k) γ • v - W.indicator (fun _ => v) γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m) atTop (𝓝 0) := by
      have hdom_int : ∫⁻ γ, W.indicator (fun _ => ENNReal.ofReal ((2 * ‖v‖) ^ 2)) γ ∂m ≠ ⊤ := by
        rw [lintegral_indicator hW_open.measurableSet, lintegral_const,
          Measure.restrict_apply_univ]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne
      have ht : Tendsto (fun k => ∫⁻ γ,
          ‖g (idx k) γ • v - W.indicator (fun _ => v) γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m)
          atTop (𝓝 (∫⁻ _ : G, (0 : ℝ≥0∞) ∂m)) := by
        refine tendsto_lintegral_of_dominated_convergence
          (fun γ => W.indicator (fun _ => ENNReal.ofReal ((2 * ‖v‖) ^ 2)) γ)
          (fun k => (((hg_cont (idx k)).stronglyMeasurable.smul
            (stronglyMeasurable_const (b := v))).sub
            ((stronglyMeasurable_const (b := v)).indicator
              hW_open.measurableSet)).enorm.pow_const (2 : ℝ≥0∞).toReal)
          (fun k => Eventually.of_forall fun γ => ?_) hdom_int
          (Eventually.of_forall fun γ => ?_)
        · dsimp only
          rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
          by_cases hγW : γ ∈ W
          · rw [Set.indicator_of_mem hγW, Set.indicator_of_mem hγW]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : ‖g (idx k) γ • v - v‖ ≤ 2 * ‖v‖ := by
              have hb := hbound k γ
              rw [Set.indicator_of_mem hγW] at hb
              calc ‖g (idx k) γ • v - v‖ ≤ ‖g (idx k) γ • v‖ + ‖v‖ := norm_sub_le _ _
                _ = ‖g (idx k) γ‖ * ‖v‖ + ‖v‖ := by rw [norm_smul]
                _ ≤ 1 * ‖v‖ + ‖v‖ := by gcongr
                _ = 2 * ‖v‖ := by ring
            nlinarith [norm_nonneg (g (idx k) γ • v - v), norm_nonneg v]
          · rw [Set.indicator_of_notMem hγW, Set.indicator_of_notMem hγW]
            have hb := hbound k γ
            rw [Set.indicator_of_notMem hγW] at hb
            have h0 : g (idx k) γ = 0 := norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
            simp [h0]
        · have hsm : Tendsto (fun k => g (idx k) γ • v - W.indicator (fun _ => v) γ)
              atTop (𝓝 0) := by
            have h1 := (htend γ).smul_const v
            have hsub := h1.sub (tendsto_const_nhds (x := W.indicator (fun _ => v) γ))
            have hind : W.indicator (fun _ => (1 : ℂ)) γ • v - W.indicator (fun _ => v) γ = 0 := by
              by_cases hγW : γ ∈ W <;> simp [hγW]
            rwa [hind] at hsub
          have he := (ENNReal.continuous_rpow_const
              (y := (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp
            (continuous_enorm.continuousAt.tendsto.comp hsm)
          rw [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at he
          exact he
      simpa using ht
    have hrpow := (ENNReal.continuous_rpow_const
        (y := 1 / (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp
      hlint_zero
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow
    exact hrpow
  -- Step 2: Dynkin π-λ on E ∩ Wseq r
  have hmem_inter : ∀ r (v : F) (E : Set G) (hE : MeasurableSet E),
      (hmemLp_ind (hE.inter (hW_oc r).1.measurableSet)
        (lt_of_le_of_lt (measure_mono (Set.inter_subset_right.trans subset_closure))
          (hW_oc r).2.measure_lt_top) v).toLp ((E ∩ Wseq r).indicator (fun _ => v)) ∈ S := by
    intro r v
    have hWr_open := (hW_oc r).1
    have hWr_comp := (hW_oc r).2
    have hWr_fin : m (Wseq r) < ⊤ :=
      lt_of_le_of_lt (measure_mono subset_closure) hWr_comp.measure_lt_top
    have hfin_sub : ∀ E : Set G, m (E ∩ Wseq r) < ⊤ := fun E =>
      lt_of_le_of_lt (measure_mono (Set.inter_subset_right.trans subset_closure))
        hWr_comp.measure_lt_top
    refine MeasurableSpace.induction_on_inter
      (s := {U : Set G | IsOpen U})
      BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_
    · have h0 : (hmemLp_ind (MeasurableSet.empty.inter hWr_open.measurableSet)
          (hfin_sub ∅) v).toLp ((∅ ∩ Wseq r).indicator (fun _ => v)) = 0 := by
        apply Lp.ext
        refine ((hmemLp_ind (MeasurableSet.empty.inter hWr_open.measurableSet)
          (hfin_sub ∅) v).coeFn_toLp).trans ?_
        filter_upwards [Lp.coeFn_zero F 2 m] with γ hγ
        rw [Set.empty_inter, Set.indicator_empty, hγ, Pi.zero_apply]
      rw [h0]; exact S.zero_mem
    · intro U hU
      have hcl : IsCompact (closure (U ∩ Wseq r)) :=
        hWr_comp.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_right)
      exact hmem_precomp (U ∩ Wseq r) (hU.inter hWr_open) hcl v
    · intro E hE ih
      have hm1 := hmemLp_ind (hE.compl.inter hWr_open.measurableSet) (hfin_sub Eᶜ) v
      have hm2 := hmemLp_ind hWr_open.measurableSet hWr_fin v
      have hm3 := hmemLp_ind (hE.inter hWr_open.measurableSet) (hfin_sub E) v
      have hsub : hm1.toLp ((Eᶜ ∩ Wseq r).indicator (fun _ => v)) =
          hm2.toLp ((Wseq r).indicator (fun _ => v)) -
          hm3.toLp ((E ∩ Wseq r).indicator (fun _ => v)) := by
        apply Lp.ext
        filter_upwards [hm1.coeFn_toLp,
          Lp.coeFn_sub (hm2.toLp ((Wseq r).indicator (fun _ => v)))
            (hm3.toLp ((E ∩ Wseq r).indicator (fun _ => v))),
          hm2.coeFn_toLp, hm3.coeFn_toLp] with γ h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]
        by_cases hγE : γ ∈ E <;> by_cases hγW : γ ∈ Wseq r <;> simp [hγE, hγW]
      rw [hsub]
      exact S.sub_mem (hmem_precomp (Wseq r) hWr_open hWr_comp v) ih
    · intro f hdisj hf_meas ih
      have hbi_meas : ∀ N : ℕ,
          MeasurableSet ((⋃ i ∈ Finset.range N, f i) ∩ Wseq r) := fun N =>
        (MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N))
          fun i _ => hf_meas i).inter hWr_open.measurableSet
      have hpart : ∀ N : ℕ,
          (hmemLp_ind (hbi_meas N) (hfin_sub _) v).toLp
            (((⋃ i ∈ Finset.range N, f i) ∩ Wseq r).indicator (fun _ => v)) ∈ S := by
        intro N
        have heq : (hmemLp_ind (hbi_meas N) (hfin_sub _) v).toLp
            (((⋃ i ∈ Finset.range N, f i) ∩ Wseq r).indicator (fun _ => v)) =
            ∑ i ∈ Finset.range N,
              (hmemLp_ind ((hf_meas i).inter hWr_open.measurableSet) (hfin_sub (f i)) v).toLp
                ((f i ∩ Wseq r).indicator (fun _ => v)) := by
          apply Lp.ext
          have hsum_ae : ∀ (t : Finset ℕ),
              ((∑ i ∈ t, (hmemLp_ind ((hf_meas i).inter hWr_open.measurableSet)
                (hfin_sub (f i)) v).toLp
                ((f i ∩ Wseq r).indicator (fun _ => v)) : Lp F 2 m) : G → F) =ᵐ[m]
              fun γ => ∑ i ∈ t, (f i ∩ Wseq r).indicator (fun _ => v) γ := by
            intro t
            induction t using Finset.induction_on with
            | empty =>
              filter_upwards [Lp.coeFn_zero F 2 m] with γ hγ
              rw [Finset.sum_empty, Finset.sum_empty, hγ, Pi.zero_apply]
            | @insert a t ha iht =>
              simp only [Finset.sum_insert ha]
              have hma := hmemLp_ind ((hf_meas a).inter hWr_open.measurableSet)
                (hfin_sub (f a)) v
              filter_upwards [
                Lp.coeFn_add (hma.toLp ((f a ∩ Wseq r).indicator (fun _ => v)))
                  (∑ i ∈ t, (hmemLp_ind ((hf_meas i).inter hWr_open.measurableSet)
                    (hfin_sub (f i)) v).toLp ((f i ∩ Wseq r).indicator (fun _ => v))),
                hma.coeFn_toLp, iht] with γ h1 h2 h3
              rw [h1, Pi.add_apply, h2, h3]
          filter_upwards [(hmemLp_ind (hbi_meas N) (hfin_sub _) v).coeFn_toLp,
            hsum_ae (Finset.range N)] with γ h1 h2
          rw [h1, h2]
          by_cases hγW : γ ∈ Wseq r
          · by_cases hγU : ∃ i ∈ Finset.range N, γ ∈ f i
            · obtain ⟨i, hiN, hγi⟩ := hγU
              have hmemN : γ ∈ (⋃ i ∈ Finset.range N, f i) ∩ Wseq r :=
                ⟨Set.mem_biUnion hiN hγi, hγW⟩
              rw [Set.indicator_of_mem hmemN, Finset.sum_eq_single i]
              · simp [hγi, hγW]
              · intro j _ hji
                have hnj : γ ∉ f j := fun hj => Set.disjoint_left.mp (hdisj hji) hj hγi
                simp [hnj]
              · intro hi'; exact False.elim (hi' hiN)
            · simp only [not_exists, not_and] at hγU
              rw [Set.indicator_of_notMem (fun h => by
                obtain ⟨i, hiN, hγi⟩ := Set.mem_iUnion₂.mp h.1; exact hγU i hiN hγi)]
              exact (Finset.sum_eq_zero fun i hi => by simp [hγU i hi]).symm
          · rw [Set.indicator_of_notMem (fun h => hγW h.2)]
            exact (Finset.sum_eq_zero fun i _ => by simp [hγW]).symm
        rw [heq]
        exact S.sum_mem fun i _ => ih i
      have hiU_meas : MeasurableSet ((⋃ i, f i) ∩ Wseq r) :=
        (MeasurableSet.iUnion hf_meas).inter hWr_open.measurableSet
      suffices ht_lp : Tendsto (fun N =>
          (hmemLp_ind (hbi_meas N) (hfin_sub _) v).toLp
            (((⋃ i ∈ Finset.range N, f i) ∩ Wseq r).indicator (fun _ => v)))
          atTop (𝓝 ((hmemLp_ind hiU_meas (hfin_sub _) v).toLp
            (((⋃ i, f i) ∩ Wseq r).indicator (fun _ => v)))) from
        hS_closed.mem_of_tendsto ht_lp (Eventually.of_forall hpart)
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hcongr : ∀ N, eLpNorm ((((hmemLp_ind (hbi_meas N) (hfin_sub _) v).toLp
          (((⋃ i ∈ Finset.range N, f i) ∩ Wseq r).indicator (fun _ => v)) : Lp F 2 m) : G → F) -
          (((hmemLp_ind hiU_meas (hfin_sub _) v).toLp
            (((⋃ i, f i) ∩ Wseq r).indicator (fun _ => v)) : Lp F 2 m) : G → F)) 2 m =
          (∫⁻ γ, ‖((⋃ i ∈ Finset.range N, f i) ∩ Wseq r).indicator (fun _ => v) γ -
            ((⋃ i, f i) ∩ Wseq r).indicator (fun _ => v) γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m) ^
            (1 / (2 : ℝ≥0∞).toReal) := by
        intro N
        have hae : ((((hmemLp_ind (hbi_meas N) (hfin_sub _) v).toLp
            (((⋃ i ∈ Finset.range N, f i) ∩ Wseq r).indicator (fun _ => v)) : Lp F 2 m) : G → F) -
            (((hmemLp_ind hiU_meas (hfin_sub _) v).toLp
              (((⋃ i, f i) ∩ Wseq r).indicator (fun _ => v)) : Lp F 2 m) : G → F)) =ᵐ[m]
            fun γ => ((⋃ i ∈ Finset.range N, f i) ∩ Wseq r).indicator (fun _ => v) γ -
              ((⋃ i, f i) ∩ Wseq r).indicator (fun _ => v) γ := by
          filter_upwards [(hmemLp_ind (hbi_meas N) (hfin_sub _) v).coeFn_toLp,
            (hmemLp_ind hiU_meas (hfin_sub _) v).coeFn_toLp] with γ h1 h2
          rw [Pi.sub_apply, h1, h2]
        rw [eLpNorm_congr_ae hae,
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp_rw [hcongr]
      have hlint_zero : Tendsto (fun N => ∫⁻ γ,
          ‖((⋃ i ∈ Finset.range N, f i) ∩ Wseq r).indicator (fun _ => v) γ -
            ((⋃ i, f i) ∩ Wseq r).indicator (fun _ => v) γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m)
          atTop (𝓝 0) := by
        have hdom_int : ∫⁻ γ, (Wseq r).indicator (fun _ => ENNReal.ofReal (‖v‖ ^ 2)) γ ∂m ≠ ⊤ := by
          rw [lintegral_indicator hWr_open.measurableSet, lintegral_const,
            Measure.restrict_apply_univ]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWr_fin).ne
        have ht : Tendsto (fun N => ∫⁻ γ,
            ‖((⋃ i ∈ Finset.range N, f i) ∩ Wseq r).indicator (fun _ => v) γ -
              ((⋃ i, f i) ∩ Wseq r).indicator (fun _ => v) γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m)
            atTop (𝓝 (∫⁻ _ : G, (0 : ℝ≥0∞) ∂m)) := by
          refine tendsto_lintegral_of_dominated_convergence
            (fun γ => (Wseq r).indicator (fun _ => ENNReal.ofReal (‖v‖ ^ 2)) γ)
            (fun N => (((stronglyMeasurable_const (b := v)).indicator (hbi_meas N)).sub
              ((stronglyMeasurable_const (b := v)).indicator hiU_meas)).enorm.pow_const
              (2 : ℝ≥0∞).toReal)
            (fun N => Eventually.of_forall fun γ => ?_) hdom_int
            (Eventually.of_forall fun γ => ?_)
          · dsimp only
            rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
              ← ENNReal.ofReal_pow (norm_nonneg _)]
            by_cases hγW : γ ∈ Wseq r
            · rw [Set.indicator_of_mem hγW]
              by_cases hγN : γ ∈ ⋃ i ∈ Finset.range N, f i
              · have hγU : γ ∈ ⋃ i, f i := by
                  obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hγN; exact Set.mem_iUnion.mpr ⟨i, hi⟩
                have hmemN : γ ∈ (⋃ i ∈ Finset.range N, f i) ∩ Wseq r := ⟨hγN, hγW⟩
                have hmemU : γ ∈ (⋃ i, f i) ∩ Wseq r := ⟨hγU, hγW⟩
                rw [Set.indicator_of_mem hmemN, Set.indicator_of_mem hmemU]
                simp
              · have hnotN : γ ∉ (⋃ i ∈ Finset.range N, f i) ∩ Wseq r := fun h => hγN h.1
                by_cases hγU : γ ∈ ⋃ i, f i
                · have hmemU : γ ∈ (⋃ i, f i) ∩ Wseq r := ⟨hγU, hγW⟩
                  rw [Set.indicator_of_notMem hnotN, Set.indicator_of_mem hmemU]
                  simp
                · have hnotU : γ ∉ (⋃ i, f i) ∩ Wseq r := fun h => hγU h.1
                  rw [Set.indicator_of_notMem hnotN, Set.indicator_of_notMem hnotU]
                  simp
            · simp [hγW]
          · by_cases hγU : γ ∈ (⋃ i, f i) ∩ Wseq r
            · obtain ⟨i, hγi⟩ := Set.mem_iUnion.mp hγU.1
              refine tendsto_atTop_of_eventually_const (i₀ := i + 1) fun N hN => ?_
              have hγN : γ ∈ (⋃ j ∈ Finset.range N, f j) ∩ Wseq r :=
                ⟨Set.mem_biUnion
                  (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hN)) hγi,
                  hγU.2⟩
              rw [Set.indicator_of_mem hγN, Set.indicator_of_mem hγU]
              simp
            · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => ?_
              have hγN : γ ∉ (⋃ j ∈ Finset.range N, f j) ∩ Wseq r := fun h => hγU
                ⟨by obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp h.1; exact Set.mem_iUnion.mpr ⟨i, hi⟩,
                  h.2⟩
              rw [Set.indicator_of_notMem hγN, Set.indicator_of_notMem hγU]
              simp
        simpa using ht
      have hrpow := (ENNReal.continuous_rpow_const
        (y := 1 / (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp
        hlint_zero
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow
      exact hrpow
  -- Step 3: Any finite-measure Borel indicator 1_E • v lies in S
  have hmem_bor : ∀ (E : Set G) (hE : MeasurableSet E) (hfin : m E < ⊤) (v : F),
      (hmemLp_ind hE hfin v).toLp (E.indicator (fun _ => v)) ∈ S := by
    intro E hE hfin v
    have hfin_r : ∀ r, m (E ∩ Wseq r) < ⊤ := fun r =>
      lt_of_le_of_lt (measure_mono (Set.inter_subset_right.trans subset_closure))
        (hW_oc r).2.measure_lt_top
    suffices ht_lp : Tendsto (fun r =>
        (hmemLp_ind (hE.inter (hW_oc r).1.measurableSet) (hfin_r r) v).toLp
          ((E ∩ Wseq r).indicator (fun _ => v)))
        atTop (𝓝 ((hmemLp_ind hE hfin v).toLp (E.indicator (fun _ => v)))) from
      hS_closed.mem_of_tendsto ht_lp (Eventually.of_forall fun r => hmem_inter r v E hE)
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hcongr : ∀ r, eLpNorm ((((hmemLp_ind (hE.inter (hW_oc r).1.measurableSet)
        (hfin_r r) v).toLp ((E ∩ Wseq r).indicator (fun _ => v)) : Lp F 2 m) : G → F) -
        (((hmemLp_ind hE hfin v).toLp (E.indicator (fun _ => v)) : Lp F 2 m) : G → F)) 2 m =
        (∫⁻ γ, ‖(E ∩ Wseq r).indicator (fun _ => v) γ - E.indicator (fun _ => v) γ‖ₑ ^
          (2 : ℝ≥0∞).toReal ∂m) ^ (1 / (2 : ℝ≥0∞).toReal) := by
      intro r
      have hae : ((((hmemLp_ind (hE.inter (hW_oc r).1.measurableSet) (hfin_r r) v).toLp
          ((E ∩ Wseq r).indicator (fun _ => v)) : Lp F 2 m) : G → F) -
          (((hmemLp_ind hE hfin v).toLp (E.indicator (fun _ => v)) : Lp F 2 m) : G → F)) =ᵐ[m]
          fun γ => (E ∩ Wseq r).indicator (fun _ => v) γ - E.indicator (fun _ => v) γ := by
        filter_upwards [
          (hmemLp_ind (hE.inter (hW_oc r).1.measurableSet) (hfin_r r) v).coeFn_toLp,
          (hmemLp_ind hE hfin v).coeFn_toLp] with γ h1 h2
        simp [Pi.sub_apply, h1, h2]
      rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp_rw [hcongr]
    have hlint_zero : Tendsto (fun r => ∫⁻ γ,
        ‖(E ∩ Wseq r).indicator (fun _ => v) γ - E.indicator (fun _ => v) γ‖ₑ ^
          (2 : ℝ≥0∞).toReal ∂m) atTop (𝓝 0) := by
      have hdom_int : ∫⁻ γ, E.indicator (fun _ => ENNReal.ofReal (‖v‖ ^ 2)) γ ∂m ≠ ⊤ := by
        rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne
      have ht : Tendsto (fun r => ∫⁻ γ,
          ‖(E ∩ Wseq r).indicator (fun _ => v) γ - E.indicator (fun _ => v) γ‖ₑ ^
            (2 : ℝ≥0∞).toReal ∂m) atTop (𝓝 (∫⁻ _ : G, (0 : ℝ≥0∞) ∂m)) := by
        refine tendsto_lintegral_of_dominated_convergence
          (fun γ => E.indicator (fun _ => ENNReal.ofReal (‖v‖ ^ 2)) γ)
          (fun r => (((stronglyMeasurable_const (b := v)).indicator
            (hE.inter (hW_oc r).1.measurableSet)).sub
            ((stronglyMeasurable_const (b := v)).indicator hE)).enorm.pow_const
            (2 : ℝ≥0∞).toReal)
          (fun r => Eventually.of_forall fun γ => ?_) hdom_int
          (Eventually.of_forall fun γ => ?_)
        · dsimp only
          rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
          by_cases hγE : γ ∈ E
          · by_cases hγW : γ ∈ Wseq r <;> simp [hγE, hγW]
          · simp [hγE]
        · have hγ_mem : γ ∈ ⋃ r, Wseq r := hW_univ ▸ Set.mem_univ γ
          obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp hγ_mem
          refine tendsto_atTop_of_eventually_const (i₀ := r₀) fun r hr => ?_
          have hγW : γ ∈ Wseq r := hW_mono hr hr₀
          by_cases hγE : γ ∈ E <;> simp [hγE, hγW]
      simpa using ht
    have hrpow := (ENNReal.continuous_rpow_const
        (y := 1 / (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp
      hlint_zero
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hrpow
    exact hrpow
  -- Step 4: Every Lp.simpleFunc lies in S, then Lp.simpleFunc.dense gives S = ⊤
  have hsf_sub : (Lp.simpleFunc F 2 m : Set (Lp F 2 m)) ⊆ (S : Set (Lp F 2 m)) := by
    intro f hf
    let s : SimpleFunc G F := Lp.simpleFunc.toSimpleFunc ⟨f, hf⟩
    have hs_ae : (f : G → F) =ᵐ[m] s := (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨f, hf⟩).symm
    have hs_memLp : MemLp s 2 m := (Lp.memLp f).ae_eq hs_ae
    have hfib_fin : ∀ y ∈ s.range, y ≠ 0 → m (s ⁻¹' {y}) < ⊤ := by
      intro y _ hy
      have hlt := hs_memLp.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
      have hlint_lt : ∫⁻ γ, ‖s γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
        exact lt_irrefl ⊤ hlt
      have hle : ‖y‖ₑ ^ (2 : ℝ≥0∞).toReal * m (s ⁻¹' {y}) ≤
          ∫⁻ γ, ‖s γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m := by
        calc ‖y‖ₑ ^ (2 : ℝ≥0∞).toReal * m (s ⁻¹' {y})
            = ∫⁻ γ in s ⁻¹' {y}, ‖y‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m := by
              rw [setLIntegral_const]
          _ = ∫⁻ γ in s ⁻¹' {y}, ‖s γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m :=
              setLIntegral_congr_fun (s.measurableSet_fiber y) fun γ hγ => by
                rw [Set.mem_preimage.mp hγ]
          _ ≤ ∫⁻ γ, ‖s γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m := setLIntegral_le_lintegral _ _
      have hy_pos : ‖y‖ₑ ^ (2 : ℝ≥0∞).toReal ≠ 0 := by
        rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm]
        exact pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hy)).ne'
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hy_pos] at hle
      exact not_lt_of_ge hle hlint_lt
    let term : {y : F // y ∈ s.range} → Lp F 2 m := fun y =>
      if hy : y.1 = 0 then 0 else
        (hmemLp_ind (s.measurableSet_fiber y.1) (hfib_fin y.1 y.2 hy) y.1).toLp
          ((s ⁻¹' {y.1}).indicator (fun _ => y.1))
    have hterm_ae : ∀ (t : Finset {y : F // y ∈ s.range}),
        ((∑ y ∈ t, term y : Lp F 2 m) : G → F) =ᵐ[m]
          fun γ => ∑ y ∈ t,
            (if y.1 = 0 then (0 : F) else (s ⁻¹' {y.1}).indicator (fun _ => y.1) γ) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero F 2 m] with γ hγ
        rw [Finset.sum_empty, Finset.sum_empty, hγ, Pi.zero_apply]
      | @insert a t ha iht =>
        simp only [Finset.sum_insert ha]
        by_cases ha0 : a.1 = 0
        · filter_upwards [Lp.coeFn_add (term a) (∑ y ∈ t, term y), Lp.coeFn_zero F 2 m, iht]
            with γ h1 h0 h3
          have hta : term a = 0 := by simp [term, ha0]
          rw [h1, Pi.add_apply, hta, h0, Pi.zero_apply, ha0, if_pos rfl, zero_add, zero_add, h3]
        · filter_upwards [Lp.coeFn_add (term a) (∑ y ∈ t, term y),
            (hmemLp_ind (s.measurableSet_fiber a.1) (hfib_fin a.1 a.2 ha0) a.1).coeFn_toLp,
            iht] with γ h1 h2 h3
          have hta : term a =
              (hmemLp_ind (s.measurableSet_fiber a.1) (hfib_fin a.1 a.2 ha0) a.1).toLp
              ((s ⁻¹' {a.1}).indicator (fun _ => a.1)) := by simp [term, ha0]
          rw [h1, Pi.add_apply, hta, h2, if_neg ha0, h3]
    have hf_eq : f = ∑ y ∈ s.range.attach, term y := by
      apply Lp.ext
      filter_upwards [hs_ae, hterm_ae s.range.attach] with γ h1 h2
      rw [h1, h2]
      have hmem_s : (⟨s γ, s.mem_range_self γ⟩ : {y : F // y ∈ s.range}) ∈ s.range.attach :=
        Finset.mem_attach _ _
      rw [Finset.sum_eq_single ⟨s γ, s.mem_range_self γ⟩]
      · by_cases hs0 : s γ = 0
        · simp [hs0]
        · simp [hs0]
      · intro y _ hyne
        have hne : s γ ≠ y.1 := fun heq => hyne (Subtype.ext heq.symm)
        by_cases hy0 : y.1 = 0
        · simp [hy0]
        · simp [hy0, hne]
      · intro hnot; exact False.elim (hnot hmem_s)
    rw [hf_eq]
    refine S.sum_mem fun y _ => ?_
    dsimp only [term]
    split_ifs with hy0
    · exact S.zero_mem
    · exact hmem_bor (s ⁻¹' {y.1}) (s.measurableSet_fiber y.1) (hfib_fin y.1 y.2 hy0) y.1
  have hdense_S : Dense (S : Set (Lp F 2 m)) :=
    (Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mono hsf_sub
  intro f
  have hmemS : f ∈ (S : Set (Lp F 2 m)) := hS_closed.closure_eq ▸ hdense_S f
  exact hmemS

end BumpAndDensity

/-! ### Section 4: Pullback Field `K` and Fiberwise `L²` Field `L` are Measurable Fields -/

section FieldsAndDisintegration

variable {G G0 : Type}
  [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace G0] [T2Space G0] [LocallyCompactSpace G0] [SecondCountableTopology G0]
  [MeasurableSpace G0] [BorelSpace G0]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G0] [LocallyCompactSpace G0] [SecondCountableTopology G0] in
lemma pullbackIsMeas_isMeasurableField
    (𝒢 : LCHGroupoid G G0) (H : MeasurableHilbertField G0) :
    IsMeasurableField (fun γ : G => H.fiber (𝒢.r γ)) (pullbackIsMeas 𝒢 H) := by
  rcases H.isMeasurableField with ⟨_, _, _, hH_inner, _, e, he_meas, he_dense⟩
  have he_inner : ∀ m k, Measurable (fun x : G0 => ⟪e m x, e k x⟫_ℂ) :=
    fun m k => hH_inner (e m) (e k) (he_meas m) (he_meas k)
  let e' : ℕ → ∀ γ : G, H.fiber (𝒢.r γ) := fun n γ => e n (𝒢.r γ)
  have he'_inner : ∀ m k, Measurable (fun γ : G => ⟪e' m γ, e' k γ⟫_ℂ) :=
    fun m k => (he_inner m k).comp 𝒢.continuous_r.measurable
  have he'_dense : ∀ γ : G,
      Dense (Submodule.span ℂ (Set.range (fun n => e' n γ)) : Set (H.fiber (𝒢.r γ))) :=
    fun γ => he_dense (𝒢.r γ)
  refine isMeasurableField_of_fundamentalSeq (pullbackIsMeas 𝒢 H) e' he'_inner he'_dense ?_
  intro ζ
  constructor
  · intro hζ k; exact hζ (e k) (he_meas k)
  · intro hζ ξ hξ
    have huξ : ∀ j, Measurable (fun γ : G => ⟪gsVec e' j γ, ξ (𝒢.r γ)⟫_ℂ) := by
      intro j
      have h1 : Measurable (fun x : G0 => ⟪gsVec e j x, ξ x⟫_ℂ) :=
        measurable_gsVec_inner e he_inner (fun k => hH_inner (e k) ξ (he_meas k) hξ) j
      exact h1.comp 𝒢.continuous_r.measurable
    have huζ : ∀ j, Measurable (fun γ : G => ⟪gsVec e' j γ, ζ γ⟫_ℂ) :=
      measurable_gsVec_inner e' he'_inner hζ
    refine measurable_of_tendsto_metrizable
      (f := fun N γ => ∑ j ∈ Finset.range N,
        starRingEnd ℂ ⟪gsVec e' j γ, ξ (𝒢.r γ)⟫_ℂ * ⟪gsVec e' j γ, ζ γ⟫_ℂ)
      (fun N => Finset.measurable_sum _ fun j _ =>
        (Complex.continuous_conj.measurable.comp (huξ j)).mul (huζ j))
      (tendsto_pi_nhds.mpr fun γ =>
        (isOrthoBasisSeq_gsVecPt (fun k => e' k γ) (he'_dense γ)).parseval_inner
          (ξ (𝒢.r γ)) (ζ γ))

noncomputable def sectionFromCc
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    (H : MeasurableHilbertField G0)
    (f : G → ℂ) (hf : Continuous f) (hcs : HasCompactSupport f)
    (ξ : ∀ x : G0, H.fiber x) (x : G0) : Lp (H.fiber x) 2 (lam x) :=
  have := hlam.finiteOnCompacts x
  (memLp_of_continuous_hasCompactSupport (m := lam x) hf hcs (ξ x)).toLp (fun γ => f γ • ξ x)

omit [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G0] [LocallyCompactSpace G0] [SecondCountableTopology G0] [BorelSpace G0] in
private lemma inner_sectionFromCc_eq
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    (H : MeasurableHilbertField G0)
    (f : G → ℂ) (hf : Continuous f) (hcs : HasCompactSupport f)
    (ξ : ∀ x : G0, H.fiber x) (η : ∀ x : G0, Lp (H.fiber x) 2 (lam x)) (x : G0) :
    ⟪sectionFromCc 𝒢 lam hlam H f hf hcs ξ x, η x⟫_ℂ =
      ∫ γ : G, starRingEnd ℂ (f γ) * ⟪ξ x, (η x) γ⟫_ℂ ∂(lam x) := by
  have := hlam.finiteOnCompacts x
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_of_continuous_hasCompactSupport (m := lam x) hf hcs (ξ x)).coeFn_toLp]
    with γ hγ
  change ⟪(sectionFromCc 𝒢 lam hlam H f hf hcs ξ x : G → H.fiber x) γ, (η x) γ⟫_ℂ = _
  rw [show (sectionFromCc 𝒢 lam hlam H f hf hcs ξ x : G → H.fiber x) γ = f γ • ξ x from hγ,
    inner_smul_left]

omit [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G0] [LocallyCompactSpace G0] [SecondCountableTopology G0] [BorelSpace G0] in
private lemma inner_sectionFromCc_sectionFromCc
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    (H : MeasurableHilbertField G0)
    (f₁ : G → ℂ) (hf₁ : Continuous f₁) (hcs₁ : HasCompactSupport f₁)
    (f₂ : G → ℂ) (hf₂ : Continuous f₂) (hcs₂ : HasCompactSupport f₂)
    (ξ₁ ξ₂ : ∀ x : G0, H.fiber x) (x : G0) :
    ⟪sectionFromCc 𝒢 lam hlam H f₁ hf₁ hcs₁ ξ₁ x,
        sectionFromCc 𝒢 lam hlam H f₂ hf₂ hcs₂ ξ₂ x⟫_ℂ =
      ⟪ξ₁ x, ξ₂ x⟫_ℂ * ∫ γ : G, starRingEnd ℂ (f₁ γ) * f₂ γ ∂(lam x) := by
  have := hlam.finiteOnCompacts x
  rw [inner_sectionFromCc_eq]
  have hae : (fun γ : G =>
      starRingEnd ℂ (f₁ γ) * ⟪ξ₁ x, (sectionFromCc 𝒢 lam hlam H f₂ hf₂ hcs₂ ξ₂ x) γ⟫_ℂ) =ᵐ[lam x]
      fun γ : G => ⟪ξ₁ x, ξ₂ x⟫_ℂ * (starRingEnd ℂ (f₁ γ) * f₂ γ) := by
    filter_upwards [(memLp_of_continuous_hasCompactSupport (m := lam x) hf₂ hcs₂ (ξ₂ x)).coeFn_toLp]
      with γ hγ
    rw [show (sectionFromCc 𝒢 lam hlam H f₂ hf₂ hcs₂ ξ₂ x : G → H.fiber x) γ = f₂ γ • ξ₂ x from hγ,
      inner_smul_right]
    ring
  rw [integral_congr_ae hae, integral_const_mul]

omit [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G0] [LocallyCompactSpace G0] [SecondCountableTopology G0] in
private lemma measurable_inner_sectionFromCc_sectionFromCc
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    (H : MeasurableHilbertField G0)
    (f₁ : G → ℂ) (hf₁ : Continuous f₁) (hcs₁ : HasCompactSupport f₁)
    (f₂ : G → ℂ) (hf₂ : Continuous f₂) (hcs₂ : HasCompactSupport f₂)
    (ξ₁ ξ₂ : ∀ x : G0, H.fiber x)
    (hξ₁ : H.isMeasurableSection ξ₁) (hξ₂ : H.isMeasurableSection ξ₂) :
    Measurable (fun x : G0 =>
      ⟪sectionFromCc 𝒢 lam hlam H f₁ hf₁ hcs₁ ξ₁ x,
        sectionFromCc 𝒢 lam hlam H f₂ hf₂ hcs₂ ξ₂ x⟫_ℂ) := by
  have hcont_prod : Continuous (fun γ : G => starRingEnd ℂ (f₁ γ) * f₂ γ) :=
    (Complex.continuous_conj.comp hf₁).mul hf₂
  have hcs_prod : HasCompactSupport (fun γ : G => starRingEnd ℂ (f₁ γ) * f₂ γ) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs₂ fun γ hγ => subset_closure ?_
    simp only [Function.mem_support] at hγ ⊢
    intro h0; exact hγ (by simp [h0])
  have heq : (fun x : G0 =>
      ⟪sectionFromCc 𝒢 lam hlam H f₁ hf₁ hcs₁ ξ₁ x,
        sectionFromCc 𝒢 lam hlam H f₂ hf₂ hcs₂ ξ₂ x⟫_ℂ) =
      fun x => ⟪ξ₁ x, ξ₂ x⟫_ℂ * ∫ γ : G, starRingEnd ℂ (f₁ γ) * f₂ γ ∂(lam x) := by
    ext x; exact inner_sectionFromCc_sectionFromCc 𝒢 lam hlam H f₁ hf₁ hcs₁ f₂ hf₂ hcs₂ ξ₁ ξ₂ x
  rw [heq]
  exact (H.isMeasurableField.2.2.2.1 ξ₁ ξ₂ hξ₁ hξ₂).mul
    (hlam.continuous_integral _ hcont_prod hcs_prod).measurable

omit [T2Space G0] [LocallyCompactSpace G0] [SecondCountableTopology G0] in
lemma fiberL2IsMeas_isMeasurableField
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    (H : MeasurableHilbertField G0) :
    IsMeasurableField (fun x : G0 => (Lp (H.fiber x) 2 (lam x) : Type)) (fiberL2IsMeas lam H) := by
  rcases H.isMeasurableField with ⟨_, _, _, _, _, e, he_meas, he_dense⟩
  obtain ⟨g, Wseq, hg_cont, hg_comp, _, hW_oc, hW_mono, hW_univ, happrox⟩ :=
    exists_bump_family (G := G)
  let Eseq : ℕ → ∀ x : G0, (Lp (H.fiber x) 2 (lam x) : Type) := fun p x =>
    sectionFromCc 𝒢 lam hlam H (g (Nat.unpair p).1) (hg_cont (Nat.unpair p).1)
      (hg_comp (Nat.unpair p).1) (e (Nat.unpair p).2) x
  have hE_inner : ∀ p q, Measurable (fun x : G0 => ⟪Eseq p x, Eseq q x⟫_ℂ) :=
    fun p q => measurable_inner_sectionFromCc_sectionFromCc 𝒢 lam hlam H
      _ (hg_cont _) (hg_comp _) _ (hg_cont _) (hg_comp _) _ _ (he_meas _) (he_meas _)
  have hE_dense : ∀ x : G0,
      Dense (Submodule.span ℂ (Set.range (fun p => Eseq p x)) :
        Set (Lp (H.fiber x) 2 (lam x))) := by
    intro x
    have := hlam.finiteOnCompacts x
    exact dense_span_bump_smul g Wseq hg_cont hg_comp hW_oc hW_mono hW_univ happrox
      (lam x) (fun n => e n x) (he_dense x)
  refine isMeasurableField_of_fundamentalSeq (fiberL2IsMeas lam H) Eseq hE_inner hE_dense ?_
  intro η
  constructor
  · intro hη p
    have heq : (fun x : G0 => ⟪Eseq p x, η x⟫_ℂ) =
        fun x : G0 => ∫ γ : G, starRingEnd ℂ (g (Nat.unpair p).1 γ) *
          ⟪e (Nat.unpair p).2 x, (η x) γ⟫_ℂ ∂(lam x) := by
      ext x; exact inner_sectionFromCc_eq 𝒢 lam hlam H _ _ _ _ η x
    rw [heq]
    exact hη _ (hg_cont _) (hg_comp _) _ (he_meas _)
  · intro hη f hf hcs ξ hξ
    have heq : (fun x : G0 => ∫ γ : G, starRingEnd ℂ (f γ) * ⟪ξ x, (η x) γ⟫_ℂ ∂(lam x)) =
        fun x : G0 => ⟪sectionFromCc 𝒢 lam hlam H f hf hcs ξ x, η x⟫_ℂ := by
      ext x; exact (inner_sectionFromCc_eq 𝒢 lam hlam H f hf hcs ξ η x).symm
    rw [heq]
    have hu1 : ∀ j, Measurable (fun x : G0 =>
        ⟪gsVec Eseq j x, sectionFromCc 𝒢 lam hlam H f hf hcs ξ x⟫_ℂ) :=
      measurable_gsVec_inner Eseq hE_inner fun p =>
        measurable_inner_sectionFromCc_sectionFromCc 𝒢 lam hlam H
          _ (hg_cont _) (hg_comp _) f hf hcs _ ξ (he_meas _) hξ
    have hu2 : ∀ j, Measurable (fun x : G0 => ⟪gsVec Eseq j x, η x⟫_ℂ) :=
      measurable_gsVec_inner Eseq hE_inner hη
    refine measurable_of_tendsto_metrizable
      (f := fun N x => ∑ j ∈ Finset.range N,
        starRingEnd ℂ ⟪gsVec Eseq j x, sectionFromCc 𝒢 lam hlam H f hf hcs ξ x⟫_ℂ *
          ⟪gsVec Eseq j x, η x⟫_ℂ)
      (fun N => Finset.measurable_sum _ fun j _ =>
        (Complex.continuous_conj.measurable.comp (hu1 j)).mul (hu2 j))
      (tendsto_pi_nhds.mpr fun x =>
        (isOrthoBasisSeq_gsVecPt (fun p => Eseq p x) (hE_dense x)).parseval_inner _ (η x))

/-! ### Section 5: Disintegration Restriction Map and Linear Isometry -/

omit [T2Space G0] [LocallyCompactSpace G0] [SecondCountableTopology G0] in
private lemma measurable_integral_haarSystem
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    {h : G → ℂ} (hh : Measurable h)
    {A : Set G0} (hA : MeasurableSet A) (hint : ∀ x ∈ A, Integrable h (lam x)) :
    Measurable (fun x : G0 => if x ∈ A then ∫ γ : G, h γ ∂(lam x) else 0) := by
  have hlam_m : Measurable lam := measurable_haarSystem 𝒢 lam hlam
  have hreal : ∀ (φ : G → ℝ), Measurable φ → (∀ x ∈ A, Integrable φ (lam x)) →
      Measurable (fun x : G0 => if x ∈ A then ∫ γ : G, φ γ ∂(lam x) else 0) := by
    intro φ hφ hφ_int
    let φp : G → ℝ := fun γ => max (φ γ) 0
    let φm : G → ℝ := fun γ => max (-(φ γ)) 0
    have hφp_m : Measurable φp := hφ.max measurable_const
    have hφm_m : Measurable φm := hφ.neg.max measurable_const
    have hmp : Measurable (fun x : G0 => (∫⁻ γ : G, ENNReal.ofReal (φp γ) ∂(lam x)).toReal) :=
      ((Measure.measurable_lintegral (ENNReal.continuous_ofReal.measurable.comp hφp_m)).comp
        hlam_m).ennreal_toReal
    have hmm : Measurable (fun x : G0 => (∫⁻ γ : G, ENNReal.ofReal (φm γ) ∂(lam x)).toReal) :=
      ((Measure.measurable_lintegral (ENNReal.continuous_ofReal.measurable.comp hφm_m)).comp
        hlam_m).ennreal_toReal
    have heq : (fun x : G0 => if x ∈ A then ∫ γ : G, φ γ ∂(lam x) else 0) =
        fun x => if x ∈ A then
          (∫⁻ γ : G, ENNReal.ofReal (φp γ) ∂(lam x)).toReal -
            (∫⁻ γ : G, ENNReal.ofReal (φm γ) ∂(lam x)).toReal else 0 := by
      ext x
      split_ifs with hx
      · have hix := hφ_int x hx
        have hixp : Integrable φp (lam x) :=
          hix.norm.mono' hφp_m.aestronglyMeasurable (Eventually.of_forall fun γ => by
            simp only [φp, Real.norm_of_nonneg (le_max_right _ _)]
            exact max_le (le_abs_self _) (abs_nonneg _))
        have hixm : Integrable φm (lam x) :=
          hix.norm.mono' hφm_m.aestronglyMeasurable (Eventually.of_forall fun γ => by
            simp only [φm, Real.norm_of_nonneg (le_max_right _ _)]
            exact max_le (neg_le_abs _) (abs_nonneg _))
        have hsplit : φ = fun γ => φp γ - φm γ := by
          ext γ; simp only [φp, φm]
          by_cases h0 : 0 ≤ φ γ
          · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right (le_of_not_ge h0), max_eq_left (by linarith), zero_sub, neg_neg]
        have hnn_p : (0 : G → ℝ) ≤ᵐ[lam x] φp :=
          Eventually.of_forall fun γ => le_max_right (φ γ) 0
        have hnn_m : (0 : G → ℝ) ≤ᵐ[lam x] φm :=
          Eventually.of_forall fun γ => le_max_right (-(φ γ)) 0
        rw [hsplit, integral_sub hixp hixm,
          integral_eq_lintegral_of_nonneg_ae hnn_p hφp_m.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae hnn_m hφm_m.aestronglyMeasurable]
      · rfl
    rw [heq]
    exact Measurable.ite hA (hmp.sub hmm) measurable_const
  have hre := hreal (fun γ => (h γ).re) (Complex.continuous_re.measurable.comp hh)
    (fun x hx => (hint x hx).re)
  have him := hreal (fun γ => (h γ).im) (Complex.continuous_im.measurable.comp hh)
    (fun x hx => (hint x hx).im)
  have heq : (fun x : G0 => if x ∈ A then ∫ γ : G, h γ ∂(lam x) else 0) =
      fun x => ((if x ∈ A then ∫ γ : G, (h γ).re ∂(lam x) else 0 : ℝ) : ℂ) +
        Complex.I * ((if x ∈ A then ∫ γ : G, (h γ).im ∂(lam x) else 0 : ℝ) : ℂ) := by
    ext x
    split_ifs with hx
    · have hix := hint x hx
      have hre_eq : (∫ γ : G, h γ ∂(lam x)).re = ∫ γ : G, (h γ).re ∂(lam x) :=
        (Complex.reCLM.integral_comp_comm hix).symm
      have him_eq : (∫ γ : G, h γ ∂(lam x)).im = ∫ γ : G, (h γ).im ∂(lam x) :=
        (Complex.imCLM.integral_comp_comm hix).symm
      rw [← hre_eq, ← him_eq, mul_comm Complex.I, Complex.re_add_im]
    · simp
  rw [heq]
  exact (Complex.continuous_ofReal.measurable.comp hre).add
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp him))

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G0] [SecondCountableTopology G0] in
private lemma stronglyMeasurable_fiberRestrict
    (𝒢 : LCHGroupoid G G0) (H : MeasurableHilbertField G0)
    {f : ∀ γ : G, H.fiber (𝒢.r γ)} (hf : pullbackIsMeas 𝒢 H f) (x : G0) :
    StronglyMeasurable (fiberRestrict 𝒢 H f x) := by
  rcases H.isMeasurableField with ⟨_, _, _, hH_inner, _, e, he_meas, he_dense⟩
  have he_inner : ∀ m k, Measurable (fun y : G0 => ⟪e m y, e k y⟫_ℂ) :=
    fun m k => hH_inner (e m) (e k) (he_meas m) (he_meas k)
  let e' : ℕ → ∀ γ : G, H.fiber (𝒢.r γ) := fun n γ => e n (𝒢.r γ)
  have he'_inner : ∀ m k, Measurable (fun γ : G => ⟪e' m γ, e' k γ⟫_ℂ) :=
    fun m k => (he_inner m k).comp 𝒢.continuous_r.measurable
  have hfu : ∀ j, Measurable (fun γ : G => ⟪gsVec e' j γ, f γ⟫_ℂ) :=
    measurable_gsVec_inner e' he'_inner (fun k => hf (e k) (he_meas k))
  have hfib_meas : MeasurableSet (𝒢.r ⁻¹' {x}) :=
    isClosed_singleton.preimage 𝒢.continuous_r |>.measurableSet
  let approx : ℕ → G → H.fiber x := fun N γ =>
    ∑ j ∈ Finset.range N, (if 𝒢.r γ = x then ⟪gsVec e' j γ, f γ⟫_ℂ else 0) • gsVec e j x
  have happrox_sm : ∀ N, StronglyMeasurable (approx N) := fun N =>
    Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      (Measurable.ite hfib_meas (hfu j) measurable_const).stronglyMeasurable.smul
        stronglyMeasurable_const
  refine stronglyMeasurable_of_tendsto atTop happrox_sm (tendsto_pi_nhds.mpr fun γ => ?_)
  by_cases hγ : 𝒢.r γ = x
  · have ht := (isOrthoBasisSeq_gsVecPt (fun k => e k x) (he_dense x)).proj_tendsto
      (fiberRestrict 𝒢 H f x γ)
    refine ht.congr fun N => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [if_pos hγ]
    congr 1
    unfold fiberRestrict
    rw [dif_pos hγ]
    subst hγ
    rfl
  · refine tendsto_const_nhds.congr fun N => ?_
    simp [approx, fiberRestrict, hγ]

/-- Fiberwise restriction map `T_sec` from sections of `K` to sections of `L`. -/
noncomputable def T_sec
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (H : MeasurableHilbertField G0)
    (f : ∀ γ : G, H.fiber (𝒢.r γ)) (x : G0) : Lp (H.fiber x) 2 (lam x) :=
  if h : MemLp (fiberRestrict 𝒢 H f x) 2 (lam x) then
    h.toLp (fiberRestrict 𝒢 H f x)
  else 0

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [T2Space G0] [LocallyCompactSpace G0] [SecondCountableTopology G0] [BorelSpace G0] in
private lemma fiberRestrict_norm_ae
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    (H : MeasurableHilbertField G0) (f : ∀ γ : G, H.fiber (𝒢.r γ)) (x : G0) :
    ∀ᵐ γ ∂(lam x), ‖fiberRestrict 𝒢 H f x γ‖ = ‖f γ‖ := by
  have hae : ∀ᵐ γ ∂(lam x), 𝒢.r γ = x := by
    rw [ae_iff]
    exact hlam.support_subset x
  filter_upwards [hae] with γ hγ
  unfold fiberRestrict
  rw [dif_pos hγ]
  subst hγ
  rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G0] [SecondCountableTopology G0] in
private lemma memLp_fiberRestrict_iff
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    (H : MeasurableHilbertField G0) {f : ∀ γ : G, H.fiber (𝒢.r γ)} (hf : pullbackIsMeas 𝒢 H f)
    (x : G0) :
    MemLp (fiberRestrict 𝒢 H f x) 2 (lam x) ↔
      ∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(lam x) < ⊤ := by
  have hsm : AEStronglyMeasurable (fiberRestrict 𝒢 H f x) (lam x) :=
    (stronglyMeasurable_fiberRestrict 𝒢 H hf x).aestronglyMeasurable
  have hlint : ∫⁻ γ : G, ‖fiberRestrict 𝒢 H f x γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(lam x) =
      ∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(lam x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [fiberRestrict_norm_ae 𝒢 lam hlam H f x] with γ hγ
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, hγ,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  constructor
  · intro hm
    have hlt := hm.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), hlint] at hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl ⊤ hlt
  · intro hlt
    refine ⟨hsm, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), hlint]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne

omit [LocallyCompactSpace G0] [SecondCountableTopology G0] in
private lemma T_sec_properties
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    (μ : Measure G0) (H : MeasurableHilbertField G0)
    {f : ∀ γ : G, H.fiber (𝒢.r γ)}
    (hf : IsSquareIntegrable (fun γ : G => H.fiber (𝒢.r γ)) (pullbackIsMeas 𝒢 H)
      (inducedMeasure lam μ) f) :
    IsSquareIntegrable (fun x : G0 => (Lp (H.fiber x) 2 (lam x) : Type))
      (fiberL2IsMeas lam H) μ (T_sec 𝒢 lam H f) ∧
    (∀ᵐ x ∂μ, MemLp (fiberRestrict 𝒢 H f x) 2 (lam x)) ∧
    (∀ᵐ x ∂μ, ∀ᵐ γ ∂(lam x), (T_sec 𝒢 lam H f x) γ = fiberRestrict 𝒢 H f x γ) ∧
    (∫ x : G0, ‖T_sec 𝒢 lam H f x‖ ^ 2 ∂μ = ∫ γ : G, ‖f γ‖ ^ 2 ∂(inducedMeasure lam μ)) := by
  have hK := pullbackIsMeas_isMeasurableField 𝒢 H
  have hlam_m : Measurable lam := measurable_haarSystem 𝒢 lam hlam
  have hnorm_sq_m : Measurable (fun γ : G => ENNReal.ofReal (‖f γ‖ ^ 2)) := by
    have heq : (fun γ : G => ENNReal.ofReal (‖f γ‖ ^ 2)) =
        fun γ => ENNReal.ofReal (⟪f γ, f γ⟫_ℂ).re := by
      ext γ; rw [inner_self_re_eq_sq]
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp
      (Complex.continuous_re.measurable.comp (hK.2.2.2.1 f f hf.1 hf.1))
  have hbind : ∫⁻ x : G0, (∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(lam x)) ∂μ =
      ∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(inducedMeasure lam μ) := by
    unfold inducedMeasure
    exact (Measure.lintegral_bind hlam_m.aemeasurable hnorm_sq_m.aemeasurable).symm
  have hae_lt : ∀ᵐ x ∂μ, ∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(lam x) < ⊤ :=
    ae_lt_top ((Measure.measurable_lintegral hnorm_sq_m).comp hlam_m) (by rw [hbind]; exact hf.2.ne)
  have hae_memLp : ∀ᵐ x ∂μ, MemLp (fiberRestrict 𝒢 H f x) 2 (lam x) := by
    filter_upwards [hae_lt] with x hx
    exact (memLp_fiberRestrict_iff 𝒢 lam hlam H hf.1 x).mpr hx
  have hae_eq : ∀ᵐ x ∂μ, ∀ᵐ γ ∂(lam x), (T_sec 𝒢 lam H f x) γ = fiberRestrict 𝒢 H f x γ := by
    filter_upwards [hae_memLp] with x hx
    simp only [T_sec, dif_pos hx]
    exact hx.coeFn_toLp
  have hT_meas : fiberL2IsMeas lam H (T_sec 𝒢 lam H f) := by
    intro fc hfc hcs ξ hξ
    let A : Set G0 := {x : G0 | ∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(lam x) < ⊤}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt ((Measure.measurable_lintegral hnorm_sq_m).comp hlam_m) measurable_const
    let h_int : G → ℂ := fun γ => starRingEnd ℂ (fc γ) * ⟪ξ (𝒢.r γ), f γ⟫_ℂ
    have hh_meas : Measurable h_int :=
      (Complex.continuous_conj.measurable.comp hfc.measurable).mul (hf.1 ξ hξ)
    have hh_integrable : ∀ x ∈ A, Integrable h_int (lam x) := by
      intro x hxA
      have := hlam.finiteOnCompacts x
      have hmem1 : MemLp (fun γ => fc γ • ξ x) 2 (lam x) :=
        memLp_of_continuous_hasCompactSupport hfc hcs (ξ x)
      have hmem2 : MemLp (fiberRestrict 𝒢 H f x) 2 (lam x) :=
        (memLp_fiberRestrict_iff 𝒢 lam hlam H hf.1 x).mpr hxA
      have hprod_int :
          Integrable (fun γ : G => ⟪fc γ • ξ x, fiberRestrict 𝒢 H f x γ⟫_ℂ) (lam x) := by
        have hmul_int :
            Integrable (fun γ : G => ‖fc γ • ξ x‖ * ‖fiberRestrict 𝒢 H f x γ‖) (lam x) :=
          MemLp.integrable_mul hmem1.norm hmem2.norm
        refine hmul_int.mono' (hmem1.aestronglyMeasurable.inner hmem2.aestronglyMeasurable)
          (Eventually.of_forall fun γ => norm_inner_le_norm _ _)
      refine hprod_int.congr ?_
      have hae_r : ∀ᵐ γ ∂(lam x), 𝒢.r γ = x := by
        rw [ae_iff]; exact hlam.support_subset x
      filter_upwards [hae_r] with γ hγ
      simp only [h_int, inner_smul_left, fiberRestrict, dif_pos hγ]
      subst hγ
      rfl
    have heq_fn : (fun x : G0 => ∫ γ : G, starRingEnd ℂ (fc γ) *
        ⟪ξ x, (T_sec 𝒢 lam H f x) γ⟫_ℂ ∂(lam x)) =
        fun x : G0 => if x ∈ A then ∫ γ : G, h_int γ ∂(lam x) else 0 := by
      ext x
      by_cases hxA : x ∈ A
      · rw [if_pos hxA]
        have hm : MemLp (fiberRestrict 𝒢 H f x) 2 (lam x) :=
          (memLp_fiberRestrict_iff 𝒢 lam hlam H hf.1 x).mpr hxA
        have hae_r : ∀ᵐ γ ∂(lam x), 𝒢.r γ = x := by
          rw [ae_iff]; exact hlam.support_subset x
        refine integral_congr_ae ?_
        filter_upwards [hm.coeFn_toLp, hae_r] with γ h1 hγ
        simp only [T_sec, dif_pos hm, h_int]
        rw [h1]
        simp only [fiberRestrict, dif_pos hγ]
        subst hγ
        rfl
      · rw [if_neg hxA]
        have hnm : ¬ MemLp (fiberRestrict 𝒢 H f x) 2 (lam x) :=
          fun hm => hxA ((memLp_fiberRestrict_iff 𝒢 lam hlam H hf.1 x).mp hm)
        simp only [T_sec, dif_neg hnm]
        have hz : (fun γ : G => starRingEnd ℂ (fc γ) *
            ⟪ξ x, ((0 : Lp (H.fiber x) 2 (lam x)) : G → H.fiber x) γ⟫_ℂ) =ᵐ[lam x]
            fun _ => (0 : ℂ) := by
          filter_upwards [Lp.coeFn_zero (H.fiber x) 2 (lam x)] with γ hγ
          rw [hγ, Pi.zero_apply, inner_zero_right, mul_zero]
        rw [integral_congr_ae hz, integral_zero]
    rw [heq_fn]
    have hcongr_ite : (fun x : G0 => if x ∈ A then ∫ γ : G, h_int γ ∂(lam x) else 0) =
        fun x : G0 => @ite ℂ (x ∈ A) (Classical.propDecidable _) (∫ γ : G, h_int γ ∂(lam x)) 0 := by
      ext x; by_cases hxA : x ∈ A <;> simp [hxA]
    rw [hcongr_ite]
    exact measurable_integral_haarSystem 𝒢 lam hlam hh_meas hA_meas hh_integrable
  have hnorm_ae_x : ∀ᵐ x ∂μ,
      ENNReal.ofReal (‖T_sec 𝒢 lam H f x‖ ^ 2) =
        ∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(lam x) := by
    filter_upwards [hae_memLp, hae_lt] with x hm hlt
    have hnorm_sq : ‖T_sec 𝒢 lam H f x‖ ^ 2 =
        (∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(lam x)).toReal := by
      have h1 := Lp.norm_def (T_sec 𝒢 lam H f x)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h1
      have hlint : ∫⁻ γ : G, ‖(T_sec 𝒢 lam H f x) γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(lam x) =
          ∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(lam x) := by
        refine lintegral_congr_ae ?_
        filter_upwards
          [show ((T_sec 𝒢 lam H f x : Lp (H.fiber x) 2 (lam x)) : G → H.fiber x) =ᵐ[lam x]
            fiberRestrict 𝒢 H f x from by simp only [T_sec, dif_pos hm]; exact hm.coeFn_toLp,
          fiberRestrict_norm_ae 𝒢 lam hlam H f x] with γ h1' h2'
        rw [h1', ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, h2',
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [h1, hlint, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
    rw [hnorm_sq, ENNReal.ofReal_toReal hlt.ne]
  have hlint_eq : ∫⁻ x : G0, ENNReal.ofReal (‖T_sec 𝒢 lam H f x‖ ^ 2) ∂μ =
      ∫⁻ γ : G, ENNReal.ofReal (‖f γ‖ ^ 2) ∂(inducedMeasure lam μ) :=
    (lintegral_congr_ae hnorm_ae_x).trans hbind
  have hT_sq : IsSquareIntegrable (fun x : G0 => (Lp (H.fiber x) 2 (lam x) : Type))
      (fiberL2IsMeas lam H) μ (T_sec 𝒢 lam H f) :=
    ⟨hT_meas, hlint_eq.symm ▸ hf.2⟩
  have hL := fiberL2IsMeas_isMeasurableField 𝒢 lam hlam H
  have hint_eq : ∫ x : G0, ‖T_sec 𝒢 lam H f x‖ ^ 2 ∂μ =
      ∫ γ : G, ‖f γ‖ ^ 2 ∂(inducedMeasure lam μ) := by
    have hm1 : Measurable (fun x : G0 => ‖T_sec 𝒢 lam H f x‖ ^ 2) := by
      have heq : (fun x : G0 => ‖T_sec 𝒢 lam H f x‖ ^ 2) =
          fun x => (⟪T_sec 𝒢 lam H f x, T_sec 𝒢 lam H f x⟫_ℂ).re := by
        ext x; rw [inner_self_re_eq_sq]
      rw [heq]
      exact Complex.continuous_re.measurable.comp (hL.2.2.2.1 _ _ hT_meas hT_meas)
    have hm2 : Measurable (fun γ : G => ‖f γ‖ ^ 2) := by
      have heq : (fun γ : G => ‖f γ‖ ^ 2) = fun γ => (⟪f γ, f γ⟫_ℂ).re := by
        ext γ; rw [inner_self_re_eq_sq]
      rw [heq]
      exact Complex.continuous_re.measurable.comp (hK.2.2.2.1 f f hf.1 hf.1)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        hm1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        hm2.aestronglyMeasurable, hlint_eq]
  exact ⟨hT_sq, hae_memLp, hae_eq, hint_eq⟩

/-! ### Section 6: Unitary Isomorphism and Final Theorem -/

private lemma directIntegral_eq_of_ae_eq
    {X : Type} [MeasurableSpace X]
    {fiber : X → Type}
    [∀ x, NormedAddCommGroup (fiber x)]
    [∀ x, InnerProductSpace ℂ (fiber x)]
    [∀ x, CompleteSpace (fiber x)]
    {isMeas : (∀ x, fiber x) → Prop} {μ : Measure X}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {q : (∀ x, fiber x) → E}
    (hF : IsMeasurableField fiber isMeas)
    (hE : IsDirectIntegral fiber isMeas μ E q)
    {ξ η : ∀ x, fiber x}
    (hξ : IsSquareIntegrable fiber isMeas μ ξ)
    (hη : IsSquareIntegrable fiber isMeas μ η)
    (hae : ∀ᵐ x ∂μ, ξ x = η x) :
    q ξ = q η := by
  rcases hF with ⟨_, hadd, hsmul, hinner, _, _, _, _⟩
  have hneg : IsSquareIntegrable fiber isMeas μ (fun x => (-1 : ℂ) • η x) :=
    ⟨hsmul (-1) η hη.1, by simpa using hη.2⟩
  have hdiff_meas : isMeas (fun x => ξ x + (-1 : ℂ) • η x) :=
    hadd ξ _ hξ.1 hneg.1
  have hdiff_ae : ∀ᵐ x ∂μ, ξ x + (-1 : ℂ) • η x = 0 := by
    filter_upwards [hae] with x hx; simp [hx]
  have hdiff_sq : IsSquareIntegrable fiber isMeas μ (fun x => ξ x + (-1 : ℂ) • η x) := by
    refine ⟨hdiff_meas, ?_⟩
    have h0 : ∫⁻ x, ENNReal.ofReal (‖ξ x + (-1 : ℂ) • η x‖ ^ 2) ∂μ = 0 := by
      have hae0 : (fun x => ENNReal.ofReal (‖ξ x + (-1 : ℂ) • η x‖ ^ 2)) =ᵐ[μ] fun _ => 0 := by
        filter_upwards [hdiff_ae] with x hx
        rw [hx, norm_zero, zero_pow (by norm_num), ENNReal.ofReal_zero]
      rw [lintegral_congr_ae hae0, lintegral_zero]
    rw [h0]; exact ENNReal.zero_lt_top
  have h0 : ⟪q (fun x => ξ x + (-1 : ℂ) • η x), q (fun x => ξ x + (-1 : ℂ) • η x)⟫_ℂ = 0 := by
    rw [hE.2.2.2 _ _ hdiff_sq hdiff_sq]
    have hae0 : (fun x => ⟪ξ x + (-1 : ℂ) • η x, ξ x + (-1 : ℂ) • η x⟫_ℂ) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hdiff_ae] with x hx
      rw [hx, inner_zero_right]
    rw [integral_congr_ae hae0, integral_zero]
  have hq0 := inner_self_eq_zero.mp h0
  rw [hE.2.1 _ _ hξ hneg, hE.2.2.1 (-1) η hη, neg_one_smul] at hq0
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hq0)

omit [LocallyCompactSpace G0] [SecondCountableTopology G0] in
lemma exists_unitary_disintegration
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (hlam : LeftHaarSystem 𝒢 lam)
    (μ : Measure G0) (H : MeasurableHilbertField G0)
    (E₁ E₂ : Type)
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (q₁ : (∀ γ : G, H.fiber (𝒢.r γ)) → E₁)
    (q₂ : (∀ x : G0, (Lp (H.fiber x) 2 (lam x) : Type)) → E₂)
    (hE₁ : IsDirectIntegral (fun γ : G => H.fiber (𝒢.r γ)) (pullbackIsMeas 𝒢 H)
      (inducedMeasure lam μ) E₁ q₁)
    (hE₂ : IsDirectIntegral (fun x : G0 => (Lp (H.fiber x) 2 (lam x) : Type))
      (fiberL2IsMeas lam H) μ E₂ q₂) :
    ∃ U : E₁ ≃ₗᵢ[ℂ] E₂,
      ∀ f : ∀ γ : G, H.fiber (𝒢.r γ),
        IsSquareIntegrable (fun γ : G => H.fiber (𝒢.r γ)) (pullbackIsMeas 𝒢 H)
          (inducedMeasure lam μ) f →
        ∃ g : ∀ x : G0, (Lp (H.fiber x) 2 (lam x) : Type),
          IsSquareIntegrable (fun x : G0 => (Lp (H.fiber x) 2 (lam x) : Type))
            (fiberL2IsMeas lam H) μ g ∧
          U (q₁ f) = q₂ g ∧
          ∀ᵐ x ∂μ, ∀ᵐ γ ∂(lam x), (g x) γ = fiberRestrict 𝒢 H f x γ := by
  let ν := inducedMeasure lam μ
  let K : G → Type := fun γ => H.fiber (𝒢.r γ)
  let L : G0 → Type := fun x => Lp (H.fiber x) 2 (lam x)
  have hK := pullbackIsMeas_isMeasurableField 𝒢 H
  have hL := fiberL2IsMeas_isMeasurableField 𝒢 lam hlam H
  have hlam_m : Measurable lam := measurable_haarSystem 𝒢 lam hlam
  -- Helper: square-integrability closed under +, smul
  have hK_add_sq : ∀ {f₁ f₂}, IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f₁ →
      IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f₂ →
      IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν (fun γ => f₁ γ + f₂ γ) := by
    intro f₁ f₂ hf₁ hf₂
    have hm1 : Measurable (fun γ => ENNReal.ofReal (‖f₁ γ‖ ^ 2)) := by
      have heq : (fun γ => ENNReal.ofReal (‖f₁ γ‖ ^ 2)) =
          fun γ => ENNReal.ofReal (⟪f₁ γ, f₁ γ⟫_ℂ).re := by
        ext γ; rw [inner_self_re_eq_sq]
      rw [heq]
      exact ENNReal.continuous_ofReal.measurable.comp
        (Complex.continuous_re.measurable.comp (hK.2.2.2.1 f₁ f₁ hf₁.1 hf₁.1))
    refine ⟨hK.2.1 f₁ f₂ hf₁.1 hf₂.1, ?_⟩
    have hle : ∫⁻ γ, ENNReal.ofReal (‖f₁ γ + f₂ γ‖ ^ 2) ∂ν ≤
        2 * ∫⁻ γ, ENNReal.ofReal (‖f₁ γ‖ ^ 2) ∂ν + 2 * ∫⁻ γ, ENNReal.ofReal (‖f₂ γ‖ ^ 2) ∂ν := by
      rw [← lintegral_const_mul' 2 _ (by norm_num), ← lintegral_const_mul' 2 _ (by norm_num),
        ← lintegral_add_left (hm1.const_mul 2)]
      refine lintegral_mono fun γ => ?_
      have h1 : ‖f₁ γ + f₂ γ‖ ^ 2 ≤ 2 * ‖f₁ γ‖ ^ 2 + 2 * ‖f₂ γ‖ ^ 2 := by
        have ht := norm_add_le (f₁ γ) (f₂ γ)
        nlinarith [sq_nonneg (‖f₁ γ‖ - ‖f₂ γ‖), norm_nonneg (f₁ γ + f₂ γ)]
      calc ENNReal.ofReal (‖f₁ γ + f₂ γ‖ ^ 2)
          ≤ ENNReal.ofReal (2 * ‖f₁ γ‖ ^ 2 + 2 * ‖f₂ γ‖ ^ 2) := ENNReal.ofReal_le_ofReal h1
        _ = 2 * ENNReal.ofReal (‖f₁ γ‖ ^ 2) + 2 * ENNReal.ofReal (‖f₂ γ‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hf₁.2, ENNReal.mul_lt_top (by norm_num) hf₂.2⟩)
  have hK_smul_sq : ∀ (c : ℂ) {f}, IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f →
      IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν (fun γ => c • f γ) := by
    intro c f hf
    refine ⟨hK.2.2.1 c f hf.1, ?_⟩
    have heq : (fun γ => ENNReal.ofReal (‖c • f γ‖ ^ 2)) =
        fun γ => ENNReal.ofReal (‖c‖ ^ 2) * ENNReal.ofReal (‖f γ‖ ^ 2) := by
      ext γ; rw [norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2
  have hT_add : ∀ {f₁ f₂}, IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f₁ →
      IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f₂ →
      q₂ (T_sec 𝒢 lam H (fun γ => f₁ γ + f₂ γ)) =
        q₂ (T_sec 𝒢 lam H f₁) + q₂ (T_sec 𝒢 lam H f₂) := by
    intro f₁ f₂ hf₁ hf₂
    have hp1 := T_sec_properties 𝒢 lam hlam μ H hf₁
    have hp2 := T_sec_properties 𝒢 lam hlam μ H hf₂
    have hp12 := T_sec_properties 𝒢 lam hlam μ H (hK_add_sq hf₁ hf₂)
    rw [← hE₂.2.1 _ _ hp1.1 hp2.1]
    have hL_add_sq : IsSquareIntegrable L (fiberL2IsMeas lam H) μ
        (fun x => T_sec 𝒢 lam H f₁ x + T_sec 𝒢 lam H f₂ x) := by
      refine ⟨hL.2.1 _ _ hp1.1.1 hp2.1.1, ?_⟩
      have hm1 : Measurable (fun x => ENNReal.ofReal (‖T_sec 𝒢 lam H f₁ x‖ ^ 2)) := by
        have heq : (fun x => ENNReal.ofReal (‖T_sec 𝒢 lam H f₁ x‖ ^ 2)) =
            fun x => ENNReal.ofReal (⟪T_sec 𝒢 lam H f₁ x, T_sec 𝒢 lam H f₁ x⟫_ℂ).re := by
          ext x; rw [inner_self_re_eq_sq]
        rw [heq]
        exact ENNReal.continuous_ofReal.measurable.comp
          (Complex.continuous_re.measurable.comp (hL.2.2.2.1 _ _ hp1.1.1 hp1.1.1))
      have hle : ∫⁻ x, ENNReal.ofReal (‖T_sec 𝒢 lam H f₁ x + T_sec 𝒢 lam H f₂ x‖ ^ 2) ∂μ ≤
          2 * ∫⁻ x, ENNReal.ofReal (‖T_sec 𝒢 lam H f₁ x‖ ^ 2) ∂μ +
            2 * ∫⁻ x, ENNReal.ofReal (‖T_sec 𝒢 lam H f₂ x‖ ^ 2) ∂μ := by
        rw [← lintegral_const_mul' 2 _ (by norm_num), ← lintegral_const_mul' 2 _ (by norm_num),
          ← lintegral_add_left (hm1.const_mul 2)]
        refine lintegral_mono fun x => ?_
        have h1 : ‖T_sec 𝒢 lam H f₁ x + T_sec 𝒢 lam H f₂ x‖ ^ 2 ≤
            2 * ‖T_sec 𝒢 lam H f₁ x‖ ^ 2 + 2 * ‖T_sec 𝒢 lam H f₂ x‖ ^ 2 := by
          have ht := norm_add_le (T_sec 𝒢 lam H f₁ x) (T_sec 𝒢 lam H f₂ x)
          nlinarith [sq_nonneg (‖T_sec 𝒢 lam H f₁ x‖ - ‖T_sec 𝒢 lam H f₂ x‖),
            norm_nonneg (T_sec 𝒢 lam H f₁ x + T_sec 𝒢 lam H f₂ x)]
        calc ENNReal.ofReal (‖T_sec 𝒢 lam H f₁ x + T_sec 𝒢 lam H f₂ x‖ ^ 2)
            ≤ ENNReal.ofReal (2 * ‖T_sec 𝒢 lam H f₁ x‖ ^ 2 + 2 * ‖T_sec 𝒢 lam H f₂ x‖ ^ 2) :=
              ENNReal.ofReal_le_ofReal h1
          _ = 2 * ENNReal.ofReal (‖T_sec 𝒢 lam H f₁ x‖ ^ 2) +
              2 * ENNReal.ofReal (‖T_sec 𝒢 lam H f₂ x‖ ^ 2) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
      exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) hp1.1.2, ENNReal.mul_lt_top (by norm_num) hp2.1.2⟩)
    refine directIntegral_eq_of_ae_eq hL hE₂ hp12.1 hL_add_sq ?_
    filter_upwards [hp1.2.2.1, hp2.2.2.1, hp12.2.2.1] with x h1 h2 h12
    apply Lp.ext
    filter_upwards [h12, Lp.coeFn_add (T_sec 𝒢 lam H f₁ x) (T_sec 𝒢 lam H f₂ x), h1, h2]
      with γ ha hb hc hd
    rw [ha, hb, Pi.add_apply, hc, hd]
    unfold fiberRestrict
    split_ifs with hr
    · subst hr; rfl
    · simp
  have hT_smul : ∀ (c : ℂ) {f}, IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f →
      q₂ (T_sec 𝒢 lam H (fun γ => c • f γ)) = c • q₂ (T_sec 𝒢 lam H f) := by
    intro c f hf
    have hp := T_sec_properties 𝒢 lam hlam μ H hf
    have hpc := T_sec_properties 𝒢 lam hlam μ H (hK_smul_sq c hf)
    rw [← hE₂.2.2.1 c _ hp.1]
    have hL_sm_sq : IsSquareIntegrable L (fiberL2IsMeas lam H) μ
        (fun x => c • T_sec 𝒢 lam H f x) := by
      refine ⟨hL.2.2.1 c _ hp.1.1, ?_⟩
      have heq : (fun x => ENNReal.ofReal (‖c • T_sec 𝒢 lam H f x‖ ^ 2)) =
          fun x => ENNReal.ofReal (‖c‖ ^ 2) * ENNReal.ofReal (‖T_sec 𝒢 lam H f x‖ ^ 2) := by
        ext x; rw [norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.1.2
    refine directIntegral_eq_of_ae_eq hL hE₂ hpc.1 hL_sm_sq ?_
    filter_upwards [hp.2.2.1, hpc.2.2.1] with x h1 hc
    apply Lp.ext
    filter_upwards [hc, Lp.coeFn_smul c (T_sec 𝒢 lam H f x), h1] with γ ha hb hd
    rw [ha, hb, Pi.smul_apply, hd]
    unfold fiberRestrict
    split_ifs with hr
    · subst hr; rfl
    · simp
  have hT_norm : ∀ {f}, IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f →
      ‖q₂ (T_sec 𝒢 lam H f)‖ = ‖q₁ f‖ := by
    intro f hf
    have hp := T_sec_properties 𝒢 lam hlam μ H hf
    have hsq : ‖q₂ (T_sec 𝒢 lam H f)‖ ^ 2 = ‖q₁ f‖ ^ 2 := by
      have h1 : ‖q₂ (T_sec 𝒢 lam H f)‖ ^ 2 = ∫ x : G0, ‖T_sec 𝒢 lam H f x‖ ^ 2 ∂μ := by
        rw [← inner_self_re_eq_sq, hE₂.2.2.2 _ _ hp.1 hp.1]
        have hint : Integrable (fun x : G0 => ⟪T_sec 𝒢 lam H f x, T_sec 𝒢 lam H f x⟫_ℂ) μ := by
          have hm : Measurable (fun x : G0 => ⟪T_sec 𝒢 lam H f x, T_sec 𝒢 lam H f x⟫_ℂ) :=
            hL.2.2.2.1 _ _ hp.1.1 hp.1.1
          refine ⟨hm.aestronglyMeasurable, ?_⟩
          have heq : (fun x : G0 => ‖⟪T_sec 𝒢 lam H f x, T_sec 𝒢 lam H f x⟫_ℂ‖ₑ) =
              fun x => ENNReal.ofReal (‖T_sec 𝒢 lam H f x‖ ^ 2) := by
            ext x
            rw [inner_self_eq_norm_sq_to_K, ← ofReal_norm, norm_pow,
              RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
          rw [HasFiniteIntegral, heq]
          exact hp.1.2
        have hre_eq : (∫ x : G0, ⟪T_sec 𝒢 lam H f x, T_sec 𝒢 lam H f x⟫_ℂ ∂μ).re =
            ∫ x : G0, (⟪T_sec 𝒢 lam H f x, T_sec 𝒢 lam H f x⟫_ℂ).re ∂μ :=
          (Complex.reCLM.integral_comp_comm hint).symm
        rw [hre_eq]
        exact integral_congr_ae (Eventually.of_forall fun x => inner_self_re_eq_sq _)
      have h2 : ‖q₁ f‖ ^ 2 = ∫ γ : G, ‖f γ‖ ^ 2 ∂ν := by
        rw [← inner_self_re_eq_sq, hE₁.2.2.2 _ _ hf hf]
        have hint : Integrable (fun γ : G => ⟪f γ, f γ⟫_ℂ) ν := by
          have hm : Measurable (fun γ : G => ⟪f γ, f γ⟫_ℂ) := hK.2.2.2.1 f f hf.1 hf.1
          refine ⟨hm.aestronglyMeasurable, ?_⟩
          have heq : (fun γ : G => ‖⟪f γ, f γ⟫_ℂ‖ₑ) = fun γ => ENNReal.ofReal (‖f γ‖ ^ 2) := by
            ext γ
            rw [inner_self_eq_norm_sq_to_K, ← ofReal_norm, norm_pow,
              RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
          rw [HasFiniteIntegral, heq]
          exact hf.2
        have hre_eq : (∫ γ : G, ⟪f γ, f γ⟫_ℂ ∂ν).re = ∫ γ : G, (⟪f γ, f γ⟫_ℂ).re ∂ν :=
          (Complex.reCLM.integral_comp_comm hint).symm
        rw [hre_eq]
        exact integral_congr_ae (Eventually.of_forall fun γ => inner_self_re_eq_sq _)
      rw [h1, h2, hp.2.2.2]
    nlinarith [norm_nonneg (q₂ (T_sec 𝒢 lam H f)), norm_nonneg (q₁ f)]
  have hT_wd : ∀ {f₁ f₂}, IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f₁ →
      IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f₂ → q₁ f₁ = q₁ f₂ →
      q₂ (T_sec 𝒢 lam H f₁) = q₂ (T_sec 𝒢 lam H f₂) := by
    intro f₁ f₂ hf₁ hf₂ hq
    have hdiff := hK_add_sq hf₁ (hK_smul_sq (-1) hf₂)
    have hn : ‖q₂ (T_sec 𝒢 lam H (fun γ => f₁ γ + (-1 : ℂ) • f₂ γ))‖ = 0 := by
      rw [hT_norm hdiff, hE₁.2.1 _ _ hf₁ (hK_smul_sq (-1) hf₂), hE₁.2.2.1 (-1) f₂ hf₂, hq]
      simp
    have h0 := norm_eq_zero.mp hn
    rw [hT_add hf₁ (hK_smul_sq (-1) hf₂), hT_smul (-1) hf₂, neg_one_smul] at h0
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
  -- Build LinearIsometry U_iso : E₁ →ₗᵢ[ℂ] E₂
  let rep₁ : E₁ → ∀ γ : G, K γ := fun v => (hE₁.1 v).choose
  have hrep₁_sq : ∀ v, IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν (rep₁ v) :=
    fun v => (hE₁.1 v).choose_spec.1
  have hrep₁_q : ∀ v, q₁ (rep₁ v) = v := fun v => (hE₁.1 v).choose_spec.2
  let ufun : E₁ → E₂ := fun v => q₂ (T_sec 𝒢 lam H (rep₁ v))
  have hufun_q : ∀ f, IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f →
      ufun (q₁ f) = q₂ (T_sec 𝒢 lam H f) :=
    fun f hf => hT_wd (hrep₁_sq (q₁ f)) hf (hrep₁_q (q₁ f))
  let U_iso : E₁ →ₗᵢ[ℂ] E₂ :=
    { toLinearMap :=
        { toFun := ufun
          map_add' := fun v w => by
            have hsum := hK_add_sq (hrep₁_sq v) (hrep₁_sq w)
            have hq : q₁ (fun γ => rep₁ v γ + rep₁ w γ) = v + w := by
              rw [hE₁.2.1 _ _ (hrep₁_sq v) (hrep₁_sq w), hrep₁_q v, hrep₁_q w]
            rw [← hq, hufun_q _ hsum, hT_add (hrep₁_sq v) (hrep₁_sq w)]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            have hsm := hK_smul_sq c (hrep₁_sq v)
            have hq : q₁ (fun γ => c • rep₁ v γ) = c • v := by
              rw [hE₁.2.2.1 c _ (hrep₁_sq v), hrep₁_q v]
            rw [← hq, hufun_q _ hsm, hT_smul c (hrep₁_sq v)] }
      norm_map' := fun v => by
        change ‖q₂ (T_sec 𝒢 lam H (rep₁ v))‖ = ‖v‖
        rw [hT_norm (hrep₁_sq v), hrep₁_q v] }
  -- Prove U_iso is surjective via U_iso.rangeᗮ = ⊥
  have hrange_closed : IsClosed (U_iso.toLinearMap.range : Set E₂) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq y hseq htend
    have hpre : ∀ k, ∃ x : E₁, U_iso x = seq k := hseq
    let xs : ℕ → E₁ := fun k => (hpre k).choose
    have hxs : ∀ k, U_iso (xs k) = seq k := fun k => (hpre k).choose_spec
    have hcauchy : CauchySeq xs := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hd : dist (xs m) (xs n) = dist (seq m) (seq n) := by
        rw [← hxs m, ← hxs n, U_iso.dist_map]
      rw [hd]
      exact hN m hm n hn
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hUx : Tendsto seq atTop (𝓝 (U_iso x)) :=
      ((U_iso.continuous.tendsto x).comp hx).congr fun k => hxs k
    exact ⟨x, tendsto_nhds_unique hUx htend⟩
  have : CompleteSpace U_iso.toLinearMap.range := hrange_closed.completeSpace_coe
  have hsurj : Function.Surjective U_iso := by
    have htop : U_iso.toLinearMap.range = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff]
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_orthogonal] at hy
      obtain ⟨η, hη_sq, hq₂η⟩ := hE₂.1 y
      rcases H.isMeasurableField with ⟨_, _, _, _, _, e, he_meas, he_dense⟩
      obtain ⟨g, Wseq, hg_cont, hg_comp, _, hW_oc, hW_mono, hW_univ, happrox⟩ :=
        exists_bump_family (G := G)
      let Eseq : ℕ → ∀ x : G0, L x := fun p x =>
        sectionFromCc 𝒢 lam hlam H (g (Nat.unpair p).1) (hg_cont (Nat.unpair p).1)
          (hg_comp (Nat.unpair p).1) (e (Nat.unpair p).2) x
      have hE_dense : ∀ x : G0,
          Dense (Submodule.span ℂ (Set.range (fun p => Eseq p x)) : Set (L x)) := by
        intro x
        have := hlam.finiteOnCompacts x
        exact dense_span_bump_smul g Wseq hg_cont hg_comp hW_oc hW_mono hW_univ happrox
          (lam x) (fun n => e n x) (he_dense x)
      -- Show for every p : ℕ, ⟪Eseq p x, η x⟫_ℂ = 0 for μ-a.e. x
      have hae_orth : ∀ p : ℕ, ∀ᵐ x ∂μ, ⟪Eseq p x, η x⟫_ℂ = 0 := by
        intro p
        set k := (Nat.unpair p).1
        set n := (Nat.unpair p).2
        have hEp_meas : fiberL2IsMeas lam H (Eseq p) := by
          intro fc hfc hcs ξ hξ
          have heq : (fun x : G0 => ∫ γ : G, starRingEnd ℂ (fc γ) *
              ⟪ξ x, (Eseq p x) γ⟫_ℂ ∂(lam x)) =
              fun x => ⟪sectionFromCc 𝒢 lam hlam H fc hfc hcs ξ x, Eseq p x⟫_ℂ := by
            ext x; exact (inner_sectionFromCc_eq 𝒢 lam hlam H fc hfc hcs ξ (Eseq p) x).symm
          rw [heq]
          exact measurable_inner_sectionFromCc_sectionFromCc 𝒢 lam hlam H
            fc hfc hcs _ (hg_cont k) (hg_comp k) ξ (e n) hξ (he_meas n)
        have hEp_norm_m : Measurable (fun x : G0 => ‖Eseq p x‖) := by
          have heq : (fun x : G0 => ‖Eseq p x‖) =
              fun x => Real.sqrt (⟪Eseq p x, Eseq p x⟫_ℂ).re := by
            ext x; rw [inner_self_re_eq_sq, Real.sqrt_sq (norm_nonneg _)]
          rw [heq]
          exact (Complex.continuous_re.measurable.comp (hL.2.2.2.1 _ _ hEp_meas hEp_meas)).sqrt
        have hη_norm_m : Measurable (fun x : G0 => ‖η x‖) := by
          have heq : (fun x : G0 => ‖η x‖) = fun x => Real.sqrt (⟪η x, η x⟫_ℂ).re := by
            ext x; rw [inner_self_re_eq_sq, Real.sqrt_sq (norm_nonneg _)]
          rw [heq]
          exact (Complex.continuous_re.measurable.comp (hL.2.2.2.1 _ _ hη_sq.1 hη_sq.1)).sqrt
        have hinner_m : Measurable (fun x : G0 => ⟪Eseq p x, η x⟫_ℂ) :=
          hL.2.2.2.1 _ _ hEp_meas hη_sq.1
        -- Key integral vanishing on any bounded finite-measure Borel set B
        have hint_zero : ∀ (B : Set G0) (hB : MeasurableSet B) (hB_fin : μ B < ⊤) (M : ℝ),
            (∀ x ∈ B, ‖Eseq p x‖ ≤ M) → ∫ x in B, ⟪Eseq p x, η x⟫_ℂ ∂μ = 0 := by
          intro B hB hB_fin M hBM
          let fB : ∀ γ : G, K γ := fun γ => (if 𝒢.r γ ∈ B then g k γ else 0) • e n (𝒢.r γ)
          have hfB_meas : pullbackIsMeas 𝒢 H fB := by
            intro ξ hξ
            have heq : (fun γ : G => ⟪ξ (𝒢.r γ), fB γ⟫_ℂ) =
                fun γ => (if 𝒢.r γ ∈ B then g k γ else 0) * ⟪ξ (𝒢.r γ), e n (𝒢.r γ)⟫_ℂ := by
              ext γ; simp only [fB, inner_smul_right]
            rw [heq]
            exact (Measurable.ite (hB.preimage 𝒢.continuous_r.measurable)
              (hg_cont k).measurable measurable_const).mul
              ((H.isMeasurableField.2.2.2.1 ξ (e n) hξ (he_meas n)).comp 𝒢.continuous_r.measurable)
          have hfB_lint : ∫⁻ γ : G, ENNReal.ofReal (‖fB γ‖ ^ 2) ∂ν < ⊤ := by
            have hm_sq : Measurable (fun γ : G => ENNReal.ofReal (‖fB γ‖ ^ 2)) := by
              have heq : (fun γ : G => ENNReal.ofReal (‖fB γ‖ ^ 2)) =
                  fun γ => ENNReal.ofReal (⟪fB γ, fB γ⟫_ℂ).re := by
                ext γ; rw [inner_self_re_eq_sq]
              rw [heq]
              exact ENNReal.continuous_ofReal.measurable.comp
                (Complex.continuous_re.measurable.comp (hK.2.2.2.1 fB fB hfB_meas hfB_meas))
            change ∫⁻ γ : G, ENNReal.ofReal (‖fB γ‖ ^ 2) ∂(μ.bind lam) < ⊤
            rw [Measure.lintegral_bind hlam_m.aemeasurable hm_sq.aemeasurable]
            have hpt : ∀ x : G0, ∫⁻ γ : G, ENNReal.ofReal (‖fB γ‖ ^ 2) ∂(lam x) ≤
                B.indicator (fun _ => ENNReal.ofReal ((max M 0) ^ 2)) x := by
              intro x
              have hae_r : ∀ᵐ γ ∂(lam x), 𝒢.r γ = x := by
                rw [ae_iff]; exact hlam.support_subset x
              by_cases hxB : x ∈ B
              · rw [Set.indicator_of_mem hxB]
                have := hlam.finiteOnCompacts x
                have hlint_E : ∫⁻ γ : G, ENNReal.ofReal (‖fB γ‖ ^ 2) ∂(lam x) =
                    ENNReal.ofReal (‖Eseq p x‖ ^ 2) := by
                  have h1 := Lp.norm_def (Eseq p x)
                  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h1
                  have hlt_E : ∫⁻ γ : G, ‖(Eseq p x) γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(lam x) < ⊤ := by
                    have hmE := (Lp.memLp (Eseq p x)).eLpNorm_lt_top
                    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hmE
                    by_contra htop
                    rw [not_lt, top_le_iff] at htop
                    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hmE
                    exact lt_irrefl ⊤ hmE
                  have hcon : ∫⁻ γ : G, ENNReal.ofReal (‖fB γ‖ ^ 2) ∂(lam x) =
                      ∫⁻ γ : G, ‖(Eseq p x) γ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(lam x) := by
                    refine lintegral_congr_ae ?_
                    filter_upwards [hae_r,
                      (memLp_of_continuous_hasCompactSupport (m := lam x) (hg_cont k) (hg_comp k)
                        (e n x)).coeFn_toLp] with γ hγ hEγ
                    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
                      ← ENNReal.ofReal_pow (norm_nonneg _)]
                    have hE_eq : (Eseq p x) γ = g k γ • e n x := hEγ
                    rw [hE_eq]
                    subst hγ
                    simp only [fB, if_pos hxB]
                  rw [hcon, h1, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
                    ← Real.rpow_mul ENNReal.toReal_nonneg]
                  norm_num
                  simpa [ENNReal.toReal_ofNat] using (ENNReal.ofReal_toReal hlt_E.ne).symm
                rw [hlint_E]
                refine ENNReal.ofReal_le_ofReal ?_
                have hleM : ‖Eseq p x‖ ≤ max M 0 := le_trans (hBM x hxB) (le_max_left M 0)
                nlinarith [norm_nonneg (Eseq p x), le_max_right M 0]
              · rw [Set.indicator_of_notMem hxB]
                have hz : (fun γ : G => ENNReal.ofReal (‖fB γ‖ ^ 2)) =ᵐ[lam x] fun _ => 0 := by
                  filter_upwards [hae_r] with γ hγ
                  simp [fB, hγ, hxB]
                rw [lintegral_congr_ae hz, lintegral_zero]
            calc ∫⁻ x : G0, (∫⁻ γ : G, ENNReal.ofReal (‖fB γ‖ ^ 2) ∂(lam x)) ∂μ
                ≤ ∫⁻ x : G0, B.indicator (fun _ => ENNReal.ofReal ((max M 0) ^ 2)) x ∂μ :=
                  lintegral_mono hpt
              _ = ENNReal.ofReal ((max M 0) ^ 2) * μ B := by
                  rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
              _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_fin
          have hfB_sq : IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν fB := ⟨hfB_meas, hfB_lint⟩
          have hpB := T_sec_properties 𝒢 lam hlam μ H hfB_sq
          have horth : ⟪U_iso (q₁ fB), y⟫_ℂ = 0 := hy (U_iso (q₁ fB)) ⟨q₁ fB, rfl⟩
          rw [← hq₂η, show U_iso (q₁ fB) = q₂ (T_sec 𝒢 lam H fB) from hufun_q fB hfB_sq,
            hE₂.2.2.2 _ _ hpB.1 hη_sq] at horth
          have hT_eq : ∀ᵐ x ∂μ, T_sec 𝒢 lam H fB x = if x ∈ B then Eseq p x else 0 := by
            filter_upwards [hpB.2.2.1] with x hx
            have hae_r : ∀ᵐ γ ∂(lam x), 𝒢.r γ = x := by
              rw [ae_iff]; exact hlam.support_subset x
            apply Lp.ext
            by_cases hxB : x ∈ B
            · rw [if_pos hxB]
              have := hlam.finiteOnCompacts x
              filter_upwards [hx, hae_r,
                (memLp_of_continuous_hasCompactSupport (m := lam x) (hg_cont k) (hg_comp k)
                  (e n x)).coeFn_toLp] with γ h1 hγ h2
              rw [h1, show (Eseq p x) γ = g k γ • e n x from h2]
              unfold fiberRestrict
              rw [dif_pos hγ]
              subst hγ
              simp [fB, hxB]
            · rw [if_neg hxB]
              filter_upwards [hx, hae_r, Lp.coeFn_zero (H.fiber x) 2 (lam x)] with γ h1 hγ h0
              rw [h1, h0]
              unfold fiberRestrict
              rw [dif_pos hγ]
              subst hγ
              simp [fB, hxB]
          have hind_eq : ∫ x in B, ⟪Eseq p x, η x⟫_ℂ ∂μ =
              ∫ x : G0, ⟪T_sec 𝒢 lam H fB x, η x⟫_ℂ ∂μ := by
            rw [← integral_indicator hB]
            refine integral_congr_ae ?_
            filter_upwards [hT_eq] with x hx
            rw [hx]
            by_cases hxB : x ∈ B <;> simp [hxB]
          rw [hind_eq, horth]
        -- Helper: for any measurable real component φ bounded by ‖Eseq p x‖ * ‖η x‖,
        -- vanishing integral on every bounded finite-measure Borel set forces φ = 0 μ-a.e.
        have hint_inner_on : ∀ (S : Set G0), MeasurableSet S → μ S < ⊤ →
            (∃ M : ℝ, ∀ x ∈ S, ‖Eseq p x‖ ≤ M) →
            IntegrableOn (fun x : G0 => ⟪Eseq p x, η x⟫_ℂ) S μ := by
          intro S hS hS_fin ⟨M, hSM⟩
          refine ⟨hinner_m.aestronglyMeasurable, ?_⟩
          have hbound : ∀ x ∈ S, ‖⟪Eseq p x, η x⟫_ℂ‖ₑ ≤
              ENNReal.ofReal (max M 0) * (1 + ENNReal.ofReal (‖η x‖ ^ 2)) := by
            intro x hxS
            rw [← ofReal_norm]
            have h1 : ‖⟪Eseq p x, η x⟫_ℂ‖ ≤ max M 0 * (1 + ‖η x‖ ^ 2) := by
              have hcs := norm_inner_le_norm (𝕜 := ℂ) (Eseq p x) (η x)
              have hleM : ‖Eseq p x‖ ≤ max M 0 := le_trans (hSM x hxS) (le_max_left M 0)
              have hsq : ‖η x‖ ≤ 1 + ‖η x‖ ^ 2 := by nlinarith [sq_nonneg (‖η x‖ - 1)]
              calc ‖⟪Eseq p x, η x⟫_ℂ‖ ≤ ‖Eseq p x‖ * ‖η x‖ := hcs
                _ ≤ max M 0 * ‖η x‖ := by gcongr
                _ ≤ max M 0 * (1 + ‖η x‖ ^ 2) := by gcongr
            calc ENNReal.ofReal ‖⟪Eseq p x, η x⟫_ℂ‖
                ≤ ENNReal.ofReal (max M 0 * (1 + ‖η x‖ ^ 2)) := ENNReal.ofReal_le_ofReal h1
              _ = ENNReal.ofReal (max M 0) * (1 + ENNReal.ofReal (‖η x‖ ^ 2)) := by
                rw [ENNReal.ofReal_mul (le_max_right M 0),
                  ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
          calc ∫⁻ x in S, ‖⟪Eseq p x, η x⟫_ℂ‖ₑ ∂μ
              ≤ ∫⁻ x in S, ENNReal.ofReal (max M 0) * (1 + ENNReal.ofReal (‖η x‖ ^ 2)) ∂μ :=
                setLIntegral_mono_ae' hS (Eventually.of_forall hbound)
            _ = ENNReal.ofReal (max M 0) * ∫⁻ x in S, (1 + ENNReal.ofReal (‖η x‖ ^ 2)) ∂μ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            _ = ENNReal.ofReal (max M 0) * (μ S + ∫⁻ x in S, ENNReal.ofReal (‖η x‖ ^ 2) ∂μ) := by
                rw [lintegral_add_left measurable_const, lintegral_one, Measure.restrict_apply_univ]
            _ ≤ ENNReal.ofReal (max M 0) * (μ S + ∫⁻ x : G0, ENNReal.ofReal (‖η x‖ ^ 2) ∂μ) := by
                gcongr; exact Measure.restrict_le_self
            _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                (ENNReal.add_lt_top.mpr ⟨hS_fin, hη_sq.2⟩)
        have hae_comp_zero : ∀ (φ : G0 → ℝ), Measurable φ →
            (∀ (S : Set G0), MeasurableSet S → μ S < ⊤ → (∃ M : ℝ, ∀ x ∈ S, ‖Eseq p x‖ ≤ M) →
              IntegrableOn φ S μ ∧ ∫ x in S, φ x ∂μ = 0) →
            ∀ᵐ x ∂μ, η x ≠ 0 → φ x = 0 := by
          intro φ hφ hφ_prop
          have hslice : ∀ (m M : ℕ), ∀ᵐ x ∂μ,
              (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖η x‖ → ‖Eseq p x‖ ≤ (M : ℝ) → φ x = 0 := by
            intro m M
            let B : Set G0 := {x : G0 | (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖η x‖ ∧ ‖Eseq p x‖ ≤ (M : ℝ)}
            have hB_meas : MeasurableSet B :=
              (measurableSet_le measurable_const hη_norm_m).inter
                (measurableSet_le hEp_norm_m measurable_const)
            have hB_fin : μ B < ⊤ := by
              have hpos : (0 : ℝ) < ((1 : ℝ) / ((m : ℝ) + 1)) ^ 2 := by positivity
              have hle : ENNReal.ofReal (((1 : ℝ) / ((m : ℝ) + 1)) ^ 2) * μ B ≤
                  ∫⁻ x : G0, ENNReal.ofReal (‖η x‖ ^ 2) ∂μ := by
                calc ENNReal.ofReal (((1 : ℝ) / ((m : ℝ) + 1)) ^ 2) * μ B
                    = ∫⁻ x in B, ENNReal.ofReal (((1 : ℝ) / ((m : ℝ) + 1)) ^ 2) ∂μ := by
                      rw [setLIntegral_const]
                  _ ≤ ∫⁻ x in B, ENNReal.ofReal (‖η x‖ ^ 2) ∂μ :=
                      setLIntegral_mono_ae' hB_meas (Eventually.of_forall fun x hx =>
                        ENNReal.ofReal_le_ofReal (by
                          have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖η x‖ := hx.1
                          have h0 : (0 : ℝ) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by positivity
                          nlinarith [norm_nonneg (η x)]))
                  _ ≤ ∫⁻ x : G0, ENNReal.ofReal (‖η x‖ ^ 2) ∂μ :=
                      setLIntegral_le_lintegral _ _
              by_contra htop
              rw [not_lt, top_le_iff] at htop
              rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at hle
              exact not_lt_of_ge hle hη_sq.2
            have hpos_zero : μ (B ∩ {x | 0 < φ x}) = 0 := by
              let S := B ∩ {x | 0 < φ x}
              have hS_meas : MeasurableSet S := hB_meas.inter (measurableSet_lt measurable_const hφ)
              have hS_fin : μ S < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB_fin
              obtain ⟨hS_int, hS_int0⟩ := hφ_prop S hS_meas hS_fin ⟨M, fun x hx => hx.1.2⟩
              have hnn : 0 ≤ᵐ[μ.restrict S] φ :=
                (ae_restrict_iff' hS_meas).mpr (Eventually.of_forall fun x hx => le_of_lt hx.2)
              rw [integral_eq_lintegral_of_nonneg_ae hnn hφ.aestronglyMeasurable] at hS_int0
              have hlt_top : ∫⁻ x in S, ENNReal.ofReal (φ x) ∂μ ≠ ⊤ := by
                have hfi := hS_int.hasFiniteIntegral
                refine ne_top_of_le_ne_top hfi.ne (setLIntegral_mono_ae' hS_meas
                  (Eventually.of_forall fun x hx => ?_))
                rw [← ofReal_norm, Real.norm_of_nonneg (le_of_lt hx.2)]
              have hl0 : ∫⁻ x in S, ENNReal.ofReal (φ x) ∂μ = 0 :=
                (ENNReal.toReal_eq_zero_iff _).mp hS_int0 |>.resolve_right hlt_top
              have hae0 := (lintegral_eq_zero_iff
                (ENNReal.continuous_ofReal.measurable.comp hφ)).mp hl0
              have hae_false : ∀ᵐ x ∂(μ.restrict S), False := by
                filter_upwards [hae0, (ae_restrict_iff' hS_meas).mpr
                  (Eventually.of_forall fun x hx => hx.2)] with x hx0 hpos
                exact not_le_of_gt hpos (ENNReal.ofReal_eq_zero.mp hx0)
              have hmu0 : (μ.restrict S) Set.univ = 0 := by
                rw [← measure_empty (μ := μ.restrict S)]
                exact measure_congr (by filter_upwards [hae_false] with x hx; exact False.elim hx)
              simpa [Measure.restrict_apply_univ] using hmu0
            have hneg_zero : μ (B ∩ {x | φ x < 0}) = 0 := by
              let S := B ∩ {x | φ x < 0}
              have hS_meas : MeasurableSet S := hB_meas.inter (measurableSet_lt hφ measurable_const)
              have hS_fin : μ S < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB_fin
              obtain ⟨hS_int, hS_int0⟩ := hφ_prop S hS_meas hS_fin ⟨M, fun x hx => hx.1.2⟩
              have hneg_int0 : ∫ x in S, -φ x ∂μ = 0 := by rw [integral_neg, hS_int0, neg_zero]
              have hnn : 0 ≤ᵐ[μ.restrict S] (fun x => -φ x) :=
                (ae_restrict_iff' hS_meas).mpr
                  (Eventually.of_forall fun x hx => le_of_lt (neg_pos.mpr hx.2))
              rw [integral_eq_lintegral_of_nonneg_ae hnn hφ.neg.aestronglyMeasurable] at hneg_int0
              have hlt_top : ∫⁻ x in S, ENNReal.ofReal (-φ x) ∂μ ≠ ⊤ := by
                have hfi := hS_int.neg.hasFiniteIntegral
                refine ne_top_of_le_ne_top hfi.ne (setLIntegral_mono_ae' hS_meas
                  (Eventually.of_forall fun x hx => ?_))
                rw [← ofReal_norm, Pi.neg_apply, Real.norm_of_nonneg (le_of_lt (neg_pos.mpr hx.2))]
              have hl0 : ∫⁻ x in S, ENNReal.ofReal (-φ x) ∂μ = 0 :=
                (ENNReal.toReal_eq_zero_iff _).mp hneg_int0 |>.resolve_right hlt_top
              have hae0 := (lintegral_eq_zero_iff
                (ENNReal.continuous_ofReal.measurable.comp hφ.neg)).mp hl0
              have hae_false : ∀ᵐ x ∂(μ.restrict S), False := by
                filter_upwards [hae0, (ae_restrict_iff' hS_meas).mpr
                  (Eventually.of_forall fun x hx => hx.2)] with x hx0 hneg
                exact not_le_of_gt (neg_pos.mpr hneg) (ENNReal.ofReal_eq_zero.mp hx0)
              have hmu0 : (μ.restrict S) Set.univ = 0 := by
                rw [← measure_empty (μ := μ.restrict S)]
                exact measure_congr (by filter_upwards [hae_false] with x hx; exact False.elim hx)
              simpa [Measure.restrict_apply_univ] using hmu0
            have hnot_pos : ∀ᵐ x ∂μ, x ∉ B ∩ {x | 0 < φ x} := by
              rw [ae_iff]
              have heq : {a : G0 | ¬ a ∉ B ∩ {x | 0 < φ x}} = B ∩ {x | 0 < φ x} := by
                ext a; simp
              rw [heq]; exact hpos_zero
            have hnot_neg : ∀ᵐ x ∂μ, x ∉ B ∩ {x | φ x < 0} := by
              rw [ae_iff]
              have heq : {a : G0 | ¬ a ∉ B ∩ {x | φ x < 0}} = B ∩ {x | φ x < 0} := by
                ext a; simp
              rw [heq]; exact hneg_zero
            filter_upwards [hnot_pos, hnot_neg] with x hnp hnn h1 h2
            have hxB : x ∈ B := ⟨h1, h2⟩
            have hle0 : φ x ≤ 0 := not_lt.mp fun hp => hnp ⟨hxB, hp⟩
            have hge0 : 0 ≤ φ x := not_lt.mp fun hn => hnn ⟨hxB, hn⟩
            exact le_antisymm hle0 hge0
          have hall : ∀ᵐ x ∂μ, ∀ m M : ℕ,
              (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖η x‖ → ‖Eseq p x‖ ≤ (M : ℝ) → φ x = 0 :=
            ae_all_iff.mpr fun m => ae_all_iff.mpr fun M => hslice m M
          filter_upwards [hall] with x hx hne
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
          obtain ⟨M, hM⟩ := exists_nat_ge ‖Eseq p x‖
          exact hx m M (le_of_lt hm) hM
        have hae_re : ∀ᵐ x ∂μ, η x ≠ 0 → (⟪Eseq p x, η x⟫_ℂ).re = 0 :=
          hae_comp_zero (fun x => (⟪Eseq p x, η x⟫_ℂ).re)
            (Complex.continuous_re.measurable.comp hinner_m) fun S hS hS_fin ⟨M, hSM⟩ => by
              have hint := hint_inner_on S hS hS_fin ⟨M, hSM⟩
              refine ⟨hint.re, ?_⟩
              have hre_eq : ∫ x in S, (⟪Eseq p x, η x⟫_ℂ).re ∂μ =
                  (∫ x in S, ⟪Eseq p x, η x⟫_ℂ ∂μ).re :=
                Complex.reCLM.integral_comp_comm hint
              rw [hre_eq, hint_zero S hS hS_fin M hSM, Complex.zero_re]
        have hae_im : ∀ᵐ x ∂μ, η x ≠ 0 → (⟪Eseq p x, η x⟫_ℂ).im = 0 :=
          hae_comp_zero (fun x => (⟪Eseq p x, η x⟫_ℂ).im)
            (Complex.continuous_im.measurable.comp hinner_m) fun S hS hS_fin ⟨M, hSM⟩ => by
              have hint := hint_inner_on S hS hS_fin ⟨M, hSM⟩
              refine ⟨hint.im, ?_⟩
              have him_eq : ∫ x in S, (⟪Eseq p x, η x⟫_ℂ).im ∂μ =
                  (∫ x in S, ⟪Eseq p x, η x⟫_ℂ ∂μ).im :=
                Complex.imCLM.integral_comp_comm hint
              rw [him_eq, hint_zero S hS hS_fin M hSM, Complex.zero_im]
        filter_upwards [hae_re, hae_im] with x hre him
        by_cases hη0 : η x = 0
        · rw [hη0]; exact inner_zero_right _
        · exact Complex.ext (hre hη0) (him hη0)
      -- Combine countable family of a.e. zero inner products to get η = 0 μ-a.e.
      have hae_all : ∀ᵐ x ∂μ, ∀ p : ℕ, ⟪Eseq p x, η x⟫_ℂ = 0 := ae_all_iff.mpr hae_orth
      have hae_zero : ∀ᵐ x ∂μ, η x = 0 := by
        filter_upwards [hae_all] with x hx
        have hspan : ∀ w ∈ Submodule.span ℂ (Set.range (fun p => Eseq p x)), ⟪w, η x⟫_ℂ = 0 := by
          intro w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨p, rfl⟩; exact hx p
          · exact inner_zero_left _
          · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
          · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
        have hcont : Continuous (fun w : L x => ⟪w, η x⟫_ℂ) := continuous_id.inner continuous_const
        have hclosed_zero : IsClosed {w : L x | ⟪w, η x⟫_ℂ = 0} :=
          isClosed_eq hcont continuous_const
        have hall_w : ∀ w : L x, ⟪w, η x⟫_ℂ = 0 := fun w =>
          hclosed_zero.closure_subset_iff.mpr hspan (hE_dense x w)
        exact inner_self_eq_zero.mp (hall_w (η x))
      have hy0 : y = 0 := by
        rw [← hq₂η]
        have hz_sq : IsSquareIntegrable L (fiberL2IsMeas lam H) μ (fun _ => 0) :=
          ⟨hL.1, by simp⟩
        have hq0 : q₂ (fun _ => 0) = 0 := by
          have := hE₂.2.2.1 0 (fun _ => 0) hz_sq
          simpa using this
        rw [← hq0]
        exact directIntegral_eq_of_ae_eq hL hE₂ hη_sq hz_sq hae_zero
      rw [Submodule.mem_bot]
      exact hy0
    intro w
    have hw : w ∈ U_iso.toLinearMap.range := htop ▸ Submodule.mem_top
    exact hw
  refine ⟨LinearIsometryEquiv.ofSurjective U_iso hsurj, ?_⟩
  intro f hf
  have hp := T_sec_properties 𝒢 lam hlam μ H hf
  exact ⟨T_sec 𝒢 lam H f, hp.1, hufun_q f hf, hp.2.2.1⟩

end FieldsAndDisintegration

end MO265239Proof
theorem OMA.solution : type_of% @OMA.S_mo_265239.main := by
  intro G G0 _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 lam hlam μ _ H
  have hK := MO265239Proof.pullbackIsMeas_isMeasurableField 𝒢 H
  have hL := MO265239Proof.fiberL2IsMeas_isMeasurableField 𝒢 lam hlam H
  refine ⟨hK, hL, ?_, ?_, ?_⟩
  · exact MO265239Proof.exists_directIntegral (OMA.S_mo_265239.pullbackIsMeas 𝒢 H) hK
      (OMA.S_mo_265239.inducedMeasure lam μ)
  · exact MO265239Proof.exists_directIntegral (OMA.S_mo_265239.fiberL2IsMeas lam H) hL μ
  · intro E₁ E₂ _ _ _ _ _ _ q₁ q₂ hE₁ hE₂
    exact MO265239Proof.exists_unitary_disintegration 𝒢 lam hlam μ H E₁ E₂ q₁ q₂ hE₁ hE₂
