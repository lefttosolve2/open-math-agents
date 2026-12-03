import OMAStatements.S_mo_127956

open OMA.S_mo_127956
open scoped LinearAlgebra.Projectivization InnerProductSpace ENNReal

namespace OMA.P_mo_127956

private noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2
private noncomputable abbrev M2 := lp (fun _ : ℕ × ℕ => ℂ) 2

private lemma eq_of_sq_eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

private lemma lp_single_apply {α : Type*} [DecidableEq α] (i j : α) (c : ℂ) :
    lp.single (E := fun _ : α => ℂ) 2 i c j = if j = i then c else 0 := by
  rw [lp.single_apply, Pi.single_apply]

private lemma lp_sum_apply {α ι : Type*} (s : Finset ι) (f : ι → lp (fun _ : α => ℂ) 2) (i : α) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma lp_summable_sq {α : Type*} (f : lp (fun _ : α => ℂ) 2) :
    Summable (fun i => ‖f i‖ ^ 2) := by
  simpa using (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma lp_norm_sq {α : Type*} (f : lp (fun _ : α => ℂ) 2) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  simpa using (lp.hasSum_norm (p := 2) (by norm_num) f).tsum_eq.symm

private lemma memℓp_two_of_summable {α : Type*} {f : α → ℂ}
    (h : Summable fun i => ‖f i‖ ^ 2) : Memℓp f 2 :=
  memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h)

private lemma lp_memℓp_prod {f : ℕ × ℕ → ℂ}
    (h1 : ∀ i, Summable fun j => ‖f (i, j)‖ ^ 2)
    (h2 : Summable fun i => ∑' j, ‖f (i, j)‖ ^ 2) : Memℓp f 2 :=
  memℓp_two_of_summable ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨h1, h2⟩)

private lemma lp_approx_finset {α : Type*} [DecidableEq α] (f : lp (fun _ : α => ℂ) 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset α, ∑' i, (if i ∈ S then (0 : ℝ) else ‖f i‖ ^ 2) < ε ^ 2 := by
  have hs := (lp_summable_sq f).hasSum
  rw [HasSum] at hs
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hs (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨S, ?_⟩
  have hS0 := hS S le_rfl
  rw [Real.dist_eq, abs_lt] at hS0
  have hfin : Summable (fun i : α => if i ∈ S then ‖f i‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := S) fun i hi => if_neg hi
  have htsum_fin : (∑' i : α, if i ∈ S then ‖f i‖ ^ 2 else 0) = ∑ i ∈ S, ‖f i‖ ^ 2 := by
    rw [tsum_eq_sum (s := S) (fun i hi => if_neg hi)]
    exact Finset.sum_congr rfl fun i hi => if_pos hi
  have hsplit : (∑' i, (if i ∈ S then (0 : ℝ) else ‖f i‖ ^ 2)) =
      (∑' i, ‖f i‖ ^ 2) - ∑ i ∈ S, ‖f i‖ ^ 2 := by
    rw [← htsum_fin, ← (lp_summable_sq f).tsum_sub hfin]
    congr 1; ext i; split_ifs <;> ring
  linarith

private lemma lp_sum_single_diff {α : Type*} [DecidableEq α]
    (f : lp (fun _ : α => ℂ) 2) (S : Finset α) :
    ‖f - ∑ i ∈ S, lp.single 2 i (f i)‖ ^ 2 =
      ∑' i, (if i ∈ S then (0 : ℝ) else ‖f i‖ ^ 2) := by
  rw [lp_norm_sq]
  congr 1; ext j
  have hs : (∑ i ∈ S, lp.single 2 i (f i)) j = if j ∈ S then f j else 0 := by
    rw [lp_sum_apply]
    simp_rw [lp_single_apply, Finset.sum_ite_eq]
  change ‖f j - (∑ i ∈ S, lp.single 2 i (f i)) j‖ ^ 2 = _
  rw [hs]; split_ifs <;> simp

private lemma lp_finite_approx_tendsto {α : Type*} [DecidableEq α]
    (f : lp (fun _ : α => ℂ) 2) :
    Filter.Tendsto (fun S : Finset α => ∑ i ∈ S, lp.single 2 i (f i)) Filter.atTop (nhds f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S0, hS0⟩ := lp_approx_finset f hε
  refine ⟨S0, fun S hS => ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hle : ∑' i, (if i ∈ S then (0 : ℝ) else ‖f i‖ ^ 2) ≤
      ∑' i, (if i ∈ S0 then (0 : ℝ) else ‖f i‖ ^ 2) := by
    have hfinS : Summable (fun i : α => if i ∈ S then ‖f i‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := S) fun _ h => if_neg h
    have hfinS0 : Summable (fun i : α => if i ∈ S0 then ‖f i‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := S0) fun _ h => if_neg h
    have hs1 : Summable (fun i => if i ∈ S then (0 : ℝ) else ‖f i‖ ^ 2) :=
      ((lp_summable_sq f).sub hfinS).congr fun i => by split_ifs <;> ring
    have hs0 : Summable (fun i => if i ∈ S0 then (0 : ℝ) else ‖f i‖ ^ 2) :=
      ((lp_summable_sq f).sub hfinS0).congr fun i => by split_ifs <;> ring
    refine hs1.tsum_le_tsum (fun i => ?_) hs0
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S0
    · simp [h1, h2]
    · simp [h1, h2, sq_nonneg]
    · exact absurd (hS h2) h1
    · simp [h1, h2]
  have hsq : ‖f - ∑ i ∈ S, lp.single 2 i (f i)‖ ^ 2 < ε ^ 2 := by
    rw [lp_sum_single_diff]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

private lemma lp_separable {α : Type*} [Countable α] :
    TopologicalSpace.SeparableSpace (lp (fun _ : α => ℂ) 2) := by
  classical
  let qToC (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
  let approx (g : α →₀ ℚ × ℚ) : lp (fun _ : α => ℂ) 2 :=
    g.sum (fun i q => lp.single (E := fun _ : α => ℂ) 2 i (qToC q))
  refine TopologicalSpace.SeparableSpace.of_denseRange approx ?_
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨S, hS⟩ := lp_approx_finset f (ε := ε / 2) (by positivity)
  have hq : ∀ i : α, ∃ q : ℚ × ℚ, ‖f i - qToC q‖ < ε / (2 * (S.card + 1)) := by
    intro i
    have hd : (0 : ℝ) < ε / (4 * (S.card + 1)) := by positivity
    obtain ⟨r1, h1a, h1b⟩ := exists_rat_btwn
      (by linarith : (f i).re - ε / (4 * (S.card + 1)) < (f i).re + ε / (4 * (S.card + 1)))
    obtain ⟨r2, h2a, h2b⟩ := exists_rat_btwn
      (by linarith : (f i).im - ε / (4 * (S.card + 1)) < (f i).im + ε / (4 * (S.card + 1)))
    refine ⟨(r1, r2), ?_⟩
    have hcard : (S.card : ℝ) + 1 ≠ 0 := by positivity
    calc ‖f i - qToC (r1, r2)‖ ≤ |(f i - qToC (r1, r2)).re| + |(f i - qToC (r1, r2)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(f i).re - r1| + |(f i).im - r2| := by simp [qToC]
      _ < ε / (4 * (S.card + 1)) + ε / (4 * (S.card + 1)) :=
          add_lt_add (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      _ = ε / (2 * (S.card + 1)) := by field_simp; ring
  choose qf hqf using hq
  let g : α →₀ ℚ × ℚ := Finsupp.onFinset S (fun i => if i ∈ S then qf i else (0, 0))
    (fun i hi => by by_contra h; simp [h] at hi)
  refine ⟨g, ?_⟩
  rw [dist_eq_norm]
  have happ : approx g = ∑ i ∈ S, lp.single (E := fun _ : α => ℂ) 2 i (qToC (qf i)) := by
    ext j
    change (∑ i ∈ g.support, lp.single (E := fun _ : α => ℂ) 2 i (qToC (g i))) j = _
    rw [lp_sum_apply, lp_sum_apply]
    simp_rw [lp_single_apply, Finset.sum_ite_eq]
    by_cases h1 : j ∈ g.support <;> by_cases h2 : j ∈ S
    · simp [h1, h2, g]
    · exfalso; apply h2; by_contra hns; simp [g, hns] at h1
    · have hgj : g j = (0, 0) := Finsupp.notMem_support_iff.mp h1
      simp only [if_neg h1, if_pos h2]
      have hqf0 : qf j = (0, 0) := by simpa [g, h2] using hgj
      simp [hqf0, qToC]
    · simp [h1, h2]
  have h1 : ‖f - ∑ i ∈ S, lp.single (E := fun _ : α => ℂ) 2 i (f i)‖ < ε / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [lp_sum_single_diff]; exact hS)
  have h2 : ‖(∑ i ∈ S, lp.single (E := fun _ : α => ℂ) 2 i (f i)) - approx g‖ < ε / 2 := by
    rw [happ, ← Finset.sum_sub_distrib]
    have hsub : ∀ i ∈ S, lp.single (E := fun _ : α => ℂ) 2 i (f i) -
        lp.single (E := fun _ : α => ℂ) 2 i (qToC (qf i)) =
        lp.single (E := fun _ : α => ℂ) 2 i (f i - qToC (qf i)) := fun i _ => by
      ext j
      change lp.single (E := fun _ : α => ℂ) 2 i (f i) j -
        lp.single (E := fun _ : α => ℂ) 2 i (qToC (qf i)) j = _
      simp only [lp_single_apply]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hsub]
    calc ‖∑ i ∈ S, lp.single (E := fun _ : α => ℂ) 2 i (f i - qToC (qf i))‖
        ≤ ∑ i ∈ S, ‖lp.single (E := fun _ : α => ℂ) 2 i (f i - qToC (qf i))‖ := norm_sum_le _ _
      _ = ∑ i ∈ S, ‖f i - qToC (qf i)‖ :=
          Finset.sum_congr rfl fun i _ => by rw [lp.norm_single]; norm_num
      _ ≤ ∑ _i ∈ S, ε / (2 * (S.card + 1)) := Finset.sum_le_sum fun i _ => (hqf i).le
      _ = S.card * (ε / (2 * (S.card + 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < (S.card + 1 : ℝ) * (ε / (2 * (S.card + 1))) := by gcongr; linarith
      _ = ε / 2 := by
          have hne : (S.card : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
  calc ‖f - approx g‖ ≤ ‖f - ∑ i ∈ S, lp.single (E := fun _ : α => ℂ) 2 i (f i)‖ +
        ‖(∑ i ∈ S, lp.single (E := fun _ : α => ℂ) 2 i (f i)) - approx g‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma H_infiniteDimensional : ¬ FiniteDimensional ℂ H := by
  intro _
  let e : ℕ → H := fun n => lp.single 2 n (1 : ℂ)
  have horth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [lp.inner_single_left, lp_single_apply]
    split_ifs with h <;> simp [h]
  have hle := (horth.linearIndependent.comp Fin.val Fin.val_injective :
    LinearIndependent ℂ (fun k : Fin (Module.finrank ℂ H + 1) => e k.1)).fintype_card_le_finrank
  simp at hle

private noncomputable def trans : M2 ≃ₗᵢ[ℂ] M2 where
  toFun a := ⟨fun p => a (p.2, p.1), memℓp_two_of_summable
    (((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => ‖a p‖ ^ 2)).mpr (lp_summable_sq a))⟩
  map_add' _ _ := by ext ⟨i, j⟩; rfl
  map_smul' _ _ := by ext ⟨i, j⟩; rfl
  invFun a := ⟨fun p => a (p.2, p.1), memℓp_two_of_summable
    (((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => ‖a p‖ ^ 2)).mpr (lp_summable_sq a))⟩
  left_inv _ := by ext ⟨i, j⟩; rfl
  right_inv _ := by ext ⟨i, j⟩; rfl
  norm_map' a := by
    refine eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
    rw [lp_norm_sq, lp_norm_sq]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => ‖a p‖ ^ 2)

private lemma summable_row (a : M2) (i : ℕ) : Summable (fun j => ‖a (i, j)‖ ^ 2) :=
  ((summable_prod_of_nonneg (fun p => sq_nonneg ‖a p‖)).mp (lp_summable_sq a)).1 i

private noncomputable def rowSlice (a : M2) (i : ℕ) : H :=
  ⟨fun j => a (i, j), memℓp_two_of_summable (summable_row a i)⟩

private lemma summable_norm_rowSlice (a : M2) : Summable (fun i => ‖rowSlice a i‖ ^ 2) := by
  have h := ((summable_prod_of_nonneg (fun p => sq_nonneg ‖a p‖)).mp (lp_summable_sq a)).2
  exact h.congr fun i => (lp_norm_sq (rowSlice a i)).symm

private lemma tsum_norm_rowSlice (a : M2) : ∑' i, ‖rowSlice a i‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [lp_norm_sq, (lp_summable_sq a).tsum_prod' (summable_row a)]
  congr 1; ext i; exact lp_norm_sq (rowSlice a i)

private noncomputable def rowLinearIsom (U : H ≃ₗᵢ[ℂ] H) : M2 →ₗᵢ[ℂ] M2 where
  toFun a := ⟨fun p => U (rowSlice a p.1) p.2, lp_memℓp_prod
    (fun i => lp_summable_sq (U (rowSlice a i)))
    (by
      have heq : (fun i => ∑' j, ‖U (rowSlice a i) j‖ ^ 2) = fun i => ‖rowSlice a i‖ ^ 2 := by
        ext i; rw [← lp_norm_sq, U.norm_map]
      rw [heq]; exact summable_norm_rowSlice a)⟩
  map_add' a b := by
    ext ⟨i, j⟩
    have hadd : rowSlice (a + b) i = rowSlice a i + rowSlice b i := by ext k; rfl
    change U (rowSlice (a + b) i) j = U (rowSlice a i) j + U (rowSlice b i) j
    rw [hadd, map_add]; rfl
  map_smul' c a := by
    ext ⟨i, j⟩
    have hsm : rowSlice (c • a) i = c • rowSlice a i := by ext k; rfl
    change U (rowSlice (c • a) i) j = c * U (rowSlice a i) j
    rw [hsm, map_smul]; rfl
  norm_map' a := by
    have hsum : Summable (fun p : ℕ × ℕ => ‖U (rowSlice a p.1) p.2‖ ^ 2) := by
      rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
      refine ⟨fun i => lp_summable_sq (U (rowSlice a i)), ?_⟩
      have heq : (fun i => ∑' j, ‖U (rowSlice a i) j‖ ^ 2) = fun i => ‖rowSlice a i‖ ^ 2 := by
        ext i; rw [← lp_norm_sq, U.norm_map]
      rw [heq]; exact summable_norm_rowSlice a
    refine eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
    rw [lp_norm_sq]
    change ∑' p : ℕ × ℕ, ‖U (rowSlice a p.1) p.2‖ ^ 2 = ‖a‖ ^ 2
    rw [hsum.tsum_prod' (fun i => lp_summable_sq (U (rowSlice a i)))]
    have heq : (fun i => ∑' j, ‖U (rowSlice a i) j‖ ^ 2) = fun i => ‖rowSlice a i‖ ^ 2 := by
      ext i; rw [← lp_norm_sq, U.norm_map]
    rw [heq, tsum_norm_rowSlice]

private noncomputable def rowAction (U : H ≃ₗᵢ[ℂ] H) : M2 ≃ₗᵢ[ℂ] M2 where
  toLinearEquiv :=
    { toLinearMap := (rowLinearIsom U).toLinearMap
      invFun := rowLinearIsom U.symm
      left_inv := fun a => by
        ext ⟨i, j⟩
        have hs : rowSlice (rowLinearIsom U a) i = U (rowSlice a i) := by ext k; rfl
        change U.symm (rowSlice (rowLinearIsom U a) i) j = a (i, j)
        rw [hs, U.symm_apply_apply]; rfl
      right_inv := fun a => by
        ext ⟨i, j⟩
        have hs : rowSlice (rowLinearIsom U.symm a) i = U.symm (rowSlice a i) := by ext k; rfl
        change U (rowSlice (rowLinearIsom U.symm a) i) j = a (i, j)
        rw [hs, U.apply_symm_apply]; rfl }
  norm_map' a := (rowLinearIsom U).norm_map a

private noncomputable def colAction (U : H ≃ₗᵢ[ℂ] H) : M2 ≃ₗᵢ[ℂ] M2 :=
  trans.trans ((rowAction U).trans trans)

private noncomputable def outerProd (x y : H) : M2 :=
  ⟨fun p => x p.1 * y p.2, lp_memℓp_prod
    (fun i => by simpa only [norm_mul, mul_pow] using (lp_summable_sq y).mul_left (‖x i‖ ^ 2))
    (by
      simp only [norm_mul, mul_pow, tsum_mul_left]
      exact (lp_summable_sq x).mul_right _)⟩

@[simp]
private lemma outerProd_apply (x y : H) (p : ℕ × ℕ) : outerProd x y p = x p.1 * y p.2 := rfl

private lemma outerProd_norm (x y : H) : ‖outerProd x y‖ = ‖x‖ * ‖y‖ := by
  refine eq_of_sq_eq_sq (norm_nonneg _) (by positivity) ?_
  rw [lp_norm_sq, (lp_summable_sq (outerProd x y)).tsum_prod' (summable_row (outerProd x y))]
  change ∑' i, ∑' j, ‖x i * y j‖ ^ 2 = _
  simp_rw [norm_mul, mul_pow, tsum_mul_left]
  rw [tsum_mul_right, ← lp_norm_sq, ← lp_norm_sq]

private lemma rowAction_outerProd (U : H ≃ₗᵢ[ℂ] H) (x y : H) :
    rowAction U (outerProd x y) = outerProd x (U y) := by
  ext ⟨i, j⟩
  have hs : rowSlice (outerProd x y) i = x i • y := by ext k; rfl
  change U (rowSlice (outerProd x y) i) j = x i * U y j
  rw [hs, map_smul]; rfl

private lemma colAction_outerProd (U : H ≃ₗᵢ[ℂ] H) (x y : H) :
    colAction U (outerProd x y) = outerProd (U x) y := by
  ext ⟨i, j⟩
  have ht : trans (outerProd x y) = outerProd y x := by ext ⟨m, n⟩; exact mul_comm _ _
  have hs : rowSlice (outerProd y x) j = y j • x := by ext k; rfl
  change U (rowSlice (trans (outerProd x y)) j) i = U x i * y j
  rw [ht, hs, map_smul]; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma rowAction_colAction_comm (U W : H ≃ₗᵢ[ℂ] H) (a : M2) :
    rowAction U (colAction W a) = colAction W (rowAction U a) := by
  have hsingle : ∀ p : ℕ × ℕ,
      rowAction U (colAction W (lp.single 2 p (1 : ℂ))) =
        colAction W (rowAction U (lp.single 2 p (1 : ℂ))) := fun ⟨k, l⟩ => by
    have hsp : lp.single (E := fun _ : ℕ × ℕ => ℂ) 2 (k, l) (1 : ℂ) =
        outerProd (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ))
          (lp.single (E := fun _ : ℕ => ℂ) 2 l (1 : ℂ)) := by
      ext ⟨i, j⟩
      change lp.single (E := fun _ : ℕ × ℕ => ℂ) 2 (k, l) (1 : ℂ) (i, j) =
        lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) i *
          lp.single (E := fun _ : ℕ => ℂ) 2 l (1 : ℂ) j
      simp only [lp_single_apply, Prod.mk.injEq]; split_ifs <;> simp_all
    rw [hsp, colAction_outerProd, rowAction_outerProd, rowAction_outerProd, colAction_outerProd]
  have happ : ∀ S : Finset (ℕ × ℕ),
      rowAction U (colAction W (∑ p ∈ S, a p • lp.single 2 p (1 : ℂ))) =
        colAction W (rowAction U (∑ p ∈ S, a p • lp.single 2 p (1 : ℂ))) := fun S => by
    simp only [map_sum, map_smul, hsingle]
  have htend : Filter.Tendsto (fun S : Finset (ℕ × ℕ) => ∑ p ∈ S, a p • lp.single 2 p (1 : ℂ))
      Filter.atTop (nhds a) := by
    convert lp_finite_approx_tendsto a using 2 with S
    refine Finset.sum_congr rfl fun p _ => ?_
    ext q; simp only [lp.coeFn_smul, Pi.smul_apply, lp_single_apply, smul_eq_mul]
    split_ifs <;> simp
  have h1 := ((rowAction U).continuous.comp (colAction W).continuous).continuousAt.tendsto.comp htend
  have h2 := ((colAction W).continuous.comp (rowAction U).continuous).continuousAt.tendsto.comp htend
  exact tendsto_nhds_unique h1 (h2.congr fun S => (happ S).symm)

private noncomputable def tensorAction (U : H ≃ₗᵢ[ℂ] H) : M2 ≃ₗᵢ[ℂ] M2 :=
  (rowAction U).trans (colAction U)

private lemma tensorAction_outerProd (U : H ≃ₗᵢ[ℂ] H) (x y : H) :
    tensorAction U (outerProd x y) = outerProd (U x) (U y) := by
  simp only [tensorAction, LinearIsometryEquiv.trans_apply, rowAction_outerProd, colAction_outerProd]

private lemma rowAction_mul (U W : H ≃ₗᵢ[ℂ] H) (a : M2) :
    rowAction (U * W) a = rowAction U (rowAction W a) := by
  ext ⟨i, j⟩
  have hs : rowSlice (rowAction W a) i = W (rowSlice a i) := by ext k; rfl
  change (U * W) (rowSlice a i) j = U (rowSlice (rowAction W a) i) j
  rw [hs]; rfl

private lemma colAction_mul (U W : H ≃ₗᵢ[ℂ] H) (a : M2) :
    colAction (U * W) a = colAction U (colAction W a) := by
  ext ⟨i, j⟩
  have htt : ∀ x : M2, trans (trans x) = x := fun x => by ext ⟨m, n⟩; rfl
  simp only [colAction, LinearIsometryEquiv.trans_apply, htt, rowAction_mul]

private lemma tensorAction_mul (U W : H ≃ₗᵢ[ℂ] H) (a : M2) :
    tensorAction (U * W) a = tensorAction U (tensorAction W a) := by
  simp only [tensorAction, LinearIsometryEquiv.trans_apply, rowAction_mul, colAction_mul,
    rowAction_colAction_comm]

private lemma tensorAction_one (a : M2) : tensorAction 1 a = a := by
  ext ⟨i, j⟩
  have h1 : rowAction (1 : H ≃ₗᵢ[ℂ] H) a = a := by ext ⟨m, n⟩; rfl
  have h2 : colAction (1 : H ≃ₗᵢ[ℂ] H) a = a := by ext ⟨m, n⟩; rfl
  change colAction 1 (rowAction 1 a) (i, j) = a (i, j)
  rw [h1, h2]

private lemma trans_tensorAction (U : H ≃ₗᵢ[ℂ] H) (a : M2) :
    trans (tensorAction U a) = tensorAction U (trans a) := by
  have htt : ∀ x : M2, trans (trans x) = x := fun x => by ext ⟨m, n⟩; rfl
  change trans (colAction U (rowAction U a)) = colAction U (rowAction U (trans a))
  have h1 : trans (colAction U (rowAction U a)) = rowAction U (trans (rowAction U a)) := by
    simp only [colAction, LinearIsometryEquiv.trans_apply, htt]
  have h2 : trans (rowAction U a) = colAction U (trans a) := by
    simp only [colAction, LinearIsometryEquiv.trans_apply, htt]
  rw [h1, h2, ← rowAction_colAction_comm]

private def symSpace : Submodule ℂ M2 where
  carrier := { a : M2 | ∀ i j, a (i, j) = a (j, i) }
  add_mem' ha hb i j := by simp [ha i j, hb i j]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha i j := by simp [ha i j]

private lemma symSpace_isClosed : IsClosed (symSpace : Set M2) := by
  have heq : (symSpace : Set M2) = ⋂ p : ℕ × ℕ, { a : M2 | a p = a (p.2, p.1) } := by
    ext a; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h p => h p.1 p.2, fun h i j => h (i, j)⟩
  rw [heq]
  refine isClosed_iInter fun p => isClosed_eq ?_ ?_ <;>
  · rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {b} hb => ?_⟩
    rw [dist_eq_norm] at hb ⊢
    exact (lp.norm_apply_le_norm (by norm_num) (b - a) _).trans_lt hb

private noncomputable abbrev V := symSpace

private noncomputable instance : CompleteSpace V := symSpace_isClosed.completeSpace_coe
private noncomputable instance : TopologicalSpace.SeparableSpace V :=
  haveI : TopologicalSpace.SeparableSpace M2 := lp_separable
  inferInstance

private instance : Nontrivial V :=
  ⟨⟨⟨lp.single 2 (0, 0) 1, fun i j => by
    simp only [lp_single_apply, Prod.mk.injEq]; split_ifs <;> simp_all⟩, 0, fun h => by
    have := congrArg (fun x : V => (x.1 : M2) (0, 0)) h
    simp [lp_single_apply] at this⟩⟩

private noncomputable def rhoMap (U : H ≃ₗᵢ[ℂ] H) : V ≃ₗᵢ[ℂ] V where
  toFun a := ⟨tensorAction U a.1, fun i j => by
    have ha : trans a.1 = a.1 := by ext ⟨m, n⟩; exact a.2 n m
    have ht := trans_tensorAction U a.1
    rw [ha] at ht
    simpa [trans] using congrArg (fun x : M2 => x (j, i)) ht⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun a := ⟨tensorAction U.symm a.1, fun i j => by
    have ha : trans a.1 = a.1 := by ext ⟨m, n⟩; exact a.2 n m
    have ht := trans_tensorAction U.symm a.1
    rw [ha] at ht
    simpa [trans] using congrArg (fun x : M2 => x (j, i)) ht⟩
  left_inv a := by
    ext p
    have h := tensorAction_mul U.symm U a.1
    have h1 : U.symm * U = 1 := by ext x; simp
    rw [h1, tensorAction_one] at h
    exact congrArg (fun x : M2 => x p) h.symm
  right_inv a := by
    ext p
    have h := tensorAction_mul U U.symm a.1
    have h1 : U * U.symm = 1 := by ext x; simp
    rw [h1, tensorAction_one] at h
    exact congrArg (fun x : M2 => x p) h.symm
  norm_map' a := (tensorAction U).norm_map a.1

private noncomputable def rho : (H ≃ₗᵢ[ℂ] H) →* (V ≃ₗᵢ[ℂ] V) where
  toFun := rhoMap
  map_one' := by ext a p; exact congrArg (fun x : M2 => x p) (tensorAction_one a.1)
  map_mul' U W := by ext a p; exact congrArg (fun x : M2 => x p) (tensorAction_mul U W a.1)

private lemma continuousAt_finset_sum' {X Y ι : Type*} [TopologicalSpace X]
    [AddCommMonoid Y] [TopologicalSpace Y] [ContinuousAdd Y]
    (s : Finset ι) (f : ι → X → Y) (x : X) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun b => ∑ i ∈ insert a s, f i b) = fun b => f a b + ∑ i ∈ s, f i b := by
      ext b; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma rho_isStronglyContinuous : IsStronglyContinuous rho := by
  intro v0
  letI : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
    ⨅ x : H, TopologicalSpace.induced (fun u => u x) inferInstance
  rw [continuous_iff_continuousAt]
  intro u0
  have houter_lt : ∀ x y : H, ContinuousAt (fun u : H ≃ₗᵢ[ℂ] H => outerProd (u x) (u y)) u0 := by
    intro x y
    have hx : ContinuousAt (fun u : H ≃ₗᵢ[ℂ] H => u x) u0 :=
      (continuous_iInf_dom (i := x) continuous_induced_dom).continuousAt
    have hy : ContinuousAt (fun u : H ≃ₗᵢ[ℂ] H => u y) u0 :=
      (continuous_iInf_dom (i := y) continuous_induced_dom).continuousAt
    rw [Metric.continuousAt_iff'] at hx hy ⊢
    intro ε hε
    have hx' := hx (ε / (2 * (‖y‖ + 1))) (by positivity)
    have hy' := hy (ε / (2 * (‖x‖ + 1))) (by positivity)
    filter_upwards [hx', hy'] with u hux huy
    rw [dist_eq_norm] at hux huy ⊢
    have hdiff : outerProd (u x) (u y) - outerProd (u0 x) (u0 y) =
        outerProd (u x - u0 x) (u y) + outerProd (u0 x) (u y - u0 y) := by
      ext ⟨i, j⟩; simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply, outerProd_apply]
      ring
    have h1 : ‖u x - u0 x‖ * ‖y‖ < (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) := by
      have : ‖u x - u0 x‖ * ‖y‖ ≤ ‖u x - u0 x‖ * (‖y‖ + 1) := by gcongr; linarith
      exact this.trans_lt (mul_lt_mul_of_pos_right hux (by positivity))
    have h2 : ‖x‖ * ‖u y - u0 y‖ < (‖x‖ + 1) * (ε / (2 * (‖x‖ + 1))) := by
      have : ‖x‖ * ‖u y - u0 y‖ ≤ (‖x‖ + 1) * ‖u y - u0 y‖ := by gcongr; linarith
      exact this.trans_lt (mul_lt_mul_of_pos_left huy (by positivity))
    have h3 : (ε / (2 * (‖y‖ + 1))) * (‖y‖ + 1) = ε / 2 := by
      have : ‖y‖ + 1 ≠ 0 := by positivity
      field_simp
    have h4 : (‖x‖ + 1) * (ε / (2 * (‖x‖ + 1))) = ε / 2 := by
      have : ‖x‖ + 1 ≠ 0 := by positivity
      field_simp
    calc ‖outerProd (u x) (u y) - outerProd (u0 x) (u0 y)‖
        ≤ ‖outerProd (u x - u0 x) (u y)‖ + ‖outerProd (u0 x) (u y - u0 y)‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ = ‖u x - u0 x‖ * ‖u y‖ + ‖u0 x‖ * ‖u y - u0 y‖ := by
          rw [outerProd_norm, outerProd_norm]
      _ = ‖u x - u0 x‖ * ‖y‖ + ‖x‖ * ‖u y - u0 y‖ := by rw [u.norm_map, u0.norm_map]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hsingle : ∀ p : ℕ × ℕ, ContinuousAt (fun u : H ≃ₗᵢ[ℂ] H =>
      tensorAction u (lp.single 2 p (1 : ℂ))) u0 := fun ⟨k, l⟩ => by
    have hsp : lp.single (E := fun _ : ℕ × ℕ => ℂ) 2 (k, l) (1 : ℂ) =
        outerProd (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ))
          (lp.single (E := fun _ : ℕ => ℂ) 2 l (1 : ℂ)) := by
      ext ⟨i, j⟩; simp only [lp_single_apply, outerProd_apply, Prod.mk.injEq]; split_ifs <;> simp_all
    simp_rw [hsp, tensorAction_outerProd]
    exact houter_lt _ _
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨S, hS⟩ := lp_approx_finset v0.1 (ε := ε / 3) (by positivity)
  let a0 : M2 := ∑ p ∈ S, v0.1 p • lp.single 2 p (1 : ℂ)
  have ha0 : ‖v0.1 - a0‖ < ε / 3 := by
    have happ : a0 = ∑ p ∈ S, lp.single 2 p (v0.1 p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      ext q; simp only [lp.coeFn_smul, Pi.smul_apply, lp_single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [happ]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [lp_sum_single_diff]; exact hS)
  have hcont_a0 : ContinuousAt (fun u : H ≃ₗᵢ[ℂ] H => tensorAction u a0) u0 := by
    have heq : (fun u : H ≃ₗᵢ[ℂ] H => tensorAction u a0) =
        fun u => ∑ p ∈ S, v0.1 p • tensorAction u (lp.single 2 p (1 : ℂ)) := by
      ext u p; simp [a0, map_sum, map_smul]
    rw [heq]
    exact continuousAt_finset_sum' S
      (fun p => v0.1 p • fun u => tensorAction u (lp.single 2 p (1 : ℂ))) u0
      (fun p _ => (hsingle p).const_smul (v0.1 p))
  rw [Metric.continuousAt_iff'] at hcont_a0
  filter_upwards [hcont_a0 (ε / 3) (by positivity)] with u hu
  change dist (rho u v0) (rho u0 v0) < ε
  rw [dist_eq_norm] at hu
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖tensorAction u v0.1 - tensorAction u0 v0.1‖ < ε
  calc ‖tensorAction u v0.1 - tensorAction u0 v0.1‖
      ≤ ‖tensorAction u (v0.1 - a0)‖ + ‖tensorAction u a0 - tensorAction u0 a0‖ +
          ‖tensorAction u0 (a0 - v0.1)‖ := by
        have : tensorAction u v0.1 - tensorAction u0 v0.1 =
            tensorAction u (v0.1 - a0) + (tensorAction u a0 - tensorAction u0 a0) +
              tensorAction u0 (a0 - v0.1) := by
          simp only [map_sub]; abel
        rw [this]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = ‖v0.1 - a0‖ + ‖tensorAction u a0 - tensorAction u0 a0‖ + ‖v0.1 - a0‖ := by
        rw [(tensorAction u).norm_map, (tensorAction u0).norm_map, norm_sub_rev]
    _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := by ring

private noncomputable def phaseUnitary (k : ℕ) (θ : ℝ) : H ≃ₗᵢ[ℂ] H :=
  let φ : ℕ → ℂ := fun i => if i = k then Complex.exp (θ * Complex.I) else 1
  have hnorm : ∀ i, ‖φ i‖ = 1 := fun i => by
    dsimp [φ]; split_ifs
    · exact Complex.norm_exp_ofReal_mul_I θ
    · simp
  { toFun := fun x => ⟨fun i => φ i * x i, memℓp_two_of_summable (by
      simpa [norm_mul, hnorm] using lp_summable_sq x)⟩
    map_add' := fun x y => by
      ext i; change φ i * (x i + y i) = φ i * x i + φ i * y i; ring
    map_smul' := fun c x => by
      ext i; change φ i * (c * x i) = c * (φ i * x i); ring
    invFun := fun x => ⟨fun i => star (φ i) * x i, memℓp_two_of_summable (by
      simpa [norm_mul, hnorm] using lp_summable_sq x)⟩
    left_inv := fun x => by
      ext i
      have hmul : star (φ i) * φ i = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hnorm]; norm_num
      change star (φ i) * (φ i * x i) = x i
      rw [← mul_assoc, hmul, one_mul]
    right_inv := fun x => by
      ext i
      have hmul : φ i * star (φ i) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
      change φ i * (star (φ i) * x i) = x i
      rw [← mul_assoc, hmul, one_mul]
    norm_map' := fun x => by
      refine eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
      rw [lp_norm_sq, lp_norm_sq]
      congr 1; ext i; simp [norm_mul, hnorm] }

private lemma tensorAction_phaseUnitary (k : ℕ) (θ : ℝ) (a : M2) (i j : ℕ) :
    tensorAction (phaseUnitary k θ) a (i, j) =
      (if i = k then Complex.exp (θ * Complex.I) else 1) *
        (if j = k then Complex.exp (θ * Complex.I) else 1) * a (i, j) := by
  change (phaseUnitary k θ) (rowSlice (trans (rowAction (phaseUnitary k θ) a)) j) i = _
  have hr : ∀ m n, rowAction (phaseUnitary k θ) a (m, n) =
      (if n = k then Complex.exp (θ * Complex.I) else 1) * a (m, n) := fun m n => rfl
  change (if i = k then Complex.exp (θ * Complex.I) else 1) *
      (rowAction (phaseUnitary k θ) a (i, j)) = _
  rw [hr]; ring

private noncomputable def permUnitary (σ : Equiv.Perm ℕ) : H ≃ₗᵢ[ℂ] H where
  toFun x := ⟨fun i => x (σ.symm i), memℓp_two_of_summable
    ((σ.symm.summable_iff (f := fun i => ‖x i‖ ^ 2)).mpr (lp_summable_sq x))⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  invFun x := ⟨fun i => x (σ i), memℓp_two_of_summable
    ((σ.summable_iff (f := fun i => ‖x i‖ ^ 2)).mpr (lp_summable_sq x))⟩
  left_inv x := by ext i; change x (σ.symm (σ i)) = x i; simp
  right_inv x := by ext i; change x (σ (σ.symm i)) = x i; simp
  norm_map' x := by
    refine eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
    rw [lp_norm_sq, lp_norm_sq]
    exact σ.symm.tsum_eq (fun i => ‖x i‖ ^ 2)

private lemma tensorAction_permUnitary (σ : Equiv.Perm ℕ) (a : M2) (i j : ℕ) :
    tensorAction (permUnitary σ) a (i, j) = a (σ.symm i, σ.symm j) := rfl

private noncomputable def hadamard (i j : ℕ) (hij : i ≠ j) : H ≃ₗᵢ[ℂ] H :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let fn : H → ℕ → ℂ := fun x k =>
    if k = i then s * (x i + x j) else if k = j then s * (x i - x j) else x k
  have hsq : ∀ x : H, ‖fn x i‖ ^ 2 + ‖fn x j‖ ^ 2 = ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := fun x => by
    have hsi : fn x i = s * (x i + x j) := if_pos rfl
    have hsj : fn x j = s * (x i - x j) := by simp [fn, hij.symm]
    have hns : ‖s‖ ^ 2 = (2 : ℝ)⁻¹ := by simp [s]
    have hpar : ‖x i + x j‖ ^ 2 + ‖x i - x j‖ ^ 2 = 2 * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [hsi, hsj, norm_mul, norm_mul, mul_pow, mul_pow, hns, ← mul_add, hpar]
    ring
  have hmem : ∀ x : H, Memℓp (fn x) 2 := fun x => by
    apply memℓp_two_of_summable
    have hfin : Summable (fun k => if k = i ∨ k = j then ‖fn x k‖ ^ 2 - ‖x k‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {i, j}) fun k hk => by simp_all
    have heq : (fun k => ‖fn x k‖ ^ 2) =
        fun k => ‖x k‖ ^ 2 + (if k = i ∨ k = j then ‖fn x k‖ ^ 2 - ‖x k‖ ^ 2 else 0) := by
      ext k; split_ifs with h
      · ring
      · push Not at h; simp [fn, h.1, h.2]
    rw [heq]; exact (lp_summable_sq x).add hfin
  have hinv : ∀ x : H, fn ⟨fn x, hmem x⟩ = x := fun x => by
    ext k
    have hs2 : s * s = (2 : ℂ)⁻¹ := by
      change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
      norm_num
    by_cases hki : k = i
    · rw [hki]
      change fn ⟨fn x, hmem x⟩ i = x i
      simp only [fn, if_pos rfl, if_neg hij.symm]
      calc s * (s * (x i + x j) + s * (x i - x j))
          = (s * s) * (2 * x i) := by ring
        _ = x i := by rw [hs2]; ring
    · by_cases hkj : k = j
      · rw [hkj]
        change fn ⟨fn x, hmem x⟩ j = x j
        simp only [fn, if_pos rfl, if_neg hij.symm]
        calc s * (s * (x i + x j) - s * (x i - x j))
            = (s * s) * (2 * x j) := by ring
          _ = x j := by rw [hs2]; ring
      · change fn ⟨fn x, hmem x⟩ k = x k
        simp [fn, hki, hkj]
  { toFun := fun x => ⟨fn x, hmem x⟩
    map_add' := fun x y => by
      ext k; change fn (x + y) k = fn x k + fn y k
      simp only [fn, lp.coeFn_add, Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun c x => by
      ext k; change fn (c • x) k = c * fn x k
      simp only [fn, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    invFun := fun x => ⟨fn x, hmem x⟩
    left_inv := fun x => by ext k; exact congrFun (hinv x) k
    right_inv := fun x => by ext k; exact congrFun (hinv x) k
    norm_map' := fun x => by
      refine eq_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
      rw [lp_norm_sq, lp_norm_sq]
      have hd : Summable (fun k => if k = i ∨ k = j then ‖fn x k‖ ^ 2 - ‖x k‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := {i, j}) fun k hk => by simp_all
      have heq : (fun k => ‖fn x k‖ ^ 2) =
          fun k => ‖x k‖ ^ 2 + (if k = i ∨ k = j then ‖fn x k‖ ^ 2 - ‖x k‖ ^ 2 else 0) := by
        ext k; split_ifs with h
        · ring
        · push Not at h; simp [fn, h.1, h.2]
      change ∑' k, ‖fn x k‖ ^ 2 = ∑' k, ‖x k‖ ^ 2
      rw [heq, (lp_summable_sq x).tsum_add hd]
      have hzero : (∑' k, if k = i ∨ k = j then ‖fn x k‖ ^ 2 - ‖x k‖ ^ 2 else 0) = 0 := by
        rw [tsum_eq_sum (s := {i, j}) (fun k hk => by simp_all)]
        rw [Finset.sum_pair hij]
        simp only [or_true, true_or, ↓reduceIte]; linarith [hsq x]
      rw [hzero, add_zero] }

private lemma hadamard_apply (i j : ℕ) (hij : i ≠ j) (x : H) (k : ℕ) :
    hadamard i j hij x k =
      if k = i then ((Real.sqrt 2)⁻¹ : ℝ) * (x i + x j)
      else if k = j then ((Real.sqrt 2)⁻¹ : ℝ) * (x i - x j) else x k := rfl

private noncomputable def eDiag (k : ℕ) : V :=
  ⟨lp.single 2 (k, k) 1, fun i j => by
    simp only [lp_single_apply, Prod.mk.injEq]; split_ifs <;> simp_all⟩

private noncomputable def sOff (i j : ℕ) : V :=
  ⟨lp.single 2 (i, j) 1 + lp.single 2 (j, i) 1, fun m n => by
    simp only [lp.coeFn_add, Pi.add_apply, lp_single_apply, Prod.mk.injEq]
    have e1 : (n = i ∧ m = j) ↔ (m = j ∧ n = i) := and_comm
    have e2 : (n = j ∧ m = i) ↔ (m = i ∧ n = j) := and_comm
    simp only [e1, e2]; ring⟩

private lemma v_sum_apply {ι : Type*} (s : Finset ι) (f : ι → V) (p : ℕ × ℕ) :
    (∑ k ∈ s, f k).1 p = ∑ k ∈ s, (f k).1 p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.coe_add, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma approxV_coe (y : V) (N : ℕ) :
    ((∑ m ∈ Finset.range N, y.1 (m, m) • eDiag m) +
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, y.1 (m, n) • sOff m n : V).1 =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, lp.single 2 p (y.1 p) := by
  ext ⟨p, q⟩
  have hval : ((∑ m ∈ Finset.range N, y.1 (m, m) • eDiag m) +
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, y.1 (m, n) • sOff m n : V).1 (p, q) =
      (∑ m ∈ Finset.range N, y.1 (m, m) * (eDiag m).1 (p, q)) +
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, y.1 (m, n) * (sOff m n).1 (p, q) := by
    rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, v_sum_apply, v_sum_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [v_sum_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hl : ((∑ m ∈ Finset.range N, y.1 (m, m) • eDiag m) +
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, y.1 (m, n) • sOff m n : V).1 (p, q) =
      if p < N ∧ q < N then y.1 (p, q) else 0 := by
    rw [hval]
    simp only [eDiag, sOff, lp.coeFn_add, Pi.add_apply, lp_single_apply, Prod.mk.injEq]
    by_cases hltN : p < N ∧ q < N
    · obtain ⟨hp, hq⟩ := hltN
      rw [if_pos ⟨hp, hq⟩]
      rcases lt_trichotomy p q with h | rfl | h
      · have h1 : ∑ m ∈ Finset.range N, y.1 (m, m) * (if p = m ∧ q = m then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun m _ => by
            have : ¬ (p = m ∧ q = m) := fun ⟨h1, h2⟩ => by omega
            simp [this]
        have h2 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m,
            y.1 (m, n) * ((if p = m ∧ q = n then (1 : ℂ) else 0) + (if p = n ∧ q = m then 1 else 0)) =
            y.1 (q, p) := by
          rw [Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single p]
            · simp [h.ne, h.ne']
            · intro n _ hnp
              have c1 : ¬ (p = q ∧ q = n) := fun ⟨h1, _⟩ => h.ne h1
              have c2 : ¬ (p = n ∧ q = q) := fun ⟨h1, _⟩ => hnp h1.symm
              rw [if_neg c1, if_neg c2]; simp
            · intro hpq; exact absurd (Finset.mem_range.mpr h) hpq
          · intro m _ hmq; refine Finset.sum_eq_zero fun n hn => ?_
            have hnm := Finset.mem_range.mp hn
            have c1 : ¬ (p = m ∧ q = n) := fun ⟨h1, h2⟩ => by omega
            have c2 : ¬ (p = n ∧ q = m) := fun ⟨_, h2⟩ => hmq h2.symm
            rw [if_neg c1, if_neg c2]; simp
          · intro hqN; exact absurd (Finset.mem_range.mpr hq) hqN
        rw [h1, h2, zero_add, y.2 p q]
      · have h1 : ∑ m ∈ Finset.range N, y.1 (m, m) * (if p = m ∧ p = m then (1 : ℂ) else 0) =
            y.1 (p, p) := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro m _ hmp; simp [hmp.symm]
          · intro hpN; exact absurd (Finset.mem_range.mpr hp) hpN
        have h2 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m,
            y.1 (m, n) * ((if p = m ∧ p = n then (1 : ℂ) else 0) + (if p = n ∧ p = m then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n hn => by
            have hnm := Finset.mem_range.mp hn
            have c1 : ¬ (p = m ∧ p = n) := fun ⟨h1, h2⟩ => by omega
            have c2 : ¬ (p = n ∧ p = m) := fun ⟨h1, h2⟩ => by omega
            simp [c1, c2]
        rw [h1, h2, add_zero]
      · have h1 : ∑ m ∈ Finset.range N, y.1 (m, m) * (if p = m ∧ q = m then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun m _ => by
            have : ¬ (p = m ∧ q = m) := fun ⟨h1, h2⟩ => by omega
            simp [this]
        have h2 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m,
            y.1 (m, n) * ((if p = m ∧ q = n then (1 : ℂ) else 0) + (if p = n ∧ q = m then 1 else 0)) =
            y.1 (p, q) := by
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single q]
            · simp [h.ne, h.ne']
            · intro n _ hnq
              have c1 : ¬ (p = p ∧ q = n) := fun ⟨_, h2⟩ => hnq h2.symm
              have c2 : ¬ (p = n ∧ q = p) := fun ⟨_, h2⟩ => h.ne h2
              rw [if_neg c1, if_neg c2]; simp
            · intro hqp; exact absurd (Finset.mem_range.mpr h) hqp
          · intro m _ hmp; refine Finset.sum_eq_zero fun n hn => ?_
            have hnm := Finset.mem_range.mp hn
            have c1 : ¬ (p = m ∧ q = n) := fun ⟨h1, _⟩ => hmp h1.symm
            have c2 : ¬ (p = n ∧ q = m) := fun ⟨h1, h2⟩ => by omega
            rw [if_neg c1, if_neg c2]; simp
          · intro hpN; exact absurd (Finset.mem_range.mpr hp) hpN
        rw [h1, h2, zero_add]
    · rw [if_neg hltN]
      have h1 : ∑ m ∈ Finset.range N, y.1 (m, m) * (if p = m ∧ q = m then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hmN := Finset.mem_range.mp hm
          have : ¬ (p = m ∧ q = m) := fun ⟨h1, h2⟩ => hltN ⟨by omega, by omega⟩
          simp [this]
      have h2 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m,
          y.1 (m, n) * ((if p = m ∧ q = n then (1 : ℂ) else 0) + (if p = n ∧ q = m then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => by
          have hmN := Finset.mem_range.mp hm; have hnm := Finset.mem_range.mp hn
          have c1 : ¬ (p = m ∧ q = n) := fun ⟨h1, h2⟩ => hltN ⟨by omega, by omega⟩
          have c2 : ¬ (p = n ∧ q = m) := fun ⟨h1, h2⟩ => hltN ⟨by omega, by omega⟩
          simp [c1, c2]
      rw [h1, h2, add_zero]
  have hr : (∑ r ∈ Finset.range N ×ˢ Finset.range N, lp.single 2 r (y.1 r)) (p, q) =
      if p < N ∧ q < N then y.1 (p, q) else 0 := by
    rw [lp_sum_apply]
    simp_rw [lp_single_apply, Finset.sum_ite_eq]
    simp [Finset.mem_product, Finset.mem_range]
  rw [hl, hr]

private lemma rho_isIrreducibleRep : IsIrreducibleRep rho := by
  intro W hWclosed hWinv
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  rw [eq_top_iff]
  obtain ⟨a, haW, ha0⟩ : ∃ a ∈ W, a ≠ 0 := by
    by_contra h
    push Not at h
    exact hbot (eq_bot_iff.mpr fun x hx => h x hx)
  have hdiag : ∀ k : ℕ, ∀ x ∈ W, (x.1 (k, k)) • eDiag k ∈ W := by
    intro k x hx
    let x1 : V := x + rho (phaseUnitary k Real.pi) x
    have hx1 : x1 ∈ W := W.add_mem hx (hWinv _ x hx)
    let x2 : V := x1 - rho (phaseUnitary k (Real.pi / 2)) x1
    have hx2 : x2 ∈ W := W.sub_mem hx1 (hWinv _ x1 hx1)
    have h4 : (4 : ℂ)⁻¹ • x2 = (x.1 (k, k)) • eDiag k := by
      ext ⟨m, n⟩
      have h1 : x1.1 (m, n) = x.1 (m, n) +
          (if m = k then Complex.exp (Real.pi * Complex.I) else 1) *
            (if n = k then Complex.exp (Real.pi * Complex.I) else 1) * x.1 (m, n) := by
        change (x.1 + tensorAction (phaseUnitary k Real.pi) x.1) (m, n) = _
        rw [lp.coeFn_add, Pi.add_apply, tensorAction_phaseUnitary]
      have h2 : x2.1 (m, n) = x1.1 (m, n) -
          (if m = k then Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) else 1) *
            (if n = k then Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) else 1) * x1.1 (m, n) := by
        change (x1.1 - tensorAction (phaseUnitary k (Real.pi / 2)) x1.1) (m, n) = _
        rw [lp.coeFn_sub, Pi.sub_apply, tensorAction_phaseUnitary]
      have hepi : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
      have hepi2 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
        rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by push_cast; rfl,
          Complex.exp_pi_div_two_mul_I]
      change ((4 : ℂ)⁻¹ • x2.1) (m, n) = ((x.1 (k, k)) • (eDiag k).1) (m, n)
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eDiag, lp_single_apply, Prod.mk.injEq]
      rw [h2, h1, hepi, hepi2]
      by_cases hm : m = k <;> by_cases hn : n = k <;> simp [hm, hn] <;> ring
    rw [← h4]
    exact W.smul_mem _ hx2
  have hex_diag : ∃ k0 : ℕ, eDiag k0 ∈ W := by
    by_cases hd : ∃ k, a.1 (k, k) ≠ 0
    · obtain ⟨k, hk⟩ := hd
      have hmem := hdiag k a haW
      have hsm := W.smul_mem (a.1 (k, k))⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at hsm
      exact ⟨k, hsm⟩
    · push Not at hd
      have hne : ∃ i j, i ≠ j ∧ a.1 (i, j) ≠ 0 := by
        by_contra h
        push Not at h
        apply ha0; ext ⟨i, j⟩
        by_cases hij : i = j
        · subst hij; exact hd i
        · exact h i j hij
      obtain ⟨i, j, hij, haij⟩ := hne
      let b1 : V := a - rho (phaseUnitary i Real.pi) a
      have hb1 : b1 ∈ W := W.sub_mem haW (hWinv _ a haW)
      let b2 : V := b1 - rho (phaseUnitary j Real.pi) b1
      have hb2 : b2 ∈ W := W.sub_mem hb1 (hWinv _ b1 hb1)
      have hbs : (4 : ℂ)⁻¹ • b2 = (a.1 (i, j)) • sOff i j := by
        ext ⟨m, n⟩
        have hb1_eq : b1.1 (m, n) = a.1 (m, n) -
            (if m = i then -1 else 1) * (if n = i then -1 else 1) * a.1 (m, n) := by
          change (a.1 - tensorAction (phaseUnitary i Real.pi) a.1) (m, n) = _
          rw [lp.coeFn_sub, Pi.sub_apply, tensorAction_phaseUnitary, Complex.exp_pi_mul_I]
        have hb2_eq : b2.1 (m, n) = b1.1 (m, n) -
            (if m = j then -1 else 1) * (if n = j then -1 else 1) * b1.1 (m, n) := by
          change (b1.1 - tensorAction (phaseUnitary j Real.pi) b1.1) (m, n) = _
          rw [lp.coeFn_sub, Pi.sub_apply, tensorAction_phaseUnitary, Complex.exp_pi_mul_I]
        change ((4 : ℂ)⁻¹ • b2.1) (m, n) = ((a.1 (i, j)) • (sOff i j).1) (m, n)
        simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          sOff, lp_single_apply, Prod.mk.injEq]
        rw [hb2_eq, hb1_eq]
        by_cases hmi : m = i <;> by_cases hmj : m = j <;> by_cases hni : n = i <;>
          by_cases hnj : n = j
        all_goals try exact absurd (hmi.symm.trans hmj) hij
        all_goals try exact absurd (hni.symm.trans hnj) hij
        all_goals simp [hmi, hmj, hni, hnj, hij, hij.symm, a.2 i j] <;> ring
      have hsoff : sOff i j ∈ W := by
        have hsm := W.smul_mem (a.1 (i, j))⁻¹ ((hbs ▸ W.smul_mem (4 : ℂ)⁻¹ hb2))
        rwa [smul_smul, inv_mul_cancel₀ haij, one_smul] at hsm
      let c := rho (hadamard i j hij) (sOff i j)
      have hcW : c ∈ W := hWinv _ (sOff i j) hsoff
      have hcii : c.1 (i, i) = 1 := by
        have hs0 : (sOff i j).1 = outerProd (lp.single 2 i 1) (lp.single 2 j 1) +
            outerProd (lp.single 2 j 1) (lp.single 2 i 1) := by
          ext ⟨m, n⟩
          simp only [sOff, lp.coeFn_add, Pi.add_apply, outerProd_apply, lp_single_apply, Prod.mk.injEq]
          by_cases hmi : m = i <;> by_cases hnj : n = j <;> by_cases hmj : m = j <;> by_cases hni : n = i <;>
            simp [hmi, hnj, hmj, hni, hij, hij.symm]
        have hc_eq : c.1 = outerProd (hadamard i j hij (lp.single 2 i 1))
            (hadamard i j hij (lp.single 2 j 1)) +
            outerProd (hadamard i j hij (lp.single 2 j 1))
            (hadamard i j hij (lp.single 2 i 1)) := by
          change tensorAction (hadamard i j hij) (sOff i j).1 = _
          rw [hs0, map_add, tensorAction_outerProd, tensorAction_outerProd]
        have hi_val : hadamard i j hij (lp.single 2 i 1) i = ((Real.sqrt 2)⁻¹ : ℝ) := by
          rw [hadamard_apply]; simp [lp_single_apply, hij.symm]
        have hj_val : hadamard i j hij (lp.single 2 j 1) i = ((Real.sqrt 2)⁻¹ : ℝ) := by
          rw [hadamard_apply]; simp [lp_single_apply, hij]
        rw [hc_eq]
        simp only [lp.coeFn_add, Pi.add_apply, outerProd_apply, hi_val, hj_val]
        norm_cast
        rw [← two_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
        norm_num
      have hmem := hdiag i c hcW
      rw [hcii, one_smul] at hmem
      exact ⟨i, hmem⟩
  obtain ⟨k0, hk0⟩ := hex_diag
  have hall_diag : ∀ m : ℕ, eDiag m ∈ W := fun m => by
    have heq : rho (permUnitary (Equiv.swap k0 m)) (eDiag k0) = eDiag m := by
      ext ⟨p, q⟩
      change tensorAction (permUnitary (Equiv.swap k0 m)) (eDiag k0).1 (p, q) = _
      rw [tensorAction_permUnitary]
      simp only [eDiag, lp_single_apply, Equiv.symm_swap, Prod.mk.injEq, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_left]
    rw [← heq]; exact hWinv _ (eDiag k0) hk0
  have hall_off : ∀ i j : ℕ, i ≠ j → sOff i j ∈ W := fun i j hij => by
    have heq : rho (hadamard i j hij) (eDiag i) =
        (2 : ℂ)⁻¹ • (eDiag i + eDiag j + sOff i j) := by
      have he0 : (eDiag i).1 = outerProd (lp.single 2 i 1) (lp.single 2 i 1) := by
        ext ⟨p, q⟩; simp only [eDiag, outerProd_apply, lp_single_apply, Prod.mk.injEq]
        by_cases hp : p = i <;> by_cases hq : q = i <;> simp [hp, hq]
      have hact : (rho (hadamard i j hij) (eDiag i)).1 =
          outerProd (hadamard i j hij (lp.single 2 i 1)) (hadamard i j hij (lp.single 2 i 1)) := by
        change tensorAction (hadamard i j hij) (eDiag i).1 = _
        rw [he0, tensorAction_outerProd]
      ext ⟨p, q⟩
      have h1 : ∀ k, hadamard i j hij (lp.single 2 i 1) k =
          if k = i then ((Real.sqrt 2)⁻¹ : ℝ) else if k = j then ((Real.sqrt 2)⁻¹ : ℝ) else 0 := by
        intro k; rw [hadamard_apply]; simp only [lp_single_apply]
        by_cases hki : k = i
        · rw [hki]; simp [hij.symm]
        · by_cases hkj : k = j
          · rw [hkj]; simp [hij.symm]
          · simp [hki, hkj]
      change (rho (hadamard i j hij) (eDiag i)).1 (p, q) =
        ((2 : ℂ)⁻¹ • ((eDiag i).1 + (eDiag j).1 + (sOff i j).1)) (p, q)
      rw [hact]
      simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        outerProd_apply, h1, eDiag, sOff, lp_single_apply, Prod.mk.injEq]
      have hs2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
        norm_num
      by_cases hpi : p = i <;> by_cases hpj : p = j <;> by_cases hqi : q = i <;>
        by_cases hqj : q = j
      all_goals try exact absurd (hpi.symm.trans hpj) hij
      all_goals try exact absurd (hqi.symm.trans hqj) hij
      all_goals simp [hpi, hpj, hqi, hqj, hij, hij.symm, hs2] <;> ring
    have hmem : (2 : ℂ)⁻¹ • (eDiag i + eDiag j + sOff i j) ∈ W := by
      rw [← heq]; exact hWinv _ (eDiag i) (hall_diag i)
    have hsum : eDiag i + eDiag j + sOff i j ∈ W := by
      have h2 := W.smul_mem (2 : ℂ) hmem
      rwa [smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul] at h2
    have hsub := W.sub_mem hsum (W.add_mem (hall_diag i) (hall_diag j))
    simpa [add_sub_cancel_left] using hsub
  intro y _
  let approxV (N : ℕ) : V :=
    (∑ m ∈ Finset.range N, y.1 (m, m) • eDiag m) +
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, y.1 (m, n) • sOff m n
  have hmemV : ∀ N, approxV N ∈ W := fun N =>
    W.add_mem (W.sum_mem fun m _ => W.smul_mem _ (hall_diag m))
      (W.sum_mem fun m _ => W.sum_mem fun n hn =>
        W.smul_mem _ (hall_off m n (Finset.mem_range.mp hn).ne'))
  have hcoe : ∀ N, (approxV N).1 =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, lp.single 2 p (y.1 p) := fun N => approxV_coe y N
  have htend : Filter.Tendsto approxV Filter.atTop (nhds y) := by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S, hS⟩ := lp_approx_finset y.1 hε
    refine ⟨S.sup (fun p => max p.1 p.2 + 1), fun N hN => ?_⟩
    rw [dist_comm, dist_eq_norm, hcoe N]
    have hsub : S ⊆ Finset.range N ×ˢ Finset.range N := fun p hp => by
      have hm : max p.1 p.2 + 1 ≤ N :=
        (Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2 + 1) hp).trans hN
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hle : ∑' p, (if p ∈ Finset.range N ×ˢ Finset.range N then (0 : ℝ) else ‖y.1 p‖ ^ 2) ≤
        ∑' p, (if p ∈ S then (0 : ℝ) else ‖y.1 p‖ ^ 2) := by
      have hfinN : Summable (fun p : ℕ × ℕ => if p ∈ Finset.range N ×ˢ Finset.range N then ‖y.1 p‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N ×ˢ Finset.range N) fun _ h => if_neg h
      have hfinS : Summable (fun p : ℕ × ℕ => if p ∈ S then ‖y.1 p‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := S) fun _ h => if_neg h
      have hs1 : Summable (fun p => if p ∈ Finset.range N ×ˢ Finset.range N then (0 : ℝ) else ‖y.1 p‖ ^ 2) :=
        ((lp_summable_sq y.1).sub hfinN).congr fun p => by split_ifs <;> ring
      have hs0 : Summable (fun p => if p ∈ S then (0 : ℝ) else ‖y.1 p‖ ^ 2) :=
        ((lp_summable_sq y.1).sub hfinS).congr fun p => by split_ifs <;> ring
      refine hs1.tsum_le_tsum (fun p => ?_) hs0
      by_cases h1 : p ∈ Finset.range N ×ˢ Finset.range N <;> by_cases h2 : p ∈ S
      · simp [h1, h2]
      · simp [h1, h2, sq_nonneg]
      · exact absurd (hsub h2) h1
      · simp [h1, h2]
    have hsq : ‖y.1 - ∑ p ∈ Finset.range N ×ˢ Finset.range N, lp.single 2 p (y.1 p)‖ ^ 2 < ε ^ 2 := by
      rw [lp_sum_single_diff]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  exact hWclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmemV)

private noncomputable def cycleEquiv (N : ℕ) : Equiv.Perm ℕ where
  toFun k := if k < N then k + 1 else if k = N then 0 else k
  invFun k := if k = 0 then N else if k ≤ N then k - 1 else k
  left_inv k := by
    dsimp only
    by_cases h1 : k < N
    · simp [h1, show k + 1 ≠ 0 by omega, show k + 1 ≤ N by omega]
    · by_cases h2 : k = N
      · subst h2; simp
      · simp [h1, h2, show k ≠ 0 by omega, show ¬ k ≤ N by omega]
  right_inv k := by
    dsimp only
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases hle : k ≤ N
      · simp [h0, hle, show k - 1 < N by omega]; omega
      · simp [h0, hle, show ¬ k < N by omega, show k ≠ N by omega]

private lemma norm_inv_two_pow_sq (k : ℕ) : ‖(2 : ℂ)⁻¹ ^ k‖ ^ 2 = (4 : ℝ)⁻¹ ^ k := by
  rw [norm_pow, norm_inv, Complex.norm_ofNat, ← pow_mul, mul_comm k 2, pow_mul]
  norm_num

private noncomputable def vElem : V :=
  ⟨⟨fun p => if p.1 = p.2 then (2 : ℂ)⁻¹ ^ p.1 else 0, lp_memℓp_prod
    (fun i => summable_of_ne_finset_zero (s := {i}) fun j hj => by
      simp [Ne.symm (Finset.mem_singleton.not.mp hj)])
    (by
      have hpt : (fun i => ∑' j, ‖if i = j then (2 : ℂ)⁻¹ ^ i else 0‖ ^ 2) =
          fun i => ((4 : ℝ)⁻¹) ^ i := by
        ext i
        rw [tsum_eq_single i (fun j hj => by simp [hj.symm]), if_pos rfl, norm_inv_two_pow_sq]
      rw [hpt]; exact summable_geometric_of_lt_one (by positivity) (by norm_num))⟩,
  fun i j => by dsimp; split_ifs <;> simp_all⟩

private noncomputable def wElem : V :=
  ⟨⟨fun p => if 0 < p.1 ∧ p.1 = p.2 then (2 : ℂ)⁻¹ ^ (p.1 - 1) else 0, lp_memℓp_prod
    (fun i => summable_of_ne_finset_zero (s := {i}) fun j hj => by
      simp [Ne.symm (Finset.mem_singleton.not.mp hj)])
    (by
      have hpt : ∀ i : ℕ, (∑' j, ‖if 0 < i ∧ i = j then (2 : ℂ)⁻¹ ^ (i - 1) else 0‖ ^ 2) ≤
          (4 : ℝ)⁻¹ ^ (i - 1) := fun i => by
        rw [tsum_eq_single i (fun j hj => by simp [hj.symm])]
        split_ifs
        · rw [norm_inv_two_pow_sq]
        · simp
      have hs : Summable (fun i : ℕ => ((4 : ℝ)⁻¹) ^ (i - 1)) := by
        rw [← summable_nat_add_iff 1]
        simpa using summable_geometric_of_lt_one (by positivity) (by norm_num : (4 : ℝ)⁻¹ < 1)
      exact hs.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) hpt)⟩,
  fun i j => by dsimp; split_ifs <;> simp_all <;> omega⟩

private lemma vElem_ne_zero : vElem ≠ 0 := fun h => by
  have := congrArg (fun x : V => (x.1 : M2) (0, 0)) h
  simp [vElem] at this

private lemma wElem_ne_zero : wElem ≠ 0 := fun h => by
  have := congrArg (fun x : V => (x.1 : M2) (1, 1)) h
  simp [wElem] at this

end OMA.P_mo_127956

section
open OMA.P_mo_127956

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127956.main) := by
  intro hmain
  have : TopologicalSpace.SeparableSpace H := lp_separable
  have hclosed := @hmain H V _ _ _ _ _ _ _ _ _ H_infiniteDimensional rho
    rho_isStronglyContinuous rho_isIrreducibleRep vElem vElem_ne_zero
  let seq : ℕ → { x : V // x ≠ 0 } := fun N =>
    ⟨rho (permUnitary (cycleEquiv N)) vElem,
      (map_ne_zero_iff _ (rho _).injective).mpr vElem_ne_zero⟩
  have htend : Filter.Tendsto seq Filter.atTop (nhds ⟨wElem, wElem_ne_zero⟩) := by
    rw [tendsto_subtype_rng, tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    have hgeom : Filter.Tendsto (fun N : ℕ => 4 * ((4 : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul 4
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hgeom) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N0 + 1, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hbound : ‖(seq N).1.1 - wElem.1‖ ^ 2 ≤ 4 * ((4 : ℝ)⁻¹) ^ N := by
      rw [lp_norm_sq, (lp_summable_sq _).tsum_prod' (summable_row _)]
      have hdiag : ∀ i : ℕ, ∑' j : ℕ, ‖((seq N).1.1 - wElem.1) (i, j)‖ ^ 2 =
          ‖((seq N).1.1 - wElem.1) (i, i)‖ ^ 2 := fun i => by
        rw [tsum_eq_single i]
        intro j hij
        have h1 : (seq N).1.1 (i, j) = 0 := by
          change tensorAction (permUnitary (cycleEquiv N)) vElem.1 (i, j) = 0
          rw [tensorAction_permUnitary]
          have hne : (cycleEquiv N).symm i ≠ (cycleEquiv N).symm j :=
            (cycleEquiv N).symm.injective.ne hij.symm
          simp [vElem, hne]
        have h2 : wElem.1 (i, j) = 0 := by simp [wElem, hij.symm]
        change ‖(seq N).1.1 (i, j) - wElem.1 (i, j)‖ ^ 2 = 0
        rw [h1, h2]; simp
      simp_rw [hdiag]
      have hsum_diag : Summable (fun i : ℕ => ‖((seq N).1.1 - wElem.1) (i, i)‖ ^ 2) := by
        have := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp
          (lp_summable_sq ((seq N).1.1 - wElem.1))).2
        exact this.congr hdiag
      have hsplit : ∑' i : ℕ, ‖((seq N).1.1 - wElem.1) (i, i)‖ ^ 2 =
          ‖((seq N).1.1 - wElem.1) (0, 0)‖ ^ 2 +
            ∑' k : ℕ, ‖((seq N).1.1 - wElem.1) (k + 1, k + 1)‖ ^ 2 := by
        rw [← hsum_diag.sum_add_tsum_nat_add 1]; simp
      have h0 : ‖((seq N).1.1 - wElem.1) (0, 0)‖ ^ 2 = (4 : ℝ)⁻¹ ^ N := by
        have hv : (seq N).1.1 (0, 0) = (2 : ℂ)⁻¹ ^ N := by
          change tensorAction (permUnitary (cycleEquiv N)) vElem.1 (0, 0) = _
          rw [tensorAction_permUnitary]
          change (if (cycleEquiv N).symm 0 = (cycleEquiv N).symm 0 then
            (2 : ℂ)⁻¹ ^ (cycleEquiv N).symm 0 else 0) = _
          rw [if_pos rfl]; simp [cycleEquiv]
        have hw : wElem.1 (0, 0) = 0 := by simp [wElem]
        change ‖(seq N).1.1 (0, 0) - wElem.1 (0, 0)‖ ^ 2 = _
        rw [hv, hw, sub_zero, norm_inv_two_pow_sq]
      have htail : ∀ k : ℕ, ‖((seq N).1.1 - wElem.1) (k + 1, k + 1)‖ ^ 2 =
          if k < N then 0 else ((4 : ℝ)⁻¹) ^ (k + 1) := fun k => by
        have hv : (seq N).1.1 (k + 1, k + 1) =
            if k < N then (2 : ℂ)⁻¹ ^ k else (2 : ℂ)⁻¹ ^ (k + 1) := by
          change tensorAction (permUnitary (cycleEquiv N)) vElem.1 (k + 1, k + 1) = _
          rw [tensorAction_permUnitary]
          have hc : (cycleEquiv N).symm (k + 1) = if k < N then k else k + 1 := by
            dsimp [cycleEquiv]; split_ifs <;> omega
          change (if (cycleEquiv N).symm (k + 1) = (cycleEquiv N).symm (k + 1) then
            (2 : ℂ)⁻¹ ^ (cycleEquiv N).symm (k + 1) else 0) = _
          rw [if_pos rfl, hc]; split_ifs <;> rfl
        have hw : wElem.1 (k + 1, k + 1) = (2 : ℂ)⁻¹ ^ k := by simp [wElem]
        change ‖(seq N).1.1 (k + 1, k + 1) - wElem.1 (k + 1, k + 1)‖ ^ 2 = _
        rw [hv, hw]
        split_ifs
        · simp
        · have hsub : (2 : ℂ)⁻¹ ^ (k + 1) - (2 : ℂ)⁻¹ ^ k = -((2 : ℂ)⁻¹ ^ (k + 1)) := by ring
          rw [hsub, norm_neg, norm_inv_two_pow_sq]
      have hsum_tail : (∑' k : ℕ, if k < N then (0 : ℝ) else ((4 : ℝ)⁻¹) ^ (k + 1)) =
          ∑' m : ℕ, ((4 : ℝ)⁻¹) ^ (m + N + 1) := by
        have hs : Summable (fun k : ℕ => if k < N then (0 : ℝ) else ((4 : ℝ)⁻¹) ^ (k + 1)) := by
          have hgeom_s : Summable (fun k : ℕ => ((4 : ℝ)⁻¹) ^ (k + 1)) := by
            simpa [pow_succ] using (summable_geometric_of_lt_one (by positivity)
              (by norm_num : (4 : ℝ)⁻¹ < 1)).mul_right (4 : ℝ)⁻¹
          exact hgeom_s.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
            (fun k => by split_ifs <;> [positivity; exact le_rfl])
        rw [← hs.sum_add_tsum_nat_add N]
        have hz : ∑ i ∈ Finset.range N, (if i < N then (0 : ℝ) else ((4 : ℝ)⁻¹) ^ (i + 1)) = 0 :=
          Finset.sum_eq_zero fun i hi => if_pos (Finset.mem_range.mp hi)
        rw [hz, zero_add]
        congr 1; ext m; simp [if_neg (by omega : ¬ m + N < N), add_comm, add_left_comm]
      have hval_tail : (∑' m : ℕ, ((4 : ℝ)⁻¹) ^ (m + N + 1)) =
          ((4 : ℝ)⁻¹) ^ (N + 1) * (4 / 3) := by
        have heq : (fun m : ℕ => ((4 : ℝ)⁻¹) ^ (m + N + 1)) =
            fun m => ((4 : ℝ)⁻¹) ^ (N + 1) * ((4 : ℝ)⁻¹) ^ m := by
          ext m; rw [← pow_add]; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        norm_num
      rw [hsplit, h0]
      simp_rw [htail]
      rw [hsum_tail, hval_tail]
      have hNpow : (4 : ℝ)⁻¹ ^ (N + 1) = (4 : ℝ)⁻¹ ^ N * 4⁻¹ := by rw [pow_succ]
      rw [hNpow]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 4⁻¹) N]
    have hlt := hN0 N (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hbound.trans_lt hlt)
  have hpre : IsClosed ((Projectivization.mk' ℂ) ⁻¹'
      Set.range (fun u : H ≃ₗᵢ[ℂ] H =>
        Projectivization.mk ℂ (rho u vElem)
          ((map_ne_zero_iff (rho u) (rho u).injective).mpr vElem_ne_zero))) :=
    isClosed_coinduced.mp hclosed
  have hmem := hpre.mem_of_tendsto htend (Filter.Eventually.of_forall fun N => ⟨permUnitary (cycleEquiv N), rfl⟩)
  obtain ⟨u, hu⟩ := hmem
  have hmk : Projectivization.mk ℂ (rho u vElem) ((map_ne_zero_iff _ (rho u).injective).mpr vElem_ne_zero) =
      Projectivization.mk ℂ wElem wElem_ne_zero := hu
  rw [Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨c, hc⟩ := hmk
  have hce : (c : ℂ) • wElem.1 = tensorAction u vElem.1 := by
    rw [← Units.smul_def]
    exact congrArg Subtype.val hc
  let e0 : H := lp.single 2 0 (1 : ℂ)
  let z : H := u.symm e0
  let zc : H := ⟨fun k => star (z k), memℓp_two_of_summable (by simpa using lp_summable_sq z)⟩
  have hw0 : ⟪outerProd e0 (u zc), wElem.1⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    have hz : ∀ p : ℕ × ℕ, ⟪outerProd e0 (u zc) p, wElem.1 p⟫_ℂ = 0 := fun ⟨i, j⟩ => by
      by_cases hi : i = 0
      · subst hi; simp [wElem]
      · simp [e0, outerProd_apply, lp_single_apply, hi]
    simp_rw [hz, tsum_zero]
  have huv : ⟪outerProd e0 (u zc), tensorAction u vElem.1⟫_ℂ =
      ⟪outerProd z zc, vElem.1⟫_ℂ := by
    rw [← (tensorAction u.symm).inner_map_map, tensorAction_outerProd]
    have hmul : tensorAction u.symm (tensorAction u vElem.1) = vElem.1 := by
      have h1 : u.symm * u = 1 := by ext x; simp
      rw [← tensorAction_mul, h1, tensorAction_one]
    rw [hmul, LinearIsometryEquiv.symm_apply_apply]
  have hpos : 0 < (⟪outerProd z zc, vElem.1⟫_ℂ).re := by
    have hsum : Summable (fun p : ℕ × ℕ => ⟪outerProd z zc p, vElem.1 p⟫_ℂ) :=
      lp.summable_inner (outerProd z zc) vElem.1
    have hsum_row : ∀ i : ℕ, Summable (fun j : ℕ => ⟪outerProd z zc (i, j), vElem.1 (i, j)⟫_ℂ) :=
      fun i => summable_of_ne_finset_zero (s := {i}) fun j hj => by
        simp [vElem, Ne.symm (Finset.mem_singleton.not.mp hj)]
    rw [lp.inner_eq_tsum, hsum.tsum_prod' hsum_row]
    have hrow : ∀ i : ℕ, ∑' j : ℕ, ⟪outerProd z zc (i, j), vElem.1 (i, j)⟫_ℂ =
        ((‖z i‖ ^ 2 * (2 : ℝ)⁻¹ ^ i : ℝ) : ℂ) := fun i => by
      rw [tsum_eq_single i (fun j hj => by simp [vElem, hj.symm])]
      simp only [outerProd_apply, vElem, ↓reduceIte, zc, RCLike.inner_apply]
      rw [Complex.star_def, Complex.mul_conj', map_pow, Complex.conj_ofReal]
      push_cast; ring
    simp_rw [hrow]
    have hs_re : Summable (fun i : ℕ => ‖z i‖ ^ 2 * (2 : ℝ)⁻¹ ^ i) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun i => mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) (by norm_num)))
        (lp_summable_sq z)
    have htsum : (∑' i : ℕ, ((‖z i‖ ^ 2 * (2 : ℝ)⁻¹ ^ i : ℝ) : ℂ)).re =
        ∑' i : ℕ, ‖z i‖ ^ 2 * (2 : ℝ)⁻¹ ^ i := by
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    have hz_norm : ‖z‖ = 1 := by
      change ‖u.symm e0‖ = 1
      rw [u.symm.norm_map]; simp [e0, lp.norm_single]
    have hz_ne : z ≠ 0 := fun h => by rw [h, norm_zero] at hz_norm; norm_num at hz_norm
    obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by
      by_contra h; push Not at h; apply hz_ne; ext k; exact h k
    have hterm : 0 < ‖z k‖ ^ 2 * (2 : ℝ)⁻¹ ^ k := by positivity
    exact htsum ▸ hterm.trans_le (hs_re.le_tsum k fun _ _ => by positivity)
  have hzero : ⟪outerProd z zc, vElem.1⟫_ℂ = 0 := by
    rw [← huv, ← hce, inner_smul_right, hw0, mul_zero]
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end
