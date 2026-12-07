import OMAStatements.S_mo_122594

open OMA.S_mo_122594 Matrix
open scoped Matrix.Norms.Operator

private lemma mem_orth_iff {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    A ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↔ A * A.transpose = 1 := by
  change A ∈ Matrix.unitaryGroup (Fin (n + 1)) ℝ ↔ _
  rw [Matrix.mem_unitaryGroup_iff]
  rfl

private lemma mem_orth_iff' {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    A ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↔ A.transpose * A = 1 := by
  change A ∈ Matrix.unitaryGroup (Fin (n + 1)) ℝ ↔ _
  rw [Matrix.mem_unitaryGroup_iff']
  rfl

private lemma exp_mem_SO {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hskew : X.transpose = -X) :
    NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  have horth : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
    intro t
    rw [mem_orth_iff']
    have htr : (t • X).transpose = -(t • X) := by rw [Matrix.transpose_smul, hskew, smul_neg]
    have hcomm : Commute (-(t • X)) (t • X) := by
      show -(t • X) * (t • X) = (t • X) * -(t • X)
      simp
    rw [← Matrix.exp_transpose, htr, ← Matrix.exp_add_of_commute _ _ hcomm,
      neg_add_cancel, NormedSpace.exp_zero]
  have hdet_sq : ∀ t : ℝ, (NormedSpace.exp (t • X)).det ^ 2 = 1 := by
    intro t
    have h := (mem_orth_iff' _).mp (horth t)
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    simpa [pow_two] using hd
  have hcont : Continuous (fun t : ℝ => (NormedSpace.exp (t • X)).det) := by
    refine Continuous.matrix_det ?_
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hdet1 : (NormedSpace.exp X).det = 1 := by
    have h0 : (NormedSpace.exp ((0 : ℝ) • X)).det = 1 := by simp
    have h1sq := hdet_sq 1
    rcases sq_eq_one_iff.mp h1sq with h1 | hm1
    · simpa using h1
    · exfalso
      have h0mem : (0 : ℝ) ∈ Set.Icc (NormedSpace.exp ((1 : ℝ) • X)).det (NormedSpace.exp ((0 : ℝ) • X)).det := by
        rw [hm1, h0]; norm_num
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn h0mem
      dsimp only at ht
      have := hdet_sq t
      rw [ht] at this
      norm_num at this
  refine ⟨?_, hdet1⟩
  simpa using horth 1

private def skewJ {n : ℕ} (w : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => if j = Fin.last n then w i else if i = Fin.last n then -w j else 0

private lemma skewJ_mem_hSet {n : ℕ} (w : Fin (n + 1) → ℝ) (hwlast : w (Fin.last n) = 0) :
    skewJ w ∈ hSet n := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, skewJ]
    by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n
    · subst hi; subst hj; simp [hwlast]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · intro i j hi hj
    simp [skewJ, hi, hj]

private lemma skewJ_mulVec_last {n : ℕ} (w : Fin (n + 1) → ℝ) :
    (skewJ w).mulVec (Pi.single (Fin.last n) 1) = w := by
  ext i
  simp [Matrix.mulVec, dotProduct, skewJ, Pi.single_apply]

private lemma skewJ_mulVec_self {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hwlast : w (Fin.last n) = 0) (hwnorm : ∑ i, w i ^ 2 = 1) :
    (skewJ w).mulVec w = -Pi.single (Fin.last n) 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, skewJ, Pi.neg_apply, Pi.single_apply]
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [↓reduceIte]
    have hsum : ∑ x : Fin (n + 1), (if x = Fin.last n then w (Fin.last n) else -w x) * w x =
        -(∑ x : Fin (n + 1), w x ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = Fin.last n
      · subst hx; simp [hwlast]
      · simp [hx, pow_two]
    rw [hsum, hwnorm]
  · simp only [hi, ↓reduceIte]
    have hzero : ∑ x : Fin (n + 1), (if x = Fin.last n then w i else 0) * w x = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x = Fin.last n
      · subst hx; simp [hwlast]
      · simp [hx]
    simpa [hi] using hzero

private lemma exp_skewJ_mulVec_last {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hwlast : w (Fin.last n) = 0) (hwnorm : ∑ i, w i ^ 2 = 1) (θ : ℝ) :
    (NormedSpace.exp (θ • skewJ w)).mulVec (Pi.single (Fin.last n) 1) =
      Real.cos θ • Pi.single (Fin.last n) 1 + Real.sin θ • w := by
  let e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  let J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := skewJ w
  let g : ℝ → (Fin (n + 1) → ℝ) := fun t => Real.cos t • e + Real.sin t • w
  let u : ℝ → (Fin (n + 1) → ℝ) := fun t => (NormedSpace.exp (-(t • J))).mulVec (g t)
  have hderiv_u : ∀ t : ℝ, HasDerivAt u 0 t := by
    intro t
    have hcomm : (-J) * NormedSpace.exp (t • (-J)) = NormedSpace.exp (t • (-J)) * (-J) := by
      have h1 : Commute (-J) (t • (-J)) := by
        show (-J) * (t • (-J)) = (t • (-J)) * (-J)
        simp
      exact h1.exp_right
    have hA' := hasDerivAt_exp_smul_const (-J) t
    have hg : HasDerivAt g (J.mulVec (g t)) t := by
      have hc : HasDerivAt (fun s : ℝ => Real.cos s • e) ((-Real.sin t) • e) t :=
        (Real.hasDerivAt_cos t).smul_const e
      have hs : HasDerivAt (fun s : ℝ => Real.sin s • w) (Real.cos t • w) t :=
        (Real.hasDerivAt_sin t).smul_const w
      have hadd := hc.add hs
      have hJ : J.mulVec (g t) = (-Real.sin t) • e + Real.cos t • w := by
        simp only [g, Matrix.mulVec_add, Matrix.mulVec_smul, J, e, skewJ_mulVec_last,
          skewJ_mulVec_self w hwlast hwnorm, smul_neg, neg_smul]
        abel
      rwa [← hJ] at hadd
    have hbil : ∀ i : Fin (n + 1), HasDerivAt (fun s => u s i) 0 t := by
      intro i
      have hsum : HasDerivAt (fun s => ∑ j, NormedSpace.exp (-(s • J)) i j * g s j)
          (∑ j, ((-(NormedSpace.exp (-(t • J)) * J)) i j * g t j +
            NormedSpace.exp (-(t • J)) i j * (J.mulVec (g t)) j)) t := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have h1 : HasDerivAt (fun s => NormedSpace.exp (-(s • J)) i j)
            ((-(NormedSpace.exp (-(t • J)) * J)) i j) t := by
          let projIJ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ :=
            { toFun := fun A => A i j
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have h1' := projIJ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hA'
          have h1'' : HasDerivAt (fun s => NormedSpace.exp (-(s • J)) i j)
              ((LinearMap.toContinuousLinearMap projIJ) (NormedSpace.exp (t • -J) * -J)) t :=
            h1'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
              change NormedSpace.exp (-(s • J)) i j = NormedSpace.exp (s • -J) i j
              rw [smul_neg])
          rwa [show (LinearMap.toContinuousLinearMap projIJ) (NormedSpace.exp (t • -J) * -J) =
              (-(NormedSpace.exp (-(t • J)) * J)) i j by
            change (NormedSpace.exp (t • -J) * -J) i j = _
            simp [smul_neg]] at h1''
        have h2 : HasDerivAt (fun s => g s j) ((J.mulVec (g t)) j) t :=
          hasDerivAt_pi.mp hg j
        exact h1.mul h2
      have hval : (∑ j, ((-(NormedSpace.exp (-(t • J)) * J)) i j * g t j +
          NormedSpace.exp (-(t • J)) i j * (J.mulVec (g t)) j)) = 0 := by
        rw [Finset.sum_add_distrib]
        have hleft : (∑ j, (-(NormedSpace.exp (-(t • J)) * J)) i j * g t j) =
            -((NormedSpace.exp (-(t • J)) * J).mulVec (g t) i) := by
          simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
        have hright : (∑ j, NormedSpace.exp (-(t • J)) i j * (J.mulVec (g t)) j) =
            (NormedSpace.exp (-(t • J))).mulVec (J.mulVec (g t)) i := rfl
        rw [hleft, hright, Matrix.mulVec_mulVec, neg_add_cancel]
      rw [hval] at hsum
      exact hsum
    exact hasDerivAt_pi.mpr hbil
  have hu_const : u θ = u 0 :=
    is_const_of_deriv_eq_zero (fun t => (hderiv_u t).differentiableAt)
      (fun t => (hderiv_u t).deriv) θ 0
  have hu0 : u 0 = e := by
    simp [u, g, Matrix.one_mulVec]
  rw [hu0] at hu_const
  calc (NormedSpace.exp (θ • J)).mulVec e
      = (NormedSpace.exp (θ • J)).mulVec ((NormedSpace.exp (-(θ • J))).mulVec (g θ)) := by
        rw [← hu_const]
    _ = (NormedSpace.exp (θ • J) * NormedSpace.exp (-(θ • J))).mulVec (g θ) := by
        rw [Matrix.mulVec_mulVec]
    _ = (NormedSpace.exp (θ • J + -(θ • J))).mulVec (g θ) := by
        have hcomm : Commute (θ • J) (-(θ • J)) := by
          show (θ • J) * -(θ • J) = -(θ • J) * (θ • J)
          simp
        rw [← Matrix.exp_add_of_commute _ _ hcomm]
    _ = g θ := by simp [Matrix.one_mulVec]

theorem OMA.solution : type_of% @OMA.S_mo_122594.main := by
  intro n k
  constructor
  · intro hk
    let e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
    let v : Fin (n + 1) → ℝ := k.mulVec e
    have hv_norm : ∑ i, v i ^ 2 = 1 := by
      have horth : k.transpose * k = 1 := (mem_orth_iff' k).mp hk.1
      have hdot : dotProduct v v = 1 := by
        calc dotProduct (k.mulVec e) (k.mulVec e)
            = dotProduct e (k.transpose.mulVec (k.mulVec e)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
          _ = dotProduct e ((k.transpose * k).mulVec e) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct e e := by rw [horth, Matrix.one_mulVec]
          _ = 1 := by simp [e, dotProduct, Pi.single_apply]
      simpa [dotProduct, pow_two] using hdot
    let c : ℝ := v (Fin.last n)
    let u : Fin (n + 1) → ℝ := fun i => if i = Fin.last n then 0 else v i
    have hu_sq : (∑ i, u i ^ 2) + c ^ 2 = 1 := by
      rw [← hv_norm]
      have hsplit : ∑ i : Fin (n + 1), v i ^ 2 =
          (∑ i ∈ Finset.univ.erase (Fin.last n), v i ^ 2) + v (Fin.last n) ^ 2 := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
      have husum : ∑ i : Fin (n + 1), u i ^ 2 = ∑ i ∈ Finset.univ.erase (Fin.last n), v i ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))]
        have h0 : u (Fin.last n) ^ 2 = 0 := by simp [u]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ Fin.last n := (Finset.mem_erase.mp hi).1
        simp [u, hne]
      rw [husum, hsplit]
    have hc_le : -1 ≤ c ∧ c ≤ 1 := by
      have hunn : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hc2 : c ^ 2 ≤ 1 := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
    have hexists_h : ∃ h ∈ H n, h ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ ∧
        h.mulVec e = v := by
      by_cases hu0 : ∑ i, u i ^ 2 = 0
      · have hu_zero : ∀ i, u i = 0 := by
          intro i
          have hle : u i ^ 2 ≤ ∑ j, u j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
          nlinarith [sq_nonneg (u i)]
        have hc2 : c ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
        · refine ⟨1, (H n).one_mem, one_mem _, ?_⟩
          rw [Matrix.one_mulVec]
          ext i
          by_cases hi : i = Fin.last n
          · subst hi; simp [e, c, hc1]
          · have := hu_zero i; simp [u, hi] at this; simp [e, hi, this]
        · cases n with
          | zero =>
            exfalso
            have hd : k.det = 1 := hk.2
            have hdet0 : k.det = k 0 0 := by simp
            have hv0 : c = k 0 0 := by simp [c, v, e]
            linarith
          | succ m =>
            let w : Fin (m + 2) → ℝ := Pi.single 0 1
            have hwlast : w (Fin.last (m + 1)) = 0 := by
              simp [w, Fin.last]
            have hwnorm : ∑ i, w i ^ 2 = 1 := by simp [w, Pi.single_apply]
            have hmem : Real.pi • skewJ w ∈ hSet (m + 1) := by
              have hJ := skewJ_mem_hSet w hwlast
              exact ⟨by rw [Matrix.transpose_smul, hJ.1, smul_neg],
                fun i j hi hj => by simp [hJ.2 i j hi hj]⟩
            refine ⟨NormedSpace.exp (Real.pi • skewJ w),
              Submonoid.subset_closure ⟨Real.pi • skewJ w, hmem, rfl⟩,
              exp_mem_SO _ hmem.1, ?_⟩
            rw [exp_skewJ_mulVec_last w hwlast hwnorm Real.pi, Real.cos_pi, Real.sin_pi,
              zero_smul, add_zero]
            ext i
            by_cases hi : i = Fin.last (m + 1)
            · subst hi; simp [c, hcm1]
            · have := hu_zero i; simp [u, hi] at this; simp [hi, this]
      · have hupos : 0 < ∑ i, u i ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hu0)
        let s : ℝ := Real.sqrt (∑ i, u i ^ 2)
        have hspos : 0 < s := Real.sqrt_pos.mpr hupos
        have hs2 : s ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt (le_of_lt hupos)
        let w : Fin (n + 1) → ℝ := (1 / s) • u
        have hwlast : w (Fin.last n) = 0 := by simp [w, u]
        have hwnorm : ∑ i, w i ^ 2 = 1 := by
          have : ∑ i, w i ^ 2 = (1 / s) ^ 2 * ∑ i, u i ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [w]; ring
          rw [this, ← hs2]
          field_simp [ne_of_gt hspos]
        let θ : ℝ := Real.arccos c
        have hcos : Real.cos θ = c := Real.cos_arccos hc_le.1 hc_le.2
        have hsin : Real.sin θ = s := by
          rw [Real.sin_arccos]
          have : 1 - c ^ 2 = ∑ i, u i ^ 2 := by linarith
          rw [this]
        have hmem : θ • skewJ w ∈ hSet n := by
          have hJ := skewJ_mem_hSet w hwlast
          exact ⟨by rw [Matrix.transpose_smul, hJ.1, smul_neg],
            fun i j hi hj => by simp [hJ.2 i j hi hj]⟩
        refine ⟨NormedSpace.exp (θ • skewJ w),
          Submonoid.subset_closure ⟨θ • skewJ w, hmem, rfl⟩,
          exp_mem_SO _ hmem.1, ?_⟩
        rw [exp_skewJ_mulVec_last w hwlast hwnorm θ, hcos, hsin]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, Pi.single_apply]
        by_cases hi : i = Fin.last n
        · subst hi; simp [u, c]
        · simp only [hi, ↓reduceIte, mul_zero, zero_add, u]
          field_simp [ne_of_gt hspos]
    obtain ⟨h, hhH, hhSO, hhv⟩ := hexists_h
    let m : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := h.transpose * k
    have hht : h.transpose ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
      refine ⟨?_, ?_⟩
      · change h.transpose ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ
        rw [mem_orth_iff', Matrix.transpose_transpose]
        exact (mem_orth_iff h).mp hhSO.1
      · change h.transpose.det = 1
        rw [Matrix.det_transpose]
        exact hhSO.2
    have hmM : m ∈ M n := by
      refine ⟨mul_mem hht hk, ?_⟩
      change (h.transpose * k).mulVec e = e
      rw [← Matrix.mulVec_mulVec]
      change h.transpose.mulVec v = e
      rw [← hhv, Matrix.mulVec_mulVec, (mem_orth_iff' h).mp hhSO.1, Matrix.one_mulVec]
    refine ⟨h, hhH, m, hmM, ?_⟩
    dsimp only [m]
    rw [← Matrix.mul_assoc, (mem_orth_iff h).mp hhSO.1, Matrix.one_mul]
  · rintro ⟨h, hhH, m, hmM, rfl⟩
    have hhSO : h ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
      refine Submonoid.closure_induction ?_ (one_mem _) (fun _ _ _ _ ha hb => mul_mem ha hb) hhH
      rintro _ ⟨X, hX, rfl⟩
      exact exp_mem_SO X hX.1
    exact mul_mem hhSO hmM.1
