import OMAStatements.S_mo_122594
import Mathlib

open Matrix in
theorem OMA_rot (n : ℕ) (b : Fin (n+1) → ℝ) (t : ℝ) (hb0 : b (Fin.last n) = 0)
    (hb1 : ∑ i, b i * b i = 1) :
    (NormedSpace.exp (Matrix.of fun i j : Fin (n+1) =>
        t * (b i * (if j = Fin.last n then 1 else 0) - (if i = Fin.last n then 1 else 0) * b j)))
      *ᵥ (Pi.single (Fin.last n) (1 : ℝ)) =
    fun i => Real.cos t * (if i = Fin.last n then 1 else 0) + Real.sin t * b i := by
  set X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j : Fin (n+1) =>
        t * (b i * (if j = Fin.last n then 1 else 0) - (if i = Fin.last n then 1 else 0) * b j)
    with hX
  set E : Fin (n+1) → ℝ := Pi.single (Fin.last n) (1 : ℝ) with hE
  have hX1 : X *ᵥ E = t • b := by
    ext i
    simp [hX, hE, hb0]
  have hX2 : X *ᵥ b = (-t) • E := by
    ext i
    simp only [hX, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, hE]
    have : ∀ j, t * (b i * (if j = Fin.last n then 1 else 0) -
        (if i = Fin.last n then 1 else 0) * b j) * b j =
        t * b i * (if j = Fin.last n then b j else 0) -
          t * (if i = Fin.last n then 1 else 0) * (b j * b j) := by
      intro j; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hb1]
    by_cases hi : i = Fin.last n <;> simp [hb0, hi]
  have hpow : ∀ k : ℕ, (X ^ k) *ᵥ E =
      (((t : ℂ) * Complex.I) ^ k).re • E + (((t : ℂ) * Complex.I) ^ k).im • b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hX1, hX2, pow_succ]
      ext i
      simp [Complex.mul_re, Complex.mul_im]
      ring
  have hS : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • X ^ k) (NormedSpace.exp X) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hC : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • ((t : ℂ) * Complex.I) ^ k)
      (Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℂ) * Complex.I)
  have hre := Complex.hasSum_re hC
  have him := Complex.hasSum_im hC
  rw [Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.exp_ofReal_mul_I_im] at him
  ext i
  have hSi : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹) • X ^ k) i (Fin.last n))
      ((NormedSpace.exp X) i (Fin.last n)) := Pi.hasSum.1 (Pi.hasSum.1 hS i) (Fin.last n)
  have hT : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹) • X ^ k) i (Fin.last n))
      (Real.cos t * (if i = Fin.last n then 1 else 0) + Real.sin t * b i) := by
    have h2 := (hre.mul_right (if i = Fin.last n then (1 : ℝ) else 0)).add (him.mul_right (b i))
    refine h2.congr_fun ?_
    intro k
    have h := congrFun (hpow k) i
    simp only [hE, Matrix.mulVec_single_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.smul_re, Complex.smul_im]
    have h' : (X ^ k) i (Fin.last n) = ((↑t * Complex.I) ^ k).re * (if i = Fin.last n then 1 else 0)
        + ((↑t * Complex.I) ^ k).im * b i := by
      rw [← h]; simp [Matrix.col_apply]
    rw [h']; ring
  have : (NormedSpace.exp X *ᵥ E) i = (NormedSpace.exp X) i (Fin.last n) := by
    simp [hE]
  rw [this]
  exact hSi.unique hT

theorem OMA_expmul (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 ∧ NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  constructor
  · rw [← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute (-X) X (Commute.refl X).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]

theorem OMA_skew (N : ℕ) (X : Matrix (Fin N) (Fin N) ℝ) (hX : X.transpose = -X) :
    NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin N) ℝ := by
  have h1 : NormedSpace.exp X * (NormedSpace.exp X).transpose = 1 := by
    rw [← Matrix.exp_transpose, hX]; exact (OMA_expmul N X).1
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨by simpa [Matrix.star_eq_conjTranspose] using h1, ?_⟩
  have h2 : NormedSpace.exp X = NormedSpace.exp ((1 / 2 : ℝ) • X) * NormedSpace.exp ((1 / 2 : ℝ) • X) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
  have h3 : (NormedSpace.exp X).det * (NormedSpace.exp X).det = 1 := by
    have := congrArg Matrix.det h1
    simpa [Matrix.det_mul, Matrix.det_transpose] using this
  have h4 : (NormedSpace.exp X).det =
      (NormedSpace.exp ((1 / 2 : ℝ) • X)).det * (NormedSpace.exp ((1 / 2 : ℝ) • X)).det := by
    conv_lhs => rw [h2]
    rw [Matrix.det_mul]
  nlinarith [mul_self_nonneg (NormedSpace.exp ((1 / 2 : ℝ) • X)).det]

theorem OMA.solution : type_of% @OMA.S_mo_122594.main := by
  intro n k
  constructor
  swap
  · rintro ⟨h, hh, m, hm, rfl⟩
    refine mul_mem ?_ hm.1
    refine (Submonoid.closure_le.2 ?_) hh
    rintro _ ⟨X, hX, rfl⟩
    exact OMA_skew _ X hX.1
  intro hk
  have hk' := hk
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hk'
  obtain ⟨hko, hkd⟩ := hk'
  have hsum : ∑ i, k i (Fin.last n) * k i (Fin.last n) = 1 := by
    have := congrFun (congrFun hko (Fin.last n)) (Fin.last n)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose] using this
  -- if the last column of `k` is `± e`, the other entries vanish
  have hoff : k (Fin.last n) (Fin.last n) * k (Fin.last n) (Fin.last n) = 1 →
      ∀ i, i ≠ Fin.last n → k i (Fin.last n) = 0 := by
    intro hc i hi
    have h1 := Finset.add_sum_erase Finset.univ (fun i => k i (Fin.last n) * k i (Fin.last n))
      (Finset.mem_univ (Fin.last n))
    have h2 : ∑ i ∈ Finset.univ.erase (Fin.last n), k i (Fin.last n) * k i (Fin.last n) = 0 := by
      linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)).1 h2 i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    exact mul_self_eq_zero.1 h3
  -- the rotation step
  have key : ∀ (b : Fin (n + 1) → ℝ) (t : ℝ), b (Fin.last n) = 0 → ∑ i, b i * b i = 1 →
      (∀ i, Real.cos t * (if i = Fin.last n then 1 else 0) + Real.sin t * b i = k i (Fin.last n)) →
      ∃ h ∈ OMA.S_mo_122594.H n, ∃ m ∈ OMA.S_mo_122594.M n, k = h * m := by
    intro b t hb0 hb1 hw
    have hrot := OMA_rot n b t hb0 hb1
    set X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j : Fin (n+1) =>
        t * (b i * (if j = Fin.last n then 1 else 0) - (if i = Fin.last n then 1 else 0) * b j)
      with hXdef
    have hXT : X.transpose = -X := by
      ext i j
      simp only [hXdef, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
      ring
    have hXh : X ∈ OMA.S_mo_122594.hSet n := by
      refine ⟨hXT, ?_⟩
      intro i j hi hj
      simp [hXdef, hi, hj]
    have hE := OMA_expmul (n + 1) X
    have hkE : k.mulVec (Pi.single (Fin.last n) 1) = (NormedSpace.exp X).mulVec (Pi.single (Fin.last n) 1) := by
      rw [hrot]
      ext i
      rw [hw i]
      simp
    refine ⟨NormedSpace.exp X, Submonoid.subset_closure ⟨X, hXh, rfl⟩,
      NormedSpace.exp (-X) * k, ⟨?_, ?_⟩, ?_⟩
    · exact mul_mem (OMA_skew _ (-X) (by rw [Matrix.transpose_neg, hXT])) hk
    · rw [← Matrix.mulVec_mulVec, hkE, Matrix.mulVec_mulVec, hE.2, Matrix.one_mulVec]
    · rw [← mul_assoc, hE.1, one_mul]
  by_cases hc1 : k (Fin.last n) (Fin.last n) = 1
  · -- last column is `e`: take `h = 1`
    refine ⟨1, one_mem _, k, ⟨hk, ?_⟩, (one_mul k).symm⟩
    ext i
    by_cases hi : i = Fin.last n
    · subst hi; simp [hc1]
    · simp [hi, hoff (by rw [hc1]; norm_num) i hi]
  by_cases hc2 : k (Fin.last n) (Fin.last n) = -1
  · -- last column is `-e`: rotate by `π` in a plane through `e`
    cases n with
    | zero =>
      exfalso
      have : k.det = k 0 0 := Matrix.det_fin_one k
      have h0 : (Fin.last 0) = 0 := rfl
      rw [h0] at hc2
      linarith
    | succ n =>
      have h0 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
        intro h; simp [Fin.ext_iff] at h
      refine key (Pi.single 0 1) Real.pi (by simp [h0.symm]) (by simp [Pi.single_apply]) ?_
      intro i
      by_cases hi : i = Fin.last (n + 1)
      · subst hi; simp [hc2]
      · simp [hi, hoff (by rw [hc2]; norm_num) i hi]
  · -- generic case
    set c := k (Fin.last n) (Fin.last n) with hc
    have hc_sq : c * c < 1 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i => k i (Fin.last n) * k i (Fin.last n))
        (Finset.mem_univ (Fin.last n))
      have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase (Fin.last n), k i (Fin.last n) * k i (Fin.last n) :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
      have h3 : c * c ≤ 1 := by simp only [hc]; linarith
      rcases h3.lt_or_eq with h | h
      · exact h
      · exfalso
        rcases mul_self_eq_one_iff.1 h with h | h
        · exact hc1 h
        · exact hc2 h
    have hcl : -1 ≤ c := by nlinarith
    have hcu : c ≤ 1 := by nlinarith
    have hs : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have hs2 : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 :=
      Real.mul_self_sqrt (by nlinarith)
    refine key (fun i => (k i (Fin.last n) - c * (if i = Fin.last n then 1 else 0)) /
      Real.sqrt (1 - c ^ 2)) (Real.arccos c) (by simp [hc]) ?_ ?_
    · have : ∀ i, (k i (Fin.last n) - c * (if i = Fin.last n then 1 else 0)) / Real.sqrt (1 - c ^ 2) *
          ((k i (Fin.last n) - c * (if i = Fin.last n then 1 else 0)) / Real.sqrt (1 - c ^ 2)) =
          (k i (Fin.last n) * k i (Fin.last n) - 2 * c * (if i = Fin.last n then k i (Fin.last n) else 0)
            + c * c * (if i = Fin.last n then 1 else 0)) / (1 - c ^ 2) := by
        intro i
        rw [div_mul_div_comm, hs2]
        congr 1
        split_ifs <;> ring
      simp only [this, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [div_eq_one_iff_eq (by nlinarith)]
      simp only [hc]; ring
    · intro i
      rw [Real.cos_arccos hcl hcu, Real.sin_arccos]
      field_simp
      ring
