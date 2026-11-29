import OMAStatements.S_mo_248198
open Matrix

lemma core (m k : ℕ) (hk : k ≤ m) (μ : Fin m → ℝ) (hμ : Antitone μ) (h : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1) (hs : ∑ i, h i = k) :
    ∑ i, μ i * h i ≤ ∑ i : Fin m with i.val < k, μ i := by
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, (∀ i : Fin m, i.val < k → c ≤ μ i) ∧
      (∀ i : Fin m, ¬ i.val < k → μ i ≤ c) := by
    by_cases hkm : k < m
    · refine ⟨μ ⟨k, hkm⟩, fun i hi => hμ (Fin.mk_le_mk.2 hi.le), fun i hi => hμ ?_⟩
      exact Fin.mk_le_mk.2 (not_lt.1 hi)
    · have hkm' : m ≤ k := not_lt.1 hkm
      by_cases hm : 0 < m
      · refine ⟨μ ⟨m - 1, by omega⟩, fun i hi => hμ (Fin.mk_le_mk.2 (by have := i.2; omega)), fun i hi => ?_⟩
        exact absurd (lt_of_lt_of_le i.2 hkm') hi
      · exact ⟨0, fun i _ => absurd i.2 (by omega), fun i _ => absurd i.2 (by omega)⟩
  have hcard : (∑ i : Fin m with i.val < k, (1:ℝ)) = k := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter fun i : Fin m => i.val < k).card = k := by
      have := Fin.card_filter_val_lt (n := m) (m := k)
      simpa [min_eq_right hk] using this
    exact_mod_cast this
  have key : ∀ i : Fin m, μ i * h i - (if i.val < k then μ i else 0) ≤ c * (h i - (if i.val < k then 1 else 0)) := by
    intro i
    by_cases hi : i.val < k
    · simp only [hi, if_true]
      nlinarith [hc1 i hi, h1 i]
    · simp only [hi, if_false]
      nlinarith [hc2 i hi, h0 i]
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs] at this
  rw [← Finset.sum_filter] at this
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero] at this
  have h2 : (∑ i : Fin m with i.val < k, (1:ℝ)) = k := hcard
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, h2] at this
  linarith

lemma spec (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := hA.spectral_theorem
    conv_lhs => rw [this]
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]

lemma trace_eq (n k : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    (Vᵀ * (U * Matrix.diagonal lam * Uᵀ) * V).trace
      = ∑ p, lam p * ∑ j, (Uᵀ * V) p j ^ 2 := by
  have : Vᵀ * (U * Matrix.diagonal lam * Uᵀ) * V = (Uᵀ * V)ᵀ * Matrix.diagonal lam * (Uᵀ * V) := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [this, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.sum_ite_eq, pow_two]
  ring

lemma frame_bounds (n k : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1)
    (V : Matrix (Fin n) (Fin k) ℝ) (hV : Vᵀ * V = 1) :
    (∀ p, 0 ≤ ∑ j, (Uᵀ * V) p j ^ 2) ∧ (∀ p, ∑ j, (Uᵀ * V) p j ^ 2 ≤ 1) ∧
      ∑ p, ∑ j, (Uᵀ * V) p j ^ 2 = k := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  set W := Uᵀ * V with hW
  have hWW : Wᵀ * W = 1 := by
    rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Vᵀ * U * (Uᵀ * V) = Vᵀ * (U * Uᵀ) * V := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hU', Matrix.mul_one, hV]
  have hdiag : ∀ p, (W * Wᵀ) p p = ∑ j, W p j ^ 2 := by
    intro p; simp [Matrix.mul_apply, pow_two]
  refine ⟨fun p => Finset.sum_nonneg fun j _ => sq_nonneg _, ?_, ?_⟩
  · intro p
    have hP : (W * Wᵀ) * (W * Wᵀ) = W * Wᵀ := by
      calc (W * Wᵀ) * (W * Wᵀ) = W * (Wᵀ * W) * Wᵀ := by simp [Matrix.mul_assoc]
        _ = W * Wᵀ := by rw [hWW]; simp
    have h1 : (W * Wᵀ) p p = ∑ q, (W * Wᵀ) p q ^ 2 := by
      conv_lhs => rw [← hP]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      have : (W * Wᵀ) q p = (W * Wᵀ) p q := by
        simp [Matrix.mul_apply, mul_comm]
      rw [this, pow_two]
    have h2 : (W * Wᵀ) p p ^ 2 ≤ ∑ q, (W * Wᵀ) p q ^ 2 :=
      Finset.single_le_sum (f := fun q => (W * Wᵀ) p q ^ 2) (fun q _ => sq_nonneg _) (Finset.mem_univ p)
    have h3 : 0 ≤ (W * Wᵀ) p p := by rw [hdiag]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [← hdiag]
    nlinarith
  · rw [Finset.sum_comm]
    have : ∀ j, ∑ p, W p j ^ 2 = 1 := by
      intro j
      have := congrFun (congrFun hWW j) j
      simpa [Matrix.mul_apply, pow_two] using this
    simp [this]

theorem OMA.solution : type_of% @OMA.S_mo_248198.main := by
  intro n k hk A hA
  obtain ⟨U, hU, hAU⟩ := spec n A hA
  have hkm : k ≤ Fintype.card (Fin n) := by simpa using hk
  set e : Fin n ≃ Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm with he
  have hlam : ∀ j, hA.eigenvalues j = hA.eigenvalues₀ (e j) := fun j => rfl
  have hμ := hA.eigenvalues₀_antitone
  constructor
  · -- attained
    let σ : Fin k → Fin n := fun j => e.symm (Fin.castLE hkm j)
    have hσ : Function.Injective σ := fun a b h => by
      have := e.symm.injective h
      exact Fin.castLE_injective hkm this
    refine ⟨Matrix.of fun i j => U i (σ j), ?_, ?_⟩
    · ext j j'
      have := congrFun (congrFun hU (σ j)) (σ j')
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] at this ⊢
      rw [this]
      simp [hσ.eq_iff]
    · have ht := trace_eq n k U hA.eigenvalues (Matrix.of fun i j => U i (σ j))
      rw [← hAU] at ht
      rw [ht]
      have hW : ∀ p j, (Uᵀ * (Matrix.of fun i j => U i (σ j))) p j = if p = σ j then 1 else 0 := by
        intro p j
        have := congrFun (congrFun hU p) (σ j)
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      have h1 : ∀ j : Fin k, ∑ p : Fin n, hA.eigenvalues p * (if p = σ j then (1:ℝ) else 0) ^ 2
          = hA.eigenvalues (σ j) := by
        intro j; simp
      have h2 : ∀ j : Fin k, hA.eigenvalues (σ j) = hA.eigenvalues₀ (Fin.castLE hkm j) := by
        intro j; rw [hlam]; simp [σ]
      have hR : ∑ p, hA.eigenvalues p * ∑ j, (Uᵀ * (Matrix.of fun i j => U i (σ j))) p j ^ 2
          = ∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE hkm j) := by
        simp only [hW]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [h1, h2]
      rw [hR]
      refine Finset.sum_bij (fun i hi => (⟨i.val, by simpa using hi⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro a _ b _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        exact ⟨Fin.castLE hkm j, by simp, Fin.ext rfl⟩
      · intro i hi
        congr 1
  · rintro t ⟨V, hV, rfl⟩
    have ht := trace_eq n k U hA.eigenvalues V
    rw [← hAU] at ht
    rw [ht]
    obtain ⟨b0, b1, bs⟩ := frame_bounds n k U hU V hV
    set h : Fin n → ℝ := fun p => ∑ j, (Uᵀ * V) p j ^ 2 with hh
    have := core (Fintype.card (Fin n)) k hkm hA.eigenvalues₀ hμ (fun i => h (e.symm i))
      (fun i => b0 _) (fun i => b1 _) (by rw [Equiv.sum_comp e.symm h]; exact bs)
    calc ∑ p, hA.eigenvalues p * ∑ j, (Uᵀ * V) p j ^ 2
        = ∑ i, hA.eigenvalues₀ i * h (e.symm i) := by
          refine Fintype.sum_equiv e _ _ (fun p => ?_)
          simp [hlam, hh]
      _ ≤ _ := this
