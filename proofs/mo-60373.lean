import OMAStatements.S_mo_60373

open OMA.S_mo_60373 MvPolynomial Topology

lemma mo60373_pd_inl {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ)
    (j : Fin n) :
    pderiv (Sum.inl j) (ftilde f p) =
      ∑ i, rename Sum.inl (pderiv j (f i)) * X (Sum.inr i) := by
  have hp : pderiv (Sum.inl j) (rename Sum.inr p : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    have := MvPolynomial.vars_rename (Sum.inr : Fin n → Fin n ⊕ Fin n) p h
    simp at this
  simp [ftilde, map_sum, pderiv_rename Sum.inl_injective, hp]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma mo60373_pd_inr {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ)
    (k : Fin n) :
    pderiv (Sum.inr k) (ftilde f p) = rename Sum.inl (f k) + rename Sum.inr (pderiv k p) := by
  have hq : ∀ i, pderiv (Sum.inr k) (rename Sum.inl (f i) : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 := by
    intro i
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    have := MvPolynomial.vars_rename (Sum.inl : Fin n → Fin n ⊕ Fin n) (f i) h
    simp at this
  simp [ftilde, map_sum, pderiv_rename Sum.inr_injective, hq, Pi.single_apply]

lemma mo60373_crit {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ)
    (z : Fin n ⊕ Fin n → ℂ) (hz : z ∈ critSet f p) :
    (∀ j, ∑ i, eval (z ∘ Sum.inl) (pderiv j (f i)) * z (Sum.inr i) = 0) ∧
    (∀ k, eval (z ∘ Sum.inl) (f k) + eval (z ∘ Sum.inr) (pderiv k p) = 0) := by
  constructor
  · intro j
    have := hz (Sum.inl j)
    simpa [mo60373_pd_inl, eval_rename] using this
  · intro k
    have := hz (Sum.inr k)
    simpa [mo60373_pd_inr, eval_rename] using this

lemma mo60373_hasFDerivAt {σ : Type*} [Fintype σ] [DecidableEq σ] (q : MvPolynomial σ ℂ)
    (x : σ → ℂ) :
    HasFDerivAt (fun y : σ → ℂ => eval y q)
      (∑ j, (eval x (pderiv j q)) • (ContinuousLinearMap.proj j : (σ → ℂ) →L[ℂ] ℂ)) x := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have h0 := hasFDerivAt_const (𝕜 := ℂ) a x
    have e : (fun y : σ → ℂ => eval y (C a)) = fun _ => a := by funext y; simp
    rw [e]
    refine h0.congr_fderiv ?_
    ext v
    simp
  | add p q hp hq =>
    have h := hp.fun_add hq
    have e : (fun y : σ → ℂ => eval y (p + q)) = fun y => eval y p + eval y q := by
      funext y; simp
    rw [e]
    refine h.congr_fderiv ?_
    ext v
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h := hp.mul (hasFDerivAt_apply i x)
    have e : (fun y : σ → ℂ => eval y (p * X i)) = (fun y => eval y p) * fun f => f i := by
      funext y; simp
    rw [e]
    refine h.congr_fderiv ?_
    ext v
    simp [Pi.single_apply, apply_ite (eval x), mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm, mul_left_comm]

noncomputable def mo60373_M {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => eval x (pderiv j (f i))

noncomputable def mo60373_L {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (mo60373_M f x))

lemma mo60373_L_apply {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x v : Fin n → ℂ) :
    mo60373_L f x v = (mo60373_M f x).mulVec v := by
  simp [mo60373_L]

lemma mo60373_Phi {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    HasFDerivAt (fun x : Fin n → ℂ => fun i => eval x (f i)) (mo60373_L f x) x := by
  rw [hasFDerivAt_pi']
  intro i
  refine (mo60373_hasFDerivAt (f i) x).congr_fderiv ?_
  ext v
  simp [mo60373_L_apply, mo60373_M, Matrix.mulVec, dotProduct, mul_comm]

lemma mo60373_sard {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) :
    ∃ c : Fin n → ℂ, ∀ x : Fin n → ℂ, (mo60373_M f x).det = 0 →
      (fun i => eval x (f i)) ≠ c := by
  have hvol : MeasureTheory.volume
      ((fun x : Fin n → ℂ => fun i => eval x (f i)) '' {x | (mo60373_M f x).det = 0}) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (μ := (MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℂ))) (f' := fun x => (mo60373_L f x).restrictScalars ℝ) ?_ ?_
    · intro x _
      exact ((mo60373_Phi f x).restrictScalars ℝ).hasFDerivWithinAt
    · intro x hx
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hx
      show LinearMap.det _ = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
      intro hk
      have : v ∈ LinearMap.ker (((mo60373_L f x).restrictScalars ℝ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
          (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) := by
        simp [LinearMap.mem_ker, mo60373_L_apply, hv]
      rw [hk] at this
      exact hv0 (by simpa using this)
  by_contra hcon
  push Not at hcon
  have huniv : ((fun x : Fin n → ℂ => fun i => eval x (f i)) '' {x | (mo60373_M f x).det = 0}) =
      Set.univ := by
    refine Set.eq_univ_of_forall (fun c => ?_)
    obtain ⟨x, hx, hxc⟩ := hcon c
    exact ⟨x, hx, hxc⟩
  rw [huniv] at hvol
  simp at hvol
  exact absurd hvol (NeZero.ne _)

lemma mo60373_struct {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ)
    (hc : ∀ x : Fin n → ℂ, (mo60373_M f x).det = 0 → (fun i => eval x (f i)) ≠ c)
    (z : Fin n ⊕ Fin n → ℂ)
    (hz : z ∈ critSet f (∑ i, C (-(c i)) * X i)) :
    z ∘ Sum.inr = 0 ∧ (fun i => eval (z ∘ Sum.inl) (f i)) = c := by
  obtain ⟨hA, hB⟩ := mo60373_crit f _ z hz
  have hp : ∀ k, eval (z ∘ Sum.inr) (pderiv k (∑ i, C (-(c i)) * X i : MvPolynomial (Fin n) ℂ)) =
      -(c k) := by
    intro k
    simp [map_sum, Pi.single_apply]
  have hΦ : (fun i => eval (z ∘ Sum.inl) (f i)) = c := by
    funext k
    have := hB k
    rw [hp k] at this
    linear_combination this
  refine ⟨?_, hΦ⟩
  by_contra hy
  have hdet : (mo60373_M f (z ∘ Sum.inl)).det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨z ∘ Sum.inr, hy, ?_⟩
    funext j
    have := hA j
    simpa [Matrix.vecMul, dotProduct, mo60373_M, mul_comm] using this
  exact hc _ hdet hΦ

theorem OMA.solution : type_of% @OMA.S_mo_60373.main := by
  intro n f _ _
  obtain ⟨c, hc⟩ := mo60373_sard f
  refine ⟨∑ i, C (-(c i)) * X i, by simp, ?_⟩
  intro z hz
  obtain ⟨hy, hΦ⟩ := mo60373_struct f c hc z hz
  set x : Fin n → ℂ := z ∘ Sum.inl with hx
  have hdet : (mo60373_M f x).det ≠ 0 := by
    intro h0
    exact hc x h0 hΦ
  have hinj : Function.Injective (mo60373_L f x) := by
    intro v w hvw
    rw [mo60373_L_apply, mo60373_L_apply] at hvw
    by_contra hne
    have h1 : (mo60373_M f x).mulVec (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v - w, sub_ne_zero.2 hne, h1⟩)
  obtain ⟨K, _, hK⟩ := (LinearMap.injective_iff_antilipschitz (mo60373_L f x).toLinearMap).1 hinj
  have hev := (mo60373_Phi f x).eventually_ne (c := fun i => eval x (f i)) ⟨K, hK⟩
  have hV : ∀ᶠ x' in 𝓝 x, x' ≠ x → (fun i => eval x' (f i)) ≠ (fun i => eval x (f i)) := by
    exact eventually_nhdsWithin_iff.1 hev
  have hT : Filter.Tendsto (fun w : Fin n ⊕ Fin n → ℂ => w ∘ Sum.inl) (𝓝 z) (𝓝 x) :=
    (continuous_pi (fun j => continuous_apply (Sum.inl j))).tendsto z
  refine ⟨_, hT.eventually hV, ?_⟩
  intro w hw hwc
  obtain ⟨hwy, hwΦ⟩ := mo60373_struct f c hc w hwc
  have hwx : w ∘ Sum.inl = x := by
    by_contra hne
    exact hw hne (by rw [hwΦ, ← hΦ])
  funext k
  rcases k with k | k
  · exact congrFun hwx k
  · exact (congrFun hwy k).trans (congrFun hy k).symm
