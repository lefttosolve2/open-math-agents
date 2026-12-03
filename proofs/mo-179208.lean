import OMAStatements.S_mo_179208
import Mathlib

namespace OMA.S_mo_179208

open MvPolynomial TrivSqZeroExt

variable {k : Type*} [Field k]

/-- First-order jet of a polynomial at the point `a`. -/
noncomputable def jet (n : ℕ) (a : Fin n → k) :
    MvPolynomial (Fin n) k →ₐ[k] TrivSqZeroExt k (Fin n → k) :=
  aeval (fun i => inl (a i) + inr (Pi.single i 1))

/-- The linear form with coefficient vector `c`. -/
noncomputable def linForm (n : ℕ) : (Fin n → k) →ₗ[k] MvPolynomial (Fin n) k :=
  ∑ j, (LinearMap.proj j : (Fin n → k) →ₗ[k] k).smulRight (X j)

theorem linForm_apply (n : ℕ) (c : Fin n → k) :
    linForm n c = ∑ j, c j • (X j : MvPolynomial (Fin n) k) := by
  simp [linForm]

theorem linForm_single (n : ℕ) (j : Fin n) :
    linForm n (Pi.single j (1 : k)) = (X j : MvPolynomial (Fin n) k) := by
  rw [linForm_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem snd_jet_linForm (n : ℕ) (a c : Fin n → k) :
    (jet n a (linForm n c)).snd = c := by
  rw [linForm_apply]
  funext i
  rw [map_sum, TrivSqZeroExt.snd_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [jet]
  · intro b _ hb
    simp [jet, hb]
  · simp

/-- Chain rule for first-order jets. -/
theorem chain {n m : ℕ} (ψ : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) k)
    (a : Fin n → k) (c : Fin m → k) (T : (Fin m → k) →ₗ[k] (Fin n → k))
    (h1 : ∀ j, (jet n a (ψ (X j))).fst = c j)
    (h2 : ∀ j, T (Pi.single j 1) = (jet n a (ψ (X j))).snd)
    (q : MvPolynomial (Fin m) k) :
    jet n a (ψ q) = TrivSqZeroExt.map T (jet m c q) := by
  have h : (jet n a).comp ψ = (TrivSqZeroExt.map T).comp (jet m c) := by
    apply MvPolynomial.algHom_ext
    intro j
    apply TrivSqZeroExt.ext
    · have := h1 j
      simpa [jet] using this
    · have := h2 j
      simp [jet] at this ⊢
      exact this.symm
  exact DFunLike.congr_fun h q

theorem snd_chain {n m : ℕ} (ψ : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) k)
    (a : Fin n → k) (c : Fin m → k) (T : (Fin m → k) →ₗ[k] (Fin n → k))
    (h1 : ∀ j, (jet n a (ψ (X j))).fst = c j)
    (h2 : ∀ j, T (Pi.single j 1) = (jet n a (ψ (X j))).snd)
    (q : MvPolynomial (Fin m) k) :
    (jet n a (ψ q)).snd = T (jet m c q).snd := by
  rw [chain ψ a c T h1 h2 q, TrivSqZeroExt.snd_map]

theorem linAct_linForm {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (c : Fin n → k) :
    linAct A (linForm n c) = linForm n (A.transpose.mulVec c) := by
  rw [linForm_apply, linForm_apply]
  simp only [linAct, map_sum, map_smul, aeval_X, Finset.smul_sum, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [MvPolynomial.C_mul', smul_smul, mul_comm]

theorem snd_jet_linAct {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (q : MvPolynomial (Fin n) k) :
    (jet n 0 (linAct A q)).snd = A.transpose.mulVec (jet n 0 q).snd := by
  have := snd_chain (linAct A) (0 : Fin n → k) 0 (Matrix.toLin' A.transpose) ?_ ?_ q
  · simpa using this
  · intro j
    simp [linAct, jet, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_sum]
  · intro j
    funext i
    simp only [linAct, jet, aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
      TrivSqZeroExt.algebraMap_eq_inl, Pi.zero_apply, TrivSqZeroExt.inl_zero, zero_add,
      TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_inr,
      Finset.sum_apply, Pi.smul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    simp [Pi.single_apply]

end OMA.S_mo_179208

open MvPolynomial TrivSqZeroExt OMA.S_mo_179208 in
theorem OMA.solution : type_of% @OMA.S_mo_179208.main := by
  intro k _ G _ n m ρ ρ' φ hφ
  -- the image of the origin
  let c : Fin m → k := fun j => (jet n 0 (φ (X j))).fst
  -- transposed differentials
  let E : (Fin m → k) →ₗ[k] (Fin n → k) :=
    (TrivSqZeroExt.sndHom k (Fin n → k)) ∘ₗ (jet n 0).toLinearMap ∘ₗ φ.toLinearMap ∘ₗ linForm m
  let E' : (Fin n → k) →ₗ[k] (Fin m → k) :=
    (TrivSqZeroExt.sndHom k (Fin m → k)) ∘ₗ (jet m c).toLinearMap ∘ₗ φ.symm.toLinearMap ∘ₗ
      linForm n
  have hE : ∀ v, E v = (jet n 0 (φ (linForm m v))).snd := fun v => rfl
  have hE' : ∀ v, E' v = (jet m c (φ.symm (linForm n v))).snd := fun v => rfl
  have ch1 : ∀ q : MvPolynomial (Fin m) k, (jet n 0 (φ q)).snd = E (jet m c q).snd := by
    intro q
    refine snd_chain (φ : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) k) 0 c E ?_ ?_ q
    · intro j
      rfl
    · intro j
      rw [hE, linForm_single]
      rfl
  have hfst : ∀ q : MvPolynomial (Fin m) k, (jet m c q).fst = (jet n 0 (φ q)).fst := by
    have h : (TrivSqZeroExt.fstHom k k (Fin m → k)).comp (jet m c) =
        ((TrivSqZeroExt.fstHom k k (Fin n → k)).comp (jet n 0)).comp
          (φ : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) k) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [jet, c]
    intro q
    exact DFunLike.congr_fun h q
  have ch2 : ∀ q : MvPolynomial (Fin n) k, (jet m c (φ.symm q)).snd = E' (jet n 0 q).snd := by
    intro q
    refine snd_chain (φ.symm : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin m) k) c 0 E' ?_ ?_ q
    · intro i
      have := hfst (φ.symm (X i))
      simp only [AlgEquiv.apply_symm_apply] at this
      rw [AlgEquiv.coe_toAlgHom, this]
      simp [jet]
    · intro i
      rw [hE', linForm_single]
      rfl
  have h1 : ∀ d, E (E' d) = d := by
    intro d
    rw [hE', ← ch1, AlgEquiv.apply_symm_apply, snd_jet_linForm]
  have h2 : ∀ d, E' (E d) = d := by
    intro d
    rw [hE, ← ch2, AlgEquiv.symm_apply_apply, snd_jet_linForm]
  have h3 : ∀ g d, E ((ρ' g).transpose.mulVec d) = (ρ g).transpose.mulVec (E d) := by
    intro g d
    rw [hE, hE, ← linAct_linForm, ← hφ, snd_jet_linAct]
  refine ⟨(LinearMap.toMatrix' E).transpose, (LinearMap.toMatrix' E').transpose, ?_, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
    have : E' ∘ₗ E = LinearMap.id := LinearMap.ext h2
    rw [this, LinearMap.toMatrix'_id, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
    have : E ∘ₗ E' = LinearMap.id := LinearMap.ext h1
    rw [this, LinearMap.toMatrix'_id, Matrix.transpose_one]
  · intro g
    have h : E ∘ₗ Matrix.toLin' (ρ' g).transpose = Matrix.toLin' (ρ g).transpose ∘ₗ E :=
      LinearMap.ext (fun d => by simpa using h3 g d)
    have h' := congrArg LinearMap.toMatrix' h
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_toLin'] at h'
    have h'' := congrArg Matrix.transpose h'
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose] at h''
    exact h''.symm
