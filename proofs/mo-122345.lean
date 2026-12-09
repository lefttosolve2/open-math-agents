import OMAStatements.S_mo_122345
import Mathlib

/-!
Every square matrix over a field is similar to its transpose (MathOverflow 122345).

Proof: make `F^n` an `F[X]`-module via `A`. By the structure theorem for finitely generated torsion
modules over a PID it is a direct sum of cyclic modules `F[X] ⧸ (f)`. Each carries the nondegenerate
symmetric form `(a, b) ↦ φ (a * b)`, with `φ` the coefficient of `X^(deg f - 1)` of the remainder mod `f`,
for which multiplication by `X` is self-adjoint. The orthogonal sum transports to a nondegenerate form `B`
on `F^n` with `B (A x) y = B x (A y)`. Its Gram matrix `S` is invertible and `Aᵀ S = S A`.
-/

open Polynomial

namespace OMA.Proof_mo_122345

/-- `T` is self-adjoint for some left-separating bilinear form. -/
def HasForm {F V : Type*} [Field F] [AddCommMonoid V] [Module F V] (T : V →ₗ[F] V) : Prop :=
  ∃ B : V →ₗ[F] V →ₗ[F] F, (∀ x y, B (T x) y = B x (T y)) ∧ B.SeparatingLeft

theorem hasForm_of_equiv {F V W : Type*} [Field F] [AddCommMonoid V] [Module F V]
    [AddCommMonoid W] [Module F W] (T : V →ₗ[F] V) (T' : W →ₗ[F] W) (e : V ≃ₗ[F] W)
    (he : ∀ v, e (T v) = T' (e v)) (h : HasForm T') : HasForm T := by
  obtain ⟨B, hB, hS⟩ := h
  refine ⟨B.compl₁₂ (e : V →ₗ[F] W) (e : V →ₗ[F] W), ?_, ?_⟩
  · intro x y
    simp [he, hB]
  · intro x hx
    have : e x = 0 := hS _ (fun w => by simpa using hx (e.symm w))
    simpa using this

/-- The quotient `F[X] ⧸ (f)` carries a functional whose associated trace form is nondegenerate. -/
theorem frob {F : Type*} [Field F] (f : F[X]) (hf : f ≠ 0) :
    ∃ φ : (F[X] ⧸ (F[X] ∙ f)) →ₗ[F] F,
      ∀ x : F[X] ⧸ (F[X] ∙ f), (∀ z, φ (x * z) = 0) → x = 0 := by
  set g := f * C (f.leadingCoeff)⁻¹ with hg
  have hgm : g.Monic := monic_mul_leadingCoeff_inv hf
  have hgf : g ∣ f := ⟨C f.leadingCoeff, by
    rw [hg, mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf), C_1, mul_one]⟩
  have hfg : f ∣ g := dvd_mul_right f _
  have hmem : ∀ q : F[X], q ∈ (F[X] ∙ f) ↔ g ∣ q := by
    intro q
    rw [show (F[X] ∙ f) = Ideal.span {f} from rfl, Ideal.mem_span_singleton]
    exact ⟨fun h => hgf.trans h, fun h => hfg.trans h⟩
  set d := g.natDegree
  let ψ : F[X] →ₗ[F] F := (lcoeff F (d - 1)).comp (modByMonicHom g)
  have hψ : ∀ q, ψ q = (q %ₘ g).coeff (d - 1) := fun q => rfl
  set I : Submodule F[X] F[X] := F[X] ∙ f
  have hle : I.restrictScalars F ≤ LinearMap.ker ψ := by
    intro q hq
    rw [LinearMap.mem_ker, hψ, (modByMonic_eq_zero_iff_dvd hgm).2 ((hmem q).1 hq), coeff_zero]
  let φ : (F[X] ⧸ I) →ₗ[F] F :=
    ((I.restrictScalars F).liftQ ψ hle).comp
      (Submodule.Quotient.restrictScalarsEquiv F I).symm.toLinearMap
  have hφ : ∀ q : F[X], φ (Ideal.Quotient.mk I q) = ψ q := by
    intro q
    show (I.restrictScalars F).liftQ ψ hle
      ((Submodule.Quotient.restrictScalarsEquiv F I).symm (Submodule.Quotient.mk q)) = ψ q
    rw [Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
  refine ⟨φ, ?_⟩
  intro x hx
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hq : ∀ r : F[X], ψ (q * r) = 0 := by
    intro r
    rw [← hφ, map_mul]
    exact hx _
  rw [Ideal.Quotient.eq_zero_iff_mem, hmem]
  by_contra hnd
  set s := q %ₘ g with hs
  have hs0 : s ≠ 0 := fun h0 => hnd ((modByMonic_eq_zero_iff_dvd hgm).1 h0)
  have hsd : s.natDegree < d :=
    natDegree_lt_natDegree hs0 (degree_modByMonic_lt q hgm)
  set k := d - 1 - s.natDegree
  have hk : d - 1 = s.natDegree + k := by omega
  have h1 : (q * X ^ k) %ₘ g = (s * X ^ k) %ₘ g := by
    apply modByMonic_eq_of_dvd_sub hgm
    refine ⟨(q /ₘ g) * X ^ k, ?_⟩
    have := modByMonic_add_div q g
    rw [← sub_mul]
    rw [show q - s = g * (q /ₘ g) by rw [hs]; linear_combination -this]
    ring
  have h2 : (s * X ^ k) %ₘ g = s * X ^ k := by
    rw [modByMonic_eq_self_iff hgm]
    apply degree_lt_degree
    rw [natDegree_mul_X_pow _ hs0]
    omega
  have := hq (X ^ k)
  rw [hψ, h1, h2, hk, coeff_mul_X_pow] at this
  exact hs0 (leadingCoeff_eq_zero.mp this)

theorem hasForm_directSum {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → F[X]) (hf : ∀ i, f i ≠ 0) :
    HasForm ((LinearMap.lsmul F[X] (DirectSum ι (fun i => F[X] ⧸ (F[X] ∙ f i))) X).restrictScalars F) := by
  choose φ hφ using fun i => frob (f i) (hf i)
  let Bi : ∀ i, (F[X] ⧸ (F[X] ∙ f i)) →ₗ[F] (F[X] ⧸ (F[X] ∙ f i)) →ₗ[F] F :=
    fun i => (LinearMap.mul F _).compr₂ (φ i)
  let B : (DirectSum ι (fun i => F[X] ⧸ (F[X] ∙ f i))) →ₗ[F] (DirectSum ι (fun i => F[X] ⧸ (F[X] ∙ f i))) →ₗ[F] F :=
    ∑ i, (Bi i).compl₁₂ (DirectSum.component F ι _ i) (DirectSum.component F ι _ i)
  have hB : ∀ x y, B x y = ∑ i, φ i (x i * y i) := by
    intro x y
    simp [B, Bi, LinearMap.sum_apply]
    rfl
  refine ⟨B, ?_, ?_⟩
  · intro x y
    rw [hB, hB]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, DirectSum.smul_apply]
    rw [smul_mul_assoc, mul_smul_comm]
  · intro x hx
    ext j
    apply hφ j (x j)
    intro z
    have := hx (DirectSum.lof F ι _ j z)
    rw [hB, Finset.sum_eq_single j] at this
    · simpa using this
    · intro i _ hij
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hij]
    · simp

theorem hasForm_all {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V) : HasForm T := by
  classical
  have htors : Module.IsTorsion F[X] (Module.AEval' T) := by
    intro x
    refine ⟨⟨T.charpoly, mem_nonZeroDivisors_of_ne_zero T.charpoly_monic.ne_zero⟩, ?_⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of T).surjective x
    show T.charpoly • Module.AEval'.of T v = 0
    rw [← Module.AEval.of_aeval_smul, LinearMap.aeval_self_charpoly]
    simp
  obtain ⟨ι, _, p, hp, e, ⟨Φ⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  refine hasForm_of_equiv T _ ((Module.AEval'.of T).trans (Φ.restrictScalars F)) ?_
    (hasForm_directSum (fun i => p i ^ e i) (fun i => pow_ne_zero _ (hp i).ne_zero))
  intro v
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
  rw [← Module.AEval'.X_smul_of, map_smul]

theorem main_proof : ∀ (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ A = P * A.transpose * P⁻¹ := by
  intro F _ n A
  obtain ⟨B, hB, hS⟩ := hasForm_all (Matrix.toLin' A)
  set S := LinearMap.toMatrix₂' F B with hSdef
  have h1 : B.comp (Matrix.toLin' A) = B.compl₂ (Matrix.toLin' A) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]
    exact hB x y
  have h2 : A.transpose * S = S * A := by
    have := congrArg (LinearMap.toMatrix₂' F) h1
    rwa [LinearMap.toMatrix₂'_comp, LinearMap.toMatrix₂'_compl₂, LinearMap.toMatrix'_toLin']
      at this
  have hdet : S.det ≠ 0 := by
    rw [← Matrix.separatingLeft_iff_det_ne_zero, hSdef, LinearMap.separatingLeft_toMatrix₂'_iff]
    exact hS
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨S⁻¹, (Matrix.isUnit_nonsing_inv_iff).2 ((Matrix.isUnit_iff_isUnit_det S).2 hu), ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv S hu, Matrix.mul_assoc, h2, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul S hu, Matrix.one_mul]

end OMA.Proof_mo_122345

theorem OMA.solution : type_of% @OMA.S_mo_122345.main := by
  intro F _ n A
  exact OMA.Proof_mo_122345.main_proof F n A
