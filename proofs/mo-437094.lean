import OMAStatements.S_mo_437094
import Mathlib

private abbrev G := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
private abbrev N := Fin 2
private abbrev P (K : Type) [CommRing K] := MvPolynomial (G × N × N) K

private noncomputable def ev {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (s : G →* Matrix.GeneralLinearGroup N A) : P K →ₐ[K] A :=
  MvPolynomial.aeval (fun t => (s t.1 : Matrix N N A) t.2.1 t.2.2)

private noncomputable def J (K : Type) [CommRing K] : Ideal (P K) :=
  ⨅ (A : Type) (_ : CommRing A) (_ : Algebra K A) (s : G →* Matrix.GeneralLinearGroup N A), RingHom.ker (ev (K := K) s).toRingHom

private noncomputable def Xmat (K : Type) [CommRing K] (g : G) : Matrix N N (P K) :=
  fun i j => MvPolynomial.X (g,i,j)

private theorem evalMat {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (s : G →* Matrix.GeneralLinearGroup N A) (g : G) :
    (ev (K := K) s).toRingHom.mapMatrix (Xmat K g) = (s g : Matrix N N A) := by
  ext i j
  change (MvPolynomial.aeval _) (MvPolynomial.X _) = _
  rw [MvPolynomial.aeval_X]

private theorem descend {K : Type} [CommRing K] (x y : Matrix N N (P K))
    (h : ∀ (A : Type) [CommRing A] [Algebra K A] (s : G →* Matrix.GeneralLinearGroup N A),
      (ev s).toRingHom.mapMatrix x = (ev s).toRingHom.mapMatrix y) :
    (Ideal.Quotient.mk (J K)).mapMatrix x = (Ideal.Quotient.mk (J K)).mapMatrix y := by
  ext i j
  apply Ideal.Quotient.eq.mpr
  simp only [J, Submodule.mem_iInf, RingHom.mem_ker, map_sub, sub_eq_zero]
  intro A ia ka s
  exact congrArg (fun m : Matrix N N A => m i j) (h A s)

private noncomputable def universal (K : Type) [CommRing K] : G →* Matrix N N (P K ⧸ J K) where
  toFun g := (Ideal.Quotient.mk (J K)).mapMatrix (Xmat K g)
  map_one' := by
    rw [← map_one ((Ideal.Quotient.mk (J K)).mapMatrix (m := N))]
    apply descend
    intro A ia ka s
    rw [evalMat, s.map_one, map_one]
    rfl
  map_mul' g l := by
    rw [← map_mul]
    apply descend
    intro A ia ka s
    rw [evalMat, map_mul ((ev (K := K) s).toRingHom.mapMatrix), evalMat, evalMat, s.map_mul]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_437094.main := by
  intro p hp
  let K := ℚ_[p]
  refine ⟨P K ⧸ J K, inferInstance, inferInstance, (universal K).toHomUnits, ?_⟩
  intro A ia ka s
  have hker : J K ≤ RingHom.ker (ev s : P K →ₐ[K] A).toRingHom := by
    unfold J
    exact iInf_le_of_le A (iInf_le_of_le ia (iInf_le_of_le ka (iInf_le _ s)))
  let f := Ideal.Quotient.liftₐ (J K) (ev s) (fun x hx => hker hx)
  have hf (g : G) (i j : N) : f (Ideal.Quotient.mk (J K) (MvPolynomial.X (g,i,j))) = (s g : Matrix N N A) i j := by
    change (MvPolynomial.aeval _) (MvPolynomial.X _) = _
    rw [MvPolynomial.aeval_X]
  refine ⟨f, hf, ?_⟩
  intro f' h'
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  rintro ⟨g,i,j⟩
  exact (h' g i j).trans (hf g i j).symm
