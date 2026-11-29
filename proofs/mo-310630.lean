import OMAStatements.S_mo_310630

/-!
# lifting of idempotents in group ring

Source: https://mathoverflow.net/questions/310630
Credit: @marcusbuffett

We answer both questions negatively using the dihedral group D_4 of order 8 and its quotient
Q = Multiplicative (ZMod 2). With the splitting s(0) = r^1 and s(1) = sr^0, the average
X = (1/2)(r^1 + sr^0) in C[D_4] satisfies X^2 * (1 - r^2) = 0 while X * (1 - r^2) != 0.
This directly shows Ker(X^2) != Ker(X) and, since any semisimple endomorphism satisfies
Ker(f^2) = Ker(f), that left multiplication by X is not semisimple.
-/

namespace OMA.S_mo_310630

private abbrev G4 := DihedralGroup 4
private abbrev Q2 := Multiplicative (ZMod 2)

private def pi4 : G4 →* Q2 where
  toFun
    | DihedralGroup.r _ => Multiplicative.ofAdd (0 : ZMod 2)
    | DihedralGroup.sr _ => Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    decide

private def split4 : Q2 → G4 := fun q =>
  if q = Multiplicative.ofAdd (0 : ZMod 2) then DihedralGroup.r 1 else DihedralGroup.sr 0

private lemma pi4_split4 (q : Q2) : pi4 (split4 q) = q := by
  revert q
  decide

private lemma pi4_surjective : Function.Surjective pi4 :=
  fun q => ⟨split4 q, pi4_split4 q⟩

private lemma liftAverage_split4 :
    liftAverage split4 =
      (2 : ℂ)⁻¹ • (MonoidAlgebra.of ℂ G4 (DihedralGroup.r 1) +
        MonoidAlgebra.of ℂ G4 (DihedralGroup.sr 0)) := by
  unfold liftAverage
  have hcard : Fintype.card Q2 = 2 := by decide
  have huniv : (Finset.univ : Finset Q2) =
      {Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)} := by decide
  rw [hcard, huniv, Finset.sum_pair (by decide)]
  simp [split4]

private noncomputable def testVec : MonoidAlgebra ℂ G4 :=
  MonoidAlgebra.of ℂ G4 (DihedralGroup.r 0) - MonoidAlgebra.of ℂ G4 (DihedralGroup.r 2)

private lemma mul_testVec_eq :
    liftAverage split4 * testVec =
      (2 : ℂ)⁻¹ • (MonoidAlgebra.of ℂ G4 (DihedralGroup.r 1) -
        MonoidAlgebra.of ℂ G4 (DihedralGroup.r 3) +
        MonoidAlgebra.of ℂ G4 (DihedralGroup.sr 0) -
        MonoidAlgebra.of ℂ G4 (DihedralGroup.sr 2)) := by
  rw [liftAverage_split4, testVec, smul_mul_assoc, add_mul, mul_sub, mul_sub]
  simp only [← map_mul (MonoidAlgebra.of ℂ G4)]
  have h1 : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 0 = DihedralGroup.r 1 := by decide
  have h2 : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 2 = DihedralGroup.r 3 := by decide
  have h3 : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r 0 = DihedralGroup.sr 0 := by decide
  have h4 : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r 2 = DihedralGroup.sr 2 := by decide
  rw [h1, h2, h3, h4]
  congr 1
  abel

private lemma mul_testVec_ne_zero : liftAverage split4 * testVec ≠ 0 := by
  intro h
  have hval := congrArg (fun a : MonoidAlgebra ℂ G4 => a.coeff (DihedralGroup.r 1)) h
  rw [mul_testVec_eq] at hval
  have hne : (3 : ZMod 4) ≠ 1 := by decide
  simp [MonoidAlgebra.of_apply, hne] at hval

private lemma sq_mul_testVec_eq_zero :
    (liftAverage split4 * liftAverage split4) * testVec = 0 := by
  rw [mul_assoc, mul_testVec_eq, liftAverage_split4, smul_mul_assoc, mul_smul_comm]
  suffices h :
      (MonoidAlgebra.of ℂ G4 (DihedralGroup.r 1) + MonoidAlgebra.of ℂ G4 (DihedralGroup.sr 0)) *
        (MonoidAlgebra.of ℂ G4 (DihedralGroup.r 1) -
          MonoidAlgebra.of ℂ G4 (DihedralGroup.r 3) +
          MonoidAlgebra.of ℂ G4 (DihedralGroup.sr 0) -
          MonoidAlgebra.of ℂ G4 (DihedralGroup.sr 2)) = 0 by
    rw [h, smul_zero, smul_zero]
  simp only [add_mul, mul_sub, mul_add, ← map_mul (MonoidAlgebra.of ℂ G4)]
  have h1 : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 1 = DihedralGroup.r 2 := by decide
  have h2 : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 3 = DihedralGroup.r 0 := by decide
  have h3 : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 = DihedralGroup.sr 3 := by decide
  have h4 : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 2 = DihedralGroup.sr 1 := by decide
  have h5 : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r 1 = DihedralGroup.sr 1 := by decide
  have h6 : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r 3 = DihedralGroup.sr 3 := by decide
  have h7 : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 0 = DihedralGroup.r 0 := by decide
  have h8 : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 2 = DihedralGroup.r 2 := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  abel

private lemma ker_sq_eq_ker_of_semisimple {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : Module.End R M) (hf : Module.End.IsSemisimple f) :
    LinearMap.ker (f * f) = LinearMap.ker f := by
  apply le_antisymm
  · intro v hv
    have hinv : LinearMap.ker f ∈ Module.End.invtSubmodule f := by
      rw [Module.End.mem_invtSubmodule]
      intro x hx
      simp only [Submodule.mem_comap, LinearMap.mem_ker] at hx ⊢
      rw [hx, map_zero]
    obtain ⟨U, hU_inv, hU_compl⟩ := Module.End.isSemisimple_iff.mp hf (LinearMap.ker f) hinv
    have hv_mem : v ∈ LinearMap.ker f ⊔ U := by rw [hU_compl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hv_mem
    obtain ⟨w, hw, u, hu, rfl⟩ := hv_mem
    have hfu_ker : f u ∈ LinearMap.ker f := by
      simp only [LinearMap.mem_ker, Module.End.mul_apply] at hv hw ⊢
      rw [map_add, hw, zero_add] at hv
      exact hv
    have hfu_U : f u ∈ U := by
      rw [Module.End.mem_invtSubmodule] at hU_inv
      exact hU_inv hu
    have hfu_zero : f u = 0 := by
      have : f u ∈ (LinearMap.ker f ⊓ U : Submodule R M) := ⟨hfu_ker, hfu_U⟩
      rw [hU_compl.inf_eq_bot, Submodule.mem_bot] at this
      exact this
    simp only [LinearMap.mem_ker] at hw ⊢
    rw [map_add, hw, hfu_zero, add_zero]
  · intro v hv
    simp only [LinearMap.mem_ker, Module.End.mul_apply] at hv ⊢
    rw [hv, map_zero]

end OMA.S_mo_310630

open OMA.S_mo_310630 in
theorem OMA.solution : type_of% @OMA.S_mo_310630.main := by
  have hker : LinearMap.ker (LinearMap.mulLeft ℂ (liftAverage split4 * liftAverage split4)) ≠
      LinearMap.ker (LinearMap.mulLeft ℂ (liftAverage split4)) := by
    intro h
    have hv : testVec ∈ LinearMap.ker (LinearMap.mulLeft ℂ (liftAverage split4 * liftAverage split4)) := by
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, sq_mul_testVec_eq_zero]
    rw [h, LinearMap.mem_ker, LinearMap.mulLeft_apply] at hv
    exact mul_testVec_ne_zero hv
  refine ⟨fun h => hker (h G4 Q2 pi4 pi4_surjective split4 pi4_split4), fun h => ?_⟩
  have hss := h G4 Q2 pi4 pi4_surjective split4 pi4_split4
  have hmul : LinearMap.mulLeft ℂ (liftAverage split4 * liftAverage split4) =
      LinearMap.mulLeft ℂ (liftAverage split4) * LinearMap.mulLeft ℂ (liftAverage split4) := by
    ext x
    simp [Module.End.mul_apply]
  rw [hmul] at hker
  exact hker (ker_sq_eq_ker_of_semisimple _ hss)
