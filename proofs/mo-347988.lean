import OMAStatements.S_mo_347988

namespace OMA.P_mo_347988

open OMA.S_mo_347988 NumberField MvPolynomial Algebra
open scoped TensorProduct

private theorem frameDet_zero {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} (hd : 0 < d) (b : Module.Basis (Fin d) R A) :
    MvPolynomial.eval (fun _ => (0 : R)) (frameDet b) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [frameDet, RingHom.map_det]
  have hzero : (frameMatrix b).map (MvPolynomial.eval (fun _ => 0)) = 0 := by
    ext i j
    simp [frameMatrix, Matrix.map_apply]
  rw [RingHom.mapMatrix_apply, hzero, Matrix.det_zero]

private theorem frameDet_one {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} (b : Module.Basis (Fin d) R A) :
    MvPolynomial.eval (b.repr 1) (frameDet b) = 1 := by
  classical
  rw [frameDet, RingHom.map_det]
  have hid : (frameMatrix b).map (MvPolynomial.eval (b.repr 1)) = 1 := by
    ext i j
    simp only [frameMatrix, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, eval_X, eval_C]
    have hs : (∑ k, (b.repr 1) k • (b k * b j)) = b j := by
      simp_rw [← smul_mul_assoc]
      rw [← Finset.sum_mul, b.sum_repr, one_mul]
    have hr := congrArg (fun z : A => b.repr z i) hs
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hr
    rw [hr, Module.Basis.repr_self_apply, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  rw [RingHom.mapMatrix_apply, hid, Matrix.det_one]

private theorem no_extension {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    {d : ℕ} (hd : 0 < d) (b : Module.Basis (Fin d) R A) :
    ¬ Function.Surjective
      (algebraMap (MvPolynomial (Fin d) R) (Localization.Away (frameDet b))) := by
  let D := frameDet b
  let P := MvPolynomial (Fin d) R
  let L := Localization.Away D
  have hD : D ≠ 0 := by
    intro hz
    have h := frameDet_one b
    change MvPolynomial.eval (b.repr 1) D = 1 at h
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hinj : Function.Injective (algebraMap P L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hD)
  have hu : IsUnit (algebraMap P L D) :=
    IsLocalization.map_units L ⟨D, Submonoid.mem_powers _⟩
  intro hSurj
  obtain ⟨u, hu⟩ := hu
  obtain ⟨p, hp⟩ := hSurj (↑(u⁻¹) : L)
  have hprod : D * p = 1 := by
    apply hinj
    rw [map_mul, map_one, ← hu, hp, Units.mul_inv]
  have h := congrArg (MvPolynomial.eval (fun _ => (0 : R))) hprod
  simp only [map_mul, map_one, D, frameDet_zero hd b, zero_mul] at h
  exact zero_ne_one h

theorem refute : ¬ (type_of% @OMA.S_mo_347988.main) := by
  intro h
  let K := CyclotomicField 5 ℚ
  let F := maximalRealSubfield K
  have : IsCyclotomicExtension ({5} : Set ℕ) ℚ K := by
    exact CyclotomicField.isCyclotomicExtension 5 ℚ
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {5})
    ⟨5, rfl, by norm_num⟩
  have hK : Module.finrank ℚ K = 4 := by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (n := 5) (by norm_num))]
    norm_num [Nat.totient_prime (by decide : Nat.Prime 5)]
  have hF : Module.finrank ℚ F = 2 := by
    have ht := Module.finrank_mul_finrank ℚ F K
    rw [IsQuadraticExtension.finrank_eq_two F K, hK] at ht
    omega
  let b₀ := (RingOfIntegers.basis F).baseChange ℚ
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin (Module.finrank ℚ F) :=
    Fintype.equivFinOfCardEq (by
      rw [← RingOfIntegers.rank F, Module.finrank_eq_card_chooseBasisIndex])
  let b := b₀.reindex e
  exact no_extension (by rw [hF]; norm_num) b (h F (by rw [hF]; norm_num) ℚ b)

end OMA.P_mo_347988

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347988.main) := by
  exact OMA.P_mo_347988.refute
