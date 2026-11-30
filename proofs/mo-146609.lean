import OMAStatements.S_mo_146609

open OMA.S_mo_146609
open scoped TensorProduct

private theorem bijective_iff_unit_det {R M N ι : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (c : Module.Basis ι R N)
    (f : M →ₗ[R] N) : Function.Bijective f ↔ IsUnit (LinearMap.toMatrix b c f).det := by
  constructor
  · intro hf
    exact (LinearEquiv.ofBijective f hf).isUnit_det b c
  · intro h
    let A := LinearMap.toMatrix b c f
    let g := Matrix.toLin c b A⁻¹
    have hgf : g.comp f = LinearMap.id := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b c b, LinearMap.toMatrix_id]
      change (LinearMap.toMatrix c b (Matrix.toLin c b A⁻¹)) * A = 1
      rw [LinearMap.toMatrix_toLin, Matrix.nonsing_inv_mul _ h]
    have hfg : f.comp g = LinearMap.id := by
      apply (LinearMap.toMatrix c c).injective
      rw [LinearMap.toMatrix_comp c b c, LinearMap.toMatrix_id]
      change A * (LinearMap.toMatrix c b (Matrix.toLin c b A⁻¹)) = 1
      rw [LinearMap.toMatrix_toLin, Matrix.mul_nonsing_inv _ h]
    exact ⟨(show Function.LeftInverse g f from fun x => LinearMap.congr_fun hgf x).injective,
      (show Function.RightInverse g f from fun x => LinearMap.congr_fun hfg x).surjective⟩

private theorem azumaya_iff_unit {R B ι : Type*} [CommRing R] [Ring B] [Algebra R B]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : Module.Basis ι R B) :
    IsAzumaya R B ↔ IsUnit (multiplicationMatrix b).det := by
  let d := b.tensorProduct b.mulOpposite
  let c := b.linearMap b
  let f := (AlgHom.mulLeftRight R B).toLinearMap
  have hm : LinearMap.toMatrix d c f = multiplicationMatrix b := by
    ext kl ij
    simp [d, c, f, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply',
      multiplicationMatrix, Matrix.stdBasis]
  have h := (bijective_iff_unit_det d c f).trans (by rw [hm])
  change Function.Bijective (AlgHom.mulLeftRight R B) ↔
    IsUnit (multiplicationMatrix b).det at h
  constructor
  · intro hA
    exact h.mp hA.bij
  · intro hdet
    let _ : Module.Free R B := Module.Free.of_basis b
    let _ : Module.Finite R B := Module.Finite.of_basis b
    let _ : FaithfulSMul R B := by
      constructor
      intro r s hrs
      obtain ⟨i⟩ := (inferInstance : Nonempty ι)
      have he := congrArg (fun v : B => b.repr v i) (hrs (b i))
      simpa using he
    exact ⟨h.mpr hdet⟩

private theorem matrix_baseChange {R S B ι : Type*} [CommRing R] [CommRing S]
    [Ring B] [Algebra R S] [Algebra R B] (b : Module.Basis ι R B) :
    multiplicationMatrix (b.baseChange S) =
      (multiplicationMatrix b).map (algebraMap R S) := by
  ext kl ij
  simp [multiplicationMatrix, Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def]

theorem OMA.solution : type_of% @OMA.S_mo_146609.main := by
  classical
  intro A _ _
  constructor
  · intro p
    let R := Localization.AtPrime p.asIdeal
    let B := R ⊗[Subring.center A] A
    change IsAzumaya R B ↔ ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) R B),
      IsLocalRing.residue R (multiplicationMatrix b).det ≠ 0
    constructor
    · intro h
      let _ : IsAzumaya R B := h
      let _ : Module.Projective R B := h.toProjective
      let _ : Module.Flat R B := Module.Flat.of_projective
      let _ : Module.Finite R B := h.toFinite
      let _ : FaithfulSMul R B := h.toFaithfulSMul
      let _ : Module.Free R B := Module.free_of_flat_of_isLocalRing
      let _ : Nontrivial B := (FaithfulSMul.algebraMap_injective R B).nontrivial
      have hp := (Module.finrank_pos_iff_of_free R B).mpr (inferInstance : Nontrivial B)
      obtain ⟨n, hn⟩ : ∃ n, Module.finrank R B = n + 1 := ⟨Module.finrank R B - 1, by omega⟩
      let b := Module.finBasisOfFinrankEq R B hn
      exact ⟨n, b, (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ((azumaya_iff_unit b).mp h)⟩
    · rintro ⟨n, b, hdet⟩
      exact (azumaya_iff_unit b).mpr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hdet)
  · intro n b
    ext p
    let R := Localization.AtPrime p.asIdeal
    change IsAzumaya R (R ⊗[Subring.center A] A) ↔ (multiplicationMatrix b).det ∉ p.asIdeal
    rw [azumaya_iff_unit (b.baseChange R), matrix_baseChange]
    change IsUnit (((algebraMap (Subring.center A) R).mapMatrix (multiplicationMatrix b)).det)
      ↔ (multiplicationMatrix b).det ∉ p.asIdeal
    rw [← RingHom.map_det]
    exact IsLocalization.AtPrime.isUnit_to_map_iff R p.asIdeal _
