import OMAStatements.S_mo_277690

namespace OMA.S_mo_277690

open Filter Set KaehlerDifferential
open scoped DirectSum

private theorem coordinate_mul (i : ℕ) : coordinate i * coordinate i = coordinate i := by
  apply Subtype.ext
  funext p
  change (if p = some i then (1 : ℚ) else 0) * (if p = some i then 1 else 0) = _
  by_cases h : p = some i <;> simp [coordinate, h]

private theorem coordinate_val (i : ℕ) (u : Component i) : coordinate i * u.1 = u.1 := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp u.property
  rw [hr, ← mul_assoc, coordinate_mul]

private def projectCoordinate (i : ℕ) : Base →ₗ[Base] Component i where
  toFun r := ⟨r * coordinate i, Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)⟩
  map_add' x y := Subtype.ext (add_mul x y _)
  map_smul' r x := Subtype.ext (by exact mul_assoc r x (coordinate i))

private instance componentProjective (i : ℕ) : Module.Projective Base (Component i) := by
  apply Module.Projective.of_split (Ideal.span ({coordinate i} : Set Base)).subtype
    (projectCoordinate i)
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  change u.1 * coordinate i = u.1
  rw [mul_comm, coordinate_val]

private theorem smooth : Algebra.FormallySmooth Base Total := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro C _ _ I _ g
  let : Module.Projective Base Data := Module.Projective.directSum
  let projection : C →ₗ[Base] C ⧸ I := (Ideal.Quotient.mkₐ Base I).toLinearMap
  let onGenerators : Data →ₗ[Base] C ⧸ I := g.toLinearMap.comp (SymmetricAlgebra.ι Base Data)
  obtain ⟨l, hl⟩ := Module.projective_lifting_property projection onGenerators
    (Ideal.Quotient.mk_surjective (I := I))
  refine ⟨SymmetricAlgebra.lift l, SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => ?_)⟩
  change (Ideal.Quotient.mkₐ Base I) (SymmetricAlgebra.lift l (SymmetricAlgebra.ι Base Data v)) =
    g (SymmetricAlgebra.ι Base Data v)
  rw [SymmetricAlgebra.lift_ι_apply]
  exact LinearMap.congr_fun hl v

private theorem point_algebraMap (p : Option ℕ) (r : Base) :
    point p (algebraMap Base Total r) = eval p r := by
  exact congrArg (eval p) (SymmetricAlgebra.algebraMap_leftInverse Data r)

private theorem point_generator (p : Option ℕ) (v : Data) :
    point p (SymmetricAlgebra.ι Base Data v) = 0 := by
  simp [point, SymmetricAlgebra.algebraMapInv_ι]

private def killedBy {R A K M : Type*} [CommRing R] [CommRing A] [CommRing K]
    [AddCommGroup M] [Module A M] (f : R →+* A) (χ : R →+* K) : Submodule A M where
  carrier := {x | ∃ a : R, χ a = 1 ∧ f a • x = 0}
  zero_mem' := ⟨1, map_one χ, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨c, hc, hy⟩
    refine ⟨a * c, by rw [map_mul, ha, hc, mul_one], ?_⟩
    rw [map_mul, smul_add]
    have hx' : (f a * f c) • x = 0 := by
      rw [mul_comm, mul_smul, hx, smul_zero]
    have hy' : (f a * f c) • y = 0 := by
      rw [mul_smul, hy, smul_zero]
    rw [hx', hy', add_zero]
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [smul_comm, hx, smul_zero]⟩

private noncomputable def killed (b : Total) : Submodule (Chart b) Ω[Chart b⁄Base] :=
  killedBy (algebraMap Base (Chart b)) (eval none)

private noncomputable def dGenerator (b : Total) : Data →ₗ[Base] Ω[Chart b⁄Base] :=
  (D Base (Chart b)).toLinearMap.comp <|
    (IsScalarTower.toAlgHom Base Total (Chart b)).toLinearMap.comp (SymmetricAlgebra.ι Base Data)

private theorem killed_dGenerator (b : Total) (v : Data) : dGenerator b v ∈ killed b := by
  classical
  induction v using DirectSum.induction_on with
  | zero => simpa only [map_zero] using (killed b).zero_mem
  | add x y hx hy => rw [map_add]; exact (killed b).add_mem hx hy
  | of i u =>
    rw [← DirectSum.lof_eq_of Base]
    change dGenerator b (DirectSum.lof Base ℕ Component i u) ∈ killed b
    refine ⟨1 - coordinate i, by simp [eval, coordinate], ?_⟩
    have hu : (1 - coordinate i) • u = 0 := by
      apply Subtype.ext
      change (1 - coordinate i) * u.1 = 0
      rw [sub_mul, one_mul, coordinate_val, sub_self]
    change (algebraMap Base (Chart b) (1 - coordinate i)) •
      dGenerator b (DirectSum.lof Base ℕ Component i u) = 0
    rw [IsScalarTower.algebraMap_smul (Chart b)]
    rw [← (dGenerator b).map_smul, ← (DirectSum.lof Base ℕ Component i).map_smul, hu]
    simp only [map_zero]

private theorem all_killed (b : Total) : killed b = ⊤ := by
  apply eq_top_iff.mpr
  rw [← span_range_map_derivation_of_isLocalization Base Total (Chart b) (Submonoid.powers b)]
  apply Submodule.span_le.mpr
  rintro x ⟨v, rfl⟩
  simp only [Function.comp_apply, map_D]
  induction v using SymmetricAlgebra.induction with
  | algebraMap a =>
    rw [← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
    exact (killed b).zero_mem
  | ι v => exact killed_dGenerator b v
  | mul x y hx hy =>
    rw [(algebraMap Total (Chart b)).map_mul, (D Base (Chart b)).leibniz]
    exact (killed b).add_mem ((killed b).smul_mem _ hy) ((killed b).smul_mem _ hx)
  | add x y hx hy =>
    rw [(algebraMap Total (Chart b)).map_add, (D Base (Chart b)).map_add]
    exact (killed b).add_mem hx hy

private theorem nonzero_differential (b : Total) (j : ℕ) (hj : point (some j) b ≠ 0) :
    ¬ Subsingleton Ω[Chart b⁄Base] := by
  classical
  intro hz
  let : Algebra.FormallyUnramified Base (Chart b) := ⟨hz⟩
  let : Algebra Base ℚ := (eval (some j)).toAlgebra
  let S := TrivSqZeroExt ℚ ℚ
  let l : Data →ₗ[Base] S := DirectSum.toModule Base ℕ S fun i =>
    ((TrivSqZeroExt.inrHom ℚ ℚ).restrictScalars Base).comp <|
      (Algebra.linearMap Base ℚ).comp (Ideal.span ({coordinate i} : Set Base)).subtype
  let f : Total →ₐ[Base] S := SymmetricAlgebra.lift l
  let g : Total →ₐ[Base] S := SymmetricAlgebra.lift (0 : Data →ₗ[Base] S)
  let scalar : S →ₐ[Base] ℚ := TrivSqZeroExt.fstHom Base ℚ ℚ
  let q : Total →ₐ[Base] ℚ := ⟨point (some j), point_algebraMap (some j)⟩
  have hqf : scalar.comp f = q := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro v
    change (SymmetricAlgebra.lift l (SymmetricAlgebra.ι Base Data v)).fst =
      point (some j) (SymmetricAlgebra.ι Base Data v)
    rw [SymmetricAlgebra.lift_ι_apply, point_generator]
    induction v using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, TrivSqZeroExt.fst_add, hx, hy, add_zero]
    | of i u =>
      rw [← DirectSum.lof_eq_of Base]
      simp [l]
  have hqg : scalar.comp g = q := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro v
    change (g (SymmetricAlgebra.ι Base Data v)).fst = point (some j) (SymmetricAlgebra.ι Base Data v)
    simp [g, point_generator]
  have hf' : (f b).fst = point (some j) b := AlgHom.congr_fun hqf b
  have hg' : (g b).fst = point (some j) b := AlgHom.congr_fun hqg b
  have uf : IsUnit (f b) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    (isUnit_iff_ne_zero.mpr (hf'.symm ▸ hj))
  have ug : IsUnit (g b) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    (isUnit_iff_ne_zero.mpr (hg'.symm ▸ hj))
  let F : Chart b →ₐ[Base] S := IsLocalization.Away.liftAlgHom b uf
  let G : Chart b →ₐ[Base] S := IsLocalization.Away.liftAlgHom b ug
  have hF (x : Total) : F (algebraMap Total (Chart b) x) = f x :=
    IsLocalization.Away.lift_eq b uf x
  have hG (x : Total) : G (algebraMap Total (Chart b) x) = g x :=
    IsLocalization.Away.lift_eq b ug x
  have hFG : scalar.comp F = scalar.comp G := by
    refine IsLocalization.algHom_ext (Submonoid.powers b) (AlgHom.ext fun x => ?_)
    change scalar (F (algebraMap Total (Chart b) x)) = scalar (G (algebraMap Total (Chart b) x))
    rw [hF, hG]
    exact AlgHom.congr_fun (hqf.trans hqg.symm) x
  let I : Ideal S := TrivSqZeroExt.kerIdeal ℚ ℚ
  have heq : F = G := by
    apply Algebra.FormallyUnramified.comp_injective I (TrivSqZeroExt.kerIdeal_sq ℚ ℚ)
    apply AlgHom.ext
    intro x
    change Ideal.Quotient.mk I (F x) = Ideal.Quotient.mk I (G x)
    rw [Ideal.Quotient.eq]
    change scalar (F x - G x) = 0
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun hFG x
  let u : Component j := ⟨coordinate j, Ideal.subset_span (Set.mem_singleton _)⟩
  let v := DirectSum.lof Base ℕ Component j u
  let x := SymmetricAlgebra.ι Base Data v
  have h := AlgHom.congr_fun heq (algebraMap Total (Chart b) x)
  change F (algebraMap Total (Chart b) x) = G (algebraMap Total (Chart b) x) at h
  rw [hF, hG] at h
  have h' := congrArg TrivSqZeroExt.snd h
  change (f x).snd = (g x).snd at h'
  simp only [x, f, g, SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply,
    TrivSqZeroExt.snd_zero] at h'
  have hlv : l v = TrivSqZeroExt.inr (eval (some j) (coordinate j)) :=
    DirectSum.toModule_lof Base j u
  rw [hlv, TrivSqZeroExt.snd_inr] at h'
  simp [eval, coordinate] at h'

private theorem nonfree_of_torsion {A M : Type*} [CommRing A] [Nontrivial A]
    [AddCommGroup M] [Module A M] [Nontrivial M]
    (torsion : ∀ x : M, ∃ a : A, a ≠ 0 ∧ a • x = 0) : ¬ Module.Free A M := by
  classical
  intro hf
  let basis := Module.Free.chooseBasis A M
  have : Nonempty (Module.Free.ChooseBasisIndex A M) := basis.index_nonempty
  let i := Classical.arbitrary (Module.Free.ChooseBasisIndex A M)
  obtain ⟨a, ha, hz⟩ := torsion (basis i)
  have hcoord := congrArg (fun x => basis.repr x i) hz
  exact ha (by simpa [Module.Basis.repr_self] using hcoord)

private theorem nonfree (b : Total) (hb : point none b ≠ 0) :
    ¬ Module.Free (Chart b) Ω[Chart b⁄Base] := by
  classical
  have hevent : ∀ᶠ j in atTop, point (some j) b = point none b :=
    (SymmetricAlgebra.algebraMapInv (R := Base) (M := Data) b).property
  obtain ⟨j, hj⟩ := hevent.exists
  let p : Chart b →+* ℚ := IsLocalization.Away.lift b (g := point none) (isUnit_iff_ne_zero.mpr hb)
  let : Nontrivial (Chart b) := p.domain_nontrivial
  have hj' : point (some j) b ≠ 0 := by simpa only [hj] using hb
  let : Nontrivial Ω[Chart b⁄Base] :=
    not_subsingleton_iff_nontrivial.mp (nonzero_differential b j hj')
  apply nonfree_of_torsion
  intro x
  have hk : x ∈ killed b := by rw [all_killed]; trivial
  obtain ⟨a, ha, hz⟩ := hk
  have hp : p (algebraMap Base (Chart b) a) = 1 := by
    rw [IsScalarTower.algebraMap_apply Base Total (Chart b)]
    change IsLocalization.Away.lift b (g := point none) _ (algebraMap Total (Chart b) (algebraMap Base Total a)) = 1
    rw [IsLocalization.Away.lift_eq, point_algebraMap, ha]
  refine ⟨algebraMap Base (Chart b) a, ?_, hz⟩
  intro h
  rw [h, map_zero] at hp
  exact zero_ne_one hp


private noncomputable def localizedDifferentialEquiv {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (b : A) :
    LocalizedModule.Away b Ω[A⁄R] ≃ₗ[Localization.Away b] Ω[Localization.Away b⁄R] :=
  (IsLocalizedModule.linearEquiv (Submonoid.powers b)
    (LocalizedModule.mkLinearMap (Submonoid.powers b) Ω[A⁄R])
    (KaehlerDifferential.map R R A (Localization.Away b))).extendScalarsOfIsLocalization
      (Submonoid.powers b) (Localization.Away b)

private theorem finiteCriterion {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [Algebra.FormallySmooth R A] :
    Module.Finite A Ω[A⁄R] ↔ ∀ p : PrimeSpectrum A, ∃ b : A, b ∉ p.asIdeal ∧
      Module.Free (Localization.Away b) Ω[Localization.Away b⁄R] ∧
      Module.Finite (Localization.Away b) Ω[Localization.Away b⁄R] := by
  constructor
  · intro h p
    let : Module.FinitePresentation A Ω[A⁄R] := Module.finitePresentation_of_projective A Ω[A⁄R]
    let : Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl Ω[A⁄R]) := Module.free_of_flat_of_isLocalRing
    obtain ⟨b, hb, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl Ω[A⁄R])
      (Localization.AtPrime p.asIdeal)
    let e := localizedDifferentialEquiv (R := R) b
    exact ⟨b, hb, Module.Free.of_equiv e, Module.Finite.equiv e⟩
  · intro h
    let t : Set A := {b | Module.Finite (Localization.Away b) Ω[Localization.Away b⁄R]}
    have ht : Ideal.span t = ⊤ := by
      by_contra hproper
      obtain ⟨I, hmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span t) hproper
      obtain ⟨b, hb, _, hfin⟩ := h ⟨I, hmax.isPrime⟩
      exact hb (hle (Ideal.subset_span (show b ∈ t from hfin)))
    apply Module.Finite.of_localizationSpan t ht
    intro b
    let : Module.Finite (Localization.Away b.val) Ω[Localization.Away b.val⁄R] := b.property
    exact Module.Finite.equiv (localizedDifferentialEquiv (R := R) b.val).symm


theorem result : type_of% @main := by
  refine ⟨?_, smooth, fun _ => inferInstance, ?_⟩
  · intro R A _ _ _ _
    exact finiteCriterion
  · intro b hb
    apply nonfree b
    exact fun hz => (PrimeSpectrum.mem_basicOpen b limitPoint).mp hb (RingHom.mem_ker.mpr hz)

end OMA.S_mo_277690

theorem OMA.solution : type_of% @OMA.S_mo_277690.main := OMA.S_mo_277690.result
