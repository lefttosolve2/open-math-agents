import OMAStatements.S_mo_136038
import Mathlib

/-!
Counterexample (purely inseparable, characteristic 2): `K = 𝔽₂(s)`, `L = K[x]/(x² - s)` and
`f = Spec L → Spec K` (finite flat of rank 2 between spectra of fields). Every endomorphism of
`Spec L` over `Spec K` comes from a `K`-algebra map `L → L`, which fixes `x` since
`(ψ x - x)² = ψ x² - x² = 0`; so the only such `σ` is the identity. Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_136038

open AlgebraicGeometry CategoryTheory Polynomial

abbrev K : Type := RatFunc (ZMod 2)

noncomputable abbrev q : K[X] := X ^ 2 - C (RatFunc.X : K)

lemma not_sq (r : K) : r ^ 2 ≠ RatFunc.X := by
  intro h
  have hr : r ≠ 0 := by
    rintro rfl
    have hX : (RatFunc.X : K) ≠ 0 := RatFunc.X_ne_zero
    exact hX (by rw [← h]; ring)
  have h1 := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hr hr, RatFunc.intDegree_X] at h1
  omega

lemma q_natDegree : q.natDegree = 2 := by
  unfold q
  compute_degree!

lemma q_ne_zero : q ≠ 0 := by
  intro h
  have := q_natDegree
  rw [h, natDegree_zero] at this
  exact absurd this (by norm_num)

lemma q_irred : Irreducible q := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [q_natDegree]; decide
  · intro x hx
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    exact not_sq x hx

instance : Fact (Irreducible q) := ⟨q_irred⟩

abbrev L : Type := AdjoinRoot q

lemma two_eq_zero : (2 : L) = 0 := by
  have h : algebraMap (ZMod 2) L 2 = 2 := map_ofNat _ 2
  rw [← h, show (2 : ZMod 2) = 0 from rfl, map_zero]

lemma root_sq : (AdjoinRoot.root q) ^ 2 = algebraMap K L RatFunc.X := by
  have h := AdjoinRoot.eval₂_root q
  simp only [q, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  linear_combination h

lemma algHom_eq_id (ψ : L →ₐ[K] L) : ψ = AlgHom.id K L := by
  apply AdjoinRoot.algHom_ext
  have h1 : (ψ (AdjoinRoot.root q)) ^ 2 = (AdjoinRoot.root q) ^ 2 := by
    rw [← map_pow, root_sq, AlgHom.commutes]
  have h2 : (ψ (AdjoinRoot.root q) - AdjoinRoot.root q) ^ 2 = 0 := by
    linear_combination h1 - (AdjoinRoot.root q * (ψ (AdjoinRoot.root q) - AdjoinRoot.root q)) *
      two_eq_zero
  have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  rw [AlgHom.id_apply]
  exact sub_eq_zero.mp h3

noncomputable abbrev φ : CommRingCat.of K ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap K L)

instance : Module.Finite K L := (AdjoinRoot.powerBasis q_ne_zero).finite

lemma finrank_L : Module.finrank K L = 2 := by
  rw [(AdjoinRoot.powerBasis q_ne_zero).finrank, AdjoinRoot.powerBasis_dim, q_natDegree]

instance : IsFinite (Spec.map φ) := by
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  infer_instance

instance : Flat (Spec.map φ) := by
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  infer_instance

lemma rank_two (y : Spec (CommRingCat.of K)) : (Spec.map φ).finrank y = 2 := by
  rw [Scheme.Hom.finrank_SpecMap_algebraMap K L y, Module.rankAtStalk_eq_finrank_of_free,
    finrank_L]
  rfl

lemma only_id (σ : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L))
    (hσ : σ ≫ Spec.map φ = Spec.map φ) : σ = 𝟙 _ := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = σ := ⟨Spec.preimage σ, Spec.map_preimage σ⟩
  rw [← Spec.map_comp] at hσ
  have hψ : φ ≫ ψ = φ := Spec.map_injective hσ
  have hcomm : ∀ r : K, ψ.hom (algebraMap K L r) = algebraMap K L r := by
    intro r
    have := congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of L => g.hom r) hψ
    simpa using this
  let ψa : L →ₐ[K] L := { ψ.hom with commutes' := hcomm }
  have hid := algHom_eq_id ψa
  have hψ1 : ψ = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    have := congrArg (fun g : L →ₐ[K] L => g x) hid
    simpa [ψa] using this
  rw [hψ1, Spec.map_id]

end OMA.P_mo_136038

open AlgebraicGeometry CategoryTheory OMA.P_mo_136038 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136038.main) := by
  intro h
  obtain ⟨σ, hσf, -, hne⟩ :=
    h (Spec (CommRingCat.of L)) (Spec (CommRingCat.of K)) (Spec.map φ) rank_two
  rw [only_id σ hσf, Category.comp_id] at hne
  exact hne rfl
