import OMAStatements.S_mo_119605
import Mathlib

/-!
# Proof of MathOverflow 119605: Stratification by gerbes of `(C / G_m × C / G_m) / Σ₂`

We prove all five parts of `OMA.S_mo_119605.main`:
1. Disjointness of `U` (off-diagonal) and `Z` (diagonal) on nontrivial `ℂ`-algebras and
   exhaustion on all field-valued points (classifying `Σ₂`-torsors over fields into quadratic
   field extensions and split `(K × K, swap)`).
2. Neutrality, étale-local connectedness, and inertia `Aut_U(S, x, L) ≃* Sˣ = (Res_{S/R} G_m)(R)`
   on the open off-diagonal gerbe `U → C^{(2)} \ Δ`.
3. Neutrality, étale-local connectedness, groupoid decoupling `Z ≃ C × B(G_m ≀ Σ₂)`, and inertia
   `Aut_Z(s(x₀)) ≃* WreathGmS2 R` on the closed diagonal gerbe `Z → C`.
4. Field-level isomorphism `WreathGmS2 K ≃* (Kˣ × Kˣ) ⋊ Equiv.Perm (Fin 2)` and non-abelianity.
5. Construction of `P1 : CSheaf` (`ℙ¹_ℂ`), explicit twisted `Σ₂`-torsor over `ℂ[t, t⁻¹]` with
   `Aut(ξ) ≃* Sˣ ≇ Rˣ × Rˣ` (via `μ₂`-counting `2 ≠ 4`), and abelian-vs-nonabelian inertia jump
   over `ℂ`.
-/

namespace ProofMO119605

open scoped TensorProduct
open OMA.S_mo_119605

noncomputable section

/-! ### Section 1: Elementary Ideal, PrimeSpectrum, and `Sigma2Torsor` Algebra -/

lemma ideal_span_pow_eq_top {R : Type} [CommRing R] {n : ℕ} {f : Fin n → R}
    (hf : Ideal.span (Set.range f) = ⊤) (k : ℕ) :
    Ideal.span (Set.range fun i => (f i) ^ k) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hsub : Ideal.span (Set.range f) ≤ 𝔪 := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmax.isPrime.mem_of_pow_mem k (hle (Ideal.subset_span ⟨i, rfl⟩))
  rw [hf] at hsub
  exact hmax.ne_top (top_unique hsub)

lemma ideal_span_mul_eq_top {R : Type} [CommRing R] {ι κ : Type} {f : ι → R} {g : κ → R}
    (hf : Ideal.span (Set.range f) = ⊤) (hg : Ideal.span (Set.range g) = ⊤) :
    Ideal.span (Set.range fun p : ι × κ => f p.1 * g p.2) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hdisj : (∀ i, f i ∈ 𝔪) ∨ (∀ j, g j ∈ 𝔪) := by
    by_cases hi : ∀ i, f i ∈ 𝔪
    · exact Or.inl hi
    · push Not at hi
      obtain ⟨i₀, hi₀⟩ := hi
      right; intro j
      have hmem : f i₀ * g j ∈ 𝔪 := hle (Ideal.subset_span ⟨(i₀, j), rfl⟩)
      exact (hmax.isPrime.mem_or_mem hmem).resolve_left hi₀
  rcases hdisj with h1 | h2
  · have hsub : Ideal.span (Set.range f) ≤ 𝔪 :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h1 i)
    rw [hf] at hsub; exact hmax.ne_top (top_unique hsub)
  · have hsub : Ideal.span (Set.range g) ≤ 𝔪 :=
      Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h2 j)
    rw [hg] at hsub; exact hmax.ne_top (top_unique hsub)

lemma exists_sum_eq_one_of_span_eq_top {R : Type} [CommRing R] {ι : Type} [Fintype ι]
    {f : ι → R} (hf : Ideal.span (Set.range f) = ⊤) :
    ∃ c : ι → R, ∑ i : ι, c i * f i = 1 := by
  have h1 : (1 : R) ∈ Ideal.span (Set.range f) := by rw [hf]; trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  exact ⟨c, by simpa [smul_eq_mul] using hc⟩

/-- Tensor product of two algebras with primes over the same base prime has a prime lying over
the left prime. -/
lemma exists_primeSpectrum_tensorProduct {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (𝔭 : PrimeSpectrum S) (𝔮 : PrimeSpectrum T)
    (h : PrimeSpectrum.comap (algebraMap R S) 𝔭 = PrimeSpectrum.comap (algebraMap R T) 𝔮) :
    ∃ 𝔯 : PrimeSpectrum (S ⊗[R] T),
      PrimeSpectrum.comap (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] T) 𝔯 =
        𝔭 := by
  let 𝔭₀ : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R S) 𝔭
  let k := 𝔭₀.asIdeal.ResidueField
  let K₁ := 𝔭.asIdeal.ResidueField
  let K₂ := 𝔮.asIdeal.ResidueField
  have h1 : 𝔭₀.asIdeal = 𝔭.asIdeal.comap (algebraMap R S) := rfl
  have h2 : 𝔭₀.asIdeal = 𝔮.asIdeal.comap (algebraMap R T) :=
    congrArg PrimeSpectrum.asIdeal h
  let f₁ : k →+* K₁ := Ideal.ResidueField.map 𝔭₀.asIdeal 𝔭.asIdeal (algebraMap R S) h1
  let f₂ : k →+* K₂ := Ideal.ResidueField.map 𝔭₀.asIdeal 𝔮.asIdeal (algebraMap R T) h2
  let : Algebra k K₁ := f₁.toAlgebra
  let : Algebra k K₂ := f₂.toAlgebra
  have : Nontrivial (K₁ ⊗[k] K₂) := Module.FaithfullyFlat.rTensor_nontrivial k K₂ K₁
  obtain ⟨𝔪, hmax⟩ := Ideal.exists_maximal (K₁ ⊗[k] K₂)
  let : Algebra R K₁ := ((algebraMap S K₁).comp (algebraMap R S)).toAlgebra
  let : Algebra R K₂ := ((algebraMap T K₂).comp (algebraMap R T)).toAlgebra
  let incL : K₁ →+* K₁ ⊗[k] K₂ := Algebra.TensorProduct.includeLeftRingHom
  let : Algebra R (K₁ ⊗[k] K₂) :=
    (incL.comp ((algebraMap S K₁).comp (algebraMap R S))).toAlgebra
  let g₁ : S →ₐ[R] K₁ ⊗[k] K₂ :=
    { toRingHom := incL.comp (algebraMap S K₁)
      commutes' := fun _ => rfl }
  let g₂ : T →ₐ[R] K₁ ⊗[k] K₂ :=
    { toRingHom :=
        (Algebra.TensorProduct.includeRight (R := k) (A := K₁) (B := K₂)).toRingHom.comp
          (algebraMap T K₂)
      commutes' := fun r => by
        change (1 : K₁) ⊗ₜ[k] (algebraMap T K₂ (algebraMap R T r)) =
          (algebraMap S K₁ (algebraMap R S r)) ⊗ₜ[k] (1 : K₂)
        have hcomp1 : algebraMap S K₁ (algebraMap R S r) = f₁ (algebraMap R k r) :=
          (Ideal.ResidueField.map_algebraMap 𝔭₀.asIdeal 𝔭.asIdeal (algebraMap R S) h1 r).symm
        have hcomp2 : algebraMap T K₂ (algebraMap R T r) = f₂ (algebraMap R k r) :=
          (Ideal.ResidueField.map_algebraMap 𝔭₀.asIdeal 𝔮.asIdeal (algebraMap R T) h2 r).symm
        rw [hcomp1, hcomp2]
        have htm : (1 : K₁) ⊗ₜ[k] f₂ (algebraMap R k r) =
            f₁ (algebraMap R k r) ⊗ₜ[k] (1 : K₂) := by
          have hf1 : f₁ (algebraMap R k r) = (algebraMap R k r) • (1 : K₁) := by
            rw [Algebra.smul_def, mul_one]; rfl
          have hf2 : f₂ (algebraMap R k r) = (algebraMap R k r) • (1 : K₂) := by
            rw [Algebra.smul_def, mul_one]; rfl
          rw [hf1, hf2, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        exact htm }
  have : IsScalarTower R R (K₁ ⊗[k] K₂) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let Φ : S ⊗[R] T →ₐ[R] K₁ ⊗[k] K₂ :=
    Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)
  let 𝔯 : PrimeSpectrum (S ⊗[R] T) := PrimeSpectrum.comap Φ.toRingHom ⟨𝔪, hmax.isPrime⟩
  refine ⟨𝔯, ?_⟩
  apply PrimeSpectrum.ext
  ext s
  change Φ (s ⊗ₜ[R] (1 : T)) ∈ 𝔪 ↔ s ∈ 𝔭.asIdeal
  have hΦs : Φ (s ⊗ₜ[R] (1 : T)) = (algebraMap S K₁ s) ⊗ₜ[k] (1 : K₂) := by
    simp only [Φ, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  rw [hΦs]
  let qHom : K₁ →+* (K₁ ⊗[k] K₂) ⧸ 𝔪 := (Ideal.Quotient.mk 𝔪).comp incL
  let : Field ((K₁ ⊗[k] K₂) ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hq_inj : Function.Injective qHom := qHom.injective
  have hmem_iff : (algebraMap S K₁ s) ⊗ₜ[k] (1 : K₂) ∈ 𝔪 ↔ algebraMap S K₁ s = 0 := by
    constructor
    · intro hm
      apply hq_inj
      rw [map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hm
    · intro hz; rw [hz, TensorProduct.zero_tmul]; exact 𝔪.zero_mem
  rw [hmem_iff]
  exact Ideal.algebraMap_residueField_eq_zero

/-- Base change of an `EtaleCover R` along `f : R →ₐ[ℂ] S`. -/
def EtaleCover.baseChange {R S : CAlg} (f : R.carrier →ₐ[ℂ] S.carrier) (cov : EtaleCover R) :
    EtaleCover S := by
  letI : Algebra R.carrier S.carrier := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R.carrier S.carrier :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  refine
    { idx := cov.idx
      fintype_idx := cov.fintype_idx
      chart := fun i =>
        letI : Algebra R.carrier (cov.chart i).carrier := (cov.map i).toRingHom.toAlgebra
        { carrier := S.carrier ⊗[R.carrier] (cov.chart i).carrier
          commRing := inferInstance
          algebra := Algebra.TensorProduct.leftAlgebra }
      map := fun i =>
        letI : Algebra R.carrier (cov.chart i).carrier := (cov.map i).toRingHom.toAlgebra
        { toRingHom := Algebra.TensorProduct.includeLeftRingHom
          commutes' := fun _ => rfl }
      etale := fun i => by
        let : Algebra R.carrier (cov.chart i).carrier := (cov.map i).toRingHom.toAlgebra
        have : Algebra.Etale R.carrier (cov.chart i).carrier := cov.etale i
        have heq : (Algebra.TensorProduct.includeLeftRingHom :
            S.carrier →+* S.carrier ⊗[R.carrier] (cov.chart i).carrier).toAlgebra =
            Algebra.TensorProduct.leftAlgebra :=
          Algebra.algebra_ext _ _ fun _ => rfl
        change @Algebra.Etale S.carrier (S.carrier ⊗[R.carrier] (cov.chart i).carrier) _ _
          (Algebra.TensorProduct.includeLeftRingHom :
            S.carrier →+* S.carrier ⊗[R.carrier] (cov.chart i).carrier).toAlgebra
        rw [heq]
        exact Algebra.Etale.baseChange R.carrier (cov.chart i).carrier S.carrier
      surj := fun 𝔭 => by
        obtain ⟨i, 𝔮, h𝔮⟩ := cov.surj (PrimeSpectrum.comap f.toRingHom 𝔭)
        let : Algebra R.carrier (cov.chart i).carrier := (cov.map i).toRingHom.toAlgebra
        obtain ⟨𝔯, h𝔯⟩ := exists_primeSpectrum_tensorProduct 𝔭 𝔮 h𝔮.symm
        exact ⟨i, 𝔯, h𝔯⟩ }

/-- Finite Zariski cover of `Spec R` by principal opens `D(f_i)` when `Ideal.span (range f) = ⊤`. -/
def zariskiEtaleCover (R : CAlg) {ι : Type} [Fintype ι] (f : ι → R.carrier)
    (hf : Ideal.span (Set.range f) = ⊤) : EtaleCover R where
  idx := ι
  fintype_idx := inferInstance
  chart i :=
    { carrier := Localization.Away (f i)
      commRing := inferInstance
      algebra := inferInstance }
  map i := IsScalarTower.toAlgHom ℂ R.carrier (Localization.Away (f i))
  etale i := by
    have heq : (IsScalarTower.toAlgHom ℂ R.carrier (Localization.Away (f i))).toRingHom.toAlgebra =
        (inferInstance : Algebra R.carrier (Localization.Away (f i))) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    change @Algebra.Etale R.carrier (Localization.Away (f i)) _ _
      (IsScalarTower.toAlgHom ℂ R.carrier (Localization.Away (f i))).toRingHom.toAlgebra
    rw [heq]
    exact Algebra.Etale.of_isLocalizationAway (f i)
  surj 𝔭 := by
    have hex : ∃ i : ι, f i ∉ 𝔭.asIdeal := by
      by_contra hall
      push Not at hall
      have hle : Ideal.span (Set.range f) ≤ 𝔭.asIdeal :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hall i)
      rw [hf] at hle
      exact 𝔭.isPrime.ne_top (top_unique hle)
    obtain ⟨i, hi⟩ := hex
    have hdisj : Disjoint (Submonoid.powers (f i) : Set R.carrier) (𝔭.asIdeal : Set R.carrier) := by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ hmem
      exact hi (𝔭.isPrime.mem_of_pow_mem k hmem)
    have hmem : 𝔭 ∈ Set.range
        (PrimeSpectrum.comap (algebraMap R.carrier (Localization.Away (f i)))) := by
      rw [PrimeSpectrum.localization_comap_range (Localization.Away (f i)) (Submonoid.powers (f i))]
      exact hdisj
    obtain ⟨𝔮, h𝔮⟩ := hmem
    exact ⟨i, 𝔮, h𝔮⟩

/-- Compose an `EtaleCover S` with an étale faithfully flat morphism `R → S`. -/
def EtaleCover.compEtaleFaithfullyFlat {R S : CAlg} (f : R.carrier →ₐ[ℂ] S.carrier)
    (het : @Algebra.Etale R.carrier S.carrier _ _ f.toRingHom.toAlgebra)
    (hff : @Module.FaithfullyFlat R.carrier S.carrier _ _ f.toRingHom.toAlgebra.toModule)
    (cov : EtaleCover S) : EtaleCover R where
  idx := cov.idx
  fintype_idx := cov.fintype_idx
  chart := cov.chart
  map i := (cov.map i).comp f
  etale i := by
    let : Algebra R.carrier S.carrier := f.toRingHom.toAlgebra
    let : Algebra S.carrier (cov.chart i).carrier := (cov.map i).toRingHom.toAlgebra
    let : Algebra R.carrier (cov.chart i).carrier := ((cov.map i).comp f).toRingHom.toAlgebra
    have : IsScalarTower R.carrier S.carrier (cov.chart i).carrier :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.Etale R.carrier S.carrier := het
    have : Algebra.Etale S.carrier (cov.chart i).carrier := cov.etale i
    exact Algebra.Etale.comp R.carrier S.carrier (cov.chart i).carrier
  surj 𝔭 := by
    let : Algebra R.carrier S.carrier := f.toRingHom.toAlgebra
    have : Module.FaithfullyFlat R.carrier S.carrier := hff
    obtain ⟨𝔮, h𝔮⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R.carrier)
      (B := S.carrier) 𝔭
    obtain ⟨i, 𝔯, h𝔯⟩ := cov.surj 𝔮
    refine ⟨i, 𝔯, ?_⟩
    change PrimeSpectrum.comap f.toRingHom (PrimeSpectrum.comap (cov.map i).toRingHom 𝔯) = 𝔭
    rw [h𝔯]
    exact h𝔮

/-- Every element of a tensor product `A ⊗[R] B` is a finite sum of pure tensors. -/
lemma exists_fin_sum_tmul {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (z : A ⊗[R] B) :
    ∃ (m : ℕ) (a : Fin m → A) (b : Fin m → B), z = ∑ i : Fin m, a i ⊗ₜ[R] b i := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul x y => exact ⟨1, fun _ => x, fun _ => y, by simp⟩
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨m₁, a₁, b₁, rfl⟩ := ih₁
    obtain ⟨m₂, a₂, b₂, rfl⟩ := ih₂
    refine ⟨m₁ + m₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_right]

/-- The Galois algebra isomorphism `S ⊗[R] S ≃ₐ[R] S × S` for any `S : Sigma2Torsor R`. -/
def sigma2GaloisEquiv {R : CAlg} (S : Sigma2Torsor R) :
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    (S.alg.carrier ⊗[R.carrier] S.alg.carrier) ≃ₐ[R.carrier] (S.alg.carrier × S.alg.carrier) :=
  letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  AlgEquiv.ofBijective
    (Algebra.TensorProduct.lift
      (AlgHom.prod (AlgHom.id R.carrier S.alg.carrier) (AlgHom.id R.carrier S.alg.carrier))
      (AlgHom.prod (AlgHom.id R.carrier S.alg.carrier) S.inv.toAlgHom)
      (fun _ _ => Commute.all _ _))
    S.galoisIso

lemma sigma2GaloisEquiv_tmul {R : CAlg} (S : Sigma2Torsor R) (a b : S.alg.carrier) :
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    sigma2GaloisEquiv S (a ⊗ₜ[R.carrier] b) = (a * b, a * S.inv b) := by
  let : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  change Algebra.TensorProduct.lift
    (AlgHom.prod (AlgHom.id R.carrier S.alg.carrier) (AlgHom.id R.carrier S.alg.carrier))
    (AlgHom.prod (AlgHom.id R.carrier S.alg.carrier) S.inv.toAlgHom)
    (fun _ _ => Commute.all _ _) (a ⊗ₜ[R.carrier] b) = (a * b, a * S.inv b)
  simp

/-- Existence of a Galois partition `∑ a_i b_i = 1`, `∑ a_i τ(b_i) = 0` for `S : Sigma2Torsor R`. -/
lemma exists_galois_partition {R : CAlg} (S : Sigma2Torsor R) :
    ∃ (m : ℕ) (a b : Fin m → S.alg.carrier),
      (∑ i : Fin m, a i * b i = 1) ∧ (∑ i : Fin m, a i * S.inv (b i) = 0) := by
  let : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  obtain ⟨z, hz⟩ := S.galoisIso.2 (1, 0)
  obtain ⟨m, a, b, rfl⟩ := exists_fin_sum_tmul z
  have hmap : sigma2GaloisEquiv S (∑ i : Fin m, a i ⊗ₜ[R.carrier] b i) = (1, 0) := hz
  rw [map_sum] at hmap
  simp only [sigma2GaloisEquiv_tmul] at hmap
  have h1 := congrArg Prod.fst hmap
  have h2 := congrArg Prod.snd hmap
  simp only [Prod.fst_sum, Prod.snd_sum] at h1 h2
  exact ⟨m, a, b, h1, h2⟩

/-- Injectivity of `S.structMap : R → S` and exact identification `S^τ = range(S.structMap)`. -/
lemma sigma2_structMap_injective {R : CAlg} (S : Sigma2Torsor R) :
    Function.Injective S.structMap := by
  let : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  have : Module.FaithfullyFlat R.carrier S.alg.carrier := S.faithfullyFlat
  intro r₁ r₂ hr
  have hsub : S.structMap (r₁ - r₂) = 0 := by rw [map_sub, hr, sub_self]
  have htmul : (1 : S.alg.carrier) ⊗ₜ[R.carrier] (r₁ - r₂) = 0 := by
    rw [show r₁ - r₂ = (r₁ - r₂) • (1 : R.carrier) from (mul_one _).symm,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      show algebraMap R.carrier S.alg.carrier (r₁ - r₂) = S.structMap (r₁ - r₂) from rfl,
      hsub, TensorProduct.zero_tmul]
  have h0 : r₁ - r₂ = 0 :=
    (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := R.carrier) (A := S.alg.carrier)
      (M := R.carrier) (r₁ - r₂)).mp htmul
  exact sub_eq_zero.mp h0

lemma sigma2_inv_fixed_iff {R : CAlg} (S : Sigma2Torsor R) (s : S.alg.carrier) :
    S.inv s = s ↔ ∃ r : R.carrier, S.structMap r = s := by
  let : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  have : Module.FaithfullyFlat R.carrier S.alg.carrier := S.faithfullyFlat
  constructor
  · intro hfix
    let ι : R.carrier →ₗ[R.carrier] S.alg.carrier := Algebra.linearMap R.carrier S.alg.carrier
    let d : S.alg.carrier →ₗ[R.carrier] S.alg.carrier := S.inv.toLinearMap - LinearMap.id
    have hex_tensor : Function.Exact (ι.lTensor S.alg.carrier) (d.lTensor S.alg.carrier) := by
      intro z
      constructor
      · intro hdz
        have hG : sigma2GaloisEquiv S (d.lTensor S.alg.carrier z) = (0, 0) := by
          rw [hdz, map_zero]; rfl
        have hGd : ∀ w : S.alg.carrier ⊗[R.carrier] S.alg.carrier,
            sigma2GaloisEquiv S (d.lTensor S.alg.carrier w) =
              ((sigma2GaloisEquiv S w).2 - (sigma2GaloisEquiv S w).1,
               (sigma2GaloisEquiv S w).1 - (sigma2GaloisEquiv S w).2) := by
          intro w
          induction w using TensorProduct.induction_on with
          | zero => simp; rfl
          | tmul a b =>
            simp only [LinearMap.lTensor_tmul, d, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
              LinearMap.id_apply, TensorProduct.tmul_sub, map_sub, sigma2GaloisEquiv_tmul,
              S.inv_inv, Prod.mk_sub_mk]
          | add w₁ w₂ ih₁ ih₂ =>
            rw [map_add, map_add, map_add, ih₁, ih₂]
            ext <;> dsimp <;> ring
        rw [hGd z] at hG
        have heq : (sigma2GaloisEquiv S z).1 = (sigma2GaloisEquiv S z).2 := by
          have := congrArg Prod.fst hG; exact (sub_eq_zero.mp this).symm
        set u := (sigma2GaloisEquiv S z).1
        refine ⟨u ⊗ₜ[R.carrier] (1 : R.carrier), ?_⟩
        apply (sigma2GaloisEquiv S).injective
        rw [LinearMap.lTensor_tmul,
          show ι 1 = 1 from map_one (algebraMap R.carrier S.alg.carrier),
          sigma2GaloisEquiv_tmul, map_one, mul_one]
        exact Prod.ext rfl heq
      · rintro ⟨w, rfl⟩
        apply (sigma2GaloisEquiv S).injective
        rw [map_zero]
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a r =>
          simp only [LinearMap.lTensor_tmul, ι, d, Algebra.linearMap_apply, LinearMap.sub_apply,
            AlgEquiv.toLinearMap_apply, LinearMap.id_apply, S.inv.commutes, sub_self,
            TensorProduct.tmul_zero, map_zero]
        | add w₁ w₂ ih₁ ih₂ =>
          rw [map_add, map_add, map_add, ih₁, ih₂, add_zero]
    have hex : Function.Exact ι d :=
      (Module.FaithfullyFlat.lTensor_exact_iff_exact R.carrier S.alg.carrier ι d).mp hex_tensor
    have hds : d s = 0 := by
      change S.inv s - s = 0; rw [hfix, sub_self]
    obtain ⟨r, hr⟩ := (hex s).mp hds
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    exact S.inv.commutes r

/-- Every `Σ₂`-equivariant automorphism of `S : Sigma2Torsor R` is given by an invariant
idempotent `e ∈ S`: `σ s = e * s + (1 - e) * τ s`. -/
lemma sigma2_aut_formula {R : CAlg} {S : Sigma2Torsor R} (σ : Sigma2TorsorIso S S) :
    ∃ e : S.alg.carrier, e * e = e ∧ S.inv e = e ∧
      ∀ s : S.alg.carrier, σ.toEquiv s = e * s + (1 - e) * S.inv s := by
  let : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  obtain ⟨m, a, b, hab1, hab0⟩ := exists_galois_partition S
  let G := sigma2GaloisEquiv S
  let x : S.alg.carrier ⊗[R.carrier] S.alg.carrier := ∑ i : Fin m, a i ⊗ₜ[R.carrier] b i
  let y : S.alg.carrier ⊗[R.carrier] S.alg.carrier := ∑ i : Fin m, S.inv (a i) ⊗ₜ[R.carrier] b i
  have hGx : G x = (1, 0) := by
    simp only [x, map_sum, G, sigma2GaloisEquiv_tmul]
    exact Prod.ext (by simp [Prod.fst_sum, hab1]) (by simp [Prod.snd_sum, hab0])
  have hGy : G y = (0, 1) := by
    simp only [y, map_sum, G, sigma2GaloisEquiv_tmul]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      have : ∑ i : Fin m, S.inv (a i) * b i = S.inv (∑ i : Fin m, a i * S.inv (b i)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, S.inv_inv]
      rw [this, hab0, map_zero]
    · rw [Prod.snd_sum]
      have : ∑ i : Fin m, S.inv (a i) * S.inv (b i) = S.inv (∑ i : Fin m, a i * b i) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
      rw [this, hab1, map_one]
  let idσ : S.alg.carrier ⊗[R.carrier] S.alg.carrier →ₐ[R.carrier]
      S.alg.carrier ⊗[R.carrier] S.alg.carrier :=
    Algebra.TensorProduct.map (AlgHom.id R.carrier S.alg.carrier) σ.toEquiv.toAlgHom
  let idτ : S.alg.carrier ⊗[R.carrier] S.alg.carrier →ₐ[R.carrier]
      S.alg.carrier ⊗[R.carrier] S.alg.carrier :=
    Algebra.TensorProduct.map (AlgHom.id R.carrier S.alg.carrier) S.inv.toAlgHom
  have hG_idτ : ∀ w, G (idτ w) = ((G w).2, (G w).1) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp; rfl
    | tmul u v =>
      simp only [idτ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        G, sigma2GaloisEquiv_tmul, S.inv_inv]
    | add w₁ w₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂]; rfl
  have hidτ_x : idτ x = y := G.injective (by rw [hG_idτ, hGx, hGy])
  have hx_add_y : x + y = (1 : S.alg.carrier) ⊗ₜ[R.carrier] (1 : S.alg.carrier) :=
    G.injective (by rw [map_add, hGx, hGy, sigma2GaloisEquiv_tmul, map_one, mul_one]; simp)
  have hx_sq : x * x = x := G.injective (by rw [map_mul, hGx]; simp)
  have hcomm_id : ∀ w, idσ (idτ w) = idτ (idσ w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [idσ, idτ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, σ.comm_inv]
    | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  set e₁ := (G (idσ x)).1
  set e₂ := (G (idσ x)).2
  have hG_idσ_y_1 : G (idσ y) = (e₂, e₁) := by
    rw [← hidτ_x, hcomm_id, hG_idτ]
  have hG_idσ_y_2 : G (idσ y) = (S.inv e₂, S.inv e₁) := by
    have h1 : G (idσ x) = (∑ i, a i * σ.toEquiv (b i), ∑ i, a i * S.inv (σ.toEquiv (b i))) := by
      simp only [x, map_sum, idσ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, G, sigma2GaloisEquiv_tmul]
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    have h2 : G (idσ y) =
        (∑ i, S.inv (a i) * σ.toEquiv (b i), ∑ i, S.inv (a i) * S.inv (σ.toEquiv (b i))) := by
      simp only [y, map_sum, idσ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, G, sigma2GaloisEquiv_tmul]
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    rw [h2]
    refine Prod.ext ?_ ?_
    · change ∑ i, S.inv (a i) * σ.toEquiv (b i) = S.inv e₂
      have he2 : e₂ = ∑ i, a i * S.inv (σ.toEquiv (b i)) := congrArg Prod.snd h1
      rw [he2, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul, S.inv_inv]
    · change ∑ i, S.inv (a i) * S.inv (σ.toEquiv (b i)) = S.inv e₁
      have he1 : e₁ = ∑ i, a i * σ.toEquiv (b i) := congrArg Prod.fst h1
      rw [he1, map_sum]
      refine Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  have he1_inv : S.inv e₁ = e₁ := (congrArg Prod.snd (hG_idσ_y_1.symm.trans hG_idσ_y_2)).symm
  have he_sum : e₁ + e₂ = 1 := by
    have h := congrArg (fun w => G (idσ w)) hx_add_y
    rw [map_add, map_add, hG_idσ_y_1] at h
    have h11 : G (idσ ((1 : S.alg.carrier) ⊗ₜ[R.carrier] (1 : S.alg.carrier))) = (1, 1) := by
      simp [idσ, G, sigma2GaloisEquiv_tmul]
    rw [h11] at h
    exact congrArg Prod.fst h
  have he2_eq : e₂ = 1 - e₁ := eq_sub_of_add_eq' he_sum
  have he1_sq : e₁ * e₁ = e₁ := by
    have h := congrArg (fun w => G (idσ w)) hx_sq
    rw [map_mul, map_mul] at h
    exact congrArg Prod.fst h
  refine ⟨e₁, he1_sq, he1_inv, fun s => ?_⟩
  have hmul_x : ((1 : S.alg.carrier) ⊗ₜ[R.carrier] s) * x =
      (s ⊗ₜ[R.carrier] (1 : S.alg.carrier)) * x :=
    G.injective (by
      rw [map_mul, map_mul, hGx, sigma2GaloisEquiv_tmul, sigma2GaloisEquiv_tmul]
      simp)
  have hmul_σ : ((1 : S.alg.carrier) ⊗ₜ[R.carrier] σ.toEquiv s) * idσ x =
      (s ⊗ₜ[R.carrier] (1 : S.alg.carrier)) * idσ x := by
    have h := congrArg idσ hmul_x
    simpa only [map_mul, idσ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, map_one] using h
  have hGmul := congrArg G hmul_σ
  rw [map_mul, map_mul, sigma2GaloisEquiv_tmul, sigma2GaloisEquiv_tmul] at hGmul
  have hf1 : σ.toEquiv s * e₁ = s * e₁ := by
    simpa [e₁] using congrArg Prod.fst hGmul
  have hf2_raw : S.inv (σ.toEquiv s) * e₂ = s * e₂ := by
    simpa [e₂] using congrArg Prod.snd hGmul
  have hf2 : σ.toEquiv s * e₂ = S.inv s * e₂ := by
    have h := congrArg S.inv hf2_raw
    rw [map_mul, map_mul, S.inv_inv] at h
    have he2_inv : S.inv e₂ = e₂ := by rw [he2_eq, map_sub, map_one, he1_inv]
    rwa [he2_inv] at h
  calc σ.toEquiv s = σ.toEquiv s * (e₁ + e₂) := by rw [he_sum, mul_one]
    _ = σ.toEquiv s * e₁ + σ.toEquiv s * e₂ := mul_add _ _ _
    _ = s * e₁ + S.inv s * e₂ := by rw [hf1, hf2]
    _ = e₁ * s + (1 - e₁) * S.inv s := by rw [he2_eq]; ring

/-- On the off-diagonal stratum `U`, every automorphism of `(S, x, L)` induces `id_S` on `S`. -/
lemma sigma2_aut_eq_id_of_offDiag {C : CSheaf} {R : CAlg} {S : Sigma2Torsor R} {x : C.obj S.alg}
    (hoff : IsOffDiag C S x) (σ : Sigma2TorsorIso S S)
    (hpt : C.map σ.toAlgHomC x = x) :
    ∀ s : S.alg.carrier, σ.toEquiv s = s := by
  obtain ⟨e, he_sq, _, hσ⟩ := sigma2_aut_formula σ
  have he1 : e = 1 := by
    by_contra hne
    have hspan_ne : Ideal.span ({e} : Set S.alg.carrier) ≠ ⊤ := by
      intro htop
      have h1 : (1 : S.alg.carrier) ∈ Ideal.span ({e} : Set S.alg.carrier) := by rw [htop]; trivial
      rw [Ideal.mem_span_singleton] at h1
      obtain ⟨r, hr⟩ := h1
      have : e = 1 := by
        calc e = e * 1 := (mul_one e).symm
          _ = e * (e * r) := by rw [hr]
          _ = (e * e) * r := (mul_assoc _ _ _).symm
          _ = e * r := by rw [he_sq]
          _ = 1 := hr.symm
      exact hne this
    obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal _ hspan_ne
    let : Field (S.alg.carrier ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let φ : S.alg.carrier →ₐ[ℂ] (S.alg.carrier ⧸ 𝔪) :=
      { toRingHom := Ideal.Quotient.mk 𝔪
        commutes' := fun _ => rfl }
    have hφe : φ e = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hle (Ideal.subset_span rfl))
    have hcomp : φ.comp σ.toAlgHomC = φ.comp S.invC := by
      ext s
      change φ (σ.toEquiv s) = φ (S.inv s)
      rw [hσ s, map_add, map_mul, map_mul, map_sub, map_one, hφe]
      simp
    have hcontr : C.map (S := CAlg.of (S.alg.carrier ⧸ 𝔪)) φ x =
        C.map (S := CAlg.of (S.alg.carrier ⧸ 𝔪)) (φ.comp S.invC) x := by
      calc C.map (S := CAlg.of (S.alg.carrier ⧸ 𝔪)) φ x
          = C.map (S := CAlg.of (S.alg.carrier ⧸ 𝔪)) φ (C.map σ.toAlgHomC x) := by rw [hpt]
        _ = C.map (S := CAlg.of (S.alg.carrier ⧸ 𝔪)) (φ.comp σ.toAlgHomC) x :=
            (C.map_comp _ _ _).symm
        _ = C.map (S := CAlg.of (S.alg.carrier ⧸ 𝔪)) (φ.comp S.invC) x := by rw [hcomp]
    exact hoff (S.alg.carrier ⧸ 𝔪) φ hcontr
  intro s; rw [hσ s, he1]; ring

/-- Classification of `Σ₂`-torsors over a field `K / ℂ`: either `S` is a field, or
`S ≃ₐ[K] K × K` intertwining `S.inv` with `Prod.swap`. -/
lemma sigma2_over_field_cases {K : Type} [Field K] [Algebra ℂ K] (S : Sigma2Torsor (CAlg.of K)) :
    letI : Algebra K S.alg.carrier := S.structMap.toRingHom.toAlgebra
    IsField S.alg.carrier ∨
      ∃ e : S.alg.carrier ≃ₐ[K] (K × K),
        ∀ s : S.alg.carrier, e (S.inv s) = ((e s).2, (e s).1) := by
  let : Algebra K S.alg.carrier := S.structMap.toRingHom.toAlgebra
  have : Module.FaithfullyFlat K S.alg.carrier := S.faithfullyFlat
  let fK : K →ₐ[ℂ] S.alg.carrier := S.structMap
  have hfK_inv : ∀ c : K, S.inv (fK c) = fK c := fun c =>
    @AlgEquiv.commutes (CAlg.of K).carrier S.alg.carrier S.alg.carrier _ _ _
      S.structMap.toRingHom.toAlgebra S.structMap.toRingHom.toAlgebra S.inv c
  have hfK_inj : Function.Injective fK := sigma2_structMap_injective S
  have hnt : Nontrivial S.alg.carrier := by
    obtain ⟨𝔮, _⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := K)
      (B := S.alg.carrier) ⟨⊥, Ideal.isPrime_bot⟩
    exact ⟨⟨0, 1, fun h => 𝔮.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h ▸ 𝔮.asIdeal.zero_mem)
      isUnit_one)⟩⟩
  obtain ⟨𝔪, hmax⟩ := Ideal.exists_maximal S.alg.carrier
  by_cases hbot : 𝔪 = ⊥
  · left
    have hbot_max : (⊥ : Ideal S.alg.carrier).IsMaximal := hbot ▸ hmax
    let : Field (S.alg.carrier ⧸ (⊥ : Ideal S.alg.carrier)) :=
      Ideal.Quotient.field (⊥ : Ideal S.alg.carrier)
    let eqQ := RingEquiv.quotientBot S.alg.carrier
    exact
      { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {a} ha => by
          have ha' : eqQ.symm a ≠ 0 :=
            fun h0 => ha (eqQ.symm.injective (h0.trans (map_zero _).symm))
          refine ⟨eqQ (eqQ.symm a)⁻¹, ?_⟩
          calc a * eqQ (eqQ.symm a)⁻¹
              = eqQ (eqQ.symm a) * eqQ (eqQ.symm a)⁻¹ := by rw [eqQ.apply_symm_apply]
            _ = eqQ (eqQ.symm a * (eqQ.symm a)⁻¹) := (map_mul eqQ _ _).symm
            _ = eqQ 1 := by rw [mul_inv_cancel₀ ha']
            _ = 1 := map_one eqQ }
  · right
    have hex_z : ∃ z : S.alg.carrier, z ∈ 𝔪 ∧ z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot (le_antisymm (fun x hx => hall x hx) bot_le)
    obtain ⟨z, hz_mem, hz_ne⟩ := hex_z
    have hfix_sum : S.inv (z + S.inv z) = z + S.inv z := by
      rw [map_add, S.inv_inv, add_comm]
    have hfix_mul : S.inv (z * S.inv z) = z * S.inv z := by
      rw [map_mul, S.inv_inv, mul_comm]
    obtain ⟨(c₁ : K), hc₁⟩ := (sigma2_inv_fixed_iff S (z + S.inv z)).mp hfix_sum
    obtain ⟨(c₀ : K), hc₀⟩ := (sigma2_inv_fixed_iff S (z * S.inv z)).mp hfix_mul
    have hc₁' : fK c₁ = z + S.inv z := hc₁
    have hc₀' : fK c₀ = z * S.inv z := hc₀
    have hc₀_zero : c₀ = 0 := by
      by_contra hne
      have hmem : fK c₀ ∈ 𝔪 := by rw [hc₀']; exact 𝔪.mul_mem_right _ hz_mem
      have hu : IsUnit (fK c₀) := (IsUnit.mk0 c₀ hne).map fK.toRingHom
      exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 hmem hu)
    have hz_mul : z * S.inv z = 0 := by rw [← hc₀', hc₀_zero, map_zero]
    have hc₁_ne : c₁ ≠ 0 := by
      intro hc₁0
      have hτz : S.inv z = -z := by
        have : z + S.inv z = 0 := by rw [← hc₁', hc₁0, map_zero]
        exact eq_neg_of_add_eq_zero_right this
      have hτz_mem : S.inv z ∈ 𝔪 := by rw [hτz]; exact 𝔪.neg_mem hz_mem
      have hkill : ∀ s : S.alg.carrier, z * (s - S.inv s) = 0 := by
        intro s
        have hfix : S.inv (z * s + S.inv (z * s)) = z * s + S.inv (z * s) := by
          rw [map_add, S.inv_inv, add_comm]
        obtain ⟨(c : K), hc⟩ := (sigma2_inv_fixed_iff S _).mp hfix
        have hc' : fK c = z * s + S.inv (z * s) := hc
        have hmem_c : fK c ∈ 𝔪 := by
          rw [hc']
          refine 𝔪.add_mem (𝔪.mul_mem_right s hz_mem) ?_
          rw [map_mul, hτz]
          exact 𝔪.mul_mem_right _ (𝔪.neg_mem hz_mem)
        have hc0 : c = 0 := by
          by_contra hne
          exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 hmem_c
            ((IsUnit.mk0 c hne).map fK.toRingHom))
        have hsum0 : z * s + S.inv (z * s) = 0 := by rw [← hc', hc0, map_zero]
        rw [map_mul, hτz] at hsum0
        linear_combination hsum0
      obtain ⟨m, a, b, hab1, hab0⟩ := exists_galois_partition S
      have hz0 : z = 0 := by
        calc z = z * (1 - 0) := by ring
          _ = z * (∑ i, a i * b i - ∑ i, a i * S.inv (b i)) := by rw [hab1, hab0]
          _ = ∑ i, a i * (z * (b i - S.inv (b i))) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hkill (b i), mul_zero]
      exact hz_ne hz0
    let e : S.alg.carrier := fK c₁⁻¹ * z
    have he_add : e + S.inv e = 1 := by
      have : S.inv e = fK c₁⁻¹ * S.inv z := by
        rw [map_mul, hfK_inv c₁⁻¹]
      rw [this, ← mul_add, ← hc₁', ← map_mul, inv_mul_cancel₀ hc₁_ne, map_one]
    have he_mul : e * S.inv e = 0 := by
      have : S.inv e = fK c₁⁻¹ * S.inv z := by
        rw [map_mul, hfK_inv c₁⁻¹]
      rw [this]
      calc fK c₁⁻¹ * z * (fK c₁⁻¹ * S.inv z)
          = (fK c₁⁻¹ * fK c₁⁻¹) * (z * S.inv z) := by ring
        _ = 0 := by rw [hz_mul, mul_zero]
    have he_sq : e * e = e := by
      have h1 : e * (e + S.inv e) = e := by rw [he_add, mul_one]
      rw [mul_add, he_mul, add_zero] at h1; exact h1
    have hτe_sq : S.inv e * S.inv e = S.inv e := by
      rw [← map_mul, he_sq]
    have hcoord : ∀ s : S.alg.carrier,
        ∃! p : K × K, fK p.1 * e + fK p.2 * S.inv e = s := by
      intro s
      have hf1 : S.inv (s * e + S.inv (s * e)) = s * e + S.inv (s * e) := by
        rw [map_add, S.inv_inv, add_comm]
      have hf2 : S.inv (s * S.inv e + S.inv (s * S.inv e)) =
          s * S.inv e + S.inv (s * S.inv e) := by
        rw [map_add, S.inv_inv, add_comm]
      obtain ⟨(α : K), hα⟩ := (sigma2_inv_fixed_iff S _).mp hf1
      obtain ⟨(β : K), hβ⟩ := (sigma2_inv_fixed_iff S _).mp hf2
      have hα' : fK α = s * e + S.inv (s * e) := hα
      have hβ' : fK β = s * S.inv e + S.inv (s * S.inv e) := hβ
      refine ⟨(α, β), ?_, ?_⟩
      · dsimp only
        have hαe : fK α * e = s * e := by
          rw [hα', add_mul, map_mul S.inv, mul_assoc, he_sq, mul_assoc, mul_comm (S.inv e) e,
            he_mul, mul_zero, add_zero]
        have hβe : fK β * S.inv e = s * S.inv e := by
          rw [hβ', add_mul, map_mul S.inv s (S.inv e), S.inv_inv, mul_assoc, hτe_sq, mul_assoc,
            he_mul, mul_zero, add_zero]
        rw [hαe, hβe, ← mul_add, he_add, mul_one]
      · rintro ⟨α', β'⟩ hp
        dsimp only at hp
        have h1 : fK α' * e = s * e := by
          rw [← hp, add_mul, mul_assoc, he_sq, mul_assoc, mul_comm (S.inv e) e, he_mul, mul_zero,
            add_zero]
        have h2 : fK β' * S.inv e = s * S.inv e := by
          rw [← hp, add_mul, mul_assoc, he_mul, mul_zero, zero_add, mul_assoc, hτe_sq]
        have hα1 : fK α' = s * e + S.inv (s * e) := by
          calc fK α' = fK α' * (e + S.inv e) := by rw [he_add, mul_one]
            _ = fK α' * e + fK α' * S.inv e := mul_add _ _ _
            _ = s * e + S.inv (fK α' * e) := by
                rw [map_mul S.inv (fK α') e, hfK_inv α', h1]
            _ = s * e + S.inv (s * e) := by rw [h1]
        have hβ1 : fK β' = s * S.inv e + S.inv (s * S.inv e) := by
          calc fK β' = fK β' * (S.inv e + e) := by
                rw [add_comm, he_add, mul_one]
            _ = fK β' * S.inv e + fK β' * e := mul_add _ _ _
            _ = s * S.inv e + S.inv (fK β' * S.inv e) := by
                rw [map_mul S.inv (fK β') (S.inv e), hfK_inv β', S.inv_inv, h2]
            _ = s * S.inv e + S.inv (s * S.inv e) := by rw [h2]
        exact Prod.ext (hfK_inj (hα1.trans hα'.symm)) (hfK_inj (hβ1.trans hβ'.symm))
    let invFun : K × K → S.alg.carrier := fun p =>
      fK p.1 * e + fK p.2 * S.inv e
    have hinv_hom : invFun (1, 1) = 1 ∧
        (∀ p q, invFun (p * q) = invFun p * invFun q) ∧
        (∀ p q, invFun (p + q) = invFun p + invFun q) := by
      refine ⟨by dsimp only [invFun]; rw [map_one, one_mul, one_mul, he_add],
        fun p q => ?_, fun p q => ?_⟩
      · dsimp only [invFun]
        rw [Prod.fst_mul, Prod.snd_mul, map_mul fK, map_mul fK]
        calc fK p.1 * fK q.1 * e + fK p.2 * fK q.2 * S.inv e
            = fK p.1 * fK q.1 * (e * e) + fK p.1 * fK q.2 * (e * S.inv e) +
              fK p.2 * fK q.1 * (e * S.inv e) + fK p.2 * fK q.2 * (S.inv e * S.inv e) := by
              rw [he_sq, he_mul, hτe_sq]; ring
          _ = (fK p.1 * e + fK p.2 * S.inv e) * (fK q.1 * e + fK q.2 * S.inv e) := by ring
      · dsimp only [invFun]
        rw [Prod.fst_add, Prod.snd_add, map_add fK, map_add fK]; ring
    let invAlg : (K × K) →ₐ[K] S.alg.carrier :=
      { toFun := invFun
        map_one' := hinv_hom.1
        map_mul' := hinv_hom.2.1
        map_zero' := by
          dsimp only [invFun]
          rw [Prod.fst_zero, Prod.snd_zero, map_zero, zero_mul, zero_mul, add_zero]
        map_add' := hinv_hom.2.2
        commutes' := fun c => by
          change fK c * e + fK c * S.inv e = fK c
          rw [← mul_add, he_add, mul_one] }
    have hbij : Function.Bijective invAlg :=
      ⟨fun p q hpq => ((hcoord (invFun q)).unique hpq rfl),
       fun s => let ⟨p, hp, _⟩ := hcoord s; ⟨p, hp⟩⟩
    let eqv : S.alg.carrier ≃ₐ[K] (K × K) := (AlgEquiv.ofBijective invAlg hbij).symm
    refine ⟨eqv, fun s => ?_⟩
    apply (AlgEquiv.ofBijective invAlg hbij).injective
    have hs : invAlg (eqv s) = s := (AlgEquiv.ofBijective invAlg hbij).apply_symm_apply s
    rw [(AlgEquiv.ofBijective invAlg hbij).apply_symm_apply]
    change S.inv s = invFun ((eqv s).2, (eqv s).1)
    conv_lhs => rw [← hs]
    change S.inv (fK (eqv s).1 * e + fK (eqv s).2 * S.inv e) =
      fK (eqv s).2 * e + fK (eqv s).1 * S.inv e
    rw [map_add, map_mul S.inv (fK (eqv s).1) e, map_mul S.inv (fK (eqv s).2) (S.inv e),
      hfK_inv, hfK_inv, S.inv_inv, add_comm]

/-! ### Part (1): Disjointness on Nontrivial Rings and Exhaustion on Fields -/

theorem part1_disjoint (C : CSheaf) (R : CAlg) [Nontrivial R.carrier] (ξ : Sym2GerbeObj C R) :
    ¬ (IsOffDiag C ξ.torsor ξ.pt ∧ IsOnDiag C ξ.torsor ξ.pt) := by
  rintro ⟨hoff, hon⟩
  let : Algebra R.carrier ξ.torsor.alg.carrier := ξ.torsor.structMap.toRingHom.toAlgebra
  have : Module.FaithfullyFlat R.carrier ξ.torsor.alg.carrier := ξ.torsor.faithfullyFlat
  obtain ⟨𝔪₀, hmax₀⟩ := Ideal.exists_maximal R.carrier
  obtain ⟨𝔮, _⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R.carrier)
    (B := ξ.torsor.alg.carrier) ⟨𝔪₀, hmax₀.isPrime⟩
  have hnt : Nontrivial ξ.torsor.alg.carrier :=
    ⟨⟨0, 1, fun h => 𝔮.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h ▸ 𝔮.asIdeal.zero_mem)
      isUnit_one)⟩⟩
  obtain ⟨𝔪, hmax⟩ := Ideal.exists_maximal ξ.torsor.alg.carrier
  let : Field (ξ.torsor.alg.carrier ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let φ : ξ.torsor.alg.carrier →ₐ[ℂ] (ξ.torsor.alg.carrier ⧸ 𝔪) :=
    { toRingHom := Ideal.Quotient.mk 𝔪
      commutes' := fun _ => rfl }
  apply hoff (ξ.torsor.alg.carrier ⧸ 𝔪) φ
  have hcomp := C.map_comp (R := ξ.torsor.alg) (S := ξ.torsor.alg)
    (T := CAlg.of (ξ.torsor.alg.carrier ⧸ 𝔪)) φ ξ.torsor.invC ξ.pt
  exact (hcomp.trans (congrArg (C.map (R := ξ.torsor.alg)
    (S := CAlg.of (ξ.torsor.alg.carrier ⧸ 𝔪)) φ) hon)).symm

theorem part1_field_exhaustion (C : CSheaf) (K : Type) [Field K] [Algebra ℂ K]
    (ξ : Sym2GerbeObj C (CAlg.of K)) :
    IsOffDiag C ξ.torsor ξ.pt ∨ IsOnDiag C ξ.torsor ξ.pt := by
  rcases sigma2_over_field_cases ξ.torsor with hfield | ⟨e, he_inv⟩
  · let : Field ξ.torsor.alg.carrier := hfield.toField
    by_cases hon : IsOnDiag C ξ.torsor ξ.pt
    · exact Or.inr hon
    · left
      intro L _ _ φ heq
      have hcomp := C.map_comp (R := ξ.torsor.alg) (S := ξ.torsor.alg) (T := CAlg.of L)
        φ ξ.torsor.invC ξ.pt
      have heq' : C.map (R := CAlg.of ξ.torsor.alg.carrier) (S := CAlg.of L) φ ξ.pt =
          C.map (R := CAlg.of ξ.torsor.alg.carrier) (S := CAlg.of L) φ
            (C.map ξ.torsor.invC ξ.pt) := heq.trans hcomp
      have hsame : ξ.pt = C.map ξ.torsor.invC ξ.pt :=
        C.field_inj (K := ξ.torsor.alg.carrier) (L := L) φ heq'
      exact hon hsame.symm
  · let : Algebra K ξ.torsor.alg.carrier := ξ.torsor.structMap.toRingHom.toAlgebra
    let eFun : ξ.torsor.alg.carrier ≃ (K × K) := e.toEquiv
    let KK : CAlg := CAlg.prod (CAlg.of K) (CAlg.of K)
    let eC : ξ.torsor.alg.carrier →ₐ[ℂ] KK.carrier :=
      { toRingHom := e.toRingHom
        commutes' := fun c => by
          have h1 : algebraMap ℂ ξ.torsor.alg.carrier c =
              ξ.torsor.structMap (algebraMap ℂ K c) := (ξ.torsor.structMap.commutes c).symm
          change eFun (algebraMap ℂ ξ.torsor.alg.carrier c) = algebraMap ℂ (K × K) c
          rw [h1]
          exact e.commutes (algebraMap ℂ K c) }
    let eInvC : KK.carrier →ₐ[ℂ] ξ.torsor.alg.carrier :=
      { toRingHom := e.symm.toRingHom
        commutes' := fun c => by
          change eFun.symm (algebraMap K (K × K) (algebraMap ℂ K c)) =
            algebraMap ℂ ξ.torsor.alg.carrier c
          have hc : eFun.symm (algebraMap K (K × K) (algebraMap ℂ K c)) =
              ξ.torsor.structMap (algebraMap ℂ K c) := e.symm.commutes (algebraMap ℂ K c)
          rw [hc]
          exact ξ.torsor.structMap.commutes c }
    let fstK : KK.carrier →ₐ[ℂ] (CAlg.of K).carrier :=
      AlgHom.fst ℂ (CAlg.of K).carrier (CAlg.of K).carrier
    let sndK : KK.carrier →ₐ[ℂ] (CAlg.of K).carrier :=
      AlgHom.snd ℂ (CAlg.of K).carrier (CAlg.of K).carrier
    let p₁ : ξ.torsor.alg.carrier →ₐ[ℂ] K :=
      { toRingHom := (fstK.comp eC).toRingHom, commutes' := (fstK.comp eC).commutes' }
    let p₂ : ξ.torsor.alg.carrier →ₐ[ℂ] K :=
      { toRingHom := (sndK.comp eC).toRingHom, commutes' := (sndK.comp eC).commutes' }
    have hp1_inv : p₁.comp ξ.torsor.invC = p₂ := by
      ext s; change (eFun (ξ.torsor.inv s)).1 = (eFun s).2; exact congrArg Prod.fst (he_inv s)
    have hp2_inv : p₂.comp ξ.torsor.invC = p₁ := by
      ext s; change (eFun (ξ.torsor.inv s)).2 = (eFun s).1; exact congrArg Prod.snd (he_inv s)
    by_cases hpt : C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₁ ξ.pt =
        C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₂ ξ.pt
    · right
      have he_eq : C.map (S := KK) eC (C.map ξ.torsor.invC ξ.pt) = C.map (S := KK) eC ξ.pt := by
        apply C.prod_inj (CAlg.of K) (CAlg.of K)
        apply Prod.ext
        · calc C.map (R := KK) (S := CAlg.of K) fstK
                (C.map (R := ξ.torsor.alg) (S := KK) eC (C.map ξ.torsor.invC ξ.pt))
              = C.map (R := ξ.torsor.alg) (S := CAlg.of K) (fstK.comp eC)
                  (C.map ξ.torsor.invC ξ.pt) :=
                (C.map_comp (R := ξ.torsor.alg) (S := KK) (T := CAlg.of K) fstK eC _).symm
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of K) (p₁.comp ξ.torsor.invC) ξ.pt :=
                (C.map_comp (R := ξ.torsor.alg) (S := ξ.torsor.alg) (T := CAlg.of K)
                  p₁ ξ.torsor.invC ξ.pt).symm
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₂ ξ.pt := by rw [hp1_inv]
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₁ ξ.pt := hpt.symm
            _ = C.map (R := KK) (S := CAlg.of K) fstK
                  (C.map (R := ξ.torsor.alg) (S := KK) eC ξ.pt) :=
                C.map_comp (R := ξ.torsor.alg) (S := KK) (T := CAlg.of K) fstK eC ξ.pt
        · calc C.map (R := KK) (S := CAlg.of K) sndK
                (C.map (R := ξ.torsor.alg) (S := KK) eC (C.map ξ.torsor.invC ξ.pt))
              = C.map (R := ξ.torsor.alg) (S := CAlg.of K) (sndK.comp eC)
                  (C.map ξ.torsor.invC ξ.pt) :=
                (C.map_comp (R := ξ.torsor.alg) (S := KK) (T := CAlg.of K) sndK eC _).symm
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of K) (p₂.comp ξ.torsor.invC) ξ.pt :=
                (C.map_comp (R := ξ.torsor.alg) (S := ξ.torsor.alg) (T := CAlg.of K)
                  p₂ ξ.torsor.invC ξ.pt).symm
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₁ ξ.pt := by rw [hp2_inv]
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₂ ξ.pt := hpt
            _ = C.map (R := KK) (S := CAlg.of K) sndK
                  (C.map (R := ξ.torsor.alg) (S := KK) eC ξ.pt) :=
                C.map_comp (R := ξ.torsor.alg) (S := KK) (T := CAlg.of K) sndK eC ξ.pt
      have hid : eInvC.comp eC = AlgHom.id ℂ ξ.torsor.alg.carrier := by
        ext s; exact eFun.symm_apply_apply s
      calc C.map ξ.torsor.invC ξ.pt
          = C.map (AlgHom.id ℂ ξ.torsor.alg.carrier) (C.map ξ.torsor.invC ξ.pt) :=
            (C.map_id _).symm
        _ = C.map (R := KK) eInvC (C.map (S := KK) eC (C.map ξ.torsor.invC ξ.pt)) := by
            rw [← C.map_comp (S := KK), hid]
        _ = C.map (R := KK) eInvC (C.map (S := KK) eC ξ.pt) := by rw [he_eq]
        _ = ξ.pt := by rw [← C.map_comp (S := KK), hid, C.map_id]
    · left
      intro L _ _ φ heq
      let ψ : (K × K) →ₐ[ℂ] L := φ.comp eInvC
      have hmul0 : ψ (1, 0) * ψ (0, 1) = 0 := by
        rw [← map_mul, show ((1, 0) : K × K) * (0, 1) = 0 from by ext <;> simp, map_zero]
      have hsum1 : ψ (1, 0) + ψ (0, 1) = 1 := by
        rw [← map_add, show ((1, 0) : K × K) + (0, 1) = 1 from by ext <;> simp, map_one]
      rcases mul_eq_zero.mp hmul0 with h10 | h01
      · have h01_1 : ψ (0, 1) = 1 := by rw [h10, zero_add] at hsum1; exact hsum1
        let ψ₂ : K →ₐ[ℂ] L :=
          { toFun := fun c => ψ (0, c)
            map_one' := h01_1
            map_mul' := fun a b => by
              rw [← show ((0, a) : K × K) * (0, b) = (0, a * b) from by ext <;> simp, map_mul]
            map_zero' := map_zero ψ
            map_add' := fun a b => by
              rw [← show ((0, a) : K × K) + (0, b) = (0, a + b) from by ext <;> simp, map_add]
            commutes' := fun c => by
              have hc : ψ (algebraMap ℂ K c, algebraMap ℂ K c) = algebraMap ℂ L c :=
                ψ.commutes c
              have hsplit : (algebraMap ℂ K c, algebraMap ℂ K c) =
                  (algebraMap ℂ K c, 0) + (0, algebraMap ℂ K c) := by simp
              have hzero : ψ (algebraMap ℂ K c, 0) = 0 := by
                have : (algebraMap ℂ K c, (0 : K)) = (algebraMap ℂ K c, 0) * (1, 0) := by simp
                rw [this, map_mul, h10, mul_zero]
              rw [hsplit, map_add, hzero, zero_add] at hc
              exact hc }
        have hφ_eq : φ = ψ₂.comp p₂ := by
          ext s
          have hes : s = eInvC (eFun s) := (eFun.symm_apply_apply s).symm
          conv_lhs => rw [hes]
          change ψ (eFun s) = ψ (0, (eFun s).2)
          have hsp : eFun s = ((eFun s).1, 0) + (0, (eFun s).2) := by ext <;> simp
          have hz : ψ ((eFun s).1, 0) = 0 := by
            have : ((eFun s).1, (0 : K)) = ((eFun s).1, 0) * (1, 0) := by simp
            rw [this, map_mul, h10, mul_zero]
          conv_lhs => rw [hsp]
          rw [map_add, hz, zero_add]
        have hφ_inv : φ.comp ξ.torsor.invC = ψ₂.comp p₁ := by
          rw [hφ_eq, AlgHom.comp_assoc, hp2_inv]
        have heq1 : C.map (R := CAlg.of K) (S := CAlg.of L) ψ₂
            (C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₂ ξ.pt) =
            C.map (R := CAlg.of K) (S := CAlg.of L) ψ₂
            (C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₁ ξ.pt) := by
          calc C.map (R := CAlg.of K) (S := CAlg.of L) ψ₂
                (C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₂ ξ.pt)
              = C.map (R := ξ.torsor.alg) (S := CAlg.of L) (ψ₂.comp p₂) ξ.pt :=
                (C.map_comp (R := ξ.torsor.alg) (S := CAlg.of K) (T := CAlg.of L)
                  ψ₂ p₂ ξ.pt).symm
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of L) φ ξ.pt := by rw [← hφ_eq]
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of L) (φ.comp ξ.torsor.invC) ξ.pt := heq
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of L) (ψ₂.comp p₁) ξ.pt := by rw [hφ_inv]
            _ = C.map (R := CAlg.of K) (S := CAlg.of L) ψ₂
                  (C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₁ ξ.pt) :=
                C.map_comp (R := ξ.torsor.alg) (S := CAlg.of K) (T := CAlg.of L) ψ₂ p₁ ξ.pt
        exact hpt (C.field_inj ψ₂ heq1).symm
      · have h10_1 : ψ (1, 0) = 1 := by rw [h01, add_zero] at hsum1; exact hsum1
        let ψ₁ : K →ₐ[ℂ] L :=
          { toFun := fun c => ψ (c, 0)
            map_one' := h10_1
            map_mul' := fun a b => by
              rw [← show ((a, 0) : K × K) * (b, 0) = (a * b, 0) from by ext <;> simp, map_mul]
            map_zero' := map_zero ψ
            map_add' := fun a b => by
              rw [← show ((a, 0) : K × K) + (b, 0) = (a + b, 0) from by ext <;> simp, map_add]
            commutes' := fun c => by
              have hc : ψ (algebraMap ℂ K c, algebraMap ℂ K c) = algebraMap ℂ L c :=
                ψ.commutes c
              have hsplit : (algebraMap ℂ K c, algebraMap ℂ K c) =
                  (algebraMap ℂ K c, 0) + (0, algebraMap ℂ K c) := by simp
              have hzero : ψ (0, algebraMap ℂ K c) = 0 := by
                have : ((0 : K), algebraMap ℂ K c) = (0, algebraMap ℂ K c) * (0, 1) := by simp
                rw [this, map_mul, h01, mul_zero]
              rw [hsplit, map_add, hzero, add_zero] at hc
              exact hc }
        have hφ_eq : φ = ψ₁.comp p₁ := by
          ext s
          have hes : s = eInvC (eFun s) := (eFun.symm_apply_apply s).symm
          conv_lhs => rw [hes]
          change ψ (eFun s) = ψ ((eFun s).1, 0)
          have hsp : eFun s = ((eFun s).1, 0) + (0, (eFun s).2) := by ext <;> simp
          have hz : ψ (0, (eFun s).2) = 0 := by
            have : ((0 : K), (eFun s).2) = (0, (eFun s).2) * (0, 1) := by simp
            rw [this, map_mul, h01, mul_zero]
          conv_lhs => rw [hsp]
          rw [map_add, hz, add_zero]
        have hφ_inv : φ.comp ξ.torsor.invC = ψ₁.comp p₂ := by
          rw [hφ_eq, AlgHom.comp_assoc, hp1_inv]
        have heq1 : C.map (R := CAlg.of K) (S := CAlg.of L) ψ₁
            (C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₁ ξ.pt) =
            C.map (R := CAlg.of K) (S := CAlg.of L) ψ₁
            (C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₂ ξ.pt) := by
          calc C.map (R := CAlg.of K) (S := CAlg.of L) ψ₁
                (C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₁ ξ.pt)
              = C.map (R := ξ.torsor.alg) (S := CAlg.of L) (ψ₁.comp p₁) ξ.pt :=
                (C.map_comp (R := ξ.torsor.alg) (S := CAlg.of K) (T := CAlg.of L)
                  ψ₁ p₁ ξ.pt).symm
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of L) φ ξ.pt := by rw [← hφ_eq]
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of L) (φ.comp ξ.torsor.invC) ξ.pt := heq
            _ = C.map (R := ξ.torsor.alg) (S := CAlg.of L) (ψ₁.comp p₂) ξ.pt := by rw [hφ_inv]
            _ = C.map (R := CAlg.of K) (S := CAlg.of L) ψ₁
                  (C.map (R := ξ.torsor.alg) (S := CAlg.of K) p₂ ξ.pt) :=
                C.map_comp (R := ξ.torsor.alg) (S := CAlg.of K) (T := CAlg.of L) ψ₁ p₂ ξ.pt
        exact hpt (C.field_inj ψ₁ heq1)

/-! ### Section 2: `LineBundle` Automorphisms (`Aut_S(L) ≃* Sˣ`) and Open Stratum Inertia -/

lemma localization_exists_mk {R : Type} [CommRing R] (M : Submonoid R) (u : Localization M) :
    ∃ (a : R) (s : M), Localization.mk a s = u := by
  induction u using Localization.induction_on with
  | H p => exact ⟨p.1, p.2, rfl⟩

lemma localizedModule_exists_mk {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) (z : LocalizedModule S M) :
    ∃ (m : M) (s : S), LocalizedModule.mk m s = z := by
  induction z using LocalizedModule.induction_on with
  | h m s => exact ⟨m, s, rfl⟩

/-- The trivial line bundle `S` over `S : CAlg`. -/
def trivLineBundle (S : CAlg) : LineBundle S where
  carrier := S.carrier
  addCommGroup := inferInstance
  module := inferInstance
  locallyFreeRankOne := by
    refine ⟨1, fun _ => (1 : S.carrier),
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨(0 : Fin 1), rfl⟩) isUnit_one, fun _ => ?_⟩
    let M := Submonoid.powers (1 : S.carrier)
    have hM1 : ∀ y : M, (y : S.carrier) = 1 := fun y => by
      obtain ⟨k, hk⟩ := y.2; exact hk.symm.trans (one_pow k)
    let toF : LocalizedModule M S.carrier →ₗ[Localization.Away (1 : S.carrier)]
        Localization.Away (1 : S.carrier) :=
      { toFun := LocalizedModule.lift M
          (Algebra.linearMap S.carrier (Localization.Away (1 : S.carrier)))
          (fun y => by
            rw [hM1 y, map_one]; exact isUnit_one)
        map_add' := map_add _
        map_smul' := fun r x => by
          induction r using Localization.induction_on with
          | H p =>
            rcases p with ⟨a, s⟩
            induction x using LocalizedModule.induction_on with
            | h m t =>
              have hs : Localization.mk a s =
                  algebraMap S.carrier (Localization.Away (1 : S.carrier)) a := by
                rw [← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff]
                exact Localization.r_of_eq (by dsimp; rw [hM1 s, one_mul])
              have ht : LocalizedModule.mk m t = LocalizedModule.mk m (1 : M) := by
                rw [LocalizedModule.mk_eq]
                exact ⟨1, by simp [Submonoid.smul_def, hM1 t]⟩
              rw [hs, ht]
              change LocalizedModule.lift M
                  (Algebra.linearMap S.carrier (Localization.Away (1 : S.carrier))) _
                  (Localization.mk a 1 • LocalizedModule.mk m 1) =
                algebraMap S.carrier (Localization.Away (1 : S.carrier)) a *
                  LocalizedModule.lift M
                    (Algebra.linearMap S.carrier (Localization.Away (1 : S.carrier))) _
                    (LocalizedModule.mk m 1)
              rw [LocalizedModule.mk_smul_mk, mul_one, LocalizedModule.lift_mk,
                LocalizedModule.lift_mk]
              simp }
    let fromF : Localization.Away (1 : S.carrier) →ₗ[Localization.Away (1 : S.carrier)]
        LocalizedModule M S.carrier :=
      { toFun := fun r => r • LocalizedModule.mk (S := M) (1 : S.carrier) 1
        map_add' := fun r₁ r₂ => add_smul r₁ r₂ _
        map_smul' := fun r₁ r₂ => mul_smul r₁ r₂ _ }
    refine ⟨LinearEquiv.ofLinearMap toF fromF
      (LinearMap.ext fun r => by
        induction r using Localization.induction_on with
        | H p =>
          rcases p with ⟨a, s⟩
          have hs : Localization.mk a s =
              algebraMap S.carrier (Localization.Away (1 : S.carrier)) a := by
            rw [← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff]
            exact Localization.r_of_eq (by dsimp; rw [hM1 s, one_mul])
          rw [hs]
          dsimp only [LinearMap.comp_apply, LinearMap.id_apply, fromF]
          change toF (Localization.mk a (1 : M) •
              LocalizedModule.mk (S := M) (1 : S.carrier) 1) =
            algebraMap S.carrier (Localization.Away (1 : S.carrier)) a
          rw [LocalizedModule.mk_smul_mk, mul_one, smul_eq_mul, mul_one]
          dsimp only [toF, LinearMap.coe_mk, AddHom.coe_mk]
          rw [LocalizedModule.lift_mk_one, Algebra.linearMap_apply])
      (LinearMap.ext fun x => by
        induction x using LocalizedModule.induction_on with
        | h m t =>
          have ht : LocalizedModule.mk m t = LocalizedModule.mk m (1 : M) := by
            rw [LocalizedModule.mk_eq]; exact ⟨1, by simp [Submonoid.smul_def, hM1 t]⟩
          rw [ht]
          change (toF (LocalizedModule.mk m 1)) • LocalizedModule.mk (S := M) (1 : S.carrier) 1 =
            LocalizedModule.mk m 1
          have hval : toF (LocalizedModule.mk m (1 : M)) = Localization.mk m (1 : M) := by
            dsimp only [toF, LinearMap.coe_mk, AddHom.coe_mk]
            rw [LocalizedModule.lift_mk_one, Algebra.linearMap_apply,
              Localization.mk_one_eq_algebraMap]
          rw [hval, LocalizedModule.mk_smul_mk, smul_eq_mul, mul_one, mul_one])⟩

/-- Every `S`-linear endomorphism of `L : LineBundle S` is multiplication by a unique scalar
`u ∈ S`, hence `Aut_S(L) ≃* Sˣ`. -/
lemma lineBundle_end_exists_unique {S : CAlg} (L : LineBundle S)
    (φ : L.carrier →ₗ[S.carrier] L.carrier) :
    ∃! u : S.carrier, ∀ m : L.carrier, φ m = u • m := by
  obtain ⟨n, f, hf_top, hloc⟩ := L.locallyFreeRankOne
  have hloc_map : ∀ i : Fin n, ∃ u : Localization.Away (f i),
      ∀ m : L.carrier,
        LocalizedModule.mk (S := Submonoid.powers (f i)) (φ m) 1 =
          u • LocalizedModule.mk (S := Submonoid.powers (f i)) m 1 := by
    intro i
    obtain ⟨e⟩ := hloc i
    let φi_base := IsLocalizedModule.map (Submonoid.powers (f i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) L.carrier)
      (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) L.carrier) φ
    have hφi_mk : ∀ (m : L.carrier) (t : Submonoid.powers (f i)),
        φi_base (LocalizedModule.mk m t) = LocalizedModule.mk (φ m) t :=
      IsLocalizedModule.map_LocalizedModules (Submonoid.powers (f i)) φ
    let φi : LocalizedModule (Submonoid.powers (f i)) L.carrier →ₗ[Localization.Away (f i)]
        LocalizedModule (Submonoid.powers (f i)) L.carrier :=
      { toFun := φi_base
        map_add' := map_add φi_base
        map_smul' := fun r z => by
          induction r using Localization.induction_on with
          | H p =>
            rcases p with ⟨a, s⟩
            induction z using LocalizedModule.induction_on with
            | h m t =>
              change φi_base (Localization.mk a s • LocalizedModule.mk m t) =
                Localization.mk a s • φi_base (LocalizedModule.mk m t)
              rw [LocalizedModule.mk_smul_mk, hφi_mk, hφi_mk, map_smul,
                LocalizedModule.mk_smul_mk] }
    let u : Localization.Away (f i) := e (φi (e.symm 1))
    refine ⟨u, fun m => ?_⟩
    have hlin : ∀ z : LocalizedModule (Submonoid.powers (f i)) L.carrier,
        φi z = u • z := by
      intro z
      have hz : z = (e z) • e.symm 1 := by
        apply e.injective; simp
      conv_lhs => rw [hz, map_smul]
      have h1 : φi (e.symm 1) = u • e.symm 1 := by
        apply e.injective; simp [u]
      rw [h1, smul_comm, ← hz]
    have hm := hlin (LocalizedModule.mk m 1)
    simpa [φi, hφi_mk] using hm
  -- Extract raw numerators/exponents: `u i = a i / (f i)^(k i)`
  have hraw : ∀ i : Fin n, ∃ (a : S.carrier) (k : ℕ),
      ∀ m : L.carrier,
        LocalizedModule.mk (S := Submonoid.powers (f i)) (φ m) 1 =
          Localization.mk a (⟨(f i) ^ k, k, rfl⟩ : Submonoid.powers (f i)) •
            LocalizedModule.mk (S := Submonoid.powers (f i)) m 1 := by
    intro i
    obtain ⟨u, hu⟩ := hloc_map i
    obtain ⟨a, s, hs⟩ := localization_exists_mk (Submonoid.powers (f i)) u
    obtain ⟨k, hk⟩ := s.2
    refine ⟨a, k, fun m => ?_⟩
    have hseq : s = (⟨(f i) ^ k, k, rfl⟩ : Submonoid.powers (f i)) := Subtype.ext hk.symm
    rw [hu m, ← hs, hseq]
  let aRaw : Fin n → S.carrier := fun i => Classical.choose (hraw i)
  let kRaw : Fin n → ℕ := fun i => Classical.choose (Classical.choose_spec (hraw i))
  have haRaw : ∀ (i : Fin n) (m : L.carrier),
      LocalizedModule.mk (S := Submonoid.powers (f i)) (φ m) 1 =
        Localization.mk (aRaw i) (⟨(f i) ^ (kRaw i), kRaw i, rfl⟩ : Submonoid.powers (f i)) •
          LocalizedModule.mk (S := Submonoid.powers (f i)) m 1 :=
    fun i => Classical.choose_spec (Classical.choose_spec (hraw i))
  -- Faithful check: if `r • m = 0` for all `m ∈ L`, then `r = 0` in `S`.
  have hfaith : ∀ r : S.carrier, (∀ m : L.carrier, r • m = 0) → r = 0 := by
    intro r hr
    have hkill_i : ∀ i : Fin n, ∃ t : ℕ, (f i) ^ t * r = 0 := by
      intro i
      obtain ⟨e⟩ := hloc i
      obtain ⟨m, s, hms⟩ := localizedModule_exists_mk (Submonoid.powers (f i)) (e.symm 1)
      have hr0 : algebraMap S.carrier (Localization.Away (f i)) r • e.symm 1 = 0 := by
        rw [← hms]
        change Localization.mk r 1 • LocalizedModule.mk m s = 0
        rw [LocalizedModule.mk_smul_mk, hr m, one_mul]
        exact LocalizedModule.zero_mk _
      have hr1 : algebraMap S.carrier (Localization.Away (f i)) r = 0 := by
        have := congrArg e hr0
        rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one, map_zero] at this
        exact this
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_zero 1,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hr1
      obtain ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩ := hr1
      refine ⟨t, ?_⟩
      simpa using ht
    let tRaw : Fin n → ℕ := fun i => Classical.choose (hkill_i i)
    let T := Finset.univ.sup tRaw
    obtain ⟨c, hc⟩ := exists_sum_eq_one_of_span_eq_top (ideal_span_pow_eq_top hf_top T)
    calc r = (∑ i : Fin n, c i * (f i) ^ T) * r := by rw [hc, one_mul]
      _ = ∑ i : Fin n, c i * ((f i) ^ (T - tRaw i) * ((f i) ^ (tRaw i) * r)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hle : tRaw i ≤ T := Finset.le_sup (Finset.mem_univ i)
          have hp : (f i) ^ (T - tRaw i) * (f i) ^ (tRaw i) = (f i) ^ T := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          calc c i * (f i) ^ T * r
              = c i * ((f i) ^ (T - tRaw i) * (f i) ^ (tRaw i)) * r := by rw [hp]
            _ = c i * ((f i) ^ (T - tRaw i) * ((f i) ^ (tRaw i) * r)) := by ring
      _ = 0 := Finset.sum_eq_zero fun i _ => by
          rw [Classical.choose_spec (hkill_i i), mul_zero, mul_zero]
  -- On overlaps `D(f i * f j)`, `aRaw i / f_i^{k_i}` and `aRaw j / f_j^{k_j}` agree:
  -- there exists `d i j` with `(f i * f j)^(d i j) * (f_j^{k_j} a_i - f_i^{k_i} a_j) = 0`.
  have hoverlap : ∀ i j : Fin n, ∃ d : ℕ,
      (f i) ^ d * (f j) ^ d * ((f j) ^ (kRaw j) * aRaw i - (f i) ^ (kRaw i) * aRaw j) = 0 := by
    intro i j
    -- Pick a generator `m₀` on `D(f i)` and check `φ m₀` on `D(f i)` and `D(f j)`:
    have hact : ∀ m : L.carrier, ∃ t : ℕ,
        ((f i) ^ t * (f j) ^ t * ((f j) ^ (kRaw j) * aRaw i - (f i) ^ (kRaw i) * aRaw j)) • m =
          0 := by
      intro m
      have hi := haRaw i m
      rw [LocalizedModule.mk_smul_mk, mul_one, LocalizedModule.mk_eq] at hi
      obtain ⟨⟨_, ⟨t₁, rfl⟩⟩, ht₁⟩ := hi
      have hj := haRaw j m
      rw [LocalizedModule.mk_smul_mk, mul_one, LocalizedModule.mk_eq] at hj
      obtain ⟨⟨_, ⟨t₂, rfl⟩⟩, ht₂⟩ := hj
      refine ⟨max t₁ t₂, ?_⟩
      have h1 : ((f i) ^ (max t₁ t₂) * (f i) ^ (kRaw i)) • φ m =
          ((f i) ^ (max t₁ t₂) * aRaw i) • m := by
        have hle : t₁ ≤ max t₁ t₂ := le_max_left _ _
        have := congrArg ((f i) ^ (max t₁ t₂ - t₁) • ·) ht₁
        simp only [Submonoid.smul_def, ← mul_smul] at this
        have hp : (f i) ^ (max t₁ t₂ - t₁) * (f i) ^ t₁ = (f i) ^ (max t₁ t₂) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [← mul_assoc, hp, ← mul_assoc, hp, Submonoid.coe_one, one_mul] at this
        exact this
      have h2 : ((f j) ^ (max t₁ t₂) * (f j) ^ (kRaw j)) • φ m =
          ((f j) ^ (max t₁ t₂) * aRaw j) • m := by
        have hle : t₂ ≤ max t₁ t₂ := le_max_right _ _
        have := congrArg ((f j) ^ (max t₁ t₂ - t₂) • ·) ht₂
        simp only [Submonoid.smul_def, ← mul_smul] at this
        have hp : (f j) ^ (max t₁ t₂ - t₂) * (f j) ^ t₂ = (f j) ^ (max t₁ t₂) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [← mul_assoc, hp, ← mul_assoc, hp, Submonoid.coe_one, one_mul] at this
        exact this
      have hsub1 : ((f i) ^ (max t₁ t₂) * (f j) ^ (max t₁ t₂) *
          ((f j) ^ (kRaw j) * aRaw i)) • m =
          ((f i) ^ (max t₁ t₂) * (f j) ^ (max t₁ t₂) *
            ((f i) ^ (kRaw i) * (f j) ^ (kRaw j))) • φ m := by
        have := congrArg (((f j) ^ (max t₁ t₂) * (f j) ^ (kRaw j)) • ·) h1
        simp only [← mul_smul] at this
        convert this.symm using 2 <;> ring
      have hsub2 : ((f i) ^ (max t₁ t₂) * (f j) ^ (max t₁ t₂) *
          ((f i) ^ (kRaw i) * aRaw j)) • m =
          ((f i) ^ (max t₁ t₂) * (f j) ^ (max t₁ t₂) *
            ((f i) ^ (kRaw i) * (f j) ^ (kRaw j))) • φ m := by
        have := congrArg (((f i) ^ (max t₁ t₂) * (f i) ^ (kRaw i)) • ·) h2
        simp only [← mul_smul] at this
        convert this.symm using 2 <;> ring
      rw [mul_sub, sub_smul, hsub1, hsub2, sub_self]
    -- Use local rank-1 generators on each `D(f l)` to get a uniform exponent `d`:
    have hkill_l : ∀ l : Fin n, ∃ t : ℕ,
        (f l) ^ t * ((f i) ^ t * (f j) ^ t *
          ((f j) ^ (kRaw j) * aRaw i - (f i) ^ (kRaw i) * aRaw j)) = 0 := by
      intro l
      obtain ⟨e⟩ := hloc l
      obtain ⟨m₀, s₀, hm₀⟩ := localizedModule_exists_mk (Submonoid.powers (f l)) (e.symm 1)
      obtain ⟨t₁, ht₁⟩ := hact m₀
      set δ := (f i) ^ t₁ * (f j) ^ t₁ * ((f j) ^ (kRaw j) * aRaw i - (f i) ^ (kRaw i) * aRaw j)
      have hδ0 : algebraMap S.carrier (Localization.Away (f l)) δ • e.symm 1 = 0 := by
        rw [← hm₀]
        change Localization.mk δ 1 • LocalizedModule.mk m₀ s₀ = 0
        rw [LocalizedModule.mk_smul_mk, ht₁, one_mul]
        exact LocalizedModule.zero_mk _
      have hδ1 : algebraMap S.carrier (Localization.Away (f l)) δ = 0 := by
        have := congrArg e hδ0
        rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one, map_zero] at this
        exact this
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_zero 1,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hδ1
      obtain ⟨⟨_, ⟨t₂, rfl⟩⟩, ht₂⟩ := hδ1
      refine ⟨max t₁ t₂, ?_⟩
      have hle1 : t₁ ≤ max t₁ t₂ := le_max_left _ _
      have hle2 : t₂ ≤ max t₁ t₂ := le_max_right _ _
      have h0 : (f l) ^ t₂ * δ = 0 := by simpa using ht₂
      calc (f l) ^ (max t₁ t₂) * ((f i) ^ (max t₁ t₂) * (f j) ^ (max t₁ t₂) *
            ((f j) ^ (kRaw j) * aRaw i - (f i) ^ (kRaw i) * aRaw j))
          = (f l) ^ (max t₁ t₂ - t₂) * (f i) ^ (max t₁ t₂ - t₁) * (f j) ^ (max t₁ t₂ - t₁) *
            ((f l) ^ t₂ * δ) := by
            dsimp only [δ]
            have p1 : (f l) ^ (max t₁ t₂ - t₂) * (f l) ^ t₂ = (f l) ^ (max t₁ t₂) := by
              rw [← pow_add, Nat.sub_add_cancel hle2]
            have p2 : (f i) ^ (max t₁ t₂ - t₁) * (f i) ^ t₁ = (f i) ^ (max t₁ t₂) := by
              rw [← pow_add, Nat.sub_add_cancel hle1]
            have p3 : (f j) ^ (max t₁ t₂ - t₁) * (f j) ^ t₁ = (f j) ^ (max t₁ t₂) := by
              rw [← pow_add, Nat.sub_add_cancel hle1]
            rw [← p1, ← p2, ← p3]; ring
        _ = 0 := by rw [h0, mul_zero]
    let tL : Fin n → ℕ := fun l => Classical.choose (hkill_l l)
    let D := Finset.univ.sup tL
    refine ⟨D, ?_⟩
    obtain ⟨c, hc⟩ := exists_sum_eq_one_of_span_eq_top (ideal_span_pow_eq_top hf_top D)
    set Δ := (f i) ^ D * (f j) ^ D * ((f j) ^ (kRaw j) * aRaw i - (f i) ^ (kRaw i) * aRaw j)
    calc Δ = (∑ l : Fin n, c l * (f l) ^ D) * Δ := by rw [hc, one_mul]
      _ = ∑ l : Fin n, c l * ((f l) ^ D * Δ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := Finset.sum_eq_zero fun l _ => by
          have hle : tL l ≤ D := Finset.le_sup (Finset.mem_univ l)
          have h0 := Classical.choose_spec (hkill_l l)
          have hmul : (f l) ^ D * Δ =
              (f l) ^ (D - tL l) * (f i) ^ (D - tL l) * (f j) ^ (D - tL l) *
                ((f l) ^ (tL l) * ((f i) ^ (tL l) * (f j) ^ (tL l) *
                  ((f j) ^ (kRaw j) * aRaw i - (f i) ^ (kRaw i) * aRaw j))) := by
            dsimp only [Δ]
            have p1 : (f l) ^ (D - tL l) * (f l) ^ (tL l) = (f l) ^ D := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            have p2 : (f i) ^ (D - tL l) * (f i) ^ (tL l) = (f i) ^ D := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            have p3 : (f j) ^ (D - tL l) * (f j) ^ (tL l) = (f j) ^ D := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            rw [← p1, ← p2, ← p3]; ring
          rw [hmul, h0, mul_zero, mul_zero]
  let dRaw : Fin n × Fin n → ℕ := fun p => Classical.choose (hoverlap p.1 p.2)
  let K := max (Finset.univ.sup kRaw) (Finset.univ.sup dRaw)
  let b : Fin n → S.carrier := fun i => (f i) ^ (K - kRaw i) * aRaw i
  have hb_compat : ∀ i j : Fin n,
      (f j) ^ (2 * K) * ((f i) ^ K * b i) = (f i) ^ (2 * K) * ((f j) ^ K * b j) := by
    intro i j
    have hki : kRaw i ≤ K := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _)
    have hkj : kRaw j ≤ K := le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_left _ _)
    have hdij : dRaw (i, j) ≤ K :=
      le_trans (Finset.le_sup (Finset.mem_univ (i, j))) (le_max_right _ _)
    have h0 := Classical.choose_spec (hoverlap i j)
    have hsub : (f j) ^ (2 * K) * ((f i) ^ K * b i) - (f i) ^ (2 * K) * ((f j) ^ K * b j) =
        (f i) ^ (K - dRaw (i, j)) * (f j) ^ (K - dRaw (i, j)) *
        (f i) ^ (K - kRaw i) * (f j) ^ (K - kRaw j) *
        ((f i) ^ (dRaw (i, j)) * (f j) ^ (dRaw (i, j)) *
          ((f j) ^ (kRaw j) * aRaw i - (f i) ^ (kRaw i) * aRaw j)) := by
      dsimp only [b]
      have pi1 : (f i) ^ (K - dRaw (i, j)) * (f i) ^ (dRaw (i, j)) = (f i) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hdij]
      have pj1 : (f j) ^ (K - dRaw (i, j)) * (f j) ^ (dRaw (i, j)) = (f j) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hdij]
      have pi2 : (f i) ^ (K - kRaw i) * (f i) ^ (kRaw i) = (f i) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hki]
      have pj2 : (f j) ^ (K - kRaw j) * (f j) ^ (kRaw j) = (f j) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hkj]
      have p2i : (f i) ^ (2 * K) = (f i) ^ K * (f i) ^ K := by rw [two_mul, pow_add]
      have p2j : (f j) ^ (2 * K) = (f j) ^ K * (f j) ^ K := by rw [two_mul, pow_add]
      rw [p2i, p2j, ← pi1, ← pj1]
      calc (f j) ^ (K - dRaw (i, j)) * (f j) ^ (dRaw (i, j)) *
              ((f j) ^ (K - dRaw (i, j)) * (f j) ^ (dRaw (i, j))) *
              ((f i) ^ (K - dRaw (i, j)) * (f i) ^ (dRaw (i, j)) *
                ((f i) ^ (K - kRaw i) * aRaw i)) -
            (f i) ^ (K - dRaw (i, j)) * (f i) ^ (dRaw (i, j)) *
              ((f i) ^ (K - dRaw (i, j)) * (f i) ^ (dRaw (i, j))) *
              ((f j) ^ (K - dRaw (i, j)) * (f j) ^ (dRaw (i, j)) *
                ((f j) ^ (K - kRaw j) * aRaw j))
          = (f j) ^ K * ((f j) ^ (K - kRaw j) * (f j) ^ (kRaw j)) *
              ((f i) ^ K * ((f i) ^ (K - kRaw i) * aRaw i)) -
            (f i) ^ K * ((f i) ^ (K - kRaw i) * (f i) ^ (kRaw i)) *
              ((f j) ^ K * ((f j) ^ (K - kRaw j) * aRaw j)) := by
            rw [pi1, pj1, pi2, pj2]
        _ = (f i) ^ (K - dRaw (i, j)) * (f j) ^ (K - dRaw (i, j)) *
              (f i) ^ (K - kRaw i) * (f j) ^ (K - kRaw j) *
              ((f i) ^ (dRaw (i, j)) * (f j) ^ (dRaw (i, j)) *
                ((f j) ^ (kRaw j) * aRaw i - (f i) ^ (kRaw i) * aRaw j)) := by
            rw [← pi1, ← pj1]; ring
    exact sub_eq_zero.mp (by rw [hsub, h0, mul_zero])
  obtain ⟨c, hc⟩ := exists_sum_eq_one_of_span_eq_top (ideal_span_pow_eq_top hf_top (2 * K))
  let u : S.carrier := ∑ j : Fin n, c j * ((f j) ^ K * b j)
  have hu_loc : ∀ i : Fin n, (f i) ^ (2 * K) * u = (f i) ^ K * b i := by
    intro i
    calc (f i) ^ (2 * K) * u
        = ∑ j : Fin n, c j * ((f i) ^ (2 * K) * ((f j) ^ K * b j)) := by
          dsimp only [u]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, c j * ((f j) ^ (2 * K) * ((f i) ^ K * b i)) :=
          Finset.sum_congr rfl fun j _ => by rw [hb_compat i j]
      _ = (∑ j : Fin n, c j * (f j) ^ (2 * K)) * ((f i) ^ K * b i) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (f i) ^ K * b i := by rw [hc, one_mul]
  have hu_act : ∀ m : L.carrier, φ m = u • m := by
    intro m
    have hkill_m : ∀ i : Fin n, ∃ t : ℕ, (f i) ^ t • (φ m - u • m) = 0 := by
      intro i
      have hi := haRaw i m
      rw [LocalizedModule.mk_smul_mk, mul_one, LocalizedModule.mk_eq] at hi
      obtain ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩ := hi
      have hki : kRaw i ≤ K := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _)
      refine ⟨t + 2 * K, ?_⟩
      have h1 : ((f i) ^ (t + 2 * K)) • φ m = ((f i) ^ (t + K) * b i) • m := by
        have hstep := congrArg ((f i) ^ (2 * K - kRaw i) • ·) ht
        simp only [Submonoid.smul_def, ← mul_smul] at hstep
        have hp1 : (f i) ^ (2 * K - kRaw i) * ((f i) ^ t * (f i) ^ (kRaw i)) =
            (f i) ^ (t + 2 * K) := by
          have : (f i) ^ (2 * K - kRaw i) * (f i) ^ (kRaw i) = (f i) ^ (2 * K) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          calc (f i) ^ (2 * K - kRaw i) * ((f i) ^ t * (f i) ^ (kRaw i))
              = (f i) ^ t * ((f i) ^ (2 * K - kRaw i) * (f i) ^ (kRaw i)) := by ring
            _ = (f i) ^ t * (f i) ^ (2 * K) := by rw [this]
            _ = (f i) ^ (t + 2 * K) := (pow_add _ _ _).symm
        have hp2 : (f i) ^ (2 * K - kRaw i) * ((f i) ^ t * aRaw i) =
            (f i) ^ (t + K) * b i := by
          dsimp only [b]
          have : (f i) ^ (2 * K - kRaw i) = (f i) ^ K * (f i) ^ (K - kRaw i) := by
            rw [← pow_add]; congr 1; omega
          rw [this, pow_add]; ring
        simpa [hp1, hp2] using hstep
      have h2 : ((f i) ^ (t + 2 * K)) • (u • m) = ((f i) ^ (t + K) * b i) • m := by
        rw [← mul_smul, pow_add, mul_assoc, hu_loc i, ← mul_assoc, ← pow_add]
      rw [smul_sub, h1, h2, sub_self]
    let tM : Fin n → ℕ := fun i => Classical.choose (hkill_m i)
    let T := Finset.univ.sup tM
    obtain ⟨d, hd⟩ := exists_sum_eq_one_of_span_eq_top (ideal_span_pow_eq_top hf_top T)
    have hdiff : φ m - u • m = 0 := by
      calc φ m - u • m = (∑ i : Fin n, d i * (f i) ^ T) • (φ m - u • m) := by rw [hd, one_smul]
        _ = ∑ i : Fin n, (d i * (f i) ^ (T - tM i)) • ((f i) ^ (tM i) • (φ m - u • m)) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hle : tM i ≤ T := Finset.le_sup (Finset.mem_univ i)
            rw [← mul_smul, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        _ = 0 := Finset.sum_eq_zero fun i _ => by
            rw [Classical.choose_spec (hkill_m i), smul_zero]
    exact sub_eq_zero.mp hdiff
  refine ⟨u, hu_act, ?_⟩
  intro u' hu'
  apply sub_eq_zero.mp
  apply hfaith (u' - u)
  intro m
  rw [sub_smul, ← hu' m, hu_act m, sub_self]

/-- Clean wrapper: `Aut_S(L) ≃* Sˣ` for any `L : LineBundle S`. -/
def lineBundle_aut_equiv_units {S : CAlg} (L : LineBundle S) :
    SemilinearIso (RingEquiv.refl S.carrier) L.carrier L.carrier ≃ S.carrierˣ := by
  let toUnit : SemilinearIso (RingEquiv.refl S.carrier) L.carrier L.carrier → S.carrierˣ :=
    fun φ =>
      let φL : L.carrier →ₗ[S.carrier] L.carrier :=
        { toFun := φ.toFun, map_add' := φ.map_add', map_smul' := φ.map_smul' }
      let ψL : L.carrier →ₗ[S.carrier] L.carrier :=
        { toFun := φ.invFun
          map_add' := φ.toAddEquiv.symm.map_add'
          map_smul' := fun s m => by
            apply φ.toAddEquiv.injective
            change φ.toFun (φ.invFun (s • m)) = φ.toFun (s • φ.invFun m)
            rw [φ.right_inv, φ.map_smul', φ.right_inv]; rfl }
      let u := Classical.choose (lineBundle_end_exists_unique L φL)
      let v := Classical.choose (lineBundle_end_exists_unique L ψL)
      have hu : ∀ m, φ.toFun m = u • m :=
        (Classical.choose_spec (lineBundle_end_exists_unique L φL)).1
      have hv : ∀ m, φ.invFun m = v • m :=
        (Classical.choose_spec (lineBundle_end_exists_unique L ψL)).1
      have huv : u * v = 1 :=
        (lineBundle_end_exists_unique L LinearMap.id).unique
          (fun m => by
            change m = (u * v) • m
            rw [mul_smul, ← hv, ← hu, φ.right_inv])
          (fun m => (one_smul _ m).symm)
      have hvu : v * u = 1 := mul_comm u v ▸ huv
      ⟨u, v, huv, hvu⟩
  let fromUnit : S.carrierˣ → SemilinearIso (RingEquiv.refl S.carrier) L.carrier L.carrier :=
    fun u =>
      { toFun := fun m => (u : S.carrier) • m
        invFun := fun m => ((u⁻¹ : S.carrierˣ) : S.carrier) • m
        left_inv := fun m => by dsimp only; rw [← mul_smul, Units.inv_mul, one_smul]
        right_inv := fun m => by dsimp only; rw [← mul_smul, Units.mul_inv, one_smul]
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun s m => by
          change (u : S.carrier) • (s • m) = s • ((u : S.carrier) • m)
          rw [smul_comm] }
  refine ⟨toUnit, fromUnit, ?_, ?_⟩
  · intro φ
    have hact : ∀ m, φ.toFun m = ((toUnit φ : S.carrierˣ) : S.carrier) • m :=
      (Classical.choose_spec (lineBundle_end_exists_unique L
        { toFun := φ.toFun, map_add' := φ.map_add', map_smul' := φ.map_smul' })).1
    cases φ with
    | mk ae ms =>
      dsimp only [fromUnit]
      congr 1
      apply AddEquiv.ext
      intro m; exact (hact m).symm
  · intro u
    ext
    exact (lineBundle_end_exists_unique L
      { toFun := (fromUnit u).toFun, map_add' := (fromUnit u).map_add',
        map_smul' := (fromUnit u).map_smul' }).unique
      (Classical.choose_spec (lineBundle_end_exists_unique L _)).1 (fun _ => rfl)

/-- Open stratum inertia group: `Sym2GerbeAut ξ ≃* Sˣ` whenever `IsOffDiag C ξ.torsor ξ.pt`. -/
theorem part2_open_aut_equiv (C : CSheaf) (R : CAlg) (ξ : Sym2GerbeObj C R)
    (hoff : IsOffDiag C ξ.torsor ξ.pt) :
    Nonempty (Sym2GerbeAut ξ ≃* ξ.torsor.alg.carrierˣ) := by
  let : Algebra R.carrier ξ.torsor.alg.carrier := ξ.torsor.structMap.toRingHom.toAlgebra
  have hσ_id : ∀ a : Sym2GerbeAut ξ, a.torsorIso.toEquiv = AlgEquiv.refl := fun a =>
    AlgEquiv.ext (sigma2_aut_eq_id_of_offDiag hoff a.torsorIso a.map_pt)
  let toSemi : Sym2GerbeAut ξ →
      SemilinearIso (RingEquiv.refl ξ.torsor.alg.carrier) ξ.bundle.carrier ξ.bundle.carrier :=
    fun a =>
      { toAddEquiv := a.bundleIso.toAddEquiv
        map_smul' := fun s m => by
          rw [a.bundleIso.map_smul']
          have h := sigma2_aut_eq_id_of_offDiag hoff a.torsorIso a.map_pt s
          change (a.torsorIso.toEquiv s) • a.bundleIso.toFun m = s • a.bundleIso.toFun m
          rw [h] }
  let eL := lineBundle_aut_equiv_units ξ.bundle
  let toU : Sym2GerbeAut ξ → ξ.torsor.alg.carrierˣ := fun a => eL (toSemi a)
  let fromU : ξ.torsor.alg.carrierˣ → Sym2GerbeAut ξ := fun u =>
    { torsorIso := { toEquiv := AlgEquiv.refl, comm_inv := fun _ => rfl }
      map_pt := by
        have hid : ({ toEquiv := AlgEquiv.refl, comm_inv := fun _ => rfl } :
            Sigma2TorsorIso ξ.torsor ξ.torsor).toAlgHomC = AlgHom.id ℂ ξ.torsor.alg.carrier := by
          ext s; rfl
        rw [hid, C.map_id]
      bundleIso :=
        { toAddEquiv := (eL.symm u).toAddEquiv
          map_smul' := fun s m => (eL.symm u).map_smul' s m } }
  have hact : ∀ (a : Sym2GerbeAut ξ) (m : ξ.bundle.carrier),
      a.bundleIso.toFun m = (toU a : ξ.torsor.alg.carrier) • m := by
    intro a m
    have h := eL.symm_apply_apply (toSemi a)
    have hm := congrArg (fun f => f.toFun m) h
    exact hm.symm
  refine ⟨{
    toFun := toU
    invFun := fromU
    left_inv := fun a => by
      cases a with
      | mk σ hpt φ =>
        have hσ : σ = { toEquiv := AlgEquiv.refl, comm_inv := fun _ => rfl } := by
          cases σ with
          | mk eqv ci =>
            have heqv : eqv = AlgEquiv.refl := hσ_id ⟨⟨eqv, ci⟩, hpt, φ⟩
            subst heqv; rfl
        have hφ : ∀ m, (fromU (toU ⟨σ, hpt, φ⟩)).bundleIso.toFun m = φ.toFun m := by
          intro m; exact (hact ⟨σ, hpt, φ⟩ m).symm
        subst hσ
        cases φ with
        | mk ae ms =>
          dsimp only [fromU]
          congr 1
          congr 1
          apply AddEquiv.ext
          intro m; exact hφ m
    right_inv := fun u => by
      have : toSemi (fromU u) = eL.symm u := by
        cases h : eL.symm u with
        | mk ae ms =>
          dsimp only [toSemi, fromU]; simp only [h]
      dsimp only [toU]; rw [this, eL.apply_symm_apply]
    map_mul' := fun a b => by
      apply Units.ext
      let φab : ξ.bundle.carrier →ₗ[ξ.torsor.alg.carrier] ξ.bundle.carrier :=
        { toFun := (a * b).bundleIso.toFun
          map_add' := (a * b).bundleIso.map_add'
          map_smul' := (toSemi (a * b)).map_smul' }
      exact (lineBundle_end_exists_unique ξ.bundle φab).unique
        (fun m => hact (a * b) m)
        (fun m => by
          change a.bundleIso.toFun (b.bundleIso.toFun m) =
            ((toU a : ξ.torsor.alg.carrier) * (toU b : ξ.torsor.alg.carrier)) • m
          rw [hact a, hact b, mul_smul])
  }⟩

/-! ### Section 3: Trivial `Σ₂`-Torsor, `WreathGmS2`, and Diagonal Stratum `Z` -/

/-- `R × R` is étale over any `ℂ`-algebra `R` via `StandardEtalePair` (`f = X² - 1, g = 1`). -/
lemma etale_prodSelf (R : CAlg) : Algebra.Etale R.carrier (R.carrier × R.carrier) := by
  let twoInv : R.carrier := algebraMap ℂ R.carrier (2⁻¹ : ℂ)
  have h2 : (2 : R.carrier) * twoInv = 1 := by
    have : (2 : R.carrier) = algebraMap ℂ R.carrier 2 := (map_ofNat (algebraMap ℂ R.carrier) 2).symm
    rw [this, ← map_mul]; norm_num
  let P : StandardEtalePair R.carrier :=
    { f := Polynomial.X ^ 2 - 1
      monic_f := Polynomial.monic_X_pow_sub_C 1 (by norm_num)
      g := 1
      cond := ⟨Polynomial.C twoInv * Polynomial.X, -1, 0, by
        simp only [map_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
          Polynomial.derivative_one, Nat.cast_ofNat, mul_one, sub_zero, pow_zero]
        have hC : (Polynomial.C (2 : R.carrier)) * Polynomial.C twoInv = 1 := by
          rw [← map_mul, h2, map_one]
        have hpow : (Polynomial.X : Polynomial R.carrier) ^ (2 - 1) = Polynomial.X := by
          rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
        rw [hpow]
        calc Polynomial.C 2 * Polynomial.X * (Polynomial.C twoInv * Polynomial.X) +
              (Polynomial.X ^ 2 - 1) * -1
            = (Polynomial.C 2 * Polynomial.C twoInv) * Polynomial.X ^ 2 - Polynomial.X ^ 2 + 1 := by
                ring
          _ = 1 := by rw [hC]; ring⟩ }
  have hhas : P.HasMap ((1, -1) : R.carrier × R.carrier) := by
    refine ⟨?_, ?_⟩
    · dsimp only [P]
      simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
      ext <;> simp
    · simp [P]
  let toProd : P.Ring →ₐ[R.carrier] (R.carrier × R.carrier) := P.lift (1, -1) hhas
  let fromProdFun : R.carrier × R.carrier → P.Ring := fun p =>
    algebraMap R.carrier P.Ring (twoInv * (p.1 + p.2)) +
      algebraMap R.carrier P.Ring (twoInv * (p.1 - p.2)) * P.X
  have hX2 : P.X ^ 2 = 1 := by
    have hf0 : Polynomial.aeval P.X P.f = 0 := P.hasMap_X.1
    dsimp only [P] at hf0
    simp only [map_sub, map_pow, map_one, Polynomial.aeval_X] at hf0
    exact sub_eq_zero.mp hf0
  have hleft : ∀ z : P.Ring, fromProdFun (toProd z) = z := by
    let fromAlg : (R.carrier × R.carrier) →ₐ[R.carrier] P.Ring :=
      { toFun := fromProdFun
        map_one' := by
          dsimp only [fromProdFun]; simp only [Prod.fst_one, Prod.snd_one, sub_self, mul_zero,
            map_zero, zero_mul, add_zero]
          have : twoInv * (1 + 1) = 1 := by linear_combination h2
          rw [this, map_one]
        map_mul' := fun p q => by
          dsimp only [fromProdFun]
          have hcalc : (algebraMap R.carrier P.Ring (twoInv * (p.1 + p.2)) +
              algebraMap R.carrier P.Ring (twoInv * (p.1 - p.2)) * P.X) *
            (algebraMap R.carrier P.Ring (twoInv * (q.1 + q.2)) +
              algebraMap R.carrier P.Ring (twoInv * (q.1 - q.2)) * P.X) =
            algebraMap R.carrier P.Ring (twoInv * (p.1 + p.2) * (twoInv * (q.1 + q.2)) +
              twoInv * (p.1 - p.2) * (twoInv * (q.1 - q.2))) +
            algebraMap R.carrier P.Ring (twoInv * (p.1 + p.2) * (twoInv * (q.1 - q.2)) +
              twoInv * (p.1 - p.2) * (twoInv * (q.1 + q.2))) * P.X := by
            simp only [map_add, map_mul]
            linear_combination
              (algebraMap R.carrier P.Ring twoInv * algebraMap R.carrier P.Ring (p.1 - p.2)) *
                (algebraMap R.carrier P.Ring twoInv * algebraMap R.carrier P.Ring (q.1 - q.2)) *
                hX2
          rw [hcalc]
          have h1 : twoInv * (p.1 + p.2) * (twoInv * (q.1 + q.2)) +
              twoInv * (p.1 - p.2) * (twoInv * (q.1 - q.2)) =
              twoInv * (p.1 * q.1 + p.2 * q.2) := by
            linear_combination (twoInv * (p.1 * q.1 + p.2 * q.2)) * h2
          have h2' : twoInv * (p.1 + p.2) * (twoInv * (q.1 - q.2)) +
              twoInv * (p.1 - p.2) * (twoInv * (q.1 + q.2)) =
              twoInv * (p.1 * q.1 - p.2 * q.2) := by
            linear_combination (twoInv * (p.1 * q.1 - p.2 * q.2)) * h2
          rw [h1, h2']
          rfl
        map_zero' := by simp [fromProdFun]
        map_add' := fun p q => by
          dsimp only [fromProdFun]; simp only [Prod.fst_add, Prod.snd_add]
          have e1 : twoInv * (p.1 + q.1 + (p.2 + q.2)) =
              twoInv * (p.1 + p.2) + twoInv * (q.1 + q.2) := by ring
          have e2 : twoInv * (p.1 + q.1 - (p.2 + q.2)) =
              twoInv * (p.1 - p.2) + twoInv * (q.1 - q.2) := by ring
          rw [e1, e2, map_add, map_add]; ring
        commutes' := fun r => by
          dsimp only [fromProdFun]
          have hpr : (algebraMap R.carrier (R.carrier × R.carrier) r) = (r, r) := rfl
          rw [hpr]
          have e1 : twoInv * (r + r) = r := by linear_combination r * h2
          have e2 : twoInv * (r - r) = 0 := by ring
          rw [e1, e2, map_zero, zero_mul, add_zero] }
    have hcomp : fromAlg.comp toProd = AlgHom.id R.carrier P.Ring := by
      apply P.hom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toProd, P.lift_X]
      change fromProdFun (1, -1) = P.X
      dsimp only [fromProdFun]
      have e1 : twoInv * (1 + -1) = 0 := by ring
      have e2 : twoInv * (1 - -1) = 1 := by linear_combination h2
      rw [e1, e2, map_zero, map_one, zero_add, one_mul]
    intro z; exact congrFun (congrArg DFunLike.coe hcomp) z
  have hright : ∀ p : R.carrier × R.carrier, toProd (fromProdFun p) = p := by
    intro p
    dsimp only [fromProdFun]
    rw [map_add, toProd.commutes, map_mul toProd, toProd.commutes, P.lift_X]
    ext
    · change twoInv * (p.1 + p.2) + twoInv * (p.1 - p.2) * 1 = p.1
      linear_combination p.1 * h2
    · change twoInv * (p.1 + p.2) + twoInv * (p.1 - p.2) * -1 = p.2
      linear_combination p.2 * h2
  let eqv : P.Ring ≃ₐ[R.carrier] (R.carrier × R.carrier) :=
    AlgEquiv.ofBijective toProd
      ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
  exact Algebra.Etale.of_equiv eqv

lemma faithfullyFlat_prodSelf (R : CAlg) :
    Module.FaithfullyFlat R.carrier (R.carrier × R.carrier) := by
  let e : (Fin 2 →₀ R.carrier) ≃ₗ[R.carrier] (R.carrier × R.carrier) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
      left_inv := fun f => by
        ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp
      map_add' := fun f g => by ext <;> simp
      map_smul' := fun r f => by ext <;> simp }
  exact Module.FaithfullyFlat.of_linearEquiv R.carrier (Fin 2 →₀ R.carrier) e.symm

/-- The trivial `Σ₂`-torsor `R × R` with swap involution over any `R : CAlg`. -/
def trivSigma2 (R : CAlg) : Sigma2Torsor R where
  alg := CAlg.prodSelf R
  structMap := AlgHom.prod (AlgHom.id ℂ R.carrier) (AlgHom.id ℂ R.carrier)
  inv :=
    letI : Algebra R.carrier (CAlg.prodSelf R).carrier :=
      (AlgHom.prod (AlgHom.id ℂ R.carrier) (AlgHom.id ℂ R.carrier)).toRingHom.toAlgebra
    { toFun := Prod.swap
      invFun := Prod.swap
      left_inv := Prod.swap_swap
      right_inv := Prod.swap_swap
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  inv_inv := fun _ => rfl
  etale := by
    have heq : (AlgHom.prod (AlgHom.id ℂ R.carrier) (AlgHom.id ℂ R.carrier)).toRingHom.toAlgebra =
        (inferInstance : Algebra R.carrier (R.carrier × R.carrier)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    change @Algebra.Etale R.carrier (R.carrier × R.carrier) _ _
      (AlgHom.prod (AlgHom.id ℂ R.carrier) (AlgHom.id ℂ R.carrier)).toRingHom.toAlgebra
    rw [heq]
    exact etale_prodSelf R
  faithfullyFlat := by
    have heq : (AlgHom.prod (AlgHom.id ℂ R.carrier) (AlgHom.id ℂ R.carrier)).toRingHom.toAlgebra =
        (inferInstance : Algebra R.carrier (R.carrier × R.carrier)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    change @Module.FaithfullyFlat R.carrier (R.carrier × R.carrier) _ _
      (AlgHom.prod (AlgHom.id ℂ R.carrier) (AlgHom.id ℂ R.carrier)).toRingHom.toAlgebra.toModule
    rw [heq]
    exact faithfullyFlat_prodSelf R
  galoisIso := by
    let : Algebra R.carrier (CAlg.prodSelf R).carrier :=
      (AlgHom.prod (AlgHom.id ℂ R.carrier) (AlgHom.id ℂ R.carrier)).toRingHom.toAlgebra
    let fstP : (CAlg.prodSelf R).carrier → R.carrier := Prod.fst
    let sndP : (CAlg.prodSelf R).carrier → R.carrier := Prod.snd
    let mkP : R.carrier → R.carrier → (CAlg.prodSelf R).carrier := Prod.mk
    let invG : (CAlg.prodSelf R).carrier × (CAlg.prodSelf R).carrier →
        (CAlg.prodSelf R).carrier ⊗[R.carrier] (CAlg.prodSelf R).carrier :=
      fun p =>
        mkP 1 0 ⊗ₜ[R.carrier] mkP (fstP p.1) (fstP p.2) +
        mkP 0 1 ⊗ₜ[R.carrier] mkP (sndP p.2) (sndP p.1)
    let τ : (CAlg.prodSelf R).carrier ≃ₐ[R.carrier] (CAlg.prodSelf R).carrier :=
      { toFun := Prod.swap
        invFun := Prod.swap
        left_inv := Prod.swap_swap
        right_inv := Prod.swap_swap
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have hgm : ∀ a b : (CAlg.prodSelf R).carrier,
        galoisMap τ (a ⊗ₜ[R.carrier] b) =
          (mkP (fstP a * fstP b) (sndP a * sndP b),
           mkP (fstP a * sndP b) (sndP a * fstP b)) := by
      intro a b
      dsimp only [galoisMap, τ]
      simp only [Algebra.TensorProduct.lift_tmul, AlgHom.prod_apply, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom]
      rfl
    refine ⟨?_, ?_⟩
    · refine Function.LeftInverse.injective (g := invG) fun z => ?_
      induction z using TensorProduct.induction_on with
      | zero =>
        change invG (galoisMap τ 0) = 0
        dsimp only [galoisMap]; rw [map_zero]
        dsimp only [invG]
        change mkP 1 0 ⊗ₜ[R.carrier] (0 : (CAlg.prodSelf R).carrier) +
          mkP 0 1 ⊗ₜ[R.carrier] (0 : (CAlg.prodSelf R).carrier) = 0
        simp
      | tmul a b =>
        change invG (galoisMap τ (a ⊗ₜ[R.carrier] b)) = a ⊗ₜ[R.carrier] b
        rw [hgm]
        dsimp only [invG]
        have h1 : mkP (fstP a * fstP b) (fstP a * sndP b) = fstP a • b := rfl
        have h2 : mkP (sndP a * fstP b) (sndP a * sndP b) = sndP a • b := rfl
        change mkP 1 0 ⊗ₜ[R.carrier] mkP (fstP a * fstP b) (fstP a * sndP b) +
          mkP 0 1 ⊗ₜ[R.carrier] mkP (sndP a * fstP b) (sndP a * sndP b) = a ⊗ₜ[R.carrier] b
        rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
        congr 1
        exact Prod.ext (by change fstP a * 1 + sndP a * 0 = fstP a; simp)
          (by change fstP a * 0 + sndP a * 1 = sndP a; simp)
      | add z₁ z₂ ih₁ ih₂ =>
        have hadd : ∀ p q, invG (p + q) = invG p + invG q := fun p q => by
          dsimp only [invG]
          have e1 : mkP (fstP (p + q).1) (fstP (p + q).2) =
              mkP (fstP p.1) (fstP p.2) + mkP (fstP q.1) (fstP q.2) := rfl
          have e2 : mkP (sndP (p + q).2) (sndP (p + q).1) =
              mkP (sndP p.2) (sndP p.1) + mkP (sndP q.2) (sndP q.1) := rfl
          rw [e1, e2, TensorProduct.tmul_add, TensorProduct.tmul_add]
          abel
        change invG (galoisMap τ z₁) = z₁ at ih₁
        change invG (galoisMap τ z₂) = z₂ at ih₂
        change invG (galoisMap τ (z₁ + z₂)) = z₁ + z₂
        have hgm_add : galoisMap τ (z₁ + z₂) = galoisMap τ z₁ + galoisMap τ z₂ := by
          dsimp only [galoisMap]; exact map_add _ z₁ z₂
        rw [hgm_add, hadd, ih₁, ih₂]
    · intro p
      refine ⟨invG p, ?_⟩
      change galoisMap τ (invG p) = p
      dsimp only [invG]
      have hgm_add : ∀ u v, galoisMap τ (u + v) = galoisMap τ u + galoisMap τ v := fun u v => by
        dsimp only [galoisMap]; exact map_add _ u v
      rw [hgm_add, hgm, hgm]
      apply Prod.ext <;> apply Prod.ext
      · change 1 * fstP p.1 + 0 * sndP p.2 = fstP p.1; simp
      · change 0 * fstP p.2 + 1 * sndP p.1 = sndP p.1; simp
      · change 1 * fstP p.2 + 0 * sndP p.1 = fstP p.2; simp
      · change 0 * fstP p.1 + 1 * sndP p.2 = sndP p.2; simp

/-- Global neutral section `C(R) → DiagStratum C R` sending `x₀ ↦ (trivSigma2 R, x₀|_S, R × R)`. -/
def diagSection (C : CSheaf) (R : CAlg) (x₀ : C.obj R) : Sym2GerbeObj C R where
  torsor := trivSigma2 R
  pt := C.map (trivSigma2 R).structMap x₀
  bundle := trivLineBundle (CAlg.prodSelf R)

lemma diagSection_isOnDiag (C : CSheaf) (R : CAlg) (x₀ : C.obj R) :
    IsOnDiag C (diagSection C R x₀).torsor (diagSection C R x₀).pt := by
  dsimp only [IsOnDiag, diagSection]
  rw [← C.map_comp]
  have h : (trivSigma2 R).invC.comp (trivSigma2 R).structMap = (trivSigma2 R).structMap := by
    ext r; rfl
  rw [h]

/-- Inertia of the neutral section on the diagonal stratum is `WreathGmS2 R`. -/
theorem diagSection_aut_equiv_wreath (C : CSheaf) (R : CAlg) (x₀ : C.obj R) :
    Nonempty (Sym2GerbeAut (diagSection C R x₀) ≃* WreathGmS2 R) := by
  let : Algebra R.carrier (diagSection C R x₀).torsor.alg.carrier :=
    (trivSigma2 R).structMap.toRingHom.toAlgebra
  let toW : Sym2GerbeAut (diagSection C R x₀) → WreathGmS2 R := fun a =>
    let fB : R.carrier × R.carrier → R.carrier × R.carrier := a.bundleIso.toFun
    let gB : R.carrier × R.carrier → R.carrier × R.carrier := a.bundleIso.invFun
    let fT : R.carrier × R.carrier → R.carrier × R.carrier := a.torsorIso.toEquiv
    let uVal : R.carrier × R.carrier := fB 1
    let vVal : R.carrier × R.carrier := fT (gB 1)
    have hmul : uVal * vVal = 1 := by
      have h1 : fB (gB 1 * 1) = vVal * uVal :=
        a.bundleIso.map_smul' (gB 1) (1 : R.carrier × R.carrier)
      rw [mul_one] at h1
      have h2 : fB (gB 1) = 1 := a.bundleIso.right_inv (1 : R.carrier × R.carrier)
      rw [h2] at h1
      rw [mul_comm]; exact h1.symm
    let σP : (R.carrier × R.carrier) ≃ₐ[R.carrier] (R.carrier × R.carrier) :=
      { toFun := fT
        invFun := a.torsorIso.toEquiv.symm
        left_inv := a.torsorIso.toEquiv.left_inv
        right_inv := a.torsorIso.toEquiv.right_inv
        map_mul' := a.torsorIso.toEquiv.map_mul'
        map_add' := a.torsorIso.toEquiv.map_add'
        commutes' := fun r => a.torsorIso.toEquiv.commutes r }
    { perm := ⟨σP, fun p => a.torsorIso.comm_inv p⟩
      unit := ⟨uVal, vVal, hmul, mul_comm uVal vVal ▸ hmul⟩ }
  let fromW : WreathGmS2 R → Sym2GerbeAut (diagSection C R x₀) := fun w =>
    let σT : (diagSection C R x₀).torsor.alg.carrier ≃ₐ[R.carrier]
        (diagSection C R x₀).torsor.alg.carrier :=
      { toRingEquiv := w.perm.1.toRingEquiv
        commutes' := fun r => w.perm.1.commutes r }
    { torsorIso := { toEquiv := σT, comm_inv := w.perm.2 }
      map_pt := by
        change C.map ({ toEquiv := σT, comm_inv := w.perm.2 } :
            Sigma2TorsorIso (diagSection C R x₀).torsor (diagSection C R x₀).torsor).toAlgHomC
              (C.map (diagSection C R x₀).torsor.structMap x₀) =
          C.map (diagSection C R x₀).torsor.structMap x₀
        rw [← C.map_comp]
        have h : ({ toEquiv := σT, comm_inv := w.perm.2 } :
            Sigma2TorsorIso (diagSection C R x₀).torsor (diagSection C R x₀).torsor).toAlgHomC.comp
              (diagSection C R x₀).torsor.structMap = (diagSection C R x₀).torsor.structMap := by
          ext r; exact w.perm.1.commutes r
        exact congrArg (fun k => C.map k x₀) h
      bundleIso :=
        { toFun := fun (s : R.carrier × R.carrier) => (w.unit : R.carrier × R.carrier) * w.perm.1 s
          invFun := fun (s : R.carrier × R.carrier) =>
            w.perm.1.symm (((w.unit⁻¹ : (R.carrier × R.carrier)ˣ) : R.carrier × R.carrier) * s)
          left_inv := fun (s : R.carrier × R.carrier) => by
            dsimp only
            rw [← mul_assoc, Units.inv_mul, one_mul, w.perm.1.symm_apply_apply]
          right_inv := fun (s : R.carrier × R.carrier) => by
            dsimp only
            rw [w.perm.1.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]
          map_add' := fun (x y : R.carrier × R.carrier) => by
            change (w.unit : R.carrier × R.carrier) * w.perm.1 (x + y) =
              (w.unit : R.carrier × R.carrier) * w.perm.1 x +
                (w.unit : R.carrier × R.carrier) * w.perm.1 y
            rw [map_add w.perm.1, mul_add]
          map_smul' := fun (s m : R.carrier × R.carrier) => by
            change (w.unit : R.carrier × R.carrier) * w.perm.1 (s * m) =
              w.perm.1 s * ((w.unit : R.carrier × R.carrier) * w.perm.1 m)
            rw [map_mul w.perm.1]; ring } }
  refine ⟨{
    toFun := toW
    invFun := fromW
    left_inv := fun a => by
      cases a with
      | mk σ hpt φ =>
        have hσ : (fromW (toW ⟨σ, hpt, φ⟩)).torsorIso = σ := by
          cases σ with
          | mk eqv ci =>
            dsimp only [fromW, toW]
            congr 1
        have hφ : ∀ s : R.carrier × R.carrier,
            (fromW (toW ⟨σ, hpt, φ⟩)).bundleIso.toFun s = φ.toFun s := fun s => by
          let fφ : R.carrier × R.carrier → R.carrier × R.carrier := φ.toFun
          let fσ : R.carrier × R.carrier → R.carrier × R.carrier := σ.toEquiv
          change fφ 1 * fσ s = fφ s
          have h' : fφ (s * 1) = fσ s * fφ 1 := φ.map_smul' s (1 : R.carrier × R.carrier)
          rw [mul_one] at h'
          rw [h', mul_comm]
        cases h_iso : fromW (toW ⟨σ, hpt, φ⟩) with
        | mk σ' hpt' φ' =>
          have hσ' : σ' = σ := by
            have := congrArg Sym2GerbeIso.torsorIso h_iso
            exact this.symm.trans hσ
          subst hσ'
          cases φ with
          | mk ae ms =>
            cases φ' with
            | mk ae' ms' =>
              congr 1
              congr 1
              apply AddEquiv.ext
              intro s
              have hs := hφ s
              rw [h_iso] at hs
              exact hs
    right_inv := fun w => by
      cases w with
      | mk p u =>
        cases p with
        | mk σ ci =>
          dsimp only [toW, fromW]
          refine congrArg₂ WreathGmS2.mk (Subtype.ext (AlgEquiv.ext fun _ => rfl)) (Units.ext ?_)
          change (u : R.carrier × R.carrier) * σ 1 = (u : R.carrier × R.carrier)
          rw [map_one, mul_one]
    map_mul' := fun a b => by
      dsimp only [toW]
      refine congrArg₂ WreathGmS2.mk (Subtype.ext (AlgEquiv.ext fun _ => rfl)) (Units.ext ?_)
      let fA : R.carrier × R.carrier → R.carrier × R.carrier := a.bundleIso.toFun
      let fB : R.carrier × R.carrier → R.carrier × R.carrier := b.bundleIso.toFun
      let fT : R.carrier × R.carrier → R.carrier × R.carrier := a.torsorIso.toEquiv
      change fA (fB 1) = fA 1 * fT (fB 1)
      have h' : fA (fB 1 * 1) = fT (fB 1) * fA 1 :=
        a.bundleIso.map_smul' (fB 1) (1 : R.carrier × R.carrier)
      rw [mul_one] at h'
      rw [h', mul_comm]
  }⟩

/-! ### Part (4): Field-Level Wreath Product `WreathGmS2 K ≃* (Kˣ × Kˣ) ⋊ Σ₂` and Non-Abelianity -/

theorem part4_wreath_field (K : Type) [Field K] [Algebra ℂ K] :
    Nonempty (WreathGmS2 (CAlg.of K) ≃* WreathGmS2Field (CAlg.of K)) ∧
    ∃ a b : WreathGmS2 (CAlg.of K), a * b ≠ b * a := by
  classical
  let swapEqv : ((CAlg.of K).carrier × (CAlg.of K).carrier) ≃ₐ[(CAlg.of K).carrier]
      ((CAlg.of K).carrier × (CAlg.of K).carrier) :=
    { toFun := Prod.swap, invFun := Prod.swap, left_inv := Prod.swap_swap,
      right_inv := Prod.swap_swap, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  have hswap_apply : ∀ a b : (CAlg.of K).carrier, swapEqv (a, b) = (b, a) := fun _ _ => rfl
  let reflP : { σ : ((CAlg.of K).carrier × (CAlg.of K).carrier) ≃ₐ[(CAlg.of K).carrier]
      ((CAlg.of K).carrier × (CAlg.of K).carrier) //
      ∀ p, σ (p.2, p.1) = ((σ p).2, (σ p).1) } := ⟨AlgEquiv.refl, fun _ => rfl⟩
  let swapP : { σ : ((CAlg.of K).carrier × (CAlg.of K).carrier) ≃ₐ[(CAlg.of K).carrier]
      ((CAlg.of K).carrier × (CAlg.of K).carrier) //
      ∀ p, σ (p.2, p.1) = ((σ p).2, (σ p).1) } := ⟨swapEqv, fun _ => rfl⟩
  have hperm_cases : ∀ p : { σ : ((CAlg.of K).carrier × (CAlg.of K).carrier) ≃ₐ[(CAlg.of K).carrier]
      ((CAlg.of K).carrier × (CAlg.of K).carrier) //
      ∀ q, σ (q.2, q.1) = ((σ q).2, (σ q).1) },
      p.1 = AlgEquiv.refl ∨ p.1 = swapEqv := by
    intro p
    have hsq : p.1 (1, 0) * p.1 (1, 0) = p.1 (1, 0) := by rw [← map_mul]; simp
    have h1 : (p.1 (1, 0)).1 * (p.1 (1, 0)).1 = (p.1 (1, 0)).1 := congrArg Prod.fst hsq
    have hsum : p.1 (1, 0) + p.1 (0, 1) = (1, 1) := by
      rw [← map_add,
        show ((1, 0) : (CAlg.of K).carrier × (CAlg.of K).carrier) + (0, 1) = 1 from by
          ext <;> simp,
        map_one]
      rfl
    have h01 : p.1 (0, 1) = ((p.1 (1, 0)).2, (p.1 (1, 0)).1) := p.2 (1, 0)
    have hadd : (p.1 (1, 0)).1 + (p.1 (1, 0)).2 = 1 := by
      have := congrArg Prod.fst hsum; rw [h01] at this; exact this
    have he01 : (p.1 (1, 0)).1 = 0 ∨ (p.1 (1, 0)).1 = 1 := by
      set x : K := (p.1 (1, 0)).1
      have h1K : x * x = x := h1
      have hmulK : x * (x - 1) = 0 := by rw [mul_sub, mul_one, h1K, sub_self]
      rcases mul_eq_zero.mp hmulK with h0 | h1'
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1')
    rcases he01 with h0 | h1'
    · right
      have hp10 : p.1 (1, 0) = (0, 1) := Prod.ext h0 (by linear_combination hadd - h0)
      have hp01 : p.1 (0, 1) = (1, 0) := by rw [h01, hp10]
      apply AlgEquiv.ext; rintro ⟨a, b⟩
      have hdecomp : ((a, b) : (CAlg.of K).carrier × (CAlg.of K).carrier) =
          algebraMap (CAlg.of K).carrier ((CAlg.of K).carrier × (CAlg.of K).carrier) a * (1, 0) +
          algebraMap (CAlg.of K).carrier ((CAlg.of K).carrier × (CAlg.of K).carrier) b *
            (0, 1) := by
        ext <;> simp
      conv_lhs => rw [hdecomp]
      rw [map_add, map_mul, map_mul, p.1.commutes, p.1.commutes, hp10, hp01, hswap_apply]
      ext <;> simp
    · left
      have hp10 : p.1 (1, 0) = (1, 0) := Prod.ext h1' (by linear_combination hadd - h1')
      have hp01 : p.1 (0, 1) = (0, 1) := by rw [h01, hp10]
      apply AlgEquiv.ext; rintro ⟨a, b⟩
      have hdecomp : ((a, b) : (CAlg.of K).carrier × (CAlg.of K).carrier) =
          algebraMap (CAlg.of K).carrier ((CAlg.of K).carrier × (CAlg.of K).carrier) a * (1, 0) +
          algebraMap (CAlg.of K).carrier ((CAlg.of K).carrier × (CAlg.of K).carrier) b *
            (0, 1) := by
        ext <;> simp
      conv_lhs => rw [hdecomp]
      rw [map_add, map_mul, map_mul, p.1.commutes, p.1.commutes, hp10, hp01]
      ext <;> simp
  let toF : WreathGmS2 (CAlg.of K) → WreathGmS2Field (CAlg.of K) := fun w =>
    { perm := if (w.perm.1 (1, 0)).1 = 1 then 1 else Equiv.swap 0 1
      unit := MulEquiv.prodUnits w.unit }
  let fromF : WreathGmS2Field (CAlg.of K) → WreathGmS2 (CAlg.of K) := fun w =>
    { perm := if w.perm 0 = 0 then reflP else swapP
      unit := MulEquiv.prodUnits.symm w.unit }
  have h1_0 : (1 : Equiv.Perm (Fin 2)) 0 = 0 := rfl
  have hswap_ne : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by decide
  have hz1 : (0 : K) ≠ 1 := zero_ne_one
  have hrefl_10 : (reflP.1 (1, 0)).1 = (1 : (CAlg.of K).carrier) := rfl
  have hswap_10 : (swapP.1 (1, 0)).1 ≠ (1 : (CAlg.of K).carrier) := hz1
  have hunit_refl : ∀ a b : WreathGmS2 (CAlg.of K), a.perm.1 = AlgEquiv.refl →
      MulEquiv.prodUnits (a * b).unit =
        ((MulEquiv.prodUnits a.unit).1 * (MulEquiv.prodUnits b.unit).1,
         (MulEquiv.prodUnits a.unit).2 * (MulEquiv.prodUnits b.unit).2) := fun a b ha => by
    apply Prod.ext <;> apply Units.ext
    · change (a.unit.val * a.perm.1 b.unit.val).1 = a.unit.val.1 * b.unit.val.1
      rw [ha]; rfl
    · change (a.unit.val * a.perm.1 b.unit.val).2 = a.unit.val.2 * b.unit.val.2
      rw [ha]; rfl
  have hunit_swap : ∀ a b : WreathGmS2 (CAlg.of K), a.perm.1 = swapEqv →
      MulEquiv.prodUnits (a * b).unit =
        ((MulEquiv.prodUnits a.unit).1 * (MulEquiv.prodUnits b.unit).2,
         (MulEquiv.prodUnits a.unit).2 * (MulEquiv.prodUnits b.unit).1) := fun a b ha => by
    apply Prod.ext <;> apply Units.ext
    · change (a.unit.val * a.perm.1 b.unit.val).1 = a.unit.val.1 * b.unit.val.2
      rw [ha]; rfl
    · change (a.unit.val * a.perm.1 b.unit.val).2 = a.unit.val.2 * b.unit.val.1
      rw [ha]; rfl
  have heqv : WreathGmS2 (CAlg.of K) ≃* WreathGmS2Field (CAlg.of K) :=
    { toFun := toF
      invFun := fromF
      left_inv := fun w => by
        cases w with
        | mk p u =>
          rcases hperm_cases p with hp | hp
          · have h1 : (p.1 (1, 0)).1 = 1 := by rw [hp]; rfl
            dsimp only [fromF, toF]; rw [if_pos h1, if_pos h1_0]
            exact congrArg₂ WreathGmS2.mk (Subtype.ext hp.symm)
              (MulEquiv.prodUnits.symm_apply_apply u)
          · have h0 : (p.1 (1, 0)).1 ≠ 1 := by rw [hp]; exact hz1
            dsimp only [fromF, toF]; rw [if_neg h0, if_neg hswap_ne]
            exact congrArg₂ WreathGmS2.mk (Subtype.ext hp.symm)
              (MulEquiv.prodUnits.symm_apply_apply u)
      right_inv := fun w => by
        cases w with
        | mk τ u =>
          have hτ : τ = 1 ∨ τ = Equiv.swap 0 1 := by
            by_cases h0 : τ 0 = 0
            · left; ext i; fin_cases i
              · exact congrArg Fin.val h0
              · have hne : τ 1 ≠ 0 := fun h => by
                  have := τ.injective (h.trans h0.symm); exact one_ne_zero this
                have hne' : (τ 1).val ≠ 0 := fun h => hne (Fin.ext h)
                have hlt := (τ 1).isLt
                change (τ 1).val = 1; omega
            · right
              have hτ0 : τ 0 = 1 := by
                have := (τ 0).isLt
                have hne : (τ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
                exact Fin.ext (by omega)
              have hτ1 : τ 1 = 0 := by
                have hne : τ 1 ≠ 1 := fun h => by
                  have := τ.injective (h.trans hτ0.symm); exact one_ne_zero this
                have := (τ 1).isLt
                have : (τ 1).val ≠ 1 := fun h => hne (Fin.ext h)
                exact Fin.ext (by omega)
              ext i; fin_cases i <;> simp [hτ0, hτ1]
          rcases hτ with rfl | rfl
          · dsimp only [toF, fromF]
            rw [if_pos h1_0, if_pos hrefl_10, MulEquiv.prodUnits.apply_symm_apply]
          · dsimp only [toF, fromF]
            rw [if_neg hswap_ne, if_neg hswap_10, MulEquiv.prodUnits.apply_symm_apply]
      map_mul' := fun a b => by
        rcases hperm_cases a.perm with ha | ha <;> rcases hperm_cases b.perm with hb | hb
        · have ha1 : (a.perm.1 (1, 0)).1 = 1 := by rw [ha]; rfl
          have hb1 : (b.perm.1 (1, 0)).1 = 1 := by rw [hb]; rfl
          have hab1 : ((a * b).perm.1 (1, 0)).1 = 1 := by
            change (a.perm.1 (b.perm.1 (1, 0))).1 = 1; rw [ha, hb]; rfl
          dsimp only [toF]; rw [if_pos hab1, if_pos ha1, if_pos hb1]
          change WreathGmS2Field.mk 1 _ = WreathGmS2Field.mk (1 * 1)
            (if (1 : Equiv.Perm (Fin 2)) 0 = 0 then _ else _)
          rw [if_pos h1_0]
          exact congrArg₂ WreathGmS2Field.mk (mul_one _).symm (hunit_refl a b ha)
        · have ha1 : (a.perm.1 (1, 0)).1 = 1 := by rw [ha]; rfl
          have hb0 : (b.perm.1 (1, 0)).1 ≠ 1 := by rw [hb]; exact hz1
          have hab0 : ((a * b).perm.1 (1, 0)).1 ≠ 1 := by
            change (a.perm.1 (b.perm.1 (1, 0))).1 ≠ 1; rw [ha, hb]; exact hz1
          dsimp only [toF]; rw [if_neg hab0, if_pos ha1, if_neg hb0]
          change WreathGmS2Field.mk (Equiv.swap 0 1) _ =
            WreathGmS2Field.mk (1 * Equiv.swap 0 1)
              (if (1 : Equiv.Perm (Fin 2)) 0 = 0 then _ else _)
          rw [if_pos h1_0]
          exact congrArg₂ WreathGmS2Field.mk (one_mul _).symm (hunit_refl a b ha)
        · have ha0 : (a.perm.1 (1, 0)).1 ≠ 1 := by rw [ha]; exact hz1
          have hb1 : (b.perm.1 (1, 0)).1 = 1 := by rw [hb]; rfl
          have hab0 : ((a * b).perm.1 (1, 0)).1 ≠ 1 := by
            change (a.perm.1 (b.perm.1 (1, 0))).1 ≠ 1; rw [ha, hb]; exact hz1
          dsimp only [toF]; rw [if_neg hab0, if_neg ha0, if_pos hb1]
          change WreathGmS2Field.mk (Equiv.swap 0 1) _ =
            WreathGmS2Field.mk (Equiv.swap 0 1 * 1)
              (if (Equiv.swap (0 : Fin 2) 1) 0 = 0 then _ else _)
          rw [if_neg hswap_ne]
          exact congrArg₂ WreathGmS2Field.mk (mul_one _).symm (hunit_swap a b ha)
        · have ha0 : (a.perm.1 (1, 0)).1 ≠ 1 := by rw [ha]; exact hz1
          have hb0 : (b.perm.1 (1, 0)).1 ≠ 1 := by rw [hb]; exact hz1
          have hab1 : ((a * b).perm.1 (1, 0)).1 = 1 := by
            change (a.perm.1 (b.perm.1 (1, 0))).1 = 1; rw [ha, hb]; rfl
          dsimp only [toF]; rw [if_pos hab1, if_neg ha0, if_neg hb0]
          change WreathGmS2Field.mk 1 _ =
            WreathGmS2Field.mk (Equiv.swap 0 1 * Equiv.swap 0 1)
              (if (Equiv.swap (0 : Fin 2) 1) 0 = 0 then _ else _)
          rw [if_neg hswap_ne]
          exact congrArg₂ WreathGmS2Field.mk (Equiv.swap_mul_self _ _).symm
            (hunit_swap a b ha) }
  refine ⟨⟨heqv⟩, ?_⟩
  have h2ne0 : (2 : K) ≠ 0 := by
    have : (2 : K) = algebraMap ℂ K 2 := (map_ofNat (algebraMap ℂ K) 2).symm
    rw [this]; exact (map_ne_zero (algebraMap ℂ K)).mpr (by norm_num)
  have h2ne1 : (2 : K) ≠ 1 := by
    intro h
    have : (1 : K) = 0 := by linear_combination h
    exact one_ne_zero this
  let u2 : Kˣ := Units.mk0 2 h2ne0
  let a : WreathGmS2 (CAlg.of K) := ⟨⟨swapEqv, fun _ => rfl⟩, 1⟩
  let b : WreathGmS2 (CAlg.of K) := ⟨⟨AlgEquiv.refl, fun _ => rfl⟩, MulEquiv.prodUnits.symm (u2, 1)⟩
  refine ⟨a, b, fun hab => ?_⟩
  have h1 := congrArg (fun w : WreathGmS2 (CAlg.of K) => (w.unit.1 : K × K).1) hab
  change (1 : K) * 1 = (2 : K) * 1 at h1
  exact h2ne1 (by simpa using h1.symm)

/-! ### Section 4: Étale-Local Connectedness (`EtaleLocallyIso`) of `U` and `Z` -/

/-- If `L : LineBundle S` is free of rank 1 on `D(f)` and `g : S →ₐ[ℂ] A` maps `f` to a unit,
then `A ⊗[S] L` is free of rank 1 over `A`. -/
lemma lineBundle_baseChange_free_of_isUnit {S A : CAlg} (L : LineBundle S)
    (g : S.carrier →ₐ[ℂ] A.carrier) (f : S.carrier)
    (hfree : Nonempty
      (LocalizedModule (Submonoid.powers f) L.carrier ≃ₗ[Localization.Away f] Localization.Away f))
    (hunit : IsUnit (g f)) :
    letI : Algebra S.carrier A.carrier := g.toRingHom.toAlgebra
    Nonempty ((A.carrier ⊗[S.carrier] L.carrier) ≃ₗ[A.carrier] A.carrier) := by
  let : Algebra S.carrier A.carrier := g.toRingHom.toAlgebra
  obtain ⟨e⟩ := hfree
  obtain ⟨m₀, s₀, hm₀⟩ := localizedModule_exists_mk (Submonoid.powers f) (e.symm 1)
  obtain ⟨k, hk⟩ := s₀.2
  have hg_unit : ∀ y : Submonoid.powers f, IsUnit (g y) := fun y => by
    obtain ⟨t, ht⟩ := y.2
    rw [← ht, map_pow]; exact hunit.pow t
  let locToA : Localization.Away f →+* A.carrier :=
    IsLocalization.lift (M := Submonoid.powers f) (g := g.toRingHom) hg_unit
  have hloc_alg : ∀ s : S.carrier, locToA (algebraMap S.carrier _ s) = g s :=
    IsLocalization.lift_eq hg_unit
  have hfk_unit : IsUnit (g (f ^ k)) := by rw [map_pow]; exact hunit.pow k
  obtain ⟨ufk, hufk⟩ := hfk_unit
  have he_m0 : e (LocalizedModule.mk m₀ 1) =
      algebraMap S.carrier (Localization.Away f) (f ^ k) := by
    have h1 : LocalizedModule.mk m₀ 1 =
        algebraMap S.carrier (Localization.Away f) (f ^ k) • e.symm 1 := by
      rw [← hm₀]
      change LocalizedModule.mk m₀ 1 = Localization.mk (f ^ k) 1 • LocalizedModule.mk m₀ s₀
      rw [LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
      exact ⟨1, by simp [Submonoid.smul_def, ← hk]⟩
    rw [h1, map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  let bilin : A.carrier →ₗ[S.carrier] L.carrier →ₗ[S.carrier] A.carrier :=
    { toFun := fun a =>
        { toFun := fun x => a * locToA (e (LocalizedModule.mk x 1)) * (ufk⁻¹ : A.carrierˣ)
          map_add' := fun x y => by
            have hadd : LocalizedModule.mk (S := Submonoid.powers f) (x + y) 1 =
                LocalizedModule.mk x 1 + LocalizedModule.mk y 1 := by
              rw [LocalizedModule.mk_add_mk, one_smul, one_smul, mul_one]
            rw [hadd, map_add, map_add]; ring
          map_smul' := fun s x => by
            change a * locToA (e (LocalizedModule.mk (s • x) 1)) * (ufk⁻¹ : A.carrierˣ) =
              g s * (a * locToA (e (LocalizedModule.mk x 1)) * (ufk⁻¹ : A.carrierˣ))
            have hsm : LocalizedModule.mk (S := Submonoid.powers f) (s • x) 1 =
                algebraMap S.carrier (Localization.Away f) s • LocalizedModule.mk x 1 := by
              change LocalizedModule.mk (s • x) 1 = Localization.mk s 1 • LocalizedModule.mk x 1
              rw [LocalizedModule.mk_smul_mk, mul_one]
            rw [hsm, map_smul, smul_eq_mul, map_mul, hloc_alg]; ring }
      map_add' := fun a₁ a₂ => by ext x; dsimp; ring
      map_smul' := fun s a => by ext x; change (g s * a) * _ * _ = g s * (a * _ * _); ring }
  let toALin : (A.carrier ⊗[S.carrier] L.carrier) →ₗ[A.carrier] A.carrier :=
    { toFun := TensorProduct.lift bilin
      map_add' := map_add _
      map_smul' := fun a z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a' x =>
          change bilin (a * a') x = a * bilin a' x
          dsimp [bilin]; ring
        | add z₁ z₂ ih₁ ih₂ =>
          rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂] }
  let fromALin : A.carrier →ₗ[A.carrier] (A.carrier ⊗[S.carrier] L.carrier) :=
    { toFun := fun a => a ⊗ₜ[S.carrier] m₀
      map_add' := fun a₁ a₂ => TensorProduct.add_tmul a₁ a₂ m₀
      map_smul' := fun a₁ a₂ => by
        change (a₁ * a₂) ⊗ₜ[S.carrier] m₀ = a₁ • (a₂ ⊗ₜ[S.carrier] m₀)
        rfl }
  refine ⟨LinearEquiv.ofLinearMap toALin fromALin ?_ ?_⟩
  · apply LinearMap.ext; intro a
    change a * locToA (e (LocalizedModule.mk m₀ 1)) * (ufk⁻¹ : A.carrierˣ) = a
    rw [he_m0, hloc_alg, ← hufk, mul_assoc, Units.mul_inv, mul_one]
  · apply LinearMap.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      change (a * locToA (e (LocalizedModule.mk x 1)) * (ufk⁻¹ : A.carrierˣ)) ⊗ₜ[S.carrier] m₀ =
        a ⊗ₜ[S.carrier] x
      obtain ⟨r, s, hs⟩ := localization_exists_mk (Submonoid.powers f)
        (e (LocalizedModule.mk x 1))
      obtain ⟨j, hj⟩ := s.2
      have hmk_eq : LocalizedModule.mk (S := Submonoid.powers f) (f ^ j • x) 1 =
          LocalizedModule.mk (r • m₀) s₀ := by
        apply e.injective
        have hL : e (LocalizedModule.mk (S := Submonoid.powers f) (f ^ j • x) 1) =
            algebraMap S.carrier (Localization.Away f) (f ^ j) * e (LocalizedModule.mk x 1) := by
          have : LocalizedModule.mk (S := Submonoid.powers f) (f ^ j • x) 1 =
              algebraMap S.carrier (Localization.Away f) (f ^ j) • LocalizedModule.mk x 1 := by
            change _ = Localization.mk (f ^ j) 1 • _
            rw [LocalizedModule.mk_smul_mk, mul_one]
          rw [this, map_smul, smul_eq_mul]
        have hR : e (LocalizedModule.mk (S := Submonoid.powers f) (r • m₀) s₀) =
            algebraMap S.carrier (Localization.Away f) r := by
          have : LocalizedModule.mk (S := Submonoid.powers f) (r • m₀) s₀ =
              algebraMap S.carrier (Localization.Away f) r • e.symm 1 := by
            rw [← hm₀]
            change _ = Localization.mk r 1 • LocalizedModule.mk m₀ s₀
            rw [LocalizedModule.mk_smul_mk, one_mul]
          rw [this, map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
        rw [hL, hR, ← hs]
        change Localization.mk (f ^ j) 1 * Localization.mk r s = Localization.mk r 1
        rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
        exact Localization.r_of_eq (by dsimp; rw [← hj]; ring)
      rw [LocalizedModule.mk_eq] at hmk_eq
      obtain ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩ := hmk_eq
      have ht' : (f ^ t * f ^ k * f ^ j) • x = (f ^ t * r) • m₀ := by
        simp only [Submonoid.smul_def, ← hk, ← mul_smul] at ht
        simpa [mul_assoc] using ht
      have hloc_val : locToA (e (LocalizedModule.mk x 1)) * g (f ^ j) = g r := by
        have hmul : e (LocalizedModule.mk x 1) *
            algebraMap S.carrier (Localization.Away f) (f ^ j) =
            algebraMap S.carrier (Localization.Away f) r := by
          rw [← hs]
          change Localization.mk r s * Localization.mk (f ^ j) 1 = Localization.mk r 1
          rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff]
          exact Localization.r_of_eq (by dsimp; rw [← hj]; ring)
        rw [← hloc_alg (f ^ j), ← map_mul, hmul, hloc_alg]
      obtain ⟨uft, huft⟩ := hunit.pow t
      obtain ⟨ufj, hufj⟩ := hunit.pow j
      have hcoef : (g (f ^ t) * g (f ^ k) * g (f ^ j)) *
          (a * locToA (e (LocalizedModule.mk x 1)) * (ufk⁻¹ : A.carrierˣ)) =
          a * (g (f ^ t) * g r) := by
        calc (g (f ^ t) * g (f ^ k) * g (f ^ j)) *
              (a * locToA (e (LocalizedModule.mk x 1)) * (ufk⁻¹ : A.carrierˣ))
            = a * g (f ^ t) * (g (f ^ k) * (ufk⁻¹ : A.carrierˣ)) *
                (locToA (e (LocalizedModule.mk x 1)) * g (f ^ j)) := by ring
          _ = a * g (f ^ t) * 1 * g r := by rw [← hufk, Units.mul_inv, hloc_val]
          _ = a * (g (f ^ t) * g r) := by ring
      have htmul_eq : (g (f ^ t) * g (f ^ k) * g (f ^ j)) •
          ((a * locToA (e (LocalizedModule.mk x 1)) * (ufk⁻¹ : A.carrierˣ)) ⊗ₜ[S.carrier] m₀) =
          (g (f ^ t) * g (f ^ k) * g (f ^ j)) • (a ⊗ₜ[S.carrier] x) := by
        change ((g (f ^ t) * g (f ^ k) * g (f ^ j)) *
            (a * locToA (e (LocalizedModule.mk x 1)) * (ufk⁻¹ : A.carrierˣ))) ⊗ₜ[S.carrier] m₀ =
          ((g (f ^ t) * g (f ^ k) * g (f ^ j)) * a) ⊗ₜ[S.carrier] x
        rw [hcoef]
        have h1 : (a * (g (f ^ t) * g r)) ⊗ₜ[S.carrier] m₀ =
            a ⊗ₜ[S.carrier] ((f ^ t * r) • m₀) := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def]
          change _ = (g (f ^ t * r) * a) ⊗ₜ[S.carrier] m₀
          rw [map_mul]; congr 1; ring
        have h2 : ((g (f ^ t) * g (f ^ k) * g (f ^ j)) * a) ⊗ₜ[S.carrier] x =
            a ⊗ₜ[S.carrier] ((f ^ t * f ^ k * f ^ j) • x) := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def]
          change _ = (g (f ^ t * f ^ k * f ^ j) * a) ⊗ₜ[S.carrier] x
          rw [map_mul, map_mul]
        rw [h1, h2, ht']
      have hu_all : IsUnit (g (f ^ t) * g (f ^ k) * g (f ^ j)) := by
        rw [map_pow, map_pow, map_pow]
        exact ((hunit.pow t).mul (hunit.pow k)).mul (hunit.pow j)
      obtain ⟨uall, huall⟩ := hu_all
      have := congrArg ((uall⁻¹ : A.carrierˣ) • ·) htmul_eq
      rw [← huall, Units.smul_def, Units.smul_def, ← mul_smul, ← mul_smul, Units.inv_mul,
        one_smul, one_smul] at this
      exact this
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

private def tensorMapLeft {R A P M : Type} [CommRing R] [CommRing A] [CommRing P]
    [Algebra R A] [Algebra R P] [AddCommGroup M] [Module R M]
    (h : A →ₗ[R] P) : (A ⊗[R] M) →ₗ[R] (P ⊗[R] M) :=
  TensorProduct.map h LinearMap.id

private lemma tensorMapLeft_tmul {R A P M : Type} [CommRing R] [CommRing A] [CommRing P]
    [Algebra R A] [Algebra R P] [AddCommGroup M] [Module R M]
    (h : A →ₗ[R] P) (a : A) (m : M) :
    tensorMapLeft h (a ⊗ₜ[R] m) = (h a) ⊗ₜ[R] m :=
  TensorProduct.map_tmul h LinearMap.id a m

private def prodInLeft {S A : CAlg} (g₁ g₂ : S.carrier →ₐ[ℂ] A.carrier) :
    @LinearMap S.carrier S.carrier _ _ (RingHom.id S.carrier) A.carrier
      (A.carrier × A.carrier) _ _ g₁.toRingHom.toAlgebra.toModule
      (AlgHom.prod g₁ g₂).toRingHom.toAlgebra.toModule :=
  @LinearMap.mk S.carrier S.carrier _ _ (RingHom.id S.carrier) A.carrier
    (A.carrier × A.carrier) _ _ g₁.toRingHom.toAlgebra.toModule
    (AlgHom.prod g₁ g₂).toRingHom.toAlgebra.toModule
    { toFun := fun a => (a, 0), map_add' := fun a b => by ext <;> simp }
    (fun s a => by
      change (g₁ s * a, (0 : A.carrier)) = (g₁ s, g₂ s) * (a, 0)
      ext <;> simp)

private def prodInRight {S A : CAlg} (g₁ g₂ : S.carrier →ₐ[ℂ] A.carrier) :
    @LinearMap S.carrier S.carrier _ _ (RingHom.id S.carrier) A.carrier
      (A.carrier × A.carrier) _ _ g₂.toRingHom.toAlgebra.toModule
      (AlgHom.prod g₁ g₂).toRingHom.toAlgebra.toModule :=
  @LinearMap.mk S.carrier S.carrier _ _ (RingHom.id S.carrier) A.carrier
    (A.carrier × A.carrier) _ _ g₂.toRingHom.toAlgebra.toModule
    (AlgHom.prod g₁ g₂).toRingHom.toAlgebra.toModule
    { toFun := fun a => (0, a), map_add' := fun a b => by ext <;> simp }
    (fun s a => by
      change ((0 : A.carrier), g₂ s * a) = (g₁ s, g₂ s) * (0, a)
      ext <;> simp)

/-- Base change of `L : LineBundle S` along `(g₁, g₂) : S → A × A` is free of rank 1 over `A × A`
whenever `g₁ f₁` and `g₂ f₂` are units in `A` for trivializing elements `f₁, f₂`. -/
lemma lineBundle_baseChange_prod_free {S A : CAlg} (L : LineBundle S)
    (g₁ g₂ : S.carrier →ₐ[ℂ] A.carrier)
    (h1 : letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
      Nonempty ((A.carrier ⊗[S.carrier] L.carrier) ≃ₗ[A.carrier] A.carrier))
    (h2 : letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
      Nonempty ((A.carrier ⊗[S.carrier] L.carrier) ≃ₗ[A.carrier] A.carrier)) :
    letI : Algebra S.carrier (A.carrier × A.carrier) := (AlgHom.prod g₁ g₂).toRingHom.toAlgebra
    Nonempty (((A.carrier × A.carrier) ⊗[S.carrier] L.carrier) ≃ₗ[A.carrier × A.carrier]
      (A.carrier × A.carrier)) := by
  let algP : Algebra S.carrier (A.carrier × A.carrier) := (AlgHom.prod g₁ g₂).toRingHom.toAlgebra
  obtain ⟨e₁⟩ := h1
  obtain ⟨e₂⟩ := h2
  -- Map `(A × A) ⊗[S] L → A × A` via `(a₁, a₂) ⊗ x ↦ (e₁ (a₁ ⊗ x), e₂ (a₂ ⊗ x))`!
  let bilin : (A.carrier × A.carrier) →ₗ[S.carrier] L.carrier →ₗ[S.carrier]
      (A.carrier × A.carrier) :=
    { toFun := fun a =>
        { toFun := fun x =>
            (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra; e₁ (a.1 ⊗ₜ[S.carrier] x),
             letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra; e₂ (a.2 ⊗ₜ[S.carrier] x))
          map_add' := fun x y => by
            ext
            · let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
              dsimp; rw [TensorProduct.tmul_add, map_add]
            · let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
              dsimp; rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun s x => by
            ext
            · change (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
                e₁ (a.1 ⊗ₜ[S.carrier] (s • x))) =
                g₁ s * (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
                  e₁ (a.1 ⊗ₜ[S.carrier] x))
              let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
              rw [← TensorProduct.smul_tmul, Algebra.smul_def]
              change e₁ ((g₁ s * a.1) ⊗ₜ[S.carrier] x) = g₁ s * e₁ (a.1 ⊗ₜ[S.carrier] x)
              rw [show (g₁ s * a.1) ⊗ₜ[S.carrier] x = g₁ s • (a.1 ⊗ₜ[S.carrier] x) from rfl,
                map_smul, smul_eq_mul]
            · change (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
                e₂ (a.2 ⊗ₜ[S.carrier] (s • x))) =
                g₂ s * (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
                  e₂ (a.2 ⊗ₜ[S.carrier] x))
              let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
              rw [← TensorProduct.smul_tmul, Algebra.smul_def]
              change e₂ ((g₂ s * a.2) ⊗ₜ[S.carrier] x) = g₂ s * e₂ (a.2 ⊗ₜ[S.carrier] x)
              rw [show (g₂ s * a.2) ⊗ₜ[S.carrier] x = g₂ s • (a.2 ⊗ₜ[S.carrier] x) from rfl,
                map_smul, smul_eq_mul] }
      map_add' := fun a b => by
        ext x
        · let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
          dsimp; rw [TensorProduct.add_tmul, map_add]
        · let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
          dsimp; rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun s a => by
        ext x
        · change (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
            e₁ ((g₁ s * a.1) ⊗ₜ[S.carrier] x)) =
            g₁ s * (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
              e₁ (a.1 ⊗ₜ[S.carrier] x))
          let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
          rw [show (g₁ s * a.1) ⊗ₜ[S.carrier] x = g₁ s • (a.1 ⊗ₜ[S.carrier] x) from rfl,
            map_smul, smul_eq_mul]
        · change (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
            e₂ ((g₂ s * a.2) ⊗ₜ[S.carrier] x)) =
            g₂ s * (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
              e₂ (a.2 ⊗ₜ[S.carrier] x))
          let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
          rw [show (g₂ s * a.2) ⊗ₜ[S.carrier] x = g₂ s • (a.2 ⊗ₜ[S.carrier] x) from rfl,
            map_smul, smul_eq_mul] }
  let toP : ((A.carrier × A.carrier) ⊗[S.carrier] L.carrier) →ₗ[A.carrier × A.carrier]
      (A.carrier × A.carrier) :=
    { toFun := TensorProduct.lift bilin
      map_add' := map_add _
      map_smul' := fun a z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul b x =>
          ext
          · change (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
              e₁ ((a.1 * b.1) ⊗ₜ[S.carrier] x)) =
              a.1 * (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
                e₁ (b.1 ⊗ₜ[S.carrier] x))
            let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
            rw [show (a.1 * b.1) ⊗ₜ[S.carrier] x = a.1 • (b.1 ⊗ₜ[S.carrier] x) from rfl,
              map_smul, smul_eq_mul]
          · change (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
              e₂ ((a.2 * b.2) ⊗ₜ[S.carrier] x)) =
              a.2 * (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
                e₂ (b.2 ⊗ₜ[S.carrier] x))
            let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
            rw [show (a.2 * b.2) ⊗ₜ[S.carrier] x = a.2 • (b.2 ⊗ₜ[S.carrier] x) from rfl,
              map_smul, smul_eq_mul]
        | add z₁ z₂ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂] }
  -- Inverse: lift `(1, 0) • (e₁⁻¹ 1) + (0, 1) • (e₂⁻¹ 1)`
  let i1 := @tensorMapLeft S.carrier A.carrier (A.carrier × A.carrier) L.carrier
    _ _ _ g₁.toRingHom.toAlgebra algP _ _ (prodInLeft g₁ g₂)
  let i2 := @tensorMapLeft S.carrier A.carrier (A.carrier × A.carrier) L.carrier
    _ _ _ g₂.toRingHom.toAlgebra algP _ _ (prodInRight g₁ g₂)
  have hi1_tmul : ∀ (a : A.carrier) (x : L.carrier),
      i1 (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra; a ⊗ₜ[S.carrier] x) =
        ((a, 0) : A.carrier × A.carrier) ⊗ₜ[S.carrier] x := fun a x =>
    @tensorMapLeft_tmul S.carrier A.carrier (A.carrier × A.carrier) L.carrier
      _ _ _ g₁.toRingHom.toAlgebra algP _ _ (prodInLeft g₁ g₂) a x
  have hi2_tmul : ∀ (a : A.carrier) (x : L.carrier),
      i2 (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra; a ⊗ₜ[S.carrier] x) =
        ((0, a) : A.carrier × A.carrier) ⊗ₜ[S.carrier] x := fun a x =>
    @tensorMapLeft_tmul S.carrier A.carrier (A.carrier × A.carrier) L.carrier
      _ _ _ g₂.toRingHom.toAlgebra algP _ _ (prodInRight g₁ g₂) a x
  let gen : (A.carrier × A.carrier) ⊗[S.carrier] L.carrier :=
    i1 (e₁.symm 1) + i2 (e₂.symm 1)
  let fromP : (A.carrier × A.carrier) →ₗ[A.carrier × A.carrier]
      ((A.carrier × A.carrier) ⊗[S.carrier] L.carrier) :=
    { toFun := fun a => a • gen
      map_add' := fun a b => add_smul a b gen
      map_smul' := fun a b => mul_smul a b gen }
  have htoP_i1 : ∀ z, toP (i1 z) = (e₁ z, 0) := by
    let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
    let : Module S.carrier (A.carrier × A.carrier) := algP.toModule
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      have h0 : i1 0 = 0 := map_zero _
      rw [h0, map_zero, map_zero]; rfl
    | tmul a x =>
      rw [hi1_tmul]
      change (e₁ (a ⊗ₜ[S.carrier] x),
        let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
        e₂ ((0 : A.carrier) ⊗ₜ[S.carrier] x)) = (e₁ (a ⊗ₜ[S.carrier] x), 0)
      ext
      · rfl
      · let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
        rw [TensorProduct.zero_tmul, map_zero]
    | add z₁ z₂ ih₁ ih₂ =>
      have hadd : i1 (z₁ + z₂) = i1 z₁ + i1 z₂ := map_add _ z₁ z₂
      rw [hadd, map_add, map_add, ih₁, ih₂]; ext <;> simp
  have htoP_i2 : ∀ z, toP (i2 z) = (0, e₂ z) := by
    let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
    let : Module S.carrier (A.carrier × A.carrier) := algP.toModule
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      have h0 : i2 0 = 0 := map_zero _
      rw [h0, map_zero, map_zero]; rfl
    | tmul a x =>
      rw [hi2_tmul]
      change (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
        e₁ ((0 : A.carrier) ⊗ₜ[S.carrier] x),
        e₂ (a ⊗ₜ[S.carrier] x)) = (0, e₂ (a ⊗ₜ[S.carrier] x))
      ext
      · let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
        rw [TensorProduct.zero_tmul, map_zero]
      · rfl
    | add z₁ z₂ ih₁ ih₂ =>
      have hadd : i2 (z₁ + z₂) = i2 z₁ + i2 z₂ := map_add _ z₁ z₂
      rw [hadd, map_add, map_add, ih₁, ih₂]; ext <;> simp
  have hsmul_i1 : ∀ (a : A.carrier) (z),
      ((a, 0) : A.carrier × A.carrier) • i1 z =
        i1 (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra; a • z) := by
    let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
    let : Module S.carrier (A.carrier × A.carrier) := algP.toModule
    intro a z
    induction z using TensorProduct.induction_on with
    | zero =>
      have h0 : i1 0 = 0 := map_zero _
      rw [smul_zero, h0, smul_zero]
    | tmul b x =>
      rw [hi1_tmul, show a • (b ⊗ₜ[S.carrier] x) = (a * b) ⊗ₜ[S.carrier] x from rfl, hi1_tmul]
      change ((a, 0) * (b, 0)) ⊗ₜ[S.carrier] x =
        ((a * b, 0) : A.carrier × A.carrier) ⊗ₜ[S.carrier] x
      simp
    | add z₁ z₂ ih₁ ih₂ =>
      have hadd : ∀ u v, i1 (u + v) = i1 u + i1 v := map_add _
      rw [hadd, smul_add, smul_add, hadd, ih₁, ih₂]
  have hsmul_i2 : ∀ (a : A.carrier) (z),
      ((0, a) : A.carrier × A.carrier) • i2 z =
        i2 (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra; a • z) := by
    let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
    let : Module S.carrier (A.carrier × A.carrier) := algP.toModule
    intro a z
    induction z using TensorProduct.induction_on with
    | zero =>
      have h0 : i2 0 = 0 := map_zero _
      rw [smul_zero, h0, smul_zero]
    | tmul b x =>
      rw [hi2_tmul, show a • (b ⊗ₜ[S.carrier] x) = (a * b) ⊗ₜ[S.carrier] x from rfl, hi2_tmul]
      change ((0, a) * (0, b)) ⊗ₜ[S.carrier] x =
        ((0, a * b) : A.carrier × A.carrier) ⊗ₜ[S.carrier] x
      simp
    | add z₁ z₂ ih₁ ih₂ =>
      have hadd : ∀ u v, i2 (u + v) = i2 u + i2 v := map_add _
      rw [hadd, smul_add, smul_add, hadd, ih₁, ih₂]
  have hkill_12 : ∀ (a : A.carrier) (z), ((a, 0) : A.carrier × A.carrier) • i2 z = 0 := by
    let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
    let : Module S.carrier (A.carrier × A.carrier) := algP.toModule
    intro a z
    induction z using TensorProduct.induction_on with
    | zero =>
      have h0 : i2 0 = 0 := map_zero _
      rw [h0, smul_zero]
    | tmul b x =>
      rw [hi2_tmul]
      change ((a, 0) * (0, b)) ⊗ₜ[S.carrier] x = 0
      rw [show ((a, 0) : A.carrier × A.carrier) * (0, b) = 0 from by ext <;> simp,
        TensorProduct.zero_tmul]
    | add z₁ z₂ ih₁ ih₂ =>
      have hadd : i2 (z₁ + z₂) = i2 z₁ + i2 z₂ := map_add _ z₁ z₂
      rw [hadd, smul_add, ih₁, ih₂, add_zero]
  have hkill_21 : ∀ (a : A.carrier) (z), ((0, a) : A.carrier × A.carrier) • i1 z = 0 := by
    let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
    let : Module S.carrier (A.carrier × A.carrier) := algP.toModule
    intro a z
    induction z using TensorProduct.induction_on with
    | zero =>
      have h0 : i1 0 = 0 := map_zero _
      rw [h0, smul_zero]
    | tmul b x =>
      rw [hi1_tmul]
      change ((0, a) * (b, 0)) ⊗ₜ[S.carrier] x = 0
      rw [show ((0, a) : A.carrier × A.carrier) * (b, 0) = 0 from by ext <;> simp,
        TensorProduct.zero_tmul]
    | add z₁ z₂ ih₁ ih₂ =>
      have hadd : i1 (z₁ + z₂) = i1 z₁ + i1 z₂ := map_add _ z₁ z₂
      rw [hadd, smul_add, ih₁, ih₂, add_zero]
  refine ⟨LinearEquiv.ofLinearMap toP fromP ?_ ?_⟩
  · apply LinearMap.ext; intro a
    change toP (a • gen) = a
    rw [map_smul]
    dsimp only [gen]
    rw [map_add, htoP_i1, htoP_i2, e₁.apply_symm_apply, e₂.apply_symm_apply]
    ext <;> simp
  · apply LinearMap.ext; intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      change (toP (a ⊗ₜ[S.carrier] x)) • gen = a ⊗ₜ[S.carrier] x
      set c₁ := (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
        e₁ (a.1 ⊗ₜ[S.carrier] x))
      set c₂ := (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
        e₂ (a.2 ⊗ₜ[S.carrier] x))
      have hto : toP (a ⊗ₜ[S.carrier] x) = (c₁, c₂) := rfl
      rw [hto, show (c₁, c₂) = (c₁, 0) + (0, c₂) from by ext <;> simp, add_smul]
      dsimp only [gen]
      rw [smul_add, smul_add, hsmul_i1, hkill_12, hkill_21, hsmul_i2, add_zero, zero_add]
      have h1' : (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra;
          c₁ • e₁.symm 1) =
          (letI : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra;
            a.1 ⊗ₜ[S.carrier] x) := by
        let : Algebra S.carrier A.carrier := g₁.toRingHom.toAlgebra
        apply e₁.injective; simp [c₁]
      have h2' : (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra;
          c₂ • e₂.symm 1) =
          (letI : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra;
            a.2 ⊗ₜ[S.carrier] x) := by
        let : Algebra S.carrier A.carrier := g₂.toRingHom.toAlgebra
        apply e₂.injective; simp [c₂]
      rw [h1', h2', hi1_tmul, hi2_tmul, ← TensorProduct.add_tmul]
      congr 1; ext <;> simp
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

def sigma2TrivHom {R A : CAlg} (S : Sigma2Torsor R) (g : S.alg.carrier →ₐ[ℂ] A.carrier) :
    letI : Algebra R.carrier A.carrier := (g.comp S.structMap).toRingHom.toAlgebra
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    (A.carrier ⊗[R.carrier] S.alg.carrier) →ₐ[A.carrier] (A.carrier × A.carrier) :=
  letI : Algebra R.carrier A.carrier := (g.comp S.structMap).toRingHom.toAlgebra
  letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  Algebra.TensorProduct.lift
    (AlgHom.prod (AlgHom.id A.carrier A.carrier) (AlgHom.id A.carrier A.carrier))
    { toFun := fun s => (g s, g (S.inv s))
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_zero' := by simp
      map_add' := fun x y => by simp
      commutes' := fun r => by
        change (g (S.structMap r), g (S.inv (S.structMap r))) =
          (g (S.structMap r), g (S.structMap r))
        have h := S.inv.commutes r
        change S.inv (S.structMap r) = S.structMap r at h
        rw [h] }
    (fun _ _ => Commute.all _ _)

/-- Base change of `S : Sigma2Torsor R` along an `S`-algebra `g : S.alg →ₐ[ℂ] A` (with
`f = g.comp S.structMap : R →ₐ[ℂ] A`) is isomorphic as an `A`-algebra to `A × A`, sending
`id ⊗ S.inv` to `Prod.swap` and `includeRight` to `(g, g ∘ S.inv)`. -/
def sigma2_trivialize_over_alg {R A : CAlg} (S : Sigma2Torsor R)
    (g : S.alg.carrier →ₐ[ℂ] A.carrier) :
    letI : Algebra R.carrier A.carrier := (g.comp S.structMap).toRingHom.toAlgebra
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    (A.carrier ⊗[R.carrier] S.alg.carrier) ≃ₐ[A.carrier] (A.carrier × A.carrier) := by
  letI : Algebra R.carrier A.carrier := (g.comp S.structMap).toRingHom.toAlgebra
  letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  letI : Algebra S.alg.carrier A.carrier := g.toRingHom.toAlgebra
  haveI : IsScalarTower R.carrier S.alg.carrier A.carrier :=
    IsScalarTower.of_algebraMap_eq' rfl
  let gA : (A.carrier ⊗[R.carrier] S.alg.carrier) →ₐ[A.carrier] (A.carrier × A.carrier) :=
    sigma2TrivHom S g
  -- Construct explicit inverse via `exists_galois_partition S`!
  let m := Classical.choose (exists_galois_partition S)
  let a := Classical.choose (Classical.choose_spec (exists_galois_partition S))
  let b := Classical.choose
    (Classical.choose_spec (Classical.choose_spec (exists_galois_partition S)))
  have hab := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (exists_galois_partition S)))
  let invFun : (A.carrier × A.carrier) → (A.carrier ⊗[R.carrier] S.alg.carrier) := fun p =>
    ∑ i : Fin m, (p.1 * g (a i)) ⊗ₜ[R.carrier] b i +
    ∑ i : Fin m, (p.2 * g (S.inv (a i))) ⊗ₜ[R.carrier] b i
  refine AlgEquiv.ofBijective gA ⟨?_, ?_⟩
  · refine Function.LeftInverse.injective (g := invFun) fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp [invFun]
    | tmul c s =>
      simp only [gA, sigma2TrivHom, Algebra.TensorProduct.lift_tmul, AlgHom.prod_apply,
        AlgHom.id_apply, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Prod.mk_mul_mk, invFun]
      -- Use `(1 ⊗ₜ s) * x = (s ⊗ₜ 1) * x` in `S ⊗[R] S` pushed to `A ⊗[R] S`!
      let G := sigma2GaloisEquiv S
      let x : S.alg.carrier ⊗[R.carrier] S.alg.carrier := ∑ i : Fin m, a i ⊗ₜ[R.carrier] b i
      let y : S.alg.carrier ⊗[R.carrier] S.alg.carrier :=
        ∑ i : Fin m, S.inv (a i) ⊗ₜ[R.carrier] b i
      have hGx : G x = (1, 0) := by
        simp only [x, map_sum, G, sigma2GaloisEquiv_tmul]
        have hab1 : ∑ i : Fin m, a i * b i = 1 := hab.1
        have hab2 : ∑ i : Fin m, a i * S.inv (b i) = 0 := hab.2
        exact Prod.ext (by rw [Prod.fst_sum]; exact hab1) (by rw [Prod.snd_sum]; exact hab2)
      have hGy : G y = (0, 1) := by
        simp only [y, map_sum, G, sigma2GaloisEquiv_tmul]
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          have : ∑ i, S.inv (a i) * b i = S.inv (∑ i, a i * S.inv (b i)) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_mul, S.inv_inv]
          rw [this, hab.2, map_zero]
        · rw [Prod.snd_sum]
          have : ∑ i, S.inv (a i) * S.inv (b i) = S.inv (∑ i, a i * b i) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
          rw [this, hab.1, map_one]
      have hS_eq : (s ⊗ₜ[R.carrier] (1 : S.alg.carrier)) * x +
          (S.inv s ⊗ₜ[R.carrier] (1 : S.alg.carrier)) * y =
          (1 : S.alg.carrier) ⊗ₜ[R.carrier] s :=
        G.injective (by
          rw [map_add, map_mul, map_mul, hGx, hGy, sigma2GaloisEquiv_tmul, sigma2GaloisEquiv_tmul,
            sigma2GaloisEquiv_tmul]
          ext <;> simp)
      let push : (S.alg.carrier ⊗[R.carrier] S.alg.carrier) →ₗ[R.carrier]
          (A.carrier ⊗[R.carrier] S.alg.carrier) :=
        TensorProduct.map
          { toFun := fun u => c * g u
            map_add' := fun u v => by rw [map_add, mul_add]
            map_smul' := fun r u => by
              change c * g (S.structMap r * u) = (g (S.structMap r)) * (c * g u)
              rw [map_mul]; ring }
          LinearMap.id
      have hpush := congrArg push hS_eq
      have hLHS : push ((s ⊗ₜ[R.carrier] (1 : S.alg.carrier)) * x +
          (S.inv s ⊗ₜ[R.carrier] (1 : S.alg.carrier)) * y) =
          ∑ i : Fin m, (c * g s * g (a i)) ⊗ₜ[R.carrier] b i +
          ∑ i : Fin m, (c * g (S.inv s) * g (S.inv (a i))) ⊗ₜ[R.carrier] b i := by
        rw [map_add]
        congr 1
        · dsimp only [x]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          simp only [push, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.id_apply, map_mul, mul_assoc]
        · dsimp only [y]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          simp only [push, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.id_apply, map_mul, mul_assoc]
      have hRHS : push ((1 : S.alg.carrier) ⊗ₜ[R.carrier] s) = c ⊗ₜ[R.carrier] s := by
        simp [push]
      rw [← hLHS, hpush, hRHS]
    | add z₁ z₂ ih₁ ih₂ =>
      have hadd : ∀ p q, invFun (p + q) = invFun p + invFun q := fun p q => by
        dsimp only [invFun]
        have s1 : ∑ i : Fin m, ((p.1 + q.1) * g (a i)) ⊗ₜ[R.carrier] b i =
            ∑ i : Fin m, (p.1 * g (a i)) ⊗ₜ[R.carrier] b i +
            ∑ i : Fin m, (q.1 * g (a i)) ⊗ₜ[R.carrier] b i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [add_mul, TensorProduct.add_tmul]
        have s2 : ∑ i : Fin m, ((p.2 + q.2) * g (S.inv (a i))) ⊗ₜ[R.carrier] b i =
            ∑ i : Fin m, (p.2 * g (S.inv (a i))) ⊗ₜ[R.carrier] b i +
            ∑ i : Fin m, (q.2 * g (S.inv (a i))) ⊗ₜ[R.carrier] b i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [add_mul, TensorProduct.add_tmul]
        change ∑ i : Fin m, ((p.1 + q.1) * g (a i)) ⊗ₜ[R.carrier] b i +
            ∑ i : Fin m, ((p.2 + q.2) * g (S.inv (a i))) ⊗ₜ[R.carrier] b i = _
        rw [s1, s2]; abel
      rw [map_add, hadd, ih₁, ih₂]
  · intro p
    refine ⟨invFun p, ?_⟩
    dsimp only [invFun]
    rw [map_add, map_sum, map_sum]
    simp only [gA, sigma2TrivHom, Algebra.TensorProduct.lift_tmul, AlgHom.prod_apply,
      AlgHom.id_apply, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.mk_mul_mk]
    have h1 : ∑ i : Fin m, g (a i) * g (b i) = 1 := by
      have : ∑ i : Fin m, g (a i) * g (b i) = g (∑ i, a i * b i) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
      rw [this, hab.1, map_one]
    have h2 : ∑ i : Fin m, g (a i) * g (S.inv (b i)) = 0 := by
      have : ∑ i : Fin m, g (a i) * g (S.inv (b i)) = g (∑ i, a i * S.inv (b i)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
      rw [this, hab.2, map_zero]
    have h3 : ∑ i : Fin m, g (S.inv (a i)) * g (b i) = 0 := by
      have : ∑ i : Fin m, g (S.inv (a i)) * g (b i) = g (S.inv (∑ i, a i * S.inv (b i))) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, S.inv_inv]
      rw [this, hab.2, map_zero, map_zero]
    have h4 : ∑ i : Fin m, g (S.inv (a i)) * g (S.inv (b i)) = 1 := by
      have : ∑ i : Fin m, g (S.inv (a i)) * g (S.inv (b i)) = g (S.inv (∑ i, a i * b i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul]
      rw [this, hab.1, map_one, map_one]
    ext
    · simp only [Prod.fst_add, Prod.fst_sum]
      calc ∑ i : Fin m, p.1 * g (a i) * g (b i) + ∑ i : Fin m, p.2 * g (S.inv (a i)) * g (b i)
          = p.1 * (∑ i, g (a i) * g (b i)) + p.2 * (∑ i, g (S.inv (a i)) * g (b i)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        _ = p.1 := by rw [h1, h3]; ring
    · simp only [Prod.snd_add, Prod.snd_sum]
      calc ∑ i : Fin m, p.1 * g (a i) * g (S.inv (b i)) +
            ∑ i : Fin m, p.2 * g (S.inv (a i)) * g (S.inv (b i))
          = p.1 * (∑ i, g (a i) * g (S.inv (b i))) +
            p.2 * (∑ i, g (S.inv (a i)) * g (S.inv (b i))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        _ = p.2 := by rw [h2, h4]; ring

lemma sigma2_trivialize_over_alg_tmul {R A : CAlg} (S : Sigma2Torsor R)
    (g : S.alg.carrier →ₐ[ℂ] A.carrier) (a : A.carrier) (s : S.alg.carrier) :
    letI : Algebra R.carrier A.carrier := (g.comp S.structMap).toRingHom.toAlgebra
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    sigma2_trivialize_over_alg S g (a ⊗ₜ[R.carrier] s) = (a * g s, a * g (S.inv s)) := by
  let : Algebra R.carrier A.carrier := (g.comp S.structMap).toRingHom.toAlgebra
  let : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  have h : sigma2_trivialize_over_alg S g (a ⊗ₜ[R.carrier] s) =
      sigma2TrivHom S g (a ⊗ₜ[R.carrier] s) := rfl
  rw [h]
  dsimp only [sigma2TrivHom]
  simp only [Algebra.TensorProduct.lift_tmul, AlgHom.prod_apply, AlgHom.id_apply, AlgHom.coe_mk,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Prod.mk_mul_mk]

def sigma2_trivialize_over_alg_eq {R A : CAlg} (S : Sigma2Torsor R)
    (g : S.alg.carrier →ₐ[ℂ] A.carrier) (f : R.carrier →ₐ[ℂ] A.carrier)
    (hg : g.comp S.structMap = f) :
    letI : Algebra R.carrier A.carrier := f.toRingHom.toAlgebra
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    (A.carrier ⊗[R.carrier] S.alg.carrier) ≃ₐ[A.carrier] (A.carrier × A.carrier) :=
  hg ▸ sigma2_trivialize_over_alg S g

lemma sigma2_trivialize_over_alg_eq_tmul {R A : CAlg} (S : Sigma2Torsor R)
    (g : S.alg.carrier →ₐ[ℂ] A.carrier) (f : R.carrier →ₐ[ℂ] A.carrier)
    (hg : g.comp S.structMap = f) (a : A.carrier) (s : S.alg.carrier) :
    letI : Algebra R.carrier A.carrier := f.toRingHom.toAlgebra
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    sigma2_trivialize_over_alg_eq S g f hg (a ⊗ₜ[R.carrier] s) =
      (a * g s, a * g (S.inv s)) := by
  subst hg
  exact sigma2_trivialize_over_alg_tmul S g a s

/-- Transporting `e : A ⊗[R] S ≃ₐ[A] A × A` turns `(A ⊗[R] S) ⊗[S] L` into a free rank-1 module
over `A ⊗[R] S` whenever `g f₁` and `g (S.inv f₂)` are units in `A`. -/
lemma pullback_bundle_free_of_units {R A : CAlg} (S : Sigma2Torsor R) (L : LineBundle S.alg)
    (g : S.alg.carrier →ₐ[ℂ] A.carrier) (f₁ f₂ : S.alg.carrier)
    (hf₁ : Nonempty (LocalizedModule (Submonoid.powers f₁) L.carrier ≃ₗ[Localization.Away f₁]
      Localization.Away f₁))
    (hf₂ : Nonempty (LocalizedModule (Submonoid.powers f₂) L.carrier ≃ₗ[Localization.Away f₂]
      Localization.Away f₂))
    (hu₁ : IsUnit (g f₁)) (hu₂ : IsUnit (g (S.inv f₂))) :
    letI : Algebra R.carrier A.carrier := (g.comp S.structMap).toRingHom.toAlgebra
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    letI : Algebra S.alg.carrier (A.carrier ⊗[R.carrier] S.alg.carrier) :=
      Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
    Nonempty (SemilinearIso (RingEquiv.refl (A.carrier ⊗[R.carrier] S.alg.carrier))
      ((A.carrier ⊗[R.carrier] S.alg.carrier) ⊗[S.alg.carrier] L.carrier)
      (A.carrier ⊗[R.carrier] S.alg.carrier)) := by
  let : Algebra R.carrier A.carrier := (g.comp S.structMap).toRingHom.toAlgebra
  let : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
  let : Algebra S.alg.carrier (A.carrier ⊗[R.carrier] S.alg.carrier) :=
    Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  let eA := sigma2_trivialize_over_alg S g
  have h1 := lineBundle_baseChange_free_of_isUnit L g f₁ hf₁ hu₁
  have h2 := lineBundle_baseChange_free_of_isUnit L (g.comp S.invC) f₂ hf₂ hu₂
  obtain ⟨eP⟩ := lineBundle_baseChange_prod_free L g (g.comp S.invC) h1 h2
  -- Identify `(A ⊗[R] S) ⊗[S] L` with `(A × A) ⊗[S] L` along `eA : A ⊗[R] S ≃ₐ[A] A × A`!
  let algP : Algebra S.alg.carrier (A.carrier × A.carrier) :=
    (AlgHom.prod g (g.comp S.invC)).toRingHom.toAlgebra
  have heA_compat : ∀ s : S.alg.carrier,
      eA ((1 : A.carrier) ⊗ₜ[R.carrier] s) = (g s, g (S.inv s)) := fun s => by
    rw [show eA ((1 : A.carrier) ⊗ₜ[R.carrier] s) =
        ((1 : A.carrier) * g s, (1 : A.carrier) * g (S.inv s)) from
      sigma2_trivialize_over_alg_tmul S g 1 s, one_mul, one_mul]
  let bAS : (A.carrier ⊗[R.carrier] S.alg.carrier) →ₗ[S.alg.carrier] L.carrier →ₗ[S.alg.carrier]
      ((A.carrier × A.carrier) ⊗[S.alg.carrier] L.carrier) :=
    { toFun := fun z =>
        { toFun := fun x => eA z ⊗ₜ[S.alg.carrier] x
          map_add' := fun x y => TensorProduct.tmul_add _ x y
          map_smul' := fun s x => TensorProduct.tmul_smul s (eA z) x }
      map_add' := fun z₁ z₂ => by ext x; dsimp; rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun s z => by
        ext x
        change eA (((1 : A.carrier) ⊗ₜ[R.carrier] s) * z) ⊗ₜ[S.alg.carrier] x =
          ((g s, g (S.inv s)) * eA z) ⊗ₜ[S.alg.carrier] x
        rw [map_mul, heA_compat] }
  let eAS_to_P : ((A.carrier ⊗[R.carrier] S.alg.carrier) ⊗[S.alg.carrier] L.carrier) →
      ((A.carrier × A.carrier) ⊗[S.alg.carrier] L.carrier) :=
    TensorProduct.lift bAS
  let bP : (A.carrier × A.carrier) →ₗ[S.alg.carrier] L.carrier →ₗ[S.alg.carrier]
      ((A.carrier ⊗[R.carrier] S.alg.carrier) ⊗[S.alg.carrier] L.carrier) :=
    { toFun := fun p =>
        { toFun := fun x => eA.symm p ⊗ₜ[S.alg.carrier] x
          map_add' := fun x y => TensorProduct.tmul_add _ x y
          map_smul' := fun s x => TensorProduct.tmul_smul s (eA.symm p) x }
      map_add' := fun p₁ p₂ => by ext x; dsimp; rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun s p => by
        ext x
        change eA.symm ((g s, g (S.inv s)) * p) ⊗ₜ[S.alg.carrier] x =
          (((1 : A.carrier) ⊗ₜ[R.carrier] s) * eA.symm p) ⊗ₜ[S.alg.carrier] x
        have hs : eA.symm (g s, g (S.inv s)) = (1 : A.carrier) ⊗ₜ[R.carrier] s := by
          apply eA.injective; rw [eA.apply_symm_apply, heA_compat]
        rw [map_mul, hs] }
  let eP_to_AS : ((A.carrier × A.carrier) ⊗[S.alg.carrier] L.carrier) →
      ((A.carrier ⊗[R.carrier] S.alg.carrier) ⊗[S.alg.carrier] L.carrier) :=
    TensorProduct.lift bP
  refine ⟨{
    toFun := fun w => eA.symm (eP (eAS_to_P w))
    invFun := fun z => eP_to_AS (eP.symm (eA z))
    left_inv := fun w => by
      have h1 : eP_to_AS (eAS_to_P w) = w := by
        induction w using TensorProduct.induction_on with
        | zero => simp [eAS_to_P, eP_to_AS]
        | tmul z x => simp [eAS_to_P, eP_to_AS, bAS, bP]
        | add w₁ w₂ ih₁ ih₂ =>
          have ha1 : eAS_to_P (w₁ + w₂) = eAS_to_P w₁ + eAS_to_P w₂ := map_add _ _ _
          have ha2 : ∀ u v, eP_to_AS (u + v) = eP_to_AS u + eP_to_AS v := map_add _
          rw [ha1, ha2, ih₁, ih₂]
      dsimp only
      rw [eA.apply_symm_apply, eP.symm_apply_apply, h1]
    right_inv := fun z => by
      have h2 : ∀ u, eAS_to_P (eP_to_AS u) = u := fun u => by
        induction u using TensorProduct.induction_on with
        | zero => simp [eAS_to_P, eP_to_AS]
        | tmul p x => simp [eAS_to_P, eP_to_AS, bAS, bP]
        | add u₁ u₂ ih₁ ih₂ =>
          have ha1 : eP_to_AS (u₁ + u₂) = eP_to_AS u₁ + eP_to_AS u₂ := map_add _ _ _
          have ha2 : ∀ a b, eAS_to_P (a + b) = eAS_to_P a + eAS_to_P b := map_add _
          rw [ha1, ha2, ih₁, ih₂]
      dsimp only
      rw [h2, eP.apply_symm_apply, eA.symm_apply_apply]
    map_add' := fun w₁ w₂ => by
      have ha : eAS_to_P (w₁ + w₂) = eAS_to_P w₁ + eAS_to_P w₂ := map_add _ _ _
      rw [ha, map_add, map_add]
    map_smul' := fun z w => by
      have hsm : eAS_to_P (z • w) = eA z • eAS_to_P w := by
        induction w using TensorProduct.induction_on with
        | zero => simp [eAS_to_P]
        | tmul z' x =>
          change eA (z * z') ⊗ₜ[S.alg.carrier] x = (eA z * eA z') ⊗ₜ[S.alg.carrier] x
          rw [map_mul]
        | add w₁ w₂ ih₁ ih₂ =>
          have ha : ∀ u v, eAS_to_P (u + v) = eAS_to_P u + eAS_to_P v := map_add _
          rw [smul_add, ha, ha, smul_add, ih₁, ih₂]
      rw [hsm, map_smul, smul_eq_mul, map_mul, eA.symm_apply_apply]; rfl
  }⟩

/-- Abstract-chart helper for `part2_open_etaleLocallyIso` (avoids unfolding `Localization.Away`).
-/
lemma pullback_bundle_free_of_units_eq {R A : CAlg} (S : Sigma2Torsor R)
    (L : LineBundle S.alg) (g : S.alg.carrier →ₐ[ℂ] A.carrier)
    (f : R.carrier →ₐ[ℂ] A.carrier) (hg : g.comp S.structMap = f)
    (f₁ f₂ : S.alg.carrier)
    (hf₁ : Nonempty (LocalizedModule (Submonoid.powers f₁) L.carrier ≃ₗ[Localization.Away f₁]
      Localization.Away f₁))
    (hf₂ : Nonempty (LocalizedModule (Submonoid.powers f₂) L.carrier ≃ₗ[Localization.Away f₂]
      Localization.Away f₂))
    (hu₁ : IsUnit (g f₁)) (hu₂ : IsUnit (g (S.inv f₂))) :
    letI : Algebra R.carrier A.carrier := f.toRingHom.toAlgebra
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    letI : Algebra S.alg.carrier (A.carrier ⊗[R.carrier] S.alg.carrier) :=
      Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
    Nonempty (SemilinearIso (RingEquiv.refl (A.carrier ⊗[R.carrier] S.alg.carrier))
      ((A.carrier ⊗[R.carrier] S.alg.carrier) ⊗[S.alg.carrier] L.carrier)
      (A.carrier ⊗[R.carrier] S.alg.carrier)) := by
  subst hg
  exact pullback_bundle_free_of_units S L g f₁ f₂ hf₁ hf₂ hu₁ hu₂

lemma pullbackIso_of_sameBase_and_units {C : CSheaf} {R A : CAlg}
    (ξ₁ ξ₂ : Sym2GerbeObj C R) (σ₀ : Sigma2TorsorIso ξ₁.torsor ξ₂.torsor)
    (hpt₀ : C.map σ₀.toAlgHomC ξ₁.pt = ξ₂.pt)
    (f : R.carrier →ₐ[ℂ] A.carrier)
    (gA₁ : ξ₁.torsor.alg.carrier →ₐ[ℂ] A.carrier)
    (gA₂ : ξ₂.torsor.alg.carrier →ₐ[ℂ] A.carrier)
    (hg₁ : gA₁.comp ξ₁.torsor.structMap = f) (hg₂ : gA₂.comp ξ₂.torsor.structMap = f)
    (f1a f1b : ξ₁.torsor.alg.carrier) (f2a f2b : ξ₂.torsor.alg.carrier)
    (hf1a : Nonempty (LocalizedModule (Submonoid.powers f1a) ξ₁.bundle.carrier
      ≃ₗ[Localization.Away f1a] Localization.Away f1a))
    (hf1b : Nonempty (LocalizedModule (Submonoid.powers f1b) ξ₁.bundle.carrier
      ≃ₗ[Localization.Away f1b] Localization.Away f1b))
    (hf2a : Nonempty (LocalizedModule (Submonoid.powers f2a) ξ₂.bundle.carrier
      ≃ₗ[Localization.Away f2a] Localization.Away f2a))
    (hf2b : Nonempty (LocalizedModule (Submonoid.powers f2b) ξ₂.bundle.carrier
      ≃ₗ[Localization.Away f2b] Localization.Away f2b))
    (hu1a : IsUnit (gA₁ f1a)) (hu1b : IsUnit (gA₁ (ξ₁.torsor.inv f1b)))
    (hu2a : IsUnit (gA₂ f2a)) (hu2b : IsUnit (gA₂ (ξ₂.torsor.inv f2b))) :
    PullbackIso f ξ₁ ξ₂ := by
  dsimp only [PullbackIso]
  let : Algebra R.carrier A.carrier := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ R.carrier A.carrier :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let : Algebra R.carrier ξ₁.torsor.alg.carrier := ξ₁.torsor.structMap.toRingHom.toAlgebra
  let : Algebra R.carrier ξ₂.torsor.alg.carrier := ξ₂.torsor.structMap.toRingHom.toAlgebra
  let σA : (A.carrier ⊗[R.carrier] ξ₁.torsor.alg.carrier) ≃ₐ[A.carrier]
      (A.carrier ⊗[R.carrier] ξ₂.torsor.alg.carrier) :=
    Algebra.TensorProduct.congr AlgEquiv.refl σ₀.toEquiv
  refine ⟨σA, ?_, ?_, ?_⟩
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      simp only [σA, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
        AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, σ₀.comm_inv]
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  · rw [← C.map_comp, ← hpt₀, ← C.map_comp]
    refine congrArg (fun h => C.map h ξ₁.pt) ?_
    ext s
    change σA ((1 : A.carrier) ⊗ₜ[R.carrier] s) = (1 : A.carrier) ⊗ₜ[R.carrier] (σ₀.toEquiv s)
    simp only [σA, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq]
  · obtain ⟨e1⟩ := pullback_bundle_free_of_units_eq ξ₁.torsor ξ₁.bundle gA₁ f hg₁
      f1a f1b hf1a hf1b hu1a hu1b
    obtain ⟨e2⟩ := pullback_bundle_free_of_units_eq ξ₂.torsor ξ₂.bundle gA₂ f hg₂
      f2a f2b hf2a hf2b hu2a hu2b
    refine ⟨{
      toFun := fun w => e2.invFun (σA (e1.toFun w))
      invFun := fun w => e1.invFun (σA.symm (e2.toFun w))
      left_inv := fun w => by dsimp only; rw [e2.right_inv, σA.symm_apply_apply, e1.left_inv]
      right_inv := fun w => by dsimp only; rw [e1.right_inv, σA.apply_symm_apply, e2.left_inv]
      map_add' := fun x y => by
        rw [e1.map_add', map_add]
        exact e2.toAddEquiv.symm.map_add _ _
      map_smul' := fun z w => by
        have he2_inv : ∀ (s : A.carrier ⊗[R.carrier] ξ₂.torsor.alg.carrier) u,
            e2.invFun (s • u) = s • e2.invFun u := fun s u => by
          apply e2.toAddEquiv.injective
          change e2.toFun (e2.invFun (s • u)) = e2.toFun (s • e2.invFun u)
          rw [e2.right_inv, e2.map_smul', e2.right_inv]; rfl
        rw [e1.map_smul']
        change e2.invFun (σA (z * e1.toFun w)) = σA z • e2.invFun (σA (e1.toFun w))
        rw [map_mul, ← smul_eq_mul, he2_inv] }⟩

/-- Abstract-chart helper for `part3_diag_etaleLocallyIso` (avoids unfolding `Localization.Away`).
-/
lemma pullbackIso_of_diag_and_units {C : CSheaf} {R A : CAlg}
    (ξ₁ ξ₂ : Sym2GerbeObj C R) (x₀ : C.obj R)
    (hx₁ : C.map ξ₁.torsor.structMap x₀ = ξ₁.pt)
    (hx₂ : C.map ξ₂.torsor.structMap x₀ = ξ₂.pt)
    (f : R.carrier →ₐ[ℂ] A.carrier)
    (gA₁ : ξ₁.torsor.alg.carrier →ₐ[ℂ] A.carrier)
    (gA₂ : ξ₂.torsor.alg.carrier →ₐ[ℂ] A.carrier)
    (hg₁ : gA₁.comp ξ₁.torsor.structMap = f) (hg₂ : gA₂.comp ξ₂.torsor.structMap = f)
    (f1a f1b : ξ₁.torsor.alg.carrier) (f2a f2b : ξ₂.torsor.alg.carrier)
    (hf1a : Nonempty (LocalizedModule (Submonoid.powers f1a) ξ₁.bundle.carrier
      ≃ₗ[Localization.Away f1a] Localization.Away f1a))
    (hf1b : Nonempty (LocalizedModule (Submonoid.powers f1b) ξ₁.bundle.carrier
      ≃ₗ[Localization.Away f1b] Localization.Away f1b))
    (hf2a : Nonempty (LocalizedModule (Submonoid.powers f2a) ξ₂.bundle.carrier
      ≃ₗ[Localization.Away f2a] Localization.Away f2a))
    (hf2b : Nonempty (LocalizedModule (Submonoid.powers f2b) ξ₂.bundle.carrier
      ≃ₗ[Localization.Away f2b] Localization.Away f2b))
    (hu1a : IsUnit (gA₁ f1a)) (hu1b : IsUnit (gA₁ (ξ₁.torsor.inv f1b)))
    (hu2a : IsUnit (gA₂ f2a)) (hu2b : IsUnit (gA₂ (ξ₂.torsor.inv f2b))) :
    PullbackIso f ξ₁ ξ₂ := by
  dsimp only [PullbackIso]
  let : Algebra R.carrier A.carrier := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ R.carrier A.carrier :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let : Algebra R.carrier ξ₁.torsor.alg.carrier := ξ₁.torsor.structMap.toRingHom.toAlgebra
  let : Algebra R.carrier ξ₂.torsor.alg.carrier := ξ₂.torsor.structMap.toRingHom.toAlgebra
  let e1A := sigma2_trivialize_over_alg_eq ξ₁.torsor gA₁ f hg₁
  let e2A := sigma2_trivialize_over_alg_eq ξ₂.torsor gA₂ f hg₂
  let σA : (A.carrier ⊗[R.carrier] ξ₁.torsor.alg.carrier) ≃ₐ[A.carrier]
      (A.carrier ⊗[R.carrier] ξ₂.torsor.alg.carrier) :=
    e1A.trans e2A.symm
  refine ⟨σA, ?_, ?_, ?_⟩
  · have hswap1 : ∀ z, e1A (Algebra.TensorProduct.congr
        (AlgEquiv.refl : A.carrier ≃ₐ[R.carrier] A.carrier) ξ₁.torsor.inv z) =
        ((e1A z).2, (e1A z).1) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]; rfl
      | tmul a s =>
        simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
          AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, e1A,
          sigma2_trivialize_over_alg_eq_tmul, ξ₁.torsor.inv_inv]
      | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]; rfl
    have hswap2 : ∀ z, e2A (Algebra.TensorProduct.congr
        (AlgEquiv.refl : A.carrier ≃ₐ[R.carrier] A.carrier) ξ₂.torsor.inv z) =
        ((e2A z).2, (e2A z).1) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]; rfl
      | tmul a s =>
        simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
          AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, e2A,
          sigma2_trivialize_over_alg_eq_tmul, ξ₂.torsor.inv_inv]
      | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]; rfl
    intro z
    apply e2A.injective
    dsimp only [σA, AlgEquiv.trans_apply]
    rw [e2A.apply_symm_apply, hswap1, hswap2, e2A.apply_symm_apply]
  · rw [← hx₁, ← hx₂, ← C.map_comp, ← C.map_comp, ← C.map_comp]
    refine congrArg (fun h => C.map h x₀) ?_
    ext r
    change σA ((1 : A.carrier) ⊗ₜ[R.carrier] algebraMap R.carrier ξ₁.torsor.alg.carrier r) =
      (1 : A.carrier) ⊗ₜ[R.carrier] algebraMap R.carrier ξ₂.torsor.alg.carrier r
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul,
      ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact σA.commutes (f r)
  · obtain ⟨e1⟩ := pullback_bundle_free_of_units_eq ξ₁.torsor ξ₁.bundle gA₁ f hg₁
      f1a f1b hf1a hf1b hu1a hu1b
    obtain ⟨e2⟩ := pullback_bundle_free_of_units_eq ξ₂.torsor ξ₂.bundle gA₂ f hg₂
      f2a f2b hf2a hf2b hu2a hu2b
    refine ⟨{
      toFun := fun w => e2.invFun (σA (e1.toFun w))
      invFun := fun w => e1.invFun (σA.symm (e2.toFun w))
      left_inv := fun w => by dsimp only; rw [e2.right_inv, σA.symm_apply_apply, e1.left_inv]
      right_inv := fun w => by dsimp only; rw [e1.right_inv, σA.apply_symm_apply, e2.left_inv]
      map_add' := fun x y => by
        rw [e1.map_add', map_add]
        exact e2.toAddEquiv.symm.map_add _ _
      map_smul' := fun z w => by
        have he2_inv : ∀ (s : A.carrier ⊗[R.carrier] ξ₂.torsor.alg.carrier) u,
            e2.invFun (s • u) = s • e2.invFun u := fun s u => by
          apply e2.toAddEquiv.injective
          change e2.toFun (e2.invFun (s • u)) = e2.toFun (s • e2.invFun u)
          rw [e2.right_inv, e2.map_smul', e2.right_inv]; rfl
        rw [e1.map_smul']
        change e2.invFun (σA (z * e1.toFun w)) = σA z • e2.invFun (σA (e1.toFun w))
        rw [map_mul, ← smul_eq_mul, he2_inv] }⟩

lemma ideal_span_map_eq_top {A B : CAlg} (h : A.carrier →ₐ[ℂ] B.carrier)
    {ι : Type} {v : ι → A.carrier} (hv : Ideal.span (Set.range v) = ⊤) :
    Ideal.span (Set.range fun k => h (v k)) = ⊤ := by
  have h1 : (1 : B.carrier) ∈ Ideal.map h.toRingHom (Ideal.span (Set.range v)) := by
    rw [hv, Ideal.map_top]; trivial
  rw [Ideal.map_span, ← Set.range_comp] at h1
  exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one

lemma zariskiEtaleCover_map_isUnit (R : CAlg) {ι : Type} [Fintype ι] (f : ι → R.carrier)
    (hf : Ideal.span (Set.range f) = ⊤) (i : ι) :
    IsUnit ((zariskiEtaleCover R f hf).map i (f i)) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f i)) (f i)

lemma isUnit_of_map_mul4 {A B : CAlg} (g : A.carrier →ₐ[ℂ] B.carrier) {a b c d : A.carrier}
    (h : IsUnit (g ((a * b) * (c * d)))) :
    IsUnit (g a) ∧ IsUnit (g b) ∧ IsUnit (g c) ∧ IsUnit (g d) := by
  rw [map_mul] at h
  have h1 : IsUnit (g (a * b)) := isUnit_of_mul_isUnit_left h
  have h2 : IsUnit (g (c * d)) := isUnit_of_mul_isUnit_right h
  rw [map_mul] at h1 h2
  exact ⟨isUnit_of_mul_isUnit_left h1, isUnit_of_mul_isUnit_right h1,
    isUnit_of_mul_isUnit_left h2, isUnit_of_mul_isUnit_right h2⟩

/-- Open stratum étale-local connectedness: any two objects with `SameSym2Base` are
`EtaleLocallyIso`. -/
theorem part2_open_etaleLocallyIso (C : CSheaf) (R : CAlg) (ξ₁ ξ₂ : Sym2GerbeObj C R)
    (hbase : SameSym2Base ξ₁ ξ₂) : EtaleLocallyIso ξ₁ ξ₂ := by
  obtain ⟨σ₀, hpt₀⟩ := hbase
  let : Algebra R.carrier ξ₁.torsor.alg.carrier := ξ₁.torsor.structMap.toRingHom.toAlgebra
  let : Algebra R.carrier ξ₂.torsor.alg.carrier := ξ₂.torsor.structMap.toRingHom.toAlgebra
  obtain ⟨n₁, f₁, hf₁_top, hloc₁⟩ := ξ₁.bundle.locallyFreeRankOne
  obtain ⟨n₂, f₂, hf₂_top, hloc₂⟩ := ξ₂.bundle.locallyFreeRankOne
  let σInvC : ξ₂.torsor.alg.carrier →ₐ[ℂ] ξ₁.torsor.alg.carrier :=
    { toRingHom := σ₀.toEquiv.symm.toRingHom
      commutes' := fun c => by
        have h : σ₀.toEquiv (algebraMap ℂ ξ₁.torsor.alg.carrier c) =
            algebraMap ℂ ξ₂.torsor.alg.carrier c := σ₀.toAlgHomC.commutes c
        exact (congrArg σ₀.toEquiv.symm h).symm.trans (σ₀.toEquiv.symm_apply_apply _) }
  let g₂ : Fin n₂ → ξ₁.torsor.alg.carrier := fun j => σInvC (f₂ j)
  have hg₂_top : Ideal.span (Set.range g₂) = ⊤ := ideal_span_map_eq_top σInvC hf₂_top
  let h12 : Fin n₁ × Fin n₂ → ξ₁.torsor.alg.carrier := fun p => f₁ p.1 * g₂ p.2
  have hh12_top : Ideal.span (Set.range h12) = ⊤ := ideal_span_mul_eq_top hf₁_top hg₂_top
  let h12τ : Fin n₁ × Fin n₂ → ξ₁.torsor.alg.carrier := fun p => ξ₁.torsor.invC (h12 p)
  have hh12τ_top : Ideal.span (Set.range h12τ) = ⊤ := ideal_span_map_eq_top ξ₁.torsor.invC hh12_top
  let tCov : (Fin n₁ × Fin n₂) × (Fin n₁ × Fin n₂) → ξ₁.torsor.alg.carrier :=
    fun q => (f₁ q.1.1 * g₂ q.1.2) * (ξ₁.torsor.inv (f₁ q.2.1) * ξ₁.torsor.inv (g₂ q.2.2))
  have htCov_eq : tCov = fun q => h12 q.1 * h12τ q.2 := by
    funext q; dsimp only [tCov, h12, h12τ]; rw [map_mul]; rfl
  have htCov_top : Ideal.span (Set.range tCov) = ⊤ := by
    rw [htCov_eq]; exact ideal_span_mul_eq_top hh12_top hh12τ_top
  let covS := zariskiEtaleCover ξ₁.torsor.alg tCov htCov_top
  let covR := EtaleCover.compEtaleFaithfullyFlat ξ₁.torsor.structMap ξ₁.torsor.etale
    ξ₁.torsor.faithfullyFlat covS
  refine ⟨covR, fun q => ?_⟩
  have ht_unit : IsUnit (covS.map q (tCov q)) :=
    zariskiEtaleCover_map_isUnit ξ₁.torsor.alg tCov htCov_top q
  obtain ⟨hu_f1_1, hu_g2_1, hu_f1_2, hu_g2_2⟩ := isUnit_of_map_mul4 (covS.map q) ht_unit
  let gA₂ : ξ₂.torsor.alg.carrier →ₐ[ℂ] (covR.chart q).carrier := (covS.map q).comp σInvC
  have hgA₂_struct : gA₂.comp ξ₂.torsor.structMap = covR.map q := by
    ext r
    change covS.map q (σ₀.toEquiv.symm (ξ₂.torsor.structMap r)) = covS.map q (ξ₁.torsor.structMap r)
    exact congrArg (covS.map q) (σ₀.toEquiv.symm.commutes r)
  have hu_f2_2 : IsUnit (gA₂ (ξ₂.torsor.inv (f₂ q.2.2))) := by
    have hcomm : σInvC (ξ₂.torsor.inv (f₂ q.2.2)) = ξ₁.torsor.inv (g₂ q.2.2) := by
      apply σ₀.toEquiv.injective
      change σ₀.toEquiv (σ₀.toEquiv.symm (ξ₂.torsor.inv (f₂ q.2.2))) =
        σ₀.toEquiv (ξ₁.torsor.inv (σ₀.toEquiv.symm (f₂ q.2.2)))
      rw [σ₀.toEquiv.apply_symm_apply, σ₀.comm_inv, σ₀.toEquiv.apply_symm_apply]
    have hmap : gA₂ (ξ₂.torsor.inv (f₂ q.2.2)) = covS.map q (ξ₁.torsor.inv (g₂ q.2.2)) :=
      congrArg (covS.map q) hcomm
    exact hmap.symm ▸ hu_g2_2
  exact pullbackIso_of_sameBase_and_units ξ₁ ξ₂ σ₀ hpt₀ (covR.map q) (covS.map q) gA₂
    (by ext r; rfl) hgA₂_struct (f₁ q.1.1) (f₁ q.2.1) (f₂ q.1.2) (f₂ q.2.2)
    (hloc₁ q.1.1) (hloc₁ q.2.1) (hloc₂ q.1.2) (hloc₂ q.2.2)
    hu_f1_1 hu_f1_2 hu_g2_1 hu_f2_2

/-- Fiber product `S₁ ⊗_R S₂` of two `Σ₂`-torsors over `R` is étale and faithfully flat over `R`.
-/
lemma sigma2_tensor_etale_faithfullyFlat {R : CAlg} (S₁ S₂ : Sigma2Torsor R) :
    letI : Algebra R.carrier S₁.alg.carrier := S₁.structMap.toRingHom.toAlgebra
    letI : Algebra R.carrier S₂.alg.carrier := S₂.structMap.toRingHom.toAlgebra
    letI : IsScalarTower ℂ R.carrier S₁.alg.carrier :=
      IsScalarTower.of_algebraMap_eq' S₁.structMap.comp_algebraMap.symm
    let T : CAlg :=
      { carrier := S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier
        commRing := inferInstance
        algebra := Algebra.TensorProduct.leftAlgebra }
    let i₁ : S₁.alg.carrier →ₐ[ℂ] T.carrier :=
      { toRingHom := Algebra.TensorProduct.includeLeftRingHom, commutes' := fun _ => rfl }
    let fT : R.carrier →ₐ[ℂ] T.carrier := i₁.comp S₁.structMap
    @Algebra.Etale R.carrier T.carrier _ _ fT.toRingHom.toAlgebra ∧
    @Module.FaithfullyFlat R.carrier T.carrier _ _ fT.toRingHom.toAlgebra.toModule := by
  let : Algebra R.carrier S₁.alg.carrier := S₁.structMap.toRingHom.toAlgebra
  let : Algebra R.carrier S₂.alg.carrier := S₂.structMap.toRingHom.toAlgebra
  let : IsScalarTower ℂ R.carrier S₁.alg.carrier :=
    IsScalarTower.of_algebraMap_eq' S₁.structMap.comp_algebraMap.symm
  let T : CAlg :=
    { carrier := S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier
      commRing := inferInstance
      algebra := Algebra.TensorProduct.leftAlgebra }
  let i₁ : S₁.alg.carrier →ₐ[ℂ] T.carrier :=
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom, commutes' := fun _ => rfl }
  let fT : R.carrier →ₐ[ℂ] T.carrier := i₁.comp S₁.structMap
  have halgT : fT.toRingHom.toAlgebra =
      (inferInstance : Algebra R.carrier (S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  constructor
  · have : Algebra.Etale R.carrier S₁.alg.carrier := S₁.etale
    have : Algebra.Etale R.carrier S₂.alg.carrier := S₂.etale
    have : Algebra.Etale S₁.alg.carrier (S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier) :=
      Algebra.Etale.baseChange R.carrier S₂.alg.carrier S₁.alg.carrier
    have hcomp : Algebra.Etale R.carrier (S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier) :=
      Algebra.Etale.comp R.carrier S₁.alg.carrier (S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier)
    change @Algebra.Etale R.carrier (S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier) _ _
      fT.toRingHom.toAlgebra
    rw [halgT]
    exact hcomp
  · have : Module.FaithfullyFlat R.carrier S₁.alg.carrier := S₁.faithfullyFlat
    have : Module.FaithfullyFlat R.carrier S₂.alg.carrier := S₂.faithfullyFlat
    have : Module.Flat R.carrier (S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier) :=
      Module.Flat.trans R.carrier S₁.alg.carrier (S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier)
    have hff_native : Module.FaithfullyFlat R.carrier
        (S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier) := by
      refine Module.FaithfullyFlat.of_comap_surjective fun 𝔭 => ?_
      obtain ⟨𝔮₁, h𝔮₁⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R.carrier)
        (B := S₁.alg.carrier) 𝔭
      obtain ⟨𝔮₂, h𝔮₂⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R.carrier)
        (B := S₂.alg.carrier) 𝔭
      obtain ⟨𝔯, h𝔯⟩ := exists_primeSpectrum_tensorProduct 𝔮₁ 𝔮₂ (h𝔮₁.trans h𝔮₂.symm)
      refine ⟨𝔯, ?_⟩
      change PrimeSpectrum.comap (algebraMap R.carrier S₁.alg.carrier)
        (PrimeSpectrum.comap Algebra.TensorProduct.includeLeftRingHom 𝔯) = 𝔭
      rw [h𝔯, h𝔮₁]
    change @Module.FaithfullyFlat R.carrier (S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier) _ _
      fT.toRingHom.toAlgebra.toModule
    rw [halgT]
    exact hff_native

/-- Common étale faithfully flat cover `T = S₁ ⊗_R S₂` for two `Σ₂`-torsors over `R`. -/
lemma exists_sigma2_common_cover {R : CAlg} (S₁ S₂ : Sigma2Torsor R) :
    ∃ (T : CAlg) (fT : R.carrier →ₐ[ℂ] T.carrier)
      (i₁ : S₁.alg.carrier →ₐ[ℂ] T.carrier) (i₂ : S₂.alg.carrier →ₐ[ℂ] T.carrier),
      i₁.comp S₁.structMap = fT ∧
      i₂.comp S₂.structMap = fT ∧
      @Algebra.Etale R.carrier T.carrier _ _ fT.toRingHom.toAlgebra ∧
      @Module.FaithfullyFlat R.carrier T.carrier _ _ fT.toRingHom.toAlgebra.toModule := by
  let : Algebra R.carrier S₁.alg.carrier := S₁.structMap.toRingHom.toAlgebra
  let : Algebra R.carrier S₂.alg.carrier := S₂.structMap.toRingHom.toAlgebra
  let : IsScalarTower ℂ R.carrier S₁.alg.carrier :=
    IsScalarTower.of_algebraMap_eq' S₁.structMap.comp_algebraMap.symm
  let T : CAlg :=
    { carrier := S₁.alg.carrier ⊗[R.carrier] S₂.alg.carrier
      commRing := inferInstance
      algebra := Algebra.TensorProduct.leftAlgebra }
  let i₁ : S₁.alg.carrier →ₐ[ℂ] T.carrier :=
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom
      commutes' := fun _ => rfl }
  let i₂ : S₂.alg.carrier →ₐ[ℂ] T.carrier :=
    { toRingHom := Algebra.TensorProduct.includeRight.toRingHom
      commutes' := fun c => by
        have h1 : algebraMap ℂ S₂.alg.carrier c =
            S₂.structMap (algebraMap ℂ R.carrier c) :=
          (S₂.structMap.commutes c).symm
        rw [h1]
        change (1 : S₁.alg.carrier) ⊗ₜ[R.carrier]
            (algebraMap R.carrier S₂.alg.carrier (algebraMap ℂ R.carrier c)) =
          (algebraMap ℂ S₁.alg.carrier c) ⊗ₜ[R.carrier] (1 : S₂.alg.carrier)
        rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
        exact congrArg (· ⊗ₜ[R.carrier] (1 : S₂.alg.carrier))
          (S₁.structMap.commutes c) }
  let fT : R.carrier →ₐ[ℂ] T.carrier := i₁.comp S₁.structMap
  have hfT2 : i₂.comp S₂.structMap = fT := by
    ext r
    change (1 : S₁.alg.carrier) ⊗ₜ[R.carrier] (algebraMap R.carrier S₂.alg.carrier r) =
      (algebraMap R.carrier S₁.alg.carrier r) ⊗ₜ[R.carrier] (1 : S₂.alg.carrier)
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
  obtain ⟨hetT, hffT⟩ := sigma2_tensor_etale_faithfullyFlat S₁ S₂
  exact ⟨T, fT, i₁, i₂, rfl, hfT2, hetT, hffT⟩

/-- Given 4 finite generating families of `T`, produces an `EtaleCover R` factoring through an
étale faithfully flat `fT : R → T` such that every chart makes an element of each family a unit.
-/
lemma exists_etaleCover_units4 {R T : CAlg} (fT : R.carrier →ₐ[ℂ] T.carrier)
    (hetT : @Algebra.Etale R.carrier T.carrier _ _ fT.toRingHom.toAlgebra)
    (hffT : @Module.FaithfullyFlat R.carrier T.carrier _ _ fT.toRingHom.toAlgebra.toModule)
    {n₁ n₂ : ℕ} (u₁ u₁τ : Fin n₁ → T.carrier) (u₂ u₂τ : Fin n₂ → T.carrier)
    (hu1 : Ideal.span (Set.range u₁) = ⊤) (hu1τ : Ideal.span (Set.range u₁τ) = ⊤)
    (hu2 : Ideal.span (Set.range u₂) = ⊤) (hu2τ : Ideal.span (Set.range u₂τ) = ⊤) :
    ∃ cov : EtaleCover R, ∀ q : cov.idx,
      ∃ (hT : T.carrier →ₐ[ℂ] (cov.chart q).carrier)
        (a₁ b₁ : Fin n₁) (a₂ b₂ : Fin n₂),
        hT.comp fT = cov.map q ∧
        IsUnit (hT (u₁ a₁)) ∧ IsUnit (hT (u₁τ b₁)) ∧
        IsUnit (hT (u₂ a₂)) ∧ IsUnit (hT (u₂τ b₂)) := by
  let u12 : Fin n₁ × Fin n₁ → T.carrier := fun p => u₁ p.1 * u₁τ p.2
  have hu12 : Ideal.span (Set.range u12) = ⊤ := ideal_span_mul_eq_top hu1 hu1τ
  let u34 : Fin n₂ × Fin n₂ → T.carrier := fun p => u₂ p.1 * u₂τ p.2
  have hu34 : Ideal.span (Set.range u34) = ⊤ := ideal_span_mul_eq_top hu2 hu2τ
  let tCov : (Fin n₁ × Fin n₁) × (Fin n₂ × Fin n₂) → T.carrier :=
    fun q => u12 q.1 * u34 q.2
  have htCov_top : Ideal.span (Set.range tCov) = ⊤ := ideal_span_mul_eq_top hu12 hu34
  let covT := zariskiEtaleCover T tCov htCov_top
  let covR := EtaleCover.compEtaleFaithfullyFlat fT hetT hffT covT
  refine ⟨covR, fun q => ?_⟩
  have ht_unit : IsUnit (covT.map q (tCov q)) :=
    zariskiEtaleCover_map_isUnit T tCov htCov_top q
  obtain ⟨h1, h2, h3, h4⟩ := isUnit_of_map_mul4 (covT.map q) ht_unit
  exact ⟨covT.map q, q.1.1, q.1.2, q.2.1, q.2.2, rfl, h1, h2, h3, h4⟩

/-- Closed diagonal stratum étale-local connectedness: any two diagonal objects over the same
`x₀ ∈ C(R)` are `EtaleLocallyIso`. -/
theorem part3_diag_etaleLocallyIso (C : CSheaf) (R : CAlg) (ξ₁ ξ₂ : Sym2GerbeObj C R)
    (x₀ : C.obj R) (hx₁ : C.map ξ₁.torsor.structMap x₀ = ξ₁.pt)
    (hx₂ : C.map ξ₂.torsor.structMap x₀ = ξ₂.pt) :
    EtaleLocallyIso ξ₁ ξ₂ := by
  obtain ⟨T, fT, i₁, i₂, hfT1, hfT2, hetT, hffT⟩ :=
    exists_sigma2_common_cover ξ₁.torsor ξ₂.torsor
  obtain ⟨n₁, f₁, hf₁_top, hloc₁⟩ := ξ₁.bundle.locallyFreeRankOne
  obtain ⟨n₂, f₂, hf₂_top, hloc₂⟩ := ξ₂.bundle.locallyFreeRankOne
  let u₁ : Fin n₁ → T.carrier := fun k => i₁ (f₁ k)
  let u₁τ : Fin n₁ → T.carrier := fun k => i₁ (ξ₁.torsor.inv (f₁ k))
  let u₂ : Fin n₂ → T.carrier := fun k => i₂ (f₂ k)
  let u₂τ : Fin n₂ → T.carrier := fun k => i₂ (ξ₂.torsor.inv (f₂ k))
  have hu1_top : Ideal.span (Set.range u₁) = ⊤ := ideal_span_map_eq_top i₁ hf₁_top
  have hu1τ_top : Ideal.span (Set.range u₁τ) = ⊤ :=
    ideal_span_map_eq_top (i₁.comp ξ₁.torsor.invC) hf₁_top
  have hu2_top : Ideal.span (Set.range u₂) = ⊤ := ideal_span_map_eq_top i₂ hf₂_top
  have hu2τ_top : Ideal.span (Set.range u₂τ) = ⊤ :=
    ideal_span_map_eq_top (i₂.comp ξ₂.torsor.invC) hf₂_top
  obtain ⟨covR, hcov⟩ := exists_etaleCover_units4 fT hetT hffT u₁ u₁τ u₂ u₂τ
    hu1_top hu1τ_top hu2_top hu2τ_top
  refine ⟨covR, fun q => ?_⟩
  obtain ⟨hT, a₁, b₁, a₂, b₂, hhT, hu_11, hu_12, hu_21, hu_22⟩ := hcov q
  let gA₁ : ξ₁.torsor.alg.carrier →ₐ[ℂ] (covR.chart q).carrier := hT.comp i₁
  let gA₂ : ξ₂.torsor.alg.carrier →ₐ[ℂ] (covR.chart q).carrier := hT.comp i₂
  have hg1_eq : gA₁.comp ξ₁.torsor.structMap = covR.map q := by
    rw [AlgHom.comp_assoc, hfT1, hhT]
  have hg2_eq : gA₂.comp ξ₂.torsor.structMap = covR.map q := by
    rw [AlgHom.comp_assoc, hfT2, hhT]
  exact pullbackIso_of_diag_and_units ξ₁ ξ₂ x₀ hx₁ hx₂ (covR.map q) gA₁ gA₂
    hg1_eq hg2_eq (f₁ a₁) (f₁ b₁) (f₂ a₂) (f₂ b₂)
    (hloc₁ a₁) (hloc₁ b₁) (hloc₂ a₂) (hloc₂ b₂)
    hu_11 hu_12 hu_21 hu_22

/-! ### Section 5: Smooth Projective Curve `P1 : CSheaf` and Explicit Non-Constant Open Band -/

lemma spanMap_id (R : CAlg) (M : Submodule R.carrier (R.carrier × R.carrier)) :
    spanMap (AlgHom.id ℂ R.carrier) M = M := by
  dsimp only [spanMap]
  have : Prod.map (AlgHom.id ℂ R.carrier) (AlgHom.id ℂ R.carrier) '' (M : Set _) = (M : Set _) := by
    ext p; simp
  rw [this, Submodule.span_eq]

lemma spanMap_comp {R S T : CAlg} (g : S.carrier →ₐ[ℂ] T.carrier) (f : R.carrier →ₐ[ℂ] S.carrier)
    (M : Submodule R.carrier (R.carrier × R.carrier)) :
    spanMap (g.comp f) M = spanMap g (spanMap f M) := by
  dsimp only [spanMap]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact Submodule.subset_span ⟨Prod.map f f v, Submodule.subset_span ⟨v, hv, rfl⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    let target := Submodule.span T.carrier (Prod.map (g.comp f) (g.comp f) '' (M : Set _))
    let K : Submodule S.carrier (S.carrier × S.carrier) :=
      { carrier := { u | Prod.map g g u ∈ target }
        add_mem' := fun {x y} hx hy => by
          change Prod.map g g (x + y) ∈ target
          rw [show Prod.map g g (x + y) = Prod.map g g x + Prod.map g g y from by
            ext <;> simp [map_add]]
          exact target.add_mem hx hy
        zero_mem' := by
          change Prod.map g g 0 ∈ target
          rw [show Prod.map g g 0 = 0 from by ext <;> simp]
          exact target.zero_mem
        smul_mem' := fun s x hx => by
          change Prod.map g g (s • x) ∈ target
          rw [show Prod.map g g (s • x) = g s • Prod.map g g x from by
            ext <;> simp [map_mul]]
          exact target.smul_mem (g s) hx }
    have hle : Submodule.span S.carrier (Prod.map f f '' (M : Set _)) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact Submodule.subset_span ⟨v, hv, rfl⟩
    exact hle hw

lemma spanMap_singleton {R S : CAlg} (f : R.carrier →ₐ[ℂ] S.carrier) (v : R.carrier × R.carrier) :
    spanMap f (Submodule.span R.carrier {v}) = Submodule.span S.carrier {Prod.map f f v} := by
  dsimp only [spanMap]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    change w ∈ Submodule.span R.carrier {v} at hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨r, rfl⟩ := hw
    change Prod.map f f (r • v) ∈ Submodule.span S.carrier {Prod.map f f v}
    rw [Submodule.mem_span_singleton]
    exact ⟨f r, by ext <;> simp⟩
  · rw [Submodule.span_le]
    rintro _ rfl
    exact Submodule.subset_span ⟨v, Submodule.subset_span rfl, rfl⟩

/-- Faithfully flat descent of submodules `M ⊆ R × R`: `{v ∈ R × R | f v ∈ spanMap f M} = M`. -/
lemma mem_of_mem_spanMap_faithfullyFlat {R S : CAlg} (f : R.carrier →ₐ[ℂ] S.carrier)
    (hff : @Module.FaithfullyFlat R.carrier S.carrier _ _ f.toRingHom.toAlgebra.toModule)
    (M : Submodule R.carrier (R.carrier × R.carrier)) (v : R.carrier × R.carrier)
    (hv : Prod.map f f v ∈ spanMap f M) : v ∈ M := by
  let : Algebra R.carrier S.carrier := f.toRingHom.toAlgebra
  have : Module.FaithfullyFlat R.carrier S.carrier := hff
  let Q := (R.carrier × R.carrier) ⧸ M
  let q : (R.carrier × R.carrier) →ₗ[R.carrier] Q := M.mkQ
  let Ψ : (S.carrier × S.carrier) →ₗ[S.carrier] (S.carrier ⊗[R.carrier] Q) :=
    { toFun := fun p => p.1 ⊗ₜ[R.carrier] q (1, 0) + p.2 ⊗ₜ[R.carrier] q (0, 1)
      map_add' := fun p₁ p₂ => by
        dsimp; rw [TensorProduct.add_tmul, TensorProduct.add_tmul]; abel
      map_smul' := fun s p => by
        dsimp; rw [smul_add]; rfl }
  have hΨ_map : ∀ w : R.carrier × R.carrier,
      Ψ (Prod.map f f w) = (1 : S.carrier) ⊗ₜ[R.carrier] q w := by
    intro w
    have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
    conv_rhs => rw [hw, map_add, map_smul, map_smul, TensorProduct.tmul_add,
      ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, mul_one]
    rfl
  have hΨ_vanish : ∀ u ∈ spanMap f M, Ψ u = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ (map_zero Ψ)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun s x _ hx => by rw [map_smul, hx, smul_zero]) hu
    rintro _ ⟨w, hw, rfl⟩
    rw [hΨ_map]
    change (1 : S.carrier) ⊗ₜ[R.carrier] (Submodule.Quotient.mk w : Q) = 0
    rw [(Submodule.Quotient.mk_eq_zero M).mpr hw, TensorProduct.tmul_zero]
  have h0 : (1 : S.carrier) ⊗ₜ[R.carrier] q v = 0 := by
    rw [← hΨ_map v]; exact hΨ_vanish _ hv
  have hqv : q v = 0 :=
    (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := R.carrier) (A := S.carrier) (M := Q)
      (q v)).mp h0
  exact (Submodule.Quotient.mk_eq_zero M).mp hqv

/-- Construction of the smooth projective curve `ℙ¹_ℂ` as a `CScheaf` with `P1.obj R = P1Obj R`. -/
def P1Sheaf : CSheaf where
  obj := P1Obj
  map := fun {R S} f M =>
    ⟨spanMap f M.1, by
      obtain ⟨cov, hcov⟩ := M.2
      refine ⟨EtaleCover.baseChange f cov, fun i => ?_⟩
      obtain ⟨v, ⟨a, b, hab⟩, hv⟩ := hcov i
      let : Algebra R.carrier (cov.chart i).carrier := (cov.map i).toRingHom.toAlgebra
      let : Algebra R.carrier S.carrier := f.toRingHom.toAlgebra
      let : IsScalarTower ℂ R.carrier S.carrier :=
        IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
      let incR : (cov.chart i).carrier →ₐ[ℂ] ((EtaleCover.baseChange f cov).chart i).carrier :=
        { toRingHom := Algebra.TensorProduct.includeRight.toRingHom
          commutes' := fun c => by
            have h1 : algebraMap ℂ (cov.chart i).carrier c =
                cov.map i (algebraMap ℂ R.carrier c) := ((cov.map i).commutes c).symm
            rw [h1]
            change (1 : S.carrier) ⊗ₜ[R.carrier]
                (algebraMap R.carrier (cov.chart i).carrier (algebraMap ℂ R.carrier c)) =
              (algebraMap ℂ S.carrier c) ⊗ₜ[R.carrier] (1 : (cov.chart i).carrier)
            rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
            exact congrArg (· ⊗ₜ[R.carrier] (1 : (cov.chart i).carrier)) (f.commutes c) }
      refine ⟨Prod.map incR incR v, ⟨incR a, incR b, by
        dsimp; rw [← map_mul, ← map_mul, ← map_add, hab, map_one]⟩, ?_⟩
      have hcomm : ((EtaleCover.baseChange f cov).map i).comp f = incR.comp (cov.map i) := by
        ext r
        change (f r) ⊗ₜ[R.carrier] (1 : (cov.chart i).carrier) =
          (1 : S.carrier) ⊗ₜ[R.carrier] (cov.map i r)
        exact Algebra.TensorProduct.tmul_one_eq_one_tmul r
      rw [← spanMap_comp, hcomm, spanMap_comp, hv, spanMap_singleton]⟩
  map_id M := Subtype.ext (spanMap_id _ M.1)
  map_comp g f M := Subtype.ext (spanMap_comp g f M.1)
  sigma2Descent := fun {R} S => by
    refine ⟨?_, ?_⟩
    · intro M₁ M₂ h
      have h1 : spanMap S.structMap M₁.1 = spanMap S.structMap M₂.1 :=
        congrArg (fun z => z.1.1) h
      apply Subtype.ext; ext v
      constructor
      · intro hv
        have : Prod.map S.structMap S.structMap v ∈ spanMap S.structMap M₂.1 :=
          h1 ▸ Submodule.subset_span ⟨v, hv, rfl⟩
        exact mem_of_mem_spanMap_faithfullyFlat S.structMap S.faithfullyFlat M₂.1 v this
      · intro hv
        have : Prod.map S.structMap S.structMap v ∈ spanMap S.structMap M₁.1 :=
          h1.symm ▸ Submodule.subset_span ⟨v, hv, rfl⟩
        exact mem_of_mem_spanMap_faithfullyFlat S.structMap S.faithfullyFlat M₁.1 v this
    · rintro ⟨N, hNinv⟩
      let M : Submodule R.carrier (R.carrier × R.carrier) :=
        { carrier := { v | Prod.map S.structMap S.structMap v ∈ N.1 }
          add_mem' := fun {a b} ha hb => by
            show Prod.map S.structMap S.structMap (a + b) ∈ N.1
            rw [show Prod.map S.structMap S.structMap (a + b) =
                Prod.map S.structMap S.structMap a + Prod.map S.structMap S.structMap b from by
              ext <;> simp [map_add]]
            exact N.1.add_mem ha hb
          zero_mem' := by
            show Prod.map S.structMap S.structMap 0 ∈ N.1
            rw [show Prod.map S.structMap S.structMap 0 = 0 from by ext <;> simp]
            exact N.1.zero_mem
          smul_mem' := fun r v hv => by
            show Prod.map S.structMap S.structMap (r • v) ∈ N.1
            rw [show Prod.map S.structMap S.structMap (r • v) =
                S.structMap r • Prod.map S.structMap S.structMap v from by
              ext <;> simp [map_mul]]
            exact N.1.smul_mem (S.structMap r) hv }
      have hspan : spanMap S.structMap M = N.1 := by
        apply le_antisymm
        · dsimp only [spanMap]; rw [Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩; exact hv
        · intro w hw
          obtain ⟨m, a, b, hab1, hab0⟩ := exists_galois_partition S
          have hτw : Prod.map S.invC S.invC w ∈ N.1 := by
            have h1 : spanMap S.invC N.1 = N.1 := congrArg Subtype.val hNinv
            rw [← h1]; exact Submodule.subset_span ⟨w, hw, rfl⟩
          have hv_mem : ∀ i : Fin m, ∃ v : R.carrier × R.carrier,
              Prod.map S.structMap S.structMap v =
                b i • w + S.inv (b i) • Prod.map S.invC S.invC w ∧ v ∈ M := by
            intro i
            set u := b i • w + S.inv (b i) • Prod.map S.invC S.invC w
            have hu_in : u ∈ N.1 := N.1.add_mem (N.1.smul_mem _ hw) (N.1.smul_mem _ hτw)
            have hf1 : S.inv u.1 = u.1 := by
              have hu1 : u.1 = b i * w.1 + S.inv (b i) * S.inv w.1 := rfl
              rw [hu1, map_add, map_mul, map_mul, S.inv_inv, S.inv_inv, add_comm]
            have hf2 : S.inv u.2 = u.2 := by
              have hu2 : u.2 = b i * w.2 + S.inv (b i) * S.inv w.2 := rfl
              rw [hu2, map_add, map_mul, map_mul, S.inv_inv, S.inv_inv, add_comm]
            obtain ⟨r₁, hr₁⟩ := (sigma2_inv_fixed_iff S u.1).mp hf1
            obtain ⟨r₂, hr₂⟩ := (sigma2_inv_fixed_iff S u.2).mp hf2
            have heq : Prod.map S.structMap S.structMap (r₁, r₂) = u := Prod.ext hr₁ hr₂
            exact ⟨(r₁, r₂), heq, show Prod.map S.structMap S.structMap (r₁, r₂) ∈ N.1 by
              rw [heq]; exact hu_in⟩
          have hw_sum : w =
              ∑ i : Fin m, a i • (b i • w + S.inv (b i) • Prod.map S.invC S.invC w) := by
            ext
            · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_add,
                Finset.sum_add_distrib]
              calc w.1 = (∑ i, a i * b i) * w.1 + (∑ i, a i * S.inv (b i)) * S.inv w.1 := by
                    rw [hab1, hab0]; ring
                _ = ∑ i, a i * (b i * w.1) + ∑ i, a i * (S.inv (b i) * S.inv w.1) := by
                    rw [Finset.sum_mul, Finset.sum_mul]
                    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
            · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_add,
                Finset.sum_add_distrib]
              calc w.2 = (∑ i, a i * b i) * w.2 + (∑ i, a i * S.inv (b i)) * S.inv w.2 := by
                    rw [hab1, hab0]; ring
                _ = ∑ i, a i * (b i * w.2) + ∑ i, a i * (S.inv (b i) * S.inv w.2) := by
                    rw [Finset.sum_mul, Finset.sum_mul]
                    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
          rw [hw_sum]
          refine Submodule.sum_mem _ fun i _ => ?_
          obtain ⟨v, hv_eq, hv_M⟩ := hv_mem i
          rw [← hv_eq]
          exact Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨v, hv_M, rfl⟩)
      have hM_cov : ∃ cov : EtaleCover R, ∀ i : cov.idx,
          ∃ v : (cov.chart i).carrier × (cov.chart i).carrier,
            IsUnimodularVec (cov.chart i) v ∧
            spanMap (cov.map i) M = Submodule.span (cov.chart i).carrier {v} := by
        obtain ⟨covS, hcovS⟩ := N.2
        refine ⟨EtaleCover.compEtaleFaithfullyFlat S.structMap S.etale S.faithfullyFlat covS,
          fun i => ?_⟩
        obtain ⟨v, hv_uni, hv_eq⟩ := hcovS i
        refine ⟨v, hv_uni, ?_⟩
        change spanMap ((covS.map i).comp S.structMap) M = _
        rw [spanMap_comp, hspan, hv_eq]; rfl
      exact ⟨⟨M, hM_cov⟩, Subtype.ext (Subtype.ext hspan)⟩
  field_inj := fun {K L} _ _ _ _ f M₁ M₂ h => by
    let : Algebra K L := f.toRingHom.toAlgebra
    have hff : @Module.FaithfullyFlat K L _ _ f.toRingHom.toAlgebra.toModule := inferInstance
    have h1 : spanMap (R := CAlg.of K) (S := CAlg.of L) f M₁.1 =
        spanMap (R := CAlg.of K) (S := CAlg.of L) f M₂.1 := congrArg Subtype.val h
    apply Subtype.ext; ext v
    constructor
    · intro hv
      exact mem_of_mem_spanMap_faithfullyFlat (R := CAlg.of K) (S := CAlg.of L) f hff M₂.1 v
        (h1 ▸ Submodule.subset_span ⟨v, hv, rfl⟩)
    · intro hv
      exact mem_of_mem_spanMap_faithfullyFlat (R := CAlg.of K) (S := CAlg.of L) f hff M₁.1 v
        (h1.symm ▸ Submodule.subset_span ⟨v, hv, rfl⟩)
  prod_inj R₁ R₂ M₁ M₂ h := by
    let P := CAlg.prod R₁ R₂
    let f1 : P.carrier →ₐ[ℂ] R₁.carrier := AlgHom.fst ℂ R₁.carrier R₂.carrier
    let f2 : P.carrier →ₐ[ℂ] R₂.carrier := AlgHom.snd ℂ R₁.carrier R₂.carrier
    have hfst : spanMap (R := P) (S := R₁) f1 M₁.1 = spanMap (R := P) (S := R₁) f1 M₂.1 :=
      congrArg (fun p => p.1.1) h
    have hsnd : spanMap (R := P) (S := R₂) f2 M₁.1 = spanMap (R := P) (S := R₂) f2 M₂.1 :=
      congrArg (fun p => p.2.1) h
    have hrec : ∀ (M : Submodule P.carrier (P.carrier × P.carrier))
        (v : P.carrier × P.carrier),
        Prod.map f1 f1 v ∈ spanMap (R := P) (S := R₁) f1 M →
        Prod.map f2 f2 v ∈ spanMap (R := P) (S := R₂) f2 M →
        v ∈ M := by
      intro M v hv1 hv2
      let mkP : R₁.carrier → R₂.carrier → P.carrier := Prod.mk
      let K1 : Submodule R₁.carrier (R₁.carrier × R₁.carrier) :=
        { carrier := { w | (mkP w.1 0, mkP w.2 0) ∈ M }
          add_mem' := fun {x y} hx hy => by
            show (mkP (x.1 + y.1) 0, mkP (x.2 + y.2) 0) ∈ M
            have heq : (mkP (x.1 + y.1) 0, mkP (x.2 + y.2) 0) =
                (mkP x.1 0, mkP x.2 0) + (mkP y.1 0, mkP y.2 0) := by
              apply Prod.ext <;> exact Prod.ext rfl (add_zero (0 : R₂.carrier)).symm
            rw [heq]; exact M.add_mem hx hy
          zero_mem' := M.zero_mem
          smul_mem' := fun r x hx => by
            show (mkP (r * x.1) 0, mkP (r * x.2) 0) ∈ M
            have heq : (mkP (r * x.1) 0, mkP (r * x.2) 0) =
                mkP r 0 • (mkP x.1 0, mkP x.2 0) := by
              apply Prod.ext <;> exact Prod.ext rfl (mul_zero (0 : R₂.carrier)).symm
            rw [heq]; exact M.smul_mem (mkP r 0) hx }
      have hK1 : spanMap (R := P) (S := R₁) f1 M ≤ K1 := by
        dsimp only [spanMap]; rw [Submodule.span_le]
        rintro _ ⟨u, hu, rfl⟩
        show (mkP u.1.1 0, mkP u.2.1 0) ∈ M
        have heq : (mkP u.1.1 0, mkP u.2.1 0) = mkP 1 0 • u := by
          apply Prod.ext <;> exact Prod.ext (one_mul _).symm (zero_mul _).symm
        rw [heq]; exact M.smul_mem (mkP 1 0) hu
      let K2 : Submodule R₂.carrier (R₂.carrier × R₂.carrier) :=
        { carrier := { w | (mkP 0 w.1, mkP 0 w.2) ∈ M }
          add_mem' := fun {x y} hx hy => by
            show (mkP 0 (x.1 + y.1), mkP 0 (x.2 + y.2)) ∈ M
            have heq : (mkP 0 (x.1 + y.1), mkP 0 (x.2 + y.2)) =
                (mkP 0 x.1, mkP 0 x.2) + (mkP 0 y.1, mkP 0 y.2) := by
              apply Prod.ext <;> exact Prod.ext (add_zero (0 : R₁.carrier)).symm rfl
            rw [heq]; exact M.add_mem hx hy
          zero_mem' := M.zero_mem
          smul_mem' := fun r x hx => by
            show (mkP 0 (r * x.1), mkP 0 (r * x.2)) ∈ M
            have heq : (mkP 0 (r * x.1), mkP 0 (r * x.2)) =
                mkP 0 r • (mkP 0 x.1, mkP 0 x.2) := by
              apply Prod.ext <;> exact Prod.ext (mul_zero (0 : R₁.carrier)).symm rfl
            rw [heq]; exact M.smul_mem (mkP 0 r) hx }
      have hK2 : spanMap (R := P) (S := R₂) f2 M ≤ K2 := by
        dsimp only [spanMap]; rw [Submodule.span_le]
        rintro _ ⟨u, hu, rfl⟩
        show (mkP 0 u.1.2, mkP 0 u.2.2) ∈ M
        have heq : (mkP 0 u.1.2, mkP 0 u.2.2) = mkP 0 1 • u := by
          apply Prod.ext <;> exact Prod.ext (zero_mul _).symm (one_mul _).symm
        rw [heq]; exact M.smul_mem (mkP 0 1) hu
      have h1 : (mkP v.1.1 0, mkP v.2.1 0) ∈ M := hK1 hv1
      have h2 : (mkP 0 v.1.2, mkP 0 v.2.2) ∈ M := hK2 hv2
      have hv_eq : v = (mkP v.1.1 0, mkP v.2.1 0) + (mkP 0 v.1.2, mkP 0 v.2.2) := by
        apply Prod.ext <;> exact Prod.ext (add_zero _).symm (zero_add _).symm
      rw [hv_eq]; exact M.add_mem h1 h2
    apply Subtype.ext; ext v
    exact ⟨fun hv => hrec M₂.1 v (hfst ▸ Submodule.subset_span ⟨v, hv, rfl⟩)
              (hsnd ▸ Submodule.subset_span ⟨v, hv, rfl⟩),
           fun hv => hrec M₁.1 v (hfst.symm ▸ Submodule.subset_span ⟨v, hv, rfl⟩)
              (hsnd.symm ▸ Submodule.subset_span ⟨v, hv, rfl⟩)⟩

/-- Affine chart `𝔸¹(R) ↪ ℙ¹(R)` sending `t ∈ R` to `R • (1, t) ⊆ R × R`. -/
def p1Affine (R : CAlg) (t : R.carrier) : P1Obj R :=
  ⟨Submodule.span R.carrier {(1, t)},
    ⟨{ idx := Unit
       fintype_idx := inferInstance
       chart := fun _ => R
       map := fun _ => AlgHom.id ℂ R.carrier
       etale := fun _ => by
         have heq : (AlgHom.id ℂ R.carrier).toRingHom.toAlgebra = Algebra.id R.carrier :=
           Algebra.algebra_ext _ _ fun _ => rfl
         change @Algebra.Etale R.carrier R.carrier _ _ (AlgHom.id ℂ R.carrier).toRingHom.toAlgebra
         rw [heq]
         exact inferInstance
       surj := fun 𝔭 => ⟨(), 𝔭, rfl⟩ },
     fun _ => ⟨(1, t), ⟨1, 0, by simp⟩, spanMap_id R _⟩⟩⟩

lemma p1Affine_map {R S : CAlg} (f : R.carrier →ₐ[ℂ] S.carrier) (t : R.carrier) :
    P1Sheaf.map f (p1Affine R t) = p1Affine S (f t) := by
  apply Subtype.ext
  change spanMap f (Submodule.span R.carrier {(1, t)}) = Submodule.span S.carrier {(1, f t)}
  rw [spanMap_singleton]; simp

lemma p1Affine_injective (R : CAlg) {t₁ t₂ : R.carrier}
    (h : p1Affine R t₁ = p1Affine R t₂) : t₁ = t₂ := by
  have hmem : ((1, t₁) : R.carrier × R.carrier) ∈ Submodule.span R.carrier {((1, t₂) : _)} := by
    have h1 := congrArg Subtype.val h
    change Submodule.span R.carrier {(1, t₁)} = Submodule.span R.carrier {(1, t₂)} at h1
    rw [← h1]; exact Submodule.subset_span rfl
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hr1 : r = 1 := by simpa using congrArg Prod.fst hr
  have hr2 : r * t₂ = t₁ := by simpa using congrArg Prod.snd hr
  rw [hr1, one_mul] at hr2; exact hr2.symm

/-- Generic étale, faithfully flat, and Galois properties of a free rank-2 quadratic extension
`S = R ⊕ R·u` with `u² = t ∈ Rˣ`, `2 ∈ Rˣ`, and `τ(u) = -u`. Using distinct type variables `R, S`
avoids any clash between `Algebra R S` and `Algebra.id R` when instantiated at `R = S = ℂ[t, t⁻¹]`.
-/
private lemma quad_torsor_props {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (t tInv : R) (htt : t * tInv = 1) (twoInvR : R) (h2R : (2 : R) * twoInvR = 1)
    (u uInv : S) (huu : u * uInv = 1) (hu2 : u * u = algebraMap R S t)
    (τ : S ≃ₐ[R] S) (hτu : τ u = -u)
    (evenPart oddPart : S → R)
    (heven_add : ∀ p q, evenPart (p + q) = evenPart p + evenPart q)
    (hodd_add : ∀ p q, oddPart (p + q) = oddPart p + oddPart q)
    (hdecomp : ∀ p, algebraMap R S (evenPart p) + algebraMap R S (oddPart p) * u = p)
    (hlin_uniq : ∀ r₁ r₂ : R,
      algebraMap R S r₁ + algebraMap R S r₂ * u = 0 → r₁ = 0 ∧ r₂ = 0) :
    Algebra.Etale R S ∧ Module.FaithfullyFlat R S ∧ Function.Bijective (galoisMap τ) := by
  have hff : Module.FaithfullyFlat R S := by
    let basisEquiv : (Fin 2 →₀ R) ≃ₗ[R] S :=
      { toFun := fun f => algebraMap R S (f 0) + algebraMap R S (f 1) * u
        invFun := fun p => Finsupp.single 0 (evenPart p) + Finsupp.single 1 (oddPart p)
        map_add' := fun f g => by simp [map_add]; ring
        map_smul' := fun r f => by
          change algebraMap R S (r * f 0) + algebraMap R S (r * f 1) * u =
            r • (algebraMap R S (f 0) + algebraMap R S (f 1) * u)
          rw [Algebra.smul_def, map_mul, map_mul]; ring
        left_inv := fun f => by
          have h0 : algebraMap R S (evenPart (algebraMap R S (f 0) +
                algebraMap R S (f 1) * u) - f 0) +
              algebraMap R S (oddPart (algebraMap R S (f 0) +
                algebraMap R S (f 1) * u) - f 1) * u = 0 := by
            rw [map_sub, map_sub]
            linear_combination hdecomp (algebraMap R S (f 0) + algebraMap R S (f 1) * u)
          have ⟨e0, e1⟩ := hlin_uniq _ _ h0
          ext i; fin_cases i
          · change (Finsupp.single (0 : Fin 2)
                (evenPart (algebraMap R S (f 0) + algebraMap R S (f 1) * u)) +
              Finsupp.single (1 : Fin 2)
                (oddPart (algebraMap R S (f 0) + algebraMap R S (f 1) * u))) 0 = f 0
            rw [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide), add_zero, sub_eq_zero.mp e0]
          · change (Finsupp.single (0 : Fin 2)
                (evenPart (algebraMap R S (f 0) + algebraMap R S (f 1) * u)) +
              Finsupp.single (1 : Fin 2)
                (oddPart (algebraMap R S (f 0) + algebraMap R S (f 1) * u))) 1 = f 1
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide),
              Finsupp.single_eq_same, zero_add, sub_eq_zero.mp e1]
        right_inv := fun p => by
          dsimp only
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide),
            Finsupp.single_eq_same, add_zero, zero_add, hdecomp p] }
    exact Module.FaithfullyFlat.of_linearEquiv R (Fin 2 →₀ R) basisEquiv.symm
  have het : Algebra.Etale R S := by
    let P : StandardEtalePair R :=
      { f := Polynomial.X ^ 2 - Polynomial.C t
        monic_f := Polynomial.monic_X_pow_sub_C t (by norm_num)
        g := 1
        cond := ⟨Polynomial.C (twoInvR * tInv) * Polynomial.X, - Polynomial.C tInv, 0, by
          simp only [map_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
            Polynomial.derivative_C, Nat.cast_ofNat, mul_one, sub_zero, pow_zero]
          have hpow : (Polynomial.X : Polynomial R) ^ (2 - 1) = Polynomial.X := by
            rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
          rw [hpow]
          have hC1 : Polynomial.C (2 : R) * Polynomial.C (twoInvR * tInv) =
              Polynomial.C tInv := by
            rw [← map_mul, ← mul_assoc, h2R, one_mul]
          have hC2 : Polynomial.C t * Polynomial.C tInv = 1 := by
            rw [← map_mul, htt, map_one]
          calc Polynomial.C 2 * Polynomial.X * (Polynomial.C (twoInvR * tInv) * Polynomial.X) +
                (Polynomial.X ^ 2 - Polynomial.C t) * (- Polynomial.C tInv)
              = (Polynomial.C 2 * Polynomial.C (twoInvR * tInv)) * Polynomial.X ^ 2 -
                  Polynomial.C tInv * Polynomial.X ^ 2 + Polynomial.C t * Polynomial.C tInv := by
                ring
            _ = 1 := by rw [hC1, hC2]; ring⟩ }
    have hu2_sq : u ^ 2 = algebraMap R S t := by rw [sq, hu2]
    have hhas : P.HasMap u := by
      refine ⟨?_, ?_⟩
      · change Polynomial.aeval u (Polynomial.X ^ 2 - Polynomial.C t) = 0
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        rw [hu2_sq, sub_self]
      · change IsUnit (Polynomial.aeval u (1 : Polynomial R))
        simp
    let toL : P.Ring →ₐ[R] S := P.lift u hhas
    have hX2 : P.X * P.X = algebraMap R P.Ring t := by
      have hf0 : Polynomial.aeval P.X (Polynomial.X ^ 2 - Polynomial.C t) = 0 := P.hasMap_X.1
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hf0
      rw [sq] at hf0
      exact sub_eq_zero.mp hf0
    have hsurj : Function.Surjective toL := fun p =>
      ⟨algebraMap R P.Ring (evenPart p) + algebraMap R P.Ring (oddPart p) * P.X, by
        rw [map_add, map_mul, toL.commutes, toL.commutes, P.lift_X]
        exact hdecomp p⟩
    have hinj : Function.Injective toL := by
      let fromLFun : S → P.Ring := fun p =>
        algebraMap R P.Ring (evenPart p) + algebraMap R P.Ring (oddPart p) * P.X
      have hu_parts : evenPart u = 0 ∧ oddPart u = 1 := by
        have h0 : algebraMap R S (evenPart u - 0) +
            algebraMap R S (oddPart u - 1) * u = 0 := by
          rw [map_sub, map_sub, map_zero, map_one, sub_zero]
          linear_combination hdecomp u
        have ⟨e1, e2⟩ := hlin_uniq _ _ h0
        exact ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2⟩
      have hfrom_alg : fromLFun (toL P.X) = P.X := by
        rw [P.lift_X]
        dsimp only [fromLFun]
        rw [hu_parts.1, hu_parts.2, map_zero, map_one, zero_add, one_mul]
      have hfrom_mul : ∀ p q : S, fromLFun (p * q) = fromLFun p * fromLFun q := fun p q => by
        have hp := hdecomp p
        have hq := hdecomp q
        set a₁ := evenPart p; set b₁ := oddPart p
        set a₂ := evenPart q; set b₂ := oddPart q
        have hpq : p * q = algebraMap R S (a₁ * a₂ + b₁ * b₂ * t) +
            algebraMap R S (a₁ * b₂ + b₁ * a₂) * u := by
          conv_lhs => rw [← hp, ← hq]
          rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, ← hu2]
          ring
        have huniq : evenPart (p * q) = a₁ * a₂ + b₁ * b₂ * t ∧
            oddPart (p * q) = a₁ * b₂ + b₁ * a₂ := by
          have h0 : algebraMap R S (evenPart (p * q) - (a₁ * a₂ + b₁ * b₂ * t)) +
              algebraMap R S (oddPart (p * q) - (a₁ * b₂ + b₁ * a₂)) * u = 0 := by
            rw [map_sub, map_sub]
            linear_combination hdecomp (p * q) + hpq
          have ⟨e1, e2⟩ := hlin_uniq _ _ h0
          exact ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2⟩
        dsimp only [fromLFun]
        rw [huniq.1, huniq.2]
        simp only [map_add, map_mul]
        linear_combination
          algebraMap R P.Ring b₁ * algebraMap R P.Ring b₂ * hX2.symm
      let fromAlg : S →ₐ[R] P.Ring :=
        { toFun := fromLFun
          map_one' := by
            have h1 : evenPart 1 = 1 ∧ oddPart 1 = 0 := by
              have h0 : algebraMap R S (evenPart 1 - 1) +
                  algebraMap R S (oddPart 1 - 0) * u = 0 := by
                rw [map_sub, map_sub, map_one, map_zero, sub_zero]
                linear_combination hdecomp 1
              have ⟨e1, e2⟩ := hlin_uniq _ _ h0
              exact ⟨sub_eq_zero.mp e1, by simpa using e2⟩
            dsimp only [fromLFun]; rw [h1.1, h1.2, map_one, map_zero, zero_mul, add_zero]
          map_mul' := hfrom_mul
          map_zero' := by
            have hz : evenPart 0 = 0 ∧ oddPart 0 = 0 := hlin_uniq _ _ (hdecomp 0)
            dsimp only [fromLFun]; rw [hz.1, hz.2, map_zero, zero_mul, add_zero]
          map_add' := fun p q => by
            dsimp only [fromLFun]; rw [heven_add, hodd_add, map_add, map_add]; ring
          commutes' := fun r => by
            have hr : evenPart (algebraMap R S r) = r ∧ oddPart (algebraMap R S r) = 0 := by
              have h0 : algebraMap R S (evenPart (algebraMap R S r) - r) +
                  algebraMap R S (oddPart (algebraMap R S r) - 0) * u = 0 := by
                rw [map_sub, map_sub, map_zero, sub_zero]
                linear_combination hdecomp (algebraMap R S r)
              have ⟨e1, e2⟩ := hlin_uniq _ _ h0
              exact ⟨sub_eq_zero.mp e1, by simpa using e2⟩
            dsimp only [fromLFun]; rw [hr.1, hr.2, map_zero, zero_mul, add_zero] }
      have hcomp : fromAlg.comp toL = AlgHom.id R P.Ring := by
        apply P.hom_ext
        simpa [AlgHom.comp_apply, AlgHom.id_apply, fromAlg] using hfrom_alg
      exact Function.LeftInverse.injective (g := fromAlg)
        (fun z => congrFun (congrArg DFunLike.coe hcomp) z)
    exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective toL ⟨hinj, hsurj⟩)
  have hgal : Function.Bijective (galoisMap τ) := by
    let twoInvS : S := algebraMap R S twoInvR
    have h2S : (2 : S) * twoInvS = 1 := by
      have : (2 : S) = algebraMap R S 2 := (map_ofNat (algebraMap R S) 2).symm
      rw [this, ← map_mul, h2R, map_one]
    let invG : (S × S) → (S ⊗[R] S) := fun p =>
      (twoInvS * (p.1 + p.2)) ⊗ₜ[R] (1 : S) + (twoInvS * uInv * (p.1 - p.2)) ⊗ₜ[R] u
    refine ⟨?_, ?_⟩
    · refine Function.LeftInverse.injective (g := invG) fun z => ?_
      induction z using TensorProduct.induction_on with
      | zero =>
        have hz : galoisMap τ 0 = 0 := map_zero (Algebra.TensorProduct.lift _ _ _)
        rw [hz]; simp [invG]
      | tmul a b =>
        simp only [galoisMap, Algebra.TensorProduct.lift_tmul, AlgHom.prod_apply, AlgHom.id_apply,
          AlgEquiv.coe_toAlgHom, Prod.mk_mul_mk, invG]
        set b₀ := evenPart b; set b₁ := oddPart b
        have hb : b = algebraMap R S b₀ + algebraMap R S b₁ * u := (hdecomp b).symm
        have hτb : τ b = algebraMap R S b₀ - algebraMap R S b₁ * u := by
          rw [hb, map_add, map_mul, τ.commutes b₀, τ.commutes b₁, hτu]; ring
        have hsum : twoInvS * (a * b + a * τ b) = a * algebraMap R S b₀ := by
          rw [hτb, hb]; linear_combination a * algebraMap R S b₀ * h2S
        have hdiff : twoInvS * uInv * (a * b - a * τ b) = a * algebraMap R S b₁ := by
          rw [hτb, hb]
          calc twoInvS * uInv * (a * (algebraMap R S b₀ + algebraMap R S b₁ * u) -
                  a * (algebraMap R S b₀ - algebraMap R S b₁ * u))
              = (2 * twoInvS) * (u * uInv) * (a * algebraMap R S b₁) := by ring
            _ = a * algebraMap R S b₁ := by rw [h2S, huu, one_mul, one_mul]
        change (twoInvS * (a * b + a * τ b)) ⊗ₜ[R] (1 : S) +
            (twoInvS * uInv * (a * b - a * τ b)) ⊗ₜ[R] u = a ⊗ₜ[R] b
        rw [hsum, hdiff]
        have ht1 : (a * algebraMap R S b₀) ⊗ₜ[R] (1 : S) = a ⊗ₜ[R] (algebraMap R S b₀) := by
          rw [mul_comm a, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        have ht2 : (a * algebraMap R S b₁) ⊗ₜ[R] u = a ⊗ₜ[R] (algebraMap R S b₁ * u) := by
          rw [mul_comm a, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
        rw [ht1, ht2, ← TensorProduct.tmul_add, ← hb]
      | add z₁ z₂ ih₁ ih₂ =>
        have hadd : ∀ p q, invG (p + q) = invG p + invG q := fun p q => by
          dsimp only [invG]
          have e1 : twoInvS * (p.1 + q.1 + (p.2 + q.2)) =
              twoInvS * (p.1 + p.2) + twoInvS * (q.1 + q.2) := by ring
          have e2 : twoInvS * uInv * (p.1 + q.1 - (p.2 + q.2)) =
              twoInvS * uInv * (p.1 - p.2) + twoInvS * uInv * (q.1 - q.2) := by ring
          change (twoInvS * (p.1 + q.1 + (p.2 + q.2))) ⊗ₜ[R] (1 : S) +
              (twoInvS * uInv * (p.1 + q.1 - (p.2 + q.2))) ⊗ₜ[R] u = _
          rw [e1, e2, TensorProduct.add_tmul, TensorProduct.add_tmul]; abel
        have hgm : galoisMap τ (z₁ + z₂) = galoisMap τ z₁ + galoisMap τ z₂ :=
          map_add (Algebra.TensorProduct.lift _ _ _) z₁ z₂
        rw [hgm, hadd, ih₁, ih₂]
    · intro p
      refine ⟨invG p, ?_⟩
      simp only [invG, galoisMap, map_add, Algebra.TensorProduct.lift_tmul, AlgHom.prod_apply,
        AlgHom.id_apply, AlgEquiv.coe_toAlgHom, map_one, hτu]
      ext
      · change twoInvS * (p.1 + p.2) * 1 + twoInvS * uInv * (p.1 - p.2) * u = p.1
        calc twoInvS * (p.1 + p.2) * 1 + twoInvS * uInv * (p.1 - p.2) * u
            = twoInvS * (p.1 + p.2) + twoInvS * (p.1 - p.2) * (u * uInv) := by ring
          _ = (2 * twoInvS) * p.1 := by rw [huu]; ring
          _ = p.1 := by rw [h2S, one_mul]
      · change twoInvS * (p.1 + p.2) * 1 + twoInvS * uInv * (p.1 - p.2) * (-u) = p.2
        calc twoInvS * (p.1 + p.2) * 1 + twoInvS * uInv * (p.1 - p.2) * (-u)
            = twoInvS * (p.1 + p.2) - twoInvS * (p.1 - p.2) * (u * uInv) := by ring
          _ = (2 * twoInvS) * p.2 := by rw [huu]; ring
          _ = p.2 := by rw [h2S, one_mul]
  exact ⟨het, hff, hgal⟩

/-- The twisted quadratic étale `Σ₂`-torsor `ℂ[u, u⁻¹]` over `ℂ[t, t⁻¹]` (`t ↦ u²`, `τ(u) = -u`). -/
def laurentSigma2 : Sigma2Torsor (CAlg.of (LaurentPolynomial ℂ)) := by
  let L := LaurentPolynomial ℂ
  let doubleHom : ℤ →+ ℤ :=
    { toFun := fun n => 2 * n
      map_zero' := by simp
      map_add' := fun a b => by ring }
  let sqMap : L →ₐ[ℂ] L := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ doubleHom
  have hsq_single : ∀ (n : ℤ) (c : ℂ),
      sqMap (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single (2 * n) c := fun n c => by
    dsimp only [sqMap]
    rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  have hsqT : ∀ n : ℤ, sqMap (LaurentPolynomial.T n) = LaurentPolynomial.T (2 * n) := fun n =>
    hsq_single n 1
  let algL : Algebra L L := sqMap.toRingHom.toAlgebra
  -- Involution `τ(T n) = (-1)^n * T n`
  let τFun : L → L := fun p => p.coeff.sum fun n c => ((-1 : ℂ) ^ n * c) • LaurentPolynomial.T n
  have hτ_single : ∀ (n : ℤ) (c : ℂ),
      τFun (AddMonoidAlgebra.single n c) = ((-1 : ℂ) ^ n * c) • LaurentPolynomial.T n :=
    fun n c => by
      dsimp only [τFun]
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  have hτ_T : ∀ n : ℤ, τFun (LaurentPolynomial.T n) = (-1 : ℂ) ^ n • LaurentPolynomial.T n := by
    intro n; change τFun (AddMonoidAlgebra.single n (1 : ℂ)) = _; rw [hτ_single, mul_one]
  have hτ_add : ∀ p q : L, τFun (p + q) = τFun p + τFun q := fun p q => by
    dsimp only [τFun]
    rw [AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun n c₁ c₂ => by rw [mul_add, add_smul])]
  have hτ_mul : ∀ p q : L, τFun (p * q) = τFun p * τFun q := fun p q => by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp [τFun]
    | add p₁ p₂ ih₁ ih₂ => rw [add_mul, hτ_add, hτ_add, ih₁, ih₂, add_mul]
    | single n c =>
      induction q using AddMonoidAlgebra.induction_linear with
      | zero => simp [τFun]
      | add q₁ q₂ ih₁ ih₂ => rw [mul_add, hτ_add, hτ_add, ih₁, ih₂, mul_add]
      | single m d =>
        rw [AddMonoidAlgebra.single_mul_single, hτ_single, hτ_single, hτ_single,
          LaurentPolynomial.T, LaurentPolynomial.T, LaurentPolynomial.T,
          AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single,
          AddMonoidAlgebra.single_mul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          mul_one, mul_one, mul_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        congr 1; ring
  have hτ_inv : ∀ p : L, τFun (τFun p) = p := fun p => by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp [τFun]
    | add p₁ p₂ ih₁ ih₂ => rw [hτ_add, hτ_add, ih₁, ih₂]
    | single n c =>
      rw [hτ_single, LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        hτ_single, LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hsq1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← mul_zpow]; norm_num
      rw [← mul_assoc, hsq1, one_mul]
  have hτ_comm : ∀ r : L, τFun (sqMap r) = sqMap r := fun r => by
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => simp [τFun]
    | add r₁ r₂ ih₁ ih₂ => rw [map_add, hτ_add, ih₁, ih₂]
    | single n c =>
      rw [hsq_single, hτ_single]
      have h2n : (-1 : ℂ) ^ (2 * n) = 1 := by
        rw [zpow_mul]; norm_num
      rw [h2n, one_mul, LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  let τ : @AlgEquiv L L L _ _ _ algL algL :=
    { toFun := τFun
      invFun := τFun
      left_inv := hτ_inv
      right_inv := hτ_inv
      map_mul' := hτ_mul
      map_add' := hτ_add
      commutes' := hτ_comm }
  -- Even/odd decomposition `L ≃ₗ[L] (Fin 2 →₀ L)` gives `Module.FaithfullyFlat L L` AND `Etale`!
  let evenPart : L → L := fun p => p.coeff.sum fun n c =>
    if n % 2 = 0 then AddMonoidAlgebra.single (n / 2) c else 0
  let oddPart : L → L := fun p => p.coeff.sum fun n c =>
    if n % 2 = 0 then 0 else AddMonoidAlgebra.single ((n - 1) / 2) c
  have hsingle_add : ∀ (n : ℤ) (c₁ c₂ : ℂ),
      (AddMonoidAlgebra.single n (c₁ + c₂) : L) =
        AddMonoidAlgebra.single n c₁ + AddMonoidAlgebra.single n c₂ := fun n c₁ c₂ => by
    apply LaurentPolynomial.ext; intro m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_add,
      Finsupp.add_apply]
  have heven_add : ∀ p q, evenPart (p + q) = evenPart p + evenPart q := fun p q => by
    dsimp only [evenPart]
    rw [AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
        (fun n c₁ c₂ => by split_ifs <;> simp [hsingle_add])]
  have hodd_add : ∀ p q, oddPart (p + q) = oddPart p + oddPart q := fun p q => by
    dsimp only [oddPart]
    rw [AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
        (fun n c₁ c₂ => by split_ifs <;> simp [hsingle_add])]
  have hdecomp : ∀ p : L, sqMap (evenPart p) + sqMap (oddPart p) * LaurentPolynomial.T 1 = p := by
    intro p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp [evenPart, oddPart]
    | add p₁ p₂ ih₁ ih₂ =>
      rw [heven_add, hodd_add, map_add, map_add, add_mul]
      linear_combination ih₁ + ih₂
    | single n c =>
      have he : evenPart (AddMonoidAlgebra.single n c) =
          if n % 2 = 0 then AddMonoidAlgebra.single (n / 2) c else 0 := by
        dsimp only [evenPart]
        rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by split_ifs <;> simp)]
      have ho : oddPart (AddMonoidAlgebra.single n c) =
          if n % 2 = 0 then 0 else AddMonoidAlgebra.single ((n - 1) / 2) c := by
        dsimp only [oddPart]
        rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by split_ifs <;> simp)]
      rw [he, ho]
      split_ifs with hmod
      · simp only [map_zero, zero_mul, add_zero]
        have h2 : 2 * (n / 2) = n := by omega
        rw [hsq_single, h2]
      · simp only [map_zero, zero_add]
        have h2 : 2 * ((n - 1) / 2) + 1 = n := by omega
        rw [hsq_single]
        change AddMonoidAlgebra.single (2 * ((n - 1) / 2)) c *
            AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) = AddMonoidAlgebra.single n c
        rw [AddMonoidAlgebra.single_mul_single, mul_one, h2]
  have hlin_uniq : ∀ (r₁ r₂ : L),
      sqMap r₁ + sqMap r₂ * LaurentPolynomial.T 1 = 0 → r₁ = 0 ∧ r₂ = 0 := by
    intro r₁ r₂ h
    have hcoeff : ∀ k : ℤ,
        AddMonoidAlgebra.coeff (sqMap r₁ + sqMap r₂ * LaurentPolynomial.T 1) (2 * k) =
          AddMonoidAlgebra.coeff r₁ k ∧
        AddMonoidAlgebra.coeff (sqMap r₁ + sqMap r₂ * LaurentPolynomial.T 1) (2 * k + 1) =
          AddMonoidAlgebra.coeff r₂ k := by
      intro k
      have hsq_c : ∀ (r : L) (m : ℤ),
          AddMonoidAlgebra.coeff (sqMap r) m =
            if m % 2 = 0 then AddMonoidAlgebra.coeff r (m / 2) else 0 := by
        intro r m
        induction r using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a b iha ihb =>
          rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, iha, ihb,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          split_ifs <;> simp
        | single n c =>
          rw [hsq_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply]
          split_ifs <;> first | rfl | omega
      have hmul_c : ∀ (r : L) (m : ℤ),
          AddMonoidAlgebra.coeff (sqMap r * LaurentPolynomial.T 1) m =
            AddMonoidAlgebra.coeff (sqMap r) (m - 1) := by
        intro r m
        induction r using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a b iha ihb =>
          rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, iha, ihb,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        | single n c =>
          rw [hsq_single]
          change AddMonoidAlgebra.coeff (AddMonoidAlgebra.single (2 * n) c *
              AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)) m =
            AddMonoidAlgebra.coeff (AddMonoidAlgebra.single (2 * n) c) (m - 1)
          rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
          split_ifs <;> first | rfl | omega
      constructor
      · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hsq_c, hmul_c, hsq_c]
        have h1 : (2 * k) % 2 = 0 := by omega
        have h2 : ¬ (2 * k - 1) % 2 = 0 := by omega
        have h3 : (2 * k) / 2 = k := by omega
        rw [if_pos h1, if_neg h2, h3, add_zero]
      · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hsq_c, hmul_c, hsq_c]
        have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
        have h2 : (2 * k + 1 - 1) % 2 = 0 := by omega
        have h3 : (2 * k + 1 - 1) / 2 = k := by omega
        rw [if_neg h1, if_pos h2, h3, zero_add]
    constructor
    · apply LaurentPolynomial.ext; intro k
      have hk := (hcoeff k).1; rw [h] at hk; exact hk.symm
    · apply LaurentPolynomial.ext; intro k
      have hk := (hcoeff k).2; rw [h] at hk; exact hk.symm
  have h2L : (2 : L) * algebraMap ℂ L (2⁻¹ : ℂ) = 1 := by
    have : (2 : L) = algebraMap ℂ L 2 := (map_ofNat (algebraMap ℂ L) 2).symm
    rw [this, ← map_mul]; norm_num
  have htt : (LaurentPolynomial.T (1 : ℤ) : L) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hu2 : (LaurentPolynomial.T (1 : ℤ) : L) * LaurentPolynomial.T 1 =
      sqMap (LaurentPolynomial.T 1) := by
    rw [← LaurentPolynomial.T_add, hsqT]; rfl
  have hτu : τ (LaurentPolynomial.T (1 : ℤ)) = -LaurentPolynomial.T 1 := by
    change τFun (LaurentPolynomial.T 1) = -LaurentPolynomial.T 1
    rw [hτ_T 1]; simp
  have hprops := @quad_torsor_props L L _ _ algL
    (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) htt
    (algebraMap ℂ L (2⁻¹ : ℂ)) h2L
    (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) htt hu2
    τ hτu evenPart oddPart heven_add hodd_add hdecomp hlin_uniq
  exact
    { alg := CAlg.of L
      structMap := sqMap
      inv := τ
      inv_inv := hτ_inv
      etale := hprops.1
      faithfullyFlat := hprops.2.1
      galoisIso := hprops.2.2 }

/-- Part (5): `P1Sheaf` realizes `P1Obj`, has genuinely twisted open band `Sˣ ≇ Rˣ × Rˣ`,
and has abelian open inertia vs non-abelian diagonal inertia over `ℂ`. -/
theorem part5_P1_nontrivial :
    ∃ P1 : CSheaf,
      (∀ R : CAlg, P1.obj R = P1Obj R) ∧
      (∃ (R : CAlg) (ξ : Sym2GerbeObj P1 R),
        IsOffDiag P1 ξ.torsor ξ.pt ∧
        IsEmpty (Sym2GerbeAut ξ ≃* (R.carrierˣ × R.carrierˣ))) ∧
      (∃ (ξU ξZ : Sym2GerbeObj P1 CAlg.complex),
        IsOffDiag P1 ξU.torsor ξU.pt ∧
        IsOnDiag P1 ξZ.torsor ξZ.pt ∧
        (∀ a b : Sym2GerbeAut ξU, a * b = b * a) ∧
        (∃ a b : Sym2GerbeAut ξZ, a * b ≠ b * a)) := by
  refine ⟨P1Sheaf, fun _ => rfl, ?_, ?_⟩
  · -- Twisted open band on `R = LaurentPolynomial ℂ`
    let R := CAlg.of (LaurentPolynomial ℂ)
    let S := laurentSigma2
    let xL : P1Obj S.alg :=
      p1Affine S.alg (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ)
    let ξL : Sym2GerbeObj P1Sheaf R := ⟨S, xL, trivLineBundle S.alg⟩
    have hoff : IsOffDiag P1Sheaf S xL := by
      intro K _ _ φ heq
      have hτT : S.invC (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) =
          -(LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) := by
        change (Finsupp.single (1 : ℤ) (1 : ℂ)).sum
            (fun n c => ((-1 : ℂ) ^ n * c) • LaurentPolynomial.T n) = - LaurentPolynomial.T 1
        rw [Finsupp.sum_single_index (by simp)]; simp
      let φC : S.alg.carrier →ₐ[ℂ] (CAlg.of K).carrier := φ
      have h1 : P1Sheaf.map φC xL =
          p1Affine (CAlg.of K) (φC (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ)) :=
        p1Affine_map φC _
      have h2 : P1Sheaf.map (φC.comp S.invC) xL =
          p1Affine (CAlg.of K) ((φC.comp S.invC)
            (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ)) :=
        p1Affine_map (φC.comp S.invC) _
      have ht := p1Affine_injective (CAlg.of K) (h1.symm.trans (heq.trans h2))
      let φL : LaurentPolynomial ℂ →ₐ[ℂ] K := φ
      have htL : φL (LaurentPolynomial.T (1 : ℤ)) = φL (-(LaurentPolynomial.T (1 : ℤ))) :=
        ht.trans (congrArg φ hτT)
      rw [map_neg] at htL
      have h2φ : (2 : K) * φL (LaurentPolynomial.T 1) = 0 := by linear_combination htL
      have h2ne : (2 : K) ≠ 0 := by
        have : (2 : K) = algebraMap ℂ K 2 := (map_ofNat (algebraMap ℂ K) 2).symm
        rw [this]; exact (map_ne_zero (algebraMap ℂ K)).mpr (by norm_num)
      have hφ0 : φL (LaurentPolynomial.T 1) = 0 := (mul_eq_zero.mp h2φ).resolve_left h2ne
      have hprod : φL (LaurentPolynomial.T 1) * φL (LaurentPolynomial.T (-1)) = 1 := by
        rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
      rw [hφ0, zero_mul] at hprod
      exact zero_ne_one hprod
    refine ⟨R, ξL, hoff, ⟨fun eAut => ?_⟩⟩
    obtain ⟨eU⟩ := part2_open_aut_equiv P1Sheaf R ξL hoff
    let e : (LaurentPolynomial ℂ)ˣ ≃* ((LaurentPolynomial ℂ)ˣ × (LaurentPolynomial ℂ)ˣ) :=
      eU.symm.trans eAut
    -- Count solutions to `g * g = 1`: 4 in `Rˣ × Rˣ`, only 2 in the integral domain `Sˣ`!
    have hneg_ne : (-1 : (LaurentPolynomial ℂ)ˣ) ≠ 1 := by
      intro h
      have h1 : (-1 : LaurentPolynomial ℂ) = 1 := congrArg Units.val h
      have h0 : (2 : LaurentPolynomial ℂ) = 0 := by linear_combination -h1
      have hc : ((2 : LaurentPolynomial ℂ).coeff 0) = 0 := by rw [h0]; rfl
      have hc2 : ((2 : LaurentPolynomial ℂ).coeff 0) = (2 : ℂ) := by
        rw [show (2 : LaurentPolynomial ℂ) = 1 + 1 from one_add_one_eq_two.symm,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_one_zero]
        norm_num
      rw [hc2] at hc; norm_num at hc
    have hdom_sq : ∀ g : (LaurentPolynomial ℂ)ˣ, g * g = 1 → g = 1 ∨ g = -1 := by
      intro g hg
      have hval : (g : LaurentPolynomial ℂ) * (g : LaurentPolynomial ℂ) = 1 :=
        congrArg Units.val hg
      have hfac : ((g : LaurentPolynomial ℂ) - 1) * ((g : LaurentPolynomial ℂ) + 1) = 0 := by
        linear_combination hval
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
      · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2))
    let p2 : (LaurentPolynomial ℂ)ˣ × (LaurentPolynomial ℂ)ˣ := (1, -1)
    let p3 : (LaurentPolynomial ℂ)ˣ × (LaurentPolynomial ℂ)ˣ := (-1, 1)
    have hsq2 : e.symm p2 * e.symm p2 = 1 := by
      rw [← map_mul]; change e.symm (1 * 1, (-1) * (-1)) = 1; simp
    have hsq3 : e.symm p3 * e.symm p3 = 1 := by
      rw [← map_mul]; change e.symm ((-1) * (-1), 1 * 1) = 1; simp
    have hp2_ne1 : e.symm p2 ≠ 1 := fun h =>
      hneg_ne (congrArg Prod.snd (e.symm.injective (h.trans (map_one e.symm).symm)))
    have hp3_ne1 : e.symm p3 ≠ 1 := fun h =>
      hneg_ne (congrArg Prod.fst (e.symm.injective (h.trans (map_one e.symm).symm)))
    have hp2_eq : e.symm p2 = -1 := (hdom_sq _ hsq2).resolve_left hp2_ne1
    have hp3_eq : e.symm p3 = -1 := (hdom_sq _ hsq3).resolve_left hp3_ne1
    have hp23 : p2 = p3 := e.symm.injective (hp2_eq.trans hp3_eq.symm)
    exact hneg_ne (congrArg Prod.fst hp23).symm
  · -- Abelian open inertia vs non-abelian diagonal inertia over `ℂ`
    let ξU : Sym2GerbeObj P1Sheaf CAlg.complex :=
      ⟨trivSigma2 CAlg.complex, p1Affine (CAlg.prodSelf CAlg.complex) (0, 1),
        trivLineBundle (CAlg.prodSelf CAlg.complex)⟩
    let x0 : P1Sheaf.obj CAlg.complex := p1Affine CAlg.complex 0
    let ξZ : Sym2GerbeObj P1Sheaf CAlg.complex := diagSection P1Sheaf CAlg.complex x0
    have hoffU : IsOffDiag P1Sheaf ξU.torsor ξU.pt := by
      intro K _ _ φ heq
      let φC : ξU.torsor.alg.carrier →ₐ[ℂ] (CAlg.of K).carrier := φ
      have h1 : P1Sheaf.map φC ξU.pt = p1Affine (CAlg.of K) (φC (0, 1)) := p1Affine_map φC _
      have h2 : P1Sheaf.map (φC.comp ξU.torsor.invC) ξU.pt =
          p1Affine (CAlg.of K) ((φC.comp ξU.torsor.invC) (0, 1)) :=
        p1Affine_map (φC.comp ξU.torsor.invC) _
      have ht := p1Affine_injective (CAlg.of K) (h1.symm.trans (heq.trans h2))
      let φP : (ℂ × ℂ) →ₐ[ℂ] K := φ
      have htP : φP (0, 1) = φP (1, 0) := ht
      have hsum : φP (1, 0) + φP (0, 1) = 1 := by
        rw [← map_add, show ((1, 0) : ℂ × ℂ) + (0, 1) = 1 from by ext <;> simp, map_one]
      have hmul : φP (1, 0) * φP (0, 1) = 0 := by
        rw [← map_mul, show ((1, 0) : ℂ × ℂ) * (0, 1) = 0 from by ext <;> simp, map_zero]
      rw [← htP] at hsum hmul
      have h0 : φP (0, 1) = 0 := mul_self_eq_zero.mp hmul
      rw [h0, add_zero] at hsum
      exact zero_ne_one hsum
    have honZ : IsOnDiag P1Sheaf ξZ.torsor ξZ.pt :=
      diagSection_isOnDiag P1Sheaf CAlg.complex x0
    obtain ⟨eU⟩ := part2_open_aut_equiv P1Sheaf CAlg.complex ξU hoffU
    obtain ⟨eZ⟩ := diagSection_aut_equiv_wreath P1Sheaf CAlg.complex x0
    obtain ⟨_, aW, bW, habW⟩ := part4_wreath_field ℂ
    let aW' : WreathGmS2 CAlg.complex := aW
    let bW' : WreathGmS2 CAlg.complex := bW
    refine ⟨ξU, ξZ, hoffU, honZ, ?_, ?_⟩
    · intro a b
      apply eU.injective
      rw [map_mul, map_mul, mul_comm]
    · refine ⟨eZ.symm aW', eZ.symm bW', fun h => habW ?_⟩
      have h' := congrArg eZ h
      rw [map_mul, map_mul, eZ.apply_symm_apply, eZ.apply_symm_apply] at h'
      exact h'

end

end ProofMO119605

theorem OMA.solution : type_of% @OMA.S_mo_119605.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Disjointness
    intro C R _ ξ
    exact ProofMO119605.part1_disjoint C R ξ
  · -- (1b) Field exhaustion
    intro C K _ _ ξ
    exact ProofMO119605.part1_field_exhaustion C K ξ
  · -- (2) Open stratum U → C^(2) \ Δ
    intro C R S x hoff
    refine ⟨?_, ?_, ?_⟩
    · let ξ₀ : OMA.S_mo_119605.Sym2GerbeObj C R := ⟨S, x, ProofMO119605.trivLineBundle S.alg⟩
      let : Algebra R.carrier ξ₀.torsor.alg.carrier := S.structMap.toRingHom.toAlgebra
      let idT : OMA.S_mo_119605.Sigma2TorsorIso ξ₀.torsor S :=
        { toEquiv := AlgEquiv.refl, comm_inv := fun _ => rfl }
      refine ⟨ξ₀, hoff, ⟨idT, ?_⟩⟩
      have hid : idT.toAlgHomC = AlgHom.id ℂ S.alg.carrier := by ext s; rfl
      rw [hid, C.map_id]
    · intro ξ₁ ξ₂ _ _ hbase
      exact ProofMO119605.part2_open_etaleLocallyIso C R ξ₁ ξ₂ hbase
    · intro ξ h
      exact ProofMO119605.part2_open_aut_equiv C R ξ h
  · -- (3) Closed diagonal stratum Z → C
    intro C R
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨ProofMO119605.diagSection C R,
        ProofMO119605.diagSection_isOnDiag C R,
        fun _ => rfl,
        ProofMO119605.diagSection_aut_equiv_wreath C R⟩
    · intro ξ₁ ξ₂ _ _ ⟨x₀, hx₁, hx₂⟩
      exact ProofMO119605.part3_diag_etaleLocallyIso C R ξ₁ ξ₂ x₀ hx₁ hx₂
    · -- Object decoupling `{ξ // IsOnDiag} ≃ C.obj R × BGmWreathS2Obj R`
      let toProd : { ξ : OMA.S_mo_119605.Sym2GerbeObj C R //
          OMA.S_mo_119605.IsOnDiag C ξ.torsor ξ.pt } →
          C.obj R × OMA.S_mo_119605.BGmWreathS2Obj R := fun ξ =>
        (Classical.choose ((C.sigma2Descent ξ.1.torsor).2 ⟨ξ.1.pt, ξ.2⟩),
          ⟨ξ.1.torsor, ξ.1.bundle⟩)
      let fromProd : C.obj R × OMA.S_mo_119605.BGmWreathS2Obj R →
          { ξ : OMA.S_mo_119605.Sym2GerbeObj C R //
            OMA.S_mo_119605.IsOnDiag C ξ.torsor ξ.pt } := fun p =>
        ⟨⟨p.2.torsor, C.map p.2.torsor.structMap p.1, p.2.bundle⟩, by
          dsimp only [OMA.S_mo_119605.IsOnDiag]
          rw [← C.map_comp]
          have h : p.2.torsor.invC.comp p.2.torsor.structMap = p.2.torsor.structMap := by
            let : Algebra R.carrier p.2.torsor.alg.carrier :=
              p.2.torsor.structMap.toRingHom.toAlgebra
            ext r; exact p.2.torsor.inv.commutes r
          rw [h]⟩
      have hto_spec : ∀ ξ : { ξ : OMA.S_mo_119605.Sym2GerbeObj C R //
          OMA.S_mo_119605.IsOnDiag C ξ.torsor ξ.pt },
          C.map ξ.1.torsor.structMap (toProd ξ).1 = ξ.1.pt := fun ξ =>
        congrArg Subtype.val (Classical.choose_spec ((C.sigma2Descent ξ.1.torsor).2 ⟨ξ.1.pt, ξ.2⟩))
      refine ⟨{
        toFun := toProd
        invFun := fromProd
        left_inv := fun ξ => by
          apply Subtype.ext
          cases ξ with
          | mk ξ₀ hξ₀ =>
            cases ξ₀ with
            | mk S x L =>
              dsimp only [fromProd, toProd]
              congr 1
              exact hto_spec ⟨⟨S, x, L⟩, hξ₀⟩
        right_inv := fun p => by
          rcases p with ⟨x₀, ⟨S, L⟩⟩
          apply Prod.ext
          · apply (C.sigma2Descent S).1
            apply Subtype.ext
            exact hto_spec (fromProd (x₀, ⟨S, L⟩))
          · rfl
      }, fun ξ => ⟨hto_spec ξ, rfl⟩⟩
    · -- Morphism decoupling `Sym2GerbeIso ξ₁ ξ₂ ≃ PLift (x₁ = x₂) × BGmWreathS2Iso`
      intro ξ₁ ξ₂ x₁ x₂ hx₁ hx₂
      refine ⟨{
        toFun := fun iso =>
          (⟨by
            apply (C.sigma2Descent ξ₂.1.torsor).1
            apply Subtype.ext
            change C.map ξ₂.1.torsor.structMap x₁ = C.map ξ₂.1.torsor.structMap x₂
            have hcomp : iso.torsorIso.toAlgHomC.comp ξ₁.1.torsor.structMap =
                ξ₂.1.torsor.structMap := by
              let : Algebra R.carrier ξ₁.1.torsor.alg.carrier :=
                ξ₁.1.torsor.structMap.toRingHom.toAlgebra
              let : Algebra R.carrier ξ₂.1.torsor.alg.carrier :=
                ξ₂.1.torsor.structMap.toRingHom.toAlgebra
              ext r; exact iso.torsorIso.toEquiv.commutes r
            conv_lhs => rw [← hcomp]
            rw [C.map_comp, hx₁, iso.map_pt, hx₂]⟩,
           ⟨iso.torsorIso, iso.bundleIso⟩)
        invFun := fun p =>
          { torsorIso := p.2.torsorIso
            map_pt := by
              have hcomp : p.2.torsorIso.toAlgHomC.comp ξ₁.1.torsor.structMap =
                  ξ₂.1.torsor.structMap := by
                let : Algebra R.carrier ξ₁.1.torsor.alg.carrier :=
                  ξ₁.1.torsor.structMap.toRingHom.toAlgebra
                let : Algebra R.carrier ξ₂.1.torsor.alg.carrier :=
                  ξ₂.1.torsor.structMap.toRingHom.toAlgebra
                ext r; exact p.2.torsorIso.toEquiv.commutes r
              rw [← hx₁, ← hx₂, ← C.map_comp, hcomp, p.1.down]
            bundleIso := p.2.bundleIso }
        left_inv := fun iso => by cases iso; rfl
        right_inv := fun p => by rcases p with ⟨⟨_⟩, ⟨_, _⟩⟩; rfl
      }⟩
  · -- (4) Field-level wreath product and non-abelianity
    intro K _ _
    exact ProofMO119605.part4_wreath_field K
  · -- (5) Smooth projective curve `ℙ¹_ℂ`
    exact ProofMO119605.part5_P1_nontrivial
