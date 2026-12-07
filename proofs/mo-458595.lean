import OMAStatements.S_mo_458595
import Mathlib

/-!
# Affirmative Solution to MathOverflow 458595

For every finite field `K = 𝔽_q` (of arbitrary prime characteristic `p`, including `p = 2`), we
construct two smooth geometrically connected reductive algebraic groups over `K`:

1. the split rank-`2` torus `G = 𝔾_{m, K}² = Spec K[ℤ²]`; and
2. the Weil-restricted rank-`2` torus `G' = Res_{L/K}(𝔾_{m, L})`, constructed via Galois descent
   from a quadratic separable Galois extension `L / K` as the fixed-point Hopf subalgebra of
   `L[ℤ²]` under the `σ`-semilinear coordinate-swap involution.

Both `G` and `G'` split over `AlgebraicClosure K` as `𝔾_m²`, hence are smooth, geometrically
connected, and have trivial unipotent radical. Their `K`-Lie algebras `Lie(G) ≃ K × K` and
`Lie(G') ≃ L` are both `2`-dimensional abelian, so `Lie(G) ≃ₗ⁅K⁆ Lie(G')`. Under the canonical
`[p]`-operation (`p = ringChar K`), however, `(a, b) ↦ (a^p, b^p)` on `K × K` has at least `p²`
fixed points (from `𝔽_p × 𝔽_p`), whereas `z ↦ z^p` on the field `L` has at most `p` fixed points
(roots of `X^p - X` in `L`), ruling out any restricted Lie algebra isomorphism.
-/

open scoped TensorProduct
open Polynomial

namespace OMA.P_mo_458595

open OMA.S_mo_458595 Polynomial

/-! ### 1. Quadratic Galois extension of an arbitrary finite field -/

/-- Data of a quadratic separable Galois extension `L / K` with nontrivial `K`-involution `σ`
and power-basis generator `α` satisfying `α^2 + u • α + v = 0`. -/
structure QuadExt (K : Type) [Field K] where
  L : Type
  [field : Field L]
  [algebra : Algebra K L]
  u : K
  v : K
  α : L
  α_sq : α ^ 2 = -(algebraMap K L u) * α - algebraMap K L v
  c₀ : L →ₗ[K] K
  c₁ : L →ₗ[K] K
  decomp : ∀ z : L, z = algebraMap K L (c₀ z) + algebraMap K L (c₁ z) * α
  c₀_one : c₀ 1 = 1
  c₁_one : c₁ 1 = 0
  c₀_α : c₀ α = 0
  c₁_α : c₁ α = 1
  σ : L ≃ₐ[K] L
  σ_invol : ∀ z : L, σ (σ z) = z
  σ_α_ne : σ α ≠ α
private noncomputable instance {K : Type} [Field K] (E : QuadExt K) : Field E.L := E.field
private noncomputable instance {K : Type} [Field K] (E : QuadExt K) : Algebra K E.L := E.algebra

private lemma exists_irreducible_quad (K : Type) [Field K] [Fintype K] :
    ∃ u v : K, ∀ r : K, r ^ 2 + u * r + v ≠ 0 := by
  classical
  let pairCoeff : Sym2 K → K × K :=
    Sym2.lift ⟨fun r s => (-(r + s), r * s), fun r s => by simp [add_comm, mul_comm]⟩
  have hcard : (Finset.univ.image pairCoeff).card < Fintype.card (K × K) := by
    have h1 : (Finset.univ.image pairCoeff).card ≤ Fintype.card (Sym2 K) :=
      Finset.card_image_le
    have hq : 1 < Fintype.card K := Fintype.one_lt_card
    have h2 : Fintype.card (Sym2 K) < Fintype.card (K × K) := by
      rw [Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel, Fintype.card_prod,
        Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  obtain ⟨⟨u, v⟩, -, huv⟩ : ∃ p ∈ (Finset.univ : Finset (K × K)),
      p ∉ Finset.univ.image pairCoeff := by
    by_contra h
    push Not at h
    have : Finset.univ ⊆ Finset.univ.image pairCoeff := fun p hp => h p hp
    exact not_le_of_gt hcard (Finset.card_le_card this)
  refine ⟨u, v, fun r hr => huv ?_⟩
  refine Finset.mem_image.mpr ⟨s(r, -u - r), Finset.mem_univ _, ?_⟩
  have hv : r * (-u - r) = v := by linear_combination -hr
  simp [pairCoeff, hv]
private lemma exists_quadExt (K : Type) [Field K] [Fintype K] : Nonempty (QuadExt K) := by
  obtain ⟨u, v, hnoroot⟩ := exists_irreducible_quad K
  let f : K[X] := X ^ 2 + C u * X + C v
  have hdlt : (C u * X + C v).degree < (X ^ 2 : K[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_C_mul_X_le u) ?_
      exact_mod_cast (show 1 < 2 by omega)
    · refine lt_of_le_of_lt degree_C_le ?_
      exact_mod_cast (show 0 < 2 by omega)
  have hmonic : f.Monic := by
    rw [show f = X ^ 2 + (C u * X + C v) from add_assoc _ _ _]
    exact (monic_X_pow 2).add_of_left hdlt
  have hdeg : f.natDegree = 2 := by
    apply natDegree_eq_of_degree_eq_some
    rw [show f = X ^ 2 + (C u * X + C v) from add_assoc _ _ _,
      degree_add_eq_left_of_degree_lt hdlt, degree_X_pow]
  have heval : ∀ r : K, f.eval r ≠ 0 := by
    intro r; simpa [f] using hnoroot r
  have hirr : Irreducible f := by
    refine ⟨not_isUnit_of_natDegree_pos f (by rw [hdeg]; omega), ?_⟩
    intro a b hab
    by_contra hnu
    push Not at hnu
    rcases hnu with ⟨ha, hb⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp [hmonic.ne_zero] at hab
    have hb0 : b ≠ 0 := by rintro rfl; simp [hmonic.ne_zero] at hab
    have hda : 0 < a.natDegree := natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_ne_zero_of_nonunit ha0 ha)
    have hdb : 0 < b.natDegree := natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_ne_zero_of_nonunit hb0 hb)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    have ha1 : a.natDegree = 1 := by omega
    obtain ⟨r, hr⟩ : ∃ r : K, a.eval r = 0 := exists_root_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr ha1)
    apply heval r
    rw [hab, eval_mul, hr, zero_mul]
  have : Fact (Irreducible f) := ⟨hirr⟩
  let L := AdjoinRoot f
  let α : L := AdjoinRoot.root f
  have hroot : α ^ 2 + algebraMap K L u * α + algebraMap K L v = 0 := by
    have h0 : eval₂ (algebraMap K L) α f = 0 := AdjoinRoot.eval₂_root f
    simpa only [f, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] using h0
  have hα_sq : α ^ 2 = -(algebraMap K L u) * α - algebraMap K L v := by
    linear_combination hroot
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hpb_dim : pb.dim = 2 := by change f.natDegree = 2; exact hdeg
  have hpb_gen : pb.gen = α := rfl
  let coords : L ≃ₗ[K] (Fin pb.dim → K) := pb.basis.equivFun
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  let c₀ : L →ₗ[K] K := (LinearMap.proj i0).comp coords.toLinearMap
  let c₁ : L →ₗ[K] K := (LinearMap.proj i1).comp coords.toLinearMap
  have hdecomp : ∀ z : L, z = algebraMap K L (c₀ z) + algebraMap K L (c₁ z) * α := by
    intro z
    have hz := (pb.basis.sum_equivFun z).symm
    have hfin : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1,
        true_iff]
      omega
    have hne : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
    rw [hfin, Finset.sum_pair hne] at hz
    have hb0 : pb.basis i0 = 1 := by simp [i0, PowerBasis.basis_eq_pow]
    have hb1 : pb.basis i1 = α := by simp [i1, PowerBasis.basis_eq_pow, hpb_gen]
    rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one] at hz
    exact hz
  have hbasis0 : pb.basis i0 = 1 := by simp [i0, PowerBasis.basis_eq_pow]
  have hbasis1 : pb.basis i1 = α := by simp [i1, PowerBasis.basis_eq_pow, hpb_gen]
  have hne01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hc₀_one : c₀ 1 = 1 := by
    rw [← hbasis0]
    change pb.basis.equivFun (pb.basis i0) i0 = 1
    rw [Module.Basis.equivFun_self, if_pos rfl]
  have hc₁_one : c₁ 1 = 0 := by
    rw [← hbasis0]
    change pb.basis.equivFun (pb.basis i0) i1 = 0
    rw [Module.Basis.equivFun_self, if_neg hne01]
  have hc₀_α : c₀ α = 0 := by
    rw [← hbasis1]
    change pb.basis.equivFun (pb.basis i1) i0 = 0
    rw [Module.Basis.equivFun_self, if_neg hne01.symm]
  have hc₁_α : c₁ α = 1 := by
    rw [← hbasis1]
    change pb.basis.equivFun (pb.basis i1) i1 = 1
    rw [Module.Basis.equivFun_self, if_pos rfl]
  let β : L := -(algebraMap K L u) - α
  have hβ : aeval β f = 0 := by
    simp only [f, map_add, map_pow, map_mul, aeval_X, aeval_C, β]
    linear_combination hroot
  let σHom : L →ₐ[K] L := AdjoinRoot.liftAlgHom f (Algebra.ofId K L) β hβ
  have hσ_α : σHom α = β := AdjoinRoot.liftAlgHom_root f (Algebra.ofId K L) β hβ
  have hσ_invol : ∀ z : L, σHom (σHom z) = z := by
    have hcomp : σHom.comp σHom = AlgHom.id K L := by
      apply AdjoinRoot.algHom_ext
      simp only [AlgHom.comp_apply]
      change σHom (σHom α) = α
      rw [hσ_α]
      simp only [β, map_sub, map_neg, AlgHom.commutes]
      change -(algebraMap K L u) - σHom α = α
      rw [hσ_α]
      ring
    exact fun z => AlgHom.congr_fun hcomp z
  let σ : L ≃ₐ[K] L := AlgEquiv.ofAlgHom σHom σHom
    (AlgHom.ext hσ_invol) (AlgHom.ext hσ_invol)
  have hσ_α_ne : σ α ≠ α := by
    intro heq
    have h2 : (2 : K) • α = -(algebraMap K L u) := by
      have : -(algebraMap K L u) - α = α := by simpa [σ, hσ_α, β] using heq
      rw [Algebra.smul_def, map_ofNat]
      linear_combination -this
    by_cases hchar2 : (2 : K) = 0
    · have hu0 : u = 0 := by
        rw [hchar2, zero_smul] at h2
        exact (map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective).mp (neg_eq_zero.mp h2.symm)
      have hsq_inj : Function.Injective (fun x : K => x ^ 2) := by
        intro x y hxy
        have hsub : (x - y) ^ 2 = 0 := by
          linear_combination hxy - (x * y - y ^ 2) * hchar2
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp hsq_inj) (-v)
      apply hnoroot r
      have hr' : r ^ 2 = -v := hr
      rw [hu0, hr']; ring
    · apply hnoroot (-u / 2)
      have hα_eq : α = algebraMap K L (-u / 2) := by
        rw [Algebra.smul_def] at h2
        have h2L : algebraMap K L 2 ≠ 0 :=
          fun h => hchar2 ((map_eq_zero_iff _ (algebraMap K L).injective).mp h)
        apply mul_left_cancel₀ h2L
        rw [h2, ← map_mul, ← map_neg]
        congr 1
        field_simp
      rw [hα_eq] at hroot
      have : algebraMap K L ((-u / 2) ^ 2 + u * (-u / 2) + v) = 0 := by
        simpa [map_add, map_mul, map_pow] using hroot
      exact (map_eq_zero_iff _ (algebraMap K L).injective).mp this
  exact ⟨{
    L := L, u := u, v := v, α := α, α_sq := hα_sq,
    c₀ := c₀, c₁ := c₁, decomp := hdecomp,
    c₀_one := hc₀_one, c₁_one := hc₁_one, c₀_α := hc₀_α, c₁_α := hc₁_α,
    σ := σ, σ_invol := hσ_invol, σ_α_ne := hσ_α_ne }⟩
/-! ### 2. The split rank-2 torus `MonoidAlgebra F (Multiplicative (ℤ × ℤ))` and reductivity -/

private abbrev Γ : Type := Multiplicative (ℤ × ℤ)

private def e₁ : Γ := Multiplicative.ofAdd (1, 0)
private def e₂ : Γ := Multiplicative.ofAdd (0, 1)

private lemma gamma_decomp (g : Γ) :
    g = e₁ ^ (Multiplicative.toAdd g).1 * e₂ ^ (Multiplicative.toAdd g).2 := by
  apply Multiplicative.toAdd.injective
  simp [e₁, e₂, toAdd_mul, toAdd_zpow]
private lemma single_mem_adjoin_gens (F : Type) [Field F] (g : Γ) :
    MonoidAlgebra.single g (1 : F) ∈
      Algebra.adjoin F ({MonoidAlgebra.single e₁ 1, MonoidAlgebra.single e₁⁻¹ 1,
        MonoidAlgebra.single e₂ 1, MonoidAlgebra.single e₂⁻¹ 1} : Set (MonoidAlgebra F Γ)) := by
  let S := Algebra.adjoin F ({MonoidAlgebra.single e₁ 1, MonoidAlgebra.single e₁⁻¹ 1,
    MonoidAlgebra.single e₂ 1, MonoidAlgebra.single e₂⁻¹ 1} : Set (MonoidAlgebra F Γ))
  have hzpow : ∀ (x : Γ) (m : ℤ),
      MonoidAlgebra.single x (1 : F) ∈ S → MonoidAlgebra.single x⁻¹ (1 : F) ∈ S →
      MonoidAlgebra.single (x ^ m) (1 : F) ∈ S := by
    intro x m hx hxi
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ← one_pow n, ← MonoidAlgebra.single_pow]
      exact S.pow_mem hx n
    | negSucc n =>
      have hp : MonoidAlgebra.single (x⁻¹ ^ (n + 1)) (1 : F) =
          (MonoidAlgebra.single x⁻¹ (1 : F)) ^ (n + 1) := by
        rw [MonoidAlgebra.single_pow, one_pow]
      rw [zpow_negSucc, ← inv_pow, hp]
      exact S.pow_mem hxi (n + 1)
  have hmul1 : MonoidAlgebra.single g (1 : F) =
    MonoidAlgebra.single (e₁ ^ (Multiplicative.toAdd g).1) 1 *
      MonoidAlgebra.single (e₂ ^ (Multiplicative.toAdd g).2) 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_one, ← gamma_decomp]
  rw [hmul1]
  refine S.mul_mem (hzpow e₁ _ ?_ ?_) (hzpow e₂ _ ?_ ?_)
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
private instance instFiniteTypeTorus (F : Type) [Field F] :
    Algebra.FiniteType F (MonoidAlgebra F Γ) := by
  classical
  let s : Finset (MonoidAlgebra F Γ) :=
    {MonoidAlgebra.single e₁ 1, MonoidAlgebra.single e₁⁻¹ 1,
     MonoidAlgebra.single e₂ 1, MonoidAlgebra.single e₂⁻¹ 1}
  refine ⟨⟨s, ?_⟩⟩
  have hs : (s : Set (MonoidAlgebra F Γ)) =
    {MonoidAlgebra.single e₁ 1, MonoidAlgebra.single e₁⁻¹ 1,
     MonoidAlgebra.single e₂ 1, MonoidAlgebra.single e₂⁻¹ 1} := by simp [s]
  rw [hs]
  rw [eq_top_iff]
  intro x _
  induction x using MonoidAlgebra.induction_on with
  | of g => simpa using single_mem_adjoin_gens F g
  | add a b ha hb => exact Subalgebra.add_mem _ (ha trivial) (hb trivial)
  | smul r a ha => exact Subalgebra.smul_mem _ (ha trivial) r
private lemma isDomain_torus (F : Type) [Field F] : IsDomain (MonoidAlgebra F Γ) := by
  let e : Γ ≃* Multiplicative (Lex (ℤ × ℤ)) :=
    { Multiplicative.toAdd.trans (toLex.trans Multiplicative.ofAdd) with
      map_mul' := fun _ _ => rfl }
  let re : MonoidAlgebra F Γ ≃+* MonoidAlgebra F (Multiplicative (Lex (ℤ × ℤ))) :=
    MonoidAlgebra.domCongr F F e
  exact re.toMulEquiv.isDomain (MonoidAlgebra F (Multiplicative (Lex (ℤ × ℤ))))
private lemma connectedSpace_torus (F : Type) [Field F] :
    ConnectedSpace (PrimeSpectrum (MonoidAlgebra F Γ)) := by
  have : IsDomain (MonoidAlgebra F Γ) := isDomain_torus F
  infer_instance
private lemma smooth_torus (F : Type) [Field F] :
    Algebra.Smooth F (MonoidAlgebra F Γ) := by
  let P := MvPolynomial (Fin 2) F
  let φ : P →ₐ[F] MonoidAlgebra F Γ :=
    MvPolynomial.aeval ![MonoidAlgebra.single e₁ (1 : F), MonoidAlgebra.single e₂ (1 : F)]
  let _ : Algebra P (MonoidAlgebra F Γ) := φ.toRingHom.toAlgebra
  have halg : ∀ p : P, algebraMap P (MonoidAlgebra F Γ) p = φ p := fun _ => rfl
  let w : P := MvPolynomial.X 0 * MvPolynomial.X 1
  have hφ_mon : ∀ (s : Fin 2 →₀ ℕ) (c : F),
      φ (MvPolynomial.monomial s c) =
        MonoidAlgebra.single (Multiplicative.ofAdd ((s 0 : ℤ), (s 1 : ℤ))) c := by
    intro s c
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
    have hprod : (s.prod fun i n => φ (MvPolynomial.X i ^ n)) =
        MonoidAlgebra.single (Multiplicative.ofAdd ((s 0 : ℤ), (s 1 : ℤ))) (1 : F) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two, map_pow, map_pow]
      have hx0 : φ (MvPolynomial.X 0) = MonoidAlgebra.single e₁ (1 : F) := MvPolynomial.aeval_X _ 0
      have hx1 : φ (MvPolynomial.X 1) = MonoidAlgebra.single e₂ (1 : F) := MvPolynomial.aeval_X _ 1
      rw [hx0, hx1, MonoidAlgebra.single_pow, MonoidAlgebra.single_pow, one_pow, one_pow,
        MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      apply Multiplicative.toAdd.injective
      ext <;> simp [e₁, e₂]
    rw [hprod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hφ_w : ∀ n : ℕ,
      φ (w ^ n) = MonoidAlgebra.single (Multiplicative.ofAdd ((n : ℤ), (n : ℤ))) 1 := by
    intro n
    have hw1 : φ w = MonoidAlgebra.single (Multiplicative.ofAdd (1, 1)) 1 := by
      change φ (MvPolynomial.X 0 * MvPolynomial.X 1) = _
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, MonoidAlgebra.single_mul_single,
        mul_one]
      rfl
    rw [map_pow, hw1, MonoidAlgebra.single_pow, one_pow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
  have hloc : IsLocalization (Submonoid.powers w) (MonoidAlgebra F Γ) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [halg, hφ_w n]
      exact ⟨⟨MonoidAlgebra.single (Multiplicative.ofAdd ((n : ℤ), (n : ℤ))) 1,
        MonoidAlgebra.single (Multiplicative.ofAdd (-(n : ℤ), -(n : ℤ))) 1,
        by rw [MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]; simp; rfl,
        by rw [MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]; simp; rfl⟩, rfl⟩
    · intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => exact ⟨(0, 1), by simp [halg]⟩
      | add x y hx hy =>
        rcases hx with ⟨⟨p₁, s₁⟩, h₁⟩
        rcases hy with ⟨⟨p₂, s₂⟩, h₂⟩
        refine ⟨(s₂.1 * p₁ + s₁.1 * p₂, s₁ * s₂), ?_⟩
        simp only [Submonoid.coe_mul, halg, map_add, map_mul] at h₁ h₂ ⊢
        linear_combination φ s₂.1 * h₁ + φ s₁.1 * h₂
      | single g c =>
        let m : ℤ := (Multiplicative.toAdd g).1
        let n : ℤ := (Multiplicative.toAdd g).2
        let N : ℕ := (max (-m) (-n)).toNat
        let s : Fin 2 →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm ![(m + N).toNat, (n + N).toNat]
        refine ⟨(MvPolynomial.monomial s c, ⟨w ^ N, N, rfl⟩), ?_⟩
        simp only [halg, hφ_mon, hφ_w, MonoidAlgebra.single_mul_single, mul_one]
        congr 1
        apply Multiplicative.toAdd.injective
        have hs0 : s 0 = (m + N).toNat := rfl
        have hs1 : s 1 = (n + N).toNat := rfl
        rw [hs0, hs1, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]
        apply Prod.ext
        · show m + (N : ℤ) = ((m + N).toNat : ℤ); omega
        · show n + (N : ℤ) = ((n + N).toNat : ℤ); omega
    · intro p₁ p₂ hp
      simp only [halg] at hp
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      rw [← sub_eq_zero, ← map_sub] at hp
      rw [← sub_eq_zero]
      set q := p₁ - p₂
      ext s
      have hcoeff :
          (φ q).coeff (Multiplicative.ofAdd ((s 0 : ℤ), (s 1 : ℤ))) = MvPolynomial.coeff s q := by
        induction q using MvPolynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial t c =>
          rw [hφ_mon, MvPolynomial.coeff_monomial, MonoidAlgebra.coeff_single, Finsupp.single_apply]
          have hiff :
              Multiplicative.ofAdd ((t 0 : ℤ), (t 1 : ℤ)) =
                Multiplicative.ofAdd ((s 0 : ℤ), (s 1 : ℤ)) ↔ t = s := by
            simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Nat.cast_inj]
            exact ⟨fun ⟨h0, h1⟩ => by ext i; fin_cases i <;> assumption,
              fun h => by subst h; exact ⟨rfl, rfl⟩⟩
          by_cases h : t = s
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (mt hiff.mp h), if_neg h]
      rw [MvPolynomial.coeff_zero, ← hcoeff, hp]; rfl
  have : IsLocalization (Submonoid.powers w) (MonoidAlgebra F Γ) := hloc
  have : IsScalarTower F P (MonoidAlgebra F Γ) :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.FormallySmooth P (MonoidAlgebra F Γ) :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers w)
  have : Algebra.FormallySmooth F (MonoidAlgebra F Γ) :=
    Algebra.FormallySmooth.comp F P (MonoidAlgebra F Γ)
  have : Algebra.FinitePresentation F (MonoidAlgebra F Γ) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}
/-- Any affine algebraic group scheme over `K` whose base change to `K̄ = AlgebraicClosure K` is
isomorphic as a `K̄`-group scheme to `𝔾_{m, K̄}^2 = Spec K̄[ℤ × ℤ]` is connected reductive. -/
private lemma isReductive_of_baseEquiv {K : Type} [Field K] (G : AffineGroupScheme K)
    (Φ : BaseCoord G ≃ₐ[AlgebraicClosure K] MonoidAlgebra (AlgebraicClosure K) Γ)
    (hone : ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R] (g : Γ),
      pointOne G R (Φ.symm (MonoidAlgebra.single g 1)) = 1)
    (hmul : ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
      (h₁ h₂ : BaseCoord G →ₐ[AlgebraicClosure K] R) (g : Γ),
      pointMul G R h₁ h₂ (Φ.symm (MonoidAlgebra.single g 1)) =
        h₁ (Φ.symm (MonoidAlgebra.single g 1)) * h₂ (Φ.symm (MonoidAlgebra.single g 1))) :
    IsReductive G := by
  let Kbar := AlgebraicClosure K
  have hsmooth : Algebra.Smooth Kbar (BaseCoord G) := by
    have : Algebra.Smooth Kbar (MonoidAlgebra Kbar Γ) := smooth_torus Kbar
    exact Algebra.Smooth.of_equiv Φ.symm
  have hconn : ConnectedSpace (PrimeSpectrum (BaseCoord G)) := by
    have : ConnectedSpace (PrimeSpectrum (MonoidAlgebra Kbar Γ)) := connectedSpace_torus Kbar
    have hsurj : Function.Surjective (PrimeSpectrum.comap Φ.toRingHom) := fun p =>
      ⟨PrimeSpectrum.comap Φ.symm.toRingHom p,
        PrimeSpectrum.ext (Ideal.ext fun x => by simp [PrimeSpectrum.comap])⟩
    exact connectedSpace_iff_univ.mpr (hsurj.range_eq ▸ isConnected_range (PrimeSpectrum.continuous_comap Φ.toRingHom))
  refine ⟨hsmooth, hconn, ?_⟩
  intro I hnorm _ _ hunip
  refine le_antisymm hnorm.1 ?_
  have hchar : ∀ g : Γ, Φ.symm (MonoidAlgebra.single g 1) - 1 ∈ I := by
    intro g
    let u : BaseCoord G := Φ.symm (MonoidAlgebra.single g 1)
    let ρ : SubgroupRep G I Kbar := {
      act := fun R _ _ h _ => h u • LinearMap.id
      act_one := fun R _ _ _ => by
        simp [u, hone R g]
      act_mul := fun R _ _ h₁ h₂ _ _ _ => by
        apply LinearMap.ext; intro x; simp [u, hmul R h₁ h₂ g, mul_smul]
      act_natural := fun R S _ _ _ _ f h _ _ v => by
        simp only [LinearMap.smul_apply, LinearMap.id_apply, AlgHom.comp_apply,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply] }
    obtain ⟨v, hv, hfix⟩ := hunip Kbar ρ
    let Q := BaseCoord G ⧸ I
    let π : BaseCoord G →ₐ[Kbar] Q := Ideal.Quotient.mkₐ Kbar I
    have hπ : I ≤ RingHom.ker π := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hfv := hfix Q π hπ
    have hrid := congrArg (TensorProduct.rid Kbar Q) hfv
    simp only [ρ, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one] at hrid
    change v • π u = v • (1 : Q) at hrid
    have hq : π u = 1 := by
      have h1 : v • (π u) = v • (1 : Q) := hrid
      simpa [hv] using congrArg (v⁻¹ • ·) h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by change π (u - 1) = 0; rw [map_sub, map_one, hq, sub_self])
  intro b hb
  rw [RingHom.mem_ker] at hb
  have hmem : ∀ m : MonoidAlgebra Kbar Γ,
      Φ.symm m - algebraMap Kbar (BaseCoord G) (pointOne G Kbar (Φ.symm m)) ∈ I := by
    intro m
    induction m using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simpa only [map_add, add_sub_add_comm] using I.add_mem hx hy
    | single g c =>
      have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : Kbar) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, map_smul, hone Kbar g, smul_eq_mul, mul_one,
        Algebra.algebraMap_eq_smul_one, ← smul_sub]
      rw [Algebra.smul_def]
      exact I.mul_mem_left _ (hchar g)
  have hbm := hmem (Φ b)
  rwa [AlgEquiv.symm_apply_apply, hb, map_zero, sub_zero] at hbm
private lemma comul_single_eq {F : Type} [Field F] (g : Γ) (c : F) :
    Coalgebra.comul (R := F) (MonoidAlgebra.single g c) =
      MonoidAlgebra.single g c ⊗ₜ[F] MonoidAlgebra.single g 1 := by
  have h : Coalgebra.comul (R := F) (MonoidAlgebra.single g c) =
      MonoidAlgebra.single g 1 ⊗ₜ[F] MonoidAlgebra.single g c := by
    simp [MonoidAlgebra.comul_single]
  have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : F) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h, hs, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
private noncomputable def mapCoeffAlgHom {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (f : R →ₐ[K] S) :
    MonoidAlgebra R Γ →ₐ[K] MonoidAlgebra S Γ :=
  { MonoidAlgebra.liftNCRingHom (MonoidAlgebra.singleOneRingHom.comp f.toRingHom)
      (MonoidAlgebra.of S Γ) (fun _ _ => Commute.all _ _) with
    commutes' := fun k => by
      change MonoidAlgebra.liftNCRingHom (MonoidAlgebra.singleOneRingHom.comp f.toRingHom)
          (MonoidAlgebra.of S Γ) (fun _ _ => Commute.all _ _)
          (MonoidAlgebra.single (1 : Γ) (algebraMap K R k)) =
        MonoidAlgebra.single (1 : Γ) (algebraMap K S k)
      rw [MonoidAlgebra.liftNCRingHom_single]
      change MonoidAlgebra.single (1 : Γ) (f (algebraMap K R k)) * MonoidAlgebra.single (1 : Γ) (1 : S) = _
      rw [MonoidAlgebra.single_mul_single, mul_one, mul_one, f.commutes] }
private lemma mapCoeffAlgHom_single {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : Γ) (r : R) :
    mapCoeffAlgHom f (MonoidAlgebra.single g r) = MonoidAlgebra.single g (f r) := by
  rw [mapCoeffAlgHom, AlgHom.coe_mk, MonoidAlgebra.liftNCRingHom_single]
  change MonoidAlgebra.single (1 : Γ) (f r) * MonoidAlgebra.single g (1 : S) = _
  rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
private lemma pointOne_tmul {K : Type} [Field K] (G : AffineGroupScheme K)
    (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R] (c : AlgebraicClosure K) (a : G.Coord) :
    pointOne G R (c ⊗ₜ[K] a) =
      algebraMap (AlgebraicClosure K) R c *
        algebraMap (AlgebraicClosure K) R
          (algebraMap K (AlgebraicClosure K) (Coalgebra.counit (R := K) a)) := by
  let _ : Algebra K R :=
    ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := IsScalarTower.of_algebraMap_eq' rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId (AlgebraicClosure K) R)
    ((Algebra.ofId K R).comp (Bialgebra.counitAlgHom K G.Coord))
    (fun _ _ => mul_comm _ _) c a
private lemma pointMul_tmul_single {K : Type} [Field K] (G : AffineGroupScheme K)
    (R : Type) [CommRing R] [Algebra (AlgebraicClosure K) R]
    (h₁ h₂ : BaseCoord G →ₐ[AlgebraicClosure K] R)
    (c : AlgebraicClosure K) (a p q : G.Coord)
    (ha : Coalgebra.comul (R := K) a = p ⊗ₜ[K] q) :
    pointMul G R h₁ h₂ (c ⊗ₜ[K] a) =
      algebraMap (AlgebraicClosure K) R c * (h₁ (1 ⊗ₜ[K] p) * h₂ (1 ⊗ₜ[K] q)) := by
  let _ : Algebra K R :=
    ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := IsScalarTower.of_algebraMap_eq' rfl
  let μ := Algebra.TensorProduct.lift (restrictCoord h₁) (restrictCoord h₂)
    (fun _ _ => mul_comm _ _)
  have h1 : pointMul G R h₁ h₂ (c ⊗ₜ[K] a) =
      algebraMap (AlgebraicClosure K) R c * μ (Coalgebra.comul (R := K) a) :=
    Algebra.TensorProduct.lift_tmul (Algebra.ofId (AlgebraicClosure K) R)
      (μ.comp (Bialgebra.comulAlgHom K G.Coord)) (fun _ _ => mul_comm _ _) c a
  rw [h1, ha]
  exact congrArg (algebraMap (AlgebraicClosure K) R c * ·)
    (Algebra.TensorProduct.lift_tmul (restrictCoord h₁) (restrictCoord h₂)
      (fun _ _ => mul_comm _ _) p q)
/-- The split rank-2 torus `G = 𝔾_{m, K}^2 = Spec K[ℤ × ℤ]` over `K`. -/
private noncomputable abbrev splitTorus (K : Type) [Field K] : AffineGroupScheme K where
  Coord := MonoidAlgebra K Γ
private lemma splitTorus_isReductive (K : Type) [Field K] : IsReductive (splitTorus K) := by
  let Kbar := AlgebraicClosure K
  let toM : (Kbar ⊗[K] MonoidAlgebra K Γ) →ₐ[Kbar] MonoidAlgebra Kbar Γ :=
    Algebra.TensorProduct.lift (Algebra.ofId Kbar (MonoidAlgebra Kbar Γ))
      (mapCoeffAlgHom (Algebra.ofId K Kbar)) (fun _ _ => mul_comm _ _)
  let fromM : MonoidAlgebra Kbar Γ →ₐ[Kbar] (Kbar ⊗[K] MonoidAlgebra K Γ) :=
    MonoidAlgebra.lift Kbar (Kbar ⊗[K] MonoidAlgebra K Γ) Γ
      { toFun := fun g => (1 : Kbar) ⊗ₜ[K] MonoidAlgebra.single g (1 : K)
        map_one' := rfl
        map_mul' := fun g₁ g₂ => by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, MonoidAlgebra.single_mul_single,
            mul_one] }
  have hfromM_s : ∀ g : Γ, fromM (MonoidAlgebra.single g 1) =
      (1 : Kbar) ⊗ₜ[K] MonoidAlgebra.single g (1 : K) := fun g =>
    (MonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  have htoM_s : ∀ g : Γ,
      toM ((1 : Kbar) ⊗ₜ[K] MonoidAlgebra.single g (1 : K)) =
        MonoidAlgebra.single g (1 : Kbar) := fun g =>
    (Algebra.TensorProduct.lift_tmul (Algebra.ofId Kbar (MonoidAlgebra Kbar Γ))
      (mapCoeffAlgHom (Algebra.ofId K Kbar)) (fun _ _ => mul_comm _ _)
      (1 : Kbar) (MonoidAlgebra.single g (1 : K))).trans
      (by rw [map_one, one_mul, mapCoeffAlgHom_single, Algebra.ofId_apply, map_one])
  have hleft : Function.LeftInverse fromM toM := by
    intro z
    refine TensorProduct.induction_on z (by rw [map_zero, map_zero]) ?_
      (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    intro c f
    have hc : c ⊗ₜ[K] f = c • ((1 : Kbar) ⊗ₜ[K] f) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul]; clear hc; congr 1
    induction f using MonoidAlgebra.induction_linear with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | single g r =>
      have hs : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : K) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hsm : (1 : Kbar) ⊗ₜ[K] (r • MonoidAlgebra.single g (1 : K)) =
          algebraMap K Kbar r • ((1 : Kbar) ⊗ₜ[K] MonoidAlgebra.single g (1 : K)) := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, hsm, map_smul, map_smul, htoM_s, hfromM_s]
  have hright : Function.RightInverse fromM toM := by
    intro m
    induction m using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single g c =>
      have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : Kbar) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, map_smul, hfromM_s, htoM_s]
  let Φ : BaseCoord (splitTorus K) ≃ₐ[Kbar] MonoidAlgebra Kbar Γ :=
    AlgEquiv.ofAlgHom toM fromM (AlgHom.ext hright) (AlgHom.ext hleft)
  have hΦsymm : ∀ g : Γ,
      Φ.symm (MonoidAlgebra.single g 1) = (1 : Kbar) ⊗ₜ[K] MonoidAlgebra.single g (1 : K) :=
    fun g => hfromM_s g
  refine isReductive_of_baseEquiv (splitTorus K) Φ ?_ ?_
  · intro R _ _ g
    rw [hΦsymm]
    refine (pointOne_tmul (splitTorus K) R 1 (MonoidAlgebra.single g (1 : K))).trans ?_
    change algebraMap Kbar R 1 *
      algebraMap Kbar R (algebraMap K Kbar
        (Coalgebra.counit (R := K) (MonoidAlgebra.single g (1 : K)))) = 1
    rw [MonoidAlgebra.counit_single]; simp
  · intro R _ _ h₁ h₂ g
    have hs : Φ.symm (MonoidAlgebra.single g 1) =
        ((1 : Kbar) ⊗ₜ[K] (MonoidAlgebra.single g (1 : K) : (splitTorus K).Coord)) := hΦsymm g
    rw [hs]
    refine (pointMul_tmul_single (splitTorus K) R h₁ h₂ 1
      (MonoidAlgebra.single g (1 : K)) (MonoidAlgebra.single g (1 : K))
      (MonoidAlgebra.single g (1 : K)) (comul_single_eq g 1)).trans ?_
    rw [map_one (algebraMap Kbar R), one_mul]
/-! ### 3. The Weil-restricted rank-2 torus `Res_{L/K}(𝔾_{m, L})` via Galois descent -/

section TwistedTorus

variable {K : Type} [Field K] (E : QuadExt K)

private abbrev HL : Type := MonoidAlgebra E.L Γ

private def swapΓ : Γ →* Γ where
  toFun g := Multiplicative.ofAdd (Multiplicative.toAdd g).swap
  map_one' := rfl
  map_mul' g₁ g₂ := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [toAdd_mul]
private lemma swapΓ_invol (g : Γ) : swapΓ (swapΓ g) = g := by
  apply Multiplicative.toAdd.injective
  ext <;> simp [swapΓ]
/-- The `σ`-semilinear coordinate-swapping `K`-algebra involution `τ` on `L[ℤ × ℤ]`. -/
private noncomputable def tau : HL E →ₐ[K] HL E :=
  (mapCoeffAlgHom E.σ.toAlgHom).comp
    (MonoidAlgebra.domCongr K E.L
      { swapΓ with
        invFun := swapΓ
        left_inv := swapΓ_invol
        right_inv := swapΓ_invol }).toAlgHom
private lemma tau_single (g : Γ) (c : E.L) :
    tau E (MonoidAlgebra.single g c) = MonoidAlgebra.single (swapΓ g) (E.σ c) := by
  simp [tau, mapCoeffAlgHom_single, MonoidAlgebra.domCongr_single]
private lemma tau_smul (c : E.L) (f : HL E) : tau E (c • f) = E.σ c • tau E f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [smul_add, map_add, hx, hy]
  | single g r => simp [tau_single, map_mul]
private lemma tau_invol (f : HL E) : tau E (tau E f) = f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g r => simp [tau_single, swapΓ_invol, E.σ_invol]
/-- The `τ`-invariant `K`-subalgebra `A' = L[ℤ × ℤ]^τ`, coordinate ring of `Res_{L/K}(𝔾_{m, L})`. -/
private noncomputable def twistSubalg : Subalgebra K (HL E) where
  carrier := {f | tau E f = f}
  mul_mem' {a b} ha hb := by change tau E (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one (tau E)
  add_mem' {a b} ha hb := by change tau E (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero (tau E)
  algebraMap_mem' r := AlgHom.commutes (tau E) r
private noncomputable def delta : E.L := E.σ E.α - E.α

private lemma delta_ne_zero : delta E ≠ 0 := sub_ne_zero.mpr E.σ_α_ne

private lemma sigma_delta : E.σ (delta E) = -delta E := by
  simp [delta, map_sub, E.σ_invol]
private noncomputable def proj₀Raw (f : HL E) : HL E :=
  ((delta E)⁻¹ * E.σ E.α) • f - ((delta E)⁻¹ * E.α) • tau E f
private noncomputable def proj₁Raw (f : HL E) : HL E :=
  ((delta E)⁻¹) • (tau E f - f)
private lemma proj₀Raw_mem (f : HL E) : proj₀Raw E f ∈ twistSubalg E := by
  change tau E (proj₀Raw E f) = proj₀Raw E f
  simp only [proj₀Raw, map_sub, tau_smul, map_mul, map_inv₀, sigma_delta, E.σ_invol, tau_invol,
    inv_neg, neg_mul, neg_smul]
  abel
private lemma proj₁Raw_mem (f : HL E) : proj₁Raw E f ∈ twistSubalg E := by
  change tau E (proj₁Raw E f) = proj₁Raw E f
  simp only [proj₁Raw, tau_smul, map_sub, map_inv₀, sigma_delta, tau_invol, inv_neg, neg_smul,
    ← smul_neg, neg_sub]
private noncomputable def proj₀ : HL E →ₗ[K] twistSubalg E where
  toFun f := ⟨proj₀Raw E f, proj₀Raw_mem E f⟩
  map_add' x y := by
    apply Subtype.ext; change proj₀Raw E (x + y) = proj₀Raw E x + proj₀Raw E y
    simp only [proj₀Raw, map_add, smul_add]; abel
  map_smul' r x := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, proj₀Raw, AlgHom.map_smul_of_tower, smul_sub,
      smul_comm r]
private noncomputable def proj₁ : HL E →ₗ[K] twistSubalg E where
  toFun f := ⟨proj₁Raw E f, proj₁Raw_mem E f⟩
  map_add' x y := by
    apply Subtype.ext; change proj₁Raw E (x + y) = proj₁Raw E x + proj₁Raw E y
    simp only [proj₁Raw, map_add, smul_sub, smul_add]; abel
  map_smul' r x := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, proj₁Raw, AlgHom.map_smul_of_tower, smul_sub,
      smul_comm r]
private lemma proj_decomp (f : HL E) :
    (proj₀ E f : HL E) + E.α • (proj₁ E f : HL E) = f := by
  simp only [proj₀, proj₁, LinearMap.coe_mk, AddHom.coe_mk, proj₀Raw, proj₁Raw, smul_sub,
    ← mul_smul]
  have h1 : (delta E)⁻¹ * E.σ E.α - E.α * (delta E)⁻¹ = 1 := by
    have hd := delta_ne_zero E
    have : E.σ E.α - E.α = delta E := rfl
    field_simp
    exact this
  have h2 : E.α * (delta E)⁻¹ - (delta E)⁻¹ * E.α = 0 := by ring
  calc ((delta E)⁻¹ * E.σ E.α) • f - ((delta E)⁻¹ * E.α) • tau E f +
        ((E.α * (delta E)⁻¹) • tau E f - (E.α * (delta E)⁻¹) • f)
      = ((delta E)⁻¹ * E.σ E.α - E.α * (delta E)⁻¹) • f +
        (E.α * (delta E)⁻¹ - (delta E)⁻¹ * E.α) • tau E f := by
          rw [sub_smul, sub_smul]; abel
    _ = f := by rw [h1, h2, one_smul, zero_smul, add_zero]
private lemma proj_unique {a₀ a₁ : twistSubalg E} (h : (a₀ : HL E) + E.α • (a₁ : HL E) = 0) :
    a₀ = 0 ∧ a₁ = 0 := by
  have hτ : (a₀ : HL E) + E.σ E.α • (a₁ : HL E) = 0 := by
    have := congrArg (tau E) h
    have h0 : tau E a₀.1 = a₀.1 := a₀.2
    have h1 : tau E a₁.1 = a₁.1 := a₁.2
    simpa [map_add, tau_smul, h0, h1] using this
  have hsub : delta E • (a₁ : HL E) = 0 := by
    rw [delta, sub_smul]
    have := sub_eq_zero.mpr (hτ.trans h.symm)
    convert this using 1; abel
  have ha₁ : (a₁ : HL E) = 0 := by
    simpa [delta_ne_zero E] using congrArg ((delta E)⁻¹ • ·) hsub
  have ha₀ : (a₀ : HL E) = 0 := by simpa [ha₁] using h
  exact ⟨Subtype.ext ha₀, Subtype.ext ha₁⟩
private lemma proj_eq_iff {f : HL E} {a₀ a₁ : twistSubalg E}
    (h : f = (a₀ : HL E) + E.α • (a₁ : HL E)) :
    proj₀ E f = a₀ ∧ proj₁ E f = a₁ := by
  have hd : (proj₀ E f - a₀ : twistSubalg E).1 + E.α • (proj₁ E f - a₁ : twistSubalg E).1 = 0 := by
    change ((proj₀ E f : HL E) - a₀) + E.α • ((proj₁ E f : HL E) - a₁) = 0
    rw [smul_sub]
    have hp : (proj₀ E f : HL E) + E.α • (proj₁ E f : HL E) = (a₀ : HL E) + E.α • (a₁ : HL E) :=
      (proj_decomp E f).trans h
    calc (proj₀ E f : HL E) - a₀ + (E.α • (proj₁ E f : HL E) - E.α • (a₁ : HL E))
        = ((proj₀ E f : HL E) + E.α • (proj₁ E f : HL E)) - ((a₀ : HL E) + E.α • (a₁ : HL E)) := by abel
      _ = 0 := sub_eq_zero.mpr hp
  obtain ⟨h0, h1⟩ := proj_unique E hd
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
private lemma proj₀_coe (a : twistSubalg E) : proj₀ E (a : HL E) = a :=
  (proj_eq_iff E (a₀ := a) (a₁ := 0) (by simp)).1
private lemma proj₁_coe (a : twistSubalg E) : proj₁ E (a : HL E) = 0 :=
  (proj_eq_iff E (a₀ := a) (a₁ := 0) (by simp)).2
private lemma proj_alpha_smul (f : HL E) :
    proj₀ E (E.α • f) = (-E.v) • proj₁ E f ∧
    proj₁ E (E.α • f) = proj₀ E f - E.u • proj₁ E f := by
  apply proj_eq_iff E
  have hf := (proj_decomp E f).symm
  calc E.α • f
      = E.α • (proj₀ E f : HL E) + (E.α ^ 2) • (proj₁ E f : HL E) := by
          conv_lhs => rw [hf]
          rw [smul_add, sq, mul_smul]
    _ = ((-E.v) • proj₁ E f : twistSubalg E).1 +
        E.α • (proj₀ E f - E.u • proj₁ E f : twistSubalg E).1 := by
          rw [E.α_sq]
          have hsc : ∀ (r : K) (t : HL E), r • t = algebraMap K E.L r • t := fun r t => (IsScalarTower.algebraMap_smul E.L r t).symm
          change E.α • (proj₀ E f : HL E) +
              (-(algebraMap K E.L E.u) * E.α - algebraMap K E.L E.v) • (proj₁ E f : HL E) =
            (-E.v) • (proj₁ E f : HL E) +
              E.α • ((proj₀ E f : HL E) - E.u • (proj₁ E f : HL E))
          rw [hsc (-E.v), hsc E.u, map_neg, smul_sub, sub_smul, ← mul_smul, neg_smul, neg_mul,
            neg_smul, mul_comm E.α (algebraMap K E.L E.u)]
          abel
private lemma sigma_fixed_eq (z : E.L) (hz : E.σ z = z) : z = algebraMap K E.L (E.c₀ z) := by
  have hd := E.decomp z
  have hτ : E.σ z = algebraMap K E.L (E.c₀ z) + algebraMap K E.L (E.c₁ z) * E.σ E.α := by
    conv_lhs => rw [hd]
    simp [map_add, map_mul]
  have hdiff : algebraMap K E.L (E.c₁ z) * delta E = 0 := by
    rw [delta]; linear_combination -hτ + hd + hz
  have hc1 : algebraMap K E.L (E.c₁ z) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right (delta_ne_zero E)
  simpa [hc1] using hd
private lemma c_alpha_sq : E.c₀ (E.α ^ 2) = -E.v ∧ E.c₁ (E.α ^ 2) = -E.u := by
  rw [E.α_sq]
  have h1 : -(algebraMap K E.L E.u) * E.α - algebraMap K E.L E.v =
      (-E.u) • E.α + (-E.v) • (1 : E.L) := by
    simp [Algebra.smul_def]; ring
  rw [h1]
  simp [map_add, map_smul, E.c₀_one, E.c₁_one, E.c₀_α, E.c₁_α]
/-! #### `K`-linear retractions `H_L ⊗_L H_L → A' ⊗_K A'` (and 3-fold) and `HopfAlgebra K A'` -/

private noncomputable def iota₂ :
    (twistSubalg E ⊗[K] twistSubalg E) →ₐ[K] (HL E ⊗[E.L] HL E) :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (R := E.L) (S := E.L) (A := HL E) (B := HL E)).restrictScalars K
      |>.comp (twistSubalg E).val)
    ((Algebra.TensorProduct.includeRight (R := E.L) (A := HL E) (B := HL E)).restrictScalars K
      |>.comp (twistSubalg E).val)
    (fun _ _ => Commute.all _ _)
private lemma iota₂_tmul (a b : twistSubalg E) :
    iota₂ E (a ⊗ₜ[K] b) = (a : HL E) ⊗ₜ[E.L] (b : HL E) := by
  simp [iota₂, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]
/-- Descend a `K`-bilinear map `HL E × M → N` satisfying `B (α • x) y = B x (α • y)` to
a `K`-linear map `HL E ⊗_{E.L} M →ₗ[K] N`. -/
private noncomputable def liftBalanced {M N : Type}
    [AddCommGroup M] [Module E.L M] [Module K M] [IsScalarTower K E.L M]
    [AddCommGroup N] [Module K N]
    (B : HL E →ₗ[K] M →ₗ[K] N)
    (hα : ∀ (x : HL E) (y : M), B (E.α • x) y = B x (E.α • y)) :
    (HL E ⊗[E.L] M) →+ N :=
  have hbal : ∀ (c : E.L) (x : HL E) (y : M), B (c • x) y = B x (c • y) := fun c x y => by
    have hk : ∀ (r : K) (u : HL E) (v : M), B (algebraMap K E.L r • u) v = r • B u v := by
      intro r u v; rw [IsScalarTower.algebraMap_smul, map_smul, LinearMap.smul_apply]
    have hk' : ∀ (r : K) (u : HL E) (v : M), B u (algebraMap K E.L r • v) = r • B u v := by
      intro r u v; rw [IsScalarTower.algebraMap_smul, map_smul]
    rw [E.decomp c, add_smul, add_smul, map_add, LinearMap.add_apply, map_add,
      mul_smul, mul_smul, hk, hk, hk', hk', hα]
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x => (B x).toAddMonoidHom) fun x₁ x₂ =>
      AddMonoidHom.ext fun y => by simp [map_add])
    hbal
private noncomputable def liftBalancedLin {M N : Type}
    [AddCommGroup M] [Module E.L M] [Module K M] [IsScalarTower K E.L M]
    [AddCommGroup N] [Module K N]
    (B : HL E →ₗ[K] M →ₗ[K] N)
    (hα : ∀ (x : HL E) (y : M), B (E.α • x) y = B x (E.α • y)) :
    (HL E ⊗[E.L] M) →ₗ[K] N where
  toFun := liftBalanced E B hα
  map_add' := (liftBalanced E B hα).map_add
  map_smul' r w := by
    simp only [RingHom.id_apply]
    refine TensorProduct.induction_on w (by rw [smul_zero, map_zero, smul_zero]) ?_ ?_
    · intro x y
      change B (r • x) y = r • B x y
      rw [map_smul, LinearMap.smul_apply]
    · intro w₁ w₂ h₁ h₂
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
private lemma liftBalanced_tmul {M N : Type}
    [AddCommGroup M] [Module E.L M] [Module K M] [IsScalarTower K E.L M]
    [AddCommGroup N] [Module K N]
    (B : HL E →ₗ[K] M →ₗ[K] N)
    (hα : ∀ (x : HL E) (y : M), B (E.α • x) y = B x (E.α • y))
    (x : HL E) (y : M) :
    liftBalanced E B hα (x ⊗ₜ[E.L] y) = B x y := rfl
private noncomputable def mkBilin₀ {M P : Type}
    [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P]
    (q₀ q₁ : M →ₗ[K] P) :
    HL E →ₗ[K] M →ₗ[K] (twistSubalg E ⊗[K] P) :=
  (TensorProduct.mk K (twistSubalg E) P).compl₁₂ (proj₀ E) q₀ +
    (-E.v) • (TensorProduct.mk K (twistSubalg E) P).compl₁₂ (proj₁ E) q₁
private noncomputable def mkBilin₁ {M P : Type}
    [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P]
    (q₀ q₁ : M →ₗ[K] P) :
    HL E →ₗ[K] M →ₗ[K] (twistSubalg E ⊗[K] P) :=
  (TensorProduct.mk K (twistSubalg E) P).compl₁₂ (proj₀ E) q₁ +
    (TensorProduct.mk K (twistSubalg E) P).compl₁₂ (proj₁ E) q₀ +
    (-E.u) • (TensorProduct.mk K (twistSubalg E) P).compl₁₂ (proj₁ E) q₁
private lemma mkBilin₀_bal {M P : Type}
    [AddCommGroup M] [Module E.L M] [Module K M] [IsScalarTower K E.L M]
    [AddCommGroup P] [Module K P]
    (q₀ q₁ : M →ₗ[K] P)
    (hq : ∀ y : M, q₀ (E.α • y) = (-E.v) • q₁ y ∧ q₁ (E.α • y) = q₀ y - E.u • q₁ y)
    (x : HL E) (y : M) :
    mkBilin₀ E q₀ q₁ (E.α • x) y = mkBilin₀ E q₀ q₁ x (E.α • y) := by
  simp only [mkBilin₀, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    TensorProduct.mk_apply, (proj_alpha_smul E x).1, (proj_alpha_smul E x).2,
    (hq y).1, (hq y).2, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
  rw [smul_comm (-E.v) E.u]
  abel
private lemma mkBilin₁_bal {M P : Type}
    [AddCommGroup M] [Module E.L M] [Module K M] [IsScalarTower K E.L M]
    [AddCommGroup P] [Module K P]
    (q₀ q₁ : M →ₗ[K] P)
    (hq : ∀ y : M, q₀ (E.α • y) = (-E.v) • q₁ y ∧ q₁ (E.α • y) = q₀ y - E.u • q₁ y)
    (x : HL E) (y : M) :
    mkBilin₁ E q₀ q₁ (E.α • x) y = mkBilin₁ E q₀ q₁ x (E.α • y) := by
  simp only [mkBilin₁, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    TensorProduct.mk_apply, (proj_alpha_smul E x).1, (proj_alpha_smul E x).2,
    (hq y).1, (hq y).2, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, smul_sub, neg_smul, smul_smul]
  abel
private noncomputable def ret₂₀ :
    (HL E ⊗[E.L] HL E) →ₗ[K] (twistSubalg E ⊗[K] twistSubalg E) :=
  liftBalancedLin E (M := HL E) (N := twistSubalg E ⊗[K] twistSubalg E)
    (mkBilin₀ E (proj₀ E) (proj₁ E))
    (mkBilin₀_bal E (proj₀ E) (proj₁ E) (proj_alpha_smul E))
private noncomputable def ret₂₁ :
    (HL E ⊗[E.L] HL E) →ₗ[K] (twistSubalg E ⊗[K] twistSubalg E) :=
  liftBalancedLin E (M := HL E) (N := twistSubalg E ⊗[K] twistSubalg E)
    (mkBilin₁ E (proj₀ E) (proj₁ E))
    (mkBilin₁_bal E (proj₀ E) (proj₁ E) (proj_alpha_smul E))
private lemma ret₂₀_tmul (x y : HL E) :
    ret₂₀ E (x ⊗ₜ[E.L] y) =
      proj₀ E x ⊗ₜ[K] proj₀ E y + (-E.v) • (proj₁ E x ⊗ₜ[K] proj₁ E y) := rfl
private lemma ret₂₁_tmul (x y : HL E) :
    ret₂₁ E (x ⊗ₜ[E.L] y) =
      proj₀ E x ⊗ₜ[K] proj₁ E y + proj₁ E x ⊗ₜ[K] proj₀ E y +
        (-E.u) • (proj₁ E x ⊗ₜ[K] proj₁ E y) := rfl
private lemma ret₂₀_iota₂ (z : twistSubalg E ⊗[K] twistSubalg E) :
    ret₂₀ E (iota₂ E z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a b => simp [iota₂_tmul, ret₂₀_tmul, proj₀_coe, proj₁_coe]
private lemma ret₂₁_iota₂ (z : twistSubalg E ⊗[K] twistSubalg E) :
    ret₂₁ E (iota₂ E z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a b => simp [iota₂_tmul, ret₂₁_tmul, proj₀_coe, proj₁_coe]
private lemma iota₂_injective : Function.Injective (iota₂ E) :=
  Function.LeftInverse.injective (ret₂₀_iota₂ E)
private lemma ret₂_decomp (w : HL E ⊗[E.L] HL E) :
    iota₂ E (ret₂₀ E w) + E.α • iota₂ E (ret₂₁ E w) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, smul_add]
    calc iota₂ E (ret₂₀ E x) + iota₂ E (ret₂₀ E y) +
          (E.α • iota₂ E (ret₂₁ E x) + E.α • iota₂ E (ret₂₁ E y))
        = (iota₂ E (ret₂₀ E x) + E.α • iota₂ E (ret₂₁ E x)) +
          (iota₂ E (ret₂₀ E y) + E.α • iota₂ E (ret₂₁ E y)) := by abel
      _ = x + y := by rw [hx, hy]
  | tmul x y =>
    let a₀ := proj₀ E x
    let a₁ := proj₁ E x
    let b₀ := proj₀ E y
    let b₁ := proj₁ E y
    set t₀₀ : HL E ⊗[E.L] HL E := (a₀ : HL E) ⊗ₜ[E.L] (b₀ : HL E)
    set t₀₁ : HL E ⊗[E.L] HL E := (a₀ : HL E) ⊗ₜ[E.L] (b₁ : HL E)
    set t₁₀ : HL E ⊗[E.L] HL E := (a₁ : HL E) ⊗ₜ[E.L] (b₀ : HL E)
    set t₁₁ : HL E ⊗[E.L] HL E := (a₁ : HL E) ⊗ₜ[E.L] (b₁ : HL E)
    have hkv : (-E.v) • t₁₁ = -(algebraMap K E.L E.v • t₁₁) := by
      rw [← IsScalarTower.algebraMap_smul E.L (-E.v) t₁₁, map_neg, neg_smul]
    have hku : (-E.u) • t₁₁ = -(algebraMap K E.L E.u • t₁₁) := by
      rw [← IsScalarTower.algebraMap_smul E.L (-E.u) t₁₁, map_neg, neg_smul]
    have hlhs : iota₂ E (ret₂₀ E (x ⊗ₜ[E.L] y)) + E.α • iota₂ E (ret₂₁ E (x ⊗ₜ[E.L] y)) =
        t₀₀ + -(algebraMap K E.L E.v • t₁₁) +
        E.α • (t₀₁ + t₁₀ + -(algebraMap K E.L E.u • t₁₁)) := by
      simp only [ret₂₀_tmul, ret₂₁_tmul, map_add, AlgHom.map_smul_of_tower, iota₂_tmul,
        a₀, a₁, b₀, b₁, t₀₀, t₀₁, t₁₀, t₁₁, hkv, hku]
    have hrhs : x ⊗ₜ[E.L] y =
        t₀₀ + E.α • t₀₁ + E.α • t₁₀ + (E.α ^ 2) • t₁₁ := by
      conv_lhs => rw [← proj_decomp E x, ← proj_decomp E y]
      simp only [a₀, a₁, b₀, b₁, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, ← mul_smul, ← sq,
        t₀₀, t₀₁, t₁₀, t₁₁]
      abel
    have hsq : (E.α ^ 2) • t₁₁ =
        -((E.α * algebraMap K E.L E.u) • t₁₁) - algebraMap K E.L E.v • t₁₁ := by
      have hs := _root_.sub_smul (-(algebraMap K E.L E.u) * E.α) (algebraMap K E.L E.v) t₁₁
      rw [E.α_sq, hs, neg_mul, neg_smul, mul_comm (algebraMap K E.L E.u) E.α]
    rw [hlhs, hrhs, hsq, smul_add, smul_add, smul_neg, ← mul_smul]
    abel
private lemma tp_smul_tmul {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (r : K) (x : M) (y : N) :
    (r • x) ⊗ₜ[K] y = r • (x ⊗ₜ[K] y) :=
  (TensorProduct.smul_tmul' r x y).symm

private lemma tp_neg_smul {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (r : K) (z : M ⊗[K] N) :
    (-r) • z = -(r • z) := by
  refine TensorProduct.induction_on z (by rw [smul_zero, smul_zero, neg_zero]) ?_
    (fun x y hx hy => by rw [smul_add, smul_add, neg_add, hx, hy])
  intro x y
  rw [← tp_smul_tmul, ← tp_smul_tmul, neg_smul, TensorProduct.neg_tmul]

private lemma tp_smul_neg {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (r : K) (z : M ⊗[K] N) :
    r • (-z) = -(r • z) := by
  refine TensorProduct.induction_on z (by rw [neg_zero, smul_zero, neg_zero]) ?_
    (fun x y hx hy => by rw [neg_add, smul_add, smul_add, neg_add, hx, hy])
  intro x y
  rw [← TensorProduct.neg_tmul, ← tp_smul_tmul, ← tp_smul_tmul, smul_neg, TensorProduct.neg_tmul]

private lemma ret₂_alpha (w : HL E ⊗[E.L] HL E) :
    ret₂₀ E (E.α • w) = (-E.v) • ret₂₁ E w ∧
    ret₂₁ E (E.α • w) = ret₂₀ E w - E.u • ret₂₁ E w := by
  constructor
  · induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [smul_add, map_add, hx, hy]
    | tmul x y =>
      change ret₂₀ E ((E.α • x) ⊗ₜ[E.L] y) = (-E.v) • ret₂₁ E (x ⊗ₜ[E.L] y)
      rw [ret₂₀_tmul, ret₂₁_tmul, (proj_alpha_smul E x).1, (proj_alpha_smul E x).2]
      set a₀ := proj₀ E x; set a₁ := proj₁ E x; set b₀ := proj₀ E y; set b₁ := proj₁ E y
      rw [tp_smul_tmul, tp_neg_smul, TensorProduct.sub_tmul, tp_smul_tmul,
        smul_sub, tp_neg_smul, tp_neg_smul,
        smul_add, smul_add, tp_neg_smul, tp_neg_smul, tp_neg_smul, tp_neg_smul, tp_smul_neg]
      abel
  · induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
    | tmul x y =>
      change ret₂₁ E ((E.α • x) ⊗ₜ[E.L] y) =
        ret₂₀ E (x ⊗ₜ[E.L] y) - E.u • ret₂₁ E (x ⊗ₜ[E.L] y)
      rw [ret₂₁_tmul, ret₂₀_tmul, ret₂₁_tmul, (proj_alpha_smul E x).1, (proj_alpha_smul E x).2]
      set a₀ := proj₀ E x; set a₁ := proj₁ E x; set b₀ := proj₀ E y; set b₁ := proj₁ E y
      rw [tp_smul_tmul, tp_neg_smul, TensorProduct.sub_tmul, tp_smul_tmul,
        TensorProduct.sub_tmul, tp_smul_tmul,
        smul_sub, tp_neg_smul, tp_neg_smul,
        smul_add, smul_add, tp_neg_smul, tp_smul_neg]
      abel

private noncomputable def iota₃ :
    (twistSubalg E ⊗[K] (twistSubalg E ⊗[K] twistSubalg E)) →ₗ[K]
      (HL E ⊗[E.L] (HL E ⊗[E.L] HL E)) :=
  TensorProduct.lift
    { toFun := fun a : twistSubalg E =>
        { toFun := fun u : twistSubalg E ⊗[K] twistSubalg E =>
            (a : HL E) ⊗ₜ[E.L] iota₂ E u
          map_add' := fun u₁ u₂ => by simp [map_add, TensorProduct.tmul_add]
          map_smul' := fun r u => by
            simp only [RingHom.id_apply, AlgHom.map_smul_of_tower]
            rw [← IsScalarTower.algebraMap_smul E.L r (iota₂ E u), TensorProduct.tmul_smul,
              ← IsScalarTower.algebraMap_smul E.L r ((a : HL E) ⊗ₜ[E.L] iota₂ E u)] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun u => by simp [TensorProduct.add_tmul]
      map_smul' := fun r a => LinearMap.ext fun u => by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          SetLike.val_smul]
        rw [← IsScalarTower.algebraMap_smul E.L r (a : HL E), TensorProduct.smul_tmul',
          IsScalarTower.algebraMap_smul] }
private lemma iota₃_injective : Function.Injective (iota₃ E) := by
  let B : HL E → (HL E ⊗[E.L] HL E) →
      (twistSubalg E ⊗[K] (twistSubalg E ⊗[K] twistSubalg E)) :=
    fun x w => proj₀ E x ⊗ₜ[K] ret₂₀ E w + (-E.v) • (proj₁ E x ⊗ₜ[K] ret₂₁ E w)
  have hadd1 : ∀ x₁ x₂ w, B (x₁ + x₂) w = B x₁ w + B x₂ w := fun x₁ x₂ w => by
    simp only [B, map_add, TensorProduct.add_tmul, smul_add]; abel
  have hadd2 : ∀ x w₁ w₂, B x (w₁ + w₂) = B x w₁ + B x w₂ := fun x w₁ w₂ => by
    simp only [B, map_add, TensorProduct.tmul_add, smul_add]; abel
  have hbal : ∀ (c : E.L) (x : HL E) (w : HL E ⊗[E.L] HL E), B (c • x) w = B x (c • w) := by
    intro c x w
    have hα : ∀ u t, B (E.α • u) t = B u (E.α • t) := fun u t => by
      dsimp only [B]
      rw [(proj_alpha_smul E u).1, (proj_alpha_smul E u).2, (ret₂_alpha E t).1, (ret₂_alpha E t).2]
      set a₀ := proj₀ E u; set a₁ := proj₁ E u; set r₀ := ret₂₀ E t; set r₁ := ret₂₁ E t
      have h1 : (-E.v • a₁) ⊗ₜ[K] r₀ = -(E.v • (a₁ ⊗ₜ[K] r₀)) := by
        rw [neg_smul, TensorProduct.neg_tmul, TensorProduct.smul_tmul']
      let hneg : ∀ (c : K) (p : twistSubalg E) (q : twistSubalg E ⊗[K] twistSubalg E),
          (-c) • (p ⊗ₜ[K] q) = -(c • (p ⊗ₜ[K] q)) := fun c p q =>
        tp_neg_smul (M := twistSubalg E) (N := twistSubalg E ⊗[K] twistSubalg E) c (p ⊗ₜ[K] q)
      have h2 : (-E.v) • ((a₀ - E.u • a₁) ⊗ₜ[K] r₁) =
          -(E.v • (a₀ ⊗ₜ[K] r₁)) - -(E.v • (E.u • (a₁ ⊗ₜ[K] r₁))) := by
        rw [TensorProduct.sub_tmul, smul_sub, hneg, hneg, tp_smul_tmul (M := twistSubalg E) (N := twistSubalg E ⊗[K] twistSubalg E)]
      have h3 : a₀ ⊗ₜ[K] ((-E.v) • r₁) = -(E.v • (a₀ ⊗ₜ[K] r₁)) := by
        rw [TensorProduct.tmul_smul, hneg]
      have h4 : (-E.v) • (a₁ ⊗ₜ[K] (r₀ - E.u • r₁)) =
          -(E.v • (a₁ ⊗ₜ[K] r₀)) - -(E.v • (E.u • (a₁ ⊗ₜ[K] r₁))) := by
        have hts : a₁ ⊗ₜ[K] (r₀ - E.u • r₁) = a₁ ⊗ₜ[K] r₀ - a₁ ⊗ₜ[K] (E.u • r₁) :=
          TensorProduct.tmul_sub a₁ r₀ (E.u • r₁)
        rw [hts, smul_sub, hneg, TensorProduct.tmul_smul,
          tp_neg_smul (M := twistSubalg E) (N := twistSubalg E ⊗[K] twistSubalg E)]
      rw [h1, h2, h3, h4]; abel
    have hk1 : ∀ (r : K) (u : HL E) t, B (algebraMap K E.L r • u) t = r • B u t := fun r u t => by
      simp only [B, IsScalarTower.algebraMap_smul, map_smul, TensorProduct.smul_tmul',
        smul_add, smul_comm r (-E.v)]
    have hk2 : ∀ (r : K) u (t : HL E ⊗[E.L] HL E), B u (algebraMap K E.L r • t) = r • B u t := by
      intro r u t
      have h0 : ret₂₀ E (algebraMap K E.L r • t) = r • ret₂₀ E t := by
        rw [IsScalarTower.algebraMap_smul, map_smul]
      have h1 : ret₂₁ E (algebraMap K E.L r • t) = r • ret₂₁ E t := by
        rw [IsScalarTower.algebraMap_smul, map_smul]
      simp only [B, h0, h1, TensorProduct.tmul_smul, smul_add, smul_comm r (-E.v)]
    rw [E.decomp c, add_smul, add_smul, hadd1, hadd2, mul_smul, mul_smul, hk1, hk1, hk2, hk2, hα]
  let Badd : HL E →+ (HL E ⊗[E.L] HL E) →+
      (twistSubalg E ⊗[K] (twistSubalg E ⊗[K] twistSubalg E)) :=
    { toFun := fun x =>
        { toFun := B x
          map_zero' := by simp [B]
          map_add' := hadd2 x }
      map_zero' := AddMonoidHom.ext fun w => by simp [B]
      map_add' := fun x₁ x₂ => AddMonoidHom.ext fun w => hadd1 x₁ x₂ w }
  let ret₃ : (HL E ⊗[E.L] (HL E ⊗[E.L] HL E)) →+
      (twistSubalg E ⊗[K] (twistSubalg E ⊗[K] twistSubalg E)) :=
    TensorProduct.liftAddHom Badd (fun c x w => hbal c x w)
  refine Function.LeftInverse.injective (g := ret₃) fun z => ?_
  refine TensorProduct.induction_on z (by rw [map_zero, map_zero]) ?_
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])
  intro a u
  have hi : iota₃ E (a ⊗ₜ[K] u) = (a : HL E) ⊗ₜ[E.L] iota₂ E u := rfl
  have hr : ret₃ ((a : HL E) ⊗ₜ[E.L] iota₂ E u) = B (a : HL E) (iota₂ E u) := rfl
  rw [hi, hr]
  simp [B, proj₀_coe, proj₁_coe, ret₂₀_iota₂, ret₂₁_iota₂]
/-- The `σ`-semilinear involution `τ ⊗ τ` on `H_L ⊗_L H_L`. -/
private noncomputable def tau₂ : (HL E ⊗[E.L] HL E) →+ (HL E ⊗[E.L] HL E) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk'
      (fun x : HL E => AddMonoidHom.mk' (fun y : HL E => tau E x ⊗ₜ[E.L] tau E y)
        (fun y₁ y₂ => by simp [map_add, TensorProduct.tmul_add]))
      (fun x₁ x₂ => AddMonoidHom.ext fun y => by simp [map_add, TensorProduct.add_tmul]))
    (fun c x y => by
      change tau E (c • x) ⊗ₜ[E.L] tau E y = tau E x ⊗ₜ[E.L] tau E (c • y)
      rw [tau_smul, tau_smul, TensorProduct.smul_tmul])
private lemma tau₂_smul (c : E.L) (w : HL E ⊗[E.L] HL E) :
    tau₂ E (c • w) = E.σ c • tau₂ E w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [smul_add, map_add, hx, hy]
  | tmul x y =>
    change tau E (c • x) ⊗ₜ[E.L] tau E y = E.σ c • (tau E x ⊗ₜ[E.L] tau E y)
    rw [tau_smul, TensorProduct.smul_tmul']
private lemma tau₂_iota₂ (z : twistSubalg E ⊗[K] twistSubalg E) :
    tau₂ E (iota₂ E z) = iota₂ E z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a b =>
    rw [iota₂_tmul]
    change tau E a.1 ⊗ₜ[E.L] tau E b.1 = a.1 ⊗ₜ[E.L] b.1
    rw [a.2, b.2]
private lemma iota₂_ret₂₀_of_fixed {w : HL E ⊗[E.L] HL E} (hw : tau₂ E w = w) :
    iota₂ E (ret₂₀ E w) = w := by
  have hd := ret₂_decomp E w
  have hτ : iota₂ E (ret₂₀ E w) + E.σ E.α • iota₂ E (ret₂₁ E w) = w := by
    have := congrArg (tau₂ E) hd
    rwa [map_add, tau₂_iota₂, tau₂_smul, tau₂_iota₂, hw] at this
  have hsub : delta E • iota₂ E (ret₂₁ E w) = 0 := by
    have hs := _root_.sub_smul (E.σ E.α) E.α (iota₂ E (ret₂₁ E w))
    change (E.σ E.α - E.α) • iota₂ E (ret₂₁ E w) = 0
    rw [hs]
    have := sub_eq_zero.mpr (hτ.trans hd.symm)
    convert this using 1; abel
  have h1 : iota₂ E (ret₂₁ E w) = 0 := by
    simpa [delta_ne_zero E] using congrArg ((delta E)⁻¹ • ·) hsub
  simpa [h1] using hd
private lemma tau₂_comul (f : HL E) :
    tau₂ E (Coalgebra.comul (R := E.L) f) = Coalgebra.comul (R := E.L) (tau E f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g c =>
    rw [comul_single_eq, tau_single, comul_single_eq]
    change tau E (MonoidAlgebra.single g c) ⊗ₜ[E.L] tau E (MonoidAlgebra.single g 1) = _
    rw [tau_single, tau_single, map_one]
private noncomputable def twistComul :
    twistSubalg E →ₗ[K] (twistSubalg E ⊗[K] twistSubalg E) :=
  (ret₂₀ E).comp
    ((Coalgebra.comul (R := E.L) (A := HL E)).restrictScalars K |>.comp
      (twistSubalg E).val.toLinearMap)
private lemma iota₂_twistComul (a : twistSubalg E) :
    iota₂ E (twistComul E a) = Coalgebra.comul (R := E.L) (a : HL E) :=
  iota₂_ret₂₀_of_fixed E (by change tau₂ E (Coalgebra.comul a.1) = Coalgebra.comul a.1; rw [tau₂_comul, a.2])
private noncomputable def twistCounit : twistSubalg E →ₗ[K] K :=
  E.c₀.comp
    ((Coalgebra.counit (R := E.L) (A := HL E)).restrictScalars K |>.comp
      (twistSubalg E).val.toLinearMap)
private lemma algebraMap_twistCounit (a : twistSubalg E) :
    algebraMap K E.L (twistCounit E a) = Coalgebra.counit (R := E.L) (a : HL E) := by
  refine (sigma_fixed_eq E _ ?_).symm
  have hε : ∀ f : HL E,
      E.σ (Coalgebra.counit (R := E.L) f) = Coalgebra.counit (R := E.L) (tau E f) := by
    intro f
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single g c => simp [tau_single]
  change E.σ (Coalgebra.counit a.1) = Coalgebra.counit a.1
  rw [hε, a.2]
private lemma tau_antipode (f : HL E) :
    tau E (HopfAlgebra.antipode E.L f) = HopfAlgebra.antipode E.L (tau E f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g c => simp [tau_single, MonoidAlgebra.antipode_single, map_inv]
private noncomputable def twistAntipode : twistSubalg E →ₗ[K] twistSubalg E where
  toFun a := ⟨HopfAlgebra.antipode E.L (a : HL E), by
    change tau E _ = _; rw [tau_antipode, a.2]⟩
  map_add' a b := by apply Subtype.ext; simp
  map_smul' r a := by apply Subtype.ext; simp
private lemma twist_lTensor_antipode_mul (z : twistSubalg E ⊗[K] twistSubalg E) :
    ((LinearMap.mul' K (twistSubalg E)
      (LinearMap.lTensor (twistSubalg E) (twistAntipode E) z)) : HL E) =
      LinearMap.mul' E.L (HL E)
        (LinearMap.lTensor (HL E) (HopfAlgebra.antipode E.L) (iota₂ E z)) := by
  let lhs : twistSubalg E ⊗[K] twistSubalg E →+ HL E :=
    (twistSubalg E).subtype.toAddMonoidHom.comp
      (((LinearMap.mul' K (twistSubalg E)).comp
        (LinearMap.lTensor (twistSubalg E) (twistAntipode E))).toAddMonoidHom)
  let rhs : twistSubalg E ⊗[K] twistSubalg E →+ HL E :=
    (((LinearMap.mul' E.L (HL E)).comp
      (LinearMap.lTensor (HL E) (HopfAlgebra.antipode E.L))).toAddMonoidHom).comp
      (iota₂ E).toAddMonoidHom
  change lhs z = rhs z
  refine TensorProduct.induction_on z (by rw [map_zero, map_zero]) ?_
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])
  intro p q
  change ((p * twistAntipode E q : twistSubalg E) : HL E) =
    LinearMap.mul' E.L (HL E)
      (LinearMap.lTensor (HL E) (HopfAlgebra.antipode E.L) (iota₂ E (p ⊗ₜ[K] q)))
  rw [iota₂_tmul]; rfl

private lemma twist_mul_antipode_lTensor_comul :
    (LinearMap.mul' K (twistSubalg E)).comp
      ((LinearMap.lTensor (twistSubalg E) (twistAntipode E)).comp (twistComul E)) =
      (Algebra.linearMap K (twistSubalg E)).comp (twistCounit E) := by
  apply LinearMap.ext; intro a; apply Subtype.ext
  simp only [LinearMap.comp_apply]
  rw [twist_lTensor_antipode_mul E (twistComul E a), iota₂_twistComul]
  have hL := LinearMap.congr_fun
    (HopfAlgebra.mul_antipode_lTensor_comul (R := E.L) (A := HL E)) (a : HL E)
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hL ⊢
  rw [hL, ← algebraMap_twistCounit]
  exact (IsScalarTower.algebraMap_apply K E.L (HL E) _).symm

private lemma twist_rTensor_antipode_mul (z : twistSubalg E ⊗[K] twistSubalg E) :
    ((LinearMap.mul' K (twistSubalg E)
      (LinearMap.rTensor (twistSubalg E) (twistAntipode E) z)) : HL E) =
      LinearMap.mul' E.L (HL E)
        (LinearMap.rTensor (HL E) (HopfAlgebra.antipode E.L) (iota₂ E z)) := by
  let lhs : twistSubalg E ⊗[K] twistSubalg E →+ HL E :=
    (twistSubalg E).subtype.toAddMonoidHom.comp
      (((LinearMap.mul' K (twistSubalg E)).comp
        (LinearMap.rTensor (twistSubalg E) (twistAntipode E))).toAddMonoidHom)
  let rhs : twistSubalg E ⊗[K] twistSubalg E →+ HL E :=
    (((LinearMap.mul' E.L (HL E)).comp
      (LinearMap.rTensor (HL E) (HopfAlgebra.antipode E.L))).toAddMonoidHom).comp
      (iota₂ E).toAddMonoidHom
  change lhs z = rhs z
  refine TensorProduct.induction_on z (by rw [map_zero, map_zero]) ?_
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])
  intro p q
  change ((twistAntipode E p * q : twistSubalg E) : HL E) =
    LinearMap.mul' E.L (HL E)
      (LinearMap.rTensor (HL E) (HopfAlgebra.antipode E.L) (iota₂ E (p ⊗ₜ[K] q)))
  rw [iota₂_tmul]; rfl

private lemma twist_mul_antipode_rTensor_comul :
    (LinearMap.mul' K (twistSubalg E)).comp
      ((LinearMap.rTensor (twistSubalg E) (twistAntipode E)).comp (twistComul E)) =
      (Algebra.linearMap K (twistSubalg E)).comp (twistCounit E) := by
  apply LinearMap.ext; intro a; apply Subtype.ext
  simp only [LinearMap.comp_apply]
  rw [twist_rTensor_antipode_mul E (twistComul E a), iota₂_twistComul]
  have hL := LinearMap.congr_fun
    (HopfAlgebra.mul_antipode_rTensor_comul (R := E.L) (A := HL E)) (a : HL E)
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hL ⊢
  rw [hL, ← algebraMap_twistCounit]
  exact (IsScalarTower.algebraMap_apply K E.L (HL E) _).symm

private noncomputable instance instHopfAlgebraTwist : HopfAlgebra K (twistSubalg E) where
  comul := twistComul E
  counit := twistCounit E
  coassoc := by
    ext a
    apply iota₃_injective E
    have hl : ∀ z : twistSubalg E ⊗[K] twistSubalg E,
        iota₃ E (LinearMap.lTensor (twistSubalg E) (twistComul E) z) =
          LinearMap.lTensor (HL E) (Coalgebra.comul (R := E.L)) (iota₂ E z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp [iota₃]
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul p q => simp [iota₃, iota₂_twistComul, iota₂_tmul]
    have hr : ∀ z : twistSubalg E ⊗[K] twistSubalg E,
        iota₃ E (TensorProduct.assoc K (twistSubalg E) (twistSubalg E) (twistSubalg E)
          (LinearMap.rTensor (twistSubalg E) (twistComul E) z)) =
          TensorProduct.assoc E.L (HL E) (HL E) (HL E)
            (LinearMap.rTensor (HL E) (Coalgebra.comul (R := E.L)) (iota₂ E z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero, map_zero (iota₂ E)]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
      | tmul p q =>
        have hsub : ∀ u : twistSubalg E ⊗[K] twistSubalg E,
            iota₃ E (TensorProduct.assoc K _ _ _ (u ⊗ₜ[K] q)) =
              TensorProduct.assoc E.L _ _ _ (iota₂ E u ⊗ₜ[E.L] (q : HL E)) := by
          intro u
          induction u using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero, LinearEquiv.map_zero, map_zero (iota₂ E)]
          | add x y hx hy => simp only [TensorProduct.add_tmul, LinearMap.map_add, LinearEquiv.map_add, map_add (iota₂ E), hx, hy]
          | tmul r s =>
            rw [TensorProduct.assoc_tmul, iota₂_tmul, TensorProduct.assoc_tmul]
            change (r : HL E) ⊗ₜ[E.L] iota₂ E (s ⊗ₜ[K] q) = _
            rw [iota₂_tmul]
        simp only [LinearMap.rTensor_tmul, hsub, iota₂_twistComul, iota₂_tmul]
    change iota₃ E (TensorProduct.assoc K _ _ _ (LinearMap.rTensor _ (twistComul E) (twistComul E a))) =
      iota₃ E (LinearMap.lTensor _ (twistComul E) (twistComul E a))
    rw [hl, hr, iota₂_twistComul]
    exact LinearMap.congr_fun (Coalgebra.coassoc (R := E.L) (A := HL E)) (a : HL E)
  rTensor_counit_comp_comul := by
    apply LinearMap.ext; intro a
    apply (TensorProduct.lid K (twistSubalg E)).injective
    apply Subtype.ext
    have h : ∀ z : twistSubalg E ⊗[K] twistSubalg E,
        ((TensorProduct.lid K (twistSubalg E)
          (LinearMap.rTensor (twistSubalg E) (twistCounit E) z)) : HL E) =
          TensorProduct.lid E.L (HL E)
            (LinearMap.rTensor (HL E) (Coalgebra.counit (R := E.L)) (iota₂ E z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul p q =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, SetLike.val_smul,
          iota₂_tmul, ← algebraMap_twistCounit, IsScalarTower.algebraMap_smul]
    rw [LinearMap.comp_apply, h, iota₂_twistComul]
    have hL := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := E.L) (A := HL E)) a.1
    change LinearMap.rTensor (HL E) Coalgebra.counit (Coalgebra.comul a.1) = (1 : E.L) ⊗ₜ[E.L] a.1 at hL
    rw [hL, TensorProduct.lid_tmul, one_smul, TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext; intro a
    apply (TensorProduct.rid K (twistSubalg E)).injective
    apply Subtype.ext
    have h : ∀ z : twistSubalg E ⊗[K] twistSubalg E,
        ((TensorProduct.rid K (twistSubalg E)
          (LinearMap.lTensor (twistSubalg E) (twistCounit E) z)) : HL E) =
          TensorProduct.rid E.L (HL E)
            (LinearMap.lTensor (HL E) (Coalgebra.counit (R := E.L)) (iota₂ E z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul p q =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, SetLike.val_smul,
          iota₂_tmul, ← algebraMap_twistCounit, IsScalarTower.algebraMap_smul]
    rw [LinearMap.comp_apply, h, iota₂_twistComul]
    have hL := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := E.L) (A := HL E)) a.1
    change LinearMap.lTensor (HL E) Coalgebra.counit (Coalgebra.comul a.1) = a.1 ⊗ₜ[E.L] (1 : E.L) at hL
    rw [hL, TensorProduct.rid_tmul, one_smul, LinearMap.flip_apply, TensorProduct.mk_apply,
      TensorProduct.rid_tmul, one_smul]
  counit_one := by
    apply (algebraMap K E.L).injective
    rw [algebraMap_twistCounit, Subalgebra.coe_one, Bialgebra.counit_one, map_one]
  mul_compr₂_counit := by
    ext a b
    apply (algebraMap K E.L).injective
    simp [algebraMap_twistCounit, Bialgebra.counit_mul, map_mul]
  comul_one := by
    apply iota₂_injective E
    rw [iota₂_twistComul, Subalgebra.coe_one, Bialgebra.comul_one, map_one]
  mul_compr₂_comul := by
    ext a b
    apply iota₂_injective E
    simp [iota₂_twistComul, Bialgebra.comul_mul, map_mul]
  antipode := twistAntipode E
  mul_antipode_rTensor_comul := twist_mul_antipode_rTensor_comul E
  mul_antipode_lTensor_comul := twist_mul_antipode_lTensor_comul E

private instance instFiniteTypeTwist : Algebra.FiniteType K (twistSubalg E) := by
  classical
  let gens : Finset Γ := {e₁, e₁⁻¹, e₂, e₂⁻¹}
  let s : Finset (twistSubalg E) :=
    gens.image (fun g => proj₀ E (MonoidAlgebra.single g 1)) ∪
    gens.image (fun g => proj₁ E (MonoidAlgebra.single g 1))
  refine ⟨⟨s, ?_⟩⟩
  let R₀ := Algebra.adjoin K (s : Set (twistSubalg E))
  let M : Set (HL E) := {f | proj₀ E f ∈ R₀ ∧ proj₁ E f ∈ R₀}
  have hmul : ∀ {x y : HL E}, x ∈ M → y ∈ M → x * y ∈ M := by
    rintro x y ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
    have hxy : x * y =
        (proj₀ E x * proj₀ E y + (-E.v) • (proj₁ E x * proj₁ E y) : twistSubalg E).1 +
        E.α • (proj₀ E x * proj₁ E y + proj₁ E x * proj₀ E y +
          (-E.u) • (proj₁ E x * proj₁ E y) : twistSubalg E).1 := by
      have hmul_eq : ∀ a₀ a₁ b₀ b₁ : twistSubalg E,
          ((a₀ : HL E) + E.α • (a₁ : HL E)) * ((b₀ : HL E) + E.α • (b₁ : HL E)) =
            ((a₀ * b₀ + (-E.v) • (a₁ * b₁) : twistSubalg E) : HL E) +
              E.α • ((a₀ * b₁ + a₁ * b₀ + (-E.u) • (a₁ * b₁) : twistSubalg E) : HL E) := by
        intro a₀ a₁ b₀ b₁
        simp only [Algebra.smul_def E.α]
        change (a₀.1 + algebraMap E.L (HL E) E.α * a₁.1) *
            (b₀.1 + algebraMap E.L (HL E) E.α * b₁.1) =
          (a₀.1 * b₀.1 + (-E.v) • (a₁.1 * b₁.1)) +
            algebraMap E.L (HL E) E.α * (a₀.1 * b₁.1 + a₁.1 * b₀.1 + (-E.u) • (a₁.1 * b₁.1))
        rw [← IsScalarTower.algebraMap_smul E.L (-E.v), ← IsScalarTower.algebraMap_smul E.L (-E.u),
          Algebra.smul_def, Algebra.smul_def, map_neg, map_neg, map_neg, map_neg]
        have hsq : algebraMap E.L (HL E) E.α ^ 2 =
            -(algebraMap E.L (HL E) (algebraMap K E.L E.u)) * algebraMap E.L (HL E) E.α -
              algebraMap E.L (HL E) (algebraMap K E.L E.v) := by
          rw [← map_pow, E.α_sq, map_sub, map_mul, map_neg]
        linear_combination a₁.1 * b₁.1 * hsq
      conv_lhs => rw [← proj_decomp E x, ← proj_decomp E y]
      exact hmul_eq _ _ _ _
    obtain ⟨h0, h1⟩ := proj_eq_iff E hxy
    refine ⟨h0.symm ▸ R₀.add_mem (R₀.mul_mem hx0 hy0) (R₀.smul_mem (R₀.mul_mem hx1 hy1) _),
      h1.symm ▸ R₀.add_mem (R₀.add_mem (R₀.mul_mem hx0 hy1) (R₀.mul_mem hx1 hy0))
        (R₀.smul_mem (R₀.mul_mem hx1 hy1) _)⟩
  let S_L : Subalgebra E.L (HL E) := {
    carrier := M
    mul_mem' := hmul
    one_mem' := ⟨by rw [show (1 : HL E) = ((1 : twistSubalg E) : HL E) from rfl, proj₀_coe]; exact R₀.one_mem,
      by rw [show (1 : HL E) = ((1 : twistSubalg E) : HL E) from rfl, proj₁_coe]; exact R₀.zero_mem⟩
    add_mem' := fun {x y} hx hy =>
      ⟨by rw [map_add]; exact R₀.add_mem hx.1 hy.1, by rw [map_add]; exact R₀.add_mem hx.2 hy.2⟩
    zero_mem' := ⟨by rw [map_zero]; exact R₀.zero_mem, by rw [map_zero]; exact R₀.zero_mem⟩
    algebraMap_mem' := fun c => by
      rw [E.decomp c, Algebra.algebraMap_eq_smul_one]
      have h1 : (algebraMap K E.L (E.c₀ c) + algebraMap K E.L (E.c₁ c) * E.α) • (1 : HL E) =
          (E.c₀ c • (1 : twistSubalg E) : twistSubalg E).1 +
          E.α • (E.c₁ c • (1 : twistSubalg E) : twistSubalg E).1 := by
        simp [add_smul, mul_comm (algebraMap K E.L (E.c₁ c)) E.α, mul_smul]
      obtain ⟨h0, h1'⟩ := proj_eq_iff E h1
      exact ⟨h0.symm ▸ R₀.smul_mem R₀.one_mem _, h1'.symm ▸ R₀.smul_mem R₀.one_mem _⟩ }
  have hgen : ∀ g ∈ gens, MonoidAlgebra.single g (1 : E.L) ∈ S_L := fun g hg =>
    ⟨Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hg))),
     Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hg)))⟩
  have htop : S_L = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hadj : Algebra.adjoin E.L ({MonoidAlgebra.single e₁ 1, MonoidAlgebra.single e₁⁻¹ 1,
        MonoidAlgebra.single e₂ 1, MonoidAlgebra.single e₂⁻¹ 1} : Set (HL E)) ≤ S_L := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl | rfl | rfl) <;> exact hgen _ (by simp [gens])
    induction f using MonoidAlgebra.induction_on with
    | of g => exact hadj (single_mem_adjoin_gens E.L g)
    | add x y hx hy => exact S_L.add_mem (hx trivial) (hy trivial)
    | smul c x hx => exact S_L.smul_mem (hx trivial) c
  rw [eq_top_iff]
  intro a _
  have ha : (a : HL E) ∈ S_L := by rw [htop]; trivial
  simpa [proj₀_coe] using ha.1
/-- The Weil-restricted rank-2 torus `G' = Res_{L/K}(𝔾_{m, L})`. -/
private noncomputable abbrev twistTorus : AffineGroupScheme K where
  Coord := twistSubalg E
private lemma twistComul_single_proj (g : Γ) :
    let a₀ := proj₀ E (MonoidAlgebra.single g 1)
    let a₁ := proj₁ E (MonoidAlgebra.single g 1)
    twistComul E a₀ = a₀ ⊗ₜ[K] a₀ + (-E.v) • (a₁ ⊗ₜ[K] a₁) ∧
    twistComul E a₁ = a₀ ⊗ₜ[K] a₁ + a₁ ⊗ₜ[K] a₀ + (-E.u) • (a₁ ⊗ₜ[K] a₁) := by
  intro a₀ a₁
  let s1 : HL E := MonoidAlgebra.single g (1 : E.L)
  have hlhs : Coalgebra.comul (R := E.L) s1 =
      iota₂ E (twistComul E a₀) + E.α • iota₂ E (twistComul E a₁) := by
    have h1 := congrArg (Coalgebra.comul (R := E.L)) (proj_decomp E s1).symm
    rw [map_add, LinearMap.map_smul, ← iota₂_twistComul, ← iota₂_twistComul] at h1
    exact h1
  have hrhs : Coalgebra.comul (R := E.L) s1 =
      iota₂ E (ret₂₀ E (s1 ⊗ₜ[E.L] s1)) + E.α • iota₂ E (ret₂₁ E (s1 ⊗ₜ[E.L] s1)) := by
    rw [comul_single_eq g (1 : E.L)]
    exact (ret₂_decomp E (s1 ⊗ₜ[E.L] s1)).symm
  have heq := hlhs.symm.trans hrhs
  have h1 := congrArg (ret₂₁ E) heq
  simp only [map_add, (ret₂_alpha E _).2, ret₂₁_iota₂, ret₂₀_iota₂,
    zero_add, smul_zero] at h1
  have h1' : twistComul E a₁ = ret₂₁ E (s1 ⊗ₜ[E.L] s1) := sub_left_inj.mp h1
  have h0 := congrArg (ret₂₀ E) heq
  simp only [map_add, (ret₂_alpha E _).1, ret₂₀_iota₂, ret₂₁_iota₂, smul_zero, add_zero] at h0
  exact ⟨h0.trans (ret₂₀_tmul E s1 s1), h1'.trans (ret₂₁_tmul E s1 s1)⟩

private noncomputable def evalTwistTensor {R : Type} [CommRing R]
    [Algebra (AlgebraicClosure K) R]
    (h₁ h₂ : BaseCoord (twistTorus E) →ₐ[AlgebraicClosure K] R) :
    (twistSubalg E ⊗[K] twistSubalg E) →+ R :=
  let Kbar := AlgebraicClosure K
  TensorProduct.liftAddHom
    (AddMonoidHom.mk'
      (fun p => AddMonoidHom.mk' (fun q => h₁ (1 ⊗ₜ[K] p) * h₂ (1 ⊗ₜ[K] q))
        (fun q₁ q₂ => by rw [TensorProduct.tmul_add, map_add, mul_add]))
      (fun p₁ p₂ => AddMonoidHom.ext fun q => by
        change h₁ (1 ⊗ₜ[K] (p₁ + p₂)) * h₂ (1 ⊗ₜ[K] q) =
          h₁ (1 ⊗ₜ[K] p₁) * h₂ (1 ⊗ₜ[K] q) + h₁ (1 ⊗ₜ[K] p₂) * h₂ (1 ⊗ₜ[K] q)
        rw [TensorProduct.tmul_add, map_add, add_mul]))
    (fun r p q => by
      have hl : ∀ (h : BaseCoord (twistTorus E) →ₐ[Kbar] R) (b : twistSubalg E),
          h (1 ⊗ₜ[K] (r • b)) = algebraMap Kbar R (algebraMap K Kbar r) * h (1 ⊗ₜ[K] b) := by
        intro h b
        have hs : (1 : Kbar) ⊗ₜ[K] (r • b) = algebraMap K Kbar r • ((1 : Kbar) ⊗ₜ[K] b) := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hs, AlgHom.map_smul_of_tower, Algebra.smul_def]
      change h₁ (1 ⊗ₜ[K] (r • p)) * h₂ (1 ⊗ₜ[K] q) = h₁ (1 ⊗ₜ[K] p) * h₂ (1 ⊗ₜ[K] (r • q))
      rw [hl h₁ p, hl h₂ q]; ring)

private lemma pointMul_twist_eval {R : Type} [CommRing R] [Algebra (AlgebraicClosure K) R]
    (h₁ h₂ : BaseCoord (twistTorus E) →ₐ[AlgebraicClosure K] R)
    (c : AlgebraicClosure K) (a : twistSubalg E) :
    pointMul (twistTorus E) R h₁ h₂ (c ⊗ₜ[K] a) =
      algebraMap (AlgebraicClosure K) R c * evalTwistTensor E h₁ h₂ (twistComul E a) := by
  let Kbar := AlgebraicClosure K
  let _ : Algebra K R := ((algebraMap Kbar R).comp (algebraMap K Kbar)).toAlgebra
  have : IsScalarTower K Kbar R := IsScalarTower.of_algebraMap_eq' rfl
  let L : (twistSubalg E ⊗[K] twistSubalg E) →ₐ[K] R :=
    Algebra.TensorProduct.lift (restrictCoord h₁) (restrictCoord h₂) (fun _ _ => mul_comm _ _)
  have h1 : pointMul (twistTorus E) R h₁ h₂ (c ⊗ₜ[K] a) =
      algebraMap Kbar R c * L (twistComul E a) := rfl
  have h2 : ∀ u : twistSubalg E ⊗[K] twistSubalg E, L u = evalTwistTensor E h₁ h₂ u := fun u => by
    refine TensorProduct.induction_on u (by rw [map_zero, map_zero]) ?_
      (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    intro p q; exact Algebra.TensorProduct.lift_tmul _ _ _ p q
  rw [h1, h2]

private lemma evalTwistTensor_smul_tmul {R : Type} [CommRing R]
    [Algebra (AlgebraicClosure K) R]
    (h₁ h₂ : BaseCoord (twistTorus E) →ₐ[AlgebraicClosure K] R)
    (r : K) (p q : twistSubalg E) :
    evalTwistTensor E h₁ h₂ (r • (p ⊗ₜ[K] q)) =
      algebraMap (AlgebraicClosure K) R (algebraMap K (AlgebraicClosure K) r) *
        (h₁ (1 ⊗ₜ[K] p) * h₂ (1 ⊗ₜ[K] q)) := by
  let Kbar := AlgebraicClosure K
  rw [← tp_smul_tmul]
  change h₁ (1 ⊗ₜ[K] (r • p)) * h₂ (1 ⊗ₜ[K] q) = _
  have hs : (1 : Kbar) ⊗ₜ[K] (r • p) = algebraMap K Kbar r • ((1 : Kbar) ⊗ₜ[K] p) := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, AlgHom.map_smul_of_tower, Algebra.smul_def, mul_assoc]

private lemma pointMul_twist_single {R : Type} [CommRing R]
    [Algebra (AlgebraicClosure K) R]
    (j : E.L →ₐ[K] AlgebraicClosure K)
    (h₁ h₂ : BaseCoord (twistTorus E) →ₐ[AlgebraicClosure K] R) (g : Γ) :
    let a₀ := proj₀ E (MonoidAlgebra.single g 1)
    let a₁ := proj₁ E (MonoidAlgebra.single g 1)
    let w : BaseCoord (twistTorus E) := (1 : AlgebraicClosure K) ⊗ₜ[K] a₀ + j E.α ⊗ₜ[K] a₁
    pointMul (twistTorus E) R h₁ h₂ w = h₁ w * h₂ w := by
  intro a₀ a₁ w
  let Kbar := AlgebraicClosure K
  obtain ⟨hc0, hc1⟩ := twistComul_single_proj E g
  have hh : ∀ (h : BaseCoord (twistTorus E) →ₐ[Kbar] R) (a : twistSubalg E),
      h (j E.α ⊗ₜ[K] a) = algebraMap Kbar R (j E.α) * h (1 ⊗ₜ[K] a) := fun h a => by
    have hs : j E.α ⊗ₜ[K] a = j E.α • ((1 : Kbar) ⊗ₜ[K] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hs, AlgHom.map_smul_of_tower, Algebra.smul_def]
  have hjR : algebraMap Kbar R (j E.α) ^ 2 =
      -(algebraMap Kbar R (algebraMap K Kbar E.u)) * algebraMap Kbar R (j E.α) -
        algebraMap Kbar R (algebraMap K Kbar E.v) := by
    have h1 : j E.α ^ 2 = -(algebraMap K Kbar E.u) * j E.α - algebraMap K Kbar E.v := by
      rw [← map_pow, E.α_sq, map_sub, map_mul, map_neg, AlgHom.commutes, AlgHom.commutes]
    rw [← map_pow, h1, map_sub, map_mul, map_neg]
  dsimp only [w]
  rw [map_add, pointMul_twist_eval E h₁ h₂, pointMul_twist_eval E h₁ h₂,
    map_one, one_mul, hc0, hc1, map_add, map_add, map_add,
    evalTwistTensor_smul_tmul E h₁ h₂, evalTwistTensor_smul_tmul E h₁ h₂,
    map_neg, map_neg, map_neg, map_neg, map_add h₁, map_add h₂, hh h₁, hh h₂]
  change h₁ (1 ⊗ₜ[K] a₀) * h₂ (1 ⊗ₜ[K] a₀) +
      -(algebraMap Kbar R (algebraMap K Kbar E.v)) * (h₁ (1 ⊗ₜ[K] a₁) * h₂ (1 ⊗ₜ[K] a₁)) +
      algebraMap Kbar R (j E.α) *
        (h₁ (1 ⊗ₜ[K] a₀) * h₂ (1 ⊗ₜ[K] a₁) + h₁ (1 ⊗ₜ[K] a₁) * h₂ (1 ⊗ₜ[K] a₀) +
          -(algebraMap Kbar R (algebraMap K Kbar E.u)) * (h₁ (1 ⊗ₜ[K] a₁) * h₂ (1 ⊗ₜ[K] a₁))) = _
  linear_combination -h₁ (1 ⊗ₜ[K] a₁) * h₂ (1 ⊗ₜ[K] a₁) * hjR

private lemma twistTorus_isReductive : IsReductive (twistTorus E) := by
  let Kbar := AlgebraicClosure K
  have : Module.Finite K E.L := by
    refine Module.Finite.of_surjective
      (f := ({ toFun := fun p : K × K => algebraMap K E.L p.1 + algebraMap K E.L p.2 * E.α
               map_add' := fun p q => by simp [map_add]; ring
               map_smul' := fun r p => by simp [Algebra.smul_def, map_mul]; ring } : K × K →ₗ[K] E.L)) ?_
    exact fun z => ⟨(E.c₀ z, E.c₁ z), (E.decomp z).symm⟩
  have : Algebra.IsAlgebraic K E.L := Algebra.IsAlgebraic.of_finite K E.L
  let j : E.L →ₐ[K] Kbar := IsAlgClosed.lift
  let jH : HL E →ₐ[K] MonoidAlgebra Kbar Γ :=
    mapCoeffAlgHom j
  have hjH_smul : ∀ (c : E.L) (f : HL E), jH (c • f) = j c • jH f := by
    intro c f
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [smul_add, map_add, hx, hy]
    | single g r =>
      simp [jH, mapCoeffAlgHom_single, map_mul]
  let toM : BaseCoord (twistTorus E) →ₐ[Kbar] MonoidAlgebra Kbar Γ :=
    Algebra.TensorProduct.lift (Algebra.ofId Kbar (MonoidAlgebra Kbar Γ))
      (jH.comp (twistSubalg E).val) (fun _ _ => mul_comm _ _)
  have htoM_tmul : ∀ (c : Kbar) (a : twistSubalg E),
      toM (c ⊗ₜ[K] a) = c • jH a.1 := fun c a =>
    (Algebra.TensorProduct.lift_tmul (Algebra.ofId Kbar (MonoidAlgebra Kbar Γ))
      (jH.comp (twistSubalg E).val) (fun _ _ => mul_comm _ _) c a).trans
      (Algebra.smul_def c (jH a.1)).symm
  let psiFun : Γ → BaseCoord (twistTorus E) := fun g =>
    1 ⊗ₜ[K] proj₀ E (MonoidAlgebra.single g 1) + j E.α ⊗ₜ[K] proj₁ E (MonoidAlgebra.single g 1)
  have htoM_psi : ∀ g : Γ, toM (psiFun g) = MonoidAlgebra.single g 1 := by
    intro g
    dsimp only [psiFun, toM]
    rw [map_add, htoM_tmul, htoM_tmul, one_smul, ← hjH_smul, ← map_add, proj_decomp]
    simp [jH, mapCoeffAlgHom_single]
  let psiLin : HL E →ₗ[K] BaseCoord (twistTorus E) :=
    { toFun := fun f => 1 ⊗ₜ[K] proj₀ E f + j E.α ⊗ₜ[K] proj₁ E f
      map_add' := fun x y => by
        simp only [map_add, TensorProduct.tmul_add]; abel
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]
        rw [map_smul, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_add] }
  have hjα_sq : j E.α ^ 2 = -(algebraMap K Kbar E.u) * j E.α - algebraMap K Kbar E.v := by
    rw [← map_pow, E.α_sq, map_sub, map_mul, map_neg, AlgHom.commutes, AlgHom.commutes]
  have hsm1 : ∀ (r : K) (a : twistSubalg E),
      (1 : Kbar) ⊗ₜ[K] (r • a) = algebraMap K Kbar r ⊗ₜ[K] a := by
    intro r a; rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  have hsm2 : ∀ (r : K) (a : twistSubalg E),
      j E.α ⊗ₜ[K] (r • a) = (algebraMap K Kbar r * j E.α) ⊗ₜ[K] a := by
    intro r a; rw [← TensorProduct.smul_tmul, Algebra.smul_def]
  have hpsi_alpha : ∀ f : HL E, psiLin (E.α • f) = j E.α • psiLin f := by
    intro f
    let a₀ := proj₀ E f
    let a₁ := proj₁ E f
    change (1 : Kbar) ⊗ₜ[K] proj₀ E (E.α • f) + j E.α ⊗ₜ[K] proj₁ E (E.α • f) =
      j E.α • ((1 : Kbar) ⊗ₜ[K] a₀ + j E.α ⊗ₜ[K] a₁)
    rw [(proj_alpha_smul E f).1, (proj_alpha_smul E f).2, hsm1, map_neg, TensorProduct.neg_tmul,
      TensorProduct.tmul_sub, hsm2, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, smul_eq_mul, ← sq, hjα_sq, TensorProduct.sub_tmul, neg_mul, TensorProduct.neg_tmul]
    abel
  have hpsi_smul : ∀ (c : E.L) (f : HL E), psiLin (c • f) = j c • psiLin f := by
    intro c f
    rw [E.decomp c, add_smul, mul_smul, map_add, map_add, map_mul, AlgHom.commutes,
      AlgHom.commutes, add_smul, mul_smul, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, LinearMap.map_smul, LinearMap.map_smul, hpsi_alpha,
      IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  have hpsi_mul : ∀ x y : HL E, psiLin (x * y) = psiLin x * psiLin y := by
    intro x y
    let a₀ := proj₀ E x; let a₁ := proj₁ E x; let b₀ := proj₀ E y; let b₁ := proj₁ E y
    have hxy : x * y =
        (a₀ * b₀ + (-E.v) • (a₁ * b₁) : twistSubalg E).1 +
        E.α • (a₀ * b₁ + a₁ * b₀ + (-E.u) • (a₁ * b₁) : twistSubalg E).1 := by
      have hx : x = a₀.1 + algebraMap E.L (HL E) E.α * a₁.1 := by
        simpa [a₀, a₁, Algebra.smul_def] using (proj_decomp E x).symm
      have hy : y = b₀.1 + algebraMap E.L (HL E) E.α * b₁.1 := by
        simpa [b₀, b₁, Algebra.smul_def] using (proj_decomp E y).symm
      rw [hx, hy]
      simp only [Algebra.smul_def E.α]
      change (a₀.1 + algebraMap E.L (HL E) E.α * a₁.1) *
          (b₀.1 + algebraMap E.L (HL E) E.α * b₁.1) =
        (a₀.1 * b₀.1 + (-E.v) • (a₁.1 * b₁.1)) +
          algebraMap E.L (HL E) E.α * (a₀.1 * b₁.1 + a₁.1 * b₀.1 + (-E.u) • (a₁.1 * b₁.1))
      rw [← IsScalarTower.algebraMap_smul E.L (-E.v), ← IsScalarTower.algebraMap_smul E.L (-E.u),
        Algebra.smul_def, Algebra.smul_def, map_neg, map_neg, map_neg, map_neg]
      have hsq : algebraMap E.L (HL E) E.α ^ 2 =
          -(algebraMap E.L (HL E) (algebraMap K E.L E.u)) * algebraMap E.L (HL E) E.α -
            algebraMap E.L (HL E) (algebraMap K E.L E.v) := by
        rw [← map_pow, E.α_sq]; simp [map_sub, map_mul, map_neg]
      linear_combination a₁.1 * b₁.1 * hsq
    obtain ⟨h0, h1⟩ := proj_eq_iff E hxy
    change (1 : Kbar) ⊗ₜ[K] proj₀ E (x * y) + j E.α ⊗ₜ[K] proj₁ E (x * y) =
      ((1 : Kbar) ⊗ₜ[K] a₀ + j E.α ⊗ₜ[K] a₁) * ((1 : Kbar) ⊗ₜ[K] b₀ + j E.α ⊗ₜ[K] b₁)
    rw [h0, h1, TensorProduct.tmul_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
      hsm1, hsm2, map_neg, map_neg, TensorProduct.neg_tmul, neg_mul, TensorProduct.neg_tmul,
      add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, mul_one, ← sq, hjα_sq,
      TensorProduct.sub_tmul, neg_mul, TensorProduct.neg_tmul]
    abel
  let fromM : MonoidAlgebra Kbar Γ →ₐ[Kbar] BaseCoord (twistTorus E) :=
    MonoidAlgebra.lift Kbar (BaseCoord (twistTorus E)) Γ
      { toFun := psiFun
        map_one' := by
          change (1 : Kbar) ⊗ₜ[K] proj₀ E ((1 : twistSubalg E) : HL E) +
            j E.α ⊗ₜ[K] proj₁ E ((1 : twistSubalg E) : HL E) = 1
          rw [proj₀_coe, proj₁_coe, TensorProduct.tmul_zero, add_zero]
          rfl
        map_mul' := fun g₁ g₂ => by
          change psiLin (MonoidAlgebra.single (g₁ * g₂) 1) =
            psiLin (MonoidAlgebra.single g₁ 1) * psiLin (MonoidAlgebra.single g₂ 1)
          rw [← hpsi_mul, MonoidAlgebra.single_mul_single, one_mul] }
  have hfromM_s : ∀ g : Γ, fromM (MonoidAlgebra.single g 1) = psiFun g :=
    fun g => MonoidAlgebra.lift_of _ g
  have hright : Function.RightInverse fromM toM := by
    intro m
    induction m using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single g c =>
      have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : Kbar) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, map_smul, hfromM_s, htoM_psi]
  have hfromM_jH : ∀ f : HL E, fromM (jH f) = psiLin f := by
    intro f
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single g c =>
      rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : E.L) by
        simp [MonoidAlgebra.smul_single], hjH_smul, hpsi_smul, map_smul]
      congr 1
      change fromM (mapCoeffAlgHom j (MonoidAlgebra.single g 1)) = psiFun g
      rw [mapCoeffAlgHom_single, map_one, hfromM_s]
  have hleft : Function.LeftInverse fromM toM := by
    suffices fromM.comp toM = AlgHom.id Kbar _ from fun x => AlgHom.congr_fun this x
    apply Algebra.TensorProduct.ext
    · ext
    · ext a
      change fromM (toM ((1 : Kbar) ⊗ₜ[K] a)) = (1 : Kbar) ⊗ₜ[K] a
      dsimp only [toM]
      rw [htoM_tmul, one_smul, hfromM_jH]
      change (1 : Kbar) ⊗ₜ[K] proj₀ E a.1 + j E.α ⊗ₜ[K] proj₁ E a.1 = (1 : Kbar) ⊗ₜ[K] a
      rw [proj₀_coe, proj₁_coe, TensorProduct.tmul_zero, add_zero]
  let Φ : BaseCoord (twistTorus E) ≃ₐ[Kbar] MonoidAlgebra Kbar Γ :=
    AlgEquiv.ofAlgHom toM fromM (AlgHom.ext hright) (AlgHom.ext hleft)
  have hΦs : ∀ g : Γ, Φ.symm (MonoidAlgebra.single g 1) = psiFun g := hfromM_s
  refine isReductive_of_baseEquiv (twistTorus E) Φ ?_ ?_
  · intro R _ _ g
    let _ : Algebra K R :=
      ((algebraMap Kbar R).comp (algebraMap K Kbar)).toAlgebra
    have : IsScalarTower K Kbar R := IsScalarTower.of_algebraMap_eq' rfl
    rw [hΦs]
    have hε : algebraMap K Kbar (twistCounit E (proj₀ E (MonoidAlgebra.single g 1))) +
        j E.α * algebraMap K Kbar (twistCounit E (proj₁ E (MonoidAlgebra.single g 1))) = 1 := by
      have h1 : j (algebraMap K E.L (twistCounit E (proj₀ E (MonoidAlgebra.single g 1))) +
          E.α * algebraMap K E.L (twistCounit E (proj₁ E (MonoidAlgebra.single g 1)))) = 1 := by
        rw [algebraMap_twistCounit, algebraMap_twistCounit, ← smul_eq_mul,
          ← LinearMap.map_smul, ← map_add, proj_decomp]
        have hc1 : Coalgebra.counit (R := E.L) (MonoidAlgebra.single g (1 : E.L)) = 1 :=
          MonoidAlgebra.counit_single g 1
        rw [hc1, map_one]
      simpa [map_add, map_mul, AlgHom.commutes] using h1
    have hpt : pointOne (twistTorus E) R (psiFun g) =
        algebraMap Kbar R
          (algebraMap K Kbar (twistCounit E (proj₀ E (MonoidAlgebra.single g 1))) +
            j E.α * algebraMap K Kbar (twistCounit E (proj₁ E (MonoidAlgebra.single g 1)))) := by
      dsimp only [psiFun]
      rw [map_add, pointOne_tmul, pointOne_tmul, map_one, one_mul, map_add, map_mul]
      rfl
    rw [hpt, hε, map_one]
  · intro R _ _ h₁ h₂ g
    change pointMul (twistTorus E) R h₁ h₂ (fromM (MonoidAlgebra.single g 1)) =
      h₁ (fromM (MonoidAlgebra.single g 1)) * h₂ (fromM (MonoidAlgebra.single g 1))
    rw [hfromM_s g]
    exact pointMul_twist_single E j h₁ h₂ g
end TwistedTorus

/-! ### 4. Classification of `Lie(G)` and `Lie(G')` and their `[p]`-operations -/

private noncomputable def torusDualHom {F : Type} [Field F] (ab : F × F) :
    MonoidAlgebra F Γ →ₐ[F] TrivSqZeroExt (MonoidAlgebra F Γ) (MonoidAlgebra F Γ) :=
  MonoidAlgebra.lift F (TrivSqZeroExt (MonoidAlgebra F Γ) (MonoidAlgebra F Γ)) Γ
    { toFun := fun g =>
        TrivSqZeroExt.inl (MonoidAlgebra.single g (1 : F)) +
          TrivSqZeroExt.inr (MonoidAlgebra.single g
            (((Multiplicative.toAdd g).1 : F) * ab.1 + ((Multiplicative.toAdd g).2 : F) * ab.2))
      map_one' := by
        ext
        · simp; rfl
        · simp
      map_mul' := fun g₁ g₂ => by
        ext
        · simp [MonoidAlgebra.single_mul_single]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
            TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul, op_smul_eq_mul,
            MonoidAlgebra.single_mul_single, one_mul, mul_one, ← MonoidAlgebra.single_add]
          congr 1
          rw [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_add]
          ring }
private noncomputable def torusDer {F : Type} [Field F] (ab : F × F) :
    Derivation F (MonoidAlgebra F Γ) (MonoidAlgebra F Γ) where
  toLinearMap :=
    { toFun := fun z => TrivSqZeroExt.snd (torusDualHom ab z)
      map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r x => by rw [AlgHom.map_smul_of_tower, TrivSqZeroExt.snd_smul, RingHom.id_apply] }
  map_one_eq_zero' := by
    change TrivSqZeroExt.snd (torusDualHom ab 1) = 0
    rw [map_one]; rfl
  leibniz' x y := by
    have hfst : ∀ z : MonoidAlgebra F Γ, TrivSqZeroExt.fst (torusDualHom ab z) = z := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero, TrivSqZeroExt.fst_zero]
      | add u v hu hv => rw [map_add, TrivSqZeroExt.fst_add, hu, hv]
      | single g r => simp [torusDualHom, MonoidAlgebra.smul_single]
    change TrivSqZeroExt.snd (torusDualHom ab (x * y)) =
      x • TrivSqZeroExt.snd (torusDualHom ab y) + y • TrivSqZeroExt.snd (torusDualHom ab x)
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst x, hfst y, op_smul_eq_mul, smul_eq_mul,
      mul_comm (TrivSqZeroExt.snd (torusDualHom ab x)) y]; rfl
private lemma torusDer_single {F : Type} [Field F] (ab : F × F) (g : Γ) (r : F) :
    torusDer ab (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g
        (r * (((Multiplicative.toAdd g).1 : F) * ab.1 + ((Multiplicative.toAdd g).2 : F) * ab.2)) := by
  change TrivSqZeroExt.snd (torusDualHom ab (MonoidAlgebra.single g r)) = _
  rw [torusDualHom, MonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, MonoidAlgebra.smul_single,
    smul_eq_mul]
private lemma torusDer_mem_lie (F : Type) [Field F] (ab : F × F) :
    torusDer ab ∈ lieAlgebra (splitTorus F) := by
  apply LinearMap.ext; intro f
  induction f using MonoidAlgebra.induction_linear with
  | zero =>
    change LinearMap.lTensor (MonoidAlgebra F Γ) (torusDer ab).toLinearMap (Coalgebra.comul 0) =
      Coalgebra.comul (torusDer ab 0)
    rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy =>
    change LinearMap.lTensor (MonoidAlgebra F Γ) (torusDer ab).toLinearMap
        (Coalgebra.comul (x + y)) = Coalgebra.comul (torusDer ab (x + y))
    rw [map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hx hy
  | single g r =>
    change LinearMap.lTensor (MonoidAlgebra F Γ) (torusDer ab).toLinearMap
        (Coalgebra.comul (R := F) (MonoidAlgebra.single g r)) =
      Coalgebra.comul (R := F) (torusDer ab (MonoidAlgebra.single g r))
    rw [comul_single_eq, LinearMap.lTensor_tmul, Derivation.coeFn_coe, torusDer_single,
      torusDer_single, one_mul, comul_single_eq]
    set c : F := ((Multiplicative.toAdd g).1 : F) * ab.1 + ((Multiplicative.toAdd g).2 : F) * ab.2
    have h1 : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : F) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have h2 : MonoidAlgebra.single g (r * c) = c • MonoidAlgebra.single g r := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_comm]
    rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
private lemma eq_torusDer_of_leftInvariant {F : Type} [Field F]
    (D : Derivation F (MonoidAlgebra F Γ) (MonoidAlgebra F Γ))
    (hD : IsLeftInvariant (splitTorus F) D) :
    D = torusDer (Coalgebra.counit (R := F) (D (MonoidAlgebra.single e₁ 1)),
      Coalgebra.counit (R := F) (D (MonoidAlgebra.single e₂ 1))) := by
  let χ : Γ → F := fun g => Coalgebra.counit (R := F) (D (MonoidAlgebra.single g 1))
  have hDs : ∀ g : Γ, D (MonoidAlgebra.single g 1) = MonoidAlgebra.single g (χ g) := by
    intro g
    have h1 := LinearMap.congr_fun hD (MonoidAlgebra.single g 1)
    change LinearMap.lTensor (MonoidAlgebra F Γ) D.toLinearMap
        (Coalgebra.comul (R := F) (MonoidAlgebra.single g 1)) =
      Coalgebra.comul (R := F) (D (MonoidAlgebra.single g 1)) at h1
    rw [comul_single_eq, LinearMap.lTensor_tmul, Derivation.coeFn_coe] at h1
    have h2 := congrArg
      (fun w => TensorProduct.rid F (MonoidAlgebra F Γ)
        (LinearMap.lTensor (MonoidAlgebra F Γ) (Coalgebra.counit (R := F)) w)) h1
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h2
    simpa [χ, MonoidAlgebra.smul_single] using h2.symm
  have hmul : ∀ g₁ g₂ : Γ, χ (g₁ * g₂) = χ g₁ + χ g₂ := by
    intro g₁ g₂
    have h := D.leibniz (MonoidAlgebra.single g₁ 1) (MonoidAlgebra.single g₂ 1)
    rw [MonoidAlgebra.single_mul_single, one_mul, hDs, hDs, hDs, smul_eq_mul, smul_eq_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul,
      mul_comm g₂ g₁, ← MonoidAlgebra.single_add] at h
    have := congrArg (fun f : MonoidAlgebra F Γ => f.coeff (g₁ * g₂)) h
    simpa [add_comm] using this
  have h1 : χ 1 = 0 := by simpa using add_left_cancel ((hmul 1 1).symm.trans (by simp))
  let χHom : (ℤ × ℤ) →+ F :=
    { toFun := fun p => χ (Multiplicative.ofAdd p)
      map_zero' := h1
      map_add' := fun p q => hmul _ _ }
  have hzsmul : ∀ (m : ℤ) (p : ℤ × ℤ), χHom (m • p) = (m : F) * χHom p := by
    intro m p; rw [map_zsmul, zsmul_eq_mul]
  ext f : 1
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g r =>
    rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g 1 by
      simp [MonoidAlgebra.smul_single], Derivation.map_smul, Derivation.map_smul, hDs,
      torusDer_single, one_mul, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single,
      smul_eq_mul, smul_eq_mul]
    congr 2
    have hgd : Multiplicative.toAdd g =
        (Multiplicative.toAdd g).1 • ((1 : ℤ), (0 : ℤ)) +
          (Multiplicative.toAdd g).2 • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    have hχ : χHom (Multiplicative.toAdd g) =
        ((Multiplicative.toAdd g).1 : F) * χHom (1, 0) +
          ((Multiplicative.toAdd g).2 : F) * χHom (0, 1) := by
      conv_lhs => rw [hgd]
      rw [map_add, hzsmul, hzsmul]
    exact hχ
private lemma torusDer_pow_char {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (ab : F × F) :
    (torusDer ab).toLinearMap ^ p = (torusDer (ab.1 ^ p, ab.2 ^ p)).toLinearMap := by
  have hpow : ∀ (k : ℕ) (g : Γ) (r : F),
      ((torusDer ab).toLinearMap ^ k) (MonoidAlgebra.single g r) =
        MonoidAlgebra.single g
          (r * (((Multiplicative.toAdd g).1 : F) * ab.1 +
            ((Multiplicative.toAdd g).2 : F) * ab.2) ^ k) := by
    intro k
    induction k with
    | zero => intro g r; simp
    | succ k ih =>
      intro g r
      rw [pow_succ', Module.End.mul_apply, ih]
      change torusDer ab _ = _
      rw [torusDer_single, mul_assoc, ← pow_succ]
  apply LinearMap.ext; intro f
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g r =>
    rw [hpow p g r]
    change _ = torusDer (ab.1 ^ p, ab.2 ^ p) (MonoidAlgebra.single g r)
    have hint : ∀ m : ℤ, (m : F) ^ p = (m : F) := fun m => by
      have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      induction m using Int.induction_on with
      | zero => simp [hp0]
      | succ k ih => rw [Int.cast_add, Int.cast_one, add_pow_char, ih, one_pow]
      | pred k ih => rw [Int.cast_sub, Int.cast_one, sub_pow_char, ih, one_pow]
    rw [torusDer_single, add_pow_char, mul_pow, mul_pow, hint, hint]
section TwistedLie

variable {K : Type} [Field K] (E : QuadExt K)

private lemma tau_torusDer (z : E.L) (f : HL E) :
    tau E (torusDer (z, E.σ z) f) = torusDer (z, E.σ z) (tau E f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g c =>
    simp only [torusDer_single, tau_single, map_mul, map_add, map_intCast, E.σ_invol]
    have h1 : (Multiplicative.toAdd (swapΓ g)).1 = (Multiplicative.toAdd g).2 := rfl
    have h2 : (Multiplicative.toAdd (swapΓ g)).2 = (Multiplicative.toAdd g).1 := rfl
    rw [h1, h2]
    congr 1; ring
private noncomputable def twistDer (z : E.L) :
    Derivation K (twistSubalg E) (twistSubalg E) where
  toLinearMap :=
    { toFun := fun a => ⟨torusDer (z, E.σ z) (a : HL E), by
        change tau E _ = _; rw [tau_torusDer, a.2]⟩
      map_add' := fun a b => by apply Subtype.ext; simp
      map_smul' := fun r a => by apply Subtype.ext; simp }
  map_one_eq_zero' := by apply Subtype.ext; exact (torusDer (z, E.σ z)).map_one_eq_zero
  leibniz' a b := by apply Subtype.ext; exact (torusDer (z, E.σ z)).leibniz a.1 b.1
private lemma twistDer_coe (z : E.L) (a : twistSubalg E) :
    (twistDer E z a : HL E) = torusDer (z, E.σ z) (a : HL E) := rfl
private lemma twistDer_mem_lie (z : E.L) : twistDer E z ∈ lieAlgebra (twistTorus E) := by
  apply LinearMap.ext; intro a
  apply iota₂_injective E
  have hl : ∀ u : twistSubalg E ⊗[K] twistSubalg E,
      iota₂ E (LinearMap.lTensor (twistSubalg E) (twistDer E z).toLinearMap u) =
        LinearMap.lTensor (HL E) (torusDer (z, E.σ z)).toLinearMap (iota₂ E u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul p q => simp only [LinearMap.lTensor_tmul, iota₂_tmul]; rfl
  change iota₂ E (LinearMap.lTensor _ (twistDer E z).toLinearMap (twistComul E a)) =
    iota₂ E (twistComul E (twistDer E z a))
  rw [hl]
  change LinearMap.lTensor (HL E) (torusDer (z, E.σ z)).toLinearMap
      (iota₂ E (twistComul E a)) =
    iota₂ E (twistComul E (twistDer E z a))
  rw [iota₂_twistComul, iota₂_twistComul, twistDer_coe]
  exact LinearMap.congr_fun (torusDer_mem_lie E.L (z, E.σ z)) (a : HL E)
private lemma eq_twistDer_of_leftInvariant
    (D : Derivation K (twistSubalg E) (twistSubalg E))
    (hD : IsLeftInvariant (twistTorus E) D) :
    ∃ z : E.L, D = twistDer E z := by
  let extFun : HL E → HL E := fun f => (D (proj₀ E f) : HL E) + E.α • (D (proj₁ E f) : HL E)
  have hext_add : ∀ x y : HL E, extFun (x + y) = extFun x + extFun y := by
    intro x y
    dsimp only [extFun]
    rw [map_add, map_add, map_add, map_add, AddMemClass.coe_add, AddMemClass.coe_add, smul_add]
    abel
  have hext_ksmul : ∀ (r : K) (x : HL E), extFun (r • x) = r • extFun x := by
    intro r x
    dsimp only [extFun]
    rw [(proj₀ E).map_smul, (proj₁ E).map_smul, Derivation.map_smul, Derivation.map_smul]
    change r • (D (proj₀ E x) : HL E) + E.α • (r • (D (proj₁ E x) : HL E)) =
      r • ((D (proj₀ E x) : HL E) + E.α • (D (proj₁ E x) : HL E))
    rw [smul_add, smul_comm E.α r]
  have hext_alpha : ∀ x : HL E, extFun (E.α • x) = E.α • extFun x := by
    intro x
    let d₀ : HL E := (D (proj₀ E x) : HL E)
    let d₁ : HL E := (D (proj₁ E x) : HL E)
    have hl : extFun (E.α • x) = (-E.v) • d₁ + E.α • (d₀ - E.u • d₁) := by
      dsimp only [extFun, d₀, d₁]
      rw [(proj_alpha_smul E x).1, (proj_alpha_smul E x).2, Derivation.map_smul, map_sub,
        Derivation.map_smul]; rfl
    have hr : E.α • extFun x = E.α • d₀ + (E.α ^ 2) • d₁ := by
      dsimp only [extFun, d₀, d₁]; rw [smul_add, ← mul_smul, sq]
    have hsub := _root_.sub_smul (-(algebraMap K E.L E.u) * E.α) (algebraMap K E.L E.v) d₁
    rw [hl, hr, E.α_sq, hsub, smul_sub,
      ← IsScalarTower.algebraMap_smul E.L (-E.v) d₁, map_neg, neg_smul,
      ← IsScalarTower.algebraMap_smul E.L E.u d₁, ← mul_smul, neg_mul, neg_smul,
      mul_comm E.α (algebraMap K E.L E.u)]
    abel
  have hlin : ∀ (c : E.L) (u : HL E), extFun (c • u) = c • extFun u := by
    intro c u
    rw [E.decomp c, add_smul, mul_smul, hext_add, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, hext_ksmul, hext_ksmul, hext_alpha,
      add_smul, mul_smul, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
  let extDer : Derivation E.L (HL E) (HL E) :=
    { toLinearMap := { toFun := extFun, map_add' := hext_add, map_smul' := hlin }
      map_one_eq_zero' := by
        change (D (proj₀ E ((1 : twistSubalg E) : HL E)) : HL E) +
          E.α • (D (proj₁ E ((1 : twistSubalg E) : HL E)) : HL E) = 0
        rw [proj₀_coe, proj₁_coe, D.map_one_eq_zero, map_zero]; simp
      leibniz' := fun x y => by
        change extFun (x * y) = x * extFun y + y * extFun x
        have hcoe : ∀ a b : twistSubalg E,
            extFun (a.1 * b.1) = a.1 * extFun b.1 + b.1 * extFun a.1 := by
          intro a b
          change extFun ((a * b : twistSubalg E).1) = _
          simp only [extFun, proj₀_coe, proj₁_coe, map_zero, ZeroMemClass.coe_zero, smul_zero,
            add_zero, D.leibniz a b]
          rfl
        let a₀ := proj₀ E x; let a₁ := proj₁ E x; let b₀ := proj₀ E y; let b₁ := proj₁ E y
        have hxy : x * y = a₀.1 * b₀.1 + E.α • (a₀.1 * b₁.1) +
            (E.α • (a₁.1 * b₀.1) + E.α • (E.α • (a₁.1 * b₁.1))) := by
          conv_lhs => rw [← proj_decomp E x, ← proj_decomp E y]
          simp only [a₀, a₁, b₀, b₁, Algebra.smul_def E.α]; ring
        have hxd : extFun x = extFun a₀.1 + E.α • extFun a₁.1 := by
          conv_lhs => rw [← proj_decomp E x]
          rw [hext_add, hext_alpha]
        have hyd : extFun y = extFun b₀.1 + E.α • extFun b₁.1 := by
          conv_lhs => rw [← proj_decomp E y]
          rw [hext_add, hext_alpha]
        rw [hxy, hext_add, hext_add, hext_add, hext_alpha, hext_alpha, hext_alpha, hext_alpha,
          hcoe, hcoe, hcoe, hcoe, hxd, hyd]
        conv_rhs => rw [← proj_decomp E x, ← proj_decomp E y]
        change _ = (a₀.1 + E.α • a₁.1) * _ + (b₀.1 + E.α • b₁.1) * _
        simp only [Algebra.smul_def E.α]; ring }
  have hext_coe : ∀ a : twistSubalg E, extDer (a : HL E) = (D a : HL E) := by
    intro a; change extFun a.1 = _; simp [extFun, proj₀_coe, proj₁_coe]
  have hext_inv : IsLeftInvariant (splitTorus E.L) extDer := by
    apply LinearMap.ext; intro f
    have hcoe : ∀ a : twistSubalg E,
        LinearMap.lTensor (HL E) extDer.toLinearMap (Coalgebra.comul (R := E.L) a.1) =
          Coalgebra.comul (R := E.L) (extDer a.1) := by
      intro a
      rw [← iota₂_twistComul, hext_coe, ← iota₂_twistComul]
      have hl : ∀ u : twistSubalg E ⊗[K] twistSubalg E,
          LinearMap.lTensor (HL E) extDer.toLinearMap (iota₂ E u) =
            iota₂ E (LinearMap.lTensor (twistSubalg E) D.toLinearMap u) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | tmul p q =>
          simp only [iota₂_tmul, LinearMap.lTensor_tmul, Derivation.coeFn_coe, hext_coe]
      rw [hl]
      exact congrArg (iota₂ E) (LinearMap.congr_fun hD a)
    change LinearMap.lTensor (HL E) extDer.toLinearMap (Coalgebra.comul (R := E.L) f) =
      Coalgebra.comul (R := E.L) (extDer f)
    conv_lhs => rw [← proj_decomp E f]
    conv_rhs => rw [← proj_decomp E f]
    rw [map_add, map_smul, map_add, map_smul, Derivation.map_add, Derivation.map_smul,
      map_add, map_smul, hcoe, hcoe]
  have hext_eq := eq_torusDer_of_leftInvariant extDer hext_inv
  let z₁ : E.L := Coalgebra.counit (R := E.L) (extDer (MonoidAlgebra.single e₁ 1))
  let z₂ : E.L := Coalgebra.counit (R := E.L) (extDer (MonoidAlgebra.single e₂ 1))
  have hτ_ext : ∀ f : HL E, tau E (extDer f) = extDer (tau E f) := by
    intro f
    conv_lhs => rw [← proj_decomp E f]
    conv_rhs => rw [← proj_decomp E f]
    have hd0 : tau E (D (proj₀ E f)).1 = (D (proj₀ E f)).1 := (D (proj₀ E f)).2
    have hd1 : tau E (D (proj₁ E f)).1 = (D (proj₁ E f)).1 := (D (proj₁ E f)).2
    have hp0 : tau E (proj₀ E f).1 = (proj₀ E f).1 := (proj₀ E f).2
    have hp1 : tau E (proj₁ E f).1 = (proj₁ E f).1 := (proj₁ E f).2
    rw [Derivation.map_add, Derivation.map_smul, map_add, tau_smul, map_add, tau_smul,
      Derivation.map_add, Derivation.map_smul, hp0, hp1, hext_coe, hext_coe, hd0, hd1]
  have hz₂ : z₂ = E.σ z₁ := by
    have h := hτ_ext (MonoidAlgebra.single e₁ 1)
    rw [hext_eq] at h
    simp only [torusDer_single, tau_single] at h
    have hsw : swapΓ e₁ = e₂ := rfl
    rw [hsw, map_one] at h
    have hc := congrArg (fun q : HL E => q.coeff e₂) h
    simpa [e₁, e₂, z₁, z₂] using hc.symm
  refine ⟨z₁, ?_⟩
  apply Derivation.ext; intro a
  apply Subtype.ext
  rw [← hext_coe, twistDer_coe, hext_eq]
  change torusDer (z₁, z₂) a.1 = torusDer (z₁, E.σ z₁) a.1
  rw [hz₂]
private lemma twistDer_injective : Function.Injective (twistDer E) := by
  intro z₁ z₂ h
  have hsingle : ∀ z : E.L,
      torusDer (z, E.σ z) (MonoidAlgebra.single e₁ 1) =
        (twistDer E z (proj₀ E (MonoidAlgebra.single e₁ 1)) : HL E) +
          E.α • (twistDer E z (proj₁ E (MonoidAlgebra.single e₁ 1)) : HL E) := by
    intro z
    simp only [twistDer_coe, ← Derivation.map_smul, ← map_add, proj_decomp]
  have heq : torusDer (z₁, E.σ z₁) (MonoidAlgebra.single e₁ 1) =
      torusDer (z₂, E.σ z₂) (MonoidAlgebra.single e₁ 1) := by
    rw [hsingle z₁, hsingle z₂, h]
  have := congrArg (fun f : HL E => f.coeff e₁) heq
  simpa [torusDer_single, e₁] using this
private lemma twistDer_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] (z : E.L) :
    (twistDer E z).toLinearMap ^ p = (twistDer E (z ^ p)).toLinearMap := by
  have : CharP E.L p := charP_of_injective_algebraMap (algebraMap K E.L).injective p
  have hpow : ∀ (k : ℕ) (a : twistSubalg E),
      (((twistDer E z).toLinearMap ^ k) a : HL E) =
        ((torusDer (z, E.σ z)).toLinearMap ^ k) (a : HL E) := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change (twistDer E z _ : HL E) = torusDer (z, E.σ z) _
      rw [twistDer_coe, ih]
  apply LinearMap.ext; intro a
  apply Subtype.ext
  rw [hpow p a, torusDer_pow_char p (z, E.σ z), ← map_pow]
  rfl
end TwistedLie

private lemma torusDer_bracket_zero {F : Type} [Field F] (a b : F × F) :
    (⁅torusDer a, torusDer b⁆ : Derivation F (MonoidAlgebra F Γ) (MonoidAlgebra F Γ)) = 0 := by
  apply Derivation.ext; intro f
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, hu, hv]; simp
  | single g r =>
    change torusDer a (torusDer b (MonoidAlgebra.single g r)) -
      torusDer b (torusDer a (MonoidAlgebra.single g r)) = 0
    simp only [torusDer_single, sub_eq_zero]
    congr 1; ring

private lemma lieAlgebra_abelian_split (F : Type) [Field F]
    (x y : lieAlgebra (splitTorus F)) : ⁅x, y⁆ = 0 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  apply Subtype.ext
  let x' : Derivation F (MonoidAlgebra F Γ) (MonoidAlgebra F Γ) := x
  let y' : Derivation F (MonoidAlgebra F Γ) (MonoidAlgebra F Γ) := y
  have hx' : x' = _ := eq_torusDer_of_leftInvariant x' hx
  have hy' : y' = _ := eq_torusDer_of_leftInvariant y' hy
  change ⁅x', y'⁆ = 0
  rw [hx', hy']
  exact torusDer_bracket_zero _ _

section TwistedLie2

variable {K : Type} [Field K] (E : QuadExt K)

private lemma lieAlgebra_abelian_twist (x y : lieAlgebra (twistTorus E)) : ⁅x, y⁆ = 0 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨z₁, rfl⟩ := eq_twistDer_of_leftInvariant E x hx
  obtain ⟨z₂, rfl⟩ := eq_twistDer_of_leftInvariant E y hy
  apply Subtype.ext; apply Derivation.ext; intro a; apply Subtype.ext
  change (twistDer E z₁ (twistDer E z₂ a) : HL E) -
    (twistDer E z₂ (twistDer E z₁ a) : HL E) = 0
  simp only [twistDer_coe]
  have hcomm := congrArg (fun d : Derivation E.L (HL E) (HL E) => d a.1)
    (torusDer_bracket_zero (z₁, E.σ z₁) (z₂, E.σ z₂))
  exact hcomm
end TwistedLie2

private lemma torusDer_add {F : Type} [Field F] (a b : F × F) :
    torusDer (a + b) = torusDer a + torusDer b := by
  apply Derivation.ext; intro f
  change torusDer (a + b) f = torusDer a f + torusDer b f
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  | single g r =>
    rw [torusDer_single, torusDer_single, torusDer_single, ← MonoidAlgebra.single_add]
    congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring
private lemma torusDer_smul {F : Type} [Field F] (c : F) (a : F × F) :
    torusDer (c • a) = c • torusDer a := by
  apply Derivation.ext; intro f
  change torusDer (c • a) f = c • torusDer a f
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]
  | single g r =>
    rw [torusDer_single, torusDer_single, MonoidAlgebra.smul_single, smul_eq_mul]
    congr 1; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
private noncomputable def splitLieEquiv (K : Type) [Field K] :
    (K × K) ≃ₗ[K] lieAlgebra (splitTorus K) :=
  let toLie : (K × K) →ₗ[K] lieAlgebra (splitTorus K) :=
    { toFun := fun ab => ⟨torusDer ab, torusDer_mem_lie K ab⟩
      map_add' := fun a b => Subtype.ext (torusDer_add a b)
      map_smul' := fun c a => Subtype.ext (torusDer_smul c a) }
  LinearEquiv.ofBijective toLie
    ⟨fun a b h => by
      have hd : torusDer a = torusDer b := congrArg Subtype.val h
      have h1 := congrArg (fun d : Derivation K (MonoidAlgebra K Γ) (MonoidAlgebra K Γ) =>
        (d (MonoidAlgebra.single e₁ 1)).coeff e₁) hd
      have h2 := congrArg (fun d : Derivation K (MonoidAlgebra K Γ) (MonoidAlgebra K Γ) =>
        (d (MonoidAlgebra.single e₂ 1)).coeff e₂) hd
      ext
      · simpa [torusDer_single, e₁] using h1
      · simpa [torusDer_single, e₂] using h2,
     fun ⟨D, hD⟩ => ⟨_, Subtype.ext (eq_torusDer_of_leftInvariant D hD).symm⟩⟩
section TwistedLie3

variable {K : Type} [Field K] (E : QuadExt K)

private noncomputable def twistLieEquiv :
    E.L ≃ₗ[K] lieAlgebra (twistTorus E) :=
  let toLie : E.L →ₗ[K] lieAlgebra (twistTorus E) :=
    { toFun := fun z => ⟨twistDer E z, twistDer_mem_lie E z⟩
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext; apply Derivation.ext; intro a; apply Subtype.ext
        change torusDer (z₁ + z₂, E.σ (z₁ + z₂)) (a : HL E) =
          torusDer (z₁, E.σ z₁) (a : HL E) + torusDer (z₂, E.σ z₂) (a : HL E)
        rw [map_add]
        exact congrArg (fun d : lieAlgebra (splitTorus E.L) => d.1 (a : HL E))
          ((splitLieEquiv E.L).map_add (z₁, E.σ z₁) (z₂, E.σ z₂))
      map_smul' := fun r z => by
        apply Subtype.ext; apply Derivation.ext; intro a; apply Subtype.ext
        change torusDer (r • z, E.σ (r • z)) (a : HL E) = r • torusDer (z, E.σ z) (a : HL E)
        rw [map_smul E.σ r z, ← IsScalarTower.algebraMap_smul E.L r z,
          ← IsScalarTower.algebraMap_smul E.L r (E.σ z),
          ← IsScalarTower.algebraMap_smul E.L r (torusDer (z, E.σ z) (a : HL E))]
        exact congrArg (fun d : lieAlgebra (splitTorus E.L) => d.1 (a : HL E))
          ((splitLieEquiv E.L).map_smul (algebraMap K E.L r) (z, E.σ z)) }
  LinearEquiv.ofBijective toLie
    ⟨fun z₁ z₂ h => twistDer_injective E (congrArg Subtype.val h),
     fun ⟨D, hD⟩ => by
       obtain ⟨z, rfl⟩ := eq_twistDer_of_leftInvariant E D hD
       exact ⟨z, rfl⟩⟩
private noncomputable def lieIso :
    lieAlgebra (splitTorus K) ≃ₗ⁅K⁆ lieAlgebra (twistTorus E) :=
  let prodToL : (K × K) ≃ₗ[K] E.L :=
    { toFun := fun ab => algebraMap K E.L ab.1 + algebraMap K E.L ab.2 * E.α
      invFun := fun z => (E.c₀ z, E.c₁ z)
      left_inv := fun ab => by
        have h : algebraMap K E.L ab.1 + algebraMap K E.L ab.2 * E.α = ab.1 • (1 : E.L) + ab.2 • E.α := by simp [Algebra.smul_def]
        dsimp only; rw [h]; ext <;> simp [map_add, map_smul, E.c₀_one, E.c₁_one, E.c₀_α, E.c₁_α]
      right_inv := fun z => (E.decomp z).symm
      map_add' := fun a b => by simp [map_add]; ring
      map_smul' := fun r a => by simp [Algebra.smul_def, map_mul]; ring }
  let lin : lieAlgebra (splitTorus K) ≃ₗ[K] lieAlgebra (twistTorus E) :=
    (splitLieEquiv K).symm.trans (prodToL.trans (twistLieEquiv E))
  { lin with
    map_lie' := fun {x y} => by
      rw [lieAlgebra_abelian_split, lieAlgebra_abelian_twist]; exact lin.map_zero }
private lemma not_exists_restrictedLieEquiv [Fintype K] :
    ¬ ∃ φ : lieAlgebra (splitTorus K) ≃ₗ⁅K⁆ lieAlgebra (twistTorus E),
        IsRestrictedLieEquiv φ := by
  classical
  rintro ⟨φ, hφ⟩
  let p : ℕ := ringChar K
  have hp_char : CharP K p := ringChar.charP K
  have hp_prime : p.Prime := by
    rcases CharP.char_is_prime_or_zero K p with hp | hp0
    · exact hp
    · have : CharZero K := @CharP.charP_to_charZero K _ (hp0 ▸ hp_char)
      exact False.elim (not_finite K)
  have : Fact p.Prime := ⟨hp_prime⟩
  let castK : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hcast_pow : ∀ m : ZMod p, (castK m) ^ p = castK m := by
    intro m; rw [← map_pow, ZMod.pow_card]
  let embed : ZMod p × ZMod p → E.L := fun mn =>
    (twistLieEquiv E).symm (φ (splitLieEquiv K (castK mn.1, castK mn.2)))
  have hembed_inj : Function.Injective embed := by
    intro a b hab
    have h1 : (castK a.1, castK a.2) = (castK b.1, castK b.2) :=
      (splitLieEquiv K).injective (φ.injective ((twistLieEquiv E).symm.injective hab))
    ext
    · exact castK.injective (Prod.mk.inj h1).1
    · exact castK.injective (Prod.mk.inj h1).2
  have hembed_pow : ∀ mn : ZMod p × ZMod p, (embed mn) ^ p = embed mn := by
    intro mn
    let x : lieAlgebra (splitTorus K) := splitLieEquiv K (castK mn.1, castK mn.2)
    have hx : x.1.toLinearMap = x.1.toLinearMap ^ p := by
      change (torusDer (castK mn.1, castK mn.2)).toLinearMap =
        (torusDer (castK mn.1, castK mn.2)).toLinearMap ^ p
      rw [torusDer_pow_char p, hcast_pow, hcast_pow]
    have hy : (φ x).1.toLinearMap = (φ x).1.toLinearMap ^ p := hφ x x hx
    have hφx : φ x = twistLieEquiv E (embed mn) :=
      ((twistLieEquiv E).apply_symm_apply (φ x)).symm
    rw [hφx] at hy
    change (twistDer E (embed mn)).toLinearMap = (twistDer E (embed mn)).toLinearMap ^ p at hy
    rw [twistDer_pow_char E p] at hy
    exact (twistDer_injective E (Derivation.ext fun a => LinearMap.congr_fun hy a)).symm
  let poly : (E.L)[X] := X ^ p - X
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hdeg_lt : (X : (E.L)[X]).degree < (X ^ p : (E.L)[X]).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast hp_prime.one_lt
  have hpoly_deg : poly.natDegree = p := by
    apply natDegree_eq_of_degree_eq_some
    change (X ^ p - X : (E.L)[X]).degree = p
    rw [degree_sub_eq_left_of_degree_lt hdeg_lt, degree_X_pow]
  have hpoly_ne : poly ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hpoly_deg; omega
  have hsub : Finset.univ.image embed ⊆ poly.roots.toFinset := by
    intro z hz
    obtain ⟨mn, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def]
    simp [poly, hembed_pow mn]
  have hcard1 : p * p = (Finset.univ.image embed).card := by
    rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ, Fintype.card_prod,
      ZMod.card]
  have hcard2 : (Finset.univ.image embed).card ≤ p := by
    calc (Finset.univ.image embed).card
        ≤ poly.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := card_roots' poly
      _ = p := hpoly_deg
  nlinarith
end TwistedLie3

end OMA.P_mo_458595

/-- For every finite field `K`, the split rank-2 torus `𝔾_{m, K}^2` and the Weil-restricted
rank-2 torus `Res_{L/K}(𝔾_{m, L})` (for a quadratic Galois extension `L / K`) are reductive
algebraic groups over `K` with isomorphic `K`-Lie algebras, but non-isomorphic restricted
`K`-Lie algebras. -/

theorem OMA.solution : type_of% @OMA.S_mo_458595.main := by
  intro K _ _
  obtain ⟨E⟩ := OMA.P_mo_458595.exists_quadExt K
  exact ⟨OMA.P_mo_458595.splitTorus K, OMA.P_mo_458595.twistTorus E,
    OMA.P_mo_458595.splitTorus_isReductive K,
    OMA.P_mo_458595.twistTorus_isReductive E,
    ⟨OMA.P_mo_458595.lieIso E⟩,
    OMA.P_mo_458595.not_exists_restrictedLieEquiv E⟩
