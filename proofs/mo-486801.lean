import OMAStatements.S_mo_486801
import Mathlib

/-!
# Proof of MO 486801: Common 3-dimensional isotropic subspace for three skewforms on C^6

This file proves `OMA.S_mo_486801.main`: given three alternating bilinear forms
`α₀, α₁, α₂` on `ℂ⁶`, there exists a 3-dimensional subspace `U ≤ ℂ⁶` that is
simultaneously isotropic for all three forms.

## Attribution and Proof Outline

This result is the `n = 6, k = 3` case of the theorem of Joe Buhler, Ranee Gupta,
and Joe Harris (1987), *Isotropic subspaces for skewforms and maximal abelian subgroups
of p-groups*, J. Algebra 108 (1987), 269-279, posed on MathOverflow 486801 and
formalized in upstream `statements/mo-486801.lean` (`@aklingspor`).

We give a self-contained elementary linear-algebra and compactness proof:
1. Any alternating bilinear form on a finite-dimensional `ℂ`-vector space has even rank,
   so every singular `6 × 6` skew-symmetric matrix has kernel of dimension at least 2.
2. For an invertible `A₁` and skew-symmetric `A₂`, every eigenvalue `λ` of `T = A₁⁻¹ A₂`
   has geometric (hence algebraic) multiplicity at least 2.
3. Along the 1-parameter family `A_k(t) = (1 - t) A_k + t B_k` interpolating to the
   standard block-diagonal pair `B₁ = diag(J, J, J)`, `B₂ = diag(J, 2J, 3J)`, the
   polynomial `F(t, X) = det(X • A₁(t) - A₂(t))` has coprime `X`-derivatives `∂_X F`
   and `∂_X² F` over `FractionRing ℂ[t]`, hence no root of multiplicity `≥ 3` for all
   but finitely many `t`. Thus for a sequence `t_n → 0`, `A₁(t_n)` is invertible and
   `F(t_n, X)` has 3 distinct roots `λ₀, λ₁, λ₂`.
4. The three 2-dimensional eigenspaces `E₀, E₁, E₂` of `T(t_n)` are mutually orthogonal
   for both `A₁(t_n)` and `A₂(t_n)`. Choosing one nonzero vector from each `E_k` that
   also kills the three `2 × 2` cross-blocks of `A₃` reduces to finding a nonzero
   eigenvector of a single `2 × 2` complex matrix (or picking kernel vectors if any
   cross-block is singular).
5. Applying 3-vector Gram-Schmidt in `EuclideanSpace ℂ (Fin 6)` yields orthonormal
   isotropic 3-frames for `t_n → 0`; compactness of the unit sphere passes to a limit
   orthonormal 3-frame spanning a 3-dimensional subspace isotropic for `(α₀, α₁, α₂)`.
-/

namespace OMA.P_mo_486801

open Matrix Polynomial Filter
open scoped BigOperators Topology

abbrev V6 := Fin 6 → ℂ
abbrev M6 := Matrix (Fin 6) (Fin 6) ℂ
abbrev E6 := EuclideanSpace ℂ (Fin 6)

/-! ## Section 1: Skew-symmetric matrices and even rank -/

/-- Matrix associated to a bilinear form on `Fin 6 → ℂ`. -/
def bilinMatrix (B : V6 →ₗ[ℂ] V6 →ₗ[ℂ] ℂ) : M6 :=
  Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1)

lemma bilinMatrix_apply (B : V6 →ₗ[ℂ] V6 →ₗ[ℂ] ℂ) (i j : Fin 6) :
    bilinMatrix B i j = B (Pi.single i 1) (Pi.single j 1) := rfl

lemma bilin_eq_dotProduct (B : V6 →ₗ[ℂ] V6 →ₗ[ℂ] ℂ) (u w : V6) :
    B u w = dotProduct u ((bilinMatrix B).mulVec w) := by
  have hu : u = ∑ i : Fin 6, u i • Pi.single i (1 : ℂ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hw : w = ∑ j : Fin 6, w j • Pi.single j (1 : ℂ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu, hw]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, bilinMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bilin_skew_of_alt {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (halt : ∀ v, B v v = 0) (u w : V) :
    B u w = -B w u := by
  have h := halt (u + w)
  simp only [map_add, LinearMap.add_apply, halt u, halt w, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

lemma bilinMatrix_transpose (B : V6 →ₗ[ℂ] V6 →ₗ[ℂ] ℂ) (halt : ∀ v, B v v = 0) :
    (bilinMatrix B)ᵀ = -(bilinMatrix B) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, bilinMatrix_apply]
  exact bilin_skew_of_alt B halt (Pi.single j 1) (Pi.single i 1)

lemma dotProduct_mulVec_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u w : Fin n → ℂ) :
    dotProduct u (M.mulVec w) = dotProduct w (Mᵀ.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma dotProduct_mulVec_self_eq_zero {M : M6} (hskew : Mᵀ = -M) (u : V6) :
    dotProduct u (M.mulVec u) = 0 := by
  have h1 : dotProduct u (M.mulVec u) = dotProduct u (Mᵀ.mulVec u) :=
    dotProduct_mulVec_transpose M u u
  rw [hskew, Matrix.neg_mulVec, dotProduct_neg] at h1
  have h2 : (2 : ℂ) * dotProduct u (M.mulVec u) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma dotProduct_mulVec_skew {M : M6} (hskew : Mᵀ = -M) (u w : V6) :
    dotProduct u (M.mulVec w) = -dotProduct w (M.mulVec u) := by
  rw [dotProduct_mulVec_transpose M u w, hskew, Matrix.neg_mulVec, dotProduct_neg]

/-- Every alternating bilinear form on a finite-dimensional `ℂ`-vector space has even rank,
stated as `Even (finrank V - finrank (ker B))`. -/
lemma even_rank_of_alt :
    ∀ n : ℕ, ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ), (∀ v, B v v = 0) →
      Even (Module.finrank ℂ V - Module.finrank ℂ (LinearMap.ker B)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hdim B halt
    by_cases hB : B = 0
    · subst hB
      have hker : LinearMap.ker (0 : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) = ⊤ := LinearMap.ker_zero
      rw [hker, finrank_top, Nat.sub_self]
      exact ⟨0, rfl⟩
    · have hex : ∃ u w : V, B u w ≠ 0 := by
        by_contra h
        push Not at h
        apply hB
        ext u w
        exact h u w
      rcases hex with ⟨u, v, huv⟩
      have hvu : B v u = -B u v := bilin_skew_of_alt B halt v u
      let W : Submodule ℂ V := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
      let P : Submodule ℂ V := Submodule.span ℂ ({u, v} : Set V)
      have hdisj : Disjoint P W := by
        rw [Submodule.disjoint_def]
        intro x hxP hxW
        rw [Submodule.mem_span_pair] at hxP
        rcases hxP with ⟨a, b, rfl⟩
        rcases hxW with ⟨hux, hvx⟩
        have hux' : B u (a • u + b • v) = 0 := hux
        have hvx' : B v (a • u + b • v) = 0 := hvx
        simp only [map_add, map_smul, halt u, halt v, smul_eq_mul,
          mul_zero, zero_add, add_zero] at hux' hvx'
        have hb : b = 0 := (mul_eq_zero.mp hux').resolve_right huv
        have ha : a = 0 := (mul_eq_zero.mp hvx').resolve_right (by rw [hvu]; exact neg_ne_zero.mpr huv)
        rw [ha, hb, zero_smul, zero_smul, add_zero]
      have hsup : P ⊔ W = ⊤ := by
        rw [eq_top_iff]
        intro x _
        let c₁ : ℂ := -(B v x) / B u v
        let c₂ : ℂ := B u x / B u v
        let y : V := x - c₁ • u - c₂ • v
        have hyW : y ∈ W := by
          refine ⟨?_, ?_⟩
          · change B u y = 0
            simp only [y, map_sub, map_smul, halt u, smul_eq_mul, mul_zero, sub_zero, c₂]
            rw [div_mul_cancel₀ _ huv, sub_self]
          · change B v y = 0
            simp only [y, map_sub, map_smul, halt v, smul_eq_mul, mul_zero, sub_zero, hvu, c₁]
            field_simp [huv]
            ring
        have hP : c₁ • u + c₂ • v ∈ P := by
          rw [Submodule.mem_span_pair]
          exact ⟨c₁, c₂, rfl⟩
        have hxeq : x = (c₁ • u + c₂ • v) + y := by
          simp only [y]; abel
        rw [hxeq]
        exact Submodule.add_mem_sup hP hyW
      have hPdim : Module.finrank ℂ P = 2 := by
        have hli : LinearIndependent ℂ ![u, v] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have h1 : B u (∑ i, g i • ![u, v] i) = 0 := by rw [hg, map_zero]
          have h2 : B v (∑ i, g i • ![u, v] i) = 0 := by rw [hg, map_zero]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            map_add, map_smul, halt u, halt v, smul_eq_mul, mul_zero, zero_add, add_zero] at h1 h2
          have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right huv
          have hg0 : g 0 = 0 := (mul_eq_zero.mp h2).resolve_right (by rw [hvu]; exact neg_ne_zero.mpr huv)
          intro i; fin_cases i <;> assumption
        have hspan : Submodule.span ℂ (Set.range ![u, v]) = P := by
          congr 1; ext z; simp [or_comm]
        rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
      have hWdim : Module.finrank ℂ W + 2 = n := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq P W
        rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hPdim, hdim] at h
        omega
      let B_W : W →ₗ[ℂ] W →ₗ[ℂ] ℂ :=
        LinearMap.mk₂ ℂ (fun x y => B x.1 y.1)
          (fun x₁ x₂ y => by simp)
          (fun c x y => by simp)
          (fun x y₁ y₂ => by simp)
          (fun c x y => by simp)
      have haltW : ∀ x : W, B_W x x = 0 := fun x => halt x.1
      have hker_le : LinearMap.ker B ≤ W := by
        intro x hx
        rw [LinearMap.mem_ker] at hx
        refine ⟨?_, ?_⟩
        · change B u x = 0
          rw [bilin_skew_of_alt B halt u x, hx]; simp
        · change B v x = 0
          rw [bilin_skew_of_alt B halt v x, hx]; simp
      have hker_eq : (LinearMap.ker B_W).map W.subtype = LinearMap.ker B := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨y, hyW⟩, hyker, rfl⟩
          apply LinearMap.ext; intro z
          have hz : z ∈ P ⊔ W := by rw [hsup]; trivial
          rcases Submodule.mem_sup.mp hz with ⟨p, hp, w, hw, rfl⟩
          rw [map_add, LinearMap.zero_apply]
          have hpw : B y p = 0 := by
            rw [Submodule.mem_span_pair] at hp
            rcases hp with ⟨a, b, rfl⟩
            rw [map_add, map_smul, map_smul, bilin_skew_of_alt B halt y u,
                bilin_skew_of_alt B halt y v]
            have h1 : B u y = 0 := hyW.1
            have h2 : B v y = 0 := hyW.2
            simp [h1, h2]
          have hww : B y w = 0 := by
            have h := LinearMap.congr_fun hyker ⟨w, hw⟩
            simpa [B_W] using h
          simp [hpw, hww]
        · intro hx
          refine ⟨⟨x, hker_le hx⟩, ?_, rfl⟩
          apply LinearMap.ext; intro ⟨w, hw⟩
          have h := LinearMap.congr_fun hx w
          simpa [B_W] using h
      have hker_dim : Module.finrank ℂ (LinearMap.ker B_W) = Module.finrank ℂ (LinearMap.ker B) := by
        rw [← hker_eq]
        exact (Submodule.equivMapOfInjective W.subtype W.injective_subtype (LinearMap.ker B_W)).finrank_eq
      have hker_le_W : Module.finrank ℂ (LinearMap.ker B_W) ≤ Module.finrank ℂ W :=
        Submodule.finrank_le _
      have hih := ih (Module.finrank ℂ W) (by omega) W rfl B_W haltW
      rw [hdim, ← hker_dim]
      have hsub : n - Module.finrank ℂ (LinearMap.ker B_W) =
          (Module.finrank ℂ W - Module.finrank ℂ (LinearMap.ker B_W)) + 2 := by omega
      rw [hsub]
      exact hih.add (by decide)

/-- A singular `n × n` matrix over `ℂ` has nontrivial kernel. -/
lemma exists_ne_zero_mulVec_eq_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hdet : S.det = 0) :
    ∃ u : Fin n → ℂ, u ≠ 0 ∧ S.mulVec u = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective S.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    exact h u hu0 hu
  have hbij : Function.Bijective S.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective S.mulVecLin hbij
  have heq : S * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
      Matrix.toLin'_one, LinearMap.id_apply]
    exact e.apply_symm_apply v
  have hunit : IsUnit S.det :=
    isUnit_iff_exists_inv.mpr ⟨(LinearMap.toMatrix' e.symm.toLinearMap).det,
      by rw [← Matrix.det_mul, heq, Matrix.det_one]⟩
  exact hunit.ne_zero hdet

/-- Every singular `6 × 6` skew-symmetric matrix over `ℂ` has kernel of dimension at least 2. -/
lemma finrank_ker_ge_two_of_det_eq_zero {S : M6} (hskew : Sᵀ = -S) (hdet : S.det = 0) :
    2 ≤ Module.finrank ℂ (LinearMap.ker S.mulVecLin) := by
  let B : V6 →ₗ[ℂ] V6 →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun u w => dotProduct u (S.mulVec w))
      (fun u₁ u₂ w => by simp [add_dotProduct])
      (fun c u w => by simp [smul_dotProduct])
      (fun u w₁ w₂ => by simp [Matrix.mulVec_add, dotProduct_add])
      (fun c u w => by simp [Matrix.mulVec_smul, dotProduct_smul])
  have halt : ∀ u, B u u = 0 := fun u => dotProduct_mulVec_self_eq_zero hskew u
  have hker_eq : LinearMap.ker B = LinearMap.ker S.mulVecLin := by
    ext u
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      ext i
      have hi : dotProduct (Pi.single i 1) (S.mulVec u) = 0 := by
        rw [dotProduct_mulVec_skew hskew]
        have h0 := LinearMap.congr_fun h (Pi.single i 1)
        simpa [B] using congrArg Neg.neg h0
      simpa [Matrix.mulVecLin_apply, single_dotProduct] using hi
    · intro h
      apply LinearMap.ext; intro w
      change dotProduct u (S.mulVec w) = 0
      rw [dotProduct_mulVec_skew hskew, show S.mulVec u = 0 from h, dotProduct_zero, neg_zero]
  set m := Module.finrank ℂ (LinearMap.ker S.mulVecLin)
  have heven : Even (6 - m) := by
    have h := even_rank_of_alt 6 V6 (by simp) B halt
    rw [Module.finrank_fin_fun, hker_eq] at h
    exact h
  have hpos : 0 < m := by
    rcases exists_ne_zero_mulVec_eq_zero hdet with ⟨u, hu0, huS⟩
    by_contra h0
    have hbot : LinearMap.ker S.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hmem : u ∈ LinearMap.ker S.mulVecLin := huS
    rw [hbot, Submodule.mem_bot] at hmem
    exact hu0 hmem
  have hle : m ≤ 6 := by
    have := Submodule.finrank_le (LinearMap.ker S.mulVecLin)
    simpa [Module.finrank_fin_fun] using this
  rcases heven with ⟨k, hk⟩
  omega

/-! ## Section 2: Multiplicity ≥ 2 for eigenvalues of `A₁⁻¹ A₂` -/

/-- If `T : M6` has a 2-dimensional `μ`-eigenspace, then `(X - C μ)^2 ∣ T.charpoly`. -/
lemma sq_dvd_charpoly_of_finrank_ker_ge_two (T : M6) (μ : ℂ)
    (hdim : 2 ≤ Module.finrank ℂ (LinearMap.ker (T.mulVecLin - μ • LinearMap.id))) :
    (X - C μ) ^ 2 ∣ T.charpoly := by
  let K := LinearMap.ker (T.mulVecLin - μ • LinearMap.id)
  let bK := Module.finBasis ℂ K
  have hcard : 2 ≤ Module.finrank ℂ K := hdim
  let i0 : Fin (Module.finrank ℂ K) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℂ K) := ⟨1, by omega⟩
  let v : Fin 2 → V6 := ![(bK i0).1, (bK i1).1]
  have hv_mem : ∀ k : Fin 2, v k ∈ K := by
    intro k; fin_cases k <;> exact (bK _).2
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgK : g 0 • bK i0 + g 1 • bK i1 = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_two, v] using hg
    have hi01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
    have hsum : ∑ j : Fin (Module.finrank ℂ K),
        (if j = i0 then g 0 else if j = i1 then g 1 else 0) • bK j = 0 := by
      rw [Finset.sum_eq_add i0 i1 hi01]
      · simp [hi01.symm, hgK]
      · intro j _ hne; simp [hne.1, hne.2]
      · intro h; exact absurd (Finset.mem_univ i0) h
      · intro h; exact absurd (Finset.mem_univ i1) h
    have hcoeff := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hsum
    have hg0 : g 0 = 0 := by simpa using hcoeff i0
    have hg1 : g 1 = 0 := by simpa [hi01.symm] using hcoeff i1
    intro k; fin_cases k <;> assumption
  -- Split V6 = U ⊕ W where U = span (range v) has dimension 2 and W has dimension 4
  let U : Submodule ℂ V6 := Submodule.span ℂ (Set.range v)
  rcases Submodule.exists_isCompl U with ⟨W, hcompl⟩
  have hUdim : Module.finrank ℂ U = 2 := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hWdim : Module.finrank ℂ W = 4 := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hUdim, Module.finrank_fin_fun] at h
    omega
  let bU : Module.Basis (Fin 2) ℂ U := Module.Basis.span hv_li
  let bW : Module.Basis (Fin 4) ℂ W := (Module.finBasis ℂ W).reindex (finCongr hWdim)
  let b : Module.Basis (Fin 2 ⊕ Fin 4) ℂ V6 :=
    (bU.prod bW).map (Submodule.prodEquivOfIsCompl U W hcompl)
  have hb_inl : ∀ k : Fin 2, b (Sum.inl k) = v k := by
    intro k
    rw [Module.Basis.map_apply]
    have hprod : (bU.prod bW) (Sum.inl k) = (bU k, 0) :=
      Prod.ext (Module.Basis.prod_apply_inl_fst bU bW k) (Module.Basis.prod_apply_inl_snd bU bW k)
    rw [hprod]
    change (U.subtype.coprod W.subtype) (bU k, 0) = v k
    simp only [LinearMap.coprod_apply, Submodule.coe_subtype, map_zero, add_zero, bU]
    exact congrArg Subtype.val (Module.Basis.span_apply hv_li k)
  have hb_eig : ∀ k : Fin 2, T.mulVec (b (Sum.inl k)) = μ • b (Sum.inl k) := by
    intro k
    rw [hb_inl k]
    have hm := hv_mem k
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Matrix.mulVecLin_apply, sub_eq_zero] at hm
    exact hm
  let M : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℂ := LinearMap.toMatrix b b T.mulVecLin
  have hchar : T.charpoly = M.charpoly := by
    rw [← Matrix.charpoly_mulVecLin T, ← LinearMap.charpoly_toMatrix T.mulVecLin b]
  rw [hchar]
  have hM_tl : M.toBlocks₁₁ = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, M, LinearMap.toMatrix_apply,
      Matrix.mulVecLin_apply]
    rw [hb_eig j, map_smul, Finsupp.smul_apply, b.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (Sum.inl i : Fin 2 ⊕ Fin 4) ≠ Sum.inl j := by simp [hij]
      simp [hij, Finsupp.single_eq_of_ne hne]
  have hM_bl : M.toBlocks₂₁ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, M, LinearMap.toMatrix_apply,
      Matrix.mulVecLin_apply, Matrix.zero_apply]
    rw [hb_eig j, map_smul, Finsupp.smul_apply, b.repr_self]
    have hne : (Sum.inr i : Fin 2 ⊕ Fin 4) ≠ Sum.inl j := Sum.inr_ne_inl
    simp [Finsupp.single_eq_of_ne hne]
  have hM_block : M = Matrix.fromBlocks (μ • 1) M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    rw [← hM_tl, ← hM_bl, Matrix.fromBlocks_toBlocks]
  have hCM : M.charmatrix = Matrix.fromBlocks
      ((X - C μ) • (1 : Matrix (Fin 2) (Fin 2) ℂ[X]))
      (-M.toBlocks₁₂.map C)
      0
      (M.toBlocks₂₂.charmatrix) := by
    rw [Matrix.charmatrix, hM_block]
    apply Matrix.ext
    rintro (i | i) (j | j)
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.inl.injEq]
      split_ifs <;> simp [sub_eq_add_neg]
    · simp [Matrix.scalar_apply, Matrix.fromBlocks_apply₁₂]
    · simp [Matrix.scalar_apply, Matrix.fromBlocks_apply₂₁]
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.charmatrix, Sum.inr.injEq]
      rfl
  rw [Matrix.charpoly, hCM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_one, mul_one]
  exact dvd_mul_right _ _

/-- Determinant polynomial `det (X • A₁ - A₂)` equals `C (det A₁) * (A₁⁻¹ * A₂).charpoly`. -/
lemma det_pencil_eq_charpoly {A₁ A₂ : M6} (hdet : A₁.det ≠ 0) :
    (Matrix.scalar (Fin 6) X * C.mapMatrix A₁ - C.mapMatrix A₂).det =
      C A₁.det * (A₁⁻¹ * A₂).charpoly := by
  have hA1 : A₁ * A₁⁻¹ = 1 := Matrix.mul_nonsing_inv A₁ (isUnit_iff_ne_zero.mpr hdet)
  have hmul : C.mapMatrix A₁ * C.mapMatrix (A₁⁻¹ * A₂) = C.mapMatrix A₂ := by
    rw [← map_mul (C.mapMatrix : M6 →+* Matrix (Fin 6) (Fin 6) ℂ[X]),
        ← Matrix.mul_assoc, hA1, Matrix.one_mul]
  have hcomm : Matrix.scalar (Fin 6) X * C.mapMatrix A₁ =
      C.mapMatrix A₁ * Matrix.scalar (Fin 6) X := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_comm _ _
  have hfac : Matrix.scalar (Fin 6) X * C.mapMatrix A₁ - C.mapMatrix A₂ =
      C.mapMatrix A₁ * (A₁⁻¹ * A₂).charmatrix := by
    rw [Matrix.charmatrix, Matrix.mul_sub, hmul, hcomm]
  rw [hfac, Matrix.det_mul, ← RingHom.map_det, Matrix.charpoly]

/-- If `A₁, A₂` are skew-symmetric with `A₁.det ≠ 0` and `F(X) = det(X • A₁ - A₂)` has
no root of multiplicity `≥ 3`, then `F` has 3 pairwise distinct complex roots. -/
lemma exists_three_distinct_roots {A₁ A₂ : M6}
    (h1 : A₁ᵀ = -A₁) (h2 : A₂ᵀ = -A₂) (hdet : A₁.det ≠ 0)
    (hno3 : ∀ μ : ℂ, ¬ (X - C μ) ^ 3 ∣ (Matrix.scalar (Fin 6) X * C.mapMatrix A₁ - C.mapMatrix A₂).det) :
    ∃ lam : Fin 3 → ℂ, Function.Injective lam ∧
      ∀ k : Fin 3, (lam k • A₁ - A₂).det = 0 := by
  set T := A₁⁻¹ * A₂ with hT
  set P := T.charpoly with hP
  have hP_monic : P.Monic := Matrix.charpoly_monic T
  have hP_deg : P.natDegree = 6 := by simp [P, Matrix.charpoly_natDegree_eq_dim]
  have hF_eq := det_pencil_eq_charpoly hdet (A₂ := A₂)
  have hroot_ge2 : ∀ r ∈ P.roots, 2 ≤ P.rootMultiplicity r := by
    intro r hr
    have hP0 : P.IsRoot r := (Polynomial.mem_roots hP_monic.ne_zero).mp hr
    have hdetT : (r • (1 : M6) - T).det = 0 := by
      have h1' : ((Polynomial.evalRingHom r).mapMatrix T.charmatrix).det = 0 := by
        rw [← RingHom.map_det]
        exact hP0
      have h2' : (Polynomial.evalRingHom r).mapMatrix T.charmatrix = r • (1 : M6) - T := by
        apply Matrix.ext; intro i j
        simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> simp
      rwa [h2'] at h1'
    have hdetS : (r • A₁ - A₂).det = 0 := by
      have hA1 : A₁ * A₁⁻¹ = 1 := Matrix.mul_nonsing_inv A₁ (isUnit_iff_ne_zero.mpr hdet)
      have hfac : r • A₁ - A₂ = A₁ * (r • (1 : M6) - T) := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hA1,
            Matrix.one_mul]
      rw [hfac, Matrix.det_mul, hdetT, mul_zero]
    have hS_skew : (r • A₁ - A₂)ᵀ = -(r • A₁ - A₂) := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, h1, h2]; module
    have hkerS := finrank_ker_ge_two_of_det_eq_zero hS_skew hdetS
    have hker_eq : LinearMap.ker (T.mulVecLin - r • LinearMap.id) =
        LinearMap.ker (r • A₁ - A₂).mulVecLin := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Matrix.mulVecLin_apply, sub_eq_zero]
      have hA1 : A₁ * A₁⁻¹ = 1 := Matrix.mul_nonsing_inv A₁ (isUnit_iff_ne_zero.mpr hdet)
      have hA1' : A₁⁻¹ * A₁ = 1 := Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr hdet)
      constructor
      · intro hv
        have : A₂.mulVec v = (r • A₁).mulVec v := by
          calc A₂.mulVec v = (A₁ * T).mulVec v := by rw [← Matrix.mul_assoc, hA1, Matrix.one_mul]
            _ = A₁.mulVec (T.mulVec v) := by rw [Matrix.mulVec_mulVec]
            _ = A₁.mulVec (r • v) := by rw [hv]
            _ = (r • A₁).mulVec v := by rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
        rw [Matrix.sub_mulVec, this, sub_self]
      · intro hv
        have hsub : (r • A₁).mulVec v = A₂.mulVec v := sub_eq_zero.mp (by rwa [Matrix.sub_mulVec] at hv)
        calc T.mulVec v = A₁⁻¹.mulVec (A₂.mulVec v) := by rw [Matrix.mulVec_mulVec]
          _ = A₁⁻¹.mulVec ((r • A₁).mulVec v) := by rw [← hsub]
          _ = r • (A₁⁻¹ * A₁).mulVec v := by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          _ = r • v := by rw [hA1', Matrix.one_mulVec]
    have hdvd : (X - C r) ^ 2 ∣ P :=
      sq_dvd_charpoly_of_finrank_ker_ge_two T r (by rwa [hker_eq])
    exact (Polynomial.le_rootMultiplicity_iff hP_monic.ne_zero).mpr hdvd
  have hroot_le2 : ∀ r ∈ P.roots, P.rootMultiplicity r ≤ 2 := by
    intro r _
    by_contra hlt
    have hge3 : 3 ≤ P.rootMultiplicity r := by omega
    have hdvdP : (X - C r) ^ 3 ∣ P :=
      (Polynomial.le_rootMultiplicity_iff hP_monic.ne_zero).mp hge3
    have hdvdF : (X - C r) ^ 3 ∣ (Matrix.scalar (Fin 6) X * C.mapMatrix A₁ - C.mapMatrix A₂).det := by
      rcases hdvdP with ⟨Q, hQ⟩
      refine ⟨C A₁.det * Q, ?_⟩
      rw [hF_eq, ← hT, ← hP, hQ]
      ring
    exact hno3 r hdvdF
  have hcard_roots : P.roots.card = 6 := by
    rw [← hP_deg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  let S : Finset ℂ := P.roots.toFinset
  have hsum : ∑ r ∈ S, P.roots.count r = 6 := by
    rw [← hcard_roots, Multiset.toFinset_sum_count_eq]
  have hcount : ∀ r ∈ S, P.roots.count r = 2 := by
    intro r hr
    have hrm : r ∈ P.roots := Multiset.mem_toFinset.mp hr
    rw [Polynomial.count_roots]
    have h1' := hroot_ge2 r hrm
    have h2' := hroot_le2 r hrm
    omega
  have hScard : S.card = 3 := by
    have h1' : ∑ r ∈ S, P.roots.count r = 2 * S.card := by
      rw [Finset.sum_congr rfl hcount, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  let e : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
  refine ⟨fun k => (e k).1, ?_, ?_⟩
  · intro a b hab
    exact e.injective (Subtype.ext hab)
  · intro k
    have hr : (e k).1 ∈ P.roots := Multiset.mem_toFinset.mp (e k).2
    have hP0 : P.IsRoot (e k).1 := (Polynomial.mem_roots hP_monic.ne_zero).mp hr
    have hF0 : ((Matrix.scalar (Fin 6) X * C.mapMatrix A₁ - C.mapMatrix A₂).det).eval (e k).1 = 0 := by
      rw [hF_eq, Polynomial.eval_mul, hP0, mul_zero]
    have heval : (Polynomial.evalRingHom (e k).1).mapMatrix
        (Matrix.scalar (Fin 6) X * C.mapMatrix A₁ - C.mapMatrix A₂) =
        (e k).1 • A₁ - A₂ := by
      apply Matrix.ext; intro i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [← heval, ← RingHom.map_det]
    exact hF0

/-! ## Section 3: Perturbation along `(1 - t) A + t B` -/

/-- Block reindexing `Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6`. -/
def blockEquiv : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl 0) => 2
    | Sum.inr (Sum.inl 1) => 3
    | Sum.inr (Sum.inr 0) => 4
    | Sum.inr (Sum.inr 1) => 5
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr (Sum.inl 0)
    | 3 => Sum.inr (Sum.inl 1)
    | 4 => Sum.inr (Sum.inr 0)
    | 5 => Sum.inr (Sum.inr 1)
  left_inv x := by rcases x with i | (i | i) <;> fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Standard `2 × 2` symplectic matrix `J`. -/
def J2 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := ![![0, 1], ![-1, 0]]

lemma det_J2 (R : Type*) [CommRing R] : (J2 R).det = 1 := by
  rw [Matrix.det_fin_two]; simp [J2]

/-- Standard `6 × 6` block-diagonal skew-symmetric reference matrix `B₁ = diag(J, J, J)`. -/
def refB1 : M6 :=
  Matrix.of fun i j =>
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) ∨ (i.val = 4 ∧ j.val = 5) then 1
    else if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 2) ∨ (i.val = 5 ∧ j.val = 4) then -1
    else 0

/-- Standard `6 × 6` block-diagonal skew-symmetric reference matrix `B₂ = diag(J, 2J, 3J)`. -/
def refB2 : M6 :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 1 then 1
    else if i.val = 1 ∧ j.val = 0 then -1
    else if i.val = 2 ∧ j.val = 3 then 2
    else if i.val = 3 ∧ j.val = 2 then -2
    else if i.val = 4 ∧ j.val = 5 then 3
    else if i.val = 5 ∧ j.val = 4 then -3
    else 0

lemma refB1_skew : refB1ᵀ = -refB1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [refB1]

lemma refB2_skew : refB2ᵀ = -refB2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [refB2]

lemma refB1_det : refB1.det = 1 := by
  have hsub : refB1.submatrix blockEquiv blockEquiv =
      Matrix.fromBlocks (J2 ℂ) 0 0 (Matrix.fromBlocks (J2 ℂ) 0 0 (J2 ℂ)) := by
    apply Matrix.ext
    rintro (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
      simp [blockEquiv, refB1, J2, Matrix.fromBlocks]
  rw [← Matrix.det_reindex_self blockEquiv.symm refB1]
  change (refB1.submatrix blockEquiv blockEquiv).det = 1
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, det_J2, mul_one, mul_one]

/-- Scaled `2 × 2` symplectic matrix `p • J` over `ℂ[X]`. -/
noncomputable def sJ2 (p : ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ[X] := ![![0, p], ![-p, 0]]

lemma det_sJ2 (p : ℂ[X]) : (sJ2 p).det = p ^ 2 := by
  rw [Matrix.det_fin_two]; simp [sJ2]; ring

lemma ref_pencil_det :
    (Matrix.scalar (Fin 6) X * C.mapMatrix refB1 - C.mapMatrix refB2).det =
      ((X - C (1 : ℂ)) * (X - C 2) * (X - C 3)) ^ 2 := by
  set M := Matrix.scalar (Fin 6) X * C.mapMatrix refB1 - C.mapMatrix refB2
  have hsub : M.submatrix blockEquiv blockEquiv =
      Matrix.fromBlocks (sJ2 (X - C (1 : ℂ))) 0 0
        (Matrix.fromBlocks (sJ2 (X - C (2 : ℂ))) 0 0 (sJ2 (X - C (3 : ℂ)))) := by
    apply Matrix.ext
    rintro (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
      simp [M, blockEquiv, refB1, refB2, sJ2, Matrix.fromBlocks, Matrix.mul_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, Fin.sum_univ_six, sub_eq_add_neg] <;> ring
  rw [← Matrix.det_reindex_self blockEquiv.symm M]
  change (M.submatrix blockEquiv blockEquiv).det = _
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
      det_sJ2, det_sJ2, det_sJ2]
  ring

/-- The derivative and second derivative of `((X - 1)(X - 2)(X - 3))^2` are coprime in `ℂ[X]`. -/
lemma ref_poly_deriv_coprime :
    IsCoprime
      ((((X - C (1 : ℂ)) * (X - C 2) * (X - C 3)) ^ 2).derivative)
      ((((X - C (1 : ℂ)) * (X - C 2) * (X - C 3)) ^ 2).derivative.derivative) := by
  set q : ℂ[X] := (X - C 1) * (X - C 2) * (X - C 3)
  set P1 : ℂ[X] := (q ^ 2).derivative
  set P2 : ℂ[X] := P1.derivative
  have hP1 : P1 = C 2 * q * q.derivative := by
    simp [P1, Polynomial.derivative_pow]
  have hP2 : P2 = C 2 * q.derivative ^ 2 + C 2 * q * q.derivative.derivative := by
    simp [P2, hP1, Polynomial.derivative_mul]; ring
  have hq' : q.derivative = (X - C 2) * (X - C 3) + (X - C 1) * (X - C 3) + (X - C 1) * (X - C 2) := by
    simp only [q, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
    ring
  have hq'' : q.derivative.derivative = C 6 * X - C 12 := by
    rw [hq']
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
    have h6 : (C 6 : ℂ[X]) = 6 := rfl
    have h12 : (C 12 : ℂ[X]) = 12 := rfl
    have h1 : (C 1 : ℂ[X]) = 1 := rfl
    have h2 : (C 2 : ℂ[X]) = 2 := rfl
    have h3 : (C 3 : ℂ[X]) = 3 := rfl
    rw [h6, h12, h1, h2, h3]
    ring
  have hno_common : ∀ r : ℂ, ¬ (P1.eval r = 0 ∧ P2.eval r = 0) := by
    intro r ⟨h1, h2⟩
    have h1' : (2 : ℂ) * q.eval r * q.derivative.eval r = 0 := by
      simpa [hP1] using h1
    have h2' : (2 : ℂ) * (q.derivative.eval r) ^ 2 + 2 * q.eval r * q.derivative.derivative.eval r = 0 := by
      simpa [hP2] using h2
    have hq_ev : q.eval r = (r - 1) * (r - 2) * (r - 3) := by simp [q]
    have hq'_ev : q.derivative.eval r = (r - 2) * (r - 3) + (r - 1) * (r - 3) + (r - 1) * (r - 2) := by
      rw [hq']; simp
    have hq''_ev : q.derivative.derivative.eval r = 6 * r - 12 := by
      rw [hq'']; simp
    rcases mul_eq_zero.mp h1' with h2q | hq'0
    · have hq0 : q.eval r = 0 := (mul_eq_zero.mp h2q).resolve_left (by norm_num)
      rw [hq0, mul_zero, zero_mul, add_zero] at h2'
      have hq'0' : q.derivative.eval r = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp h2').resolve_left (by norm_num))
      rw [hq_ev] at hq0
      rw [hq'_ev] at hq'0'
      rcases mul_eq_zero.mp hq0 with h12 | hr3
      · rcases mul_eq_zero.mp h12 with hr1 | hr2
        · have : r = 1 := sub_eq_zero.mp hr1; subst this; norm_num at hq'0'
        · have : r = 2 := sub_eq_zero.mp hr2; subst this; norm_num at hq'0'
      · have : r = 3 := sub_eq_zero.mp hr3; subst this; norm_num at hq'0'
    · rw [hq'0, zero_pow (by norm_num), mul_zero, zero_add] at h2'
      rcases mul_eq_zero.mp h2' with h2q | hq''0
      · have hq0 : q.eval r = 0 := (mul_eq_zero.mp h2q).resolve_left (by norm_num)
        rw [hq_ev] at hq0
        rw [hq'_ev] at hq'0
        rcases mul_eq_zero.mp hq0 with h12 | hr3
        · rcases mul_eq_zero.mp h12 with hr1 | hr2
          · have : r = 1 := sub_eq_zero.mp hr1; subst this; norm_num at hq'0
          · have : r = 2 := sub_eq_zero.mp hr2; subst this; norm_num at hq'0
        · have : r = 3 := sub_eq_zero.mp hr3; subst this; norm_num at hq'0
      · rw [hq''_ev] at hq''0
        have hr2 : r = 2 := by linear_combination hq''0 / 6
        rw [hq'_ev, hr2] at hq'0
        norm_num at hq'0
  -- Deduce IsCoprime P1 P2 via EuclideanDomain.gcd in ℂ[X]
  let g := EuclideanDomain.gcd P1 P2
  have hg_ne : g ≠ 0 := by
    intro h0
    have h1 := EuclideanDomain.gcd_dvd_left P1 P2
    have h2 := EuclideanDomain.gcd_dvd_right P1 P2
    rw [show EuclideanDomain.gcd P1 P2 = 0 from h0, zero_dvd_iff] at h1 h2
    exact hno_common 0 ⟨by simp [h1], by simp [h2]⟩
  have hg_deg0 : g.natDegree = 0 := by
    by_contra hpos
    have hdeg_pos : 0 < g.degree := Polynomial.degree_pos_of_ne_zero_of_nonunit hg_ne (by
      intro hu; exact hpos (Polynomial.natDegree_eq_zero_of_isUnit hu))
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g (ne_of_gt hdeg_pos)
    have h1 : P1.eval r = 0 := by
      rcases EuclideanDomain.gcd_dvd_left P1 P2 with ⟨k, hk⟩
      rw [hk, Polynomial.eval_mul, hr, zero_mul]
    have h2 : P2.eval r = 0 := by
      rcases EuclideanDomain.gcd_dvd_right P1 P2 with ⟨k, hk⟩
      rw [hk, Polynomial.eval_mul, hr, zero_mul]
    exact hno_common r ⟨h1, h2⟩
  let c0 : ℂ := g.coeff 0
  have hg_eq : g = C c0 := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
  have hc_ne : c0 ≠ 0 := by
    intro h0; apply hg_ne
    rw [hg_eq, h0, map_zero]
  refine ⟨C c0⁻¹ * EuclideanDomain.gcdA P1 P2,
          C c0⁻¹ * EuclideanDomain.gcdB P1 P2, ?_⟩
  calc (C c0⁻¹ * EuclideanDomain.gcdA P1 P2) * P1 +
        (C c0⁻¹ * EuclideanDomain.gcdB P1 P2) * P2
      = C c0⁻¹ * (P1 * EuclideanDomain.gcdA P1 P2 + P2 * EuclideanDomain.gcdB P1 P2) := by
          ring
    _ = C c0⁻¹ * g := by rw [← EuclideanDomain.gcd_eq_gcd_ab P1 P2]
    _ = 1 := by
          rw [hg_eq, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]

/-- Pull out the highest power of `X - C 1` dividing every coefficient of a nonzero polynomial
in `(ℂ[X])[X]`, producing a polynomial whose specialization at `1` is nonzero. -/
lemma factor_out_X_sub_one (H : (ℂ[X])[X]) (hH : H ≠ 0) :
    ∃ (m : ℕ) (H₀ : (ℂ[X])[X]),
      H = Polynomial.C ((X - C (1 : ℂ)) ^ m) * H₀ ∧
      H₀.map (Polynomial.evalRingHom 1) ≠ 0 := by
  let measure : (ℂ[X])[X] → ℕ := fun P => ∑ k ∈ P.support, (P.coeff k).natDegree
  suffices h : ∀ N : ℕ, ∀ P : (ℂ[X])[X], P ≠ 0 → measure P ≤ N →
      ∃ (m : ℕ) (P₀ : (ℂ[X])[X]),
        P = Polynomial.C ((X - C (1 : ℂ)) ^ m) * P₀ ∧
        P₀.map (Polynomial.evalRingHom 1) ≠ 0 by
    exact h (measure H) H hH le_rfl
  intro N
  induction N with
  | zero =>
    intro P hP hle
    refine ⟨0, P, by simp, ?_⟩
    intro h0
    apply hP
    apply Polynomial.ext; intro k
    by_cases hk : k ∈ P.support
    · have hdeg : (P.coeff k).natDegree = 0 := by
        have h1 : (P.coeff k).natDegree ≤ measure P :=
          Finset.single_le_sum (f := fun j => (P.coeff j).natDegree) (fun _ _ => Nat.zero_le _) hk
        omega
      have hc : P.coeff k = C ((P.coeff k).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hev : (P.coeff k).eval 1 = 0 := by
        have := congrArg (fun Q => Q.coeff k) h0
        simpa [Polynomial.coeff_map] using this
      rw [hc, Polynomial.eval_C] at hev
      rw [hc, hev, map_zero, Polynomial.coeff_zero]
    · simp only [Polynomial.mem_support_iff, not_not] at hk
      rw [hk, Polynomial.coeff_zero]
  | succ N ih =>
    intro P hP hle
    by_cases hmap : P.map (Polynomial.evalRingHom 1) ≠ 0
    · exact ⟨0, P, by simp, hmap⟩
    · push Not at hmap
      have hdvd : ∀ k : ℕ, (X - C (1 : ℂ)) ∣ P.coeff k := by
        intro k
        rw [Polynomial.dvd_iff_isRoot]
        have := congrArg (fun Q => Q.coeff k) hmap
        simpa [Polynomial.coeff_map] using this
      let Q : (ℂ[X])[X] := ∑ k ∈ P.support, Polynomial.monomial k ((P.coeff k) / (X - C (1 : ℂ)))
      have hPQ : P = Polynomial.C (X - C (1 : ℂ)) * Q := by
        apply Polynomial.ext; intro k
        simp only [Q, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
        split_ifs with hk
        · exact (EuclideanDomain.mul_div_cancel' (Polynomial.X_sub_C_ne_zero (1 : ℂ)) (hdvd k)).symm
        · simp only [Polynomial.mem_support_iff, not_not] at hk
          rw [hk, mul_zero]
      have hQne : Q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hPQ; exact hP hPQ
      have hQsupp : Q.support ⊆ P.support := by
        intro k hk
        simp only [Polynomial.mem_support_iff] at hk ⊢
        intro h0
        apply hk
        have hck : P.coeff k = (X - C (1 : ℂ)) * Q.coeff k := by rw [hPQ, Polynomial.coeff_C_mul]
        rw [h0] at hck
        exact (mul_eq_zero.mp hck.symm).resolve_left (Polynomial.X_sub_C_ne_zero (1 : ℂ))
      have hQmeas : measure Q < measure P := by
        have hlt_one : ∃ k ∈ P.support, (Q.coeff k).natDegree < (P.coeff k).natDegree := by
          rcases P.support_nonempty.mpr hP with ⟨k, hk⟩
          refine ⟨k, hk, ?_⟩
          have hck : P.coeff k = (X - C (1 : ℂ)) * Q.coeff k := by rw [hPQ, Polynomial.coeff_C_mul]
          have hQk_ne : Q.coeff k ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hck
            exact (Polynomial.mem_support_iff.mp hk) hck
          rw [hck, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (1 : ℂ)) hQk_ne,
              Polynomial.natDegree_X_sub_C]
          omega
        have hle_all : ∀ k ∈ P.support, (Q.coeff k).natDegree ≤ (P.coeff k).natDegree := by
          intro k _
          by_cases hQk : Q.coeff k = 0
          · simp [hQk]
          · have hck : P.coeff k = (X - C (1 : ℂ)) * Q.coeff k := by rw [hPQ, Polynomial.coeff_C_mul]
            rw [hck, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (1 : ℂ)) hQk,
                Polynomial.natDegree_X_sub_C]
            omega
        calc measure Q = ∑ k ∈ Q.support, (Q.coeff k).natDegree := rfl
          _ ≤ ∑ k ∈ P.support, (Q.coeff k).natDegree :=
              Finset.sum_le_sum_of_subset_of_nonneg hQsupp (fun _ _ _ => Nat.zero_le _)
          _ < ∑ k ∈ P.support, (P.coeff k).natDegree :=
              Finset.sum_lt_sum hle_all hlt_one
      rcases ih Q hQne (by omega) with ⟨m, P₀, hQP₀, hP₀map⟩
      refine ⟨m + 1, P₀, ?_, hP₀map⟩
      rw [hPQ, hQP₀, pow_succ', map_mul, mul_assoc]

/-- Clearing denominators of a polynomial over `FractionRing ℂ[X]`. -/
lemma clear_denominators (p : (FractionRing ℂ[X])[X]) :
    ∃ (d : ℂ[X]) (P : (ℂ[X])[X]), d ≠ 0 ∧
      Polynomial.C (algebraMap ℂ[X] (FractionRing ℂ[X]) d) * p =
        P.map (algebraMap ℂ[X] (FractionRing ℂ[X])) := by
  let ι := algebraMap ℂ[X] (FractionRing ℂ[X])
  have hex : ∀ k : ℕ, ∃ (n d : ℂ[X]), d ≠ 0 ∧ p.coeff k = ι n / ι d := by
    intro k
    rcases IsFractionRing.div_surjective (A := ℂ[X]) (p.coeff k) with ⟨n, d, hd, h⟩
    exact ⟨n, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, h.symm⟩
  choose num den hden hcoeff using hex
  let D : ℂ[X] := ∏ k ∈ p.support, den k
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hden k)
  let P : (ℂ[X])[X] := ∑ k ∈ p.support,
    Polynomial.monomial k (num k * ∏ j ∈ p.support.erase k, den j)
  refine ⟨D, P, hD, ?_⟩
  apply Polynomial.ext; intro k
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, P, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rw [hcoeff k, map_mul, map_prod]
    have hD_eq : ∏ j ∈ p.support, ι (den j) = ι (den k) * ∏ j ∈ p.support.erase k, ι (den j) :=
      (Finset.mul_prod_erase p.support (fun j => ι (den j)) hk).symm
    have hden_ne : ι (den k) ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr (hden k)
    simp only [map_prod]
    change (∏ j ∈ p.support, ι (den j)) * (ι (num k) / ι (den k)) =
      ι (num k) * ∏ j ∈ p.support.erase k, ι (den j)
    rw [hD_eq]
    field_simp [hden_ne]
  · simp only [Polynomial.mem_support_iff, not_not] at hk
    rw [hk, mul_zero, map_zero]

/-- Polynomial family `A(T) = (1 - T) A + T B` over `ℂ[T]`. -/
noncomputable def interpMat (A B : M6) : Matrix (Fin 6) (Fin 6) ℂ[X] :=
  ((1 : ℂ[X]) - (Polynomial.X : ℂ[X])) • (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix A +
    (Polynomial.X : ℂ[X]) • (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix B

/-- Bivariate pencil determinant `F(T, X) = det(X • A₁(T) - A₂(T)) ∈ (ℂ[T])[X]`. -/
noncomputable def interpPencilDet (A₁ A₂ : M6) : (ℂ[X])[X] :=
  (Matrix.scalar (Fin 6) (Polynomial.X : (ℂ[X])[X]) *
      Polynomial.C.mapMatrix (interpMat A₁ refB1) -
    Polynomial.C.mapMatrix (interpMat A₂ refB2)).det

/-- Bezout certificate for `∂_X F(T, X)` and `∂_X² F(T, X)` along the interpolation. -/
lemma bezout_deriv_pencil (A₁ A₂ : M6) :
    ∃ (D : ℂ[X]) (U V : (ℂ[X])[X]), D ≠ 0 ∧
      (interpPencilDet A₁ A₂).derivative * U +
        (interpPencilDet A₁ A₂).derivative.derivative * V = Polynomial.C D := by
  let A1P := interpMat A₁ refB1
  let A2P := interpMat A₂ refB2
  let F : (ℂ[X])[X] := interpPencilDet A₁ A₂
  let P1 : (ℂ[X])[X] := F.derivative
  let P2 : (ℂ[X])[X] := P1.derivative
  have hF_one : F.map (Polynomial.evalRingHom 1) =
      ((X - C (1 : ℂ)) * (X - C 2) * (X - C 3)) ^ 2 := by
    let φ : (ℂ[X])[X] →+* ℂ[X] := Polynomial.mapRingHom (Polynomial.evalRingHom 1)
    change φ F = _
    dsimp only [F, interpPencilDet]
    rw [RingHom.map_det]
    have hm : φ.mapMatrix
        (Matrix.scalar (Fin 6) (Polynomial.X : (ℂ[X])[X]) * Polynomial.C.mapMatrix A1P -
          Polynomial.C.mapMatrix A2P) =
        Matrix.scalar (Fin 6) X * C.mapMatrix refB1 - C.mapMatrix refB2 := by
      apply Matrix.ext; intro i j
      simp [φ, A1P, A2P, interpMat, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hm, ref_pencil_det]
  have hP1_one : P1.map (Polynomial.evalRingHom 1) =
      (((X - C (1 : ℂ)) * (X - C 2) * (X - C 3)) ^ 2).derivative := by
    rw [← hF_one, Polynomial.derivative_map]
  have hP2_one : P2.map (Polynomial.evalRingHom 1) =
      (((X - C (1 : ℂ)) * (X - C 2) * (X - C 3)) ^ 2).derivative.derivative := by
    rw [← hP1_one, Polynomial.derivative_map]
  have hF_deg_le : F.natDegree ≤ 6 := by
    dsimp only [F, interpPencilDet]
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
    dsimp only [Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hunit : ((Equiv.Perm.sign σ : ℤ) : (ℂ[X])[X]).natDegree = 0 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hunit, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin 6, ((Matrix.scalar (Fin 6) (Polynomial.X : (ℂ[X])[X]) *
            Polynomial.C.mapMatrix (interpMat A₁ refB1) -
            Polynomial.C.mapMatrix (interpMat A₂ refB2)) (σ i) i).natDegree
        ≤ ∑ _i : Fin 6, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            RingHom.mapMatrix_apply, Matrix.map_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          rw [max_le_iff]
          refine ⟨(Polynomial.natDegree_mul_le).trans ?_, by simp⟩
          simp
      _ = 6 := by simp
  have hP1_deg_le : P1.natDegree ≤ 5 := by
    dsimp only [P1]
    have := Polynomial.natDegree_derivative_le F
    omega
  have hP1_one_deg : (P1.map (Polynomial.evalRingHom 1)).natDegree = 5 := by
    rw [hP1_one]
    set Q : ℂ[X] := ((X - C (1 : ℂ)) * (X - C 2) * (X - C 3)) ^ 2
    have hQ_monic : Q.Monic := by
      refine Polynomial.Monic.pow ?_ 2
      exact ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul
        (Polynomial.monic_X_sub_C _)
    have hQ_deg : Q.natDegree = 6 := by
      dsimp only [Q]
      rw [Polynomial.natDegree_pow]
      have h1' : (X - C (1 : ℂ)).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
      have h2' : (X - C (2 : ℂ)).natDegree = 1 := Polynomial.natDegree_X_sub_C 2
      have h3' : (X - C (3 : ℂ)).natDegree = 1 := Polynomial.natDegree_X_sub_C 3
      have h12 : ((X - C (1 : ℂ)) * (X - C 2)).natDegree = 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
            h1', h2']
      have h12_ne : (X - C (1 : ℂ)) * (X - C 2) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      rw [Polynomial.natDegree_mul h12_ne (Polynomial.X_sub_C_ne_zero _), h12, h3']
    have hle5 : Q.derivative.natDegree ≤ 5 := by
      have := Polynomial.natDegree_derivative_le Q
      omega
    have hc5 : Q.derivative.coeff 5 ≠ 0 := by
      rw [Polynomial.coeff_derivative]
      have hlc : Q.coeff 6 = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
      rw [show (5 + 1 : ℕ) = 6 from rfl, hlc]
      norm_num
    exact le_antisymm hle5 (Polynomial.le_natDegree_of_ne_zero hc5)
  -- Show gcd(P1, P2) in (FractionRing ℂ[T])[X] has natDegree 0
  let K := FractionRing ℂ[X]
  let ι : ℂ[X] →+* K := algebraMap ℂ[X] K
  have hι_inj : Function.Injective ι := IsFractionRing.injective ℂ[X] K
  let p1 : K[X] := P1.map ι
  let p2 : K[X] := P2.map ι
  let g : K[X] := EuclideanDomain.gcd p1 p2
  have hp1_ne : p1 ≠ 0 := by
    intro h0
    have hP10 : P1 = 0 := by
      apply Polynomial.ext; intro k
      apply hι_inj
      simpa [p1, Polynomial.coeff_map] using congrArg (fun R => R.coeff k) h0
    rw [hP10, Polynomial.map_zero, Polynomial.natDegree_zero] at hP1_one_deg
    norm_num at hP1_one_deg
  have hg_ne : g ≠ 0 := by
    intro h0
    have := EuclideanDomain.gcd_dvd_left p1 p2
    rw [show EuclideanDomain.gcd p1 p2 = 0 from h0, zero_dvd_iff] at this
    exact hp1_ne this
  have hg_deg0 : g.natDegree = 0 := by
    by_contra hpos
    have hg_ge1 : 1 ≤ g.natDegree := Nat.pos_of_ne_zero hpos
    rcases EuclideanDomain.gcd_dvd_left p1 p2 with ⟨q1, hq1⟩
    rcases EuclideanDomain.gcd_dvd_right p1 p2 with ⟨q2, hq2⟩
    rcases clear_denominators g with ⟨dg, G, hdg, hG⟩
    rcases clear_denominators q1 with ⟨dq1, Q1, hdq1, hQ1⟩
    rcases clear_denominators q2 with ⟨dq2, Q2, hdq2, hQ2⟩
    have hG_ne : G ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hG
      have hcd : Polynomial.C (ι dg) ≠ 0 := by
        simp [(map_ne_zero_iff ι hι_inj).mpr hdg]
      exact hg_ne ((mul_eq_zero.mp hG).resolve_left hcd)
    have hQ1_ne : Q1 ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hQ1
      have hcd : Polynomial.C (ι dq1) ≠ 0 := by
        simp [(map_ne_zero_iff ι hι_inj).mpr hdq1]
      have hq1_0 : q1 = 0 := (mul_eq_zero.mp hQ1).resolve_left hcd
      rw [hq1_0, mul_zero] at hq1
      exact hp1_ne hq1
    have hG_deg : G.natDegree = g.natDegree := by
      have h1' : (G.map ι).natDegree = G.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj G
      rw [← h1', ← hG, Polynomial.natDegree_C_mul ((map_ne_zero_iff ι hι_inj).mpr hdg)]
    have hQ1_deg : Q1.natDegree = q1.natDegree := by
      have h1' : (Q1.map ι).natDegree = Q1.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj Q1
      rw [← h1', ← hQ1, Polynomial.natDegree_C_mul ((map_ne_zero_iff ι hι_inj).mpr hdq1)]
    have hmul1 : Polynomial.C (dg * dq1) * P1 = G * Q1 := by
      apply Polynomial.map_injective ι hι_inj
      simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
      change Polynomial.C (ι dg) * Polynomial.C (ι dq1) * p1 =
        G.map (algebraMap ℂ[X] (FractionRing ℂ[X])) * Q1.map (algebraMap ℂ[X] (FractionRing ℂ[X]))
      rw [← hG, ← hQ1, hq1]; ring
    have hmul2 : Polynomial.C (dg * dq2) * P2 = G * Q2 := by
      apply Polynomial.map_injective ι hι_inj
      simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
      change Polynomial.C (ι dg) * Polynomial.C (ι dq2) * p2 =
        G.map (algebraMap ℂ[X] (FractionRing ℂ[X])) * Q2.map (algebraMap ℂ[X] (FractionRing ℂ[X]))
      rw [← hG, ← hQ2, hq2]; ring
    rcases factor_out_X_sub_one G hG_ne with ⟨mG, G₀, hGG₀, hG₀_one⟩
    rcases factor_out_X_sub_one Q1 hQ1_ne with ⟨mQ1, Q1₀, hQQ1₀, hQ1₀_one⟩
    have hd1_ne : dg * dq1 ≠ 0 := mul_ne_zero hdg hdq1
    -- Helper: cancel powers of (X - C 1) from C d * R = G * Q to get specialization relation
    have hspec : ∀ (d : ℂ[X]) (R Q' : (ℂ[X])[X]) (mQ : ℕ) (Q₀ : (ℂ[X])[X]),
        d ≠ 0 → R.map (Polynomial.evalRingHom 1) ≠ 0 →
        Polynomial.C d * R = G * Q' →
        Q' = Polynomial.C ((X - C (1 : ℂ)) ^ mQ) * Q₀ →
        Q₀.map (Polynomial.evalRingHom 1) ≠ 0 →
        ∃ c : ℂ, c ≠ 0 ∧
          Polynomial.C c * R.map (Polynomial.evalRingHom 1) =
            G₀.map (Polynomial.evalRingHom 1) * Q₀.map (Polynomial.evalRingHom 1) := by
      intro d R Q' mQ Q₀ hd hR_one hmul hQQ₀ hQ₀_one
      rcases factor_out_X_sub_one (Polynomial.C d) (Polynomial.C_ne_zero.mpr hd) with
        ⟨mD, D₀, hDD₀, hD₀_one⟩
      have hD₀_deg : D₀.natDegree = 0 := by
        have h0 : (Polynomial.C d).natDegree = 0 := Polynomial.natDegree_C _
        have hpow_ne : Polynomial.C ((X - C (1 : ℂ)) ^ mD) ≠ 0 :=
          Polynomial.C_ne_zero.mpr (pow_ne_zero mD (Polynomial.X_sub_C_ne_zero 1))
        have hD₀_ne : D₀ ≠ 0 := by intro h; rw [h, mul_zero] at hDD₀; exact Polynomial.C_ne_zero.mpr hd hDD₀
        rw [hDD₀, Polynomial.natDegree_mul hpow_ne hD₀_ne, Polynomial.natDegree_C, zero_add] at h0
        exact h0
      let cP : ℂ[X] := D₀.coeff 0
      have hD₀_eq : D₀ = Polynomial.C cP := Polynomial.eq_C_of_natDegree_eq_zero hD₀_deg
      have hc_ev : cP.eval 1 ≠ 0 := by
        intro hev; apply hD₀_one
        rw [hD₀_eq, Polynomial.map_C]; simp [hev]
      have hrel : Polynomial.C ((X - C (1 : ℂ)) ^ mD) * (Polynomial.C cP * R) =
          Polynomial.C ((X - C (1 : ℂ)) ^ (mG + mQ)) * (G₀ * Q₀) := by
        rw [pow_add, map_mul]
        calc Polynomial.C ((X - C (1 : ℂ)) ^ mD) * (Polynomial.C cP * R)
            = Polynomial.C d * R := by rw [← mul_assoc, ← hD₀_eq, ← hDD₀]
          _ = G * Q' := hmul
          _ = _ := by rw [hGG₀, hQQ₀]; ring
      have heq_m : mD = mG + mQ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hcancel : Polynomial.C cP * R =
              Polynomial.C ((X - C (1 : ℂ)) ^ (mG + mQ - mD)) * (G₀ * Q₀) := by
            apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero mD (Polynomial.X_sub_C_ne_zero 1)))
            rw [hrel]
            calc Polynomial.C ((X - C (1 : ℂ)) ^ (mG + mQ)) * (G₀ * Q₀)
                = Polynomial.C ((X - C (1 : ℂ)) ^ mD * (X - C (1 : ℂ)) ^ (mG + mQ - mD)) * (G₀ * Q₀) := by
                    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
              _ = Polynomial.C ((X - C (1 : ℂ)) ^ mD) *
                    (Polynomial.C ((X - C (1 : ℂ)) ^ (mG + mQ - mD)) * (G₀ * Q₀)) := by
                    rw [map_mul, mul_assoc]
          have hmap0 := congrArg (Polynomial.map (Polynomial.evalRingHom 1)) hcancel
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_evalRingHom,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_self, zero_pow (Nat.sub_ne_zero_of_lt hlt), map_zero, zero_mul] at hmap0
          exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ev) hR_one) hmap0
        · have hcancel : Polynomial.C ((X - C (1 : ℂ)) ^ (mD - (mG + mQ))) * (Polynomial.C cP * R) =
              G₀ * Q₀ := by
            apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero (mG + mQ) (Polynomial.X_sub_C_ne_zero 1)))
            rw [← hrel]
            calc Polynomial.C ((X - C (1 : ℂ)) ^ (mG + mQ)) *
                  (Polynomial.C ((X - C (1 : ℂ)) ^ (mD - (mG + mQ))) * (Polynomial.C cP * R))
                = Polynomial.C ((X - C (1 : ℂ)) ^ (mG + mQ) * (X - C (1 : ℂ)) ^ (mD - (mG + mQ))) *
                    (Polynomial.C cP * R) := by rw [← mul_assoc, ← map_mul]
              _ = Polynomial.C ((X - C (1 : ℂ)) ^ mD) * (Polynomial.C cP * R) := by
                    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          have hmap0 := congrArg (Polynomial.map (Polynomial.evalRingHom 1)) hcancel
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_evalRingHom,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            sub_self, zero_pow (Nat.sub_ne_zero_of_lt hgt), map_zero, zero_mul] at hmap0
          exact (mul_ne_zero hG₀_one hQ₀_one) hmap0.symm
      have hcancel : Polynomial.C cP * R = G₀ * Q₀ := by
        apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero mD (Polynomial.X_sub_C_ne_zero 1)))
        rw [hrel, heq_m]
      refine ⟨cP.eval 1, hc_ev, ?_⟩
      simpa [Polynomial.map_mul, Polynomial.map_C] using
        congrArg (Polynomial.map (Polynomial.evalRingHom 1)) hcancel
    have hP1_ne1 : P1.map (Polynomial.evalRingHom 1) ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at hP1_one_deg; norm_num at hP1_one_deg
    have hP2_ne1 : P2.map (Polynomial.evalRingHom 1) ≠ 0 := by
      rw [hP2_one]
      intro h0
      have hcop := ref_poly_deriv_coprime
      rw [h0, isCoprime_zero_right] at hcop
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
      rw [← hP1_one, hP1_one_deg] at hdeg0
      norm_num at hdeg0
    rcases hspec (dg * dq1) P1 Q1 mQ1 Q1₀ hd1_ne hP1_ne1 hmul1 hQQ1₀ hQ1₀_one with ⟨c1, hc1, hrel1⟩
    have hG₀_dvd_P1 : G₀.map (Polynomial.evalRingHom 1) ∣ P1.map (Polynomial.evalRingHom 1) := by
      refine ⟨Polynomial.C c1⁻¹ * Q1₀.map (Polynomial.evalRingHom 1), ?_⟩
      calc P1.map (Polynomial.evalRingHom 1)
          = Polynomial.C c1⁻¹ * (Polynomial.C c1 * P1.map (Polynomial.evalRingHom 1)) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]
        _ = Polynomial.C c1⁻¹ * (G₀.map (Polynomial.evalRingHom 1) * Q1₀.map (Polynomial.evalRingHom 1)) := by
              rw [hrel1]
        _ = G₀.map (Polynomial.evalRingHom 1) * (Polynomial.C c1⁻¹ * Q1₀.map (Polynomial.evalRingHom 1)) := by
              ring
    have hG₀_dvd_P2 : G₀.map (Polynomial.evalRingHom 1) ∣ P2.map (Polynomial.evalRingHom 1) := by
      by_cases hQ2_0 : Q2 = 0
      · rw [hQ2_0, mul_zero] at hmul2
        have hP2_0 : P2 = 0 := (mul_eq_zero.mp hmul2).resolve_left (Polynomial.C_ne_zero.mpr (mul_ne_zero hdg hdq2))
        rw [hP2_0, Polynomial.map_zero]; exact dvd_zero _
      · rcases factor_out_X_sub_one Q2 hQ2_0 with ⟨mQ2, Q2₀, hQQ2₀, hQ2₀_one⟩
        rcases hspec (dg * dq2) P2 Q2 mQ2 Q2₀ (mul_ne_zero hdg hdq2) hP2_ne1 hmul2 hQQ2₀ hQ2₀_one with
          ⟨c2, hc2, hrel2⟩
        refine ⟨Polynomial.C c2⁻¹ * Q2₀.map (Polynomial.evalRingHom 1), ?_⟩
        calc P2.map (Polynomial.evalRingHom 1)
            = Polynomial.C c2⁻¹ * (Polynomial.C c2 * P2.map (Polynomial.evalRingHom 1)) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc2, map_one, one_mul]
          _ = Polynomial.C c2⁻¹ * (G₀.map (Polynomial.evalRingHom 1) * Q2₀.map (Polynomial.evalRingHom 1)) := by
                rw [hrel2]
          _ = G₀.map (Polynomial.evalRingHom 1) * (Polynomial.C c2⁻¹ * Q2₀.map (Polynomial.evalRingHom 1)) := by
                ring
    have hQ1₀_deg_le : Q1₀.natDegree ≤ 4 := by
      have h1' : Q1.natDegree = Q1₀.natDegree := by
        have hQ1₀_ne : Q1₀ ≠ 0 := by intro h; rw [h, mul_zero] at hQQ1₀; exact hQ1_ne hQQ1₀
        rw [hQQ1₀, Polynomial.natDegree_mul
          (Polynomial.C_ne_zero.mpr (pow_ne_zero mQ1 (Polynomial.X_sub_C_ne_zero 1))) hQ1₀_ne,
          Polynomial.natDegree_C, zero_add]
      have hp1_deg : p1.natDegree ≤ 5 := by
        rw [Polynomial.natDegree_map_eq_of_injective hι_inj P1]; exact hP1_deg_le
      have hq1_ne : q1 ≠ 0 := by intro h; rw [h, mul_zero] at hq1; exact hp1_ne hq1
      have hsum_deg : g.natDegree + q1.natDegree = p1.natDegree := by
        rw [hq1, Polynomial.natDegree_mul hg_ne hq1_ne]
      omega
    have hG₀_deg_ge1 : 1 ≤ (G₀.map (Polynomial.evalRingHom 1)).natDegree := by
      have hprod_deg : (G₀.map (Polynomial.evalRingHom 1) * Q1₀.map (Polynomial.evalRingHom 1)).natDegree = 5 := by
        rw [← hrel1, Polynomial.natDegree_C_mul hc1, hP1_one_deg]
      rw [Polynomial.natDegree_mul hG₀_one hQ1₀_one] at hprod_deg
      have hQ1_map_le : (Q1₀.map (Polynomial.evalRingHom 1)).natDegree ≤ 4 :=
        Polynomial.natDegree_map_le.trans hQ1₀_deg_le
      omega
    have hcop := ref_poly_deriv_coprime
    rw [← hP2_one, ← hP1_one] at hcop
    have hunit : IsUnit (G₀.map (Polynomial.evalRingHom 1)) :=
      hcop.isUnit_of_dvd' hG₀_dvd_P1 hG₀_dvd_P2
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  -- Now g = C c with c ≠ 0, so Bezout gives 1 = u * p1 + v * p2 in K[X]
  let c : K := g.coeff 0
  have hg_eq : g = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
  have hc_ne : c ≠ 0 := by
    intro h0; apply hg_ne
    rw [hg_eq, h0, map_zero]
  have hbez : Polynomial.C c⁻¹ * (p1 * EuclideanDomain.gcdA p1 p2 + p2 * EuclideanDomain.gcdB p1 p2) = 1 := by
    rw [← EuclideanDomain.gcd_eq_gcd_ab p1 p2]
    change Polynomial.C c⁻¹ * g = 1
    rw [hg_eq, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  rcases clear_denominators (Polynomial.C c⁻¹ * EuclideanDomain.gcdA p1 p2) with ⟨du, U, hdu, hU⟩
  rcases clear_denominators (Polynomial.C c⁻¹ * EuclideanDomain.gcdB p1 p2) with ⟨dv, V, hdv, hV⟩
  let D : ℂ[X] := du * dv
  have hD_ne : D ≠ 0 := mul_ne_zero hdu hdv
  have hBezPoly : P1 * (Polynomial.C dv * U) + P2 * (Polynomial.C du * V) = Polynomial.C D := by
    apply Polynomial.map_injective ι hι_inj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    change p1 * (Polynomial.C (ι dv) * U.map (algebraMap ℂ[X] (FractionRing ℂ[X]))) +
        p2 * (Polynomial.C (ι du) * V.map (algebraMap ℂ[X] (FractionRing ℂ[X]))) =
        Polynomial.C (ι (du * dv))
    rw [← hU, ← hV, map_mul]
    calc p1 * (Polynomial.C (ι dv) * (Polynomial.C (ι du) * (Polynomial.C c⁻¹ * EuclideanDomain.gcdA p1 p2))) +
          p2 * (Polynomial.C (ι du) * (Polynomial.C (ι dv) * (Polynomial.C c⁻¹ * EuclideanDomain.gcdB p1 p2)))
        = Polynomial.C (ι du * ι dv) *
            (Polynomial.C c⁻¹ * (p1 * EuclideanDomain.gcdA p1 p2 + p2 * EuclideanDomain.gcdB p1 p2)) := by
            rw [map_mul]; ring
      _ = Polynomial.C (ι du * ι dv) := by rw [hbez, mul_one]
  exact ⟨D, Polynomial.C dv * U, Polynomial.C du * V, hD_ne, hBezPoly⟩

/-- For any skew-symmetric `A₁, A₂`, along the 1-parameter interpolation
`A_k(t) = (1 - t) A_k + t B_k`, there exists a sequence `t_n → 0` in `ℂ` such that
`A₁(t_n)` is invertible and `det(X • A₁(t_n) - A₂(t_n))` has 3 distinct complex roots. -/
lemma exists_generic_seq (A₁ A₂ : M6) (h1 : A₁ᵀ = -A₁) (h2 : A₂ᵀ = -A₂) :
    ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧
      ∀ n : ℕ,
        let A1t := (1 - t n) • A₁ + t n • refB1
        let A2t := (1 - t n) • A₂ + t n • refB2
        A1t.det ≠ 0 ∧
        ∃ lam : Fin 3 → ℂ, Function.Injective lam ∧
          ∀ k : Fin 3, (lam k • A1t - A2t).det = 0 := by
  let A1P := interpMat A₁ refB1
  let A2P := interpMat A₂ refB2
  let det1 : ℂ[X] := A1P.det
  have hdet1_one : det1.eval 1 = 1 := by
    have hev : (Polynomial.evalRingHom 1).mapMatrix A1P = refB1 := by
      apply Matrix.ext; intro i j; simp [A1P, interpMat]
    have h1' : det1.eval 1 = ((Polynomial.evalRingHom 1).mapMatrix A1P).det := by
      simpa [det1] using RingHom.map_det (Polynomial.evalRingHom 1) A1P
    rw [h1', hev, refB1_det]
  have hdet1_ne : det1 ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hdet1_one; exact zero_ne_one hdet1_one
  rcases bezout_deriv_pencil A₁ A₂ with ⟨D, U, V, hD_ne, hBezPoly⟩
  let F : (ℂ[X])[X] := interpPencilDet A₁ A₂
  let bad : ℂ[X] := det1 * D
  have hbad_ne : bad ≠ 0 := mul_ne_zero hdet1_ne hD_ne
  let badPos : Finset ℝ := (bad.roots.toFinset.filter (fun z : ℂ => z.im = 0 ∧ 0 < z.re)).image Complex.re
  let ε₀ : ℝ := if h : badPos.Nonempty then badPos.min' h else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    split_ifs with h
    · have hm := Finset.min'_mem badPos h
      rcases Finset.mem_image.mp hm with ⟨z, hz, hzeq⟩
      rw [← hzeq]
      exact (Finset.mem_filter.mp hz).2.2
    · norm_num
  refine ⟨fun n => ((ε₀ / ((n : ℝ) + 2) : ℝ) : ℂ), ?_, ?_⟩
  · have hreal : Tendsto (fun n : ℕ => ε₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
    simpa [Function.comp_def] using hcomp
  · intro n
    set tR : ℝ := ε₀ / ((n : ℝ) + 2)
    set tC : ℂ := (tR : ℂ)
    have htR_pos : 0 < tR := div_pos hε₀_pos (by positivity)
    have htR_lt : tR < ε₀ := by
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_lt_self hε₀_pos hden
    have hbad_t : bad.eval tC ≠ 0 := by
      intro h0
      have hmem : tC ∈ bad.roots := (Polynomial.mem_roots hbad_ne).mpr h0
      have hfilt : tC ∈ bad.roots.toFinset.filter (fun z : ℂ => z.im = 0 ∧ 0 < z.re) := by
        simp [tC, hmem, htR_pos]
      have himg : tR ∈ badPos := Finset.mem_image.mpr ⟨tC, hfilt, by simp [tC]⟩
      have hne : badPos.Nonempty := ⟨tR, himg⟩
      have hle : ε₀ ≤ tR := by
        dsimp only [ε₀]
        rw [dif_pos hne]
        exact Finset.min'_le badPos tR himg
      linarith
    have hdet1_t : det1.eval tC ≠ 0 := by
      intro h0; apply hbad_t; simp [bad, h0]
    have hD_t : D.eval tC ≠ 0 := by
      intro h0; apply hbad_t; simp [bad, h0]
    set A1t := (1 - tC) • A₁ + tC • refB1
    set A2t := (1 - tC) • A₂ + tC • refB2
    have hA1t_map : (Polynomial.evalRingHom tC).mapMatrix A1P = A1t := by
      apply Matrix.ext; intro i j; simp [A1P, interpMat, A1t]; ring
    have hA2t_map : (Polynomial.evalRingHom tC).mapMatrix A2P = A2t := by
      apply Matrix.ext; intro i j; simp [A2P, interpMat, A2t]; ring
    have hdet_A1t : A1t.det ≠ 0 := by
      rw [← hA1t_map, ← RingHom.map_det]
      exact hdet1_t
    have hA1t_skew : A1tᵀ = -A1t := by
      simp only [A1t, Matrix.transpose_add, Matrix.transpose_smul, h1, refB1_skew]; module
    have hA2t_skew : A2tᵀ = -A2t := by
      simp only [A2t, Matrix.transpose_add, Matrix.transpose_smul, h2, refB2_skew]; module
    refine ⟨hdet_A1t, exists_three_distinct_roots hA1t_skew hA2t_skew hdet_A1t ?_⟩
    intro μ hdvd3
    set Ft : ℂ[X] := (Matrix.scalar (Fin 6) X * C.mapMatrix A1t - C.mapMatrix A2t).det
    have hFt_eq : F.map (Polynomial.evalRingHom tC) = Ft := by
      let φ : (ℂ[X])[X] →+* ℂ[X] := Polynomial.mapRingHom (Polynomial.evalRingHom tC)
      change φ F = Ft
      dsimp only [F, interpPencilDet]
      rw [RingHom.map_det]
      have hmat : φ.mapMatrix
          (Matrix.scalar (Fin 6) (Polynomial.X : (ℂ[X])[X]) * Polynomial.C.mapMatrix A1P -
            Polynomial.C.mapMatrix A2P) =
          Matrix.scalar (Fin 6) X * C.mapMatrix A1t - C.mapMatrix A2t := by
        apply Matrix.ext; intro i j
        have h1ij : (A1P i j).eval tC = A1t i j := by
          simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun hA1t_map i) j
        have h2ij : (A2P i j).eval tC = A2t i j := by
          simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun hA2t_map i) j
        simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
          Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        change (Polynomial.X * Polynomial.C (A1P i j) - Polynomial.C (A2P i j)).map
          (Polynomial.evalRingHom tC) = _
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
          Polynomial.coe_evalRingHom, h1ij, h2ij]
      rw [hmat]
    have hP1_t : F.derivative.map (Polynomial.evalRingHom tC) = Ft.derivative := by
      rw [← hFt_eq, Polynomial.derivative_map]
    have hP2_t : F.derivative.derivative.map (Polynomial.evalRingHom tC) = Ft.derivative.derivative := by
      rw [← hP1_t, Polynomial.derivative_map]
    rcases hdvd3 with ⟨Q, hQ⟩
    have hFt'_0 : Ft.derivative.eval μ = 0 := by
      rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
      simp
    have hFt''_0 : Ft.derivative.derivative.eval μ = 0 := by
      rw [hQ]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
        Polynomial.derivative_X_sub_C, mul_one, Nat.cast_ofNat]
      simp
    have hbez_t := congrArg (fun R => (R.map (Polynomial.evalRingHom tC)).eval μ) hBezPoly
    change ((F.derivative * U + F.derivative.derivative * V).map (Polynomial.evalRingHom tC)).eval μ =
      ((Polynomial.C D).map (Polynomial.evalRingHom tC)).eval μ at hbez_t
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_evalRingHom,
      hP1_t, hP2_t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hFt'_0, hFt''_0, zero_mul, add_zero] at hbez_t
    exact hD_t hbez_t.symm

/-! ## Section 4: Solving the generic case via `2 × 2` blocks -/

/-- Solving three `2 × 2` bilinear equations `c₁ᵀ M₁₂ c₂ = 0`, `c₂ᵀ M₂₃ c₃ = 0`,
`c₃ᵀ M₃₁ c₁ = 0` with nonzero vectors `c₁, c₂, c₃ : Fin 2 → ℂ`. -/
lemma solve_three_2x2 (M12 M23 M31 : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ c1 c2 c3 : Fin 2 → ℂ, c1 ≠ 0 ∧ c2 ≠ 0 ∧ c3 ≠ 0 ∧
      dotProduct c1 (M12.mulVec c2) = 0 ∧
      dotProduct c2 (M23.mulVec c3) = 0 ∧
      dotProduct c3 (M31.mulVec c1) = 0 := by
  have exists_perp : ∀ w : Fin 2 → ℂ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ dotProduct u w = 0 := by
    intro w
    by_cases hw : w = 0
    · refine ⟨![1, 0], ?_, by simp [hw]⟩
      intro h; have := congrFun h 0; norm_num at this
    · refine ⟨![w 1, -w 0], ?_, ?_⟩
      · intro h
        apply hw; ext i; fin_cases i
        · have := congrFun h 1; simpa using this
        · have := congrFun h 0; simpa using this
      · simp [dotProduct, Fin.sum_univ_two]; ring
  by_cases h12 : M12ᵀ.det = 0
  · rcases exists_ne_zero_mulVec_eq_zero h12 with ⟨c1, hc1, hM12c1⟩
    rcases exists_perp (M31.mulVec c1) with ⟨c3, hc3, h31⟩
    rcases exists_perp (M23.mulVec c3) with ⟨c2, hc2, h23⟩
    refine ⟨c1, c2, c3, hc1, hc2, hc3, ?_, h23, h31⟩
    rw [dotProduct_mulVec_transpose, hM12c1, dotProduct_zero]
  · by_cases h23 : M23ᵀ.det = 0
    · rcases exists_ne_zero_mulVec_eq_zero h23 with ⟨c2, hc2, hM23c2⟩
      rcases exists_perp (M12.mulVec c2) with ⟨c1, hc1, h12'⟩
      rcases exists_perp (M31.mulVec c1) with ⟨c3, hc3, h31⟩
      refine ⟨c1, c2, c3, hc1, hc2, hc3, h12', ?_, h31⟩
      rw [dotProduct_mulVec_transpose, hM23c2, dotProduct_zero]
    · by_cases h31 : M31ᵀ.det = 0
      · rcases exists_ne_zero_mulVec_eq_zero h31 with ⟨c3, hc3, hM31c3⟩
        rcases exists_perp (M23.mulVec c3) with ⟨c2, hc2, h23'⟩
        rcases exists_perp (M12.mulVec c2) with ⟨c1, hc1, h12'⟩
        refine ⟨c1, c2, c3, hc1, hc2, hc3, h12', h23', ?_⟩
        rw [dotProduct_mulVec_transpose, hM31c3, dotProduct_zero]
      · let J : Matrix (Fin 2) (Fin 2) ℂ := J2 ℂ
        have hJ_skew : ∀ x : Fin 2 → ℂ, dotProduct x (J.mulVec x) = 0 := by
          intro x; simp [J, J2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        have hJ_det : J.det ≠ 0 := by rw [show J.det = 1 from det_J2 ℂ]; norm_num
        have hJ_sq : J * J = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [J, J2]
        let L : Matrix (Fin 2) (Fin 2) ℂ := (J * M31ᵀ) * (J * M23ᵀ) * (J * M12ᵀ)
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue L.mulVecLin
        obtain ⟨c1, hc1_mem, hc1_ne⟩ := hμ.exists_hasEigenvector
        have hLc1 : L.mulVec c1 = μ • c1 := by
          have := Module.End.mem_eigenspace_iff.mp hc1_mem
          simpa [Matrix.mulVecLin_apply] using this
        let c2 : Fin 2 → ℂ := (J * M12ᵀ).mulVec c1
        let c3 : Fin 2 → ℂ := (J * M23ᵀ).mulVec c2
        have hmulVec_ne : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ),
            A.det ≠ 0 → x ≠ 0 → A.mulVec x ≠ 0 := by
          intro A x hAd hx h0
          apply hx
          have hA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAd)
          calc x = (A⁻¹ * A).mulVec x := by rw [hA, Matrix.one_mulVec]
            _ = A⁻¹.mulVec (A.mulVec x) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        have hc2_ne : c2 ≠ 0 := hmulVec_ne (J * M12ᵀ) c1 (by rw [Matrix.det_mul]; exact mul_ne_zero hJ_det h12) hc1_ne
        have hc3_ne : c3 ≠ 0 := hmulVec_ne (J * M23ᵀ) c2 (by rw [Matrix.det_mul]; exact mul_ne_zero hJ_det h23) hc2_ne
        refine ⟨c1, c2, c3, hc1_ne, hc2_ne, hc3_ne, ?_, ?_, ?_⟩
        · rw [dotProduct_mulVec_transpose]
          dsimp only [c2]
          rw [← Matrix.mulVec_mulVec, dotProduct_comm]
          exact hJ_skew (M12ᵀ.mulVec c1)
        · rw [dotProduct_mulVec_transpose]
          dsimp only [c3]
          rw [← Matrix.mulVec_mulVec, dotProduct_comm]
          exact hJ_skew (M23ᵀ.mulVec c2)
        · have h3 : (J * M31ᵀ).mulVec c3 = μ • c1 := by
            calc (J * M31ᵀ).mulVec c3
                = ((J * M31ᵀ) * (J * M23ᵀ)).mulVec c2 := by rw [Matrix.mulVec_mulVec]
              _ = (((J * M31ᵀ) * (J * M23ᵀ)) * (J * M12ᵀ)).mulVec c1 := by rw [Matrix.mulVec_mulVec]
              _ = L.mulVec c1 := rfl
              _ = μ • c1 := hLc1
          have hM31c3 : M31ᵀ.mulVec c3 = (-μ) • (J.mulVec c1) := by
            calc M31ᵀ.mulVec c3
                = (-(J * J) * M31ᵀ).mulVec c3 := by rw [hJ_sq, neg_neg, Matrix.one_mul]
              _ = -(J.mulVec ((J * M31ᵀ).mulVec c3)) := by
                  rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
              _ = -(J.mulVec (μ • c1)) := by rw [h3]
              _ = (-μ) • (J.mulVec c1) := by rw [Matrix.mulVec_smul, neg_smul]
          rw [dotProduct_mulVec_transpose, hM31c3, dotProduct_smul, hJ_skew c1, smul_zero]

/-- In the generic case (`A₁.det ≠ 0` and 3 distinct roots of `det(X • A₁ - A₂)`),
there exist 3 linearly independent vectors in `V6` pairwise isotropic for `A₁, A₂, A₃`. -/
lemma solve_generic {A₁ A₂ A₃ : M6}
    (h1 : A₁ᵀ = -A₁) (h2 : A₂ᵀ = -A₂) (h3 : A₃ᵀ = -A₃)
    (hdet : A₁.det ≠ 0) (lam : Fin 3 → ℂ) (hlam_inj : Function.Injective lam)
    (hlam_root : ∀ k : Fin 3, (lam k • A₁ - A₂).det = 0) :
    ∃ v : Fin 3 → V6, LinearIndependent ℂ v ∧
      ∀ a b : Fin 3,
        dotProduct (v a) (A₁.mulVec (v b)) = 0 ∧
        dotProduct (v a) (A₂.mulVec (v b)) = 0 ∧
        dotProduct (v a) (A₃.mulVec (v b)) = 0 := by
  let E : Fin 3 → Submodule ℂ V6 := fun k => LinearMap.ker (lam k • A₁ - A₂).mulVecLin
  have hE_dim : ∀ k : Fin 3, 2 ≤ Module.finrank ℂ (E k) := fun k =>
    finrank_ker_ge_two_of_det_eq_zero
      (by rw [Matrix.transpose_sub, Matrix.transpose_smul, h1, h2]; module)
      (hlam_root k)
  have hex_inj : ∀ k : Fin 3, ∃ ι : (Fin 2 → ℂ) →ₗ[ℂ] V6,
      Function.Injective ι ∧ ∀ c, ι c ∈ E k := by
    intro k
    let bK := Module.finBasis ℂ (E k)
    have hdk : 2 ≤ Module.finrank ℂ (E k) := hE_dim k
    let i0 : Fin (Module.finrank ℂ (E k)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank ℂ (E k)) := ⟨1, by omega⟩
    let ι' : (Fin 2 → ℂ) →ₗ[ℂ] V6 :=
      { toFun := fun c => c 0 • (bK i0).1 + c 1 • (bK i1).1
        map_add' := fun c₁ c₂ => by simp [add_smul]; abel
        map_smul' := fun a c => by simp [smul_add, smul_smul] }
    refine ⟨ι', ?_, fun c => Submodule.add_mem _ (Submodule.smul_mem _ _ (bK i0).2)
      (Submodule.smul_mem _ _ (bK i1).2)⟩
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hcK : c 0 • bK i0 + c 1 • bK i1 = 0 := Subtype.ext hc
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
    have hsum : ∑ j : Fin (Module.finrank ℂ (E k)),
        (if j = i0 then c 0 else if j = i1 then c 1 else 0) • bK j = 0 := by
      rw [Finset.sum_eq_add i0 i1 hi01]
      · simp [hi01.symm, hcK]
      · intro j _ hne; simp [hne.1, hne.2]
      · intro h; exact absurd (Finset.mem_univ i0) h
      · intro h; exact absurd (Finset.mem_univ i1) h
    have hcoeff := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hsum
    ext j; fin_cases j
    · simpa using hcoeff i0
    · simpa [hi01.symm] using hcoeff i1
  choose ι hι_inj hι_mem using hex_inj
  let blk : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun r s =>
    Matrix.of fun a b => dotProduct (ι r (Pi.single a 1)) (A₃.mulVec (ι s (Pi.single b 1)))
  have hblk_eval : ∀ r s (c₁ c₂ : Fin 2 → ℂ),
      dotProduct (ι r c₁) (A₃.mulVec (ι s c₂)) = dotProduct c₁ ((blk r s).mulVec c₂) := by
    intro r s c₁ c₂
    have hc1 : c₁ = c₁ 0 • Pi.single 0 1 + c₁ 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    have hc2 : c₂ = c₂ 0 • Pi.single 0 1 + c₂ 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs =>
      rw [hc1, hc2, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, dotProduct_smul]
    conv_rhs =>
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      simp only [blk, Matrix.of_apply]
    simp only [smul_dotProduct, smul_eq_mul]
    ring
  rcases solve_three_2x2 (blk 0 1) (blk 1 2) (blk 2 0) with
    ⟨c0, c1, c2, hc0, hc1, hc2, h01, h12, h20⟩
  let v : Fin 3 → V6 := ![ι 0 c0, ι 1 c1, ι 2 c2]
  have hv_mem : ∀ k : Fin 3, v k ∈ E k := by
    intro k; fin_cases k <;> exact hι_mem _ _
  have hv_ne : ∀ k : Fin 3, v k ≠ 0 := by
    intro k
    fin_cases k
    · exact fun h => hc0 (hι_inj 0 (by simpa [v] using h))
    · exact fun h => hc1 (hι_inj 1 (by simpa [v] using h))
    · exact fun h => hc2 (hι_inj 2 (by simpa [v] using h))
  have hv_eig : ∀ k : Fin 3, A₂.mulVec (v k) = lam k • A₁.mulVec (v k) := by
    intro k
    have hm := hv_mem k
    simp only [E, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, sub_eq_zero] at hm
    exact hm.symm
  have hT_eig : ∀ k : Fin 3, (A₁⁻¹ * A₂).mulVec (v k) = lam k • v k := by
    intro k
    have hA1' : A₁⁻¹ * A₁ = 1 := Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr hdet)
    calc (A₁⁻¹ * A₂).mulVec (v k) = A₁⁻¹.mulVec (A₂.mulVec (v k)) := by rw [Matrix.mulVec_mulVec]
      _ = A₁⁻¹.mulVec (lam k • A₁.mulVec (v k)) := by rw [hv_eig k]
      _ = lam k • (A₁⁻¹ * A₁).mulVec (v k) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = lam k • v k := by rw [hA1', Matrix.one_mulVec]
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set T := A₁⁻¹ * A₂
    have hstep : ∀ (a : ℂ) (w : Fin 3 → ℂ),
        (T - a • (1 : M6)).mulVec (∑ k : Fin 3, w k • v k) =
          ∑ k : Fin 3, ((lam k - a) * w k) • v k := by
      intro a w
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sum, Matrix.mulVec_smul, hT_eig]
      refine Finset.sum_congr rfl fun k _ => by module
    intro k
    have hvan : ∀ a b : Fin 3, a ≠ k → b ≠ k → a ≠ b →
        ((lam k - lam a) * ((lam k - lam b) * g k)) • v k = 0 := by
      intro a b hak hbk hab
      have h1' := congrArg (fun x => (T - lam b • (1 : M6)).mulVec x) hg
      rw [Matrix.mulVec_zero, hstep (lam b) g] at h1'
      have h2' := congrArg (fun x => (T - lam a • (1 : M6)).mulVec x) h1'
      rw [Matrix.mulVec_zero, hstep (lam a)] at h2'
      have hsingle : ∑ j : Fin 3, ((lam j - lam a) * ((lam j - lam b) * g j)) • v j =
          ((lam k - lam a) * ((lam k - lam b) * g k)) • v k := by
        rw [Finset.sum_eq_single k]
        · intro j _ hjk
          have hjab : j = a ∨ j = b := by
            have hval : j.val = a.val ∨ j.val = b.val := by
              have h1v : a.val ≠ k.val := fun h => hak (Fin.ext h)
              have h2v : b.val ≠ k.val := fun h => hbk (Fin.ext h)
              have h3v : a.val ≠ b.val := fun h => hab (Fin.ext h)
              have h4v : j.val ≠ k.val := fun h => hjk (Fin.ext h)
              omega
            rcases hval with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hjab with rfl | rfl <;> simp
        · intro h; exact absurd (Finset.mem_univ k) h
      rwa [hsingle] at h2'
    have hprod_ne : ∀ a b : Fin 3, a ≠ k → b ≠ k → a ≠ b → g k = 0 := by
      intro a b hak hbk hab
      have h0 := smul_eq_zero.mp (hvan a b hak hbk hab)
      rcases h0 with hcoeff | hv0
      · have hka : lam k - lam a ≠ 0 := sub_ne_zero.mpr (fun h => hak (hlam_inj h).symm)
        have hkb : lam k - lam b ≠ 0 := sub_ne_zero.mpr (fun h => hbk (hlam_inj h).symm)
        have h1' := (mul_eq_zero.mp hcoeff).resolve_left hka
        exact (mul_eq_zero.mp h1').resolve_left hkb
      · exact absurd hv0 (hv_ne k)
    fin_cases k
    · exact hprod_ne 1 2 (by decide) (by decide) (by decide)
    · exact hprod_ne 0 2 (by decide) (by decide) (by decide)
    · exact hprod_ne 0 1 (by decide) (by decide) (by decide)
  refine ⟨v, hv_li, ?_⟩
  intro a b
  have hA12 : dotProduct (v a) (A₁.mulVec (v b)) = 0 ∧ dotProduct (v a) (A₂.mulVec (v b)) = 0 := by
    by_cases hab : a = b
    · subst hab
      exact ⟨dotProduct_mulVec_self_eq_zero h1 _, dotProduct_mulVec_self_eq_zero h2 _⟩
    · have hEq1 : dotProduct (v a) (A₂.mulVec (v b)) = lam b * dotProduct (v a) (A₁.mulVec (v b)) := by
        rw [hv_eig b, dotProduct_smul, smul_eq_mul]
      have hEq2 : dotProduct (v a) (A₂.mulVec (v b)) = lam a * dotProduct (v a) (A₁.mulVec (v b)) := by
        rw [dotProduct_mulVec_skew h2, hv_eig a, dotProduct_smul, smul_eq_mul,
            dotProduct_mulVec_skew h1 (v b) (v a)]
        ring
      have hdiff : (lam b - lam a) * dotProduct (v a) (A₁.mulVec (v b)) = 0 := by
        linear_combination hEq2 - hEq1
      have hba : lam b - lam a ≠ 0 := sub_ne_zero.mpr (fun h => hab (hlam_inj h).symm)
      have hA1_0 : dotProduct (v a) (A₁.mulVec (v b)) = 0 := (mul_eq_zero.mp hdiff).resolve_left hba
      refine ⟨hA1_0, ?_⟩
      rw [hEq1, hA1_0, mul_zero]
  refine ⟨hA12.1, hA12.2, ?_⟩
  fin_cases a <;> fin_cases b
  · exact dotProduct_mulVec_self_eq_zero h3 _
  · simpa [v, hblk_eval 0 1 c0 c1] using h01
  · rw [dotProduct_mulVec_skew h3]
    simpa [v, hblk_eval 2 0 c2 c0] using congrArg Neg.neg h20
  · rw [dotProduct_mulVec_skew h3]
    simpa [v, hblk_eval 0 1 c0 c1] using congrArg Neg.neg h01
  · exact dotProduct_mulVec_self_eq_zero h3 _
  · simpa [v, hblk_eval 1 2 c1 c2] using h12
  · simpa [v, hblk_eval 2 0 c2 c0] using h20
  · rw [dotProduct_mulVec_skew h3]
    simpa [v, hblk_eval 1 2 c1 c2] using congrArg Neg.neg h12
  · exact dotProduct_mulVec_self_eq_zero h3 _

/-! ## Section 5: 3-vector Gram-Schmidt and compactness pass -/

/-- Convert `V6` to `E6` via `WithLp.toLp 2`. -/
def toE6 (v : V6) : E6 := WithLp.toLp 2 v

/-- Convert `E6` to `V6` via `WithLp.ofLp`. -/
def ofE6 (v : E6) : V6 := WithLp.ofLp v

/-- Explicit 3-vector Gram-Schmidt in `E6`: given 3 linearly independent vectors in `V6`
that are pairwise isotropic for `(A₁, A₂, A₃)`, produce an orthonormal triple in `E6`
that is also pairwise isotropic for `(A₁, A₂, A₃)`. -/
lemma orthonormalize_three {A₁ A₂ A₃ : M6} (v : Fin 3 → V6) (hli : LinearIndependent ℂ v)
    (hiso : ∀ a b : Fin 3,
      dotProduct (v a) (A₁.mulVec (v b)) = 0 ∧
      dotProduct (v a) (A₂.mulVec (v b)) = 0 ∧
      dotProduct (v a) (A₃.mulVec (v b)) = 0) :
    ∃ u : Fin 3 → E6,
      Orthonormal ℂ u ∧
      ∀ a b : Fin 3,
        dotProduct (ofE6 (u a)) (A₁.mulVec (ofE6 (u b))) = 0 ∧
        dotProduct (ofE6 (u a)) (A₂.mulVec (ofE6 (u b))) = 0 ∧
        dotProduct (ofE6 (u a)) (A₃.mulVec (ofE6 (u b))) = 0 := by
  let e : Fin 3 → E6 := fun k => toE6 (v k)
  have he_li : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply Fintype.linearIndependent_iff.mp hli g
    ext i
    have := congrArg (fun x : E6 => ofE6 x i) hg
    simpa [ofE6, e, toE6, Finset.sum_apply] using this
  have he0_ne : e 0 ≠ 0 := he_li.ne_zero 0
  have hn0_pos : (0 : ℝ) < ‖e 0‖ := norm_pos_iff.mpr he0_ne
  let u0 : E6 := ((‖e 0‖⁻¹ : ℝ) : ℂ) • e 0
  have hu0_norm : ‖u0‖ = 1 := by
    simp [u0, norm_smul, inv_mul_cancel₀ hn0_pos.ne']
  let w1 : E6 := e 1 - inner ℂ u0 (e 1) • u0
  have hw1_ne : w1 ≠ 0 := by
    intro h0
    have hsub : e 1 - (inner ℂ u0 (e 1) * ((‖e 0‖⁻¹ : ℝ) : ℂ)) • e 0 = 0 := by
      rw [mul_smul]
      exact h0
    have hrel : (-(inner ℂ u0 (e 1) * ((‖e 0‖⁻¹ : ℝ) : ℂ))) • e 0 + (1 : ℂ) • e 1 = 0 := by
      rw [one_smul, neg_smul, add_comm, ← sub_eq_add_neg]; exact hsub
    let g : Fin 3 → ℂ := ![-(inner ℂ u0 (e 1) * ((‖e 0‖⁻¹ : ℝ) : ℂ)), 1, 0]
    have hg : ∑ k : Fin 3, g k • e k = 0 := by
      simpa [Fin.sum_univ_three, g] using hrel
    have h1 := Fintype.linearIndependent_iff.mp he_li g hg 1
    simp [g] at h1
  have hn1_pos : (0 : ℝ) < ‖w1‖ := norm_pos_iff.mpr hw1_ne
  let u1 : E6 := ((‖w1‖⁻¹ : ℝ) : ℂ) • w1
  have hu1_norm : ‖u1‖ = 1 := by
    simp [u1, norm_smul, inv_mul_cancel₀ hn1_pos.ne']
  have hu0u0 : inner ℂ u0 u0 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu0_norm]; simp
  have hu1u1 : inner ℂ u1 u1 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu1_norm]; simp
  have hu01_inner : inner ℂ u0 u1 = 0 := by
    simp only [u1, w1, inner_smul_right, inner_sub_right, hu0u0, mul_one, sub_self, mul_zero]
  have hu10_inner : inner ℂ u1 u0 = 0 := by
    rw [← inner_conj_symm, hu01_inner, map_zero]
  let w2 : E6 := e 2 - inner ℂ u0 (e 2) • u0 - inner ℂ u1 (e 2) • u1
  have hw2_ne : w2 ≠ 0 := by
    intro h0
    have hu0_span : u0 ∈ Submodule.span ℂ ({e 0, e 1} : Set E6) :=
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hw1_span : w1 ∈ Submodule.span ℂ ({e 0, e 1} : Set E6) :=
      Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ hu0_span)
    have hu1_span : u1 ∈ Submodule.span ℂ ({e 0, e 1} : Set E6) :=
      Submodule.smul_mem _ _ hw1_span
    have he2_eq : e 2 = inner ℂ u0 (e 2) • u0 + inner ℂ u1 (e 2) • u1 := by
      have : e 2 - (inner ℂ u0 (e 2) • u0 + inner ℂ u1 (e 2) • u1) = 0 := by
        simpa [w2, sub_sub] using h0
      exact sub_eq_zero.mp this
    have he2_span : e 2 ∈ Submodule.span ℂ ({e 0, e 1} : Set E6) := by
      rw [he2_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu0_span) (Submodule.smul_mem _ _ hu1_span)
    rw [Submodule.mem_span_pair] at he2_span
    rcases he2_span with ⟨a, b, hab⟩
    let g : Fin 3 → ℂ := ![a, b, -1]
    have hg : ∑ k : Fin 3, g k • e k = 0 := by
      simp only [Fin.sum_univ_three, g, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul, one_smul]
      rw [hab]; abel
    have h2 := Fintype.linearIndependent_iff.mp he_li g hg 2
    simp [g] at h2
  have hn2_pos : (0 : ℝ) < ‖w2‖ := norm_pos_iff.mpr hw2_ne
  let u2 : E6 := ((‖w2‖⁻¹ : ℝ) : ℂ) • w2
  have hu2_norm : ‖u2‖ = 1 := by
    simp [u2, norm_smul, inv_mul_cancel₀ hn2_pos.ne']
  have hu02_inner : inner ℂ u0 u2 = 0 := by
    simp only [u2, w2, inner_smul_right, inner_sub_right, hu0u0, hu01_inner, mul_one, mul_zero,
      sub_self]
  have hu12_inner : inner ℂ u1 u2 = 0 := by
    simp only [u2, w2, inner_smul_right, inner_sub_right, hu10_inner, hu1u1, mul_zero, sub_zero,
      mul_one, sub_self]
  let u : Fin 3 → E6 := ![u0, u1, u2]
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b
    · simpa [u] using hu0u0
    · simpa [u] using hu01_inner
    · simpa [u] using hu02_inner
    · simpa [u] using hu10_inner
    · simpa [u] using hu1u1
    · simpa [u] using hu12_inner
    · simpa [u] using (by rw [← inner_conj_symm, hu02_inner, map_zero] : inner ℂ u2 u0 = 0)
    · simpa [u] using (by rw [← inner_conj_symm, hu12_inner, map_zero] : inner ℂ u2 u1 = 0)
    · simpa [u] using (by rw [inner_self_eq_norm_sq_to_K, hu2_norm]; simp : inner ℂ u2 u2 = 1)
  have hu_mem : ∀ k : Fin 3, ofE6 (u k) ∈ Submodule.span ℂ (Set.range v) := by
    have hv_m : ∀ j : Fin 3, ofE6 (e j) ∈ Submodule.span ℂ (Set.range v) := fun j =>
      Submodule.subset_span ⟨j, rfl⟩
    have hu0_m : ofE6 u0 ∈ Submodule.span ℂ (Set.range v) :=
      Submodule.smul_mem _ _ (hv_m 0)
    have hw1_m : ofE6 w1 ∈ Submodule.span ℂ (Set.range v) :=
      Submodule.sub_mem _ (hv_m 1) (Submodule.smul_mem _ _ hu0_m)
    have hu1_m : ofE6 u1 ∈ Submodule.span ℂ (Set.range v) :=
      Submodule.smul_mem _ _ hw1_m
    have hw2_m : ofE6 w2 ∈ Submodule.span ℂ (Set.range v) :=
      Submodule.sub_mem _ (Submodule.sub_mem _ (hv_m 2) (Submodule.smul_mem _ _ hu0_m))
        (Submodule.smul_mem _ _ hu1_m)
    have hu2_m : ofE6 u2 ∈ Submodule.span ℂ (Set.range v) :=
      Submodule.smul_mem _ _ hw2_m
    intro k; fin_cases k <;> assumption
  have hiso_span : ∀ (M : M6), (∀ a b : Fin 3, dotProduct (v a) (M.mulVec (v b)) = 0) →
      ∀ x ∈ Submodule.span ℂ (Set.range v), ∀ y ∈ Submodule.span ℂ (Set.range v),
        dotProduct x (M.mulVec y) = 0 := by
    intro M hM x hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, rfl⟩; exact hM a b
      · simp
      · intro y₁ y₂ _ _ h1' h2'; rw [Matrix.mulVec_add, dotProduct_add, h1', h2', add_zero]
      · intro c y₁ _ h1'; rw [Matrix.mulVec_smul, dotProduct_smul, h1', smul_zero]
    · simp
    · intro x₁ x₂ _ _ h1' h2'; rw [add_dotProduct, h1', h2', add_zero]
    · intro c x₁ _ h1'; rw [smul_dotProduct, h1', smul_zero]
  refine ⟨u, hu_orth, fun a b => ⟨?_, ?_, ?_⟩⟩
  · exact hiso_span A₁ (fun i j => (hiso i j).1) _ (hu_mem a) _ (hu_mem b)
  · exact hiso_span A₂ (fun i j => (hiso i j).2.1) _ (hu_mem a) _ (hu_mem b)
  · exact hiso_span A₃ (fun i j => (hiso i j).2.2) _ (hu_mem a) _ (hu_mem b)

/-- Bilinear form evaluation `(M, u, w) ↦ dotProduct (ofE6 u) (M.mulVec (ofE6 w))` is continuous. -/
lemma continuous_eval_bilin :
    Continuous (fun p : M6 × E6 × E6 => dotProduct (ofE6 p.2.1) (p.1.mulVec (ofE6 p.2.2))) := by
  have hcoord : ∀ i : Fin 6, Continuous (fun x : E6 => ofE6 x i) := fun i =>
    PiLp.continuous_apply 2 (fun _ : Fin 6 => ℂ) i
  have hMcoord : ∀ i j : Fin 6, Continuous (fun M : M6 => M i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
  · exact (hcoord i).comp (continuous_fst.comp continuous_snd)
  · refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_
    · exact (hMcoord i j).comp continuous_fst
    · exact (hcoord j).comp (continuous_snd.comp continuous_snd)

/-- Main theorem in matrix form: any three `6 × 6` skew-symmetric matrices over `ℂ` share
a 3-dimensional isotropic subspace. -/
lemma main_matrix (A₁ A₂ A₃ : M6) (h1 : A₁ᵀ = -A₁) (h2 : A₂ᵀ = -A₂) (h3 : A₃ᵀ = -A₃) :
    ∃ U : Submodule ℂ V6, Module.finrank ℂ U = 3 ∧
      ∀ u ∈ U, ∀ w ∈ U,
        dotProduct u (A₁.mulVec w) = 0 ∧
        dotProduct u (A₂.mulVec w) = 0 ∧
        dotProduct u (A₃.mulVec w) = 0 := by
  rcases exists_generic_seq A₁ A₂ h1 h2 with ⟨t, ht_lim, ht_gen⟩
  have hex_orth : ∀ n : ℕ, ∃ u : Fin 3 → E6,
      Orthonormal ℂ u ∧
      ∀ a b : Fin 3,
        dotProduct (ofE6 (u a)) (((1 - t n) • A₁ + t n • refB1).mulVec (ofE6 (u b))) = 0 ∧
        dotProduct (ofE6 (u a)) (((1 - t n) • A₂ + t n • refB2).mulVec (ofE6 (u b))) = 0 ∧
        dotProduct (ofE6 (u a)) (A₃.mulVec (ofE6 (u b))) = 0 := by
    intro n
    rcases ht_gen n with ⟨hdet, lam, hlam_inj, hlam_root⟩
    set A1t := (1 - t n) • A₁ + t n • refB1
    set A2t := (1 - t n) • A₂ + t n • refB2
    have h1t : A1tᵀ = -A1t := by
      simp only [A1t, Matrix.transpose_add, Matrix.transpose_smul, h1, refB1_skew]; module
    have h2t : A2tᵀ = -A2t := by
      simp only [A2t, Matrix.transpose_add, Matrix.transpose_smul, h2, refB2_skew]; module
    rcases solve_generic h1t h2t h3 hdet lam hlam_inj hlam_root with ⟨v, hv_li, hv_iso⟩
    exact orthonormalize_three v hv_li hv_iso
  choose u hu_orth hu_iso using hex_orth
  let S : Set E6 := Metric.sphere (0 : E6) 1
  have hS_compact : IsCompact S := isCompact_sphere (0 : E6) 1
  let K : Set (E6 × E6 × E6) := S ×ˢ (S ×ˢ S)
  have hK_compact : IsCompact K := hS_compact.prod (hS_compact.prod hS_compact)
  let seq : ℕ → E6 × E6 × E6 := fun n => (u n 0, u n 1, u n 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ K := by
    intro n
    refine ⟨?_, ?_, ?_⟩
    · simp [S, seq, (hu_orth n).1 0]
    · simp [S, seq, (hu_orth n).1 1]
    · simp [S, seq, (hu_orth n).1 2]
  rcases hK_compact.tendsto_subseq hseq_mem with ⟨⟨u0, u1, u2⟩, _, φ, hφ_mono, hφ_lim⟩
  let uLim : Fin 3 → E6 := ![u0, u1, u2]
  have huLim_lim : ∀ k : Fin 3, Tendsto (fun n => u (φ n) k) atTop (𝓝 (uLim k)) := by
    intro k
    fin_cases k
    · exact (continuous_fst.tendsto _).comp hφ_lim
    · exact ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
    · exact ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_lim
  have huLim_orth : Orthonormal ℂ uLim := by
    rw [orthonormal_iff_ite]
    intro a b
    have hlim : Tendsto (fun n => inner ℂ (u (φ n) a) (u (φ n) b)) atTop
        (𝓝 (inner ℂ (uLim a) (uLim b))) :=
      (huLim_lim a).inner (huLim_lim b)
    have hconst : ∀ n : ℕ, inner ℂ (u (φ n) a) (u (φ n) b) = if a = b then (1 : ℂ) else 0 :=
      fun n => (orthonormal_iff_ite.mp (hu_orth (φ n))) a b
    simp_rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have ht_sub : Tendsto (fun n => t (φ n)) atTop (𝓝 0) := ht_lim.comp hφ_mono.tendsto_atTop
  have hA1_lim : Tendsto (fun n => (1 - t (φ n)) • A₁ + t (φ n) • refB1) atTop (𝓝 A₁) := by
    have hc : Continuous (fun z : ℂ => (1 - z) • A₁ + z • refB1) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : ((1 : ℂ) - 0) • A₁ + (0 : ℂ) • refB1 = A₁ := by simp
    have hcomp := (hc.tendsto 0).comp ht_sub
    rw [h0] at hcomp
    exact hcomp
  have hA2_lim : Tendsto (fun n => (1 - t (φ n)) • A₂ + t (φ n) • refB2) atTop (𝓝 A₂) := by
    have hc : Continuous (fun z : ℂ => (1 - z) • A₂ + z • refB2) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : ((1 : ℂ) - 0) • A₂ + (0 : ℂ) • refB2 = A₂ := by simp
    have hcomp := (hc.tendsto 0).comp ht_sub
    rw [h0] at hcomp
    exact hcomp
  have huLim_iso : ∀ a b : Fin 3,
      dotProduct (ofE6 (uLim a)) (A₁.mulVec (ofE6 (uLim b))) = 0 ∧
      dotProduct (ofE6 (uLim a)) (A₂.mulVec (ofE6 (uLim b))) = 0 ∧
      dotProduct (ofE6 (uLim a)) (A₃.mulVec (ofE6 (uLim b))) = 0 := by
    intro a b
    refine ⟨?_, ?_, ?_⟩
    · have hlim := (continuous_eval_bilin.tendsto (A₁, uLim a, uLim b)).comp
        (hA1_lim.prodMk_nhds ((huLim_lim a).prodMk_nhds (huLim_lim b)))
      have hzero : ∀ n : ℕ,
          dotProduct (ofE6 (u (φ n) a)) (((1 - t (φ n)) • A₁ + t (φ n) • refB1).mulVec (ofE6 (u (φ n) b))) = 0 :=
        fun n => (hu_iso (φ n) a b).1
      exact tendsto_nhds_unique hlim (by simp [Function.comp_def, hzero])
    · have hlim := (continuous_eval_bilin.tendsto (A₂, uLim a, uLim b)).comp
        (hA2_lim.prodMk_nhds ((huLim_lim a).prodMk_nhds (huLim_lim b)))
      have hzero : ∀ n : ℕ,
          dotProduct (ofE6 (u (φ n) a)) (((1 - t (φ n)) • A₂ + t (φ n) • refB2).mulVec (ofE6 (u (φ n) b))) = 0 :=
        fun n => (hu_iso (φ n) a b).2.1
      exact tendsto_nhds_unique hlim (by simp [Function.comp_def, hzero])
    · have hlim := (continuous_eval_bilin.tendsto (A₃, uLim a, uLim b)).comp
        ((tendsto_const_nhds (x := A₃)).prodMk_nhds ((huLim_lim a).prodMk_nhds (huLim_lim b)))
      have hzero : ∀ n : ℕ,
          dotProduct (ofE6 (u (φ n) a)) (A₃.mulVec (ofE6 (u (φ n) b))) = 0 :=
        fun n => (hu_iso (φ n) a b).2.2
      exact tendsto_nhds_unique hlim (by simp [Function.comp_def, hzero])
  let w : Fin 3 → V6 := fun k => ofE6 (uLim k)
  have hw_li : LinearIndependent ℂ w := by
    have hE_li : LinearIndependent ℂ uLim := huLim_orth.linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply Fintype.linearIndependent_iff.mp hE_li g
    ext i
    have := congrFun hg i
    simpa [w, ofE6, Finset.sum_apply] using this
  let U : Submodule ℂ V6 := Submodule.span ℂ (Set.range w)
  have hU_dim : Module.finrank ℂ U = 3 := by
    rw [finrank_span_eq_card hw_li, Fintype.card_fin]
  have hiso_span : ∀ (M : M6), (∀ a b : Fin 3, dotProduct (w a) (M.mulVec (w b)) = 0) →
      ∀ x ∈ U, ∀ y ∈ U, dotProduct x (M.mulVec y) = 0 := by
    intro M hM x hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, rfl⟩; exact hM a b
      · simp
      · intro y₁ y₂ _ _ h1' h2'; rw [Matrix.mulVec_add, dotProduct_add, h1', h2', add_zero]
      · intro c y₁ _ h1'; rw [Matrix.mulVec_smul, dotProduct_smul, h1', smul_zero]
    · simp
    · intro x₁ x₂ _ _ h1' h2'; rw [add_dotProduct, h1', h2', add_zero]
    · intro c x₁ _ h1'; rw [smul_dotProduct, h1', smul_zero]
  refine ⟨U, hU_dim, fun x hx y hy => ⟨?_, ?_, ?_⟩⟩
  · exact hiso_span A₁ (fun a b => (huLim_iso a b).1) x hx y hy
  · exact hiso_span A₂ (fun a b => (huLim_iso a b).2.1) x hx y hy
  · exact hiso_span A₃ (fun a b => (huLim_iso a b).2.2) x hx y hy

/-- Assembly of `OMA.S_mo_486801.main`. -/
theorem main_proof : type_of% @OMA.S_mo_486801.main := by
  intro α halt
  let A0 := bilinMatrix (α 0)
  let A1 := bilinMatrix (α 1)
  let A2 := bilinMatrix (α 2)
  have h0 : A0ᵀ = -A0 := bilinMatrix_transpose (α 0) (halt 0)
  have h1 : A1ᵀ = -A1 := bilinMatrix_transpose (α 1) (halt 1)
  have h2 : A2ᵀ = -A2 := bilinMatrix_transpose (α 2) (halt 2)
  rcases main_matrix A0 A1 A2 h0 h1 h2 with ⟨U, hUdim, hUiso⟩
  refine ⟨U, hUdim, ?_⟩
  intro i u hu w hw
  rw [bilin_eq_dotProduct]
  fin_cases i
  · exact (hUiso u hu w hw).1
  · exact (hUiso u hu w hw).2.1
  · exact (hUiso u hu w hw).2.2

end OMA.P_mo_486801

theorem OMA.solution : type_of% @OMA.S_mo_486801.main :=
  OMA.P_mo_486801.main_proof
