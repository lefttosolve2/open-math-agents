import OMAStatements.S_mo_513088
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.Away.Basic

open OMA.S_mo_513088

namespace Mathoverflow513088

open scoped Classical

private lemma mul_comm_mem_commutator {G : Type} [Group G] {H K : Subgroup G}
    {a b : G} (ha : a ∈ H) (hb : b ∈ K) : a * b * a⁻¹ * b⁻¹ ∈ ⁅H, K⁆ :=
  Subgroup.commutator_mem_commutator ha hb

/-! ### Section 1: Polynomiality of a `Z`-group-scheme representation `PGL_d -> GL_n` on `SL_d` -/

private abbrev zc (p : ℕ) (K : Type) [Field K] [CharP K p] : ZMod p →+* K :=
  ZMod.castHom (dvd_refl p) K

private lemma single_mul_single_eq {d : ℕ} {K : Type} [CommRing K]
    (i j k l : Fin d) (a b : K) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  by_cases h : j = k
  · subst h; simp [Matrix.single_mul_single_same]
  · simp only [h, ↓reduceIte]
    ext r s; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hjt : j = t
    · subst hjt; simp [Ne.symm h]
    · simp [hjt]

private lemma diagonal_mul_single_eq {d : ℕ} {K : Type} [CommRing K]
    (δ : Fin d → K) (i j : Fin d) (a : K) :
    Matrix.diagonal δ * Matrix.single i j a = Matrix.single i j (δ i * a) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single r (fun t _ htr => by simp [htr.symm])
    (fun h => (h (Finset.mem_univ r)).elim)]
  by_cases h : i = r ∧ j = s <;> simp [h]

private lemma single_mul_diagonal_eq {d : ℕ} {K : Type} [CommRing K]
    (δ : Fin d → K) (i j : Fin d) (a : K) :
    Matrix.single i j a * Matrix.diagonal δ = Matrix.single i j (a * δ j) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single s (fun t _ hts => by simp [hts])
    (fun h => (h (Finset.mem_univ s)).elim)]
  by_cases h : i = r ∧ j = s <;> simp [h]

private noncomputable def slToGL {d : ℕ} {R : Type} [CommRing R] (g : Matrix (Fin d) (Fin d) R)
    (hg : g.det = 1) : Matrix.GeneralLinearGroup (Fin d) R :=
  Matrix.GeneralLinearGroup.mk'' g (hg.symm ▸ isUnit_one)

private def toPGL {d : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin d) K) :
    PGL d K :=
  QuotientGroup.mk' (scalarSubgroup d K) g

private noncomputable def slToPGL {d : ℕ} {K : Type} [Field K] (g : Matrix (Fin d) (Fin d) K)
    (hg : g.det = 1) : PGL d K :=
  toPGL (slToGL g hg)

private lemma slToPGL_mul {d : ℕ} {K : Type} [Field K] {g₁ g₂ : Matrix (Fin d) (Fin d) K}
    (h₁ : g₁.det = 1) (h₂ : g₂.det = 1) :
    slToPGL (g₁ * g₂) (by rw [Matrix.det_mul, h₁, h₂, mul_one]) = slToPGL g₁ h₁ * slToPGL g₂ h₂ := by
  unfold slToPGL toPGL
  rw [← map_mul]; exact congrArg (QuotientGroup.mk' (scalarSubgroup d K)) (Units.ext rfl)

private lemma slToPGL_congr {d : ℕ} {K : Type} [Field K] {g₁ g₂ : Matrix (Fin d) (Fin d) K}
    (h₁ : g₁.det = 1) (h₂ : g₂.det = 1) (h : g₁ = g₂) :
    slToPGL g₁ h₁ = slToPGL g₂ h₂ := by
  subst h; rfl

private lemma exists_sl_polys {d n : ℕ} (ρ : PGLSchemeRep d n) :
    ∃ (D : ℕ) (Q : Fin n → Fin n → MvPolynomial (Fin d × Fin d) ℤ),
      (∀ i j, (Q i j).totalDegree ≤ D) ∧
      ∀ (K : Type) [Field K] (g : Matrix (Fin d) (Fin d) K) (hg : g.det = 1) (i j : Fin n),
        (ρ.evalPGL K (slToPGL g hg)).val i j =
          MvPolynomial.eval₂ (Int.castRingHom K) (fun p => g p.1 p.2) (Q i j) := by
  let Poly := MvPolynomial (Fin d × Fin d) ℤ
  let Xmat : Matrix (Fin d) (Fin d) Poly := fun i j => MvPolynomial.X (i, j)
  let Δ : Poly := Xmat.det
  let A : Type := Localization.Away Δ
  have hΔA : IsUnit (algebraMap Poly A Δ) := IsLocalization.Away.algebraMap_isUnit Δ
  let XmatA : Matrix (Fin d) (Fin d) A := (algebraMap Poly A).mapMatrix Xmat
  have hdetA : IsUnit XmatA.det := by
    change IsUnit ((algebraMap Poly A).mapMatrix Xmat).det
    rw [← RingHom.map_det]; exact hΔA
  let gU : Matrix.GeneralLinearGroup (Fin d) A := Matrix.GeneralLinearGroup.mk'' XmatA hdetA
  let M : Matrix (Fin n) (Fin n) A := (ρ.toHom A gU).val
  have hsurj : ∀ i j : Fin n, ∃ (q : Poly) (m : ℕ),
      M i j * algebraMap Poly A (Δ ^ m) = algebraMap Poly A q := fun i j => by
    obtain ⟨⟨q, ⟨_, m, rfl⟩⟩, hq⟩ := IsLocalization.surj (Submonoid.powers Δ) (M i j)
    exact ⟨q, m, hq⟩
  choose Q expQ hQsec using hsurj
  let D : ℕ := Finset.univ.sup (fun p : Fin n × Fin n => (Q p.1 p.2).totalDegree)
  refine ⟨D, Q, fun i j => Finset.le_sup (f := fun p : Fin n × Fin n => (Q p.1 p.2).totalDegree)
    (Finset.mem_univ (i, j)), fun K _ g hg i j => ?_⟩
  let ev : Poly →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun p => g p.1 p.2)
  have hevMat : ev.mapMatrix Xmat = g := Matrix.ext fun r s => MvPolynomial.eval₂_X _ _ (r, s)
  have hevΔ : ev Δ = 1 := by
    change ev Xmat.det = 1; rw [RingHom.map_det, hevMat, hg]
  have huΔ : IsUnit (ev Δ) := hevΔ.symm ▸ isUnit_one
  let φ : A →+* K := IsLocalization.Away.lift (S := A) Δ huΔ
  have hφ_alg : ∀ f : Poly, φ (algebraMap Poly A f) = ev f :=
    IsLocalization.Away.lift_eq (S := A) Δ huΔ
  have hmapU : Matrix.GeneralLinearGroup.map φ gU = slToGL g hg :=
    Units.ext (Matrix.ext fun r s =>
      (hφ_alg (MvPolynomial.X (r, s))).trans (MvPolynomial.eval₂_X _ _ (r, s)))
  have hnat : Matrix.GeneralLinearGroup.map φ (ρ.toHom A gU) = ρ.toHom K (slToGL g hg) :=
    (ρ.map_ringHom φ gU).trans (congrArg (ρ.toHom K) hmapU)
  have hentry : (ρ.evalPGL K (slToPGL g hg)).val i j = φ (M i j) := by
    change (ρ.toHom K (slToGL g hg)).val i j = φ (M i j)
    rw [← hnat]; rfl
  have hφQ : ev (Q i j) = φ (M i j) := by
    rw [← hφ_alg (Q i j), ← hQsec i j, map_mul, hφ_alg, map_pow, hevΔ, one_pow, mul_one]
  exact hentry.trans hφQ.symm

/-! ### Section 2: Cauchy-Binet and Plucker minor criterion for subspace invariance -/

private abbrev Subk (k n : ℕ) : Type :=
  {I : Fin k → Fin n // StrictMono I}

private def compound (k : ℕ) {n : ℕ} {K : Type} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) : Matrix (Subk k n) (Subk k n) K :=
  fun I J => (A.submatrix I.1 J.1).det

private lemma cauchy_binet {k n : ℕ} {K : Type} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin k) K) (I : Fin k → Fin n) :
    ((A * B).submatrix I id).det =
      ∑ J : Subk k n, (A.submatrix I J.1).det * (B.submatrix J.1 id).det := by
  have hLHS : ((A * B).submatrix I id).det =
      ∑ f : Fin k → Fin n, (A.submatrix I f).det * ∏ r : Fin k, B (f r) r := by
    rw [Matrix.det_apply]
    simp_rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    have hstep : ∀ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • (∏ r : Fin k, ∑ j : Fin n, A (I (σ r)) j * B j r) =
        ∑ f : Fin k → Fin n,
          (Equiv.Perm.sign σ • ∏ r : Fin k, A (I (σ r)) (f r)) * ∏ r : Fin k, B (f r) r := by
      intro σ
      rw [Fintype.prod_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, smul_mul_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_mul, Matrix.det_apply]
    rfl
  rw [hLHS]
  let injSet : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun f : Fin k → Fin n => Function.Injective f
  have hfilt : (∑ f : Fin k → Fin n, (A.submatrix I f).det * ∏ r : Fin k, B (f r) r) =
      ∑ f ∈ injSet, (A.submatrix I f).det * ∏ r : Fin k, B (f r) r := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_).symm
    simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hnot : ∃ r₁ r₂ : Fin k, f r₁ = f r₂ ∧ r₁ ≠ r₂ := by
      by_contra hall; push Not at hall; exact hf fun r₁ r₂ he => hall r₁ r₂ he
    obtain ⟨r₁, r₂, hfeq, hne⟩ := hnot
    have hdet0 : (A.submatrix I f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => congrArg (A (I r)) hfeq)
    rw [hdet0, zero_mul]
  rw [hfilt]
  have hRHS : (∑ J : Subk k n, (A.submatrix I J.1).det * (B.submatrix J.1 id).det) =
      ∑ p : Subk k n × Equiv.Perm (Fin k),
        (A.submatrix I (p.1.1 ∘ p.2)).det * ∏ r : Fin k, B (p.1.1 (p.2 r)) r := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Matrix.det_apply (B.submatrix J.1 id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hcol : A.submatrix I (J.1 ∘ τ) = (A.submatrix I J.1).submatrix id τ := rfl
    rw [hcol, Matrix.det_permute']
    have h1 : (A.submatrix I J.1).det *
        (Equiv.Perm.sign τ • ∏ i : Fin k, B.submatrix J.1 id (τ i) i) =
        Equiv.Perm.sign τ • ((A.submatrix I J.1).det *
          ∏ i : Fin k, B.submatrix J.1 id (τ i) i) := mul_smul_comm _ _ _
    rw [h1]
    rw [Units.smul_def, zsmul_eq_mul, mul_assoc]
    simp only [Matrix.submatrix_apply, id_eq]
  rw [hRHS]
  refine (Finset.sum_bij (fun (p : Subk k n × Equiv.Perm (Fin k)) _ => p.1.1 ∘ p.2)
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2.injective.comp p.2.injective⟩)
    (fun ⟨J₁, τ₁⟩ _ ⟨J₂, τ₂⟩ _ heq => by
      have hrange : Set.range J₁.1 = Set.range J₂.1 := by
        ext x; constructor
        · rintro ⟨r, rfl⟩
          exact ⟨τ₂ (τ₁.symm r), by simpa using (congrFun heq (τ₁.symm r)).symm⟩
        · rintro ⟨r, rfl⟩
          exact ⟨τ₁ (τ₂.symm r), by simpa using congrFun heq (τ₂.symm r)⟩
      have hJ : J₁ = J₂ := Subtype.ext ((StrictMono.range_inj J₁.2 J₂.2).mp hrange)
      subst hJ
      exact Prod.ext rfl (Equiv.ext fun r => J₁.2.injective (congrFun heq r)))
    (fun f hf => by
      have hf' : Function.Injective f := (Finset.mem_filter.mp hf).2
      let S : Finset (Fin n) := Finset.univ.image f
      have hcard : S.card = k := by rw [Finset.card_image_of_injective _ hf', Finset.card_fin]
      let iso := S.orderIsoOfFin hcard
      let g : Fin k → Fin k := fun r =>
        iso.toEquiv.symm ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩
      have hginj : Function.Injective g := fun _ _ h =>
        hf' (congrArg Subtype.val (iso.toEquiv.symm.injective h))
      refine ⟨(⟨fun r => (iso r).1, fun _ _ hab => iso.strictMono hab⟩,
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)), Finset.mem_univ _, ?_⟩
      funext r
      exact congrArg Subtype.val
        (iso.toEquiv.apply_symm_apply ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩))
    (fun _ _ => rfl)).symm

private lemma exists_nonzero_minor {k n : ℕ} {K : Type} [Field K]
    (B : Matrix (Fin n) (Fin k) K) (hli : LinearIndependent K (fun s : Fin k => fun i => B i s)) :
    ∃ I₀ : Subk k n, (B.submatrix I₀.1 id).det ≠ 0 := by
  have hrows : ∃ I : Fin k → Fin n, (B.submatrix I id).det ≠ 0 := by
    have hspan : Submodule.span K (Set.range fun i : Fin n => (fun s : Fin k => B i s)) = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ_ne, hφ_van⟩ : ∃ φ : (Fin k → K) →ₗ[K] K, φ ≠ 0 ∧
          ∀ v ∈ Submodule.span K (Set.range fun i : Fin n => fun s : Fin k => B i s), φ v = 0 := by
        let S := Submodule.span K (Set.range fun i : Fin n => fun s : Fin k => B i s)
        have hex : ∃ v : Fin k → K, v ∉ S := by
          by_contra hall; push Not at hall
          exact hne (eq_top_iff.mpr fun v _ => hall v)
        obtain ⟨v₀, hv₀⟩ := hex
        let q : (Fin k → K) ⧸ S := Submodule.Quotient.mk v₀
        have hq : q ≠ 0 := fun h => hv₀ ((Submodule.Quotient.mk_eq_zero S).mp h)
        let bQ := Module.Basis.ofVectorSpace K ((Fin k → K) ⧸ S)
        have hex_i : ∃ idx, bQ.repr q idx ≠ 0 := by
          by_contra hall; push Not at hall
          exact hq (bQ.repr.injective (by ext idx; simp [hall idx]))
        obtain ⟨idx, hidx⟩ := hex_i
        let ψ : (Fin k → K) ⧸ S →ₗ[K] K := bQ.coord idx
        refine ⟨ψ.comp S.mkQ, fun h0 => hidx (LinearMap.congr_fun h0 v₀), fun v hv => by
          change ψ (Submodule.Quotient.mk v) = 0
          rw [(Submodule.Quotient.mk_eq_zero S).mpr hv, map_zero]⟩
      let c : Fin k → K := fun s => φ (Pi.single s 1)
      have hc0 : ∑ s : Fin k, c s • (fun i : Fin n => B i s) = 0 := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have heq : (fun s : Fin k => B i s) = ∑ s : Fin k, B i s • Pi.single s (1 : K) := by
          funext s; simp [Pi.single_apply]
        have hvan : φ (fun s : Fin k => B i s) = 0 := hφ_van _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [heq, map_sum] at hvan
        simpa [c, mul_comm] using hvan
      have hall0 : ∀ s : Fin k, c s = 0 :=
        Fintype.linearIndependent_iff.mp hli c hc0
      refine hφ_ne (LinearMap.ext fun v => ?_)
      have hv : v = ∑ s : Fin k, v s • Pi.single s (1 : K) := by funext s; simp [Pi.single_apply]
      rw [hv, map_sum]; simp [c, hall0]
    obtain ⟨T, hTsub, hTsp, hTli⟩ := exists_linearIndependent K
      (Set.range fun i : Fin n => fun s : Fin k => B i s)
    rw [hspan] at hTsp
    have hTsp' : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : T → Fin k → K)) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact hTsp.ge
    let bT : Module.Basis T K (Fin k → K) := Module.Basis.mk hTli hTsp'
    have hTfin : T.Finite := (Set.toFinite _).subset hTsub
    let _ : Fintype T := hTfin.fintype
    have hcardT : Fintype.card T = k := by
      have hfr := Module.finrank_eq_card_basis bT
      rw [Module.finrank_fin_fun] at hfr; exact hfr.symm
    let eT : Fin k ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardT])
    have hI : ∀ r : Fin k, ∃ i : Fin n, (fun s : Fin k => B i s) = (eT r).1 :=
      fun r => hTsub (eT r).2
    choose I hI_eq using hI
    refine ⟨I, ?_⟩
    let M : Matrix (Fin k) (Fin k) K := fun r s => (bT (eT r)) s
    have hmat : B.submatrix I id = M := by
      ext r s
      have hb : bT (eT r) = (eT r).1 := Module.Basis.mk_apply hTli hTsp' (eT r)
      change B (I r) s = (bT (eT r)) s; rw [hb, ← hI_eq r]
    rw [hmat]
    intro hdet0
    have hli' : LinearIndependent K (fun r : Fin k => bT (eT r)) :=
      bT.linearIndependent.comp eT eT.injective
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    have hsum : ∑ r : Fin k, v r • bT (eT r) = 0 := by
      funext s
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.vecMul, dotProduct, M] using congrFun hv0 s
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli' v hsum))
  obtain ⟨I, hI⟩ := hrows
  have hinj : Function.Injective I := by
    intro r₁ r₂ heq; by_contra hne
    exact hI (Matrix.det_zero_of_row_eq hne (funext fun s => congrArg (B · s) heq))
  let S : Finset (Fin n) := Finset.univ.image I
  have hcard : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let iso := S.orderIsoOfFin hcard
  let g : Fin k → Fin k := fun r =>
    iso.toEquiv.symm ⟨I r, Finset.mem_image_of_mem I (Finset.mem_univ r)⟩
  have hginj : Function.Injective g := fun _ _ h =>
    hinj (congrArg Subtype.val (iso.toEquiv.symm.injective h))
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hIcomp : I = (fun r => (iso r).1) ∘ τ := funext fun r =>
    (congrArg Subtype.val
      (iso.toEquiv.apply_symm_apply ⟨I r, Finset.mem_image_of_mem I (Finset.mem_univ r)⟩)).symm
  refine ⟨⟨fun r => (iso r).1, fun _ _ hab => iso.strictMono hab⟩, fun h0 => hI ?_⟩
  have hsub : B.submatrix I id = (B.submatrix (fun r => (iso r).1) id).submatrix τ id := by
    rw [hIcomp]; rfl
  rw [hsub, Matrix.det_permute]; change _ * (B.submatrix (fun r => (iso r).1) id).det = 0
  rw [h0, mul_zero]

private lemma plucker_commutator_fix {d n k : ℕ} {K : Type} [Field K]
    (ρ : PGLSchemeRep d n) (Γ : Subgroup (PGL d K)) (V : Submodule K (Fin n → K))
    (bV : Module.Basis (Fin k) K V) (hinv : IsSubspaceInvariant ρ Γ V) :
    let B : Matrix (Fin n) (Fin k) K := fun i s => (bV s).1 i
    let w : Subk k n → K := fun I => (B.submatrix I.1 id).det
    ∀ g ∈ ⁅Γ, Γ⁆, (compound k (ρ.evalPGL K g).val).mulVec w = w := by
  intro B w
  have hmem : ∀ g ∈ Γ, ∀ v ∈ V, (ρ.evalPGL K g).val.mulVec v ∈ V := fun g hg v hv => by
    rw [← hinv g hg]; exact ⟨v, hv, rfl⟩
  let matC : ∀ g : Γ, Matrix (Fin k) (Fin k) K := fun g r s =>
    bV.repr ⟨(ρ.evalPGL K g.1).val.mulVec (bV s).1, hmem g.1 g.2 (bV s).1 (bV s).2⟩ r
  have hmulB : ∀ g : Γ, (ρ.evalPGL K g.1).val * B = B * matC g := fun g => by
    ext i s
    have hrep := bV.sum_repr
      ⟨(ρ.evalPGL K g.1).val.mulVec (bV s).1, hmem g.1 g.2 (bV s).1 (bV s).2⟩
    have hi := congrFun (congrArg Subtype.val hrep) i
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower] at hi
    change (∑ x : Fin n, (ρ.evalPGL K g.1).val i x * (bV s).1 x) = _
    calc ∑ x : Fin n, (ρ.evalPGL K g.1).val i x * (bV s).1 x
        = ((ρ.evalPGL K g.1).val.mulVec (bV s).1) i := rfl
      _ = ∑ x : Fin k, bV.repr ⟨(ρ.evalPGL K g.1).val.mulVec (bV s).1,
            hmem g.1 g.2 (bV s).1 (bV s).2⟩ x * (bV x).1 i := hi.symm
      _ = ∑ x : Fin k, (bV x).1 i * bV.repr ⟨(ρ.evalPGL K g.1).val.mulVec (bV s).1,
            hmem g.1 g.2 (bV s).1 (bV s).2⟩ x :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hC_one : matC 1 = 1 := by
    ext r s
    have hsub : (⟨(ρ.evalPGL K (1 : PGL d K)).val.mulVec (bV s).1,
        hmem 1 (one_mem Γ) (bV s).1 (bV s).2⟩ : V) = bV s := by
      apply Subtype.ext
      change (ρ.evalPGL K 1).val.mulVec (bV s).1 = (bV s).1
      rw [map_one]; exact Matrix.one_mulVec _
    have h1 : matC 1 r s = bV.repr (bV s) r := congrArg (fun v => bV.repr v r) hsub
    rw [h1, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    by_cases h : s = r
    · subst h; simp
    · simp [h, Ne.symm h]
  have hC_mul : ∀ g₁ g₂ : Γ, matC (g₁ * g₂) = matC g₁ * matC g₂ := fun g₁ g₂ => by
    have hBC : B * matC (g₁ * g₂) = B * (matC g₁ * matC g₂) := by
      rw [← hmulB (g₁ * g₂)]
      have hρ : (ρ.evalPGL K (g₁ * g₂).1).val =
          (ρ.evalPGL K g₁.1).val * (ρ.evalPGL K g₂.1).val := by
        change (ρ.evalPGL K (g₁.1 * g₂.1)).val = _; rw [map_mul]; rfl
      rw [hρ, Matrix.mul_assoc, hmulB g₂, ← Matrix.mul_assoc, hmulB g₁, Matrix.mul_assoc]
    ext r s
    have hcol : ∑ t : Fin k, matC (g₁ * g₂) t s • bV t =
        ∑ t : Fin k, (matC g₁ * matC g₂) t s • bV t := by
      apply Subtype.ext; funext i
      have h1 := congrFun (congrFun hBC i) s
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower]
      change (∑ x : Fin k, (bV x).1 i * matC (g₁ * g₂) x s) =
        ∑ x : Fin k, (bV x).1 i * (matC g₁ * matC g₂) x s at h1
      calc ∑ x : Fin k, matC (g₁ * g₂) x s * (bV x).1 i
          = ∑ x : Fin k, (bV x).1 i * matC (g₁ * g₂) x s :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = ∑ x : Fin k, (bV x).1 i * (matC g₁ * matC g₂) x s := h1
        _ = ∑ x : Fin k, (matC g₁ * matC g₂) x s * (bV x).1 i :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bV.linearIndependent
      (fun t => matC (g₁ * g₂) t s - (matC g₁ * matC g₂) t s)
      (by simp [sub_smul, Finset.sum_sub_distrib, hcol]) r)
  let detHom : Γ →* Kˣ :=
    { toFun := fun g =>
        ⟨(matC g).det, (matC g⁻¹).det,
          by rw [← Matrix.det_mul, ← hC_mul, mul_inv_cancel, hC_one, Matrix.det_one],
          by rw [← Matrix.det_mul, ← hC_mul, inv_mul_cancel, hC_one, Matrix.det_one]⟩
      map_one' := Units.ext (by change (matC 1).det = 1; rw [hC_one, Matrix.det_one])
      map_mul' := fun g₁ g₂ => Units.ext (by change (matC (g₁ * g₂)).det = (matC g₁).det * (matC g₂).det; rw [hC_mul, Matrix.det_mul]) }
  have hscale : ∀ g : Γ, (compound k (ρ.evalPGL K g.1).val).mulVec w = (detHom g).val • w := by
    intro g; funext I
    change (∑ J : Subk k n, (compound k (ρ.evalPGL K g.1).val) I J * w J) =
      (matC g).det * (B.submatrix I.1 id).det
    change (∑ J : Subk k n, ((ρ.evalPGL K g.1).val.submatrix I.1 J.1).det * (B.submatrix J.1 id).det) = _
    rw [← cauchy_binet, hmulB g]
    have hsub : (B * matC g).submatrix I.1 id = B.submatrix I.1 id * matC g := rfl
    rw [hsub, Matrix.det_mul, mul_comm]
  have hcomm_sub : ⁅Γ, Γ⁆ ≤ Γ := Subgroup.commutator_le_self Γ
  intro g hg
  have hdet1 : ∀ x ∈ ⁅Γ, Γ⁆, ∀ hx : x ∈ Γ, detHom ⟨x, hx⟩ = 1 := by
    intro x hx
    rw [Subgroup.commutator_def] at hx
    refine Subgroup.closure_induction
      (fun _ hmem' hx' => by
        rcases hmem' with ⟨a, ha, b, hb, rfl⟩
        change detHom ⟨a * b * a⁻¹ * b⁻¹, hx'⟩ = 1
        have heq : (⟨a * b * a⁻¹ * b⁻¹, hx'⟩ : Γ) =
            (⟨a, ha⟩ : Γ) * ⟨b, hb⟩ * (⟨a, ha⟩ : Γ)⁻¹ * (⟨b, hb⟩ : Γ)⁻¹ := rfl
        rw [heq, map_mul, map_mul, map_mul, map_inv, map_inv]
        have hc : detHom ⟨a, ha⟩ * detHom ⟨b, hb⟩ = detHom ⟨b, hb⟩ * detHom ⟨a, ha⟩ := mul_comm _ _
        simp [mul_assoc, hc])
      (fun _ => map_one detHom)
      (fun x y hxm hym ihx ihy _ => by
        have hx' : x ∈ Γ := hcomm_sub (by rwa [Subgroup.commutator_def])
        have hy' : y ∈ Γ := hcomm_sub (by rwa [Subgroup.commutator_def])
        change detHom (⟨x, hx'⟩ * ⟨y, hy'⟩) = 1
        rw [map_mul, ihx hx', ihy hy', one_mul])
      (fun x hxm ihx _ => by
        have hx0 : x ∈ Γ := hcomm_sub (by rwa [Subgroup.commutator_def])
        change detHom (⟨x, hx0⟩⁻¹) = 1
        rw [map_inv, ihx hx0, inv_one]) hx
  have hs := hscale ⟨g, hcomm_sub hg⟩
  rw [hdet1 g hg (hcomm_sub hg)] at hs
  simpa using hs

private lemma plucker_recover_subspace {n k : ℕ} {K : Type} [Field K]
    (V : Submodule K (Fin n → K)) (bV : Module.Basis (Fin k) K V)
    (A : Matrix (Fin n) (Fin n) K)
    (hfix : let B : Matrix (Fin n) (Fin k) K := fun i s => (bV s).1 i
            let w : Subk k n → K := fun I => (B.submatrix I.1 id).det
            (compound k A).mulVec w = w) :
    ∀ v ∈ V, A.mulVec v ∈ V := by
  let B : Matrix (Fin n) (Fin k) K := fun i s => (bV s).1 i
  let w : Subk k n → K := fun I => (B.submatrix I.1 id).det
  have hminor_all : ∀ I : Fin k → Fin n,
      ((A * B).submatrix I id).det = (B.submatrix I id).det := fun I => by
    by_cases hinj : Function.Injective I
    · let S : Finset (Fin n) := Finset.univ.image I
      have hcard : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let iso := S.orderIsoOfFin hcard
      let g : Fin k → Fin k := fun r =>
        iso.toEquiv.symm ⟨I r, Finset.mem_image_of_mem I (Finset.mem_univ r)⟩
      have hginj : Function.Injective g := fun _ _ h =>
        hinj (congrArg Subtype.val (iso.toEquiv.symm.injective h))
      let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      let I' : Subk k n := ⟨fun r => (iso r).1, fun _ _ hab => iso.strictMono hab⟩
      have hI : I = I'.1 ∘ τ := funext fun r =>
        (congrArg Subtype.val
          (iso.toEquiv.apply_symm_apply ⟨I r, Finset.mem_image_of_mem I (Finset.mem_univ r)⟩)).symm
      have h1 : (A * B).submatrix I id = ((A * B).submatrix I'.1 id).submatrix τ id := by
        rw [hI]; rfl
      have h2 : B.submatrix I id = (B.submatrix I'.1 id).submatrix τ id := by rw [hI]; rfl
      rw [h1, h2, Matrix.det_permute, Matrix.det_permute, cauchy_binet]
      have hfI : (∑ J : Subk k n, (A.submatrix I'.1 J.1).det * (B.submatrix J.1 id).det) =
          (B.submatrix I'.1 id).det := congrFun hfix I'
      rw [hfI]
    · have hnot : ∃ r₁ r₂ : Fin k, I r₁ = I r₂ ∧ r₁ ≠ r₂ := by
        by_contra hall; push Not at hall; exact hinj fun r₁ r₂ he => hall r₁ r₂ he
      obtain ⟨r₁, r₂, he, hne⟩ := hnot
      rw [Matrix.det_zero_of_row_eq hne (funext fun s => congrArg ((A * B) · s) he),
          Matrix.det_zero_of_row_eq hne (funext fun s => congrArg (B · s) he)]
  have hBli : LinearIndependent K (fun s : Fin k => fun i : Fin n => B i s) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp bV.linearIndependent c (Subtype.ext (funext fun i => ?_))
    simpa [B] using congrFun hc i
  obtain ⟨I₀, hI₀⟩ := exists_nonzero_minor B hBli
  let M₀ : Matrix (Fin k) (Fin k) K := B.submatrix I₀.1 id
  have hM₀ : IsUnit M₀.det := isUnit_iff_ne_zero.mpr hI₀
  have hbasis : ∀ s : Fin k, A.mulVec (bV s).1 ∈ V := fun s => by
    let u : Fin n → K := A.mulVec (bV s).1
    let c : Fin k → K := M₀⁻¹.mulVec (fun r => u (I₀.1 r))
    let v₀ : Fin n → K := ∑ t : Fin k, c t • (bV t).1
    have hv₀ : v₀ ∈ V := Submodule.sum_mem V fun t _ => Submodule.smul_mem V (c t) (bV t).2
    let u' : Fin n → K := u - v₀
    have hu'I : ∀ r : Fin k, u' (I₀.1 r) = 0 := fun r => by
      have hmul : (M₀.mulVec c) r = u (I₀.1 r) := by
        simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₀ hM₀, Matrix.one_mulVec]
      have hv₀r : v₀ (I₀.1 r) = (M₀.mulVec c) r := by
        simp only [v₀, M₀, B, Matrix.mulVec, dotProduct,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      change u (I₀.1 r) - v₀ (I₀.1 r) = 0
      rw [hv₀r, hmul, sub_self]
    let bord : (Fin (k + 1) → Fin n) → (Fin n → K) → Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      fun L z r col => Fin.lastCases (z (L r)) (fun t => B (L r) t) col
    have hbord_exp : ∀ (L : Fin (k + 1) → Fin n) (z : Fin n → K),
        (bord L z).det = ∑ r : Fin (k + 1),
          (-1 : K) ^ (r.val + k) * z (L r) * (B.submatrix (L ∘ r.succAbove) id).det := by
      intro L z
      rw [Matrix.det_succ_column _ (Fin.last k)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hlast : bord L z r (Fin.last k) = z (L r) := Fin.lastCases_last
      have hsub : (bord L z).submatrix r.succAbove (Fin.last k).succAbove =
          B.submatrix (L ∘ r.succAbove) id := by
        ext a b
        change bord L z (r.succAbove a) ((Fin.last k).succAbove b) = B (L (r.succAbove a)) b
        simp only [bord, Fin.succAbove_last, Fin.lastCases_castSucc]
      rw [hlast, hsub, Fin.val_last]
    have hbord_u : ∀ L : Fin (k + 1) → Fin n, (bord L u).det = 0 := fun L => by
      rw [hbord_exp]
      simp_rw [← hminor_all]
      let bordA : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
        fun r col => Fin.lastCases (u (L r)) (fun t => (A * B) (L r) t) col
      have hexpA : bordA.det = ∑ r : Fin (k + 1),
          (-1 : K) ^ (r.val + k) * u (L r) * ((A * B).submatrix (L ∘ r.succAbove) id).det := by
        rw [Matrix.det_succ_column _ (Fin.last k)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hlast : bordA r (Fin.last k) = u (L r) := Fin.lastCases_last
        have hsub : bordA.submatrix r.succAbove (Fin.last k).succAbove =
            (A * B).submatrix (L ∘ r.succAbove) id := by
          ext a b
          change bordA (r.succAbove a) ((Fin.last k).succAbove b) = (A * B) (L (r.succAbove a)) b
          simp only [bordA, Fin.succAbove_last, Fin.lastCases_castSucc]
        rw [hlast, hsub, Fin.val_last]
      rw [← hexpA]
      refine Matrix.det_zero_of_column_eq (i := s.castSucc) (j := Fin.last k)
        (Fin.castSucc_ne_last s) fun r => ?_
      simp only [bordA, Fin.lastCases_castSucc, Fin.lastCases_last]; rfl
    have hbord_bV : ∀ (L : Fin (k + 1) → Fin n) (t : Fin k), (bord L (bV t).1).det = 0 :=
      fun L t => Matrix.det_zero_of_column_eq (i := t.castSucc) (j := Fin.last k)
        (Fin.castSucc_ne_last t) fun r => by
          simp [bord, B]
    have hu'0 : u' = 0 := funext fun j => by
      let L : Fin (k + 1) → Fin n := Fin.snoc I₀.1 j
      have hdet_u' : (bord L u').det = 0 := by
        rw [hbord_exp]
        have hlin : (∑ r : Fin (k + 1),
            (-1 : K) ^ (r.val + k) * u' (L r) * (B.submatrix (L ∘ r.succAbove) id).det) =
            (bord L u).det - ∑ t : Fin k, c t * (bord L (bV t).1).det := by
          simp only [hbord_exp, Finset.mul_sum]
          conv_rhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hu'r : u' (L r) = u (L r) - ∑ t : Fin k, c t * (bV t).1 (L r) := by
            simp [u', v₀]
          rw [hu'r, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
          refine congrArg (_ - ·) (Finset.sum_congr rfl fun t _ => by ring)
        rw [hlin, hbord_u L]; simp [hbord_bV L]
      rw [hbord_exp, Fin.sum_univ_castSucc] at hdet_u'
      have hinit : (∑ t : Fin k, (-1 : K) ^ (t.castSucc.val + k) * u' (L t.castSucc) *
          (B.submatrix (L ∘ t.castSucc.succAbove) id).det) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          simp [L, Fin.snoc_castSucc, hu'I t]
      rw [hinit, zero_add] at hdet_u'
      have hLlast : L (Fin.last k) = j := Fin.snoc_last _ _
      have hLsub : L ∘ (Fin.last k).succAbove = I₀.1 := by
        funext t; simp [L, Fin.succAbove_last, Fin.snoc_castSucc]
      rw [hLlast, hLsub, Fin.val_last] at hdet_u'
      have hsign : (-1 : K) ^ (k + k) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      exact ((mul_eq_zero.mp ((mul_eq_zero.mp hdet_u').resolve_right hI₀)).resolve_left hsign)
    have hueq : u = v₀ := sub_eq_zero.mp hu'0
    change u ∈ V; rwa [hueq]
  intro v hv
  have hrep := bV.sum_repr ⟨v, hv⟩
  have hveq : v = ∑ s : Fin k, bV.repr ⟨v, hv⟩ s • (bV s).1 := by
    have h1 := congrArg Subtype.val hrep
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower] at h1
    exact h1.symm
  rw [hveq]
  have hmv : A.mulVec (∑ s : Fin k, bV.repr ⟨v, hv⟩ s • (bV s).1) =
      ∑ s : Fin k, bV.repr ⟨v, hv⟩ s • A.mulVec (bV s).1 := by
    change Matrix.toLin' A _ = _; simp only [map_sum, map_smul]; rfl
  rw [hmv]
  exact Submodule.sum_mem V fun s _ => Submodule.smul_mem V _ (hbasis s)

private lemma compound_sl_polys {d n k D : ℕ}
    (Q : Fin n → Fin n → MvPolynomial (Fin d × Fin d) ℤ)
    (hQ : ∀ i j, (Q i j).totalDegree ≤ D) :
    ∃ R : Subk k n → Subk k n → MvPolynomial (Fin d × Fin d) ℤ,
      (∀ I J, (R I J).totalDegree ≤ k * D) ∧
      ∀ (K : Type) [Field K] (A : Matrix (Fin n) (Fin n) K) (g : Matrix (Fin d) (Fin d) K),
        (∀ i j, A i j = MvPolynomial.eval₂ (Int.castRingHom K) (fun p => g p.1 p.2) (Q i j)) →
        ∀ I J : Subk k n,
          compound k A I J =
            MvPolynomial.eval₂ (Int.castRingHom K) (fun p => g p.1 p.2) (R I J) := by
  let R : Subk k n → Subk k n → MvPolynomial (Fin d × Fin d) ℤ := fun I J =>
    ∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) • ∏ r : Fin k, Q (I.1 (σ r)) (J.1 r)
  refine ⟨R, fun I J => ?_, fun K _ A g hA I J => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ r : Fin k, Q (I.1 (σ r)) (J.1 r)) =
        MvPolynomial.C (Equiv.Perm.sign σ : ℤ) * ∏ r : Fin k, Q (I.1 (σ r)) (J.1 r) := by
      rw [zsmul_eq_mul]; rfl
    rw [hsmul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ r : Fin k, (Q (I.1 (σ r)) (J.1 r)).totalDegree
        ≤ ∑ _r : Fin k, D := Finset.sum_le_sum fun r _ => hQ _ _
      _ = k * D := by simp
  · change (A.submatrix I.1 J.1).det =
      (MvPolynomial.eval₂Hom (Int.castRingHom K) (fun p => g p.1 p.2)) (R I J)
    rw [Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_zsmul, map_prod]
    simp only [Matrix.submatrix_apply, hA]
    exact Units.smul_def (Equiv.Perm.sign σ) _

/-! ### Section 3: One- and two-variable Vandermonde vanishing over `ZMod p` -/

private lemma natDegree_eval₂_le {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {M m : ℕ} (P : MvPolynomial ι ℤ) (hP : P.totalDegree ≤ M)
    (f : ι → Polynomial K) (hf : ∀ a, (f a).natDegree ≤ m) :
    (MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom K)) f P).natDegree ≤ m * M := by
  rw [MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  have hC : (Polynomial.C.comp (Int.castRingHom K)) (MvPolynomial.coeff s P) =
      Polynomial.C ((Int.castRingHom K) (MvPolynomial.coeff s P)) := rfl
  rw [hC]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  change (s.prod fun a e => f a ^ e).natDegree ≤ m * M
  rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le s.support fun a => f a ^ s a).trans ?_
  have hsum : (∑ a ∈ s.support, ((f a) ^ s a).natDegree) ≤ ∑ a ∈ s.support, s a * m :=
    Finset.sum_le_sum fun a _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hf a))
  refine hsum.trans ?_
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left m ((MvPolynomial.le_totalDegree hs).trans hP)

private lemma poly_eq_zero_of_zmod {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (P : Polynomial K) (hdeg : P.natDegree < p)
    (hvan : ∀ t : ZMod p, P.eval (zc p K t) = 0) : P = 0 := by
  by_contra hne
  have hinj : Function.Injective (zc p K) := RingHom.injective _
  let S : Finset K := Finset.univ.image (zc p K)
  have hcardS : S.card = p := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card p]
  have hsub : S.val ≤ P.roots := by
    rw [Finset.val_le_iff_val_subset]
    intro x hx
    rcases Finset.mem_image.mp (show x ∈ Finset.univ.image (zc p K) from hx) with ⟨t, _, rfl⟩
    exact (Polynomial.mem_roots hne).mpr (hvan t)
  have hle : p ≤ P.natDegree := by
    rw [← hcardS]
    exact (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)
  omega

private lemma minor_vanish_1d {d n k M : ℕ} {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hMp : M < p) (R : Subk k n → MvPolynomial (Fin d × Fin d) ℤ)
    (hR : ∀ J, (R J).totalDegree ≤ M) (w : Subk k n → K) (c₀ : K)
    (F : Fin d → Fin d → Polynomial K) (hF : ∀ i j, (F i j).natDegree ≤ 1)
    (hvan : ∀ t : ZMod p,
      (∑ J : Subk k n,
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => (F q.1 q.2).eval (zc p K t)) (R J) * w J) =
        c₀) :
    ∀ T : K,
      (∑ J : Subk k n,
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => (F q.1 q.2).eval T) (R J) * w J) = c₀ := by
  let P : Polynomial K :=
    (∑ J : Subk k n,
      MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom K)) (fun q => F q.1 q.2) (R J) *
        Polynomial.C (w J)) - Polynomial.C c₀
  have heval : ∀ T : K, P.eval T =
      (∑ J : Subk k n,
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => (F q.1 q.2).eval T) (R J) * w J) - c₀ := by
    intro T
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    congr 1; refine Finset.sum_congr rfl fun J _ => congrArg (· * w J) ?_
    have hhom := (MvPolynomial.hom_eval₂ (R J) (Polynomial.C.comp (Int.castRingHom K))
      (Polynomial.evalRingHom T) (fun q => F q.1 q.2)).symm
    have hcomp : (Polynomial.evalRingHom T).comp (Polynomial.C.comp (Int.castRingHom K)) =
        Int.castRingHom K := RingHom.ext fun z => by simp
    rw [hcomp] at hhom; exact hhom.symm
  have hdeg : P.natDegree ≤ M := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun J _ => ?_
    refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
    simpa using natDegree_eval₂_le (R J) (hR J) (fun q => F q.1 q.2) (fun q => hF q.1 q.2)
  have hP0 : P = 0 := poly_eq_zero_of_zmod P (lt_of_le_of_lt hdeg hMp) fun t => by
    rw [heval, hvan t, sub_self]
  intro T
  exact sub_eq_zero.mp (by rw [← heval T, hP0, Polynomial.eval_zero])

private lemma minor_vanish_2d {d n k M : ℕ} {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hMp : 2 * M < p) (R : Subk k n → MvPolynomial (Fin d × Fin d) ℤ)
    (hR : ∀ J, (R J).totalDegree ≤ M) (w : Subk k n → K) (c₀ : K)
    (E : K → K → Matrix (Fin d) (Fin d) K)
    (hE₁ : ∀ b : K, ∃ F : Fin d → Fin d → Polynomial K,
      (∀ i j, (F i j).natDegree ≤ 2) ∧ ∀ a i j, (F i j).eval a = E a b i j)
    (hE₂ : ∀ a : K, ∃ G : Fin d → Fin d → Polynomial K,
      (∀ i j, (G i j).natDegree ≤ 2) ∧ ∀ b i j, (G i j).eval b = E a b i j)
    (hvan : ∀ a b : ZMod p,
      (∑ J : Subk k n,
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => E (zc p K a) (zc p K b) q.1 q.2) (R J) * w J) =
        c₀) :
    ∀ a b : K,
      (∑ J : Subk k n,
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => E a b q.1 q.2) (R J) * w J) = c₀ := by
  have h1d : ∀ (F : Fin d → Fin d → Polynomial K), (∀ i j, (F i j).natDegree ≤ 2) →
      (∀ t : ZMod p, (∑ J : Subk k n,
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => (F q.1 q.2).eval (zc p K t)) (R J) * w J) =
          c₀) →
      ∀ T : K, (∑ J : Subk k n,
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => (F q.1 q.2).eval T) (R J) * w J) = c₀ := by
    intro F hF hv
    let P : Polynomial K :=
      (∑ J : Subk k n,
        MvPolynomial.eval₂ (Polynomial.C.comp (Int.castRingHom K)) (fun q => F q.1 q.2) (R J) *
          Polynomial.C (w J)) - Polynomial.C c₀
    have heval : ∀ T : K, P.eval T =
        (∑ J : Subk k n,
          MvPolynomial.eval₂ (Int.castRingHom K) (fun q => (F q.1 q.2).eval T) (R J) * w J) - c₀ := by
      intro T
      simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C]
      congr 1; refine Finset.sum_congr rfl fun J _ => congrArg (· * w J) ?_
      have hhom := (MvPolynomial.hom_eval₂ (R J) (Polynomial.C.comp (Int.castRingHom K))
        (Polynomial.evalRingHom T) (fun q => F q.1 q.2)).symm
      have hcomp : (Polynomial.evalRingHom T).comp (Polynomial.C.comp (Int.castRingHom K)) =
          Int.castRingHom K := RingHom.ext fun z => by simp
      rw [hcomp] at hhom; exact hhom.symm
    have hdeg : P.natDegree ≤ 2 * M := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun J _ => ?_
      refine (Polynomial.natDegree_mul_C_le _ _).trans
        (natDegree_eval₂_le (R J) (hR J) (fun q => F q.1 q.2) (fun q => hF q.1 q.2))
    have hP0 : P = 0 := poly_eq_zero_of_zmod P (lt_of_le_of_lt hdeg hMp) fun t => by
      rw [heval, hv t, sub_self]
    intro T; exact sub_eq_zero.mp (by rw [← heval T, hP0, Polynomial.eval_zero])
  have hstep1 : ∀ (a : K) (b : ZMod p),
      (∑ J : Subk k n,
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => E a (zc p K b) q.1 q.2) (R J) * w J) = c₀ := by
    intro a b
    obtain ⟨F, hF, hFe⟩ := hE₁ (zc p K b)
    simpa only [hFe] using h1d F hF (fun t => by simpa only [hFe] using hvan t b) a
  intro a b
  obtain ⟨G, hG, hGe⟩ := hE₂ a
  simpa only [hGe] using h1d G hG (fun t => by simpa only [hGe] using hstep1 a t) b

/-! ### Section 4: Generation of `SL_d(K)` and `PGL_d(K)` by elementary transvections -/

private def diagPair {d : ℕ} {K : Type} [Field K] (i j : Fin d) (c : Kˣ) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.diagonal fun r => if r = i then c.val else if r = j then (c⁻¹).val else 1

private lemma diagPair_det {d : ℕ} {K : Type} [Field K] {i j : Fin d} (hij : i ≠ j) (c : Kˣ) :
    (diagPair i j c).det = 1 := by
  rw [diagPair, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
      (if r = i then c.val else if r = j then (c⁻¹).val else 1) = 1 :=
    Finset.prod_eq_one fun r hr => by
      have h1 : r ≠ j := (Finset.mem_erase.mp hr).1
      have h2 : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [h1, h2]
  rw [hrest, mul_one]; simp [hij.symm]

private lemma diagPair_inv {d : ℕ} {K : Type} [Field K] {i j : Fin d} (hij : i ≠ j) (c : Kˣ) :
    diagPair i j c * diagPair i j c⁻¹ = 1 := by
  rw [diagPair, diagPair, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun r => ?_)
  by_cases hri : r = i
  · subst hri; simp
  · by_cases hrj : r = j
    · subst hrj; simp [hij.symm]
    · simp [hri, hrj]

private lemma whitehead_diagPair {d : ℕ} {K : Type} [Field K] {i j : Fin d} (hij : i ≠ j)
    (c : Kˣ) :
    diagPair i j c =
      Matrix.transvection i j c.val * Matrix.transvection j i (-(c⁻¹).val) *
      Matrix.transvection i j c.val * Matrix.transvection i j (-1) *
      Matrix.transvection j i 1 * Matrix.transvection i j (-1) := by
  let mono : K → Matrix (Fin d) (Fin d) K := fun a =>
    Matrix.transvection i j a * Matrix.transvection j i (-a⁻¹) * Matrix.transvection i j a
  have hmono : ∀ a : K, a ≠ 0 → mono a =
      Matrix.diagonal (fun r => if r = i ∨ r = j then (0 : K) else 1) +
        Matrix.single i j a + Matrix.single j i (-a⁻¹) := fun a ha => by
    have hij' : j ≠ i := hij.symm
    have h12 : Matrix.transvection i j a * Matrix.transvection j i (-a⁻¹) =
        1 + Matrix.single i j a + Matrix.single j i (-a⁻¹) - Matrix.single i i 1 := by
      simp only [Matrix.transvection, add_mul, mul_add, one_mul, mul_one, single_mul_single_eq,
        ↓reduceIte, mul_neg, mul_inv_cancel₀ ha]
      ext r s
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply]
      by_cases h : i = r ∧ i = s
      · rw [if_pos h, if_pos h]; ring
      · rw [if_neg h, if_neg h]; ring
    rw [show mono a = (Matrix.transvection i j a * Matrix.transvection j i (-a⁻¹)) *
        Matrix.transvection i j a from rfl, h12]
    simp only [Matrix.transvection, mul_add, mul_one, add_mul, sub_mul, one_mul,
      single_mul_single_eq, hij', ↓reduceIte, neg_mul, inv_mul_cancel₀ ha]
    ext r s
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.single_apply,
      Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs
      by_cases hir : i = r <;> by_cases hjr : j = r <;>
        (try exact absurd (hir.trans hjr.symm) hij) <;>
        simp [hir, hjr, eq_comm]
    · by_cases hir : i = r <;> by_cases hjr : j = r <;>
        by_cases his : i = s <;> by_cases hjs : j = s <;>
        (try exact absurd (hir.trans hjr.symm) hij) <;>
        (try exact absurd (his.trans hjs.symm) hij) <;>
        (try exact absurd (hir.symm.trans his) hrs) <;>
        (try exact absurd (hjr.symm.trans hjs) hrs) <;>
        simp [hrs, Ne.symm hrs, hir, hjr, his, hjs]
  have hprod : mono c.val * mono (-1) = diagPair i j c := by
    rw [hmono c.val c.ne_zero, hmono (-1) (neg_ne_zero.mpr one_ne_zero)]
    simp only [add_mul, mul_add, single_mul_single_eq, diagonal_mul_single_eq,
      single_mul_diagonal_eq, Matrix.diagonal_mul_diagonal, hij, hij.symm, ↓reduceIte,
      inv_neg, inv_one, neg_neg, mul_neg, mul_one, neg_mul, add_zero]
    ext r s
    simp only [diagPair, Matrix.add_apply, Matrix.diagonal_apply, Matrix.single_apply]
    by_cases hrs : r = s
    · subst hrs
      by_cases hir : i = r <;> by_cases hjr : j = r <;>
        (try exact absurd (hir.trans hjr.symm) hij) <;>
        simp [hir, hjr, eq_comm]
    · simp [hrs, show ¬(i = r ∧ i = s) from fun ⟨a, b⟩ => hrs (a.symm.trans b),
        show ¬(j = r ∧ j = s) from fun ⟨a, b⟩ => hrs (a.symm.trans b)]
  rw [← hprod]
  simp only [mono, Units.val_inv_eq_inv_val, inv_neg, inv_one, neg_neg, Matrix.mul_assoc]

private def transvectionSubmonoid (d : ℕ) (K : Type) [Field K] :
    Submonoid (Matrix (Fin d) (Fin d) K) :=
  Submonoid.closure {M | ∃ (i j : Fin d) (_ : i ≠ j) (t : K), M = Matrix.transvection i j t}

open scoped Classical in
private lemma mem_transvectionSubmonoid_of_det_one {d : ℕ} {K : Type} [Field K]
    (g : Matrix (Fin d) (Fin d) K) (hg : g.det = 1) :
    g ∈ transvectionSubmonoid d K := by
  have htr : ∀ (i j : Fin d), i ≠ j → ∀ t : K,
      Matrix.transvection i j t ∈ transvectionSubmonoid d K :=
    fun i j hij t => Submonoid.subset_closure ⟨i, j, hij, t, rfl⟩
  have hlist : ∀ L : List (Matrix.TransvectionStruct (Fin d) K),
      (L.map Matrix.TransvectionStruct.toMatrix).prod ∈ transvectionSubmonoid d K := by
    intro L; induction L with
    | nil => exact one_mem _
    | cons s L ih => exact mul_mem (htr s.i s.j s.hij s.c) ih
  have hdp : ∀ (i j : Fin d), i ≠ j → ∀ c : Kˣ,
      diagPair i j c ∈ transvectionSubmonoid d K := fun i j hij c => by
    rw [whitehead_diagPair hij c]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
      (htr i j hij c.val) (htr j i hij.symm (-(c⁻¹).val))) (htr i j hij c.val))
      (htr i j hij (-1))) (htr j i hij.symm 1)) (htr i j hij (-1))
  have hdiag : ∀ (m : ℕ) (δ : Fin d → K),
      (Finset.univ.filter fun r => δ r ≠ 1).card ≤ m →
      ∏ r : Fin d, δ r = 1 →
      Matrix.diagonal δ ∈ transvectionSubmonoid d K := by
    intro m; induction m with
    | zero =>
      intro δ hcard _
      have h1 : Matrix.diagonal δ = 1 := by
        rw [← Matrix.diagonal_one]; refine congrArg Matrix.diagonal (funext fun r => ?_)
        by_contra hne
        have : r ∈ Finset.univ.filter (fun r => δ r ≠ 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
        exact absurd (Finset.card_pos.mpr ⟨r, this⟩) (by omega)
      rw [h1]; exact one_mem _
    | succ m ih =>
      intro δ hcard hprod
      let S := Finset.univ.filter fun r : Fin d => δ r ≠ 1
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi⟩ := hS
        have hδi_ne1 : δ i ≠ 1 := (Finset.mem_filter.mp hi).2
        have hδi_ne0 : δ i ≠ 0 := fun h0 =>
          one_ne_zero (hprod.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) h0))
        have hexj : ∃ j ∈ S, j ≠ i := by
          by_contra hall; push Not at hall
          have hpr : ∏ r : Fin d, δ r = δ i :=
            Finset.prod_eq_single i (fun r _ hri => by
              by_contra hne1
              exact hri (hall r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne1⟩)))
              (fun h => (h (Finset.mem_univ i)).elim)
          exact hδi_ne1 (hpr.symm.trans hprod)
        obtain ⟨j, hj, hji⟩ := hexj
        let ci : Kˣ := Units.mk0 (δ i) hδi_ne0
        let δ' : Fin d → K := fun r => if r = i then 1 else if r = j then δ i * δ j else δ r
        have hfac : Matrix.diagonal δ = diagPair i j ci * Matrix.diagonal δ' := by
          rw [diagPair, Matrix.diagonal_mul_diagonal]
          refine congrArg Matrix.diagonal (funext fun r => ?_)
          by_cases hri : r = i
          · subst hri; simp [δ', ci]
          · by_cases hrj : r = j
            · subst hrj; simp [δ', ci, hji, inv_mul_cancel_left₀ hδi_ne0]
            · simp [δ', hri, hrj]
        have hsub : (Finset.univ.filter fun r => δ' r ≠ 1) ⊆ S.erase i := by
          intro r hr
          have hr' : δ' r ≠ 1 := (Finset.mem_filter.mp hr).2
          have hri : r ≠ i := fun h => hr' (by simp [δ', h])
          refine Finset.mem_erase.mpr ⟨hri, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩
          by_cases hrj : r = j
          · exact hrj ▸ (Finset.mem_filter.mp hj).2
          · simpa [δ', hri, hrj] using hr'
        have hcard' : (Finset.univ.filter fun r => δ' r ≠ 1).card ≤ m := by
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi] at hle
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
          have hcs : S.card ≤ m + 1 := hcard
          omega
        have hprod' : ∏ r : Fin d, δ' r = 1 := by
          have hdet := congrArg Matrix.det hfac
          rw [Matrix.det_diagonal, Matrix.det_mul, diagPair_det hji.symm ci, one_mul,
            Matrix.det_diagonal] at hdet
          exact hdet.symm.trans hprod
        rw [hfac]
        exact mul_mem (hdp i j hji.symm ci) (ih δ' hcard' hprod')
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        exact ih δ (by change S.card ≤ m; rw [hS]; simp) hprod
  have hldet : ∀ L : List (Matrix.TransvectionStruct (Fin d) K),
      (L.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 := fun L => by
    induction L with
    | nil => simp
    | cons s L ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul,
        Matrix.TransvectionStruct.toMatrix, Matrix.det_transvection_of_ne _ _ s.hij, ih, one_mul]
  obtain ⟨L, L', δ, hfac⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g
  have hdetδ : ∏ r : Fin d, δ r = 1 := by
    have h1 := congrArg Matrix.det hfac
    rw [hg, Matrix.det_mul, Matrix.det_mul, hldet L, hldet L',
      Matrix.det_diagonal, one_mul, mul_one] at h1
    exact h1.symm
  rw [hfac]
  exact mul_mem (mul_mem (hlist L) (hdiag d δ
    ((Finset.card_le_univ _).trans (by simp)) hdetδ)) (hlist L')

private lemma invariant_top_of_all_transvections {d n k : ℕ} {K : Type} [Field K] [IsAlgClosed K]
    (hd : 2 ≤ d) (ρ : PGLSchemeRep d n) (V : Submodule K (Fin n → K))
    (bV : Module.Basis (Fin k) K V)
    (htr : let B : Matrix (Fin n) (Fin k) K := fun i s => (bV s).1 i
           let w : Subk k n → K := fun I => (B.submatrix I.1 id).det
           ∀ (i j : Fin d) (hij : i ≠ j) (t : K),
             (compound k (ρ.evalPGL K
               (slToPGL (Matrix.transvection i j t) (Matrix.det_transvection_of_ne i j hij t))).val).mulVec w = w) :
    IsSubspaceInvariant ρ ⊤ V := by
  let B : Matrix (Fin n) (Fin k) K := fun i s => (bV s).1 i
  let w : Subk k n → K := fun I => (B.submatrix I.1 id).det
  have hcomp_mul : ∀ A₁ A₂ : Matrix (Fin n) (Fin n) K,
      (compound k A₁).mulVec w = w → (compound k A₂).mulVec w = w →
      (compound k (A₁ * A₂)).mulVec w = w := by
    intro A₁ A₂ h₁ h₂
    have hcb : ∀ I : Subk k n, ((A₂ * B).submatrix I.1 id).det = w I := fun I =>
      (cauchy_binet A₂ B I.1).trans (congrFun h₂ I)
    funext I
    change (∑ J : Subk k n, ((A₁ * A₂).submatrix I.1 J.1).det * w J) = w I
    rw [← cauchy_binet (A₁ * A₂) B I.1, Matrix.mul_assoc, cauchy_binet A₁ (A₂ * B) I.1]
    simp_rw [hcb]; exact congrFun h₁ I
  have hdet1 : ∀ m ∈ transvectionSubmonoid d K, m.det = 1 := fun m hm =>
    Submonoid.closure_induction
      (fun _ hm' => by rcases hm' with ⟨i, j, hij, t, rfl⟩; exact Matrix.det_transvection_of_ne i j hij t)
      Matrix.det_one (fun _ _ _ _ a b => by rw [Matrix.det_mul, a, b, mul_one]) hm
  have hsl_mem : ∀ g ∈ transvectionSubmonoid d K, ∀ hg : g.det = 1,
      (compound k (ρ.evalPGL K (slToPGL g hg)).val).mulVec w = w := fun g hgm =>
    Submonoid.closure_induction
      (fun _ hm' _ => by rcases hm' with ⟨i, j, hij, t, rfl⟩; exact htr i j hij t)
      (fun h1 => by
        have h1p : slToPGL (1 : Matrix (Fin d) (Fin d) K) h1 = 1 :=
          congrArg toPGL (Units.ext rfl)
        rw [h1p, map_one]; funext I
        change (∑ J : Subk k n, ((1 : Matrix (Fin n) (Fin n) K).submatrix I.1 J.1).det * w J) = w I
        rw [← cauchy_binet, Matrix.one_mul])
      (fun g₁ g₂ hm₁ hm₂ ih₁ ih₂ h₁₂ => by
        have hg₁ : g₁.det = 1 := hdet1 g₁ hm₁
        have hg₂ : g₂.det = 1 := hdet1 g₂ hm₂
        have heq : slToPGL (g₁ * g₂) h₁₂ = slToPGL g₁ hg₁ * slToPGL g₂ hg₂ := slToPGL_mul hg₁ hg₂
        rw [heq, map_mul]
        exact hcomp_mul _ _ (ih₁ hg₁) (ih₂ hg₂))
      hgm
  have hsl : ∀ (g : Matrix (Fin d) (Fin d) K) (hg : g.det = 1),
      (compound k (ρ.evalPGL K (slToPGL g hg)).val).mulVec w = w :=
    fun g hg => hsl_mem g (mem_transvectionSubmonoid_of_det_one g hg) hg
  have hpgl : ∀ x : PGL d K, (compound k (ρ.evalPGL K x).val).mulVec w = w := by
    intro x
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup d K) x
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq A.val.det (by omega : 0 < d)
    have hc0 : c ≠ 0 := fun h0 => A.det.ne_zero (by
      change A.val.det = 0; rw [← hc, h0, zero_pow (by omega)])
    let cu : Kˣ := Units.mk0 c hc0
    let g : Matrix (Fin d) (Fin d) K := (cu⁻¹).val • A.val
    have hg : g.det = 1 := by
      simp only [g, Matrix.det_smul, Fintype.card_fin, Units.val_inv_eq_inv_val, inv_pow, ← hc]
      exact inv_mul_cancel₀ (pow_ne_zero d hc0)
    have hq : toPGL A = slToPGL g hg := by
      symm; refine QuotientGroup.eq.mpr ⟨cu, (inv_mul_eq_iff_eq_mul.mpr (Units.ext ?_)).symm⟩
      symm; change ((cu⁻¹).val • A.val) * Matrix.diagonal (fun _ => cu.val) = A.val
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    change (compound k (ρ.evalPGL K (toPGL A)).val).mulVec w = w
    rw [hq]; exact hsl g hg
  have hmem : ∀ (x : PGL d K), ∀ v ∈ V, (ρ.evalPGL K x).val.mulVec v ∈ V :=
    fun x => plucker_recover_subspace V bV _ (hpgl x)
  intro x _
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩; exact hmem x v hv
  · refine ⟨(ρ.evalPGL K x⁻¹).val.mulVec v, hmem x⁻¹ v hv, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    have : (ρ.evalPGL K x).val * (ρ.evalPGL K x⁻¹).val = 1 := by
      change (ρ.evalPGL K x * ρ.evalPGL K x⁻¹).val = 1
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [this, Matrix.one_mulVec]

/-! ### Section 5: Untwisted and Steinberg-twisted Frobenius invariants -/

private lemma iterFrobenius_zmod {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (e : ℕ) (t : ZMod p) : iterFrobenius K p e (zc p K t) = zc p K t := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change frobenius K p (iterFrobenius K p e (zc p K t)) = zc p K t
    rw [ih, frobenius_def, ← map_pow, ZMod.pow_card]

private lemma iterFrobenius_apply {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (e : ℕ) (x : K) : iterFrobenius K p e x = x ^ (p ^ e) := by
  induction e with
  | zero => change x = x ^ p ^ 0; simp
  | succ e ih =>
    change (iterFrobenius K p e x) ^ p = x ^ (p ^ (e + 1))
    rw [ih, ← pow_mul, pow_succ]

private lemma transvection_fixed_split {d : ℕ} {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (e : ℕ) {i j : Fin d} (hij : i ≠ j) (t : ZMod p) :
    slToPGL (Matrix.transvection i j (zc p K t)) (Matrix.det_transvection_of_ne i j hij _) ∈
      fixedPoints (splitFrobPGL d K p e) := by
  change splitFrobPGL d K p e _ = _
  refine congrArg toPGL (Units.ext (Matrix.ext fun r s => ?_))
  change iterFrobenius K p e (Matrix.transvection i j (zc p K t) r s) =
    Matrix.transvection i j (zc p K t) r s
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  rw [map_add]
  congr 1
  · by_cases hrs : r = s
    · rw [if_pos hrs, map_one]
    · rw [if_neg hrs, map_zero]
  · by_cases h : i = r ∧ j = s
    · rw [if_pos h]; exact iterFrobenius_zmod e t
    · rw [if_neg h, map_zero]

private lemma diagPair_fixed_split {d : ℕ} {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (e : ℕ) {i j : Fin d} (hij : i ≠ j) (c : (ZMod p)ˣ)
    (cu : Kˣ) (hcu : cu.val = (zc p K c.val)) (hcu_inv : (cu⁻¹).val = (zc p K (c⁻¹).val)) :
    slToPGL (diagPair i j cu) (diagPair_det hij cu) ∈ fixedPoints (splitFrobPGL d K p e) := by
  change splitFrobPGL d K p e _ = _
  refine congrArg toPGL (Units.ext (Matrix.ext fun r s => ?_))
  change iterFrobenius K p e (diagPair i j cu r s) = diagPair i j cu r s
  simp only [diagPair, Matrix.diagonal_apply]
  by_cases hrs : r = s
  · subst hrs
    by_cases hri : r = i
    · simp only [hri, ↓reduceIte, hcu, iterFrobenius_zmod]
    · by_cases hrj : r = j
      · subst hrj; simp only [hij.symm, ↓reduceIte, hcu_inv, iterFrobenius_zmod]
      · simp only [hri, hrj, ↓reduceIte, map_one]
  · simp only [hrs, ↓reduceIte, map_zero]

private lemma diagPair_conj_transvection {d : ℕ} {K : Type} [Field K] {i j : Fin d} (hij : i ≠ j)
    (c : Kˣ) (s : K) :
    diagPair i j c * Matrix.transvection i j s * diagPair i j c⁻¹ *
      Matrix.transvection i j (-s) = Matrix.transvection i j ((c.val * c.val - 1) * s) := by
  have hconj : diagPair i j c * Matrix.transvection i j s * diagPair i j c⁻¹ =
      Matrix.transvection i j (c.val * c.val * s) := by
    simp only [Matrix.transvection, mul_add, add_mul, mul_one, diagPair_inv hij c]
    simp only [diagPair, diagonal_mul_single_eq, single_mul_diagonal_eq, hij.symm, ↓reduceIte,
      inv_inv]
    congr 2; ring
  rw [hconj, Matrix.transvection_mul_transvection_same i j hij]
  congr 1; ring

private lemma split_case {d n k D : ℕ} {K : Type} [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hd : 2 ≤ d) (hp3 : 3 < p) (hpD : k * D < p)
    (ρ : PGLSchemeRep d n)
    (Q : Fin n → Fin n → MvPolynomial (Fin d × Fin d) ℤ)
    (hQ : ∀ i j, (Q i j).totalDegree ≤ D)
    (hQev : ∀ (g : Matrix (Fin d) (Fin d) K) (hg : g.det = 1) (i j : Fin n),
      (ρ.evalPGL K (slToPGL g hg)).val i j =
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => g q.1 q.2) (Q i j))
    (e : ℕ) (V : Submodule K (Fin n → K)) (bV : Module.Basis (Fin k) K V)
    (hinv : IsSubspaceInvariant ρ ⁅fixedPoints (splitFrobPGL d K p e),
      fixedPoints (splitFrobPGL d K p e)⁆ V) :
    IsSubspaceInvariant ρ ⊤ V := by
  let B : Matrix (Fin n) (Fin k) K := fun i s => (bV s).1 i
  let w : Subk k n → K := fun I => (B.submatrix I.1 id).det
  let Γ' : Subgroup (PGL d K) :=
    ⁅fixedPoints (splitFrobPGL d K p e), fixedPoints (splitFrobPGL d K p e)⁆
  have hfix := plucker_commutator_fix ρ Γ' V bV hinv
  obtain ⟨R, hRdeg, hRev⟩ := compound_sl_polys (k := k) Q hQ
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 2 p).mp h; have := Nat.le_of_dvd (by omega) this; omega
  have h3z : (3 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 3 p).mp h; have := Nat.le_of_dvd (by omega) this; omega
  let c2z : (ZMod p)ˣ := Units.mk0 2 h2z
  let c2 : Kˣ := Units.map (ZMod.castHom (dvd_refl p) K).toMonoidHom c2z
  have htr_comm : ∀ {a b : Fin d} (hab : a ≠ b) (t : ZMod p),
      let hEl := slToPGL (diagPair a b c2) (diagPair_det hab c2)
      let uEl := slToPGL (Matrix.transvection a b (zc p K ((3 : ZMod p)⁻¹ * t)))
        (Matrix.det_transvection_of_ne a b hab _)
      slToPGL (Matrix.transvection a b (zc p K t)) (Matrix.det_transvection_of_ne a b hab _) =
        hEl * uEl * hEl⁻¹ * uEl⁻¹ := fun {a b} hab t => by
    let s : ZMod p := (3 : ZMod p)⁻¹ * t
    let hEl := slToPGL (diagPair a b c2) (diagPair_det hab c2)
    let uEl := slToPGL (Matrix.transvection a b (zc p K s)) (Matrix.det_transvection_of_ne a b hab _)
    have hh_inv : hEl⁻¹ = slToPGL (diagPair a b c2⁻¹) (diagPair_det hab c2⁻¹) :=
      inv_eq_of_mul_eq_one_right (by
        rw [← slToPGL_mul]; simp only [diagPair_inv hab c2]; exact congrArg toPGL (Units.ext rfl))
    have hu_inv : uEl⁻¹ = slToPGL (Matrix.transvection a b (-(zc p K s)))
        (Matrix.det_transvection_of_ne a b hab _) :=
      inv_eq_of_mul_eq_one_right (by
        rw [← slToPGL_mul]
        simp only [Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
          Matrix.transvection_zero]
        exact congrArg toPGL (Units.ext rfl))
    have hval : (c2.val * c2.val - 1) * (zc p K s) = (zc p K t) := by
      have h3eq : c2.val * c2.val - 1 = (zc p K 3) := by
        change (ZMod.castHom (dvd_refl p) K 2) * (ZMod.castHom (dvd_refl p) K 2) - 1 =
          ZMod.castHom (dvd_refl p) K 3
        rw [← map_one (ZMod.castHom (dvd_refl p) K), ← map_mul, ← map_sub]
        exact congrArg (ZMod.castHom (dvd_refl p) K) (by norm_num)
      rw [h3eq]
      change (ZMod.castHom (dvd_refl p) K 3) * (ZMod.castHom (dvd_refl p) K s) =
        ZMod.castHom (dvd_refl p) K t
      rw [← map_mul]; exact congrArg (ZMod.castHom (dvd_refl p) K) (mul_inv_cancel_left₀ h3z t)
    dsimp only; symm
    rw [hh_inv, hu_inv, ← slToPGL_mul, ← slToPGL_mul, ← slToPGL_mul]
    exact slToPGL_congr _ _ ((diagPair_conj_transvection hab c2 (zc p K s)).trans (by rw [hval]))
  have htr_mem : ∀ {a b : Fin d} (hab : a ≠ b) (t : ZMod p),
      slToPGL (Matrix.transvection a b (zc p K t))
        (Matrix.det_transvection_of_ne a b hab _) ∈ Γ' := fun hab t => by
    rw [htr_comm hab t]
    exact mul_comm_mem_commutator
      (diagPair_fixed_split e hab c2z c2 rfl rfl) (transvection_fixed_split e hab _)
  refine invariant_top_of_all_transvections hd ρ V bV fun i j hij T => ?_
  have hc2_mem : slToPGL (diagPair i j c2) (diagPair_det hij c2) ∈ Γ' := by
    have hwh := whitehead_diagPair hij c2
    have heq : slToPGL (diagPair i j c2) (diagPair_det hij c2) =
        slToPGL (Matrix.transvection i j (zc p K 2))
          (Matrix.det_transvection_of_ne i j hij _) *
        slToPGL (Matrix.transvection j i (zc p K (-(c2z⁻¹).val)))
          (Matrix.det_transvection_of_ne j i hij.symm _) *
        slToPGL (Matrix.transvection i j (zc p K 2))
          (Matrix.det_transvection_of_ne i j hij _) *
        slToPGL (Matrix.transvection i j (zc p K (-1)))
          (Matrix.det_transvection_of_ne i j hij _) *
        slToPGL (Matrix.transvection j i (zc p K 1))
          (Matrix.det_transvection_of_ne j i hij.symm _) *
        slToPGL (Matrix.transvection i j (zc p K (-1)))
          (Matrix.det_transvection_of_ne i j hij _) := by
      rw [← slToPGL_mul, ← slToPGL_mul, ← slToPGL_mul, ← slToPGL_mul, ← slToPGL_mul]
      refine slToPGL_congr _ _ ?_
      have h0 : zc p K 2 = c2.val := rfl
      have h1 : zc p K (-(c2z⁻¹).val) = -(c2⁻¹).val := map_neg (zc p K) (c2z⁻¹).val
      have h2 : zc p K (-1) = -1 := by rw [map_neg, map_one]
      have h3 : zc p K 1 = 1 := map_one (zc p K)
      rw [h0, h1, h2, h3]; exact hwh
    rw [heq]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
      (htr_mem hij _) (htr_mem hij.symm _)) (htr_mem hij _))
      (htr_mem hij _)) (htr_mem hij.symm _)) (htr_mem hij _)
  have hzmod : ∀ t : ZMod p,
      (compound k (ρ.evalPGL K
        (slToPGL (Matrix.transvection i j (zc p K t))
          (Matrix.det_transvection_of_ne i j hij _))).val).mulVec w = w := fun t => by
    refine hfix _ ?_
    rw [htr_comm hij t]
    exact mul_comm_mem_commutator hc2_mem (htr_mem hij _)
  let F : Fin d → Fin d → Polynomial K := fun r s =>
    Polynomial.C ((1 : Matrix (Fin d) (Fin d) K) r s) +
      if i = r ∧ j = s then Polynomial.X else 0
  have hFdeg : ∀ r s, (F r s).natDegree ≤ 1 := fun r s => by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    by_cases h : i = r ∧ j = s <;> simp [h]
  have hFev : ∀ (xK : K) (r s : Fin d), (F r s).eval xK = Matrix.transvection i j xK r s := by
    intro xK r s
    by_cases h : i = r ∧ j = s <;> simp [F, Matrix.transvection, h]
  funext I
  have hgoal := minor_vanish_1d hpD (fun J => R I J) (fun J => hRdeg I J) w (w I) F hFdeg
    (fun t => by
      have h1 : (∑ J : Subk k n,
          compound k (ρ.evalPGL K (slToPGL (Matrix.transvection i j (zc p K t))
            (Matrix.det_transvection_of_ne i j hij _))).val I J * w J) = w I :=
        congrFun (hzmod t) I
      rw [← h1]; refine Finset.sum_congr rfl fun J _ => congrArg (· * w J) ?_
      rw [hRev K _ (Matrix.transvection i j (zc p K t)) (hQev _ _) I J]
      simp only [hFev]) T
  change (∑ J : Subk k n, compound k _ I J * w J) = w I
  rw [← hgoal]; refine Finset.sum_congr rfl fun J _ => congrArg (· * w J) ?_
  rw [hRev K _ (Matrix.transvection i j T) (hQev _ _) I J]
  simp only [hFev]

private lemma exists_pow_eq_neg_one {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m) :
    ∃ z : K, z ≠ 0 ∧ z ^ m = -1 := by
  let P : Polynomial K := Polynomial.X ^ m + 1
  have hdeg : P.degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · simp; omega
    · simp; omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hdeg
  have hzm : z ^ m = -1 := eq_neg_of_add_eq_zero_left (by simpa [P] using hz)
  refine ⟨z, fun h0 => ?_, hzm⟩
  rw [h0, zero_pow hm.ne'] at hzm
  exact one_ne_zero (neg_eq_zero.mp hzm.symm)

private lemma conj_invariant {d n : ℕ} {K : Type} [Field K] (ρ : PGLSchemeRep d n)
    (g : PGL d K) (H : Subgroup (PGL d K)) (V : Submodule K (Fin n → K)) :
    IsSubspaceInvariant ρ H (Submodule.map (Matrix.toLin' (ρ.evalPGL K g⁻¹).val) V) ↔
      IsSubspaceInvariant ρ (H.map (MulEquiv.toMonoidHom (MulAut.conj g))) V := by
  have hmulLin : ∀ x y : PGL d K,
      (Matrix.toLin' (ρ.evalPGL K x).val).comp (Matrix.toLin' (ρ.evalPGL K y).val) =
        Matrix.toLin' (ρ.evalPGL K (x * y)).val := fun x y => by
    rw [map_mul]; exact (Matrix.toLin'_mul _ _).symm
  have hidLin : Matrix.toLin' (ρ.evalPGL K (1 : PGL d K)).val = LinearMap.id := by
    rw [map_one]; exact Matrix.toLin'_one
  refine ⟨fun h y hy => ?_, fun h x hx => ?_⟩
  · rcases hy with ⟨x, hx, rfl⟩
    have h1 := congrArg (Submodule.map (Matrix.toLin' (ρ.evalPGL K g).val)) (h x hx)
    rw [← Submodule.map_comp, ← Submodule.map_comp, hmulLin, hmulLin,
      ← Submodule.map_comp, hmulLin, mul_inv_cancel, hidLin, Submodule.map_id] at h1
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_assoc] using h1
  · have hy : g * x * g⁻¹ ∈ H.map (MulEquiv.toMonoidHom (MulAut.conj g)) := ⟨x, hx, rfl⟩
    have h1 := congrArg (Submodule.map (Matrix.toLin' (ρ.evalPGL K g⁻¹).val)) (h _ hy)
    rw [← Submodule.map_comp, hmulLin, show g⁻¹ * (g * x * g⁻¹) = x * g⁻¹ by group,
      ← hmulLin, Submodule.map_comp] at h1
    exact h1

private lemma conj_commutator_fixedPoints {d : ℕ} {K : Type} [Field K]
    (F F₀ : PGL d K →* PGL d K) (g : PGL d K)
    (hconj : ∀ x : PGL d K, F (g * x * g⁻¹) = g * F₀ x * g⁻¹) :
    ⁅fixedPoints F₀, fixedPoints F₀⁆.map (MulEquiv.toMonoidHom (MulAut.conj g)) =
      ⁅fixedPoints F, fixedPoints F⁆ := by
  let e : PGL d K ≃* PGL d K := MulAut.conj g
  have hfp : (fixedPoints F₀).map e.toMonoidHom = fixedPoints F := by
    ext y; refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      change F (g * x * g⁻¹) = g * x * g⁻¹
      rw [hconj x, show F₀ x = x from hx]
    · refine ⟨g⁻¹ * y * g, ?_, by simp [e, MulAut.conj_apply, mul_assoc]⟩
      change F₀ (g⁻¹ * y * g) = g⁻¹ * y * g
      have := hconj (g⁻¹ * y * g)
      have hsimp : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
      rw [hsimp, show F y = y from hy] at this
      calc F₀ (g⁻¹ * y * g) = g⁻¹ * (g * F₀ (g⁻¹ * y * g) * g⁻¹) * g := by group
        _ = g⁻¹ * y * g := by rw [← this]
  rw [← hfp]
  exact Subgroup.map_commutator (fixedPoints F₀) (fixedPoints F₀) e.toMonoidHom

/-- For `d = 2` and odd characteristic `p > 3`, `unitaryFrobPGL 2 K p e` is `PGL_2(K)`-conjugate
to `splitFrobPGL 2 K p e`. -/
private lemma unitary_conj_split_two {K : Type} [Field K] [IsAlgClosed K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hp3 : 3 < p) (e : ℕ) (he : 1 ≤ e) :
    ∃ g : PGL 2 K, ∀ x : PGL 2 K,
      unitaryFrobPGL 2 K p e (g * x * g⁻¹) = g * splitFrobPGL 2 K p e x * g⁻¹ := by
  let q : ℕ := p ^ e
  have hq : 3 < q := lt_of_lt_of_le hp3 (Nat.le_self_pow (by omega) p)
  have h2ne : (2 : K) ≠ 0 := by
    intro h; have := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) this; omega
  obtain ⟨θ, hθ0, hθpow⟩ := exists_pow_eq_neg_one (K := K) (m := q - 1) (by omega)
  have hθq : θ ^ q = -θ := by
    calc θ ^ q = θ ^ (q - 1) * θ := by rw [← pow_succ, show q - 1 + 1 = q by omega]
      _ = -θ := by rw [hθpow, neg_one_mul]
  have hqq : 9 < q * q := by nlinarith
  obtain ⟨α, hα0, hαpow⟩ := exists_pow_eq_neg_one (K := K) (m := q * q - 1) (by omega)
  have hαqq : (α ^ q) ^ q = -α := by
    rw [← pow_mul]
    calc α ^ (q * q) = α ^ (q * q - 1) * α := by
          rw [← pow_succ, show q * q - 1 + 1 = q * q by omega]
      _ = -α := by rw [hαpow, neg_one_mul]
  let Xm : Matrix (Fin 2) (Fin 2) K := ![![α, θ * α], ![α ^ q, -θ * α ^ q]]
  have hdetX : Xm.det = -2 * θ * α ^ (q + 1) := by
    rw [Matrix.det_fin_two]; simp only [Xm, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_succ]; ring
  have hdetX_ne : Xm.det ≠ 0 := by
    rw [hdetX]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2ne) hθ0) (pow_ne_zero _ hα0)
  let X : Matrix.GeneralLinearGroup (Fin 2) K :=
    Matrix.GeneralLinearGroup.mk'' Xm (isUnit_iff_ne_zero.mpr hdetX_ne)
  let Sm : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![-1, 0]]
  have hdetS : Sm.det = 1 := by rw [Matrix.det_fin_two]; simp [Sm]
  let S : Matrix.GeneralLinearGroup (Fin 2) K := slToGL Sm hdetS
  have hXq : (Matrix.GeneralLinearGroup.map (iterFrobenius K p e) X) = S * X := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    change iterFrobenius K p e (Xm i j) = (Sm * Xm) i j
    rw [iterFrobenius_apply]
    change (Xm i j) ^ q = (Sm * Xm) i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hqodd : Odd q := (hp.out.eq_two_or_odd'.resolve_left (by omega)).pow
    have hneg : (-θ) ^ q = θ := by
      rw [neg_eq_neg_one_mul, mul_pow, hqodd.neg_one_pow, hθq]; ring
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      simp only [Xm, Sm, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, hθq, hαqq, hneg] <;>
      ring
  have hS_tinv : ∀ B : Matrix.GeneralLinearGroup (Fin 2) K,
      toPGL (transposeInvGL 2 K B) = toPGL (S * B * S⁻¹) := fun B => by
    have hdetB : B.val.det ≠ 0 := B.det.ne_zero
    let cu : Kˣ := Units.mk0 B.val.det hdetB
    refine QuotientGroup.eq.mpr ⟨cu, (Units.ext ?_).symm⟩
    have hinvS : S⁻¹.val = ![![(0 : K), -1], ![1, 0]] := by
      let S'm : Matrix (Fin 2) (Fin 2) K := ![![(0 : K), -1], ![1, 0]]
      have hdS' : S'm.det = 1 := by rw [Matrix.det_fin_two]; simp [S'm]
      have h1 : S * slToGL S'm hdS' = 1 := Units.ext (by
        change Sm * S'm = 1
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [Sm, S'm])
      exact congrArg Units.val (inv_eq_of_mul_eq_one_right h1)
    change B.val.transpose * (Sm * B.val * S⁻¹.val) = Matrix.diagonal (fun _ : Fin 2 => B.val.det)
    let S'm : Matrix (Fin 2) (Fin 2) K := ![![(0 : K), -1], ![1, 0]]
    have hinvS' : S⁻¹.val = S'm := hinvS
    let Bm : Matrix (Fin 2) (Fin 2) K := ![![B.val 1 1, -B.val 1 0], ![-B.val 0 1, B.val 0 0]]
    have hSBS : Sm * B.val * S⁻¹.val = Bm := by
      rw [hinvS']; ext i j
      have h1 : (Sm * B.val * S'm) i j =
          (Sm * B.val) i 0 * S'm 0 j + (Sm * B.val) i 1 * S'm 1 j := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
      have h2 : ∀ a b : Fin 2, (Sm * B.val) a b = Sm a 0 * B.val 0 b + Sm a 1 * B.val 1 b :=
        fun a b => by rw [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1, h2 i 0, h2 i 1]
      fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> simp [Sm, S'm, Bm]
    change B.val.transpose * (Sm * B.val * S⁻¹.val) = Matrix.diagonal fun _ => B.val.det
    rw [hSBS]; ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      simp only [Bm, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_ne_zero, zero_ne_one, ↓reduceIte] <;>
      ring
  have hS2 : ∀ B : GL (Fin 2) K, toPGL (S * B * S⁻¹) = toPGL (S⁻¹ * B * S) := fun B => by
    have hSS : toPGL (S * S) = 1 := (QuotientGroup.eq_one_iff (S * S)).mpr ⟨-1, Units.ext (by
      change Matrix.diagonal (fun _ : Fin 2 => (-1 : K)) = Sm * Sm
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Sm])⟩
    have hP : toPGL S = (toPGL S)⁻¹ := eq_inv_of_mul_eq_one_left hSS
    change toPGL S * toPGL B * (toPGL S)⁻¹ = (toPGL S)⁻¹ * toPGL B * toPGL S
    rw [← hP]
  refine ⟨toPGL X, fun x => ?_⟩
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (scalarSubgroup 2 K) x
  let φ : GL (Fin 2) K →* GL (Fin 2) K := Matrix.GeneralLinearGroup.map (iterFrobenius K p e)
  change toPGL (transposeInvGL 2 K (φ (X * A * X⁻¹))) = toPGL (X * φ A * X⁻¹)
  rw [hS_tinv, hS2, map_mul, map_mul, map_inv, show φ X = S * X from hXq]
  exact congrArg toPGL (by group)

/-- The Heisenberg unipotent matrix `1 + u E_{a, m} - v E_{m, b} - (1/2) u v E_{a, b}` for
pairwise distinct indices `a, m, b`. -/
private def heis {d : ℕ} {K : Type} [Field K] (a m b : Fin d) (c2inv u v : K) :
    Matrix (Fin d) (Fin d) K :=
  1 + Matrix.single a m u - Matrix.single m b v - Matrix.single a b (c2inv * u * v)

private lemma heis_eq_prod {d : ℕ} {K : Type} [Field K] {a m b : Fin d}
    (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) {c2inv : K} (h2 : 2 * c2inv = 1) (u v : K) :
    heis a m b c2inv u v =
      Matrix.transvection a m u * Matrix.transvection m b (-v) *
        Matrix.transvection a b (c2inv * u * v) := by
  simp only [heis, Matrix.transvection, add_mul, mul_add, one_mul, mul_one,
    single_mul_single_eq, ham.symm, hab.symm, ↓reduceIte, mul_neg, add_zero]
  ext r s; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply]
  by_cases h1 : a = r ∧ b = s
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, ham.symm, hmb, and_false, false_and]
    linear_combination -h2 * u * v
  · have h1' : a = r → b = s → False := fun p1 p2 => h1 ⟨p1, p2⟩
    by_cases har : a = r <;> by_cases hbs : b = s <;>
      (try exact (h1' har hbs).elim) <;>
      by_cases hmr : m = r <;> by_cases hms : m = s <;>
      split_ifs <;> (try tauto) <;> ring

private lemma heis_det {d : ℕ} {K : Type} [Field K] {a m b : Fin d}
    (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) {c2inv : K} (h2 : 2 * c2inv = 1) (u v : K) :
    (heis a m b c2inv u v).det = 1 := by
  rw [heis_eq_prod ham hmb hab h2, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transvection_of_ne _ _ ham, Matrix.det_transvection_of_ne _ _ hmb,
    Matrix.det_transvection_of_ne _ _ hab, one_mul, one_mul]

private lemma heis_mul {d : ℕ} {K : Type} [Field K] {a m b : Fin d}
    (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) {c2inv : K} (h2 : 2 * c2inv = 1)
    (u₁ v₁ u₂ v₂ : K) :
    heis a m b c2inv u₁ v₁ * heis a m b c2inv u₂ v₂ =
      heis a m b c2inv (u₁ + u₂) (v₁ + v₂) +
        Matrix.single a b (c2inv * (u₂ * v₁ - u₁ * v₂)) := by
  simp only [heis, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
    single_mul_single_eq, ham.symm, hmb.symm, hab.symm, ↓reduceIte, add_zero, sub_zero]
  ext r s; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply]
  by_cases h1 : a = r ∧ b = s
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, ham.symm, hmb, and_false, false_and]
    linear_combination u₁ * v₂ * h2
  · have h1' : a = r → b = s → False := fun p1 p2 => h1 ⟨p1, p2⟩
    by_cases har : a = r <;> by_cases hbs : b = s <;>
      (try exact (h1' har hbs).elim) <;>
      by_cases hmr : m = r <;> by_cases hms : m = s <;>
      split_ifs <;> (try tauto) <;> ring

private lemma heis_inv {d : ℕ} {K : Type} [Field K] {a m b : Fin d}
    (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) {c2inv : K} (h2 : 2 * c2inv = 1) (u v : K) :
    heis a m b c2inv u v * heis a m b c2inv (-u) (-v) = 1 := by
  rw [heis_mul ham hmb hab h2]
  have h0 : c2inv * (-u * v - u * -v) = 0 := by ring
  rw [h0]; simp [heis]

private lemma heis_comm_diagPair {d : ℕ} {K : Type} [Field K] {a m b : Fin d}
    (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) {c2inv : K} (h2 : 2 * c2inv = 1)
    (u v : K) (c2 : Kˣ) (hc2 : c2.val = 2) :
    diagPair a b c2 * heis a m b c2inv u v * diagPair a b c2⁻¹ *
      heis a m b c2inv (-u) (-v) = heis a m b c2inv u v := by
  have hconj : diagPair a b c2 * heis a m b c2inv u v * diagPair a b c2⁻¹ =
      heis a m b c2inv (2 * u) (2 * v) := by
    simp only [heis, mul_add, mul_sub, add_mul, sub_mul, mul_one, diagPair_inv hab c2]
    simp only [diagPair, diagonal_mul_single_eq, single_mul_diagonal_eq,
      ham.symm, hmb, hab.symm, ↓reduceIte, inv_inv, hc2]
    congr 1
    · congr 1
      · congr 2; ring
      · congr 1; ring
    · congr 1; ring
  rw [hconj, heis_mul ham hmb hab h2]
  have h1 : (2 : K) * u + -u = u := by ring
  have h2' : (2 : K) * v + -v = v := by ring
  have h3 : c2inv * (-u * (2 * v) - 2 * u * -v) = 0 := by ring
  rw [h1, h2', h3]; simp

private lemma wittJ_single {d : ℕ} {K : Type} [Field K] {a b : Fin d} (hab : a ≠ b)
    (x y : Fin d) (z : K) :
    let J : Matrix (Fin d) (Fin d) K :=
      fun r s => if r = a then (if s = b then 1 else 0)
        else if r = b then (if s = a then 1 else 0)
        else if r = s then 1 else 0
    let sw : Fin d → Fin d := fun r => if r = a then b else if r = b then a else r
    Matrix.single x y z * J = Matrix.single x (sw y) z ∧
    J * Matrix.single x y z = Matrix.single (sw x) y z := by
  intro J sw
  refine ⟨Matrix.ext fun r s => ?_, Matrix.ext fun r s => ?_⟩
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single y (fun t _ hty => by rw [Matrix.single_apply]; simp [hty.symm])
      (fun h => (h (Finset.mem_univ y)).elim)]
    simp only [Matrix.single_apply, J, sw]
    split_ifs <;> (first
      | exact mul_one _ | exact mul_zero _ | exact zero_mul _ | rfl | (exfalso; subst_vars; tauto))
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single x (fun t _ htx => by rw [Matrix.single_apply]; simp [htx.symm])
      (fun h => (h (Finset.mem_univ x)).elim)]
    simp only [Matrix.single_apply, J, sw]
    split_ifs <;> (first
      | exact one_mul _ | exact zero_mul _ | exact mul_zero _ | rfl | (exfalso; subst_vars; tauto))

private lemma wittJ_unitary_heis {d : ℕ} {K : Type} [Field K] {a m b : Fin d}
    (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b) {c2inv : K} (h2 : 2 * c2inv = 1)
    (φ : K →+* K) {u : K} (huu : φ (φ u) = u) (hc2φ : φ c2inv = c2inv) :
    let J : Matrix (Fin d) (Fin d) K :=
      fun r s => if r = a then (if s = b then 1 else 0)
        else if r = b then (if s = a then 1 else 0)
        else if r = s then 1 else 0
    (φ.mapMatrix (heis a m b c2inv u (φ u))).transpose * J * heis a m b c2inv u (φ u) = J := by
  intro J
  have hJ_single := fun x y (z : K) => wittJ_single hab x y z
  have hmap : (φ.mapMatrix (heis a m b c2inv u (φ u))).transpose =
      1 + Matrix.single m a (φ u) - Matrix.single b m u -
        Matrix.single b a (c2inv * φ u * u) := by
    ext r s
    simp only [heis, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      map_sub, map_add, map_mul, apply_ite φ, map_one, map_zero, huu, hc2φ]
    have hrs_iff : (s = r) ↔ (r = s) := eq_comm
    simp only [hrs_iff, show (a = s ∧ m = r) ↔ (m = r ∧ a = s) by tauto,
      show (m = s ∧ b = r) ↔ (b = r ∧ m = s) by tauto,
      show (a = s ∧ b = r) ↔ (b = r ∧ a = s) by tauto]
  have hJ1 : ∀ x y (z : K), Matrix.single x y z * J =
      Matrix.single x (if y = a then b else if y = b then a else y) z :=
    fun x y z => (hJ_single x y z).1
  have hJ2 : ∀ x y (z : K), J * Matrix.single x y z =
      Matrix.single (if x = a then b else if x = b then a else x) y z :=
    fun x y z => (hJ_single x y z).2
  rw [hmap]
  simp only [heis, add_mul, sub_mul, one_mul, mul_add, mul_sub, mul_one, hJ1, hJ2,
    ham.symm, hmb, hmb.symm, hab.symm, ↓reduceIte, single_mul_single_eq, add_zero]
  ext r s
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.zero_apply]
  by_cases hbr : b = r
  · subst hbr
    by_cases hbs : b = s
    · subst hbs
      simp only [and_self, ↓reduceIte, hmb, and_false, false_and]
      linear_combination -h2 * u * φ u
    · split_ifs <;> (try tauto) <;> ring
  · by_cases hmr : m = r
    · subst hmr
      split_ifs <;> (try tauto) <;> ring
    · simp [hbr, hmr]

private lemma unitary_case_ge_three {d n k D : ℕ} {K : Type} [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hd : 3 ≤ d) (hp3 : 3 < p) (hpD : 2 * (k * D) < p)
    (ρ : PGLSchemeRep d n)
    (Q : Fin n → Fin n → MvPolynomial (Fin d × Fin d) ℤ)
    (hQ : ∀ i j, (Q i j).totalDegree ≤ D)
    (hQev : ∀ (g : Matrix (Fin d) (Fin d) K) (hg : g.det = 1) (i j : Fin n),
      (ρ.evalPGL K (slToPGL g hg)).val i j =
        MvPolynomial.eval₂ (Int.castRingHom K) (fun q => g q.1 q.2) (Q i j))
    (e : ℕ) (he : 1 ≤ e) (V : Submodule K (Fin n → K)) (bV : Module.Basis (Fin k) K V)
    (hinv : IsSubspaceInvariant ρ ⁅fixedPoints (unitaryFrobPGL d K p e),
      fixedPoints (unitaryFrobPGL d K p e)⁆ V) :
    IsSubspaceInvariant ρ ⊤ V := by
  let φ : K →+* K := iterFrobenius K p e
  let q : ℕ := p ^ e
  have hq : 3 < q := lt_of_lt_of_le hp3 (Nat.le_self_pow (by omega) p)
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 2 p).mp h; have := Nat.le_of_dvd (by omega) this; omega
  have h3z : (3 : ZMod p) ≠ 0 := by
    intro h; have := (ZMod.natCast_eq_zero_iff 3 p).mp h; have := Nat.le_of_dvd (by omega) this; omega
  have h2K : (2 : K) ≠ 0 := fun h => h2z ((RingHom.injective (zc p K))
    (by rw [map_ofNat, h, map_zero]))
  let c2inv : K := (2 : K)⁻¹
  have h2mul : 2 * c2inv = 1 := mul_inv_cancel₀ h2K
  have hc2φ : φ c2inv = c2inv := by
    have : φ 2 = 2 := map_ofNat φ 2
    rw [show c2inv = (2 : K)⁻¹ from rfl, map_inv₀, this]
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨d - 1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let J : Matrix (Fin d) (Fin d) K := fun r s =>
    if r = i₀ then (if s = i₁ then 1 else 0)
    else if r = i₁ then (if s = i₀ then 1 else 0)
    else if r = s then 1 else 0
  -- Explicit Witt basis-change matrix C with (C^(q))^T * C = J.
  obtain ⟨ε, hε0, hεpow⟩ := exists_pow_eq_neg_one (K := K) (m := q + 1) (by omega)
  have hεq_mul : φ ε * ε = -1 := by
    rw [show φ ε = ε ^ q from iterFrobenius_apply e ε, ← pow_succ]; exact hεpow
  let Cm : Matrix (Fin d) (Fin d) K := fun r s =>
    if r = i₀ then (if s = i₀ then 1 else if s = i₁ then c2inv else 0)
    else if r = i₁ then (if s = i₀ then ε else if s = i₁ then -c2inv * ε else 0)
    else if r = s then 1 else 0
  let Cinv : Matrix (Fin d) (Fin d) K := fun r s =>
    if r = i₀ then (if s = i₀ then c2inv else if s = i₁ then c2inv * ε⁻¹ else 0)
    else if r = i₁ then (if s = i₀ then 1 else if s = i₁ then -ε⁻¹ else 0)
    else if r = s then 1 else 0
  have hCCinv : Cm * Cinv = 1 := by
    ext r s; simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hr0 : r = i₀
    · subst hr0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
      have hz : ∑ t ∈ (Finset.univ.erase i₀).erase i₁, Cm i₀ t * Cinv t s = 0 :=
        Finset.sum_eq_zero fun t ht => by
          simp [Cm, (Finset.mem_erase.mp ht).1, (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1]
      rw [hz, add_zero]
      by_cases hs0 : s = i₀ <;> by_cases hs1 : s = i₁ <;>
        (try exact absurd (hs0.symm.trans hs1) h01) <;>
        simp only [Cm, Cinv, hs0, hs1, h01, h01.symm, ↓reduceIte]
      · linear_combination h2mul
      · ring
      · simp [Ne.symm hs0]
    · by_cases hr1 : r = i₁
      · subst hr1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
        have hz : ∑ t ∈ (Finset.univ.erase i₀).erase i₁, Cm i₁ t * Cinv t s = 0 :=
          Finset.sum_eq_zero fun t ht => by
            simp [Cm, h01.symm, (Finset.mem_erase.mp ht).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1]
        rw [hz, add_zero]
        by_cases hs0 : s = i₀ <;> by_cases hs1 : s = i₁ <;>
          (try exact absurd (hs0.symm.trans hs1) h01) <;>
          simp only [Cm, Cinv, hs0, hs1, h01.symm, ↓reduceIte]
        · ring
        · calc ε * (c2inv * ε⁻¹) + -c2inv * ε * -ε⁻¹ = (2 * c2inv) * (ε * ε⁻¹) := by ring
            _ = 1 := by rw [h2mul, mul_inv_cancel₀ hε0, one_mul]
        · simp [Ne.symm hs1]
      · rw [Finset.sum_eq_single r (fun t _ htr => by simp [Cm, hr0, hr1, htr.symm])
          (fun h => (h (Finset.mem_univ r)).elim)]
        by_cases hrs : r = s
        · subst hrs; simp [Cm, Cinv, hr0, hr1]
        · simp [Cm, Cinv, hr0, hr1, hrs]
  have hCinvC : Cinv * Cm = 1 := mul_eq_one_comm.mp hCCinv
  let C : Matrix.GeneralLinearGroup (Fin d) K := ⟨Cm, Cinv, hCCinv, hCinvC⟩
  have hCJ : (φ.mapMatrix Cm).transpose * Cm = J := by
    ext r s; simp only [Matrix.mul_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
    by_cases hr0 : r = i₀
    · subst hr0
      have hz : ∑ t ∈ (Finset.univ.erase i₀).erase i₁, φ (Cm t i₀) * Cm t s = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_erase.mp ht).1
          have ht0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [Cm, ht0, ht1]
      rw [hz, add_zero]
      by_cases hs0 : s = i₀ <;> by_cases hs1 : s = i₁ <;>
        (try exact absurd (hs0.symm.trans hs1) h01) <;>
        simp [Cm, J, hs0, hs1, h01, h01.symm]
      · linear_combination hεq_mul
      · calc c2inv + -(φ ε * (c2inv * ε)) = c2inv * (1 - φ ε * ε) := by ring
          _ = c2inv * 2 := by rw [hεq_mul]; ring
          _ = 1 := by rw [mul_comm]; exact h2mul
    · by_cases hr1 : r = i₁
      · subst hr1
        have hz : ∑ t ∈ (Finset.univ.erase i₀).erase i₁, φ (Cm t i₁) * Cm t s = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have ht1 := (Finset.mem_erase.mp ht).1
            have ht0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            simp [Cm, ht0, ht1]
        rw [hz, add_zero]
        by_cases hs0 : s = i₀ <;> by_cases hs1 : s = i₁ <;>
          (try exact absurd (hs0.symm.trans hs1) h01) <;>
          simp [Cm, J, hs0, hs1, h01.symm, hc2φ]
        · calc c2inv + -(c2inv * φ ε * ε) = c2inv * (1 - φ ε * ε) := by ring
            _ = c2inv * 2 := by rw [hεq_mul]; ring
            _ = 1 := by rw [mul_comm]; exact h2mul
        · calc c2inv * c2inv + c2inv * φ ε * (c2inv * ε)
              = c2inv * c2inv * (1 + φ ε * ε) := by ring
            _ = 0 := by rw [hεq_mul]; ring
      · have h0t : φ (Cm i₀ r) = 0 := by simp [Cm, hr0, hr1]
        have h1t : φ (Cm i₁ r) = 0 := by simp [Cm, h01.symm, hr0, hr1]
        rw [h0t, h1t, zero_mul, zero_mul, zero_add, zero_add]
        have hmem : r ∈ (Finset.univ.erase i₀).erase i₁ :=
          Finset.mem_erase.mpr ⟨hr1, Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩⟩
        rw [Finset.sum_eq_single r (fun t ht htr => by
          have ht1 := (Finset.mem_erase.mp ht).1
          have ht0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [Cm, ht0, ht1, htr]) (fun h => (h hmem).elim)]
        simp [Cm, J, hr0, hr1]
  -- Every U in SU_d(J, φ) conjugates by C into fixedPoints (unitaryFrobPGL d K p e).
  have hSU_fixed : ∀ (U : Matrix (Fin d) (Fin d) K) (hU : U.det = 1),
      (φ.mapMatrix U).transpose * J * U = J →
      toPGL C * slToPGL U hU * (toPGL C)⁻¹ ∈ fixedPoints (unitaryFrobPGL d K p e) := by
    intro U hU hUJ
    have hmul : toPGL C * slToPGL U hU * (toPGL C)⁻¹ = toPGL (C * slToGL U hU * C⁻¹) := by
      unfold slToPGL toPGL; rw [← map_inv, ← map_mul, ← map_mul]
    rw [hmul]
    change toPGL (transposeInvGL d K (Matrix.GeneralLinearGroup.map φ (C * slToGL U hU * C⁻¹))) =
      toPGL (C * slToGL U hU * C⁻¹)
    refine congrArg toPGL (Units.ext ?_)
    let A := C * slToGL U hU * C⁻¹
    suffices h1 : (φ.mapMatrix A.val).transpose * A.val = 1 by
      have hinvA : (transposeInvGL d K (Matrix.GeneralLinearGroup.map φ A)).inv =
          (φ.mapMatrix A.val).transpose := rfl
      calc (transposeInvGL d K (Matrix.GeneralLinearGroup.map φ A)).val
          = (transposeInvGL d K (Matrix.GeneralLinearGroup.map φ A)).val *
              ((φ.mapMatrix A.val).transpose * A.val) := by rw [h1, mul_one]
        _ = ((transposeInvGL d K (Matrix.GeneralLinearGroup.map φ A)).val *
              (transposeInvGL d K (Matrix.GeneralLinearGroup.map φ A)).inv) * A.val := by
            rw [hinvA, Matrix.mul_assoc]
        _ = A.val := by rw [Units.val_inv, one_mul]
    have hAval : A.val = Cm * U * Cinv := rfl
    have hCinvφ : (φ.mapMatrix Cinv).transpose * (φ.mapMatrix Cm).transpose = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul φ.mapMatrix, hCCinv, map_one, Matrix.transpose_one]
    rw [hAval, map_mul φ.mapMatrix, map_mul φ.mapMatrix,
      Matrix.transpose_mul, Matrix.transpose_mul]
    calc (φ.mapMatrix Cinv).transpose * ((φ.mapMatrix U).transpose * (φ.mapMatrix Cm).transpose) * (Cm * U * Cinv)
        = (φ.mapMatrix Cinv).transpose * ((φ.mapMatrix U).transpose * ((φ.mapMatrix Cm).transpose * Cm) * U) * Cinv := by
          simp only [Matrix.mul_assoc]
      _ = (φ.mapMatrix Cinv).transpose * J * Cinv := by rw [hCJ, hUJ]
      _ = ((φ.mapMatrix Cinv).transpose * (φ.mapMatrix Cm).transpose) * (Cm * Cinv) := by
          rw [← hCJ]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCinvφ, hCCinv, one_mul]
  -- Move to W := ρ(C⁻¹)(V), which retains finrank k.
  let gC : PGL d K := toPGL C
  let W : Submodule K (Fin n → K) := Submodule.map (Matrix.toLin' (ρ.evalPGL K gC⁻¹).val) V
  have hWinv_top_iff : IsSubspaceInvariant ρ ⊤ W ↔ IsSubspaceInvariant ρ ⊤ V := by
    rw [conj_invariant]
    have htop : (⊤ : Subgroup (PGL d K)).map (MulEquiv.toMonoidHom (MulAut.conj gC)) = ⊤ := by
      ext y; exact ⟨fun _ => trivial, fun _ => ⟨gC⁻¹ * y * gC, trivial,
        by change gC * (gC⁻¹ * y * gC) * gC⁻¹ = y; group⟩⟩
    rw [htop]
  rw [← hWinv_top_iff]
  let H_SU : Subgroup (PGL d K) :=
    (fixedPoints (unitaryFrobPGL d K p e)).comap (MulEquiv.toMonoidHom (MulAut.conj gC))
  have hWinv : IsSubspaceInvariant ρ ⁅H_SU, H_SU⁆ W := by
    have hsub : H_SU.map (MulEquiv.toMonoidHom (MulAut.conj gC)) ≤
        fixedPoints (unitaryFrobPGL d K p e) := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    intro x hx
    have hx' : gC * x * gC⁻¹ ∈ ⁅fixedPoints (unitaryFrobPGL d K p e),
        fixedPoints (unitaryFrobPGL d K p e)⁆ := by
      have himg : gC * x * gC⁻¹ ∈
          ⁅H_SU, H_SU⁆.map (MulEquiv.toMonoidHom (MulAut.conj gC)) := ⟨x, hx, rfl⟩
      rw [Subgroup.map_commutator] at himg
      exact Subgroup.commutator_mono hsub hsub himg
    have h1 := congrArg (Submodule.map (Matrix.toLin' (ρ.evalPGL K gC⁻¹).val)) (hinv _ hx')
    have hmulL : ∀ a b : PGL d K,
        (Matrix.toLin' (ρ.evalPGL K a).val).comp (Matrix.toLin' (ρ.evalPGL K b).val) =
          Matrix.toLin' (ρ.evalPGL K (a * b)).val := fun a b => by
      rw [map_mul]; exact (Matrix.toLin'_mul _ _).symm
    simpa only [W, ← Submodule.map_comp, hmulL, show gC⁻¹ * (gC * x * gC⁻¹) = x * gC⁻¹ by group]
      using h1
  -- Transport the basis bV of V to a k-element basis bW of W.
  let eLin : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    { Matrix.toLin' (ρ.evalPGL K gC⁻¹).val with
      invFun := Matrix.toLin' (ρ.evalPGL K gC).val
      left_inv := fun v => by
        change (ρ.evalPGL K gC).val.mulVec ((ρ.evalPGL K gC⁻¹).val.mulVec v) = v
        rw [Matrix.mulVec_mulVec]
        have h1 : (ρ.evalPGL K gC).val * (ρ.evalPGL K gC⁻¹).val = 1 := by
          change (ρ.evalPGL K gC * ρ.evalPGL K gC⁻¹).val = 1
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
        rw [h1, Matrix.one_mulVec]
      right_inv := fun v => by
        change (ρ.evalPGL K gC⁻¹).val.mulVec ((ρ.evalPGL K gC).val.mulVec v) = v
        rw [Matrix.mulVec_mulVec]
        have h1 : (ρ.evalPGL K gC⁻¹).val * (ρ.evalPGL K gC).val = 1 := by
          change (ρ.evalPGL K gC⁻¹ * ρ.evalPGL K gC).val = 1
          rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [h1, Matrix.one_mulVec] }
  let fVW : V →ₗ[K] W :=
    { toFun := fun x => ⟨eLin x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (eLin.map_add x.1 y.1)
      map_smul' := fun r x => Subtype.ext (eLin.map_smul r x.1) }
  let eVW : V ≃ₗ[K] W := LinearEquiv.ofBijective fVW
    ⟨fun x y h => Subtype.ext (eLin.injective (congrArg Subtype.val h)),
     fun ⟨_, v, hv, hve⟩ => ⟨⟨v, hv⟩, Subtype.ext hve⟩⟩
  let bW : Module.Basis (Fin k) K W := bV.map eVW
  let BW : Matrix (Fin n) (Fin k) K := fun i s => (bW s).1 i
  let w : Subk k n → K := fun I => (BW.submatrix I.1 id).det
  let Γ' : Subgroup (PGL d K) := ⁅H_SU, H_SU⁆
  have hfix := plucker_commutator_fix ρ Γ' W bW hWinv
  obtain ⟨R, hRdeg, hRev⟩ := compound_sl_polys (k := k) Q hQ
  have hmemSU : ∀ (U : Matrix (Fin d) (Fin d) K) (hU : U.det = 1),
      (φ.mapMatrix U).transpose * J * U = J → slToPGL U hU ∈ H_SU :=
    fun U hU hUJ => hSU_fixed U hU hUJ
  have h3K : (3 : K) ≠ 0 := fun h => h3z ((RingHom.injective (zc p K))
    (by rw [map_ofNat, h, map_zero]))
  let c2 : Kˣ := Units.mk0 2 h2K
  have hφ2 : φ 2 = 2 := map_ofNat φ 2
  have hφ3inv : φ (3 : K)⁻¹ = (3 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  -- Hyperbolic diagonal elements H(2) and H(2⁻¹) lie in H_SU.
  have hH_SU : ∀ {a b : Fin d} (hab : a ≠ b),
      (a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀) →
      slToPGL (diagPair a b c2) (diagPair_det hab c2) ∈ H_SU := fun {a b} hab hpair => by
    refine hmemSU _ _ ?_
    ext r s; simp only [Matrix.mul_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, diagPair, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single s (fun t _ hts => by simp [hts])
      (fun h => (h (Finset.mem_univ s)).elim)]
    rw [Finset.sum_eq_single r (fun t _ htr => by rw [if_neg htr, map_zero, zero_mul])
      (fun h => (h (Finset.mem_univ r)).elim)]
    have hc2v : c2.val = 2 := rfl
    have hc2iv : (c2⁻¹).val = c2inv := rfl
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (by_cases hr0 : r = i₀ <;> by_cases hr1 : r = i₁ <;>
        by_cases hs0 : s = i₀ <;> by_cases hs1 : s = i₁ <;>
        (try exact absurd (hr0.symm.trans hr1) h01) <;>
        (try exact absurd (hs0.symm.trans hs1) h01) <;>
        simp [J, hr0, hr1, hs0, hs1, h01, h01.symm, hc2v, hc2iv, hφ2, hc2φ, h2mul,
          (mul_comm c2inv 2).trans h2mul])
  -- Long-root transvections T_{a, b}(s) with φ s = -s lie in H_SU, hence in Γ'.
  have hT_SU : ∀ {a b : Fin d} (hab : a ≠ b),
      (a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀) → ∀ {s : K}, φ s = -s →
      slToPGL (Matrix.transvection a b s) (Matrix.det_transvection_of_ne a b hab s) ∈ H_SU := by
    intro a b hab hpair s hs
    refine hmemSU _ _ ?_
    have hJ1 : ∀ x y (z : K), Matrix.single x y z * J =
        Matrix.single x (if y = i₀ then i₁ else if y = i₁ then i₀ else y) z :=
      fun x y z => (wittJ_single h01 x y z).1
    have hJ2 : ∀ x y (z : K), J * Matrix.single x y z =
        Matrix.single (if x = i₀ then i₁ else if x = i₁ then i₀ else x) y z :=
      fun x y z => (wittJ_single h01 x y z).2
    have hmap : (φ.mapMatrix (Matrix.transvection a b s)).transpose = 1 + Matrix.single b a (-s) := by
      ext r t
      simp only [Matrix.transvection, Matrix.transpose_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        map_add, apply_ite φ, map_one, map_zero, hs]
      simp only [show (t = r) ↔ (r = t) from eq_comm,
        show (a = t ∧ b = r) ↔ (b = r ∧ a = t) by tauto]
    rw [hmap, Matrix.transvection, add_mul, one_mul, mul_add, mul_one, add_mul, hJ1, hJ2]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [↓reduceIte, h01.symm, single_mul_single_eq, add_zero, add_assoc,
        ← Matrix.single_add, neg_add_cancel, Matrix.single_zero]
    · simp only [↓reduceIte, h01, h01.symm, single_mul_single_eq, add_zero, add_assoc,
        ← Matrix.single_add, neg_add_cancel, Matrix.single_zero]
  have hT_comm : ∀ {a b : Fin d} (hab : a ≠ b) (s : K),
      let hEl := slToPGL (diagPair a b c2) (diagPair_det hab c2)
      let uEl := slToPGL (Matrix.transvection a b ((3 : K)⁻¹ * s))
        (Matrix.det_transvection_of_ne a b hab _)
      slToPGL (Matrix.transvection a b s) (Matrix.det_transvection_of_ne a b hab s) =
        hEl * uEl * hEl⁻¹ * uEl⁻¹ := fun {a b} hab s => by
    let hEl := slToPGL (diagPair a b c2) (diagPair_det hab c2)
    let uEl := slToPGL (Matrix.transvection a b ((3 : K)⁻¹ * s))
      (Matrix.det_transvection_of_ne a b hab _)
    have hh_inv : hEl⁻¹ = slToPGL (diagPair a b c2⁻¹) (diagPair_det hab c2⁻¹) :=
      inv_eq_of_mul_eq_one_right (by
        rw [← slToPGL_mul]; simp only [diagPair_inv hab c2]; exact congrArg toPGL (Units.ext rfl))
    have hu_inv : uEl⁻¹ = slToPGL (Matrix.transvection a b (-((3 : K)⁻¹ * s)))
        (Matrix.det_transvection_of_ne a b hab _) :=
      inv_eq_of_mul_eq_one_right (by
        rw [← slToPGL_mul]
        simp only [Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
          Matrix.transvection_zero]
        exact congrArg toPGL (Units.ext rfl))
    dsimp only; symm
    rw [hh_inv, hu_inv, ← slToPGL_mul, ← slToPGL_mul, ← slToPGL_mul]
    refine slToPGL_congr _ _ ((diagPair_conj_transvection hab c2 ((3 : K)⁻¹ * s)).trans ?_)
    congr 1
    have : (c2.val * c2.val - 1) = (3 : K) := by change (2 : K) * 2 - 1 = 3; norm_num
    rw [this, mul_inv_cancel_left₀ h3K]
  have hT_Γ' : ∀ {a b : Fin d} (hab : a ≠ b),
      (a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀) → ∀ {s : K}, φ s = -s →
      slToPGL (Matrix.transvection a b s) (Matrix.det_transvection_of_ne a b hab s) ∈ Γ' := by
    intro a b hab hpair s hs
    rw [hT_comm hab s]
    refine mul_comm_mem_commutator (hH_SU hab hpair) (hT_SU hab hpair ?_)
    rw [map_mul, hφ3inv, hs, mul_neg]
  -- Pick skew element θ with θ ≠ 0 and φ θ = -θ.
  obtain ⟨θ, hθ0, hθpow⟩ := exists_pow_eq_neg_one (K := K) (m := q - 1) (by omega)
  have hθφ : φ θ = -θ := by
    rw [show φ θ = θ ^ q from iterFrobenius_apply e θ]
    calc θ ^ q = θ ^ (q - 1) * θ := by rw [← pow_succ, show q - 1 + 1 = q by omega]
      _ = -θ := by rw [hθpow, neg_one_mul]
  -- Deduce H(2) (for both (i₀, i₁) and (i₁, i₀)) lies in Γ', so long roots & Heisenberg lie in [Γ', Γ'].
  have hH_Γ' : ∀ {a b : Fin d} (hab : a ≠ b),
      (a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀) →
      slToPGL (diagPair a b c2) (diagPair_det hab c2) ∈ Γ' := by
    intro a b hab hpair
    have hpair' : b = i₀ ∧ a = i₁ ∨ b = i₁ ∧ a = i₀ :=
      by rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [Or.inr ⟨h2, h1⟩, Or.inl ⟨h2, h1⟩]
    let u₁ : K := 2 * θ
    let u₂ : K := -θ
    have hu₁0 : u₁ ≠ 0 := mul_ne_zero h2K hθ0
    have hu₂0 : u₂ ≠ 0 := neg_ne_zero.mpr hθ0
    let m1 : K → Matrix (Fin d) (Fin d) K := fun z =>
      Matrix.transvection a b z * Matrix.transvection b a (-z⁻¹) * Matrix.transvection a b z
    have hm1_eq : m1 u₁ * m1 u₂ = diagPair a b c2 := by
      have hwh1 := whitehead_diagPair hab (Units.mk0 u₁ hu₁0)
      have hwh2 := whitehead_diagPair hab (Units.mk0 (-u₂) (neg_ne_zero.mpr hu₂0))
      have hminv : m1 (-1) * m1 1 = 1 := by
        have := whitehead_diagPair hab (1 : Kˣ)
        simp only [Units.val_one, inv_one, diagPair, ite_self, Matrix.diagonal_one] at this
        have h' : m1 1 * m1 (-1) = 1 := by
          simpa only [m1, inv_one, inv_neg, neg_neg, Matrix.mul_assoc] using this.symm
        exact mul_eq_one_comm.mp h'
      have hm1_inv : ∀ z : K, z ≠ 0 → m1 z * m1 (-z) = 1 := fun z hz => by
        have h1 : Matrix.transvection a b z * Matrix.transvection a b (-z) = 1 := by
          rw [Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
            Matrix.transvection_zero]
        have h2 : Matrix.transvection b a (-z⁻¹) * Matrix.transvection b a (-(-z)⁻¹) = 1 := by
          rw [Matrix.transvection_mul_transvection_same b a hab.symm, inv_neg, neg_neg,
            neg_add_cancel, Matrix.transvection_zero]
        calc m1 z * m1 (-z)
            = Matrix.transvection a b z * Matrix.transvection b a (-z⁻¹) *
                (Matrix.transvection a b z * Matrix.transvection a b (-z)) *
                Matrix.transvection b a (-(-z)⁻¹) * Matrix.transvection a b (-z) := by
              simp only [m1, Matrix.mul_assoc]
          _ = Matrix.transvection a b z *
                (Matrix.transvection b a (-z⁻¹) * Matrix.transvection b a (-(-z)⁻¹)) *
                Matrix.transvection a b (-z) := by rw [h1, mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [h2, mul_one, h1]
      have hd1 : diagPair a b (Units.mk0 u₁ hu₁0) = m1 u₁ * m1 (-1) := by
        simpa only [m1, Units.val_mk0, Units.val_inv_eq_inv_val, inv_neg, inv_one, neg_neg,
          Matrix.mul_assoc] using hwh1
      have hd2 : m1 1 * m1 u₂ = diagPair a b (Units.mk0 (-u₂) (neg_ne_zero.mpr hu₂0))⁻¹ := by
        have h2a : diagPair a b (Units.mk0 (-u₂) (neg_ne_zero.mpr hu₂0)) = m1 (-u₂) * m1 (-1) := by
          simpa only [m1, Units.val_mk0, Units.val_inv_eq_inv_val, inv_neg, inv_one, neg_neg,
            Matrix.mul_assoc] using hwh2
        have hmul1 : diagPair a b (Units.mk0 (-u₂) (neg_ne_zero.mpr hu₂0)) * (m1 1 * m1 u₂) = 1 := by
          rw [h2a]
          calc m1 (-u₂) * m1 (-1) * (m1 1 * m1 u₂)
              = m1 (-u₂) * (m1 (-1) * m1 1) * m1 u₂ := by simp only [Matrix.mul_assoc]
            _ = m1 (-u₂) * m1 u₂ := by rw [hminv, mul_one]
            _ = 1 := by simpa only [neg_neg] using hm1_inv (-u₂) (neg_ne_zero.mpr hu₂0)
        calc m1 1 * m1 u₂
            = diagPair a b (Units.mk0 (-u₂) (neg_ne_zero.mpr hu₂0))⁻¹ *
                (diagPair a b (Units.mk0 (-u₂) (neg_ne_zero.mpr hu₂0)) * (m1 1 * m1 u₂)) := by
              rw [← Matrix.mul_assoc (diagPair a b (Units.mk0 (-u₂) (neg_ne_zero.mpr hu₂0))⁻¹),
                mul_eq_one_comm.mp (diagPair_inv hab (Units.mk0 (-u₂) (neg_ne_zero.mpr hu₂0))),
                one_mul]
          _ = _ := by rw [hmul1, mul_one]
      calc m1 u₁ * m1 u₂
          = m1 u₁ * (m1 (-1) * m1 1) * m1 u₂ := by rw [hminv, mul_one]
        _ = (m1 u₁ * m1 (-1)) * (m1 1 * m1 u₂) := by
            rw [Matrix.mul_assoc (m1 u₁), Matrix.mul_assoc (m1 (-1)), ← Matrix.mul_assoc (m1 u₁)]
        _ = diagPair a b (Units.mk0 u₁ hu₁0) *
              diagPair a b (Units.mk0 (-u₂) (neg_ne_zero.mpr hu₂0))⁻¹ := by rw [← hd1, hd2]
        _ = diagPair a b c2 := by
            simp only [diagPair, Matrix.diagonal_mul_diagonal]
            refine congrArg Matrix.diagonal (funext fun r => ?_)
            by_cases hra : r = a
            · subst hra; simp [u₁, u₂, c2, hθ0]
            · by_cases hrb : r = b
              · subst hrb; simp [hab.symm, u₁, u₂, c2]; field_simp [hθ0, h2K]
              · simp [hra, hrb]
    have hm1_Γ' : ∀ {z : K}, z ≠ 0 → φ z = -z →
        slToPGL (m1 z) (by
          simp only [m1, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hab,
            Matrix.det_transvection_of_ne _ _ hab.symm, mul_one]) ∈ Γ' := by
      intro z _ hφz
      have hφzinv : φ (-z⁻¹) = -(-z⁻¹) := by
        rw [map_neg, map_inv₀, hφz, inv_neg, neg_neg]
      have hsp : slToPGL (m1 z) (by
          simp only [m1, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hab,
            Matrix.det_transvection_of_ne _ _ hab.symm, mul_one]) =
          slToPGL (Matrix.transvection a b z) (Matrix.det_transvection_of_ne _ _ hab _) *
          slToPGL (Matrix.transvection b a (-z⁻¹)) (Matrix.det_transvection_of_ne _ _ hab.symm _) *
          slToPGL (Matrix.transvection a b z) (Matrix.det_transvection_of_ne _ _ hab _) := by
        rw [← slToPGL_mul, ← slToPGL_mul]
      rw [hsp]
      exact mul_mem (mul_mem (hT_Γ' hab hpair hφz) (hT_Γ' hab.symm hpair' hφzinv))
        (hT_Γ' hab hpair hφz)
    have hφu₁ : φ u₁ = -u₁ := by simp only [u₁, map_mul, hφ2, hθφ, mul_neg]
    have hφu₂ : φ u₂ = -u₂ := by simp only [u₂, map_neg, hθφ]
    have hsplit : slToPGL (diagPair a b c2) (diagPair_det hab c2) =
        slToPGL (m1 u₁) (by
          simp only [m1, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hab,
            Matrix.det_transvection_of_ne _ _ hab.symm, mul_one]) *
        slToPGL (m1 u₂) (by
          simp only [m1, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hab,
            Matrix.det_transvection_of_ne _ _ hab.symm, mul_one]) := by
      rw [← slToPGL_mul]; exact slToPGL_congr _ _ hm1_eq.symm
    rw [hsplit]
    exact mul_mem (hm1_Γ' hu₁0 hφu₁) (hm1_Γ' hu₂0 hφu₂)
  -- Step A: All long-root transvections T_{i₀, i₁}(T) and T_{i₁, i₀}(T) fix w.
  have hlong_fix : ∀ {a b : Fin d} (hab : a ≠ b),
      (a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀) → ∀ T : K,
      (compound k (ρ.evalPGL K
        (slToPGL (Matrix.transvection a b T)
          (Matrix.det_transvection_of_ne a b hab T))).val).mulVec w = w := by
    intro a b hab hpair T
    have hzmod : ∀ t : ZMod p,
        (compound k (ρ.evalPGL K
          (slToPGL (Matrix.transvection a b ((zc p K t) * θ))
            (Matrix.det_transvection_of_ne a b hab _))).val).mulVec w = w := fun t => by
      have hs : φ ((3 : K)⁻¹ * ((zc p K t) * θ)) = -((3 : K)⁻¹ * ((zc p K t) * θ)) := by
        rw [map_mul, map_mul, hφ3inv, iterFrobenius_zmod, hθφ]; ring
      refine hfix _ ?_
      rw [hT_comm hab ((zc p K t) * θ)]
      exact mul_comm_mem_commutator (hH_Γ' hab hpair) (hT_Γ' hab hpair hs)
    let F : Fin d → Fin d → Polynomial K := fun r s =>
      Polynomial.C ((1 : Matrix (Fin d) (Fin d) K) r s) +
        if r = a ∧ s = b then Polynomial.C θ * Polynomial.X else 0
    have hFdeg : ∀ r s, (F r s).natDegree ≤ 1 := fun r s => by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      by_cases h : r = a ∧ s = b
      · rw [if_pos h]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · simp [h]
    have hFev : ∀ (xK : K) (r s : Fin d),
        (F r s).eval xK = Matrix.transvection a b (xK * θ) r s := fun xK r s => by
      simp only [F, Matrix.transvection, Matrix.add_apply, Matrix.single_apply,
        Polynomial.eval_add, Polynomial.eval_C]
      by_cases h : r = a ∧ s = b
      · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, mul_comm]
      · have h' : ¬(a = r ∧ b = s) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
        simp [h, h']
    funext I
    have hgoal := minor_vanish_1d (by omega : k * D < p) (fun J => R I J) (fun J => hRdeg I J)
      w (w I) F hFdeg (fun t => by
        have h1 : (∑ J : Subk k n,
            compound k (ρ.evalPGL K (slToPGL (Matrix.transvection a b (zc p K t * θ))
              (Matrix.det_transvection_of_ne a b hab _))).val I J * w J) = w I :=
          congrFun (hzmod t) I
        rw [← h1]; refine Finset.sum_congr rfl fun J _ => congrArg (· * w J) ?_
        rw [hRev K _ (Matrix.transvection a b (zc p K t * θ)) (hQev _ _) I J]
        exact congrArg (fun f => MvPolynomial.eval₂ (Int.castRingHom K) f (R I J))
          (funext fun q => hFev (zc p K t) q.1 q.2)) (T * θ⁻¹)
    have hTθ : T * θ⁻¹ * θ = T := inv_mul_cancel_right₀ hθ0 T
    change (∑ J : Subk k n, compound k _ I J * w J) = w I
    rw [← hgoal]; refine Finset.sum_congr rfl fun J _ => congrArg (· * w J) ?_
    rw [hRev K _ (Matrix.transvection a b T) (hQev _ _) I J]
    exact congrArg (fun f => MvPolynomial.eval₂ (Int.castRingHom K) f (R I J))
      (funext fun q => by rw [hFev, hTθ])
  -- Step B: All Heisenberg unipotents W_{a, m, b}(u, v) fix w for m not in {i₀, i₁}.
  have hheis_fix : ∀ {a b m : Fin d} (ham : a ≠ m) (hmb : m ≠ b) (hab : a ≠ b),
      (a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀) → ∀ u v : K,
      (compound k (ρ.evalPGL K
        (slToPGL (heis a m b c2inv u v) (heis_det ham hmb hab h2mul u v))).val).mulVec w = w := by
    intro a b m ham hmb hab hpair u v
    have hW_comm : ∀ x y : K,
        let hEl := slToPGL (diagPair a b c2) (diagPair_det hab c2)
        let wEl := slToPGL (heis a m b c2inv x y) (heis_det ham hmb hab h2mul x y)
        slToPGL (heis a m b c2inv x y) (heis_det ham hmb hab h2mul x y) =
          hEl * wEl * hEl⁻¹ * wEl⁻¹ := fun x y => by
      let hEl := slToPGL (diagPair a b c2) (diagPair_det hab c2)
      let wEl := slToPGL (heis a m b c2inv x y) (heis_det ham hmb hab h2mul x y)
      have hh_inv : hEl⁻¹ = slToPGL (diagPair a b c2⁻¹) (diagPair_det hab c2⁻¹) :=
        inv_eq_of_mul_eq_one_right (by
          rw [← slToPGL_mul]; simp only [diagPair_inv hab c2]; exact congrArg toPGL (Units.ext rfl))
      have hw_inv : wEl⁻¹ = slToPGL (heis a m b c2inv (-x) (-y))
          (heis_det ham hmb hab h2mul (-x) (-y)) :=
        inv_eq_of_mul_eq_one_right (by
          rw [← slToPGL_mul]; simp only [heis_inv ham hmb hab h2mul x y]
          exact congrArg toPGL (Units.ext rfl))
      dsimp only; symm
      rw [hh_inv, hw_inv, ← slToPGL_mul, ← slToPGL_mul, ← slToPGL_mul]
      exact slToPGL_congr _ _ (heis_comm_diagPair ham hmb hab h2mul x y c2 rfl)
    have hW_SU : ∀ x : K, φ (φ x) = x →
        slToPGL (heis a m b c2inv x (φ x)) (heis_det ham hmb hab h2mul x (φ x)) ∈ H_SU := by
      intro x hxx
      refine hmemSU _ _ ?_
      have hJeq : (fun r s : Fin d =>
          if r = a then (if s = b then (1 : K) else 0)
          else if r = b then (if s = a then 1 else 0)
          else if r = s then 1 else 0) = J := by
        ext r s
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · by_cases hr0 : r = i₀ <;> by_cases hr1 : r = i₁ <;>
            (try exact absurd (hr0.symm.trans hr1) h01) <;>
            simp [J, hr0, hr1, h01, h01.symm]
      have hw := wittJ_unitary_heis ham hmb hab h2mul φ hxx hc2φ
      dsimp only at hw
      rwa [hJeq] at hw
    let E : K → K → Matrix (Fin d) (Fin d) K := fun x y =>
      heis a m b c2inv (x + y * θ) (x - y * θ)
    have hzmod2 : ∀ x y : ZMod p,
        (compound k (ρ.evalPGL K
          (slToPGL (E (zc p K x) (zc p K y)) (heis_det ham hmb hab h2mul _ _))).val).mulVec w = w := by
      intro x y
      let ux : K := (zc p K x) + (zc p K y) * θ
      have hφx : φ (zc p K x) = zc p K x := iterFrobenius_zmod e x
      have hφy : φ (zc p K y) = zc p K y := iterFrobenius_zmod e y
      have hφu : φ ux = (zc p K x) - (zc p K y) * θ := by
        simp only [ux, map_add, map_mul, hφx, hφy, hθφ]; ring
      have hφφu : φ (φ ux) = ux := by
        rw [hφu, map_sub, map_mul, hφx, hφy, hθφ]; simp only [ux]; ring
      have hmem1 : slToPGL (heis a m b c2inv ux (φ ux))
          (heis_det ham hmb hab h2mul _ _) ∈ Γ' := by
        rw [hW_comm ux (φ ux)]
        exact mul_comm_mem_commutator (hH_SU hab hpair) (hW_SU ux hφφu)
      have hmem2 : slToPGL (heis a m b c2inv ux (φ ux))
          (heis_det ham hmb hab h2mul _ _) ∈ ⁅Γ', Γ'⁆ := by
        rw [hW_comm ux (φ ux)]
        exact mul_comm_mem_commutator (hH_Γ' hab hpair) hmem1
      have hEeq : slToPGL (E (zc p K x) (zc p K y)) (heis_det ham hmb hab h2mul _ _) =
          slToPGL (heis a m b c2inv ux (φ ux)) (heis_det ham hmb hab h2mul _ _) := by
        exact slToPGL_congr _ _ (by simp only [E, ux, hφu])
      rw [hEeq]; exact hfix _ hmem2
    have hpoly_deg2 : ∀ (α β : K),
        (Polynomial.C α + Polynomial.C β * Polynomial.X).natDegree ≤ 2 := fun α β =>
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hpoly_prod2 : ∀ (α₁ β₁ α₂ β₂ : K),
        (Polynomial.C c2inv * (Polynomial.C α₁ + Polynomial.C β₁ * Polynomial.X) *
          (Polynomial.C α₂ + Polynomial.C β₂ * Polynomial.X)).natDegree ≤ 2 := by
      intro α₁ β₁ α₂ β₂
      rw [mul_assoc]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_mul_le).trans ?_
      have d1 : (Polynomial.C α₁ + Polynomial.C β₁ * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      have d2 : (Polynomial.C α₂ + Polynomial.C β₂ * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      omega
    have hite_ev : ∀ (P : Prop) [Decidable P] (f : Polynomial K) (z : K),
        (if P then f else 0).eval z = if P then f.eval z else 0 := fun P _ f z => by
      split_ifs <;> simp
    have hite_deg : ∀ (P : Prop) [Decidable P] {f : Polynomial K}, f.natDegree ≤ 2 →
        (if P then f else 0).natDegree ≤ 2 := fun P _ f hf => by
      split_ifs; exacts [hf, by simp]
    have hE₁ : ∀ y : K, ∃ F : Fin d → Fin d → Polynomial K,
        (∀ r s, (F r s).natDegree ≤ 2) ∧ ∀ x r s, (F r s).eval x = E x y r s := fun y => by
      let p₁ : Polynomial K := Polynomial.C (y * θ) + Polynomial.C 1 * Polynomial.X
      let p₂ : Polynomial K := Polynomial.C (-(y * θ)) + Polynomial.C 1 * Polynomial.X
      let p₃ : Polynomial K := Polynomial.C c2inv * p₁ * p₂
      refine ⟨fun r s => Polynomial.C ((1 : Matrix (Fin d) (Fin d) K) r s) +
        (if a = r ∧ m = s then p₁ else 0) - (if m = r ∧ b = s then p₂ else 0) -
        (if a = r ∧ b = s then p₃ else 0), fun r s => ?_, fun x r s => ?_⟩
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_sub_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
              (hite_deg _ (hpoly_deg2 _ _))))
            (hite_deg _ (hpoly_deg2 _ _))))
          (hite_deg _ (hpoly_prod2 _ _ _ _)))
      · have hp₁ : p₁.eval x = x + y * θ := by simp [p₁, add_comm]
        have hp₂ : p₂.eval x = x - y * θ := by simp [p₂, sub_eq_add_neg, add_comm]
        have hp₃ : p₃.eval x = c2inv * (x + y * θ) * (x - y * θ) := by simp [p₃, hp₁, hp₂]
        simp only [E, heis, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, hite_ev, hp₁, hp₂, hp₃]
    have hE₂ : ∀ x : K, ∃ G : Fin d → Fin d → Polynomial K,
        (∀ r s, (G r s).natDegree ≤ 2) ∧ ∀ y r s, (G r s).eval y = E x y r s := fun x => by
      let q₁ : Polynomial K := Polynomial.C x + Polynomial.C θ * Polynomial.X
      let q₂ : Polynomial K := Polynomial.C x + Polynomial.C (-θ) * Polynomial.X
      let q₃ : Polynomial K := Polynomial.C c2inv * q₁ * q₂
      refine ⟨fun r s => Polynomial.C ((1 : Matrix (Fin d) (Fin d) K) r s) +
        (if a = r ∧ m = s then q₁ else 0) - (if m = r ∧ b = s then q₂ else 0) -
        (if a = r ∧ b = s then q₃ else 0), fun r s => ?_, fun y r s => ?_⟩
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_sub_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
              (hite_deg _ (hpoly_deg2 _ _))))
            (hite_deg _ (hpoly_deg2 _ _))))
          (hite_deg _ (hpoly_prod2 _ _ _ _)))
      · have hq₁ : q₁.eval y = x + y * θ := by simp only [q₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
        have hq₂ : q₂.eval y = x - y * θ := by simp only [q₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
        have hq₃ : q₃.eval y = c2inv * (x + y * θ) * (x - y * θ) := by simp [q₃, hq₁, hq₂]
        simp only [E, heis, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, hite_ev, hq₁, hq₂, hq₃]
    let x₀ : K := c2inv * (u + v)
    let y₀ : K := c2inv * θ⁻¹ * (u - v)
    have hExy : E x₀ y₀ = heis a m b c2inv u v := by
      simp only [E]
      have hθc : c2inv * θ⁻¹ * (u - v) * θ = c2inv * (u - v) := by
        calc c2inv * θ⁻¹ * (u - v) * θ = c2inv * (u - v) * (θ⁻¹ * θ) := by ring
          _ = c2inv * (u - v) := by rw [inv_mul_cancel₀ hθ0, mul_one]
      have hx1 : x₀ + y₀ * θ = u := by
        simp only [x₀, y₀, hθc]; linear_combination u * h2mul
      have hx2 : x₀ - y₀ * θ = v := by
        simp only [x₀, y₀, hθc]; linear_combination v * h2mul
      rw [hx1, hx2]
    funext I
    have hgoal := minor_vanish_2d hpD (fun J => R I J) (fun J => hRdeg I J) w (w I) E hE₁ hE₂
      (fun x y => by
        have h1 : (∑ J' : Subk k n,
            compound k (ρ.evalPGL K (slToPGL (E (zc p K x) (zc p K y))
              (heis_det ham hmb hab h2mul _ _))).val I J' * w J') = w I :=
          congrFun (hzmod2 x y) I
        rw [← h1]; refine Finset.sum_congr rfl fun J' _ => congrArg (· * w J') ?_
        exact (hRev K _ (E (zc p K x) (zc p K y)) (hQev _ _) I J').symm) x₀ y₀
    rw [hExy] at hgoal
    change (∑ J' : Subk k n, compound k _ I J' * w J') = w I
    rw [← hgoal]; refine Finset.sum_congr rfl fun J' _ => congrArg (· * w J') ?_
    exact hRev K _ (heis a m b c2inv u v) (hQev _ _) I J'
  -- Step C: Extract ALL elementary transvections T_{i, j}(T) (i ≠ j) and finish.
  have hcomp_mul : ∀ A₁ A₂ : Matrix (Fin n) (Fin n) K,
      (compound k A₁).mulVec w = w → (compound k A₂).mulVec w = w →
      (compound k (A₁ * A₂)).mulVec w = w := by
    intro A₁ A₂ h₁ h₂
    have hcb : ∀ I : Subk k n, ((A₂ * BW).submatrix I.1 id).det = w I := fun I =>
      (cauchy_binet A₂ BW I.1).trans (congrFun h₂ I)
    funext I
    change (∑ J' : Subk k n, ((A₁ * A₂).submatrix I.1 J'.1).det * w J') = w I
    rw [← cauchy_binet (A₁ * A₂) BW I.1, Matrix.mul_assoc, cauchy_binet A₁ (A₂ * BW) I.1]
    simp_rw [hcb]; exact congrFun h₁ I
  have hshort0m : ∀ {m : Fin d} (hm0 : m ≠ i₀) (hm1 : m ≠ i₁) (T : K),
      (compound k (ρ.evalPGL K
        (slToPGL (Matrix.transvection i₀ m T)
          (Matrix.det_transvection_of_ne i₀ m hm0.symm T))).val).mulVec w = w := by
    intro m hm0 hm1 T
    have := hheis_fix hm0.symm hm1 h01 (Or.inl ⟨rfl, rfl⟩) T 0
    have heq : heis i₀ m i₁ c2inv T 0 = Matrix.transvection i₀ m T := by
      simp [heis, Matrix.transvection]
    simpa only [heq] using this
  have hshortm0 : ∀ {m : Fin d} (hm0 : m ≠ i₀) (hm1 : m ≠ i₁) (T : K),
      (compound k (ρ.evalPGL K
        (slToPGL (Matrix.transvection m i₀ T)
          (Matrix.det_transvection_of_ne m i₀ hm0 T))).val).mulVec w = w := by
    intro m hm0 hm1 T
    have := hheis_fix hm1.symm hm0 h01.symm (Or.inr ⟨rfl, rfl⟩) 0 (-T)
    have heq : heis i₁ m i₀ c2inv 0 (-T) = Matrix.transvection m i₀ T := by
      simp [heis, Matrix.transvection, sub_eq_add_neg, ← Matrix.single_neg]
    simpa only [heq] using this
  have hshort1m : ∀ {m : Fin d} (hm0 : m ≠ i₀) (hm1 : m ≠ i₁) (T : K),
      (compound k (ρ.evalPGL K
        (slToPGL (Matrix.transvection i₁ m T)
          (Matrix.det_transvection_of_ne i₁ m hm1.symm T))).val).mulVec w = w := by
    intro m hm0 hm1 T
    have := hheis_fix hm1.symm hm0 h01.symm (Or.inr ⟨rfl, rfl⟩) T 0
    have heq : heis i₁ m i₀ c2inv T 0 = Matrix.transvection i₁ m T := by
      simp [heis, Matrix.transvection]
    simpa only [heq] using this
  have hshortm1 : ∀ {m : Fin d} (hm0 : m ≠ i₀) (hm1 : m ≠ i₁) (T : K),
      (compound k (ρ.evalPGL K
        (slToPGL (Matrix.transvection m i₁ T)
          (Matrix.det_transvection_of_ne m i₁ hm1 T))).val).mulVec w = w := by
    intro m hm0 hm1 T
    have := hheis_fix hm0.symm hm1 h01 (Or.inl ⟨rfl, rfl⟩) 0 (-T)
    have heq : heis i₀ m i₁ c2inv 0 (-T) = Matrix.transvection m i₁ T := by
      simp [heis, Matrix.transvection, sub_eq_add_neg, ← Matrix.single_neg]
    simpa only [heq] using this
  refine invariant_top_of_all_transvections (by omega) ρ W bW fun i j hij T => ?_
  by_cases hi0 : i = i₀
  · subst hi0
    by_cases hj1 : j = i₁
    · subst hj1; exact hlong_fix h01 (Or.inl ⟨rfl, rfl⟩) T
    · exact hshort0m hij.symm hj1 T
  · by_cases hi1 : i = i₁
    · subst hi1
      by_cases hj0 : j = i₀
      · subst hj0; exact hlong_fix h01.symm (Or.inr ⟨rfl, rfl⟩) T
      · exact hshort1m hj0 hij.symm T
    · by_cases hj0 : j = i₀
      · subst hj0; exact hshortm0 hi0 hi1 T
      · by_cases hj1 : j = i₁
        · subst hj1; exact hshortm1 hi0 hi1 T
        · have hcomm_tr : Matrix.transvection i j T =
              Matrix.transvection i i₀ T * Matrix.transvection i₀ j 1 *
                Matrix.transvection i i₀ (-T) * Matrix.transvection i₀ j (-1) := by
            have h12 : Matrix.transvection i i₀ T * Matrix.transvection i₀ j 1 =
                1 + Matrix.single i i₀ T + Matrix.single i₀ j 1 + Matrix.single i j T := by
              simp [Matrix.transvection, add_mul, mul_add, add_assoc]
            have h34 : Matrix.transvection i i₀ (-T) * Matrix.transvection i₀ j (-1) =
                1 - Matrix.single i i₀ T - Matrix.single i₀ j 1 + Matrix.single i j T := by
              simp [Matrix.transvection, add_mul, mul_add,
                Matrix.single_neg, sub_eq_add_neg, add_assoc]
            rw [Matrix.mul_assoc _ _ (Matrix.transvection i₀ j (-1)),
                ← Matrix.mul_assoc (Matrix.transvection i i₀ T * Matrix.transvection i₀ j 1),
                Matrix.mul_assoc (Matrix.transvection i i₀ T * Matrix.transvection i₀ j 1),
                h12, h34]
            simp only [add_mul, mul_add, mul_sub, one_mul, mul_one,
              single_mul_single_eq, Ne.symm hi0, hj0, hij.symm, ↓reduceIte, add_zero]
            ext r s; by_cases h1 : i = r ∧ i₀ = s <;> by_cases h2' : i₀ = r ∧ j = s <;> by_cases h3 : i = r ∧ j = s <;> simp [Matrix.transvection, Matrix.single_apply, h1, h2', h3] <;> ring
          have hpgl_eq : slToPGL (Matrix.transvection i j T)
              (Matrix.det_transvection_of_ne i j hij T) =
              slToPGL (Matrix.transvection i i₀ T) (Matrix.det_transvection_of_ne _ _ hi0 _) *
              slToPGL (Matrix.transvection i₀ j 1)
                (Matrix.det_transvection_of_ne _ _ (Ne.symm hj0) _) *
              slToPGL (Matrix.transvection i i₀ (-T)) (Matrix.det_transvection_of_ne _ _ hi0 _) *
              slToPGL (Matrix.transvection i₀ j (-1))
                (Matrix.det_transvection_of_ne _ _ (Ne.symm hj0) _) := by
            rw [← slToPGL_mul, ← slToPGL_mul, ← slToPGL_mul]; exact slToPGL_congr _ _ hcomm_tr
          rw [hpgl_eq, map_mul, map_mul, map_mul]
          exact hcomp_mul _ _ (hcomp_mul _ _ (hcomp_mul _ _
            (hshortm0 hi0 hi1 T) (hshort0m hj0 hj1 1))
            (hshortm0 hi0 hi1 (-T))) (hshort0m hj0 hj1 (-1))

/-! ### Section 6: Master large-characteristic converse theorem for every `rho : PGL_d -> GL_n` -/

/-- For every `d >= 2`, every `n`, and every `Z`-group-scheme representation
`rho : PGL_d -> GL_n`, in sufficiently large prime characteristic `p > max 3 (2 * n * D)` every
`rho_K((G^F)^der)`-invariant subspace of `K^n` is `rho_K(PGL_d(K))`-invariant for every
algebraically closed field `K` of characteristic `p` and every Frobenius endomorphism `F`. -/
theorem pglSchemeRep_hasLargeCharConverse (d n : ℕ) (hd : 2 ≤ d) (ρ : PGLSchemeRep d n) :
    HasLargeCharConverse d n ρ := by
  obtain ⟨D, Q, hQ, hQev⟩ := exists_sl_polys ρ
  refine ⟨max 3 (2 * n * D), fun K _ _ p _ _ hp F hF V hinv => ?_⟩
  have hp3 : 3 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hp2nD : 2 * n * D < p := lt_of_le_of_lt (le_max_right _ _) hp
  have htop_map : ∀ g : PGL d K,
      (⊤ : Subgroup (PGL d K)).map (MulEquiv.toMonoidHom (MulAut.conj g)) = ⊤ := fun g => by
    ext y; exact ⟨fun _ => trivial, fun _ => ⟨g⁻¹ * y * g, trivial,
      by change g * (g⁻¹ * y * g) * g⁻¹ = y; group⟩⟩
  obtain ⟨e, g, he, hsplit | hunit⟩ := hF
  · let V' : Submodule K (Fin n → K) := Submodule.map (Matrix.toLin' (ρ.evalPGL K g⁻¹).val) V
    have hV' : IsSubspaceInvariant ρ
        ⁅fixedPoints (splitFrobPGL d K p e), fixedPoints (splitFrobPGL d K p e)⁆ V' := by
      rwa [conj_invariant, conj_commutator_fixedPoints F (splitFrobPGL d K p e) g hsplit]
    have hk' : Module.finrank K V' ≤ n := by
      have := Submodule.finrank_le V'; rwa [Module.finrank_fin_fun] at this
    have hkd' : Module.finrank K V' * D < p := by
      have : Module.finrank K V' * D ≤ 2 * n * D := by
        calc Module.finrank K V' * D ≤ n * D := Nat.mul_le_mul_right D hk'
          _ ≤ 2 * n * D := by nlinarith
      omega
    have hres := split_case hd hp3 hkd' ρ Q hQ (hQev K) e V' (Module.finBasis K V') hV'
    rwa [conj_invariant, htop_map] at hres
  · let V' : Submodule K (Fin n → K) := Submodule.map (Matrix.toLin' (ρ.evalPGL K g⁻¹).val) V
    have hV' : IsSubspaceInvariant ρ
        ⁅fixedPoints (unitaryFrobPGL d K p e), fixedPoints (unitaryFrobPGL d K p e)⁆ V' := by
      rwa [conj_invariant, conj_commutator_fixedPoints F (unitaryFrobPGL d K p e) g hunit]
    have hk' : Module.finrank K V' ≤ n := by
      have := Submodule.finrank_le V'; rwa [Module.finrank_fin_fun] at this
    have hres : IsSubspaceInvariant ρ ⊤ V' := by
      by_cases hd2 : d = 2
      · subst hd2
        obtain ⟨g₂, hg₂⟩ := unitary_conj_split_two (K := K) (p := p) hp3 e he
        let V'' := Submodule.map (Matrix.toLin' (ρ.evalPGL K g₂⁻¹).val) V'
        have hV'' : IsSubspaceInvariant ρ
            ⁅fixedPoints (splitFrobPGL 2 K p e), fixedPoints (splitFrobPGL 2 K p e)⁆ V'' := by
          rwa [conj_invariant, conj_commutator_fixedPoints _ _ g₂ hg₂]
        have hk'' : Module.finrank K V'' ≤ n := by
          have := Submodule.finrank_le V''; rwa [Module.finrank_fin_fun] at this
        have hkd'' : Module.finrank K V'' * D < p := by
          have : Module.finrank K V'' * D ≤ 2 * n * D := by
            calc Module.finrank K V'' * D ≤ n * D := Nat.mul_le_mul_right D hk''
              _ ≤ 2 * n * D := by nlinarith
          omega
        have hr2 := split_case (by omega) hp3 hkd'' ρ Q hQ (hQev K) e V''
          (Module.finBasis K V'') hV''
        rwa [conj_invariant, htop_map] at hr2
      · have hkd' : 2 * (Module.finrank K V' * D) < p := by
          have : 2 * (Module.finrank K V' * D) ≤ 2 * n * D := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hk')
          omega
        exact unitary_case_ge_three (by omega) hp3 hkd' ρ Q hQ (hQev K) e he V'
          (Module.finBasis K V') hV'
    rwa [conj_invariant, htop_map] at hres

end Mathoverflow513088

theorem OMA.solution : type_of% @OMA.S_mo_513088.main :=
  fun d hd ⟨n, ρ, hρ⟩ => ⟨n, ρ, hρ, Mathoverflow513088.pglSchemeRep_hasLargeCharConverse d n hd ρ⟩
