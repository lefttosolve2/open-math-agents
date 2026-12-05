import Mathlib

namespace OMA.S_mo_354630

open scoped commutatorElement

/-- The special linear group SL_n(F). -/
abbrev SL (n : ℕ) (F : Type) [CommRing F] := Matrix.SpecialLinearGroup (Fin n) F

/-- The projective special linear group PSL_n(F) = SL_n(F) / Z(SL_n(F)). -/
abbrev PSL (n : ℕ) (F : Type) [CommRing F] :=
  SL n F ⧸ Subgroup.center (SL n F)

/-- Natural block-diagonal embedding SL_n(F) → SL_{n+1}(F), A ↦ diag(A, 1). -/
def slEmbed (n : ℕ) (F : Type) [CommRing F] : SL n F →* SL (n + 1) F where
  toFun A :=
    ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A.1 0 0 (1 : Matrix (Fin 1) (Fin 1) F)), by
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, A.2, Matrix.det_one, mul_one]⟩
  map_one' := by
    ext i j
    simp [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.one_apply]
  map_mul' A B := by
    apply Subtype.ext
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A.1 * B.1) 0 0 1) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 1) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B.1 0 0 1)
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

/-- The special unitary group SU_n(F, σ) with respect to an involutive ring automorphism σ. -/
def SU (n : ℕ) (F : Type) [CommRing F] (σ : F ≃+* F) (hσ : ∀ a, σ (σ a) = a) :
    Subgroup (SL n F) where
  carrier := {A | A.1.transpose.map σ * A.1 = 1}
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) F).transpose.map σ * 1 = 1
    rw [Matrix.transpose_one, Matrix.map_one σ (map_zero σ) (map_one σ), mul_one]
  mul_mem' {A B} hA hB := by
    change (A.1 * B.1).transpose.map σ * (A.1 * B.1) = 1
    have hmap_mul : (B.1.transpose * A.1.transpose).map σ =
        B.1.transpose.map σ * A.1.transpose.map σ := by
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [Matrix.transpose_mul, hmap_mul]
    calc B.1.transpose.map σ * A.1.transpose.map σ * (A.1 * B.1)
        = B.1.transpose.map σ * (A.1.transpose.map σ * A.1) * B.1 := by
            simp only [Matrix.mul_assoc]
      _ = B.1.transpose.map σ * 1 * B.1 := by rw [hA]
      _ = B.1.transpose.map σ * B.1 := by rw [mul_one]
      _ = 1 := hB
  inv_mem' {A} hA := by
    change (A⁻¹).1.transpose.map σ * (A⁻¹).1 = 1
    have hmul : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
    have hinv_eq : A.1.transpose.map σ = (A⁻¹).1 := by
      calc A.1.transpose.map σ = A.1.transpose.map σ * 1 := (mul_one _).symm
        _ = A.1.transpose.map σ * (A.1 * (A⁻¹).1) := by rw [hmul]
        _ = (A.1.transpose.map σ * A.1) * (A⁻¹).1 := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * (A⁻¹).1 := by rw [hA]
        _ = (A⁻¹).1 := one_mul _
    have hA_eq : (A⁻¹).1.transpose.map σ = A.1 := by
      rw [← hinv_eq]
      ext i j
      simp [Matrix.transpose_apply, Matrix.map_apply, hσ]
    rw [hA_eq, hmul]

/-- The projective special unitary group PSU_n(F, σ). -/
abbrev PSU (n : ℕ) (F : Type) [CommRing F] (σ : F ≃+* F) (hσ : ∀ a, σ (σ a) = a) :=
  SU n F σ hσ ⧸ Subgroup.center (SU n F σ hσ)

/-- Natural block-diagonal embedding SU_n(F, σ) → SU_{n+1}(F, σ). -/
def suEmbed (n : ℕ) (F : Type) [CommRing F] (σ : F ≃+* F) (hσ : ∀ a, σ (σ a) = a) :
    SU n F σ hσ →* SU (n + 1) F σ hσ where
  toFun A := ⟨slEmbed n F A.1, by
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A.1.1 0 0 (1 : Matrix (Fin 1) (Fin 1) F))).transpose.map σ *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A.1.1 0 0 1) = 1
    simp only [Matrix.reindex_apply]
    have htr : ((Matrix.fromBlocks A.1.1 0 0
        (1 : Matrix (Fin 1) (Fin 1) F)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).transpose.map σ =
        (Matrix.fromBlocks (A.1.1.transpose.map σ) 0 0
          (1 : Matrix (Fin 1) (Fin 1) F)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      rw [Matrix.transpose_submatrix, ← Matrix.submatrix_map, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_map]
      simp only [Matrix.transpose_zero, Matrix.transpose_one,
        Matrix.map_zero σ (map_zero σ), Matrix.map_one σ (map_zero σ) (map_one σ)]
    rw [htr, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    have hA : A.1.1.transpose.map σ * A.1.1 = 1 := A.2
    ext i j
    simp [hA, Matrix.fromBlocks_one, Matrix.one_apply]⟩
  map_one' := Subtype.ext (map_one (slEmbed n F))
  map_mul' A B := Subtype.ext (map_mul (slEmbed n F) A.1 B.1)

/-- The projective symplectic group PSp_{2n}(F). -/
abbrev PSp (n : ℕ) (F : Type) [CommRing F] :=
  Matrix.symplecticGroup (Fin n) F ⧸ Subgroup.center (Matrix.symplecticGroup (Fin n) F)

/-- Reindexing equivalence separating the last hyperbolic pair in Fin (n+1) ⊕ Fin (n+1). -/
def spEquiv (n : ℕ) : (Fin n ⊕ Fin n) ⊕ (Fin 1 ⊕ Fin 1) ≃ Fin (n + 1) ⊕ Fin (n + 1) :=
  (Equiv.sumSumSumComm (Fin n) (Fin n) (Fin 1) (Fin 1)).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- Natural embedding Sp_{2n}(F) → Sp_{2(n+1)}(F) acting trivially on the added hyperbolic pair. -/
def spEmbed (n : ℕ) (F : Type) [CommRing F] :
    Matrix.symplecticGroup (Fin n) F →* Matrix.symplecticGroup (Fin (n + 1)) F where
  toFun A :=
    ⟨Matrix.reindex (spEquiv n) (spEquiv n)
      (Matrix.fromBlocks A.1 0 0 (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F)), by
      rw [SymplecticGroup.mem_iff]
      simp only [Matrix.reindex_apply]
      have hJ_symm : (Matrix.J (Fin (n + 1)) F).submatrix (spEquiv n) (spEquiv n) =
          Matrix.fromBlocks (Matrix.J (Fin n) F) 0 0 (Matrix.J (Fin 1) F) := by
        ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
          simp [Matrix.J, spEquiv, Matrix.fromBlocks, Matrix.one_apply] <;>
          (try (intro h; have := congrArg Fin.val h; simp at this; omega))
      have hJ : Matrix.J (Fin (n + 1)) F =
          (Matrix.fromBlocks (Matrix.J (Fin n) F) 0 0 (Matrix.J (Fin 1) F)).submatrix
            (spEquiv n).symm (spEquiv n).symm := by
        rw [← hJ_symm, Matrix.submatrix_submatrix]
        ext i j
        simp
      have htr : ((Matrix.fromBlocks A.1 0 0
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F)).submatrix
          (spEquiv n).symm (spEquiv n).symm).transpose =
          (Matrix.fromBlocks A.1.transpose 0 0 1).submatrix
          (spEquiv n).symm (spEquiv n).symm := by
        rw [Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]
        simp only [Matrix.transpose_zero, Matrix.transpose_one]
      rw [hJ, htr, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have hA : A.1 * Matrix.J (Fin n) F * A.1.transpose = Matrix.J (Fin n) F := A.2
      simp [hA]⟩
  map_one' := by
    ext i j
    simp [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.one_apply]
  map_mul' A B := by
    apply Subtype.ext
    change Matrix.reindex (spEquiv n) (spEquiv n)
      (Matrix.fromBlocks (A.1 * B.1) 0 0 1) =
      Matrix.reindex (spEquiv n) (spEquiv n) (Matrix.fromBlocks A.1 0 0 1) *
      Matrix.reindex (spEquiv n) (spEquiv n) (Matrix.fromBlocks B.1 0 0 1)
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

/-- The orthogonal group O(Q) of a quadratic form Q. -/
def OrthGroup {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ v, Q (g v) = Q v}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh v := by
    change Q (g (h v)) = Q v
    rw [hg, hh]
  inv_mem' {g} hg v := by
    have := hg (g.symm v)
    simpa using this.symm

/-- The commutator subgroup Ω(Q) = [O(Q), O(Q)]. -/
abbrev Omega {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) := commutator (OrthGroup Q)

/-- The projective orthogonal group PΩ(Q) = Ω(Q) / Z(Ω(Q)). -/
abbrev POmega {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) :=
  Omega Q ⧸ Subgroup.center (Omega Q)

/-- Orthogonal direct sum of a quadratic form Q with a hyperbolic plane H(x, y) = x * y. -/
def addHyperbolic {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : QuadraticForm F (V × (F × F)) where
  toFun p := Q p.1 + p.2.1 * p.2.2
  toFun_smul a p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Q.map_smul]
    ring
  exists_companion' := by
    refine ⟨LinearMap.mk₂ F
      (fun p q : V × (F × F) => Q.polarBilin p.1 q.1 + p.2.1 * q.2.2 + q.2.1 * p.2.2)
      (fun p₁ p₂ q => by simp [map_add]; ring)
      (fun c p q => by simp [map_smul]; ring)
      (fun p q₁ q₂ => by simp [map_add]; ring)
      (fun c p q => by simp [map_smul]; ring), ?_⟩
    intro p q
    simp only [LinearMap.mk₂_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      Prod.fst_add, Prod.snd_add]
    ring

/-- Natural embedding O(Q) → O(Q ⊥ H) acting trivially on the added hyperbolic plane. -/
def orthEmbed {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : OrthGroup Q →* OrthGroup (addHyperbolic Q) where
  toFun g := ⟨g.1.prodCongr (LinearEquiv.refl F (F × F)), fun p => by
    change Q (g.1 p.1) + p.2.1 * p.2.2 = Q p.1 + p.2.1 * p.2.2
    rw [g.2]⟩
  map_one' := by
    ext ⟨v, x, y⟩ <;> rfl
  map_mul' g h := by
    ext ⟨v, x, y⟩ <;> rfl

/-- Natural embedding Ω(Q) → Ω(Q ⊥ H) induced by orthEmbed. -/
def omegaEmbed {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) : Omega Q →* Omega (addHyperbolic Q) where
  toFun g := ⟨orthEmbed Q g.1, by
    have hx : g.1 ∈ ⁅(⊤ : Subgroup (OrthGroup Q)), (⊤ : Subgroup (OrthGroup Q))⁆ := g.2
    rw [Subgroup.commutator_def] at hx
    refine Subgroup.closure_induction
      (p := fun y _ => orthEmbed Q y ∈ commutator (OrthGroup (addHyperbolic Q)))
      ?_ (by simp) (fun _ _ _ _ ha hb => Subgroup.mul_mem _ ha hb)
      (fun _ _ ha => Subgroup.inv_mem _ ha) hx
    rintro _ ⟨a, _, b, _, rfl⟩
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  map_one' := Subtype.ext (map_one (orthEmbed Q))
  map_mul' g h := Subtype.ext (map_mul (orthEmbed Q) g.1 h.1)

/-- MathOverflow 354630: Let G_n(q) = (P)SL_n(q), (P)SU_n(q), (P)Sp_{2n}(q),
Ω_{2n+1}(q), (P)Ω^±_{2n}(q) be a simple classical group, with the natural
embedding G_{n-1}(q) ⊂ G_n(q) if there is such. Claim: if x, y ∈ G_{n-1}(q)
satisfy x^T = y for some T ∈ Aut(G_n(q)), then there exists t ∈ Aut(G_{n-1}(q))
such that x^t = y. -/
theorem main :
    (∀ (n : ℕ) (F : Type) [Field F] [Fintype F]
      [IsSimpleGroup (PSL n F)] [IsSimpleGroup (PSL (n + 1) F)]
      (ι : PSL n F →* PSL (n + 1) F),
      (∀ A : SL n F, ι (QuotientGroup.mk A) = QuotientGroup.mk (slEmbed n F A)) →
      Function.Injective ι →
      ∀ x y : PSL n F,
        (∃ T : MulAut (PSL (n + 1) F), T (ι x) = ι y) →
        (∃ t : MulAut (PSL n F), t x = y)) ∧
    (∀ (n : ℕ) (F : Type) [Field F] [Fintype F] (σ : F ≃+* F) (hσ : ∀ a, σ (σ a) = a),
      σ ≠ RingEquiv.refl F →
      ∀ [IsSimpleGroup (PSU n F σ hσ)] [IsSimpleGroup (PSU (n + 1) F σ hσ)]
        (ι : PSU n F σ hσ →* PSU (n + 1) F σ hσ),
        (∀ A : SU n F σ hσ, ι (QuotientGroup.mk A) = QuotientGroup.mk (suEmbed n F σ hσ A)) →
        Function.Injective ι →
        ∀ x y : PSU n F σ hσ,
          (∃ T : MulAut (PSU (n + 1) F σ hσ), T (ι x) = ι y) →
          (∃ t : MulAut (PSU n F σ hσ), t x = y)) ∧
    (∀ (n : ℕ) (F : Type) [Field F] [Fintype F]
      [IsSimpleGroup (PSp n F)] [IsSimpleGroup (PSp (n + 1) F)]
      (ι : PSp n F →* PSp (n + 1) F),
      (∀ A : Matrix.symplecticGroup (Fin n) F,
        ι (QuotientGroup.mk A) = QuotientGroup.mk (spEmbed n F A)) →
      Function.Injective ι →
      ∀ x y : PSp n F,
        (∃ T : MulAut (PSp (n + 1) F), T (ι x) = ι y) →
        (∃ t : MulAut (PSp n F), t x = y)) ∧
    (∀ (d : ℕ) (F : Type) [Field F] [Fintype F] (Q : QuadraticForm F (Fin d → F)),
      Q.polarBilin.Nondegenerate →
      ∀ [IsSimpleGroup (POmega Q)] [IsSimpleGroup (POmega (addHyperbolic Q))]
        (ι : POmega Q →* POmega (addHyperbolic Q)),
        (∀ g : Omega Q, ι (QuotientGroup.mk g) = QuotientGroup.mk (omegaEmbed Q g)) →
        Function.Injective ι →
        ∀ x y : POmega Q,
          (∃ T : MulAut (POmega (addHyperbolic Q)), T (ι x) = ι y) →
          (∃ t : MulAut (POmega Q), t x = y)) := by
  sorry

end OMA.S_mo_354630
