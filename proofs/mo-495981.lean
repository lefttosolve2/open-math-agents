import OMAStatements.S_mo_495981

namespace OMA.S_mo_495981

open scoped BigOperators

private abbrev K5 := ZMod 5
private abbrev M5 := Matrix (Fin 5) (Fin 5) K5
private abbrev L5 := LieAlgebra.SpecialLinear.sl (Fin 5) K5

private lemma sl_coe_bracket (x y : L5) :
    ((⁅x, y⁆ : L5) : M5) = (x : M5) * (y : M5) - (y : M5) * (x : M5) := rfl

private lemma trace_bracket (A B : M5) : (A * B - B * A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private lemma mem_sl_iff (A : M5) :
    A ∈ LieAlgebra.SpecialLinear.sl (Fin 5) K5 ↔ A.trace = 0 := by
  rfl

private def projSL : M5 →ₗ[K5] L5 where
  toFun B :=
    ⟨B - B.trace • Matrix.single (0 : Fin 5) 0 (1 : K5), by
      rw [mem_sl_iff, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      have h1 : (Matrix.single (0 : Fin 5) 0 (1 : K5)).trace = 1 := by
        simp [Matrix.trace, Matrix.diag, Matrix.single]
      rw [h1, mul_one, sub_self]⟩
  map_add' A B := by
    apply Subtype.ext
    change A + B - (A + B).trace • Matrix.single (0 : Fin 5) 0 (1 : K5) =
      (A - A.trace • Matrix.single (0 : Fin 5) 0 (1 : K5)) +
      (B - B.trace • Matrix.single (0 : Fin 5) 0 (1 : K5))
    rw [Matrix.trace_add, add_smul]
    abel
  map_smul' c A := by
    apply Subtype.ext
    change c • A - (c • A).trace • Matrix.single (0 : Fin 5) 0 (1 : K5) =
      c • (A - A.trace • Matrix.single (0 : Fin 5) 0 (1 : K5))
    rw [Matrix.trace_smul, smul_eq_mul, smul_sub, mul_smul]

private lemma projSL_val (B : M5) :
    (projSL B : M5) = B - B.trace • Matrix.single (0 : Fin 5) 0 (1 : K5) := rfl

private def inclSL : L5 →ₗ[K5] M5 where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma inclSL_apply (x : L5) : inclSL x = (x : M5) := rfl

private def adGL (A : M5) : M5 →ₗ[K5] M5 where
  toFun Z := A * Z - Z * A
  map_add' Z₁ Z₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c Z := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma trace_adGL_comp (X Y : M5) (hX : X.trace = 0) (hY : Y.trace = 0) :
    LinearMap.trace K5 M5 (adGL X ∘ₗ adGL Y) = 0 := by
  let b := Matrix.stdBasis K5 (Fin 5) (Fin 5)
  rw [LinearMap.trace_eq_matrix_trace K5 b (adGL X ∘ₗ adGL Y)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  have hdiag : ∀ p : Fin 5 × Fin 5,
      b.repr ((adGL X ∘ₗ adGL Y) (b p)) p =
        (X * Y) p.1 p.1 - X p.1 p.1 * Y p.2 p.2 - Y p.1 p.1 * X p.2 p.2 + (Y * X) p.2 p.2 := by
    rintro ⟨a, c⟩
    have hhb : ∀ p : Fin 5 × Fin 5, b p = Matrix.single p.1 p.2 (1 : K5) := fun ⟨i, j⟩ => by
      simp [b, Matrix.stdBasis_eq_single]
    have hb : b (a, c) = Matrix.single a c (1 : K5) := hhb (a, c)
    have hrepr : ∀ A : M5, b.repr A (a, c) = A a c := fun A => by
      have hA := congrArg (fun M : M5 => M a c) (b.sum_repr A)
      simp_rw [hhb] at hA
      have hsum : (∑ p : Fin 5 × Fin 5, b.repr A p • Matrix.single p.1 p.2 (1 : K5)) a c =
          b.repr A (a, c) := by
        rw [Matrix.sum_apply, Finset.sum_eq_single (a, c)]
        · simp [Matrix.single]
        · rintro ⟨i, j⟩ _ hij
          simp only [Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
          split_ifs with h
          · exact absurd (Prod.ext h.1 h.2) hij
          · simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum] at hA
      exact hA
    rw [hrepr, LinearMap.comp_apply, hb]
    let Eac : M5 := Matrix.single a c (1 : K5)
    change (X * (Y * Eac - Eac * Y) - (Y * Eac - Eac * Y) * X) a c = _
    have h1 : (X * (Y * Eac - Eac * Y) - (Y * Eac - Eac * Y) * X) a c =
        ((X * Y) * Eac) a c - (X * Eac * Y) a c -
        (Y * Eac * X) a c + (Eac * (Y * X)) a c := by
      have hm : X * (Y * Eac - Eac * Y) - (Y * Eac - Eac * Y) * X =
          (X * Y) * Eac - X * Eac * Y - Y * Eac * X + Eac * (Y * X) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      rw [hm]; rfl
    rw [h1]
    have hm1 : ∀ A : M5, (A * Eac) a c = A a a := fun A => by
      simp [Eac, Matrix.mul_apply, Matrix.single]
    have hm2 : ∀ A : M5, (Eac * A) a c = A c c := fun A => by
      simp [Eac, Matrix.mul_apply, Matrix.single]
    have hm3 : ∀ A B : M5, (A * Eac * B) a c = A a a * B c c := fun A B => by
      rw [Matrix.mul_apply, Finset.sum_eq_single c]
      · rw [hm1 A]
      · intro x _ hxc
        have hz : (A * Eac) a x = 0 := by
          simp [Eac, Matrix.mul_apply, Matrix.single, Ne.symm hxc]
        rw [hz, zero_mul]
      · intro h; exact (h (Finset.mem_univ c)).elim
    rw [hm1, hm2, hm3, hm3]
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  have hS1 : ∑ a : Fin 5, ∑ c : Fin 5, (X * Y) a a = 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 : (5 : K5) = 0 := by decide
    simp [h5]
  have hS4 : ∑ a : Fin 5, ∑ c : Fin 5, (Y * X) c c = 0 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 : (5 : K5) = 0 := by decide
    simp [h5]
  have hS2 : ∑ a : Fin 5, ∑ c : Fin 5, X a a * Y c c = 0 := by
    have : ∑ a : Fin 5, ∑ c : Fin 5, X a a * Y c c = X.trace * Y.trace := by
      simp only [Matrix.trace, Matrix.diag, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [this, hX, zero_mul]
  have hS3 : ∑ a : Fin 5, ∑ c : Fin 5, Y a a * X c c = 0 := by
    have : ∑ a : Fin 5, ∑ c : Fin 5, Y a a * X c c = Y.trace * X.trace := by
      simp only [Matrix.trace, Matrix.diag, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [this, hY, zero_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hS1, hS2, hS3, hS4, sub_zero, add_zero]

private lemma killingForm_L5_zero : killingForm K5 L5 = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  ext x y
  rw [killingForm_apply_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  let f : M5 →ₗ[K5] M5 := adGL x.1 ∘ₗ adGL y.1
  have hcomp1 : inclSL ∘ₗ (projSL ∘ₗ f) = f := by
    apply LinearMap.ext; intro Z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, inclSL_apply, projSL_val]
    have htr : (f Z).trace = 0 := trace_bracket x.1 (adGL y.1 Z)
    rw [htr, zero_smul, sub_zero]
  have hcomp2 : (projSL ∘ₗ f) ∘ₗ inclSL = LieAlgebra.ad K5 L5 x ∘ₗ LieAlgebra.ad K5 L5 y := by
    apply LinearMap.ext; intro z
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, inclSL_apply, projSL_val]
    have htr : (adGL x.1 (adGL y.1 z.1)).trace = 0 := trace_bracket x.1 (adGL y.1 z.1)
    rw [htr, zero_smul, sub_zero]
    rfl
  have htr_comm := LinearMap.trace_comp_comm K5 L5 M5
  have heq := LinearMap.congr_fun (LinearMap.congr_fun htr_comm (projSL ∘ₗ f)) inclSL
  simp only [LinearMap.compr₂_apply, LinearMap.flip_apply] at heq
  change LinearMap.trace K5 L5 ((projSL ∘ₗ f) ∘ₗ inclSL) =
      LinearMap.trace K5 M5 (inclSL ∘ₗ (projSL ∘ₗ f)) at heq
  rw [hcomp2, hcomp1] at heq
  rw [heq]
  exact trace_adGL_comp x.1 y.1 x.2 y.2

private def eSL (i j : Fin 5) (hij : i ≠ j) : L5 :=
  ⟨Matrix.single i j (1 : K5), by
    rw [mem_sl_iff, Matrix.trace]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.diag, Matrix.single, Matrix.of_apply]
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hij
    · rfl⟩

private lemma bracket_eSL {i r j : Fin 5} (hir : i ≠ r) (hrj : r ≠ j) (hij : i ≠ j) :
    ⁅eSL i r hir, eSL r j hrj⁆ = eSL i j hij := by
  apply Subtype.ext
  rw [sl_coe_bracket]
  dsimp only [eSL]
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  have h1 : (∑ x : Fin 5, (if i = a ∧ r = x then (1 : K5) else 0) *
      (if r = x ∧ j = b then (1 : K5) else 0)) =
      if i = a ∧ j = b then 1 else 0 := by
    rw [Finset.sum_eq_single r]
    · by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
    · intro x _ hxr; simp [Ne.symm hxr]
    · intro h; exact (h (Finset.mem_univ r)).elim
  have h2 : (∑ x : Fin 5, (if r = a ∧ j = x then (1 : K5) else 0) *
      (if i = x ∧ r = b then (1 : K5) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h : j = x
    · subst h; simp [hij]
    · simp [h]
  rw [h1, h2, sub_zero]

private lemma not_isSolvable_L5 : ¬ LieAlgebra.IsSolvable L5 := by
  intro hsolv
  have hmem : ∀ k : ℕ, ∀ (i j : Fin 5) (hij : i ≠ j),
      eSL i j hij ∈ LieAlgebra.derivedSeries ℤ L5 k := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      change eSL i j hij ∈ (⊤ : LieIdeal ℤ L5)
      trivial
    | succ k ih =>
      intro i j hij
      have hex : ∃ r : Fin 5, i ≠ r ∧ r ≠ j := by
        by_cases h0 : i ≠ 0 ∧ j ≠ 0
        · exact ⟨0, h0.1, h0.2.symm⟩
        · by_cases h1 : i ≠ 1 ∧ j ≠ 1
          · exact ⟨1, h1.1, h1.2.symm⟩
          · refine ⟨2, ?_, ?_⟩ <;> intro h <;> subst h <;> simp_all
      rcases hex with ⟨r, hir, hrj⟩
      rw [← bracket_eSL hir hrj hij, LieAlgebra.derivedSeries_def,
        LieAlgebra.derivedSeriesOfIdeal_succ, ← LieAlgebra.derivedSeries_def]
      exact LieSubmodule.lie_mem_lie (ih i r hir) (ih r j hrj)
  rcases hsolv.solvable_int with ⟨k, hk⟩
  have h0 : eSL 0 1 (by decide) ∈ (⊥ : LieIdeal ℤ L5) := by
    rw [← hk]
    exact hmem k 0 1 (by decide)
  have heq : eSL 0 1 (by decide) = 0 := h0
  have hentry := congrArg (fun A : L5 => (A : M5) 0 1) heq
  have h10 : (1 : K5) = 0 := by simpa [eSL, Matrix.single] using hentry
  exact absurd h10 (by decide)

private lemma disproof_proof : ¬ (∀ (K : Type) [Field K], ringChar K ≠ 0 → ringChar K ≠ 2 → ringChar K ≠ 3 →
      ∀ (L : Type) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L],
        killingForm K L = 0 → LieAlgebra.IsSolvable L) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  have hchar : ringChar K5 = 5 := ZMod.ringChar_zmod_n 5
  have hsolv : LieAlgebra.IsSolvable L5 :=
    h K5 (by rw [hchar]; decide) (by rw [hchar]; decide) (by rw [hchar]; decide) L5 killingForm_L5_zero
  exact not_isSolvable_L5 hsolv

end OMA.S_mo_495981

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495981.main) :=
  OMA.S_mo_495981.disproof_proof
