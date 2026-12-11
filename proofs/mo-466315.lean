import OMAStatements.S_mo_466315
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace OMA.P_mo_466315

open OMA.S_mo_466315

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev SL2F5 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)

private def mkSL2 (a b c d : ZMod 5) (h : a * d - b * c = 1) : SL2F5 :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

private lemma sl2_mul_coe (A B : SL2F5) :
    ((A * B : SL2F5) : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) * (B : Matrix (Fin 2) (Fin 2) (ZMod 5)) := rfl

private def upper (a : ZMod 5) : SL2F5 :=
  mkSL2 1 a 0 1 (by ring)

private def lower (b : ZMod 5) : SL2F5 :=
  mkSL2 1 0 b 1 (by ring)

private def diag2 : SL2F5 :=
  mkSL2 2 0 0 3 (by decide)

private def negOne : SL2F5 :=
  mkSL2 (-1) 0 0 (-1) (by decide)

private lemma negOne_mul_negOne : negOne * negOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma negOne_ne_one : negOne ≠ 1 := by
  intro h
  have h00 : (negOne : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 =
      ((1 : SL2F5) : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0 :=
    congrArg (fun M : SL2F5 => (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h
  revert h00
  decide

private lemma negOne_mul_comm (M : SL2F5) : negOne * M = M * negOne := by
  ext i j
  rw [sl2_mul_coe, sl2_mul_coe]
  fin_cases i <;> fin_cases j <;>
    simp [negOne, mkSL2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diag2_sq : diag2 * diag2 = negOne := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma upper_comm_diag2 (a : ZMod 5) :
    diag2 * upper a * diag2⁻¹ * (upper a)⁻¹ = upper (3 * a) := by
  have hinv_d : diag2⁻¹ = mkSL2 3 0 0 2 (by decide) := by
    apply inv_eq_of_mul_eq_one_right
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hinv_u : (upper a)⁻¹ = upper (-a) := by
    apply inv_eq_of_mul_eq_one_right
    ext i j
    rw [sl2_mul_coe]
    fin_cases i <;> fin_cases j <;>
      simp [upper, mkSL2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv_d, hinv_u]
  ext i j
  rw [sl2_mul_coe, sl2_mul_coe, sl2_mul_coe]
  fin_cases i <;> fin_cases j <;>
    simp [diag2, upper, mkSL2, Matrix.mul_apply, Fin.sum_univ_two]
  · decide
  · rw [show -(2 * 3 * a) + 2 * a * 2 = (-2 : ZMod 5) * a by ring,
      show (-2 : ZMod 5) = 3 by decide]
  · decide

private lemma lower_comm_diag2 (b : ZMod 5) :
    diag2⁻¹ * lower b * diag2 * (lower b)⁻¹ = lower (3 * b) := by
  have hinv_d : diag2⁻¹ = mkSL2 3 0 0 2 (by decide) := by
    apply inv_eq_of_mul_eq_one_right
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hinv_l : (lower b)⁻¹ = lower (-b) := by
    apply inv_eq_of_mul_eq_one_right
    ext i j
    rw [sl2_mul_coe]
    fin_cases i <;> fin_cases j <;>
      simp [lower, mkSL2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv_d, hinv_l]
  ext i j
  rw [sl2_mul_coe, sl2_mul_coe, sl2_mul_coe]
  fin_cases i <;> fin_cases j <;>
    simp [diag2, lower, mkSL2, Matrix.mul_apply, Fin.sum_univ_two]
  · decide
  · rw [show 2 * b * 2 + -(2 * 3 * b) = (-2 : ZMod 5) * b by ring,
      show (-2 : ZMod 5) = 3 by decide]
  · decide

private lemma diag_as_transvections (a : ZMod 5) (ha : a ≠ 0) :
    mkSL2 a 0 0 a⁻¹ (by rw [mul_inv_cancel₀ ha]; ring) =
      upper a * lower (-a⁻¹) * upper a * upper (-1) * lower 1 * upper (-1) := by
  ext i j
  rw [sl2_mul_coe, sl2_mul_coe, sl2_mul_coe, sl2_mul_coe, sl2_mul_coe]
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, mkSL2, Matrix.mul_apply, Fin.sum_univ_two,
      mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]

private lemma sl2_eq_of_a_ne_zero (M : SL2F5) (ha : M.1 0 0 ≠ 0) :
    M = lower (M.1 1 0 * (M.1 0 0)⁻¹) *
        (mkSL2 (M.1 0 0) 0 0 (M.1 0 0)⁻¹ (by rw [mul_inv_cancel₀ ha]; ring)) *
        upper ((M.1 0 0)⁻¹ * M.1 0 1) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two] at h
    exact h
  ext i j
  rw [sl2_mul_coe, sl2_mul_coe]
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, mkSL2, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  · have h11 : M.1 1 1 = (M.1 0 0)⁻¹ * (1 + M.1 0 1 * M.1 1 0) := by
      apply mul_left_cancel₀ ha
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      linear_combination hdet
    rw [h11]
    field_simp [ha]
    ring

private lemma sl2_hom_to_comm_trivial {H : Type*} [CommGroup H] (φ : SL2F5 →* H) :
    ∀ M : SL2F5, φ M = 1 := by
  have hcomm : ∀ x y : SL2F5, φ (x * y * x⁻¹ * y⁻¹) = 1 := by
    intro x y
    simp only [map_mul, map_inv]
    rw [mul_comm (φ x) (φ y), mul_inv_cancel_right, mul_inv_cancel]
  have hup : ∀ a : ZMod 5, φ (upper a) = 1 := by
    intro a
    have h1 := hcomm diag2 (upper (2 * a))
    rw [upper_comm_diag2] at h1
    have h32 : (3 : ZMod 5) * (2 * a) = a := by
      have : (3 : ZMod 5) * 2 = 1 := by decide
      rw [← mul_assoc, this, one_mul]
    rw [h32] at h1
    exact h1
  have hlo : ∀ b : ZMod 5, φ (lower b) = 1 := by
    intro b
    have h1 := hcomm diag2⁻¹ (lower (2 * b))
    rw [inv_inv, lower_comm_diag2] at h1
    have h32 : (3 : ZMod 5) * (2 * b) = b := by
      have : (3 : ZMod 5) * 2 = 1 := by decide
      rw [← mul_assoc, this, one_mul]
    rw [h32] at h1
    exact h1
  have hpos : ∀ M : SL2F5, M.1 0 0 ≠ 0 → φ M = 1 := by
    intro M ha
    rw [sl2_eq_of_a_ne_zero M ha, diag_as_transvections _ ha]
    simp [map_mul, hup, hlo]
  intro M
  by_cases ha : M.1 0 0 = 0
  · have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      have h := M.2
      rw [Matrix.det_fin_two] at h
      exact h
    have hc : M.1 1 0 ≠ 0 := by
      intro hc0
      rw [ha, hc0] at hdet
      simp only [zero_mul, mul_zero, sub_self] at hdet
      exact zero_ne_one hdet
    have hmul00 : (upper 1 * M).1 0 0 ≠ 0 := by
      have heq : (upper 1 * M).1 0 0 = M.1 1 0 := by
        rw [sl2_mul_coe]
        simp [upper, mkSL2, Matrix.mul_apply, Fin.sum_univ_two, ha]
      rw [heq]
      exact hc
    have h1 := hpos (upper 1 * M) hmul00
    rw [map_mul, hup 1, one_mul] at h1
    exact h1
  · exact hpos M ha

private def centerZ : Subgroup SL2F5 where
  carrier := {M | M = 1 ∨ M = negOne}
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul negOne)
    · exact Or.inr (mul_one negOne)
    · exact Or.inl negOne_mul_negOne
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro x (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right negOne_mul_negOne)

private instance : centerZ.Normal where
  conj_mem := by
    rintro n (rfl | rfl) g
    · exact Or.inl (by simp)
    · exact Or.inr (by rw [← negOne_mul_comm, mul_assoc, mul_inv_cancel, mul_one])

private abbrev PSL2F5 := SL2F5 ⧸ centerZ

private lemma psl2_hom_to_comm_trivial {H : Type*} [CommGroup H] (φ : PSL2F5 →* H) :
    ∀ g : PSL2F5, φ g = 1 := by
  intro g
  induction g using QuotientGroup.induction_on with
  | H M => exact sl2_hom_to_comm_trivial (φ.comp (QuotientGroup.mk' centerZ)) M

private def signMap : ZMod 2 → SL2F5 := fun x => if x.val = 0 then 1 else negOne

private lemma signMap_add (a b : ZMod 2) : signMap (a + b) = signMap a * signMap b := by
  fin_cases a <;> fin_cases b
  · exact (one_mul 1).symm
  · exact (one_mul negOne).symm
  · exact (mul_one negOne).symm
  · exact negOne_mul_negOne.symm

private lemma signMap_inj {a b : ZMod 2} (h : signMap a = signMap b) : a = b := by
  fin_cases a <;> fin_cases b
  · rfl
  · exact (negOne_ne_one h.symm).elim
  · exact (negOne_ne_one h).elim
  · rfl

private lemma signMap_mul_comm (a : ZMod 2) (M : SL2F5) : signMap a * M = M * signMap a := by
  dsimp [signMap]
  split_ifs
  · simp
  · exact negOne_mul_comm M

private lemma signMap_mem_center (a : ZMod 2) : signMap a ∈ centerZ := by
  dsimp [signMap]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma eq_signMap_mul_of_mk_eq {M N : SL2F5}
    (h : (QuotientGroup.mk M : PSL2F5) = QuotientGroup.mk N) :
    ∃ a : ZMod 2, M = signMap a * N := by
  have hmem : N⁻¹ * M ∈ centerZ := (QuotientGroup.eq).mp h.symm
  rcases hmem with h1 | h2
  · refine ⟨0, ?_⟩
    simp only [signMap, ZMod.val_zero, ↓reduceIte, one_mul]
    have := congrArg (fun X => N * X) h1
    simpa [mul_assoc] using this
  · refine ⟨1, ?_⟩
    simp only [signMap, ZMod.val_one, one_ne_zero, ↓reduceIte]
    have := congrArg (fun X => N * X) h2
    simpa [mul_assoc, negOne_mul_comm] using this

private lemma gl1_comm {R : Type*} [CommRing R]
    (A B : Matrix.GeneralLinearGroup (Fin 1) R) : A * B = B * A := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_neg (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private lemma adAction_one {p n : ℕ} {G : Type*} [Group G] (g : G)
    (X : Matrix (Fin n) (Fin n) (ZMod p)) :
    adAction (1 : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)) g X = X := by
  simp [adAction]

private theorem main_proof :
    ∃ (p : ℕ) (_ : Fact p.Prime) (G : Type)
      (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G)
      (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (n : ℕ) (ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)),
      SatisfiesPhiP p G ∧
      (letI : TopologicalSpace (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := ⊥
       Continuous ρbar) ∧
      IsAbsIrreducible ρbar ∧
      HasUniversalDeformationRingZp ρbar ∧
      H1Vanishes ρbar ∧
      H2Nonzero ρbar := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : TopologicalSpace PSL2F5 := ⊥
  have _ : DiscreteTopology PSL2F5 := ⟨rfl⟩
  have _ : IsTopologicalGroup PSL2F5 :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have _ : Finite SL2F5 := Finite.of_injective (fun M : SL2F5 => M.1) Subtype.val_injective
  have _ : Finite PSL2F5 := Quotient.finite _
  have _ : CompactSpace PSL2F5 := Finite.compactSpace
  refine ⟨2, inferInstance, PSL2F5, inferInstance, ⊥, inferInstance, inferInstance,
    inferInstance, inferInstance, 1, (1 : PSL2F5 →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- SatisfiesPhiP 2 PSL2F5
    intro H _
    have _ : Finite H := Subtype.finite
    have _ : Finite (H →* ZMod 2) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    exact Subtype.finite
  · -- Continuous ρbar
    exact continuous_def.mpr fun _ _ => trivial
  · -- IsAbsIrreducible ρbar
    refine ⟨Nat.zero_lt_one, ?_⟩
    intro K _ ι W _
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      rw [eq_top_iff]
      intro w _
      have hex : ∃ v ∈ W, v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hW
        rw [eq_bot_iff]
        intro v hv
        exact hall v hv
      rcases hex with ⟨v, hvW, hv0⟩
      have hv00 : v 0 ≠ 0 := by
        intro h0
        apply hv0
        funext i
        fin_cases i
        exact h0
      have hsmul : (w 0 * (v 0)⁻¹) • v = w := by
        funext i
        fin_cases i
        simp [mul_assoc, inv_mul_cancel₀ hv00]
      rw [← hsmul]
      exact W.smul_mem _ hvW
  · -- HasUniversalDeformationRingZp ρbar
    let ρuniv : Lift (1 : PSL2F5 →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) (zpAlg 2) :=
      { toFun := 1
        lifts := fun _ => map_one _
        continuous_mod := fun _ => continuous_def.mpr fun _ _ => trivial }
    refine ⟨ρuniv, ?_⟩
    intro A
    have htriv : ∀ (ρ : Lift (1 : PSL2F5 →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) A)
        (g : PSL2F5), ρ.toFun g = 1 := by
      intro ρ g
      let _ : CommGroup (Matrix.GeneralLinearGroup (Fin 1) A.carrier) :=
        { mul_comm := gl1_comm }
      exact psl2_hom_to_comm_trivial ρ.toFun g
    constructor
    · intro f₁ f₂ _
      exact Subsingleton.elim f₁ f₂
    · intro d
      refine ⟨Algebra.ofId ℤ_[2] A.carrier, ?_⟩
      induction d using Quot.ind with
      | _ ρ =>
        apply Quot.sound
        refine ⟨1, map_one _, ?_⟩
        intro g
        change ρ.toFun g =
          1 * ((Matrix.GeneralLinearGroup.map (Algebra.ofId ℤ_[2] A.carrier).toRingHom)
            (ρuniv.toFun g)) * 1⁻¹
        rw [htriv ρ g]
        change 1 =
          1 * ((Matrix.GeneralLinearGroup.map (Algebra.ofId ℤ_[2] A.carrier).toRingHom) 1) * 1⁻¹
        rw [map_one, one_mul, inv_one, mul_one]
  · -- H1Vanishes ρbar
    intro f _ hcoc
    let _ : CommGroup (Multiplicative (Matrix (Fin 1) (Fin 1) (ZMod 2))) := inferInstance
    let φ : PSL2F5 →* Multiplicative (Matrix (Fin 1) (Fin 1) (ZMod 2)) :=
      { toFun := fun g => Multiplicative.ofAdd (f g)
        map_one' := by
          have h11 := hcoc 1 1
          rw [mul_one, adAction_one] at h11
          have hf1 : f 1 = 0 := by
            have := congrArg (fun X => X - f 1) h11
            simpa using this.symm
          simp [hf1]
        map_mul' := fun g₁ g₂ => by
          have h := hcoc g₁ g₂
          rw [adAction_one] at h
          change Multiplicative.ofAdd (f (g₁ * g₂)) =
            Multiplicative.ofAdd (f g₁) * Multiplicative.ofAdd (f g₂)
          rw [← ofAdd_add, h] }
    refine ⟨0, ?_⟩
    intro g
    have hfg : Multiplicative.ofAdd (f g) = 1 := psl2_hom_to_comm_trivial φ g
    have hfg0 : f g = 0 := Multiplicative.ofAdd.injective hfg
    simp [adAction, hfg0]
  · -- H2Nonzero ρbar
    let s : PSL2F5 → SL2F5 := Quotient.out
    have hs : ∀ g : PSL2F5, (QuotientGroup.mk (s g) : PSL2F5) = g := fun g => Quotient.out_eq g
    have hmul : ∀ g₁ g₂ : PSL2F5, ∃ a : ZMod 2, s g₁ * s g₂ = signMap a * s (g₁ * g₂) := by
      intro g₁ g₂
      apply eq_signMap_mul_of_mk_eq
      change (QuotientGroup.mk (s g₁) : PSL2F5) * QuotientGroup.mk (s g₂) =
        QuotientGroup.mk (s (g₁ * g₂))
      rw [hs, hs, hs]
    let c0 : PSL2F5 × PSL2F5 → ZMod 2 := fun p => (hmul p.1 p.2).choose
    have hc0 : ∀ g₁ g₂ : PSL2F5, s g₁ * s g₂ = signMap (c0 (g₁, g₂)) * s (g₁ * g₂) :=
      fun g₁ g₂ => (hmul g₁ g₂).choose_spec
    let c : PSL2F5 × PSL2F5 → Matrix (Fin 1) (Fin 1) (ZMod 2) :=
      fun p => Matrix.of (fun _ _ => c0 p)
    refine ⟨c, continuous_def.mpr fun _ _ => isOpen_discrete _, ?_, ?_⟩
    · -- 2-cocycle condition
      intro g₁ g₂ g₃
      have hL : (s g₁ * s g₂) * s g₃ =
          signMap (c0 (g₁, g₂) + c0 (g₁ * g₂, g₃)) * s (g₁ * g₂ * g₃) := by
        rw [hc0 g₁ g₂, mul_assoc, hc0 (g₁ * g₂) g₃, ← mul_assoc, ← signMap_add]
      have hR : s g₁ * (s g₂ * s g₃) =
          signMap (c0 (g₂, g₃) + c0 (g₁, g₂ * g₃)) * s (g₁ * g₂ * g₃) := by
        rw [hc0 g₂ g₃, ← mul_assoc, ← signMap_mul_comm, mul_assoc, hc0 g₁ (g₂ * g₃),
          ← mul_assoc, ← signMap_add, mul_assoc]
      have heq : signMap (c0 (g₁, g₂) + c0 (g₁ * g₂, g₃)) =
          signMap (c0 (g₂, g₃) + c0 (g₁, g₂ * g₃)) := by
        apply mul_right_cancel (b := s (g₁ * g₂ * g₃))
        rw [← hL, ← hR, mul_assoc]
      have hsum : c0 (g₁, g₂) + c0 (g₁ * g₂, g₃) = c0 (g₂, g₃) + c0 (g₁, g₂ * g₃) :=
        signMap_inj heq
      ext i j
      fin_cases i; fin_cases j
      rw [adAction_one]
      simp only [c, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply]
      linear_combination -hsum
    · -- Not a 2-coboundary
      rintro ⟨b, _, hb⟩
      let b0 : PSL2F5 → ZMod 2 := fun g => b g 0 0
      have hb0 : ∀ g₁ g₂ : PSL2F5, c0 (g₁, g₂) = b0 g₂ - b0 (g₁ * g₂) + b0 g₁ := by
        intro g₁ g₂
        have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod 2) => M 0 0) (hb g₁ g₂)
        simpa [adAction, c, b0] using h
      let s' : PSL2F5 → SL2F5 := fun g => signMap (b0 g) * s g
      have hs'_mul : ∀ g₁ g₂ : PSL2F5, s' g₁ * s' g₂ = s' (g₁ * g₂) := by
        intro g₁ g₂
        dsimp only [s']
        calc
          signMap (b0 g₁) * s g₁ * (signMap (b0 g₂) * s g₂)
              = signMap (b0 g₁) * (s g₁ * signMap (b0 g₂)) * s g₂ := by group
          _ = signMap (b0 g₁) * (signMap (b0 g₂) * s g₁) * s g₂ := by
              rw [← signMap_mul_comm (b0 g₂) (s g₁)]
          _ = (signMap (b0 g₁) * signMap (b0 g₂)) * (s g₁ * s g₂) := by group
          _ = signMap (b0 g₁ + b0 g₂) * (signMap (c0 (g₁, g₂)) * s (g₁ * g₂)) := by
              rw [← signMap_add, hc0]
          _ = signMap (b0 g₁ + b0 g₂ + c0 (g₁, g₂)) * s (g₁ * g₂) := by
              rw [← mul_assoc, ← signMap_add]
          _ = signMap (b0 (g₁ * g₂)) * s (g₁ * g₂) := by
              congr 2
              rw [hb0 g₁ g₂]
              calc
                b0 g₁ + b0 g₂ + (b0 g₂ - b0 (g₁ * g₂) + b0 g₁)
                    = (b0 g₁ + b0 g₁) + (b0 g₂ + b0 g₂) - b0 (g₁ * g₂) := by ring
                _ = -b0 (g₁ * g₂) := by rw [zmod2_add_self, zmod2_add_self]; ring
                _ = b0 (g₁ * g₂) := zmod2_neg _
      have hs'_one : s' 1 = 1 := by
        have h1 := hs'_mul 1 1
        rw [mul_one] at h1
        exact mul_left_cancel (a := s' 1) (by rw [h1, mul_one])
      have hs'_mk : ∀ g : PSL2F5, (QuotientGroup.mk (s' g) : PSL2F5) = g := by
        intro g
        dsimp only [s']
        change (QuotientGroup.mk (signMap (b0 g)) : PSL2F5) * QuotientGroup.mk (s g) = g
        rw [(QuotientGroup.eq_one_iff _).mpr (signMap_mem_center (b0 g)), one_mul, hs]
      let g₀ : PSL2F5 := QuotientGroup.mk diag2
      have hg₀_sq : g₀ * g₀ = 1 := by
        change (QuotientGroup.mk (diag2 * diag2) : PSL2F5) = 1
        rw [diag2_sq]
        exact (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
      have hs'_sq_one : s' g₀ * s' g₀ = 1 := by
        rw [hs'_mul, hg₀_sq, hs'_one]
      have hlift : ∃ a : ZMod 2, s' g₀ = signMap a * diag2 :=
        eq_signMap_mul_of_mk_eq (hs'_mk g₀)
      rcases hlift with ⟨a, ha⟩
      have hs'_sq_neg : s' g₀ * s' g₀ = negOne := by
        rw [ha]
        calc
          signMap a * diag2 * (signMap a * diag2)
              = signMap a * (diag2 * signMap a) * diag2 := by group
          _ = signMap a * (signMap a * diag2) * diag2 := by rw [← signMap_mul_comm a diag2]
          _ = (signMap a * signMap a) * (diag2 * diag2) := by group
          _ = signMap (a + a) * negOne := by rw [← signMap_add, diag2_sq]
          _ = negOne := by
              rw [zmod2_add_self]
              simp [signMap]
      exact negOne_ne_one (hs'_sq_neg.symm.trans hs'_sq_one)

end OMA.P_mo_466315

theorem OMA.solution : type_of% @OMA.S_mo_466315.main := OMA.P_mo_466315.main_proof
