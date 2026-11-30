import OMAStatements.S_mo_338133
import Mathlib

namespace OMA.P_mo_338133

open CategoryTheory Matrix

universe u

/-! The Kronecker algebra as the matrices [[a,0,0],[b,d,0],[c,0,d]]. -/

def kron (K : Type u) [Field K] : Subalgebra K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 2 1 = 0 ∧ X 1 1 = X 2 2}
  mul_mem' := by
    rintro X Y ⟨h1, h2, h3, h4, h5⟩ ⟨g1, g2, g3, g4, g5⟩
    simp only [Set.mem_setOf_eq, Matrix.mul_apply, Fin.sum_univ_three]
    simp [h1, h2, h3, h4, h5, g1, g2, g3, g4, g5]
  add_mem' := by
    rintro X Y ⟨h1, h2, h3, h4, h5⟩ ⟨g1, g2, g3, g4, g5⟩
    simp [h1, h2, h3, h4, h5, g1, g2, g3, g4, g5]
  algebraMap_mem' := by
    intro r
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

abbrev A (K : Type u) [Field K] := ↥(kron K)

variable {K : Type u} [Field K]

def ea (X : A K) : K := X.val 0 0
def eb (X : A K) : K := X.val 1 0
def ec (X : A K) : K := X.val 2 0
def ed (X : A K) : K := X.val 1 1

lemma facts (X : A K) : X.val 0 1 = 0 ∧ X.val 0 2 = 0 ∧ X.val 1 2 = 0 ∧ X.val 2 1 = 0 ∧
    X.val 1 1 = X.val 2 2 := X.prop

lemma ea_mul (X Y : A K) : ea (X * Y) = ea X * ea Y := by
  obtain ⟨h1, h2, -, -, -⟩ := facts X
  simp [ea, Matrix.mul_apply, Fin.sum_univ_three, h1, h2]

lemma eb_mul (X Y : A K) : eb (X * Y) = eb X * ea Y + ed X * eb Y := by
  obtain ⟨-, -, h3, -, -⟩ := facts X
  simp [ea, eb, ed, Matrix.mul_apply, Fin.sum_univ_three, h3]

lemma ec_mul (X Y : A K) : ec (X * Y) = ec X * ea Y + ed X * ec Y := by
  obtain ⟨-, -, -, h4, h5⟩ := facts X
  simp [ea, ec, ed, Matrix.mul_apply, Fin.sum_univ_three, h4, h5]

lemma ed_mul (X Y : A K) : ed (X * Y) = ed X * ed Y := by
  obtain ⟨-, -, h3, -, -⟩ := facts X
  obtain ⟨g1, -, -, -, -⟩ := facts Y
  simp [ed, Matrix.mul_apply, Fin.sum_univ_three, h3, g1]

@[simp] lemma ea_one : ea (1 : A K) = 1 := by simp [ea]
@[simp] lemma eb_one : eb (1 : A K) = 0 := by simp [eb, Matrix.one_apply]
@[simp] lemma ec_one : ec (1 : A K) = 0 := by simp [ec, Matrix.one_apply]
@[simp] lemma ed_one : ed (1 : A K) = 1 := by simp [ed]
@[simp] lemma ea_zero : ea (0 : A K) = 0 := by simp [ea]
@[simp] lemma eb_zero : eb (0 : A K) = 0 := by simp [eb]
@[simp] lemma ec_zero : ec (0 : A K) = 0 := by simp [ec]
@[simp] lemma ed_zero : ed (0 : A K) = 0 := by simp [ed]
@[simp] lemma ea_add (X Y : A K) : ea (X + Y) = ea X + ea Y := by simp [ea]
@[simp] lemma eb_add (X Y : A K) : eb (X + Y) = eb X + eb Y := by simp [eb]
@[simp] lemma ec_add (X Y : A K) : ec (X + Y) = ec X + ec Y := by simp [ec]
@[simp] lemma ed_add (X Y : A K) : ed (X + Y) = ed X + ed Y := by simp [ed]
@[simp] lemma ea_smul (c : K) (X : A K) : ea (c • X) = c * ea X := by simp [ea]
@[simp] lemma eb_smul (c : K) (X : A K) : eb (c • X) = c * eb X := by simp [eb]
@[simp] lemma ec_smul (c : K) (X : A K) : ec (c • X) = c * ec X := by simp [ec]
@[simp] lemma ed_smul (c : K) (X : A K) : ed (c • X) = c * ed X := by simp [ed]

/-- An element of the algebra from its four coordinates. -/
def elt (a b c d : K) : A K :=
  ⟨!![a, 0, 0; b, d, 0; c, 0, d], by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩

@[simp] lemma ea_elt (a b c d : K) : ea (elt a b c d) = a := by simp [ea, elt]
@[simp] lemma eb_elt (a b c d : K) : eb (elt a b c d) = b := by simp [eb, elt]
@[simp] lemma ec_elt (a b c d : K) : ec (elt a b c d) = c := by simp [ec, elt]
@[simp] lemma ed_elt (a b c d : K) : ed (elt a b c d) = d := by simp [ed, elt]

def m1 (X : A K) : Matrix (Fin 1) (Fin 1) K := !![ed X]
def m2 (X : A K) : Matrix (Fin 2) (Fin 2) K := !![ea X, 0; eb X, ed X]
def m3 (X : A K) : Matrix (Fin 3) (Fin 3) K := !![ea X, 0, 0; eb X, ed X, 0; ec X, 0, ed X]
def m4 (X : A K) : Matrix (Fin 4) (Fin 4) K :=
  !![ea X, 0, 0, 0; 0, ea X, 0, 0; eb X, ec X, ed X, 0; 0, eb X, 0, ed X]

lemma val_eq (X : A K) : X.val = m3 X := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := facts X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [m3, ea, eb, ec, ed, h1, h2, h3, h4, h5]

/-- A ring hom into endomorphisms from a multiplicative matrix assignment. -/
def repHom {k : ℕ} (m : A K → Matrix (Fin k) (Fin k) K) (h1 : m 1 = 1)
    (hm : ∀ X Y, m (X * Y) = m X * m Y) (h0 : m 0 = 0)
    (ha : ∀ X Y, m (X + Y) = m X + m Y) : A K →+* Module.End K (Fin k → K) where
  toFun X := Matrix.mulVecLin (m X)
  map_one' := by rw [h1]; exact Matrix.mulVecLin_one
  map_mul' X Y := by rw [hm, Matrix.mulVecLin_mul]; rfl
  map_zero' := by rw [h0]; ext; simp
  map_add' X Y := by rw [ha]; ext; simp [Matrix.add_mulVec]

lemma m1_one : m1 (1 : A K) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [m1]
lemma m1_mul (X Y : A K) : m1 (X * Y) = m1 X * m1 Y := by
  ext i j; fin_cases i; fin_cases j; simp [m1, ed_mul]
lemma m1_zero : m1 (0 : A K) = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [m1]
lemma m1_add (X Y : A K) : m1 (X + Y) = m1 X + m1 Y := by
  ext i j; fin_cases i; fin_cases j; simp [m1]

lemma m2_one : m2 (1 : A K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2]
lemma m2_mul (X Y : A K) : m2 (X * Y) = m2 X * m2 Y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [m2, ea_mul, eb_mul, ed_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
lemma m2_zero : m2 (0 : A K) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2]
lemma m2_add (X Y : A K) : m2 (X + Y) = m2 X + m2 Y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2]

lemma m3_one : m3 (1 : A K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m3]
lemma m3_mul (X Y : A K) : m3 (X * Y) = m3 X * m3 Y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [m3, ea_mul, eb_mul, ec_mul, ed_mul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
lemma m3_zero : m3 (0 : A K) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m3]
lemma m3_add (X Y : A K) : m3 (X + Y) = m3 X + m3 Y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m3]

lemma m4_one : m4 (1 : A K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m4]
lemma m4_mul (X Y : A K) : m4 (X * Y) = m4 X * m4 Y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [m4, ea_mul, eb_mul, ec_mul, ed_mul, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
lemma m4_zero : m4 (0 : A K) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m4]
lemma m4_add (X Y : A K) : m4 (X + Y) = m4 X + m4 Y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m4]

instance mod1 : Module (A K) (Fin 1 → K) :=
  Module.compHom _ (repHom m1 m1_one m1_mul m1_zero m1_add)
instance mod2 : Module (A K) (Fin 2 → K) :=
  Module.compHom _ (repHom m2 m2_one m2_mul m2_zero m2_add)
instance mod4 : Module (A K) (Fin 4 → K) :=
  Module.compHom _ (repHom m4 m4_one m4_mul m4_zero m4_add)

lemma smul1 (X : A K) (v : Fin 1 → K) : X • v = m1 X *ᵥ v := rfl
lemma smul2 (X : A K) (v : Fin 2 → K) : X • v = m2 X *ᵥ v := rfl
lemma smul3 (X : A K) (v : Fin 3 → K) : X • v = m3 X *ᵥ v := by
  rw [← val_eq]; rfl
lemma smul4 (X : A K) (v : Fin 4 → K) : X • v = m4 X *ᵥ v := rfl

instance tower2 : IsScalarTower K (A K) (Fin 2 → K) := by
  refine ⟨fun c X v => ?_⟩
  rw [smul2, smul2]
  have : m2 (c • X) = c • m2 X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m2]
  rw [this, Matrix.smul_mulVec]

/-! A-linear maps. -/

def i13 : (Fin 1 → K) →ₗ[A K] (Fin 3 → K) where
  toFun v := ![0, 0, v 0]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' X v := by
    funext i
    fin_cases i <;> simp [smul1, smul3, m1, m3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def p32 : (Fin 3 → K) →ₗ[A K] (Fin 2 → K) where
  toFun v := ![v 0, v 1]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' X v := by
    funext i
    fin_cases i <;> simp [smul2, smul3, m2, m3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def i24 : (Fin 2 → K) →ₗ[A K] (Fin 4 → K) where
  toFun v := ![v 0, 0, v 1, 0]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' X v := by
    funext i
    fin_cases i <;> simp [smul2, smul4, m2, m4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def p42 : (Fin 4 → K) →ₗ[A K] (Fin 2 → K) where
  toFun v := ![v 1, v 3]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' X v := by
    funext i
    fin_cases i <;> simp [smul2, smul4, m2, m4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def s3 : (Fin 3 → K) →ₗ[A K] A K where
  toFun v := ⟨!![v 0, 0, 0; v 1, 0, 0; v 2, 0, 0], by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
  map_add' v w := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' X v := by
    apply Subtype.ext
    change !![(X • v) 0, 0, 0; (X • v) 1, 0, 0; (X • v) 2, 0, 0] =
      X.val * !![v 0, 0, 0; v 1, 0, 0; v 2, 0, 0]
    rw [smul3, val_eq X]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [m3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.mul_apply]

def r3 : A K →ₗ[A K] (Fin 3 → K) where
  toFun X := ![ea X, eb X, ec X]
  map_add' X Y := by funext i; fin_cases i <;> simp
  map_smul' X Y := by
    funext i
    fin_cases i <;>
      simp [smul3, m3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ea_mul, eb_mul, ec_mul]

def s1 : (Fin 1 → K) →ₗ[A K] A K where
  toFun v := ⟨!![0, 0, 0; 0, v 0, 0; 0, 0, v 0], by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩
  map_add' v w := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' X v := by
    apply Subtype.ext
    change !![0, 0, 0; 0, (X • v) 0, 0; 0, 0, (X • v) 0] =
      X.val * !![0, 0, 0; 0, v 0, 0; 0, 0, v 0]
    rw [smul1, val_eq X]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [m1, m3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.mul_apply]

def r1 : A K →ₗ[A K] (Fin 1 → K) where
  toFun X := ![ed X]
  map_add' X Y := by funext i; fin_cases i; simp
  map_smul' X Y := by
    funext i
    fin_cases i
    simp [smul1, m1, Matrix.mulVec, dotProduct, ed_mul]

lemma proj1 : Module.Projective (A K) (Fin 1 → K) :=
  Module.Projective.of_split s1 r1 (by
    apply LinearMap.ext; intro v; funext i; fin_cases i; simp [s1, r1, ed])

lemma proj3 : Module.Projective (A K) (Fin 3 → K) :=
  Module.Projective.of_split s3 r3 (by
    apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [s3, r3, ea, eb, ec])

/-- The A-equivalence of the algebra with K^4 over K. -/
def coordEquiv : A K ≃ₗ[K] (Fin 4 → K) where
  toFun X := ![ea X, eb X, ec X, ed X]
  invFun v := elt (v 0) (v 1) (v 2) (v 3)
  map_add' X Y := by funext i; fin_cases i <;> simp
  map_smul' c X := by funext i; fin_cases i <;> simp
  left_inv X := by
    apply Subtype.ext
    conv_rhs => rw [val_eq X]
    ext i j; fin_cases i <;> fin_cases j <;> simp [elt, m3]
  right_inv v := by funext i; fin_cases i <;> simp

lemma uniserial (U V : Submodule (A K) (Fin 2 → K)) : U ≤ V ∨ V ≤ U := by
  have big : ∀ W : Submodule (A K) (Fin 2 → K), (∃ v ∈ W, v 0 ≠ 0) → W = ⊤ := by
    rintro W ⟨v, hv, h0⟩
    have ha : (elt 0 1 0 0 : A K) • v ∈ W := W.smul_mem _ hv
    have hb : (elt 1 0 0 0 : A K) • v ∈ W := W.smul_mem _ hv
    rw [eq_top_iff]
    intro w _
    have : w = (w 0 / v 0) • ((elt 1 0 0 0 : A K) • v) + (w 1 / v 0) • ((elt 0 1 0 0 : A K) • v) := by
      funext i
      fin_cases i <;> simp [smul2, m2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> field_simp
    rw [this]
    exact W.add_mem (W.smul_of_tower_mem _ hb) (W.smul_of_tower_mem _ ha)
  by_cases hU : ∃ v ∈ U, v 0 ≠ 0
  · right; rw [big U hU]; exact le_top
  by_cases hV : ∃ v ∈ V, v 0 ≠ 0
  · left; rw [big V hV]; exact le_top
  push_neg at hU hV
  by_cases hU0 : ∃ v ∈ U, v ≠ 0
  · right
    obtain ⟨v, hv, hne⟩ := hU0
    have hv0 := hU v hv
    have hv1 : v 1 ≠ 0 := by
      intro h; apply hne; funext i; fin_cases i <;> simp [hv0, h]
    intro w hw
    have hw0 := hV w hw
    have : w = (w 1 / v 1) • v := by
      funext i; fin_cases i <;> simp [hv0, hw0] <;> field_simp
    rw [this]
    exact U.smul_of_tower_mem _ hv
  · left
    push_neg at hU0
    intro v hv
    rw [hU0 v hv]
    exact V.zero_mem

lemma nonsplit : ¬ ∃ s : (Fin 2 → K) →ₗ[A K] (Fin 4 → K), p42.comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  have h1 : (s ![1, 0]) 1 = 1 := by
    have := congrArg (fun f => f ![1, 0] 0) hs
    simpa [p42] using this
  have h2 : (elt 0 0 1 0 : A K) • (![1, 0] : Fin 2 → K) = 0 := by
    funext i; fin_cases i <;> simp [smul2, m2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have h3 := s.map_smul (elt 0 0 1 0 : A K) ![1, 0]
  rw [h2, map_zero] at h3
  have h4 := congrArg (fun v => v 2) h3
  simp [smul4, m4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h1] at h4

end OMA.P_mo_338133

open CategoryTheory OMA.P_mo_338133 OMA.S_mo_338133 in
theorem OMA.solution : type_of% @OMA.S_mo_338133.main := by
  intro K _
  refine ⟨A K, inferInstance, inferInstance, ModuleCat.of (A K) (Fin 2 → K), inferInstance,
    tower2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact LinearEquiv.finiteDimensional coordEquiv.symm
  · rw [LinearEquiv.finrank_eq coordEquiv]; simp
  · simp
  · exact uniserial
  · refine ⟨ModuleCat.of (A K) (Fin 4 → K), i24, p42, ?_, ?_, ?_, nonsplit⟩
    · intro v w h
      funext i
      fin_cases i
      · simpa [i24] using congrArg (fun x => x 0) h
      · simpa [i24] using congrArg (fun x => x 2) h
    · intro v
      exact ⟨![0, v 0, 0, v 1], by funext i; fin_cases i <;> simp [p42]⟩
    · ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨w, rfl⟩
        funext i; fin_cases i <;> simp [i24, p42]
      · intro h
        have h0 := congrArg (fun x => x 0) h
        have h1 := congrArg (fun x => x 1) h
        simp [p42] at h0 h1
        refine ⟨![v 0, v 2], ?_⟩
        funext i; fin_cases i <;> simp [i24, h0, h1]
  · have hP1 : Projective (ModuleCat.of (A K) (Fin 1 → K)) :=
      (IsProjective.iff_projective _).mp proj1
    have hP3 : Projective (ModuleCat.of (A K) (Fin 3 → K)) :=
      (IsProjective.iff_projective _).mp proj3
    let S := ModuleCat.shortComplexOfCompEqZero (i13 (K := K)) p32 (by
      apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [i13, p32])
    have hS : S.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro v
        constructor
        · intro h
          have h0 := congrArg (fun x => x 0) h
          have h1 := congrArg (fun x => x 1) h
          simp [S, p32] at h0 h1
          exact ⟨![v 2], by funext i; fin_cases i <;> simp [S, i13, h0, h1] <;> rfl⟩
        · rintro ⟨w, rfl⟩
          funext i; fin_cases i <;> simp [S, i13, p32] <;> rfl
      · intro v w h
        have := congrArg (fun x => x 2) h
        funext i; fin_cases i; simpa [S, i13] using this
      · intro v
        exact ⟨![v 0, v 1, 0], by funext i; fin_cases i <;> simp [S, p32]⟩
    have h1 : HasProjectiveDimensionLT S.X₁ 1 := by
      change HasProjectiveDimensionLT (ModuleCat.of (A K) (Fin 1 → K)) 1
      infer_instance
    have h2 : HasProjectiveDimensionLT S.X₂ 2 := by
      change HasProjectiveDimensionLT (ModuleCat.of (A K) (Fin 3 → K)) 2
      exact hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
    have hle : HasProjectiveDimensionLT S.X₃ 2 := hS.hasProjectiveDimensionLT_X₃ 1 h1 h2
    have hle' : projectiveDimension (ModuleCat.of (A K) (Fin 2 → K)) ≤ (1 : ℕ) :=
      (projectiveDimension_le_iff _ 1).2 hle
    have hge : ((1 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of (A K) (Fin 2 → K)) := by
      rw [projectiveDimension_ge_iff]
      intro h
      have hp : Projective (ModuleCat.of (A K) (Fin 2 → K)) := inferInstance
      have hm : Module.Projective (A K) (Fin 2 → K) := (IsProjective.iff_projective _).mpr hp
      obtain ⟨s, hs⟩ := Module.projective_lifting_property (p42 (K := K)) LinearMap.id
        (fun v => ⟨![0, v 0, 0, v 1], by funext i; fin_cases i <;> simp [p42]⟩)
      exact nonsplit ⟨s, hs⟩
    simpa using le_antisymm hle' hge
