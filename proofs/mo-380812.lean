import OMAStatements.S_mo_380812

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject

namespace OMA.S_mo_380812

namespace AdditiveInvariant

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {G : Type*} [AddCommGroup G] (χ : AdditiveInvariant C G)

lemma map_zero : χ.val (0 : C) = 0 := by
  have hT := Pretriangulated.contractible_distinguished (0 : C)
  have h := χ.map_distTriang hT
  simpa using h

lemma map_iso {X Y : C} (e : X ≅ Y) : χ.val X = χ.val Y := by
  have hT : Triangle.mk e.hom (0 : Y ⟶ 0) (0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧) ∈ distTriang C := by
    refine Pretriangulated.isomorphic_distinguished _ (Pretriangulated.contractible_distinguished X) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl X) e.symm (Iso.refl 0) ?_ ?_ ?_
    · change e.hom ≫ e.inv = 𝟙 X ≫ 𝟙 X
      rw [e.hom_inv_id, Category.id_comp]
    · change (0 : Y ⟶ 0) ≫ 𝟙 (0 : C) = e.inv ≫ (0 : X ⟶ 0)
      simp only [comp_zero, zero_comp]
    · change (0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 X) =
        𝟙 (0 : C) ≫ (0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧)
      simp only [comp_zero, zero_comp]
  have h := χ.map_distTriang hT
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃, χ.map_zero, add_zero] at h
  exact h.symm

lemma map_isZero {X : C} (hX : IsZero X) : χ.val X = 0 := by
  rw [χ.map_iso hX.isoZero, χ.map_zero]

lemma map_shift_neg_one (X : C) : χ.val (X⟦(-1 : ℤ)⟧) = -χ.val X := by
  have e : (X⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ X :=
    (shiftFunctorAdd' C (-1 : ℤ) (1 : ℤ) 0 (by omega)).symm.app X ≪≫ (shiftFunctorZero C ℤ).app X
  have h1 : χ.val ((X⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) = χ.val X := χ.map_iso e
  rw [χ.map_shift_one] at h1
  exact neg_eq_iff_eq_neg.mp h1

lemma map_eq_zero_of_shift_eq_zero (X : C) (n : ℤ) (h : χ.val (X⟦n⟧) = 0) : χ.val X = 0 := by
  induction n using Int.induction_on generalizing X with
  | zero =>
    exact (χ.map_iso ((shiftFunctorZero C ℤ).app X)).symm.trans h
  | succ k ih =>
    have e : (X⟦(k : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ X⟦(k : ℤ) + 1⟧ :=
      (shiftFunctorAdd C (k : ℤ) 1).symm.app X
    have h1 : χ.val ((X⟦(k : ℤ)⟧)⟦(1 : ℤ)⟧) = 0 := by
      rw [χ.map_iso e, h]
    rw [χ.map_shift_one, neg_eq_zero] at h1
    exact ih X h1
  | pred k ih =>
    have e : (X⟦-(k : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ X⟦-(k : ℤ) - 1⟧ :=
      (shiftFunctorAdd' C (-(k : ℤ)) (-1 : ℤ) (-(k : ℤ) - 1) (by omega)).symm.app X
    have h1 : χ.val ((X⟦-(k : ℤ)⟧)⟦(-1 : ℤ)⟧) = 0 := by
      rw [χ.map_iso e, h]
    rw [χ.map_shift_neg_one, neg_eq_zero] at h1
    exact ih X h1

end AdditiveInvariant

section Part1K0Generation

/-- Part 1: For any bounded t-structure `t` on a triangulated category `C`, every additive
invariant vanishing on the heart `t.heart` vanishes identically on `C`. -/
lemma heart_generates_additiveInvariant
    {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] (t : TStructure C) (hbdd : ∀ X : C, t.bounded X)
    {G : Type*} [AddCommGroup G] (χ : AdditiveInvariant C G)
    (hheart : ∀ A : C, t.heart A → χ.val A = 0) :
    ∀ X : C, χ.val X = 0 := by
  have hind : ∀ (k : ℕ) (X : C) (a b : ℤ),
      t.IsGE X a → t.IsLE X b → b - a < (k : ℤ) → χ.val X = 0 := by
    intro k
    induction k with
    | zero =>
      intro X a b hge hle hlt
      exact χ.map_isZero (t.isZero X b a (by omega))
    | succ k ih =>
      intro X a b hge hle hlt
      by_cases hba : b < a
      · exact χ.map_isZero (t.isZero X b a hba)
      · obtain ⟨U, V, hUle_prop, hVge_prop, f, g, h, hT⟩ := t.exists_triangle X a (a + 1) rfl
        have : t.IsLE U a := ⟨hUle_prop⟩
        have : t.IsGE V (a + 1) := ⟨hVge_prop⟩
        have hTinv := Pretriangulated.inv_rot_of_distTriang _ hT
        have : t.IsGE (V⟦(-1 : ℤ)⟧) (a + 2) :=
          t.isGE_shift V (a + 1) (-1) (a + 2) (by omega)
        have hVshift_ge : t.IsGE (V⟦(-1 : ℤ)⟧) a :=
          t.isGE_of_ge (V⟦(-1 : ℤ)⟧) a (a + 2) (by omega)
        have : t.IsGE U a := t.isGE₂ _ hTinv a hVshift_ge hge
        have hUheart : t.heart (U⟦a⟧) := by
          have : t.IsLE (U⟦a⟧) 0 := t.isLE_shift U a a 0 (by omega)
          have : t.IsGE (U⟦a⟧) 0 := t.isGE_shift U a a 0 (by omega)
          exact ⟨t.le_of_isLE (U⟦a⟧) 0, t.ge_of_isGE (U⟦a⟧) 0⟩
        have hUzero : χ.val U = 0 :=
          χ.map_eq_zero_of_shift_eq_zero U a (hheart (U⟦a⟧) hUheart)
        have hTrot := Pretriangulated.rot_of_distTriang _ hT
        have : t.IsLE (U⟦(1 : ℤ)⟧) (a - 1) :=
          t.isLE_shift U a 1 (a - 1) (by omega)
        have hUshift_le : t.IsLE (U⟦(1 : ℤ)⟧) b :=
          t.isLE_of_le (U⟦(1 : ℤ)⟧) (a - 1) b (by omega)
        have hVle : t.IsLE V b := t.isLE₂ _ hTrot b hle hUshift_le
        have hVzero : χ.val V = 0 := ih V (a + 1) b ‹t.IsGE V (a + 1)› hVle (by omega)
        have hadd := χ.map_distTriang hT
        simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at hadd
        rw [hadd, hUzero, hVzero, add_zero]
  intro X
  obtain ⟨⟨a, hge⟩, ⟨b, hle⟩⟩ := hbdd X
  exact hind (Int.toNat (b - a + 1)) X a b hge hle (by omega)

end Part1K0Generation

section Part2Obstruction

/-- Part 2: No bounded t-structure on a triangulated category `C` carrying rank and degree
invariants realizing `(1, 0)` and `(1, 1)` can have its heart contained in `FixedSlope rk deg p q`. -/
lemma no_bounded_tStructure_heart_fixedSlope
    {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] (rk deg : AdditiveInvariant C ℤ)
    (hOL : ∃ O L : C, rk.val O = 1 ∧ deg.val O = 0 ∧ rk.val L = 1 ∧ deg.val L = 1)
    (p q : ℤ) (hq : 0 < q) (S : ObjectProperty C) (hS : S ≤ FixedSlope rk deg p q) :
    ¬ ∃ t : TStructure C, (∀ X : C, t.bounded X) ∧ t.heart = S := by
  rintro ⟨t, hbdd, hheart⟩
  let χ : AdditiveInvariant C ℤ :=
    { val := fun X => q * deg.val X - p * rk.val X
      map_distTriang := fun {T} hT => by
        rw [deg.map_distTriang hT, rk.map_distTriang hT, mul_add, mul_add]
        omega
      map_shift_one := fun X => by
        rw [deg.map_shift_one X, rk.map_shift_one X, mul_neg, mul_neg]
        omega }
  have hvanish : ∀ A : C, t.heart A → χ.val A = 0 := by
    intro A hA
    rw [hheart] at hA
    have hfix : q * deg.val A = p * rk.val A := hS A hA
    dsimp [χ]
    omega
  have hall := heart_generates_additiveInvariant t hbdd χ hvanish
  obtain ⟨O, L, hrkO, hdegO, hrkL, hdegL⟩ := hOL
  have hO := hall O
  have hL := hall L
  dsimp [χ] at hO hL
  rw [hrkO, hdegO] at hO
  rw [hrkL, hdegL] at hL
  omega

end Part2Obstruction

section Part3LatticeContrast

/-- Part 3: In `ℤ × ℤ`, `FixedSlopeLattice p q` fails to generate `ℤ × ℤ`, whereas
`TiltedHeartLattice p q` generates all of `ℤ × ℤ`. -/
lemma fixedSlope_vs_tilted_lattice (p q : ℤ) (hq : 0 < q) :
    AddSubgroup.closure (FixedSlopeLattice p q) ≠ ⊤ ∧
    AddSubgroup.closure (TiltedHeartLattice p q) = ⊤ := by
  constructor
  · intro htop
    let φ : ℤ × ℤ →+ ℤ :=
      { toFun := fun v => q * v.2 - p * v.1
        map_zero' := by simp
        map_add' := fun u v => by
          dsimp
          rw [mul_add, mul_add]
          omega }
    have hle : AddSubgroup.closure (FixedSlopeLattice p q) ≤ φ.ker := by
      rw [AddSubgroup.closure_le]
      intro v hv
      change q * v.2 - p * v.1 = 0
      have hfix : q * v.2 = p * v.1 := hv
      omega
    have h10 : (1, 0) ∈ φ.ker := hle (htop.symm ▸ AddSubgroup.mem_top (1, 0))
    have h11 : (1, 1) ∈ φ.ker := hle (htop.symm ▸ AddSubgroup.mem_top (1, 1))
    change q * 0 - p * 1 = 0 at h10
    change q * 1 - p * 1 = 0 at h11
    omega
  · rw [eq_top_iff]
    intro v _
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ AddSubgroup.closure (TiltedHeartLattice p q) :=
      AddSubgroup.subset_closure (Or.inr (Or.inr ⟨rfl, by omega⟩))
    let m : ℤ := max p 0 + 1
    have h1m : ((1 : ℤ), m) ∈ AddSubgroup.closure (TiltedHeartLattice p q) := by
      apply AddSubgroup.subset_closure
      refine Or.inl ⟨by omega, ?_⟩
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      have hpm : p < m := by dsimp [m]; omega
      have hqm : m ≤ q * m := le_mul_of_one_le_left (by omega) (by omega)
      dsimp
      omega
    have h0m : ((0 : ℤ), m) ∈ AddSubgroup.closure (TiltedHeartLattice p q) := by
      have hsmul := AddSubgroup.zsmul_mem _ h01 m
      simpa using hsmul
    have h10 : ((1 : ℤ), (0 : ℤ)) ∈ AddSubgroup.closure (TiltedHeartLattice p q) := by
      have hsub := AddSubgroup.sub_mem _ h1m h0m
      simpa using hsub
    have hv : v = v.1 • ((1 : ℤ), (0 : ℤ)) + v.2 • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    rw [hv]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h10 v.1) (AddSubgroup.zsmul_mem _ h01 v.2)

end Part3LatticeContrast

end OMA.S_mo_380812

theorem OMA.solution : type_of% @OMA.S_mo_380812.main :=
  ⟨fun t hbdd => fun {_} _ χ hheart =>
     OMA.S_mo_380812.heart_generates_additiveInvariant t hbdd χ hheart,
   fun rk deg hOL p q hq S hS =>
     OMA.S_mo_380812.no_bounded_tStructure_heart_fixedSlope rk deg hOL p q hq S hS,
   fun p q hq => OMA.S_mo_380812.fixedSlope_vs_tilted_lattice p q hq⟩
