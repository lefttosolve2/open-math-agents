import OMAStatements.S_mo_56267
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.TietzeExtension

noncomputable section

open OMA.S_mo_56267

namespace Z_mo_56267

/-! ### 1. Matrix algebra, block direct sums, and entrywise complex conjugation -/

private def matConj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map star

private lemma matConj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    matConj M i j = star (M i j) := rfl

private lemma matConj_invol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matConj (matConj M) = M := by
  ext i j; exact star_star (M i j)

private lemma matConj_zero (n : ℕ) : matConj (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  ext i j; exact star_zero ℂ

private lemma matConj_one (n : ℕ) : matConj (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [matConj, Matrix.one_apply, h]

private lemma matConj_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    matConj (M + N) = matConj M + matConj N := by
  ext i j; exact star_add (M i j) (N i j)

private lemma matConj_smul {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    matConj (c • M) = star c • matConj M := by
  ext i j; change star (c * M i j) = star c * star (M i j)
  rw [star_mul, mul_comm]

private lemma matConj_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    matConj (M * N) = matConj M * matConj N := by
  ext i j; simp [matConj, Matrix.mul_apply]

private lemma matConj_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k : ℕ, matConj (M ^ k) = matConj M ^ k
  | 0 => by simpa [pow_zero] using matConj_one n
  | k + 1 => by rw [pow_succ, matConj_mul, matConj_pow M k, pow_succ]

private lemma matConj_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matConj M.conjTranspose = (matConj M).conjTranspose := by
  ext i j; simp [matConj, Matrix.conjTranspose_apply]

private lemma matConj_continuous (n : ℕ) :
    Continuous (matConj : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :=
  continuous_matrix fun i j => continuous_star.comp ((continuous_apply j).comp (continuous_apply i))

private lemma matConj_blockMat {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (N : Matrix (Fin m) (Fin m) ℂ) :
    matConj (blockMat M N) = blockMat (matConj M) (matConj N) := by
  ext i j
  simp only [matConj, blockMat, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [Matrix.fromBlocks]

private lemma matConj_castMat {n m : ℕ} (h : n = m) (M : Matrix (Fin n) (Fin n) ℂ) :
    matConj (castMat h M) = castMat h (matConj M) := by
  ext i j; rfl

private lemma isProjMat_matConj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : IsProjMat M) :
    IsProjMat (matConj M) :=
  ⟨by rw [← matConj_mul, h.1], by rw [← matConj_conjTranspose, h.2]⟩

private lemma isUnitMat_matConj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnitMat M) :
    IsUnitMat (matConj M) :=
  ⟨by rw [← matConj_conjTranspose, ← matConj_mul, h.1, matConj_one],
   by rw [← matConj_conjTranspose, ← matConj_mul, h.2, matConj_one]⟩

private lemma isUnitMat_one (n : ℕ) : IsUnitMat (1 : Matrix (Fin n) (Fin n) ℂ) :=
  ⟨by simp, by simp⟩

private lemma isUnitMat_conjTranspose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnitMat M) :
    IsUnitMat M.conjTranspose :=
  ⟨by simpa using h.2, by simpa using h.1⟩

private lemma isUnitMat_mul {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnitMat M) (hN : IsUnitMat N) : IsUnitMat (M * N) :=
  ⟨by rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc M N,
        hN.1, Matrix.mul_one, hM.1],
   by rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc N.conjTranspose,
        hM.2, Matrix.mul_one, hN.2]⟩

private lemma blockMat_mul {n m : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ)
    (B₁ B₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockMat A₁ B₁ * blockMat A₂ B₂ = blockMat (A₁ * A₂) (B₁ * B₂) := by
  change (Matrix.fromBlocks A₁ 0 0 B₁).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (Matrix.fromBlocks A₂ 0 0 B₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
    (Matrix.fromBlocks (A₁ * A₂) 0 0 (B₁ * B₂)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

private lemma blockMat_conjTranspose {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    (blockMat A B).conjTranspose = blockMat A.conjTranspose B.conjTranspose := by
  ext i j
  simp only [blockMat, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [Matrix.fromBlocks]

private lemma blockMat_one (n m : ℕ) :
    blockMat (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  simp [blockMat, Matrix.fromBlocks_one]

private lemma isUnitMat_blockMat {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin m) (Fin m) ℂ} (hA : IsUnitMat A) (hB : IsUnitMat B) :
    IsUnitMat (blockMat A B) :=
  ⟨by rw [blockMat_conjTranspose, blockMat_mul, hA.1, hB.1, blockMat_one],
   by rw [blockMat_conjTranspose, blockMat_mul, hA.2, hB.2, blockMat_one]⟩

private lemma isProjMat_half (n : ℕ) :
    IsProjMat (blockMat (1 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ)) :=
  ⟨by rw [blockMat_mul, mul_one, mul_zero],
   by rw [blockMat_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero]⟩

private lemma isProjMat_unitConj {n : ℕ} {V P : Matrix (Fin n) (Fin n) ℂ}
    (hV : IsUnitMat V) (hP : IsProjMat P) :
    IsProjMat (V * P * V.conjTranspose) :=
  ⟨by calc
      (V * P * V.conjTranspose) * (V * P * V.conjTranspose)
          = V * (P * (V.conjTranspose * V) * P) * V.conjTranspose := by simp [Matrix.mul_assoc]
      _ = V * P * V.conjTranspose := by rw [hV.2, Matrix.mul_one, hP.1],
   by simp [Matrix.conjTranspose_mul, hP.2, Matrix.mul_assoc]⟩

private lemma continuous_blockMat {Z : Type*} [TopologicalSpace Z] {n m : ℕ}
    {f : Z → Matrix (Fin n) (Fin n) ℂ} {g : Z → Matrix (Fin m) (Fin m) ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => blockMat (f z) (g z)) := by
  refine continuous_matrix fun i j => ?_
  simp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i with
  | inl i₁ =>
    cases hj : finSumFinEquiv.symm j with
    | inl j₁ =>
      have hc : Continuous (fun a => f a i₁ j₁) :=
        (continuous_apply j₁).comp ((continuous_apply i₁).comp hf)
      simpa [hi, hj, Matrix.fromBlocks] using hc
    | inr j₂ => simpa [hi, hj, Matrix.fromBlocks] using continuous_const
  | inr i₂ =>
    cases hj : finSumFinEquiv.symm j with
    | inl j₁ => simpa [hi, hj, Matrix.fromBlocks] using continuous_const
    | inr j₂ =>
      have hc : Continuous (fun a => g a i₂ j₂) :=
        (continuous_apply j₂).comp ((continuous_apply i₂).comp hg)
      simpa [hi, hj, Matrix.fromBlocks] using hc

private lemma continuous_conjTranspose_map {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    {f : Z → Matrix (Fin n) (Fin n) ℂ} (hf : Continuous f) :
    Continuous (fun z => (f z).conjTranspose) :=
  continuous_matrix fun i j =>
    continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hf))

private lemma matConj_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matConj (NormedSpace.exp M) = NormedSpace.exp (matConj M) := by
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  let φ : Matrix (Fin n) (Fin n) ℂ →+ Matrix (Fin n) (Fin n) ℂ :=
    { toFun := matConj, map_zero' := matConj_zero n, map_add' := matConj_add }
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) M, congrFun (NormedSpace.exp_eq_tsum ℂ) (matConj M)]
  have hsum : Summable (fun k : ℕ => (k.factorial⁻¹ : ℂ) • M ^ k) :=
    NormedSpace.expSeries_summable' M
  have hmap := hsum.hasSum.map φ (matConj_continuous n)
  have hcongr : (φ ∘ fun k : ℕ => (k.factorial⁻¹ : ℂ) • M ^ k) =
      fun k : ℕ => (k.factorial⁻¹ : ℂ) • matConj M ^ k :=
    funext fun k => by
      change matConj ((k.factorial⁻¹ : ℂ) • M ^ k) = (k.factorial⁻¹ : ℂ) • matConj M ^ k
      rw [matConj_smul, matConj_pow, star_inv₀, star_natCast]
  rw [hcongr] at hmap
  exact hmap.tsum_eq.symm

/-! ### 2. Complex conjugation involutions on `K_0` and `K_1` and Whitehead inverses -/

private def projConj {Y : Type} [TopologicalSpace Y] (a : ProjObj Y) : ProjObj Y :=
  ⟨a.1, ⟨matConj ∘ a.2.1, (matConj_continuous a.1).comp a.2.1.continuous⟩,
    fun y => isProjMat_matConj (a.2.2 y)⟩

private lemma projConj_invol {Y : Type} [TopologicalSpace Y] (a : ProjObj Y) :
    projConj (projConj a) = a := by
  rcases a with ⟨n, p, hp⟩
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (ContinuousMap.ext fun y => matConj_invol (p y))))

private def unitConj {Y : Type} [TopologicalSpace Y] (a : UnitObj Y) : UnitObj Y :=
  ⟨a.1, ⟨matConj ∘ a.2.1, (matConj_continuous a.1).comp a.2.1.continuous⟩,
    fun y => isUnitMat_matConj (a.2.2.1 y),
    by change matConj (a.2.1 OnePoint.infty) = 1; rw [a.2.2.2, matConj_one]⟩

private lemma unitConj_invol {Y : Type} [TopologicalSpace Y] (a : UnitObj Y) :
    unitConj (unitConj a) = a := by
  rcases a with ⟨n, u, hu⟩
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (ContinuousMap.ext fun y => matConj_invol (u y))))

private def unitAdj {Y : Type} [TopologicalSpace Y] (a : UnitObj Y) : UnitObj Y :=
  ⟨a.1, ⟨fun y => (a.2.1 y).conjTranspose, continuous_conjTranspose_map a.2.1.continuous⟩,
    fun y => isUnitMat_conjTranspose (a.2.2.1 y),
    by change (a.2.1 OnePoint.infty).conjTranspose = 1; rw [a.2.2.2, Matrix.conjTranspose_one]⟩

private lemma projEquiv_conj {Y : Type} [TopologicalSpace Y] {a b : ProjObj Y}
    (h : ProjEquiv a b) : ProjEquiv (projConj a) (projConj b) := by
  rcases h with ⟨k₁, k₂, heq, F, hF, h0, h1⟩
  refine ⟨k₁, k₂, heq, ⟨matConj ∘ F, (matConj_continuous _).comp F.continuous⟩,
    fun t y => isProjMat_matConj (hF t y), fun y => ?_, fun y => ?_⟩
  · change matConj (F (0, y)) = castMat heq (blockMat (matConj (a.2.1 y)) 0)
    rw [h0 y, matConj_castMat, matConj_blockMat, matConj_zero]
  · change matConj (F (1, y)) = blockMat (matConj (b.2.1 y)) 0
    rw [h1 y, matConj_blockMat, matConj_zero]

private lemma unitEquiv_conj {Y : Type} [TopologicalSpace Y] {a b : UnitObj Y}
    (h : UnitEquiv a b) : UnitEquiv (unitConj a) (unitConj b) := by
  rcases h with ⟨k₁, k₂, heq, F, hF, hinf, h0, h1⟩
  refine ⟨k₁, k₂, heq, ⟨matConj ∘ F, (matConj_continuous _).comp F.continuous⟩,
    fun t y => isUnitMat_matConj (hF t y),
    fun t => by change matConj (F (t, OnePoint.infty)) = 1; rw [hinf t, matConj_one],
    fun y => ?_, fun y => ?_⟩
  · change matConj (F (0, y)) = castMat heq (blockMat (matConj (a.2.1 y)) 1)
    rw [h0 y, matConj_castMat, matConj_blockMat, matConj_one]
  · change matConj (F (1, y)) = blockMat (matConj (b.2.1 y)) 1
    rw [h1 y, matConj_blockMat, matConj_one]

private lemma k0Subgroup_map_conj (Y : Type) [TopologicalSpace Y] :
    k0Subgroup Y ≤ (k0Subgroup Y).comap (FreeAbelianGroup.map (projConj (Y := Y))) := by
  refine (AddSubgroup.closure_le _).mpr fun z hz => ?_
  rcases hz with ⟨a, b, hab, rfl⟩ | ⟨a, b, c, ⟨h, hc⟩, rfl⟩
  · refine AddSubgroup.subset_closure (Set.mem_union_left _
      ⟨projConj a, projConj b, projEquiv_conj hab, ?_⟩)
    simp [map_sub]
  · refine AddSubgroup.subset_closure (Set.mem_union_right _
      ⟨projConj a, projConj b, projConj c, ⟨h, fun y => ?_⟩, ?_⟩)
    · change matConj (c.2.1 y) = castMat h (blockMat (matConj (a.2.1 y)) (matConj (b.2.1 y)))
      rw [hc y, matConj_castMat, matConj_blockMat]
    · simp [map_sub]

private def k0PlusConj (Y : Type) [TopologicalSpace Y] : K0Plus Y →+ K0Plus Y :=
  QuotientAddGroup.map (k0Subgroup Y) (k0Subgroup Y)
    (FreeAbelianGroup.map projConj) (k0Subgroup_map_conj Y)

private lemma k0PlusConj_mk {Y : Type} [TopologicalSpace Y] (a : ProjObj Y) :
    k0PlusConj Y (k0PlusMk a) = k0PlusMk (projConj a) := rfl

private lemma k0Plus_hom_ext {Y : Type} [TopologicalSpace Y] {M : Type*} [AddCommGroup M]
    {f g : K0Plus Y →+ M} (h : ∀ a : ProjObj Y, f (k0PlusMk a) = g (k0PlusMk a)) : f = g := by
  ext a; exact h a

private lemma k0PlusConj_invol {Y : Type} [TopologicalSpace Y] (x : K0Plus Y) :
    k0PlusConj Y (k0PlusConj Y x) = x := by
  have heq : (k0PlusConj Y).comp (k0PlusConj Y) = AddMonoidHom.id (K0Plus Y) :=
    k0Plus_hom_ext fun a => by simp [k0PlusConj_mk, projConj_invol]
  exact DFunLike.congr_fun heq x

private lemma k0PlusConj_mem_aug {Y : Type} [TopologicalSpace Y] {x : K0Plus Y}
    (hx : x ∈ k0AugSubgroup Y) : k0PlusConj Y x ∈ k0AugSubgroup Y := by
  obtain ⟨aug, haug⟩ : ∃ aug : K0Plus Y →+ K0Plus Empty,
      k0AugSubgroup Y = aug.ker ∧
      ∀ a : ProjObj Y, aug (k0PlusMk a) =
        k0PlusMk ⟨a.1, ContinuousMap.const (OnePoint Empty) (a.2.1 OnePoint.infty),
          fun _ => a.2.2 OnePoint.infty⟩ :=
    ⟨QuotientAddGroup.map (k0Subgroup Y) (k0Subgroup Empty) (k0BaseMap Y) _, rfl, fun _ => rfl⟩
  have hcomm : aug.comp (k0PlusConj Y) = (k0PlusConj Empty).comp aug :=
    k0Plus_hom_ext fun a => by
      change aug (k0PlusMk (projConj a)) = k0PlusConj Empty (aug (k0PlusMk a))
      rw [haug.2, haug.2, k0PlusConj_mk]; rfl
  rw [haug.1, AddMonoidHom.mem_ker] at hx ⊢
  rw [show aug (k0PlusConj Y x) = k0PlusConj Empty (aug x) from DFunLike.congr_fun hcomm x,
    hx, map_zero]

private def k0Conj (Y : Type) [TopologicalSpace Y] : K0 Y →+ K0 Y where
  toFun x := ⟨k0PlusConj Y x.1, k0PlusConj_mem_aug x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

private lemma k0Conj_invol {Y : Type} [TopologicalSpace Y] (x : K0 Y) :
    k0Conj Y (k0Conj Y x) = x :=
  Subtype.ext (k0PlusConj_invol x.1)

private lemma k1Subgroup_map_conj (Y : Type) [TopologicalSpace Y] :
    k1Subgroup Y ≤ (k1Subgroup Y).comap (FreeAbelianGroup.map (unitConj (Y := Y))) := by
  refine (AddSubgroup.closure_le _).mpr fun z hz => ?_
  rcases hz with ⟨a, b, hab, rfl⟩ | ⟨a, b, c, ⟨h, hc⟩, rfl⟩
  · refine AddSubgroup.subset_closure (Set.mem_union_left _
      ⟨unitConj a, unitConj b, unitEquiv_conj hab, ?_⟩)
    simp [map_sub]
  · refine AddSubgroup.subset_closure (Set.mem_union_right _
      ⟨unitConj a, unitConj b, unitConj c, ⟨h, fun y => ?_⟩, ?_⟩)
    · change matConj (c.2.1 y) = castMat h (blockMat (matConj (a.2.1 y)) (matConj (b.2.1 y)))
      rw [hc y, matConj_castMat, matConj_blockMat]
    · simp [map_sub]

private def k1Conj (Y : Type) [TopologicalSpace Y] : K1 Y →+ K1 Y :=
  QuotientAddGroup.map (k1Subgroup Y) (k1Subgroup Y)
    (FreeAbelianGroup.map unitConj) (k1Subgroup_map_conj Y)

private lemma k1Conj_mk {Y : Type} [TopologicalSpace Y] (a : UnitObj Y) :
    k1Conj Y (k1Mk a) = k1Mk (unitConj a) := rfl

private lemma k1_hom_ext {Y : Type} [TopologicalSpace Y] {M : Type*} [AddCommGroup M]
    {f g : K1 Y →+ M} (h : ∀ a : UnitObj Y, f (k1Mk a) = g (k1Mk a)) : f = g := by
  ext a; exact h a

private lemma k1Conj_invol {Y : Type} [TopologicalSpace Y] (x : K1 Y) :
    k1Conj Y (k1Conj Y x) = x := by
  have heq : (k1Conj Y).comp (k1Conj Y) = AddMonoidHom.id (K1 Y) :=
    k1_hom_ext fun a => by simp [k1Conj_mk, unitConj_invol]
  exact DFunLike.congr_fun heq x

private lemma k1Mk_eq_of_equiv {Y : Type} [TopologicalSpace Y] {a b : UnitObj Y}
    (h : UnitEquiv a b) : k1Mk a = k1Mk b := by
  have hmem : FreeAbelianGroup.of a - FreeAbelianGroup.of b ∈ k1Subgroup Y :=
    AddSubgroup.subset_closure (Set.mem_union_left _ ⟨a, b, h, rfl⟩)
  have hq : (QuotientAddGroup.mk' (k1Subgroup Y))
      (FreeAbelianGroup.of a - FreeAbelianGroup.of b) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  rw [map_sub] at hq
  exact sub_eq_zero.mp hq

private lemma k1Mk_add {Y : Type} [TopologicalSpace Y] (a b c : UnitObj Y)
    (h : a.1 + b.1 = c.1) (hc : ∀ y, c.2.1 y = castMat h (blockMat (a.2.1 y) (b.2.1 y))) :
    k1Mk c = k1Mk a + k1Mk b := by
  have hmem : FreeAbelianGroup.of c - FreeAbelianGroup.of a - FreeAbelianGroup.of b ∈
      k1Subgroup Y :=
    AddSubgroup.subset_closure (Set.mem_union_right _ ⟨a, b, c, ⟨h, hc⟩, rfl⟩)
  have hq : (QuotientAddGroup.mk' (k1Subgroup Y))
      (FreeAbelianGroup.of c - FreeAbelianGroup.of a - FreeAbelianGroup.of b) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  rw [map_sub, map_sub, sub_sub] at hq
  exact sub_eq_zero.mp hq

private def rotMat (n : ℕ) (θ : ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks
      ((Real.cos θ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((-(Real.sin θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((Real.sin θ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((Real.cos θ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)))

private lemma rotMat_conjTranspose (n : ℕ) (θ : ℝ) :
    (rotMat n θ).conjTranspose =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          ((Real.cos θ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
          ((Real.sin θ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
          ((-(Real.sin θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ))
          ((Real.cos θ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) := by
  ext i j
  simp only [rotMat, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    (by_cases hab : a = b <;> simp [Matrix.fromBlocks, hab, Ne.symm]) <;>
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma isUnitMat_rotMat (n : ℕ) (θ : ℝ) : IsUnitMat (rotMat n θ) := by
  have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq θ] :
      Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  have hblk : ∀ (a b c d : ℂ), a * a + b * b = 1 → a * c + b * d = 0 →
      c * a + d * b = 0 → c * c + d * d = 1 →
      Matrix.fromBlocks (a • I) (b • I) (c • I) (d • I) *
        Matrix.fromBlocks (a • I) (c • I) (b • I) (d • I) = 1 := by
    intro a b c d h1 h2 h3 h4
    rw [Matrix.fromBlocks_multiply]
    simp only [I, Algebra.mul_smul_comm, mul_one, smul_smul, ← add_smul,
      h1, h2, h3, h4, one_smul, zero_smul, Matrix.fromBlocks_one]
  constructor
  · rw [rotMat_conjTranspose, rotMat]
    change (Matrix.fromBlocks _ _ _ _).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks _ _ _ _).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = 1
    rw [Matrix.submatrix_mul_equiv,
      hblk (Real.cos θ) (-(Real.sin θ)) (Real.sin θ) (Real.cos θ)
        (by linear_combination hcs) (by ring) (by ring) (by linear_combination hcs)]
    simp
  · rw [rotMat_conjTranspose, rotMat]
    change (Matrix.fromBlocks _ _ _ _).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks _ _ _ _).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = 1
    rw [Matrix.submatrix_mul_equiv,
      hblk (Real.cos θ) (Real.sin θ) (-(Real.sin θ)) (Real.cos θ)
        (by linear_combination hcs) (by ring) (by ring) (by linear_combination hcs)]
    simp

private lemma rotMat_zero (n : ℕ) : rotMat n 0 = 1 := by
  simp [rotMat]

private lemma rotMat_pi_div_two (n : ℕ) :
    rotMat n (Real.pi / 2) = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) (-1) 1 0) := by
  simp [rotMat]

private lemma continuous_rotMat (n : ℕ) : Continuous (rotMat n) := by
  refine continuous_matrix fun i j => ?_
  simp only [rotMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hc : Continuous (fun θ : ℝ => (Real.cos θ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  have hs : Continuous (fun θ : ℝ => (Real.sin θ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sin
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
  · exact hc.mul continuous_const
  · exact hs.neg.mul continuous_const
  · exact hs.mul continuous_const
  · exact hc.mul continuous_const

private def whiteheadMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  blockMat U 1 * rotMat n (s * (Real.pi / 2)) *
    blockMat 1 U.conjTranspose * (rotMat n (s * (Real.pi / 2))).conjTranspose

private lemma isUnitMat_whiteheadMat {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitMat U) (s : ℝ) : IsUnitMat (whiteheadMat U s) :=
  isUnitMat_mul
    (isUnitMat_mul
      (isUnitMat_mul (isUnitMat_blockMat hU (isUnitMat_one n)) (isUnitMat_rotMat n _))
      (isUnitMat_blockMat (isUnitMat_one n) (isUnitMat_conjTranspose hU)))
    (isUnitMat_conjTranspose (isUnitMat_rotMat n _))

private lemma whiteheadMat_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    whiteheadMat U 0 = blockMat U U.conjTranspose := by
  simp [whiteheadMat, rotMat_zero, blockMat_mul]

private lemma whiteheadMat_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUnitMat U) :
    whiteheadMat U 1 = 1 := by
  let Z : Matrix (Fin n) (Fin n) ℂ := 0
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  have hr : rotMat n (Real.pi / 2) =
      (Matrix.fromBlocks Z (-I) I Z).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rotMat_pi_div_two n
  have hrc : (rotMat n (Real.pi / 2)).conjTranspose =
      (Matrix.fromBlocks Z I (-I) Z).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [rotMat_conjTranspose]; simp [Z, I]
  simp only [whiteheadMat, one_mul]
  rw [hrc, hr]
  change ((Matrix.fromBlocks U Z Z I).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (Matrix.fromBlocks Z (-I) I Z).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) *
      (Matrix.fromBlocks I Z Z U.conjTranspose).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (Matrix.fromBlocks Z I (-I) Z).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = 1
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp [Z, I, hU.1]

private lemma whiteheadMat_at_one (n : ℕ) (s : ℝ) :
    whiteheadMat (1 : Matrix (Fin n) (Fin n) ℂ) s = 1 := by
  simp only [whiteheadMat, Matrix.conjTranspose_one, blockMat_one, one_mul, mul_one]
  exact (isUnitMat_rotMat n _).1

private lemma k1Mk_const_one {Y : Type} [TopologicalSpace Y] (n : ℕ) :
    k1Mk ⟨n, ContinuousMap.const (OnePoint Y) (1 : Matrix (Fin n) (Fin n) ℂ),
      fun _ => isUnitMat_one n, rfl⟩ = 0 := by
  let e0 : UnitObj Y := ⟨0, ContinuousMap.const (OnePoint Y) 1, fun _ => isUnitMat_one 0, rfl⟩
  let en : UnitObj Y := ⟨n, ContinuousMap.const (OnePoint Y) 1, fun _ => isUnitMat_one n, rfl⟩
  have h00 : k1Mk e0 = k1Mk e0 + k1Mk e0 :=
    k1Mk_add e0 e0 e0 (Nat.add_zero 0) fun _ => by ext i; exact Fin.elim0 i
  have he0 : k1Mk e0 = 0 := add_left_cancel (a := k1Mk e0) (by rw [← h00, add_zero])
  have heq : UnitEquiv en e0 := by
    have hsz : n + 0 = 0 + n := (Nat.add_zero n).trans (Nat.zero_add n).symm
    refine ⟨0, n, hsz, ContinuousMap.const _ 1, fun _ _ => isUnitMat_one _,
      fun _ => rfl, fun _ => ?_, fun _ => (blockMat_one 0 n).symm⟩
    change (1 : Matrix (Fin (0 + n)) (Fin (0 + n)) ℂ) = castMat hsz (blockMat 1 1)
    rw [blockMat_one]; ext i j; simp [castMat, Matrix.one_apply, Fin.ext_iff]
  exact (k1Mk_eq_of_equiv heq).trans he0

private lemma k1Mk_unitAdj {Y : Type} [TopologicalSpace Y] (a : UnitObj Y) :
    k1Mk (unitAdj a) = -k1Mk a := by
  let c : UnitObj Y :=
    ⟨a.1 + a.1, ⟨fun y => blockMat (a.2.1 y) (a.2.1 y).conjTranspose,
        continuous_blockMat a.2.1.continuous (continuous_conjTranspose_map a.2.1.continuous)⟩,
      fun y => isUnitMat_blockMat (a.2.2.1 y) (isUnitMat_conjTranspose (a.2.2.1 y)),
      by change blockMat (a.2.1 OnePoint.infty) (a.2.1 OnePoint.infty).conjTranspose = 1
         rw [a.2.2.2, Matrix.conjTranspose_one, blockMat_one]⟩
  let e : UnitObj Y :=
    ⟨a.1 + a.1, ContinuousMap.const _ 1, fun _ => isUnitMat_one _, rfl⟩
  have hsum : k1Mk c = k1Mk a + k1Mk (unitAdj a) :=
    k1Mk_add a (unitAdj a) c rfl fun y => by ext i j; rfl
  have hcont : Continuous (fun p : unitInterval × OnePoint Y =>
      whiteheadMat (a.2.1 p.2) (p.1 : ℝ)) := by
    have hu : Continuous (fun p : unitInterval × OnePoint Y => a.2.1 p.2) :=
      a.2.1.continuous.comp continuous_snd
    have hr : Continuous (fun p : unitInterval × OnePoint Y =>
        rotMat a.1 ((p.1 : ℝ) * (Real.pi / 2))) :=
      (continuous_rotMat a.1).comp (continuous_subtype_val.fst'.mul continuous_const)
    exact (((continuous_blockMat hu continuous_const).mul hr).mul
      (continuous_blockMat continuous_const (continuous_conjTranspose_map hu))).mul
      (continuous_conjTranspose_map hr)
  have hce : UnitEquiv c e := by
    refine ⟨0, 0, rfl,
      ⟨fun p => blockMat (whiteheadMat (a.2.1 p.2) (p.1 : ℝ)) (1 : Matrix (Fin 0) (Fin 0) ℂ),
        continuous_blockMat hcont continuous_const⟩,
      fun t y => isUnitMat_blockMat (isUnitMat_whiteheadMat (a.2.2.1 y) _) (isUnitMat_one 0),
      fun t => by
        change blockMat (whiteheadMat (a.2.1 OnePoint.infty) (t : ℝ)) 1 = 1
        rw [a.2.2.2, whiteheadMat_at_one, blockMat_one],
      fun y => by
        change blockMat (whiteheadMat (a.2.1 y) 0) 1 = blockMat (c.2.1 y) 1
        rw [whiteheadMat_zero]; rfl,
      fun y => by
        change blockMat (whiteheadMat (a.2.1 y) 1) 1 = blockMat 1 1
        rw [whiteheadMat_one (a.2.2.1 y)]⟩
  have h0 : k1Mk a + k1Mk (unitAdj a) = 0 :=
    hsum.symm.trans ((k1Mk_eq_of_equiv hce).trans (k1Mk_const_one (a.1 + a.1)))
  exact eq_neg_of_add_eq_zero_right h0

/-! ### 3. One-point compactification maps and Tietze self-adjoint lifting -/

private lemma inclOnePoint_continuous {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) : Continuous (inclOnePoint A) := by
  refine continuous_def.mpr fun W hW => ?_
  by_cases hinf : (OnePoint.infty : OnePoint X) ∈ W
  · obtain ⟨hKcp, hKcl⟩ := (OnePoint.isOpen_iff_of_mem' hinf).mp hW
    let K : Set X := (((↑) : X → OnePoint X) ⁻¹' W)ᶜ
    have hpre : (((↑) : A → OnePoint A) ⁻¹' (inclOnePoint A ⁻¹' W))ᶜ =
        Subtype.val ⁻¹' K := by ext a; rfl
    have hinfA : (OnePoint.infty : OnePoint A) ∈ inclOnePoint A ⁻¹' W := hinf
    refine (OnePoint.isOpen_iff_of_mem' hinfA).mpr ⟨?_, ?_⟩
    · rw [hpre]; exact hA.isClosedEmbedding_subtypeVal.isCompact_preimage hKcp
    · exact hKcl.preimage continuous_subtype_val
  · have hWopen : IsOpen (((↑) : X → OnePoint X) ⁻¹' W) :=
      OnePoint.continuous_coe.isOpen_preimage W hW
    have hpre : inclOnePoint A ⁻¹' W =
        ((↑) : A → OnePoint A) '' (Subtype.val ⁻¹' (((↑) : X → OnePoint X) ⁻¹' W)) := by
      ext w
      cases w using OnePoint.rec with
      | infty =>
        change OnePoint.infty ∈ W ↔ _
        simp [hinf]
      | coe a =>
        change (a.1 : OnePoint X) ∈ W ↔ _
        simp [OnePoint.coe_injective.mem_set_image]
    rw [hpre]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (hWopen.preimage continuous_subtype_val)

private lemma inclOnePoint_injective {X : Type} (A : Set X) :
    Function.Injective (inclOnePoint A) := by
  intro w₁ w₂ h
  cases w₁ using OnePoint.rec with
  | infty =>
    cases w₂ using OnePoint.rec with
    | infty => rfl
    | coe a₂ => exact absurd h (OnePoint.infty_ne_coe _)
  | coe a₁ =>
    cases w₂ using OnePoint.rec with
    | infty => exact absurd h (OnePoint.coe_ne_infty _)
    | coe a₂ => exact congrArg OnePoint.some (Subtype.ext (OnePoint.coe_injective h))

private lemma collapseOnePoint_continuous {X : Type} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) : Continuous (collapseOnePoint A) := by
  refine continuous_def.mpr fun W hW => ?_
  by_cases hinf : (OnePoint.infty : OnePoint (OpenCompl A)) ∈ W
  · obtain ⟨hKcp, hKcl⟩ := (OnePoint.isOpen_iff_of_mem' hinf).mp hW
    let K : Set (OpenCompl A) := (((↑) : OpenCompl A → OnePoint (OpenCompl A)) ⁻¹' W)ᶜ
    have hK'cp : IsCompact (Subtype.val '' K : Set X) :=
      hKcp.image continuous_subtype_val
    have hK'cl : IsClosed (Subtype.val '' K : Set X) := hK'cp.isClosed
    have hinfX : (OnePoint.infty : OnePoint X) ∈ collapseOnePoint A ⁻¹' W := hinf
    refine (OnePoint.isOpen_iff_of_mem' hinfX).mpr ?_
    have hpre : (((↑) : X → OnePoint X) ⁻¹' (collapseOnePoint A ⁻¹' W))ᶜ =
        Subtype.val '' K := by
      ext x
      by_cases hx : x ∉ A
      · have hc : collapseOnePoint A (x : OnePoint X) =
            ((⟨x, hx⟩ : OpenCompl A) : OnePoint (OpenCompl A)) := dif_pos hx
        simp only [Set.mem_compl_iff, Set.mem_preimage, hc, Set.mem_image, Subtype.exists, K]
        exact ⟨fun hn => ⟨x, hx, hn, rfl⟩, fun ⟨_, _, hn, heq⟩ => by subst heq; exact hn⟩
      · have hc : collapseOnePoint A (x : OnePoint X) = OnePoint.infty := dif_neg hx
        simp only [Set.mem_compl_iff, Set.mem_preimage, hc, hinf, not_true_eq_false,
          false_iff, Set.mem_image, Subtype.exists]
        rintro ⟨_, hy, _, rfl⟩; exact hx hy
    exact ⟨by rw [hpre]; exact hK'cp, isClosed_compl_iff.mp (by rw [hpre]; exact hK'cl)⟩
  · have hWopen : IsOpen (((↑) : OpenCompl A → OnePoint (OpenCompl A)) ⁻¹' W) :=
      OnePoint.continuous_coe.isOpen_preimage W hW
    have hXopen : IsOpen (Subtype.val '' (((↑) : OpenCompl A → OnePoint (OpenCompl A)) ⁻¹' W)) :=
      hA.isOpen_compl.isOpenMap_subtype_val _ hWopen
    have hpre : collapseOnePoint A ⁻¹' W =
        ((↑) : X → OnePoint X) ''
          (Subtype.val '' (((↑) : OpenCompl A → OnePoint (OpenCompl A)) ⁻¹' W)) := by
      ext z
      cases z using OnePoint.rec with
      | infty =>
        change OnePoint.infty ∈ W ↔ _
        simp [hinf]
      | coe x =>
        by_cases hx : x ∉ A
        · have hc : collapseOnePoint A (x : OnePoint X) =
              ((⟨x, hx⟩ : OpenCompl A) : OnePoint (OpenCompl A)) := dif_pos hx
          simp only [Set.mem_preimage, hc, OnePoint.coe_injective.mem_set_image,
            Set.mem_image, Subtype.exists]
          exact ⟨fun hw => ⟨x, hx, hw, rfl⟩, fun ⟨_, _, hw, heq⟩ => by subst heq; exact hw⟩
        · have hc : collapseOnePoint A (x : OnePoint X) = OnePoint.infty := dif_neg hx
          simp only [Set.mem_preimage, hc, hinf, false_iff,
            OnePoint.coe_injective.mem_set_image, Set.mem_image, Subtype.exists]
          rintro ⟨_, hy, _, rfl⟩; exact hx hy
    rw [hpre]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hXopen

private lemma descend_collapse {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {A : Set X} (hA : IsClosed A) {n : ℕ}
    (F : MatMap X n) (M : Matrix (Fin n) (Fin n) ℂ)
    (hconst : ∀ w : OnePoint A, F (inclOnePoint A w) = M) :
    ∃ g : MatMap (OpenCompl A) n,
      g OnePoint.infty = M ∧ ∀ z : OnePoint X, g (collapseOnePoint A z) = F z := by
  have _ : LocallyCompactSpace (OpenCompl A) := hA.isOpen_compl.locallyCompactSpace
  have hfac : ∀ z : OnePoint X,
      (OnePoint.rec M (fun u : OpenCompl A => F (u.1 : OnePoint X)) :
        OnePoint (OpenCompl A) → Matrix (Fin n) (Fin n) ℂ) (collapseOnePoint A z) = F z := by
    intro z
    cases z using OnePoint.rec with
    | infty => exact (hconst OnePoint.infty).symm
    | coe x =>
      by_cases hx : x ∉ A
      · have hc : collapseOnePoint A (x : OnePoint X) =
            ((⟨x, hx⟩ : OpenCompl A) : OnePoint (OpenCompl A)) := dif_pos hx
        rw [hc]; rfl
      · have hc : collapseOnePoint A (x : OnePoint X) = OnePoint.infty := dif_neg hx
        rw [hc]
        exact (hconst ((⟨x, Classical.not_not.mp hx⟩ : A) : OnePoint A)).symm
  let gFun : OnePoint (OpenCompl A) → Matrix (Fin n) (Fin n) ℂ :=
    OnePoint.rec M (fun u => F (u.1 : OnePoint X))
  have hsurj : Function.Surjective (collapseOnePoint A) := by
    intro y
    cases y using OnePoint.rec with
    | infty => exact ⟨OnePoint.infty, rfl⟩
    | coe u => exact ⟨(u.1 : OnePoint X), dif_pos u.2⟩
  have hquot : Topology.IsQuotientMap (collapseOnePoint A) :=
    ((collapseOnePoint_continuous hA).isClosedMap).isQuotientMap
      (collapseOnePoint_continuous hA) hsurj
  have hgcont : Continuous gFun := by
    rw [hquot.continuous_iff]
    have hcomp : gFun ∘ collapseOnePoint A = F := funext hfac
    rw [hcomp]; exact F.continuous
  exact ⟨⟨gFun, hgcont⟩, rfl, hfac⟩

private lemma exists_selfAdj_lift {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {A : Set X} (hA : IsClosed A) {n : ℕ}
    (f : MatMap A n) (hf : ∀ w, (f w).conjTranspose = f w) :
    ∃ a : MatMap X n,
      (∀ z, (a z).conjTranspose = a z) ∧ ∀ w : OnePoint A, a (inclOnePoint A w) = f w := by
  have _ : LocallyCompactSpace A := hA.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let S : Set (OnePoint X) := Set.range (inclOnePoint A)
  have hcont : Continuous (inclOnePoint A) := inclOnePoint_continuous hA
  have hScl : IsClosed S := (isCompact_range hcont).isClosed
  let e : OnePoint A ≃ₜ S :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective (inclOnePoint A) (inclOnePoint_injective A))
      (hcont.subtype_mk _)
  have hlift : ∀ i j : Fin n, ∃ b : C(OnePoint X, ℂ),
      ∀ w : OnePoint A, b (inclOnePoint A w) = f w i j := by
    intro i j
    have hcij : Continuous (fun s : S => f (e.symm s) i j) :=
      ((continuous_apply j).comp ((continuous_apply i).comp f.continuous)).comp e.symm.continuous
    obtain ⟨br, hbr⟩ := ContinuousMap.exists_restrict_eq hScl
      ⟨fun s => (f (e.symm s) i j).re, Complex.continuous_re.comp hcij⟩
    obtain ⟨bi, hbi⟩ := ContinuousMap.exists_restrict_eq hScl
      ⟨fun s => (f (e.symm s) i j).im, Complex.continuous_im.comp hcij⟩
    refine ⟨⟨fun z => (br z : ℂ) + (bi z : ℂ) * Complex.I,
        (Complex.continuous_ofReal.comp br.continuous).add
          ((Complex.continuous_ofReal.comp bi.continuous).mul continuous_const)⟩,
      fun w => ?_⟩
    have hwr : br (e w) = (f (e.symm (e w)) i j).re :=
      congrArg (fun k : C(S, ℝ) => k (e w)) hbr
    have hwi : bi (e w) = (f (e.symm (e w)) i j).im :=
      congrArg (fun k : C(S, ℝ) => k (e w)) hbi
    rw [e.symm_apply_apply] at hwr hwi
    change (br (e w) : ℂ) + (bi (e w) : ℂ) * Complex.I = f w i j
    rw [hwr, hwi, Complex.re_add_im]
  let b : Fin n → Fin n → C(OnePoint X, ℂ) :=
    fun i j => Classical.choose (hlift i j)
  have hb : ∀ i j w, b i j (inclOnePoint A w) = f w i j :=
    fun i j => Classical.choose_spec (hlift i j)
  let a₀ : MatMap X n :=
    ⟨fun z i j => b i j z, continuous_matrix fun i j => (b i j).continuous⟩
  have ha₀ : ∀ w, a₀ (inclOnePoint A w) = f w := fun w => by ext i j; exact hb i j w
  have hsaCont : Continuous (fun z => ((2 : ℂ)⁻¹) • (a₀ z + (a₀ z).conjTranspose)) :=
    (a₀.continuous.add (continuous_conjTranspose_map a₀.continuous)).const_smul ((2 : ℂ)⁻¹)
  refine ⟨⟨fun z => ((2 : ℂ)⁻¹) • (a₀ z + (a₀ z).conjTranspose), hsaCont⟩,
    fun z => ?_, fun w => ?_⟩
  · simp [Matrix.conjTranspose_add, add_comm]
  · change ((2 : ℂ)⁻¹) • (a₀ (inclOnePoint A w) + (a₀ (inclOnePoint A w)).conjTranspose) = f w
    rw [ha₀ w, hf w, ← two_smul ℂ (f w), smul_smul]; norm_num

/-! ### 4. Existence of exponential lifts (`δ_0`) and unitary index lifts (`δ_1`) -/

private lemma exp_two_pi_I_smul_idempotent {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P * P = P) :
    NormedSpace.exp (((2 * Real.pi : ℝ) * Complex.I) • P) = 1 := by
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  let c : ℂ := (2 * Real.pi : ℝ) * Complex.I
  have hpow : ∀ k : ℕ, (c • P) ^ (k + 1) = c ^ (k + 1) • P := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ (c • P), ih, smul_mul_smul_comm, hP, ← pow_succ]
  have hsc : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * c ^ k)) (NormedSpace.exp c) := by
    have hs := (NormedSpace.expSeries_summable' (𝕂 := ℂ) (𝔸 := ℂ) c).hasSum
    rw [← congrFun (NormedSpace.exp_eq_tsum ℂ) c] at hs
    exact hs.congr_fun fun k => by simp [smul_eq_mul]
  have hsc1 : HasSum (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)))
      (NormedSpace.exp c - 1) := by
    have := (hasSum_nat_add_iff' (f := fun k : ℕ => (k.factorial : ℂ)⁻¹ * c ^ k) 1).mpr hsc
    simpa [Finset.sum_range_one] using this
  have hsp1 : HasSum (fun k : ℕ => ((k + 1).factorial : ℂ)⁻¹ • (c • P) ^ (k + 1))
      ((NormedSpace.exp c - 1) • P) := by
    have hsm : Continuous (fun z : ℂ => z • P) := continuous_id.smul continuous_const
    let smHom : ℂ →+ Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun z => z • P, map_zero' := zero_smul ℂ P,
        map_add' := fun x y => add_smul x y P }
    have hm := hsc1.map smHom hsm
    refine hm.congr_fun fun k => ?_
    dsimp only [Function.comp_def, smHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hpow, smul_smul]
  have hsp : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (c • P) ^ k)
      ((NormedSpace.exp c - 1) • P + 1) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using hsp1
  have hexpc : NormedSpace.exp c = 1 := by
    have hc : c = 2 * (Real.pi : ℂ) * Complex.I := by simp [c]
    rw [hc, ← Complex.exp_eq_exp_ℂ]
    exact Complex.exp_two_pi_mul_I
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) (c • P), hsp.tsum_eq, hexpc,
    sub_self, zero_smul, zero_add]

private lemma isUnitMat_exp_two_pi_I {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.conjTranspose = M) :
    IsUnitMat (NormedSpace.exp (((2 * Real.pi : ℝ) * Complex.I) • M)) := by
  let c : ℂ := (2 * Real.pi : ℝ) * Complex.I
  have hct : (NormedSpace.exp (c • M)).conjTranspose = NormedSpace.exp ((-c) • M) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hM]
    have hsc : star c = -c := by simp [c]
    rw [hsc]
  have hcomm : Commute (c • M) ((-c) • M) :=
    ((Commute.refl M).smul_left c).smul_right (-c)
  refine ⟨?_, ?_⟩
  · rw [hct, ← Matrix.exp_add_of_commute (c • M) ((-c) • M) hcomm, ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  · rw [hct, ← Matrix.exp_add_of_commute ((-c) • M) (c • M) hcomm.symm, ← add_smul,
      neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private lemma continuous_exp_mat {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => NormedSpace.exp M) := by
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  exact NormedSpace.exp_continuous

private lemma exists_exp_lift {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {A : Set X} (hA : IsClosed A) (p : ProjObj A) :
    ∃ (g : MatMap (OpenCompl A) p.1), (∀ y, IsUnitMat (g y)) ∧
      g OnePoint.infty = 1 ∧ ∃ (a : MatMap X p.1),
      (∀ z, (a z).conjTranspose = a z) ∧
      (∀ w : OnePoint A, a (inclOnePoint A w) = p.2.1 w) ∧
      ∀ z : OnePoint X, g (collapseOnePoint A z) =
        NormedSpace.exp (((2 * Real.pi : ℝ) * Complex.I) • a z) := by
  obtain ⟨a, hsa, hap⟩ := exists_selfAdj_lift hA p.2.1 (fun w => (p.2.2 w).2)
  let c : ℂ := (2 * Real.pi : ℝ) * Complex.I
  let F : MatMap X p.1 :=
    ⟨fun z => NormedSpace.exp (c • a z),
      continuous_exp_mat.comp (a.continuous.const_smul c)⟩
  obtain ⟨g, hg0, hgf⟩ := descend_collapse hA F 1 fun w => by
    change NormedSpace.exp (c • a (inclOnePoint A w)) = 1
    rw [hap w]; exact exp_two_pi_I_smul_idempotent (p.2.2 w).1
  have hg : ∀ y : OnePoint (OpenCompl A), IsUnitMat (g y) := by
    intro y
    cases y using OnePoint.rec with
    | infty => rw [hg0]; exact isUnitMat_one p.1
    | coe u =>
      have hgu : g (u : OnePoint (OpenCompl A)) = F (u.1 : OnePoint X) := by
        have := hgf (u.1 : OnePoint X)
        have hc : collapseOnePoint A (u.1 : OnePoint X) = (u : OnePoint (OpenCompl A)) :=
          dif_pos u.2
        rwa [hc] at this
      rw [hgu]; exact isUnitMat_exp_two_pi_I (hsa _)
  exact ⟨g, hg, hg0, a, hsa, hap, hgf⟩

private def matInv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (M.det)⁻¹ • M.adjugate

private lemma matInv_mul_cancel {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : M.det ≠ 0) :
    M * matInv M = 1 ∧ matInv M * M = 1 :=
  ⟨by rw [matInv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h, one_smul],
   by rw [matInv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h, one_smul]⟩

private lemma continuous_matInv {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    {f : Z → Matrix (Fin n) (Fin n) ℂ} (hf : Continuous f) (hd : ∀ z, (f z).det ≠ 0) :
    Continuous (fun z => matInv (f z)) := by
  have hdet : Continuous (fun z => (f z).det) := hf.matrix_det
  have hadj : Continuous (fun z => (f z).adjugate) := hf.matrix_adjugate
  exact (hdet.inv₀ hd).smul hadj

private lemma det_one_sub_I_smul_ne_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.conjTranspose = H) : (1 - Complex.I • H).det ≠ 0 := by
  intro hdet
  have hker : ∃ x : Fin n → ℂ, x ≠ 0 ∧ (1 - Complex.I • H).mulVec x = 0 := by
    by_contra hall
    have hinj : Function.Injective (Matrix.toLin' (1 - Complex.I • H)) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hne
      exact hall ⟨x, hne, hx⟩
    have hbij : Function.Bijective (Matrix.toLin' (1 - Complex.I • H)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' (1 - Complex.I • H)) hbij
    let Q := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : (1 - Complex.I • H) * Q = 1 := by
      apply Matrix.toLin'.injective
      ext v
      simp [Matrix.toLin'_mul, Q, e]
    have hd1 : (1 - Complex.I • H).det * Q.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    rw [hdet, zero_mul] at hd1
    exact zero_ne_one hd1
  obtain ⟨x, hxne, hx0⟩ := hker
  have hxeq : ∀ i : Fin n, x i = Complex.I * (H.mulVec x) i := by
    intro i
    have hi := congrFun hx0 i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact sub_eq_zero.mp hi
  let s : ℂ := ∑ i : Fin n, star (x i) * (H.mulVec x) i
  have hs_self : star s = s := by
    have hexp : ∀ z : ℂ, star z = (starRingEnd ℂ) z := fun _ => rfl
    calc star s
        = ∑ i : Fin n, ∑ j : Fin n, star (H i j) * x i * star (x j) := by
          simp only [s, Matrix.mulVec, dotProduct, Finset.mul_sum, hexp, map_sum,
            map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, ∑ i : Fin n, star (H i j) * x i * star (x j) := Finset.sum_comm
      _ = s := by
          simp only [s, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hij : star (H i j) = H j i := by
            have := congrFun (congrFun hH j) i
            simpa [Matrix.conjTranspose_apply] using this
          rw [hij]; ring
  have hsim : s.im = 0 := by
    have := congrArg Complex.im hs_self
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hnorm_eq : ∑ i : Fin n, star (x i) * x i = Complex.I * s := by
    simp only [s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => arg 2; rw [hxeq i]
    ring
  have hre0 : (∑ i : Fin n, star (x i) * x i).re = 0 := by
    rw [hnorm_eq, Complex.mul_re, Complex.I_re, Complex.I_im, hsim]; ring
  have hsum0 : ∑ i : Fin n, ((x i).re ^ 2 + (x i).im ^ 2) = 0 := by
    have : (∑ i : Fin n, star (x i) * x i).re =
        ∑ i : Fin n, ((x i).re ^ 2 + (x i).im ^ 2) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.mul_re, sq]
    linarith
  apply hxne
  ext i
  have hi0 : (x i).re ^ 2 + (x i).im ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i)).trans hsum0.le)
      (by positivity)
  have hre_i : (x i).re = 0 := by nlinarith [sq_nonneg (x i).re, sq_nonneg (x i).im]
  have him_i : (x i).im = 0 := by nlinarith [sq_nonneg (x i).re, sq_nonneg (x i).im]
  exact Complex.ext hre_i him_i

private def cayleyMat {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 + Complex.I • H) * matInv (1 - Complex.I • H)

private lemma isUnitMat_cayleyMat {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.conjTranspose = H) : IsUnitMat (cayleyMat H) := by
  let P := 1 + Complex.I • H
  let M := 1 - Complex.I • H
  obtain ⟨hM1, hM2⟩ := matInv_mul_cancel (det_one_sub_I_smul_ne_zero hH)
  have hPM : P * M = M * P := by
    simp only [P, M, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add, smul_sub]
    abel
  have hPct : P.conjTranspose = M := by
    simp [P, M, Matrix.conjTranspose_add, hH, sub_eq_add_neg]
  have hMct : M.conjTranspose = P := by
    simp [P, M, Matrix.conjTranspose_sub, hH]
  have hPinv : P * matInv M = matInv M * P := by
    calc P * matInv M = matInv M * M * P * matInv M := by rw [hM2, Matrix.one_mul]
      _ = matInv M * (M * P) * matInv M := by simp [Matrix.mul_assoc]
      _ = matInv M * (P * M) * matInv M := by rw [hPM]
      _ = matInv M * P := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hM1, Matrix.mul_one]
  have h1ct : P * (matInv M).conjTranspose = 1 := by
    have := congrArg Matrix.conjTranspose hM2
    rwa [Matrix.conjTranspose_mul, hMct, Matrix.conjTranspose_one] at this
  have h2ct : (matInv M).conjTranspose * P = 1 := by
    have := congrArg Matrix.conjTranspose hM1
    rwa [Matrix.conjTranspose_mul, hMct, Matrix.conjTranspose_one] at this
  constructor
  · change P * matInv M * (P * matInv M).conjTranspose = 1
    rw [Matrix.conjTranspose_mul, hPct, hPinv]
    calc matInv M * P * ((matInv M).conjTranspose * M)
        = matInv M * (P * (matInv M).conjTranspose) * M := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [h1ct, Matrix.mul_one, hM2]
  · change (P * matInv M).conjTranspose * (P * matInv M) = 1
    rw [Matrix.conjTranspose_mul, hPct]
    calc (matInv M).conjTranspose * M * (P * matInv M)
        = (matInv M).conjTranspose * (M * P) * matInv M := by simp [Matrix.mul_assoc]
      _ = (matInv M).conjTranspose * (P * M) * matInv M := by rw [hPM]
      _ = ((matInv M).conjTranspose * P) * (M * matInv M) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [h2ct, hM1, mul_one]

private lemma cayleyMat_zero (n : ℕ) : cayleyMat (0 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  have h1 : matInv (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simp [matInv]
  simp [cayleyMat, h1]

private lemma det_add_one_ne_zero_of_small {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hsmall : ∀ i j : Fin n, ‖(W - 1) i j‖ < ((n : ℝ) + 1)⁻¹) :
    (W + 1).det ≠ 0 := by
  intro hdet
  have hker : ∃ x : Fin n → ℂ, x ≠ 0 ∧ (W + 1).mulVec x = 0 := by
    by_contra hall
    have hinj : Function.Injective (Matrix.toLin' (W + 1)) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hne
      exact hall ⟨x, hne, hx⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' (W + 1))
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let Q := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : (W + 1) * Q = 1 :=
      Matrix.toLin'.injective (by ext v; simp [Matrix.toLin'_mul, Q, e])
    have hd1 : (W + 1).det * Q.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    rw [hdet, zero_mul] at hd1
    exact zero_ne_one hd1
  obtain ⟨x, hxne, hx0⟩ := hker
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, ‖x‖ ≤ ‖x i₀‖ := by
    have hne : Nonempty (Fin n) := ⟨Classical.choose (Function.ne_iff.mp hxne)⟩
    obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => ‖x i‖)
      Finset.univ_nonempty
    exact ⟨i₀, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hmax j (Finset.mem_univ j)⟩
  have h2x : (2 : ℂ) * x i₀ = -((W - 1).mulVec x) i₀ := by
    have h0 := congrFun hx0 i₀
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h0 ⊢
    calc (2 : ℂ) * x i₀ = (W.mulVec x i₀ + x i₀) - (W.mulVec x i₀ - x i₀) := by ring
      _ = -(W.mulVec x i₀ - x i₀) := by rw [h0, zero_sub]
  have hbound : 2 * ‖x‖ ≤ ‖x‖ := by
    calc 2 * ‖x‖ ≤ 2 * ‖x i₀‖ := by linarith
      _ = ‖(2 : ℂ) * x i₀‖ := by rw [norm_mul]; norm_num
      _ = ‖((W - 1).mulVec x) i₀‖ := by rw [h2x, norm_neg]
      _ ≤ ∑ j : Fin n, ‖(W - 1) i₀ j‖ * ‖x j‖ := by
          simp only [Matrix.mulVec, dotProduct]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
      _ ≤ ∑ _j : Fin n, ((n : ℝ) + 1)⁻¹ * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul (hsmall i₀ j).le (norm_le_pi_norm x j) (norm_nonneg _) (by positivity)
      _ = ((n : ℝ) / ((n : ℝ) + 1)) * ‖x‖ := by
          simp [Finset.sum_const, div_eq_mul_inv, mul_assoc]
      _ ≤ 1 * ‖x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hpos.le
          rw [div_le_one (by positivity)]; linarith
      _ = ‖x‖ := one_mul _
  linarith

private lemma lift_small_unitary {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {A : Set X} (hA : IsClosed A) {n : ℕ}
    (W : MatMap A n) (hW : ∀ w, IsUnitMat (W w)) (hW0 : W OnePoint.infty = 1)
    (hsmall : ∀ w i j, ‖(W w - 1) i j‖ < ((n : ℝ) + 1)⁻¹) :
    ∃ V : MatMap X n, (∀ z, IsUnitMat (V z)) ∧ V OnePoint.infty = 1 ∧
      ∀ w : OnePoint A, V (inclOnePoint A w) = W w := by
  have hdet : ∀ w : OnePoint A, (W w + 1).det ≠ 0 :=
    fun w => det_add_one_ne_zero_of_small (hsmall w)
  let h : MatMap A n :=
    ⟨fun w => (-Complex.I) • ((W w - 1) * matInv (W w + 1)),
      ((W.continuous.sub continuous_const).mul
        (continuous_matInv (W.continuous.add continuous_const) hdet)).const_smul (-Complex.I)⟩
  have h_sa : ∀ w : OnePoint A, (h w).conjTranspose = h w := by
    intro w
    obtain ⟨h1, h2⟩ := matInv_mul_cancel (hdet w)
    have h1ct : (matInv (W w + 1)).conjTranspose * (W w + 1).conjTranspose = 1 := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h1
    have h2ct : (W w + 1).conjTranspose * (matInv (W w + 1)).conjTranspose = 1 := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h2
    have hmid : (W w + 1).conjTranspose * (h w).conjTranspose * (W w + 1) =
        (W w + 1).conjTranspose * h w * (W w + 1) := by
      have hlhs : (W w + 1).conjTranspose * (h w).conjTranspose * (W w + 1) =
          Complex.I • ((W w).conjTranspose - W w) := by
        change (W w + 1).conjTranspose *
            ((-Complex.I) • ((W w - 1) * matInv (W w + 1))).conjTranspose * (W w + 1) = _
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, star_neg,
          Complex.star_def, Complex.conj_I, neg_neg,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        congr 1
        calc (W w + 1).conjTranspose * ((matInv (W w + 1)).conjTranspose *
              (W w - 1).conjTranspose) * (W w + 1)
            = ((W w + 1).conjTranspose * (matInv (W w + 1)).conjTranspose) *
              (W w - 1).conjTranspose * (W w + 1) := by simp [Matrix.mul_assoc]
          _ = ((W w).conjTranspose - 1) * (W w + 1) := by
              rw [h2ct, Matrix.one_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
          _ = (W w).conjTranspose - W w := by
              simp [sub_mul, mul_add, (hW w).2]
      have hrhs : (W w + 1).conjTranspose * h w * (W w + 1) =
          Complex.I • ((W w).conjTranspose - W w) := by
        change (W w + 1).conjTranspose *
            ((-Complex.I) • ((W w - 1) * matInv (W w + 1))) * (W w + 1) = _
        simp only [neg_smul, mul_neg, neg_mul,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        have hassoc : (W w + 1).conjTranspose * ((W w - 1) * matInv (W w + 1)) * (W w + 1) =
            (W w + 1).conjTranspose * (W w - 1) * (matInv (W w + 1) * (W w + 1)) := by
          simp [Matrix.mul_assoc]
        rw [hassoc, h2, Matrix.mul_one, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
        have hexp : ((W w).conjTranspose + 1) * (W w - 1) = W w - (W w).conjTranspose := by
          simp [add_mul, mul_sub, (hW w).2]; abel
        rw [hexp, ← smul_neg, neg_sub]
      exact hlhs.trans hrhs.symm
    have hcancel : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        (matInv (W w + 1)).conjTranspose *
          ((W w + 1).conjTranspose * M * (W w + 1)) * matInv (W w + 1) = M := fun M => by
      calc (matInv (W w + 1)).conjTranspose *
            ((W w + 1).conjTranspose * M * (W w + 1)) * matInv (W w + 1)
          = ((matInv (W w + 1)).conjTranspose * (W w + 1).conjTranspose) * M *
            ((W w + 1) * matInv (W w + 1)) := by simp [Matrix.mul_assoc]
        _ = M := by rw [h1ct, h1, Matrix.one_mul, Matrix.mul_one]
    calc (h w).conjTranspose
        = (matInv (W w + 1)).conjTranspose *
            ((W w + 1).conjTranspose * (h w).conjTranspose * (W w + 1)) *
            matInv (W w + 1) := (hcancel _).symm
      _ = (matInv (W w + 1)).conjTranspose *
            ((W w + 1).conjTranspose * h w * (W w + 1)) *
            matInv (W w + 1) := by rw [hmid]
      _ = h w := hcancel _
  have hcay : ∀ w : OnePoint A, cayleyMat (h w) = W w := by
    intro w
    obtain ⟨h1, h2⟩ := matInv_mul_cancel (hdet w)
    have hIh : Complex.I • h w = (W w - 1) * matInv (W w + 1) := by
      change Complex.I • ((-Complex.I) • ((W w - 1) * matInv (W w + 1))) = _
      rw [smul_smul]; simp
    have hm : 1 - Complex.I • h w = (2 : ℂ) • matInv (W w + 1) := by
      rw [hIh]
      calc 1 - (W w - 1) * matInv (W w + 1)
          = (W w + 1) * matInv (W w + 1) - (W w - 1) * matInv (W w + 1) := by rw [h1]
        _ = ((W w + 1) - (W w - 1)) * matInv (W w + 1) := (sub_mul _ _ _).symm
        _ = (2 : ℂ) • matInv (W w + 1) := by
            have hd2 : (W w + 1) - (W w - 1) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
              ext i j; simp; ring
            rw [hd2, Algebra.smul_mul_assoc, Matrix.one_mul]
    have hp : 1 + Complex.I • h w = (2 : ℂ) • (W w * matInv (W w + 1)) := by
      rw [hIh]
      calc 1 + (W w - 1) * matInv (W w + 1)
          = (W w + 1) * matInv (W w + 1) + (W w - 1) * matInv (W w + 1) := by rw [h1]
        _ = ((W w + 1) + (W w - 1)) * matInv (W w + 1) := (add_mul _ _ _).symm
        _ = (2 : ℂ) • (W w * matInv (W w + 1)) := by
            have hs2 : (W w + 1) + (W w - 1) = (2 : ℂ) • W w := by
              ext i j; simp; ring
            rw [hs2, Algebra.smul_mul_assoc]
    obtain ⟨_, hm2⟩ := matInv_mul_cancel (det_one_sub_I_smul_ne_zero (h_sa w))
    have hminv : matInv (1 - Complex.I • h w) = ((2 : ℂ)⁻¹) • (W w + 1) := by
      calc matInv (1 - Complex.I • h w)
          = matInv (1 - Complex.I • h w) *
              ((1 - Complex.I • h w) * (((2 : ℂ)⁻¹) • (W w + 1))) := by
            rw [hm, smul_mul_smul_comm, h2]; norm_num
        _ = ((2 : ℂ)⁻¹) • (W w + 1) := by rw [← Matrix.mul_assoc, hm2, Matrix.one_mul]
    rw [cayleyMat, hp, hminv, smul_mul_smul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
    norm_num
  obtain ⟨H, hHsa, hHh⟩ := exists_selfAdj_lift hA h h_sa
  have hH0 : H OnePoint.infty = 0 := by
    change H (inclOnePoint A OnePoint.infty) = 0
    rw [hHh OnePoint.infty]
    simp [h, hW0]
  have hVcont : Continuous (fun z : OnePoint X => cayleyMat (H z)) :=
    (continuous_const.add (H.continuous.const_smul Complex.I)).mul
      (continuous_matInv (continuous_const.sub (H.continuous.const_smul Complex.I))
        fun z => det_one_sub_I_smul_ne_zero (hHsa z))
  exact ⟨⟨fun z => cayleyMat (H z), hVcont⟩, fun z => isUnitMat_cayleyMat (hHsa z),
    by change cayleyMat (H OnePoint.infty) = 1; rw [hH0, cayleyMat_zero],
    fun w => by change cayleyMat (H (inclOnePoint A w)) = W w; rw [hHh w, hcay w]⟩

private lemma norm_entry_le_one_of_isUnitMat {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitMat U) (i j : Fin n) : ‖U i j‖ ≤ 1 := by
  have hrow : (U * U.conjTranspose) i i = 1 := by rw [hU.1]; simp
  have hre : ∑ k : Fin n, ‖U i k‖ ^ 2 = 1 := by
    have := congrArg Complex.re hrow
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  have hsq : ‖U i j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)).trans hre.le
  nlinarith [norm_nonneg (U i j)]

private lemma compact_uniform_step {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {N : ℕ}
    (P : unitInterval → Z → Matrix (Fin N) (Fin N) ℂ)
    (hPcont : Continuous (fun q : unitInterval × Z => P q.1 q.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t₁ t₂ : unitInterval, dist t₁ t₂ < δ →
      ∀ (w : Z) (r s : Fin N), ‖(P t₁ w - P t₂ w) r s‖ < ε := by
  have hloc : ∀ t : unitInterval, ∃ η : ℝ, 0 < η ∧
      ∀ t' : unitInterval, dist t' t < η →
        ∀ (w : Z) (r s : Fin N), ‖(P t' w - P t w) r s‖ < ε / 2 := by
    intro t
    let O : Set (unitInterval × Z) :=
      { q | ∀ r s : Fin N, ‖P q.1 q.2 r s - P t q.2 r s‖ < ε / 2 }
    have hO : IsOpen O := by
      have heq : O = ⋂ r : Fin N, ⋂ s : Fin N,
          { q : unitInterval × Z | ‖P q.1 q.2 r s - P t q.2 r s‖ < ε / 2 } := by
        ext q; simp [O]
      rw [heq]
      refine isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun s => ?_
      have h1 : Continuous (fun q : unitInterval × Z => P q.1 q.2 r s) :=
        (continuous_apply s).comp ((continuous_apply r).comp hPcont)
      have h2 : Continuous (fun q : unitInterval × Z => P t q.2 r s) :=
        h1.comp (continuous_const.prodMk continuous_snd)
      exact isOpen_lt (h1.sub h2).norm continuous_const
    have htw : ∀ w : Z, ∃ η : ℝ, 0 < η ∧ ∃ U : Set Z, IsOpen U ∧ w ∈ U ∧
        ∀ t' : unitInterval, dist t' t < η → ∀ w' ∈ U, (t', w') ∈ O := by
      intro w
      have hmem : (t, w) ∈ O := fun _ _ => by simp [half_pos hε]
      obtain ⟨V, U, hVo, hUo, htV, hwU, hVU⟩ := isOpen_prod_iff.mp hO t w hmem
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hVo t htV
      exact ⟨η, hη, U, hUo, hwU, fun t' ht' w' hw' =>
        hVU (Set.mk_mem_prod (hball ht') hw')⟩
    choose ηw hηpos Uw hUopen hwmem hbox using htw
    obtain ⟨F, hcov⟩ := isCompact_univ.elim_finite_subcover Uw hUopen
      (fun w _ => Set.mem_iUnion.mpr ⟨w, hwmem w⟩)
    by_cases hF : F.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := F.exists_min_image ηw hF
      refine ⟨ηw w₀, hηpos w₀, fun t' ht' w r s => ?_⟩
      obtain ⟨w₁, hw₁, hwU⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ w))
      exact hbox w₁ t' (lt_of_lt_of_le ht' (hmin w₁ hw₁)) w hwU r s
    · refine ⟨1, one_pos, fun _ _ w _ _ => ?_⟩
      obtain ⟨w₁, hw₁, _⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ w))
      exact False.elim (hF ⟨w₁, hw₁⟩)
  choose ηt hηtpos hηt using hloc
  obtain ⟨G, hGcov⟩ := isCompact_univ.elim_finite_subcover
    (fun t => Metric.ball t (ηt t / 2)) (fun _ => Metric.isOpen_ball)
    (fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (half_pos (hηtpos t))⟩)
  obtain ⟨t₁, ht₁, _⟩ := Set.mem_iUnion₂.mp (hGcov (Set.mem_univ (0 : unitInterval)))
  obtain ⟨t₀, ht₀, hGmin⟩ := G.exists_min_image (fun t => ηt t / 2) ⟨t₁, ht₁⟩
  refine ⟨ηt t₀ / 2, half_pos (hηtpos t₀), fun a b hd w r s => ?_⟩
  obtain ⟨t, htG, hbt⟩ := Set.mem_iUnion₂.mp (hGcov (Set.mem_univ b))
  have hbt' : dist b t < ηt t / 2 := hbt
  have hat' : dist a t < ηt t := by
    linarith [hGmin t htG, dist_triangle a b t]
  have h1 := hηt t a hat' w r s
  have h2 := hηt t b (by linarith [hηtpos t]) w r s
  have htri : ‖(P a w - P b w) r s‖ ≤ ‖(P a w - P t w) r s‖ + ‖(P b w - P t w) r s‖ := by
    simp only [Matrix.sub_apply]
    have hsub : P a w r s - P b w r s = (P a w r s - P t w r s) - (P b w r s - P t w r s) := by
      ring
    rw [hsub]; exact norm_sub_le _ _
  linarith

private lemma mul_inv_self_mul {r : ℝ} (hr : 0 < r) : r * (r * r)⁻¹ = r⁻¹ := by
  rw [mul_inv, mul_inv_cancel_left₀ hr.ne']

private lemma unit_step_bound {N : ℕ} {U V : Matrix (Fin N) (Fin N) ℂ}
    (hV : IsUnitMat V) {ε : ℝ} (hε : ε = (((N : ℝ) + 1) * ((N : ℝ) + 1))⁻¹)
    (hentry : ∀ r s : Fin N, ‖(U - V) r s‖ < ε) (i j : Fin N) :
    ‖(U * V.conjTranspose - 1) i j‖ < ((N : ℝ) + 1)⁻¹ := by
  have hεp : 0 < ε := by rw [hε]; positivity
  have hdiff : U * V.conjTranspose - 1 = (U - V) * V.conjTranspose := by
    rw [sub_mul, hV.1]
  rw [hdiff, Matrix.mul_apply]
  calc ‖∑ s : Fin N, (U - V) i s * V.conjTranspose s j‖
      ≤ ∑ s : Fin N, ‖(U - V) i s‖ * ‖V.conjTranspose s j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => (norm_mul _ _).le)
    _ ≤ ∑ _s : Fin N, ε * 1 :=
        Finset.sum_le_sum fun s _ => mul_le_mul (hentry i s).le
          (norm_entry_le_one_of_isUnitMat (isUnitMat_conjTranspose hV) s j)
          (norm_nonneg _) hεp.le
    _ = (N : ℝ) * ε := by simp
    _ < ((N : ℝ) + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one (N : ℝ)) hεp
    _ = ((N : ℝ) + 1)⁻¹ := by rw [hε]; exact mul_inv_self_mul (Nat.cast_add_one_pos N)

private lemma lift_unitary_path {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {A : Set X} (hA : IsClosed A) {N : ℕ}
    (P : unitInterval → OnePoint A → Matrix (Fin N) (Fin N) ℂ)
    (hPcont : Continuous (fun q : unitInterval × OnePoint A => P q.1 q.2))
    (hPunit : ∀ t w, IsUnitMat (P t w))
    (hPinf : ∀ t, P t OnePoint.infty = 1)
    (hP0 : ∀ w, P 0 w = 1) :
    ∃ v : MatMap X N, (∀ z, IsUnitMat (v z)) ∧ v OnePoint.infty = 1 ∧
      ∀ w : OnePoint A, v (inclOnePoint A w) = P 1 w := by
  have _ : LocallyCompactSpace A := hA.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let ε : ℝ := (((N : ℝ) + 1) * ((N : ℝ) + 1))⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hδP⟩ := compact_uniform_step P hPcont hε
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    have : δ⁻¹ < 0 := by simpa [hm0] using hm
    linarith [inv_pos.mpr hδ]
  let pt : ℕ → unitInterval := fun k =>
    ⟨min ((k : ℝ) / (m : ℝ)) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have hPslice : ∀ t : unitInterval, Continuous (fun w : OnePoint A => P t w) := fun t => by
    have hin : Continuous (fun w : OnePoint A => (t, w)) := continuous_const.prodMk continuous_id
    exact hPcont.comp hin
  have hstep : ∀ k : ℕ, k < m → ∃ V : MatMap X N,
      (∀ z, IsUnitMat (V z)) ∧ V OnePoint.infty = 1 ∧
      ∀ w : OnePoint A,
        V (inclOnePoint A w) = P (pt (k + 1)) w * (P (pt k) w).conjTranspose := by
    intro k hk
    have hdist : dist (pt (k + 1)) (pt k) < δ := by
      have hk1 : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hmpos)]; exact_mod_cast Nat.succ_le_of_lt hk
      have hk0 : (k : ℝ) / (m : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hmpos)]; exact_mod_cast hk.le
      change |min (((k + 1 : ℕ) : ℝ) / (m : ℝ)) 1 - min ((k : ℝ) / (m : ℝ)) 1| < δ
      rw [min_eq_left hk1, min_eq_left hk0, Nat.cast_succ, add_div, add_sub_cancel_left,
        one_div, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hmpos)), ← inv_inv δ]
      exact inv_strictAnti₀ (inv_pos.mpr hδ) hm
    let W : MatMap A N :=
      ⟨fun w => P (pt (k + 1)) w * (P (pt k) w).conjTranspose,
        (hPslice (pt (k + 1))).mul (continuous_conjTranspose_map (hPslice (pt k)))⟩
    exact lift_small_unitary hA W
      (fun w => isUnitMat_mul (hPunit _ w) (isUnitMat_conjTranspose (hPunit _ w)))
      (by change P (pt (k + 1)) OnePoint.infty * (P (pt k) OnePoint.infty).conjTranspose = 1
          rw [hPinf, hPinf, Matrix.conjTranspose_one, mul_one])
      fun w i j => unit_step_bound (hPunit (pt k) w) rfl
        (hδP (pt (k + 1)) (pt k) hdist w) i j
  have hchain : ∀ k : ℕ, k ≤ m → ∃ v : MatMap X N,
      (∀ z, IsUnitMat (v z)) ∧ v OnePoint.infty = 1 ∧
      ∀ w : OnePoint A, v (inclOnePoint A w) = P (pt k) w := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨ContinuousMap.const _ 1, fun _ => isUnitMat_one N, rfl, fun w => ?_⟩
      have h0 : pt 0 = 0 := Subtype.ext (by simp [pt])
      rw [h0, hP0 w]; rfl
    | succ k ih =>
      obtain ⟨v₀, hv₀, hv₀0, hv₀w⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨V, hV, hV0, hVw⟩ := hstep k (Nat.lt_of_succ_le hk)
      refine ⟨⟨fun z => V z * v₀ z, V.continuous.mul v₀.continuous⟩,
        fun z => isUnitMat_mul (hV z) (hv₀ z),
        by change V OnePoint.infty * v₀ OnePoint.infty = 1; rw [hV0, hv₀0, mul_one],
        fun w => ?_⟩
      change V (inclOnePoint A w) * v₀ (inclOnePoint A w) = P (pt (k + 1)) w
      rw [hVw w, hv₀w w, Matrix.mul_assoc, (hPunit (pt k) w).2, Matrix.mul_one]
  obtain ⟨v, hv, hv0, hvw⟩ := hchain m le_rfl
  have hm1 : pt m = 1 := Subtype.ext
    (min_eq_right (div_self (Nat.cast_ne_zero.mpr hmpos.ne')).ge)
  exact ⟨v, hv, hv0, fun w => by rw [hvw w, hm1]⟩

private lemma exists_index_lift {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {A : Set X} (hA : IsClosed A) (u : UnitObj A) :
    ∃ (p : MatMap (OpenCompl A) (u.1 + u.1)), (∀ y, IsProjMat (p y)) ∧
      ∃ (v : MatMap X (u.1 + u.1)),
        (∀ z, IsUnitMat (v z)) ∧ v OnePoint.infty = 1 ∧
        (∀ w : OnePoint A,
          v (inclOnePoint A w) = blockMat (u.2.1 w) (u.2.1 w).conjTranspose) ∧
        ∀ z : OnePoint X, p (collapseOnePoint A z) =
          v z * blockMat (1 : Matrix (Fin u.1) (Fin u.1) ℂ)
            (0 : Matrix (Fin u.1) (Fin u.1) ℂ) * (v z).conjTranspose := by
  let N : ℕ := u.1 + u.1
  let P : unitInterval → OnePoint A → Matrix (Fin N) (Fin N) ℂ :=
    fun t w => whiteheadMat (u.2.1 w) (1 - (t : ℝ))
  have hPcont : Continuous (fun q : unitInterval × OnePoint A => P q.1 q.2) := by
    have hu : Continuous (fun q : unitInterval × OnePoint A => u.2.1 q.2) :=
      u.2.1.continuous.comp continuous_snd
    have hs : Continuous (fun q : unitInterval × OnePoint A =>
        (1 - (q.1 : ℝ)) * (Real.pi / 2)) :=
      (continuous_const.sub continuous_subtype_val.fst').mul continuous_const
    have hr : Continuous (fun q : unitInterval × OnePoint A =>
        rotMat u.1 ((1 - (q.1 : ℝ)) * (Real.pi / 2))) :=
      (continuous_rotMat u.1).comp hs
    exact (((continuous_blockMat hu continuous_const).mul hr).mul
      (continuous_blockMat continuous_const (continuous_conjTranspose_map hu))).mul
      (continuous_conjTranspose_map hr)
  obtain ⟨v, hv, hv0, hvm'⟩ := lift_unitary_path hA P hPcont
    (fun _ w => isUnitMat_whiteheadMat (u.2.2.1 w) _)
    (fun _ => by
      change whiteheadMat (u.2.1 OnePoint.infty) _ = 1
      rw [u.2.2.2, whiteheadMat_at_one])
    (fun w => by
      change whiteheadMat (u.2.1 w) (1 - 0) = 1
      rw [sub_zero, whiteheadMat_one (u.2.2.1 w)])
  have hvm : ∀ w : OnePoint A,
      v (inclOnePoint A w) = blockMat (u.2.1 w) (u.2.1 w).conjTranspose := fun w => by
    have hw : v (inclOnePoint A w) = whiteheadMat (u.2.1 w) (1 - 1) := hvm' w
    rwa [sub_self, whiteheadMat_zero] at hw
  let E : Matrix (Fin N) (Fin N) ℂ :=
    blockMat (1 : Matrix (Fin u.1) (Fin u.1) ℂ) (0 : Matrix (Fin u.1) (Fin u.1) ℂ)
  let F : MatMap X N :=
    ⟨fun z => v z * E * (v z).conjTranspose,
      (v.continuous.mul continuous_const).mul (continuous_conjTranspose_map v.continuous)⟩
  obtain ⟨p, hp0, hpf⟩ := descend_collapse hA F E fun w => by
    change v (inclOnePoint A w) * E * (v (inclOnePoint A w)).conjTranspose = E
    rw [hvm w, blockMat_conjTranspose, Matrix.conjTranspose_conjTranspose,
      blockMat_mul, blockMat_mul, mul_one, mul_zero, zero_mul, (u.2.2.1 w).1]
  have hp : ∀ y : OnePoint (OpenCompl A), IsProjMat (p y) := by
    intro y
    cases y using OnePoint.rec with
    | infty => rw [hp0]; exact isProjMat_half u.1
    | coe x =>
      have hpx : p (x : OnePoint (OpenCompl A)) = F (x.1 : OnePoint X) := by
        have := hpf (x.1 : OnePoint X)
        have hc : collapseOnePoint A (x.1 : OnePoint X) = (x : OnePoint (OpenCompl A)) :=
          dif_pos x.2
        rwa [hc] at this
      rw [hpx]; exact isProjMat_unitConj (hv _) (isProjMat_half u.1)
  exact ⟨p, hp, v, hv, hv0, hvm, hpf⟩

/-! ### 5. Sign relations for complex conjugation across the six-term sequence -/

private lemma k0Conj_comm_pull {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {φ : OnePoint Y₁ → OnePoint Y₂} (hφ : Continuous φ)
    {f : K0 Y₂ →+ K0 Y₁} (hf : IsK0Pull φ f) (x : K0 Y₂) :
    k0Conj Y₁ (f x) = f (k0Conj Y₂ x) := by
  obtain ⟨F, hFx, hFmk⟩ := hf
  have hFcomm : (k0PlusConj Y₁).comp F = F.comp (k0PlusConj Y₂) :=
    k0Plus_hom_ext fun a => by
      change k0PlusConj Y₁ (F (k0PlusMk a)) = F (k0PlusMk (projConj a))
      rw [hFmk a (a.2.1.continuous.comp hφ),
        hFmk (projConj a) ((projConj a).2.1.continuous.comp hφ), k0PlusConj_mk]
      rfl
  apply Subtype.ext
  change k0PlusConj Y₁ (f x).1 = (f (k0Conj Y₂ x)).1
  rw [hFx x, hFx (k0Conj Y₂ x)]
  exact DFunLike.congr_fun hFcomm x.1

private lemma k1Conj_comm_pull {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {φ : OnePoint Y₁ → OnePoint Y₂} (hφ : Continuous φ) (hφ0 : φ OnePoint.infty = OnePoint.infty)
    {f : K1 Y₂ →+ K1 Y₁} (hf : IsK1Pull φ f) (x : K1 Y₂) :
    k1Conj Y₁ (f x) = f (k1Conj Y₂ x) := by
  have hcomm : (k1Conj Y₁).comp f = f.comp (k1Conj Y₂) :=
    k1_hom_ext fun a => by
      change k1Conj Y₁ (f (k1Mk a)) = f (k1Mk (unitConj a))
      have ha0 : a.2.1 (φ OnePoint.infty) = 1 := by rw [hφ0]; exact a.2.2.2
      have hca0 : (unitConj a).2.1 (φ OnePoint.infty) = 1 := by
        rw [hφ0]; exact (unitConj a).2.2.2
      rw [hf a (a.2.1.continuous.comp hφ) ha0,
        hf (unitConj a) ((unitConj a).2.1.continuous.comp hφ) hca0, k1Conj_mk]
      rfl
  exact DFunLike.congr_fun hcomm x

private lemma k1Conj_anticomm_exp {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {A : Set X} (hA : IsClosed A)
    {d₀ : K0 A →+ K1 (OpenCompl A)} (hd₀ : IsExpConnecting A d₀) (x : K0 A) :
    k1Conj (OpenCompl A) (d₀ x) = -d₀ (k0Conj A x) := by
  obtain ⟨D, hDx, hDmk⟩ := hd₀
  have hDanti : (k1Conj (OpenCompl A)).comp D = (-D).comp (k0PlusConj A) :=
    k0Plus_hom_ext fun p => by
      obtain ⟨g, hg, hg0, a, hsa, hap, hgf⟩ := exists_exp_lift hA p
      let gu : UnitObj (OpenCompl A) := ⟨p.1, g, hg, hg0⟩
      let g' : UnitObj (OpenCompl A) := unitAdj (unitConj gu)
      let a' : MatMap X p.1 :=
        ⟨matConj ∘ a, (matConj_continuous p.1).comp a.continuous⟩
      have hsa' : ∀ z, (a' z).conjTranspose = a' z := fun z => by
        change (matConj (a z)).conjTranspose = matConj (a z)
        rw [← matConj_conjTranspose, hsa z]
      have hap' : ∀ w : OnePoint A, a' (inclOnePoint A w) = (projConj p).2.1 w := fun w => by
        change matConj (a (inclOnePoint A w)) = matConj (p.2.1 w)
        rw [hap w]
      have hgf' : ∀ z : OnePoint X, g'.2.1 (collapseOnePoint A z) =
          NormedSpace.exp (((2 * Real.pi : ℝ) * Complex.I) • a' z) := fun z => by
        let c : ℂ := (2 * Real.pi : ℝ) * Complex.I
        have hsc : star c = -c := by simp [c]
        change (matConj (g (collapseOnePoint A z))).conjTranspose =
          NormedSpace.exp (c • matConj (a z))
        rw [hgf z, matConj_exp, matConj_smul, hsc, ← Matrix.exp_conjTranspose,
          Matrix.conjTranspose_smul, show (matConj (a z)).conjTranspose = matConj (a z) from hsa' z,
          star_neg, hsc, neg_neg]
      have h1 : D (k0PlusMk p) = -k1Mk gu := hDmk p g hg hg0 a hsa hap hgf
      have h2 : D (k0PlusMk (projConj p)) = -k1Mk g' :=
        hDmk (projConj p) g'.2.1 g'.2.2.1 g'.2.2.2 a' hsa' hap' hgf'
      change k1Conj (OpenCompl A) (D (k0PlusMk p)) = -D (k0PlusMk (projConj p))
      rw [h1, h2, map_neg, k1Conj_mk, show g' = unitAdj (unitConj gu) from rfl,
        k1Mk_unitAdj, neg_neg]
  rw [hDx x, hDx (k0Conj A x)]
  exact DFunLike.congr_fun hDanti x.1

private lemma k0Conj_comm_index {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {A : Set X} (hA : IsClosed A)
    {d₁ : K1 A →+ K0 (OpenCompl A)} (hd₁ : IsIndexConnecting A d₁) (x : K1 A) :
    k0Conj (OpenCompl A) (d₁ x) = d₁ (k1Conj A x) := by
  have hcomm : (k0Conj (OpenCompl A)).comp d₁ = d₁.comp (k1Conj A) :=
    k1_hom_ext fun u => by
      obtain ⟨p, hp, v, hv, hv0, hvm, hpf⟩ := exists_index_lift hA u
      let N : ℕ := u.1 + u.1
      let E : Matrix (Fin N) (Fin N) ℂ :=
        blockMat (1 : Matrix (Fin u.1) (Fin u.1) ℂ) (0 : Matrix (Fin u.1) (Fin u.1) ℂ)
      have hEconj : matConj E = E := by
        simp [E, matConj_blockMat, matConj_one, matConj_zero]
      let p' : MatMap (OpenCompl A) N :=
        ⟨matConj ∘ p, (matConj_continuous N).comp p.continuous⟩
      let v' : MatMap X N :=
        ⟨matConj ∘ v, (matConj_continuous N).comp v.continuous⟩
      have h1 := hd₁ u p hp (fun _ => isProjMat_half u.1) v hv hv0 hvm hpf
      have h2 := hd₁ (unitConj u) p' (fun y => isProjMat_matConj (hp y))
        (fun _ => isProjMat_half u.1) v'
        (fun z => isUnitMat_matConj (hv z))
        (by change matConj (v OnePoint.infty) = 1; rw [hv0, matConj_one])
        (fun w => by
          change matConj (v (inclOnePoint A w)) =
            blockMat (matConj (u.2.1 w)) (matConj (u.2.1 w)).conjTranspose
          rw [hvm w, matConj_blockMat, matConj_conjTranspose])
        (fun z => by
          change matConj (p (collapseOnePoint A z)) =
            matConj (v z) * E * (matConj (v z)).conjTranspose
          rw [hpf z, matConj_mul, matConj_mul, hEconj, matConj_conjTranspose])
      apply Subtype.ext
      change k0PlusConj (OpenCompl A) (d₁ (k1Mk u)).1 = (d₁ (k1Mk (unitConj u))).1
      rw [h1, h2, map_sub, k0PlusConj_mk, k0PlusConj_mk]
      congr 1
      have heeq : projConj ⟨N, ContinuousMap.const (OnePoint (OpenCompl A)) E,
          fun _ => isProjMat_half u.1⟩ =
          ⟨N, ContinuousMap.const (OnePoint (OpenCompl A)) E,
            fun _ => isProjMat_half u.1⟩ :=
        Sigma.ext rfl (heq_of_eq (Subtype.ext (ContinuousMap.ext fun _ => hEconj)))
      exact congrArg k0PlusMk heeq
  exact DFunLike.congr_fun hcomm x

/-! ### 6. The `ℤ/9ℤ` multiplication-by-`3` six-term exact sequence and disproof -/

private def mulThreeHom : ZMod 9 →+ ZMod 9 where
  toFun x := (3 : ZMod 9) * x
  map_zero' := mul_zero _
  map_add' := mul_add _

private lemma exact_mulThree : Function.Exact mulThreeHom mulThreeHom := by
  intro x
  change (3 : ZMod 9) * x = 0 ↔ ∃ y : ZMod 9, (3 : ZMod 9) * y = x
  have h3val : ((3 : ZMod 9)).val = 3 := rfl
  have hxlt : x.val < 9 := ZMod.val_lt x
  constructor
  · intro hx
    have h0 : (3 * x.val) % 9 = 0 := by
      have := congrArg ZMod.val hx
      rwa [ZMod.val_mul, h3val, ZMod.val_zero] at this
    refine ⟨((x.val / 3 : ℕ) : ZMod 9), ?_⟩
    have heq : 3 * (x.val / 3) = x.val := by omega
    calc (3 : ZMod 9) * ((x.val / 3 : ℕ) : ZMod 9)
        = ((3 * (x.val / 3) : ℕ) : ZMod 9) := by push_cast; rfl
      _ = ((x.val : ℕ) : ZMod 9) := by rw [heq]
      _ = x := ZMod.natCast_zmod_val x
  · rintro ⟨y, rfl⟩
    rw [← mul_assoc]
    have h9 : (3 : ZMod 9) * 3 = 0 := by
      change ((9 : ℕ) : ZMod 9) = 0
      exact ZMod.natCast_self 9
    rw [h9, zero_mul]

private lemma transport_invol {M : Type*} [AddCommGroup M]
    (e : M ≃+ ZMod 9) (τ : M →+ M) (hτ : ∀ x, τ (τ x) = x) :
    let T : ZMod 9 →+ ZMod 9 := (e.toAddMonoidHom.comp τ).comp e.symm.toAddMonoidHom
    (T 1).val * (T 1).val % 9 = 1 := by
  intro T
  have hT1 : ∀ z : ZMod 9, T z = T 1 * z := fun z => by
    have hz := map_nsmul T z.val (1 : ZMod 9)
    rwa [nsmul_one, ZMod.natCast_zmod_val, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hz
  have h1 : T 1 * T 1 = 1 := by
    calc T 1 * T 1 = T (T 1) := (hT1 (T 1)).symm
      _ = e (τ (e.symm (e (τ (e.symm 1))))) := rfl
      _ = 1 := by rw [AddEquiv.symm_apply_apply, hτ, AddEquiv.apply_symm_apply]
  have hv := congrArg ZMod.val h1
  rwa [ZMod.val_mul] at hv

private lemma comm_mod3 (T₁ T₂ : ZMod 9 →+ ZMod 9)
    (h : ∀ z : ZMod 9, T₂ (mulThreeHom z) = mulThreeHom (T₁ z)) :
    (T₂ 1).val % 3 = (T₁ 1).val % 3 := by
  have h3val : ((3 : ZMod 9)).val = 3 := rfl
  have heq : (3 : ZMod 9) * T₂ 1 = (3 : ZMod 9) * T₁ 1 := by
    have h1 := h 1
    change T₂ ((3 : ℕ) • (1 : ZMod 9)) = (3 : ZMod 9) * T₁ 1 at h1
    rwa [map_nsmul, nsmul_eq_mul] at h1
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_mul, ZMod.val_mul, h3val] at hv
  omega

private lemma anticomm_mod3 (T₁ T₂ : ZMod 9 →+ ZMod 9)
    (h : ∀ z : ZMod 9, T₂ (mulThreeHom z) = -mulThreeHom (T₁ z)) :
    ((T₂ 1).val + (T₁ 1).val) % 3 = 0 := by
  have h3val : ((3 : ZMod 9)).val = 3 := rfl
  have heq : (3 : ZMod 9) * (T₂ 1 + T₁ 1) = 0 := by
    have h1 := h 1
    change T₂ ((3 : ℕ) • (1 : ZMod 9)) = -((3 : ZMod 9) * T₁ 1) at h1
    rw [map_nsmul, nsmul_eq_mul] at h1
    rw [mul_add]
    exact add_eq_zero_iff_eq_neg.mpr h1
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_mul, ZMod.val_add, h3val, ZMod.val_zero] at hv
  omega

end Z_mo_56267

open Z_mo_56267

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56267.main) := by
  intro hmain
  have hexact : IsExactSixTerm mulThreeHom mulThreeHom mulThreeHom
      mulThreeHom mulThreeHom mulThreeHom :=
    ⟨exact_mulThree, exact_mulThree, exact_mulThree,
     exact_mulThree, exact_mulThree, exact_mulThree⟩
  obtain ⟨X, tX, hLC, hT2, _, A, hA,
    j₀, q₀, d₀, j₁, q₁, d₁, eG, eH, eI, eJ, eK, eL,
    hj₀, hq₀, hd₀, hj₁, hq₁, hd₁,
    hcGH, hcHI, hcIJ, hcJK, hcKL, hcLG⟩ :=
    hmain (ZMod 9) (ZMod 9) (ZMod 9) (ZMod 9) (ZMod 9) (ZMod 9)
      mulThreeHom mulThreeHom mulThreeHom mulThreeHom mulThreeHom mulThreeHom hexact
  let TG : ZMod 9 →+ ZMod 9 :=
    (eG.toAddMonoidHom.comp (k0Conj (OpenCompl A))).comp eG.symm.toAddMonoidHom
  let TH : ZMod 9 →+ ZMod 9 :=
    (eH.toAddMonoidHom.comp (k0Conj X)).comp eH.symm.toAddMonoidHom
  let TI : ZMod 9 →+ ZMod 9 :=
    (eI.toAddMonoidHom.comp (k0Conj A)).comp eI.symm.toAddMonoidHom
  let TJ : ZMod 9 →+ ZMod 9 :=
    (eJ.toAddMonoidHom.comp (k1Conj (OpenCompl A))).comp eJ.symm.toAddMonoidHom
  let TK : ZMod 9 →+ ZMod 9 :=
    (eK.toAddMonoidHom.comp (k1Conj X)).comp eK.symm.toAddMonoidHom
  let TL : ZMod 9 →+ ZMod 9 :=
    (eL.toAddMonoidHom.comp (k1Conj A)).comp eL.symm.toAddMonoidHom
  have hGsq : (TG 1).val * (TG 1).val % 9 = 1 :=
    transport_invol eG (k0Conj (OpenCompl A)) k0Conj_invol
  have h1 : (TH 1).val % 3 = (TG 1).val % 3 := comm_mod3 TG TH fun z => by
    change eH (k0Conj X (eH.symm (mulThreeHom z))) =
      mulThreeHom (eG (k0Conj (OpenCompl A) (eG.symm z)))
    rw [← eG.apply_symm_apply z, ← hcGH, eH.symm_apply_apply,
      k0Conj_comm_pull (collapseOnePoint_continuous hA) hj₀, hcGH, eG.symm_apply_apply]
  have h2 : (TI 1).val % 3 = (TH 1).val % 3 := comm_mod3 TH TI fun z => by
    change eI (k0Conj A (eI.symm (mulThreeHom z))) = mulThreeHom (eH (k0Conj X (eH.symm z)))
    rw [← eH.apply_symm_apply z, ← hcHI, eI.symm_apply_apply,
      k0Conj_comm_pull (inclOnePoint_continuous hA) hq₀, hcHI, eH.symm_apply_apply]
  have h3 : ((TJ 1).val + (TI 1).val) % 3 = 0 := anticomm_mod3 TI TJ fun z => by
    change eJ (k1Conj (OpenCompl A) (eJ.symm (mulThreeHom z))) =
      -mulThreeHom (eI (k0Conj A (eI.symm z)))
    rw [← eI.apply_symm_apply z, ← hcIJ, eJ.symm_apply_apply,
      k1Conj_anticomm_exp hA hd₀, map_neg, hcIJ, eI.symm_apply_apply]
  have h4 : (TK 1).val % 3 = (TJ 1).val % 3 := comm_mod3 TJ TK fun z => by
    change eK (k1Conj X (eK.symm (mulThreeHom z))) =
      mulThreeHom (eJ (k1Conj (OpenCompl A) (eJ.symm z)))
    rw [← eJ.apply_symm_apply z, ← hcJK, eK.symm_apply_apply,
      k1Conj_comm_pull (collapseOnePoint_continuous hA) rfl hj₁, hcJK, eJ.symm_apply_apply]
  have h5 : (TL 1).val % 3 = (TK 1).val % 3 := comm_mod3 TK TL fun z => by
    change eL (k1Conj A (eL.symm (mulThreeHom z))) = mulThreeHom (eK (k1Conj X (eK.symm z)))
    rw [← eK.apply_symm_apply z, ← hcKL, eL.symm_apply_apply,
      k1Conj_comm_pull (inclOnePoint_continuous hA) rfl hq₁, hcKL, eK.symm_apply_apply]
  have h6 : (TG 1).val % 3 = (TL 1).val % 3 := comm_mod3 TL TG fun z => by
    change eG (k0Conj (OpenCompl A) (eG.symm (mulThreeHom z))) =
      mulThreeHom (eL (k1Conj A (eL.symm z)))
    rw [← eL.apply_symm_apply z, ← hcLG, eG.symm_apply_apply,
      k0Conj_comm_index hA hd₁, hcLG, eL.symm_apply_apply]
  have hmod3 : (TG 1).val % 3 = 0 := by omega
  have hlt : (TG 1).val < 9 := ZMod.val_lt (TG 1)
  have hcases : (TG 1).val = 0 ∨ (TG 1).val = 3 ∨ (TG 1).val = 6 := by omega
  rcases hcases with hc | hc | hc <;> rw [hc] at hGsq <;> omega

end
