import OMAStatements.S_arxiv_1810_02015
import Mathlib

open OMA.S_arxiv_1810_02015

namespace OMA.Aux1810

noncomputable section

abbrev U := PUnit.{1}

def P0 : @RootPairing Empty ℤ U U _ _ (AddCommGroup.toIntModule U) _ (AddCommGroup.toIntModule U) :=
  { toLinearMap := 0
    isPerfPair_toLinearMap :=
      { bijective_left := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
        bijective_right := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ }
    root := ⟨fun i => i.elim, fun i => i.elim⟩
    coroot := ⟨fun i => i.elim, fun i => i.elim⟩
    root_coroot_two := fun i => i.elim
    reflectionPerm := fun i => i.elim
    reflectionPerm_root := fun i => i.elim
    reflectionPerm_coroot := fun i => i.elim }

instance instRed : P0.IsReduced := ⟨fun i => i.elim⟩

def B0 : P0.Base :=
  { support := ∅
    linearIndepOn_root := by simp
    linearIndepOn_coroot := by simp
    root_mem_or_neg_mem := fun i => i.elim
    coroot_mem_or_neg_mem := fun i => i.elim }

instance wsub : Subsingleton P0.weylGroup := by
  have h : P0.weylGroup = ⊥ := by
    unfold RootPairing.weylGroup
    rw [Set.range_eq_empty, Subgroup.closure_empty]
  rw [h]
  infer_instance

instance iu : Unique (ExtendedWeyl P0) := ⟨⟨WeylOne P0⟩, fun _ => Subsingleton.elim _ _⟩

theorem len0 (x : ExtendedWeyl P0) : Length P0 B0 x = 0 := by
  simp [Length]

theorem one_coeff (n : ℤ) : (1 : Coeff).coeff n = if n = 0 then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [eq_comm]

theorem toSeries_one : toSeries (1 : Coeff) = 1 := by
  ext n
  simp [toSeries, HahnSeries.ofSuppBddBelow, one_coeff, HahnSeries.coeff_one]

def D0 : HeckeDatum P0 B0 Coeff :=
  { T := Module.Basis.singleton _ _
    Tunit := fun _ => 1
    Tunit_eq := fun x => by simp [Module.Basis.singleton_apply]
    T_identity := by simp [Module.Basis.singleton_apply]
    T_mul := fun x y _ => by simp [Module.Basis.singleton_apply]
    T_quadratic := fun s hs => by
      exfalso
      have h1 := hs.1
      rw [len0] at h1
      exact absurd h1 (by norm_num)
    kl := fun x => Finsupp.single x 1
    kl_diagonal := fun x => by simp
    kl_lower := fun x y hne => absurd (Subsingleton.elim y x) hne
    kl_bar := fun x => by simp [len0, Module.Basis.singleton_apply]
    C := Module.Basis.singleton _ _
    C_eq := fun x => by simp [len0, Module.Basis.singleton_apply, signed, sign]
    a := fun _ => 0
    a_def := fun z => by
      constructor
      · intro x y n hn
        have hn' : n ≠ 0 := by
          simp at hn
          omega
        simp [Module.Basis.singleton_apply, Module.Basis.singleton_repr, one_coeff, hn']
      · intro a _
        exact Nat.zero_le a }

theorem phi_one : phiCoordinate D0 (WeylOne P0) (WeylOne P0) = 1 := by
  unfold phiCoordinate
  rw [finsum_unique]
  have hd : Distinguished D0 (default : ExtendedWeyl P0) := by
    constructor
    · show ((Finsupp.single (WeylOne P0) (1 : Coeff)) (WeylOne P0)).coeff (-((0 : ℕ) : ℤ)) ≠ 0
      simp [one_coeff]
    · intro n hn
      show ((Finsupp.single (WeylOne P0) (1 : Coeff)) (WeylOne P0)).coeff n = 0
      have hn' : n ≠ 0 := by
        have h0 : -((0 : ℕ) : ℤ) < n := hn
        simp at h0
        omega
      simp [one_coeff, hn']
  rw [if_pos ⟨hd, rfl⟩]
  show (Module.Basis.singleton (ExtendedWeyl P0) Coeff).repr
    (Module.Basis.singleton (ExtendedWeyl P0) Coeff (WeylOne P0) *
      Module.Basis.singleton (ExtendedWeyl P0) Coeff default) (WeylOne P0) = 1
  simp [Module.Basis.singleton_apply, Module.Basis.singleton_repr]

end

end OMA.Aux1810

open OMA.Aux1810

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1810_02015.main) := by
  intro h
  obtain ⟨c, t, -, hsum, -, hreg, -⟩ := h P0 B0 D0 (Fintype.ofFinite _) (WeylOne P0)
  have h1 := hsum (WeylOne P0) 0
  rw [finsum_unique] at h1
  have hdef : (default : ExtendedWeyl P0) = WeylOne P0 := rfl
  rw [hdef, phi_one, toSeries_one, mul_one] at h1
  simp at h1
  have h2 := (hreg (WeylOne P0)).2 0
  rw [h1] at h2
  norm_num at h2
