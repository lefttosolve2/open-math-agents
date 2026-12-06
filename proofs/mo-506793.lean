import OMAStatements.S_mo_506793
import Mathlib

open OMA.S_mo_506793
open scoped Manifold ContDiff

private abbrev E0 := EuclideanSpace ℝ (Fin 0)

private def G4 := Multiplicative (ZMod 4)

private instance : Group G4 := inferInstanceAs (Group (Multiplicative (ZMod 4)))
private instance : TopologicalSpace G4 := ⊥
private instance : DiscreteTopology G4 := ⟨rfl⟩
private instance : Finite G4 := inferInstanceAs (Finite (ZMod 4))

private def chartG4 (a : G4) : OpenPartialHomeomorph G4 E0 where
  toFun _ := 0
  invFun _ := a
  source := {a}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_singleton _
  left_inv' _ hx := (Set.mem_singleton_iff.mp hx).symm
  right_inv' x _ := Subsingleton.elim 0 x
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuous_of_discreteTopology.continuousOn
  continuousOn_invFun := continuous_const.continuousOn

private instance : ChartedSpace E0 G4 where
  atlas := Set.range chartG4
  chartAt := chartG4
  mem_chart_source a := Set.mem_singleton a
  chart_mem_atlas a := ⟨a, rfl⟩

private instance : HasGroupoid G4 (contDiffGroupoid ∞ (𝓡 0)) where
  compatible := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x _
      exact contDiffWithinAt_const.congr (fun y _ => Subsingleton.elim _ 0) (Subsingleton.elim _ 0)
    · intro x _
      exact contDiffWithinAt_const.congr (fun y _ => Subsingleton.elim _ 0) (Subsingleton.elim _ 0)

private instance : IsManifold (𝓡 0) ∞ G4 := ⟨⟩

private instance : ContMDiffMul (𝓡 0) ∞ G4 where
  contMDiff_mul := by
    intro p
    refine ⟨continuous_of_discreteTopology.continuousAt.continuousWithinAt, ?_⟩
    exact contDiffWithinAt_const.congr (fun y _ => Subsingleton.elim _ 0) (Subsingleton.elim _ 0)

private instance : LieGroup (𝓡 0) ∞ G4 where
  contMDiff_inv := by
    intro a
    refine ⟨continuous_of_discreteTopology.continuousAt.continuousWithinAt, ?_⟩
    exact contDiffWithinAt_const.congr (fun y _ => Subsingleton.elim _ 0) (Subsingleton.elim _ 0)

private def kleinEquiv' : G4 ≃ Multiplicative (ZMod 2 × ZMod 2) where
  toFun x :=
    match (Multiplicative.toAdd x).val with
    | 0 => Multiplicative.ofAdd (0, 0)
    | 1 => Multiplicative.ofAdd (0, 1)
    | 2 => Multiplicative.ofAdd (1, 0)
    | _ => Multiplicative.ofAdd (1, 1)
  invFun y :=
    let p := Multiplicative.toAdd y
    Multiplicative.ofAdd ((2 * p.1.val + p.2.val : ℕ) : ZMod 4)
  left_inv x := by
    change Multiplicative.ofAdd _ = x
    have : ∀ a : ZMod 4,
        (match a.val with
          | 0 => ((2 * (0 : ZMod 2).val + (0 : ZMod 2).val : ℕ) : ZMod 4)
          | 1 => ((2 * (0 : ZMod 2).val + (1 : ZMod 2).val : ℕ) : ZMod 4)
          | 2 => ((2 * (1 : ZMod 2).val + (0 : ZMod 2).val : ℕ) : ZMod 4)
          | _ => ((2 * (1 : ZMod 2).val + (1 : ZMod 2).val : ℕ) : ZMod 4)) = a := by
      decide
    have h := this (Multiplicative.toAdd x)
    rcases hx : (Multiplicative.toAdd x).val with _ | _ | _ | _ | _ <;>
      simp [hx] at h ⊢ <;> exact (congrArg Multiplicative.ofAdd h).trans (ofAdd_toAdd x)
  right_inv y := by
    have : ∀ p : ZMod 2 × ZMod 2,
        (match (((2 * p.1.val + p.2.val : ℕ) : ZMod 4)).val with
          | 0 => ((0, 0) : ZMod 2 × ZMod 2)
          | 1 => (0, 1)
          | 2 => (1, 0)
          | _ => (1, 1)) = p := by
      decide
    have h := this (Multiplicative.toAdd y)
    rcases hy : (((2 * (Multiplicative.toAdd y).1.val + (Multiplicative.toAdd y).2.val : ℕ) : ZMod 4)).val
      with _ | _ | _ | _ | _ <;>
      simp [hy] at h ⊢ <;> exact (congrArg Multiplicative.ofAdd h).trans (ofAdd_toAdd y)

private def kleinLaw : ContinuousFamilyOfGroupLaws E0 G4 where
  mul _ a b := kleinEquiv'.symm (kleinEquiv' a * kleinEquiv' b)
  inv _ a := kleinEquiv'.symm (kleinEquiv' a)⁻¹
  one _ := kleinEquiv'.symm 1
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
  continuous_one := continuous_const
  mul_assoc _ a b c := by simp [mul_assoc]
  one_mul _ a := by simp
  mul_one _ a := by simp
  mul_left_inv _ a := by simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506793.main) := by
  intro hall
  obtain ⟨_, h, _, _, hiso⟩ := hall 0 0 G4 kleinLaw
  have hmul := (hiso 0).2.2
  have hone : h 0 (kleinLaw.one 0) = 1 := by
    have h1 := hmul (kleinLaw.one 0) (kleinLaw.one 0)
    rw [kleinLaw.one_mul] at h1
    exact mul_left_cancel (a := h 0 (kleinLaw.one 0)) (by rw [mul_one]; exact h1.symm)
  have hsq_klein : ∀ a : G4, kleinLaw.mul 0 a a = kleinLaw.one 0 := by
    intro a
    simp only [kleinLaw]
    congr 1
    have : ∀ p : ZMod 2 × ZMod 2, p + p = 0 := by decide
    have hadd := this (Multiplicative.toAdd (kleinEquiv' a))
    calc kleinEquiv' a * kleinEquiv' a
        = Multiplicative.ofAdd (Multiplicative.toAdd (kleinEquiv' a) +
            Multiplicative.toAdd (kleinEquiv' a)) := by simp
      _ = Multiplicative.ofAdd 0 := by rw [hadd]
      _ = 1 := rfl
  have hsq_all : ∀ y : G4, y * y = 1 := by
    intro y
    let a := (h 0).symm y
    have ha : h 0 a = y := (h 0).apply_symm_apply y
    calc y * y = h 0 a * h 0 a := by rw [ha]
      _ = h 0 (kleinLaw.mul 0 a a) := (hmul a a).symm
      _ = h 0 (kleinLaw.one 0) := by rw [hsq_klein a]
      _ = 1 := hone
  have h1 : (Multiplicative.ofAdd (1 : ZMod 4) : Multiplicative (ZMod 4)) *
      Multiplicative.ofAdd (1 : ZMod 4) = 1 :=
    hsq_all (Multiplicative.ofAdd (1 : ZMod 4))
  have h2 : (1 : ZMod 4) + 1 = 0 := by
    have := congrArg Multiplicative.toAdd h1
    simpa using this
  revert h2
  decide
