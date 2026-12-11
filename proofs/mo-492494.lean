import OMAStatements.S_mo_492494

/-
Crux. For every n k : ℕ and all a b : Fin k → ℕ → ZMod 2, if for every
i j : Fin n the sum over l : Fin k of a l i.val * b l j.val is
(if i = j then 1 else 0), then n ≤ 2 ^ k.
-/

section

open CategoryTheory Opposite
open scoped BigOperators TensorProduct

open OMA.S_mo_492494

universe u

private lemma diagonal_bound (n k : ℕ) (a b : Fin k → ℕ → ZMod 2)
    (h : ∀ i j : Fin n, (∑ l, a l i.val * b l j.val) = if i = j then 1 else 0) :
    n ≤ 2 ^ k := by
  classical
  let sig : Fin n → (Fin k → ZMod 2) := fun i l ↦ a l i.val
  have hinj : Function.Injective sig := by
    intro i j hij
    by_contra hne
    have hs : (∑ l, a l i.val * b l i.val) = ∑ l, a l j.val * b l i.val :=
      Finset.sum_congr rfl fun l _ ↦ congrArg (· * b l i.val) (congrFun hij l)
    rw [h i i, h j i, if_pos rfl, if_neg (Ne.symm hne)] at hs
    exact one_ne_zero hs
  simpa using Fintype.card_le_of_injective sig hinj

-- Both factors are groups of binary sequences with the indiscrete topology.
private abbrev G := ULift.{u + 1} (ℕ → ZMod 2)
private abbrev T := G.{u} ⊗[Integers.{u}] G.{u}

local instance : TopologicalSpace G.{u} := ⊤
local instance : IndiscreteTopology G.{u} := ⟨rfl⟩
local instance : IsTopologicalAddGroup G.{u} := (⊤ : AddGroupTopology G.{u}).toIsTopologicalAddGroup

private noncomputable def entry (i j : ℕ) : T.{u} →ₗ[Integers.{u}] ZMod 2 :=
  TensorProduct.lift <| LinearMap.mk₂ Integers.{u} (fun x y : G.{u} ↦ x.down i * y.down j)
    (by
      intro x₁ x₂ y
      change (x₁.down i + x₂.down i) * y.down j = _
      exact add_mul ..)
    (by
      intro r x y
      change (r.down • x.down i) * y.down j = r.down • (x.down i * y.down j)
      simp only [zsmul_eq_mul, mul_assoc])
    (by
      intro x y₁ y₂
      change x.down i * (y₁.down j + y₂.down j) = _
      exact mul_add ..)
    (by
      intro r x y
      change x.down i * (r.down • y.down j) = r.down • (x.down i * y.down j)
      simp only [zsmul_eq_mul, mul_left_comm])

private lemma entry_tmul (i j : ℕ) (x y : G.{u}) :
    entry.{u} i j (x ⊗ₜ[Integers.{u}] y) = x.down i * y.down j := rfl

private def basisVector (i : ℕ) : G.{u} := ⟨fun j ↦ if j = i then 1 else 0⟩

private noncomputable def diagonal (n : ℕ) : T.{u} :=
  ∑ i ∈ Finset.range n, basisVector.{u} i ⊗ₜ[Integers.{u}] basisVector.{u} i

private lemma entry_diagonal (n : ℕ) (i j : Fin n) :
    entry.{u} i.val j.val (diagonal.{u} n) = if i = j then 1 else 0 := by
  classical
  rw [diagonal, map_sum, Finset.sum_eq_single i.val]
  · have h : (i.val = j.val) ↔ i = j := Fin.ext_iff.symm
    simp [entry_tmul, basisVector, eq_comm, h]
  · intro k hk hki
    simp [entry_tmul, basisVector, Ne.symm hki]
  · exact fun hi ↦ (hi (Finset.mem_range.mpr i.isLt)).elim

private lemma diagonal_tensor_bound (n k : ℕ) (a b : Fin k → G.{u})
    (h : (∑ l, a l ⊗ₜ[Integers.{u}] b l) = diagonal.{u} n) : n ≤ 2 ^ k := by
  apply diagonal_bound n k (fun l ↦ (a l).down) (fun l ↦ (b l).down)
  intro i j
  simpa only [map_sum, entry_tmul, entry_diagonal] using congrArg (entry.{u} i.val j.val) h

private abbrev Test := CompHaus.of (OnePoint (ULift.{u} ℕ))

local instance : TopologicalSpace T.{u} := (projectiveTopology G.{u} G.{u}).toTopologicalSpace
local instance : IsTopologicalAddGroup T.{u} :=
  (projectiveTopology G.{u} G.{u}).toIsTopologicalAddGroup

-- Inseparability from zero persists under addition and holds for every pure tensor.
local instance : IndiscreteTopology T.{u} := by
  have hzero (z : T.{u}) : Inseparable z 0 := by
    induction z using TensorProduct.induction_on with
    | zero => exact Inseparable.rfl
    | tmul x y =>
      have hp : Continuous (pureTensor (X := G.{u}) (Y := G.{u})) :=
        AddGroupTopology.coinduced_continuous _
      simpa only [pureTensor, TensorProduct.zero_tmul] using
        (Inseparable.all (x, y) ((0 : G.{u}), (0 : G.{u}))).map hp
    | add x y hx hy =>
      simpa only [add_zero] using (hx.prod hy).map continuous_add
  exact IndiscreteTopology.of_forall_inseparable fun x y ↦ (hzero x).trans (hzero y).symm

-- The one-point compactification provides a compact test carrying all diagonal sizes.
private noncomputable def unboundedSection : C(Test.{u}, T.{u}) :=
  ⟨OnePoint.rec 0 (fun n : ULift.{u} ℕ ↦ diagonal.{u} n.down), continuous_of_indiscreteTopology⟩

private lemma app_sum (S : CompHaus.{u}) (k : ℕ) (a b : Fin k → C(S, G.{u})) (s : S) :
    (fun f : C(S, T.{u}) ↦ f s)
      ((presheafComparison G.{u} G.{u}).app (op S) (∑ l, a l ⊗ₜ[Integers.{u}] b l)) =
      ∑ l, a l s ⊗ₜ[Integers.{u}] b l s := by
  change (TensorProduct.lift (sectionPairing G.{u} G.{u} S)
    (∑ l, a l ⊗ₜ[Integers.{u}] b l)) s = _
  simp only [map_sum, TensorProduct.lift.tmul, ContinuousMap.coe_sum, Finset.sum_apply]
  rfl

private lemma locally_surjective_of_comparison_iso [IsIso (comparison G.{u} G.{u})] :
    Presheaf.IsLocallySurjective TopologyOfTests.{u} (presheafComparison G.{u} G.{u}) := by
  have fac :
      toSheafify TopologyOfTests.{u} (presheafTensor (continuousSections G.{u}) (continuousSections G.{u})) ≫
        (comparison G.{u} G.{u}).hom = presheafComparison G.{u} G.{u} :=
    toSheafify_sheafifyLift _ _ (projectiveCondensation G.{u} G.{u}).property
  rw [← fac]
  haveI : IsIso (comparison G.{u} G.{u}).hom := by
    change IsIso ((sheafToPresheaf TopologyOfTests.{u} (ModuleCat.{u + 1} Integers.{u})).map
      (comparison G.{u} G.{u}))
    infer_instance
  infer_instance

private lemma comparison_not_iso : ¬ IsIso (comparison G.{u} G.{u}) := by
  classical
  intro h
  haveI : Presheaf.IsLocallySurjective TopologyOfTests.{u} (presheafComparison G.{u} G.{u}) :=
    locally_surjective_of_comparison_iso
  have hcover := Presheaf.imageSieve_mem TopologyOfTests.{u} (presheafComparison G.{u} G.{u})
    (U := op Test.{u}) unboundedSection.{u}
  obtain ⟨α, hα, Y, π, hep, hlocal⟩ :=
    (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily _).mp hcover
  letI : Fintype α := Fintype.ofFinite α
  have hsurjective := ((CompHaus.effectiveEpiFamily_tfae Y π).out 0 2).mp hep
  have hlifts (a : α) : ∃ t : C(Y a, G) ⊗[Integers] C(Y a, G),
      (presheafComparison G G).app (op (Y a)) t =
        (projectiveCondensation G G).obj.map (π a).op unboundedSection := hlocal a
  choose t ht using hlifts
  choose k x y hxy using fun a ↦ TensorProduct.exists_sum_tmul_eq (t a)
  -- Each of the finitely many local lifts contributes one bound.
  let N := Finset.univ.sup k
  let p : Test.{u} := (↑(⟨2 ^ N + 1⟩ : ULift.{u} ℕ) : OnePoint (ULift.{u} ℕ))
  obtain ⟨a, s, hs⟩ := hsurjective p
  have hv := congrArg (fun f : C(Y a, T) ↦ f s) (ht a)
  rw [hxy a] at hv
  change (fun f : C(Y a, T.{u}) ↦ f s) ((presheafComparison G.{u} G.{u}).app (op (Y a))
    (∑ l, x a l ⊗ₜ[Integers.{u}] y a l)) = unboundedSection.{u} (π a s) at hv
  rw [app_sum, hs] at hv
  have hle : k a ≤ N := Finset.le_sup (Finset.mem_univ a)
  have hbad : 2 ^ N + 1 ≤ 2 ^ N :=
    (diagonal_tensor_bound _ _ (fun l ↦ x a l s) (fun l ↦ y a l s) hv).trans
      (Nat.pow_le_pow_right (by decide) hle)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492494.main) := by
  intro h
  exact comparison_not_iso (h G G)

end
