import OMAStatements.S_mo_383304
import Mathlib

open Set Filter OMA.S_mo_383304
open scoped Topology

private theorem finite_support_iff {G : Type} [Zero G] [TopologicalSpace G] [DiscreteTopology G]
    (f : ℕ → G) : (Function.support f).Finite ↔ Tendsto f atTop (𝓝 0) := by
  rw [nhds_discrete, tendsto_pure, eventually_atTop]
  constructor
  · intro hf
    let s := hf.toFinset
    refine ⟨s.sup id + 1, fun n hn => ?_⟩
    by_contra he
    have hmem : n ∈ s := hf.mem_toFinset.mpr he
    have hle : n ≤ s.sup id := Finset.le_sup (f := id) hmem
    omega
  · rintro ⟨N, hN⟩
    refine (finite_lt_nat N).subset ?_
    intro n hn
    by_contra! he
    exact hn (hN n (Nat.le_of_not_gt he))

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  classical
  let columns (a : nullSequences G) (i : ℕ) : ℕ →₀ G :=
    Finsupp.ofSupportFinite (fun n => a.val n i) <|
      (finite_support_iff _).2 ((tendsto_pi_nhds.mp a.property) i)
  let rows (a : ℕ → ℕ →₀ G) : nullSequences G :=
    ⟨fun n i => a i n, tendsto_pi_nhds.mpr fun i =>
      (finite_support_iff _).1 (Finsupp.hasFiniteSupport (a i))⟩
  exact ⟨{ toFun := columns
           invFun := rows
           left_inv := fun _ => Subtype.ext rfl
           right_inv := by intro a; funext i; ext n; rfl
           map_add' := by intro a b; funext i; ext n; rfl }⟩
