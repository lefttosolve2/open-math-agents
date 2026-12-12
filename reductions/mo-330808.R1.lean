import OMAStatements.S_mo_330808

-- Credit: @para1lel

namespace OMA.R_mo_330808_R1

open Set OMA.S_mo_330808

private theorem selectFromDiscreteLayers {Y : Type} [TopologicalSpace Y]
    (A : ℕ → Set Y) (hA : ∀ m, DiscreteTopology (A m)) (hDense : Dense (⋃ m, A m))
    (hApprox : ∀ (T : Set Y), DiscreteTopology T →
      ∀ D : ℕ → Set Y, (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set Y, (∀ n, F n ⊆ D n ∧ DiscreteTopology (F n)) ∧
          T ⊆ closure (⋃ n, F n)) : IsDSeparable Y := by
  classical
  intro D hD
  have hLayer (m : ℕ) : ∃ F : ℕ → Set Y,
      (∀ n, F n ⊆ D (Nat.pair m n) ∧ DiscreteTopology (F n)) ∧
        A m ⊆ closure (⋃ n, F n) :=
    hApprox (A m) (hA m) (fun n => D (Nat.pair m n)) (fun n => hD _)
  choose F hF hClosure using hLayer
  let E (n : ℕ) : Set Y := F (Nat.unpair n).1 (Nat.unpair n).2
  refine ⟨E, ?_, ?_⟩
  · intro n
    simpa only [E, Nat.pair_unpair] using hF (Nat.unpair n).1 (Nat.unpair n).2
  · have hSubset : (⋃ m, A m) ⊆ closure (⋃ n, E n) := by
      intro y hy
      obtain ⟨m, hm⟩ := mem_iUnion.mp hy
      apply closure_mono _ (hClosure m hm)
      intro z hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨Nat.pair m n, by simpa only [E, Nat.unpair_pair] using hn⟩
    intro y
    exact closure_minimal hSubset isClosed_closure (hDense y)

/-- Moore's existence theorem for an L-space with a d-separable square. -/
def H1 : Prop :=
  ∃ (X : Type) (t : TopologicalSpace X),
    letI : TopologicalSpace X := t
    RegularSpace X ∧ (∀ S : Set X, IsLindelof S) ∧ ¬ TopologicalSpace.SeparableSpace X ∧
      ∃ A : ℕ → Set (X × X), (∀ n, DiscreteTopology (A n)) ∧ Dense (⋃ n, A n)

/-- In a d-separable square of an L-space, a discrete subset can be covered
by the closure of discrete selections from a given sequence of dense sets. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [RegularSpace X],
    (∀ S : Set X, IsLindelof S) → ¬ TopologicalSpace.SeparableSpace X →
    (∃ A : ℕ → Set (X × X), (∀ n, DiscreteTopology (A n)) ∧ Dense (⋃ n, A n)) →
    ∀ (T : Set (X × X)), DiscreteTopology T →
      ∀ D : ℕ → Set (X × X), (∀ n, Dense (D n)) →
        ∃ F : ℕ → Set (X × X), (∀ n, F n ⊆ D n ∧ DiscreteTopology (F n)) ∧
          T ⊆ closure (⋃ n, F n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_330808.main := by
  rintro ⟨X, t, hReg, hLind, hNonsep, A, hA, hDense⟩ hApprox
  let _ := t
  let _ := hReg
  exact ⟨X, t, hReg, hLind, hNonsep,
    selectFromDiscreteLayers A hA hDense (hApprox X hLind hNonsep ⟨A, hA, hDense⟩)⟩

end OMA.R_mo_330808_R1
