import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2

/-!
Trim the out-neighborhoods to a common size and restrict to a terminal strongly
connected component. Two disjoint sets of internal minimum outdegree two in
this component suffice: enlarge one maximally while keeping the other fixed.
Every remaining vertex outside the two sets has at most one out-neighbor in
the enlarged set, so it can join the other side.
-/

namespace OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2_H1_R1

open Finset Relation

private theorem terminal_component {V : Type} [Fintype V] [Nonempty V]
    (D : Digraph V) : ∃ S : Finset V, S.Nonempty ∧
    (∀ u ∈ S, ∀ v, D.Adj u v → v ∈ S) ∧
    (∀ u ∈ S, ∀ v ∈ S,
      ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D.Adj a b) u v) := by
  classical
  let reach (u : V) := univ.filter (ReflTransGen D.Adj u)
  have mem_reach (u v : V) : v ∈ reach u ↔ ReflTransGen D.Adj u v := by
    simp [reach]
  obtain ⟨r, _, hmin⟩ := exists_min_image (univ : Finset V) (fun u => (reach u).card)
    univ_nonempty
  have closed (u : V) (hu : u ∈ reach r) (v : V) (huv : D.Adj u v) : v ∈ reach r :=
    (mem_reach r v).mpr (((mem_reach r u).mp hu).tail huv)
  have to_reach {u v : V} (hu : u ∈ reach r) (huv : ReflTransGen D.Adj u v) :
      v ∈ reach r :=
    (mem_reach r v).mpr (((mem_reach r u).mp hu).trans huv)
  refine ⟨reach r, ⟨r, (mem_reach r r).mpr .refl⟩, closed, ?_⟩
  intro u hu v hv
  have hsub : reach u ⊆ reach r := fun w hw => to_reach hu ((mem_reach u w).mp hw)
  have heq := eq_of_subset_of_card_le hsub (hmin u (mem_univ u))
  have huv : ReflTransGen D.Adj u v := (mem_reach u v).mp (heq.symm ▸ hv)
  induction huv with
  | refl => exact .refl
  | @tail a b hua hab ih =>
    exact (ih (to_reach hu hua)).tail ⟨to_reach hu hua, hv, hab⟩

private theorem outdegree_mono {V : Type} {D E : Digraph V}
    [DecidableRel D.Adj] [DecidableRel E.Adj] {A B : Finset V} (hAB : A ⊆ B)
    {v : V} (hDE : ∀ w, D.Adj v w → E.Adj v w) :
    (A.filter (D.Adj v)).card ≤ (B.filter (E.Adj v)).card := by
  apply card_le_card
  intro w hw
  obtain ⟨hwA, hwD⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hAB hwA, hDE w hwD⟩

private theorem extend_partition {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj]
    (hdeg : ∀ v, 3 ≤ (univ.filter (D.Adj v)).card)
    (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A ⊆ Bᶜ)
    (hdegA : ∀ v ∈ A, 2 ≤ (A.filter (D.Adj v)).card)
    (hdegB : ∀ v ∈ B, 2 ≤ (B.filter (D.Adj v)).card) :
    ∃ C : Finset V, C.Nonempty ∧ Cᶜ.Nonempty ∧
      (∀ v ∈ C, 2 ≤ (C.filter (D.Adj v)).card) ∧
      (∀ v ∈ Cᶜ, 2 ≤ (Cᶜ.filter (D.Adj v)).card) := by
  classical
  let feasible := (Bᶜ.powerset).filter fun C =>
    A ⊆ C ∧ ∀ v ∈ C, 2 ≤ (C.filter (D.Adj v)).card
  have hmem (C : Finset V) : C ∈ feasible ↔ C ⊆ Bᶜ ∧ A ⊆ C ∧
      ∀ v ∈ C, 2 ≤ (C.filter (D.Adj v)).card := by
    simp [feasible]
  obtain ⟨C, hC, hmax⟩ := exists_max_image feasible card ⟨A, (hmem A).mpr ⟨hAB, Subset.rfl, hdegA⟩⟩
  obtain ⟨hCB, hAC, hdegC⟩ := (hmem C).mp hC
  have hBC : B ⊆ Cᶜ := by
    intro v hv
    exact mem_compl.mpr fun hc => (mem_compl.mp (hCB hc)) hv
  refine ⟨C, hA.mono hAC, hB.mono hBC, hdegC, ?_⟩
  intro v hv
  by_cases hvB : v ∈ B
  · exact (hdegB v hvB).trans (outdegree_mono hBC (fun _ h => h))
  have hvC : v ∉ C := mem_compl.mp hv
  have hsmall : (C.filter (D.Adj v)).card < 2 := by
    by_contra! hlarge
    have hsub : C ⊆ insert v C := subset_insert _ _
    have hnew : insert v C ∈ feasible := by
      apply (hmem _).mpr
      refine ⟨insert_subset (mem_compl.mpr hvB) hCB, hAC.trans hsub, ?_⟩
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hlarge.trans (outdegree_mono hsub (fun _ h => h))
      · exact (hdegC w hw).trans (outdegree_mono hsub (fun _ h => h))
    have := hmax _ hnew
    rw [card_insert_of_notMem hvC] at this
    omega
  have hsum : (C.filter (D.Adj v)).card + (Cᶜ.filter (D.Adj v)).card =
      (univ.filter (D.Adj v)).card := by
    have h₁ : (univ.filter (D.Adj v)).filter (· ∈ C) = C.filter (D.Adj v) := by
      ext w
      simp [and_comm]
    have h₂ : (univ.filter (D.Adj v)).filter (· ∉ C) = Cᶜ.filter (D.Adj v) := by
      ext w
      simp [and_comm]
    simpa only [h₁, h₂] using
      (card_filter_add_card_filter_not (s := univ.filter (D.Adj v)) (p := (· ∈ C)))
  have := hdeg v
  omega

/-- The normalized case where the terminal component is oriented. -/
def H1 : Prop :=
  ∃ f : ℕ, ∀ m ≥ f, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (S : Finset V),
    S.Nonempty → (∀ v, ¬ D.Adj v v) →
    (∀ v ∈ S, (S.filter (D.Adj v)).card = m) →
    (∀ u ∈ S, ∀ v ∈ S,
      ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D.Adj a b) u v) →
    (∀ u ∈ S, ∀ v ∈ S, D.Adj u v → ¬ D.Adj v u) →
    ∃ A ⊆ S, A.Nonempty ∧ (S \ A).Nonempty ∧
      (∀ v ∈ A, 2 ≤ (A.filter (D.Adj v)).card) ∧
      (∀ v ∈ S \ A, 2 ≤ ((S \ A).filter (D.Adj v)).card)

/-- The normalized case where the terminal component contains a pair of opposite arcs. -/
def H2 : Prop :=
  ∃ f : ℕ, ∀ m ≥ f, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (S : Finset V),
    S.Nonempty → (∀ v, ¬ D.Adj v v) →
    (∀ v ∈ S, (S.filter (D.Adj v)).card = m) →
    (∀ u ∈ S, ∀ v ∈ S,
      ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D.Adj a b) u v) →
    (∃ u ∈ S, ∃ v ∈ S, D.Adj u v ∧ D.Adj v u) →
    ∃ A ⊆ S, A.Nonempty ∧ (S \ A).Nonempty ∧
      (∀ v ∈ A, 2 ≤ (A.filter (D.Adj v)).card) ∧
      (∀ v ∈ S \ A, 2 ≤ ((S \ A).filter (D.Adj v)).card)

theorem main : H1 → H2 → OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2.H1 := by
  classical
  intro ⟨f₁, h₁⟩ ⟨f₂, h₂⟩
  change ∃ f : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) → (∀ v, f ≤ (univ.filter (D.Adj v)).card) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, 2 ≤ (A.filter (D.Adj v)).card) ∧
      (∀ v ∈ Aᶜ, 2 ≤ (Aᶜ.filter (D.Adj v)).card)
  let m := max 3 (max f₁ f₂)
  refine ⟨m, ?_⟩
  intro V _ _ _ D _ hloop hdeg
  choose N hNsub hNcard using fun v => exists_subset_card_eq (hdeg v)
  let T : Digraph V := ⟨fun v w => w ∈ N v⟩
  have hTD (v w : V) (h : T.Adj v w) : D.Adj v w := (mem_filter.mp (hNsub v h)).2
  have hTloop (v : V) (h : T.Adj v v) : False := hloop v (hTD v v h)
  obtain ⟨S, hS, hclosed, hstrong⟩ := terminal_component T
  have hTdeg (v : V) (hv : v ∈ S) : (S.filter (T.Adj v)).card = m := by
    have heq : S.filter (T.Adj v) = N v := by
      ext w
      exact mem_filter.trans ⟨And.right, fun h => ⟨hclosed v hv w h, h⟩⟩
    rw [heq, hNcard]
  have hlocal : ∃ A ⊆ S, A.Nonempty ∧ (S \ A).Nonempty ∧
      (∀ v ∈ A, 2 ≤ (A.filter (T.Adj v)).card) ∧
      (∀ v ∈ S \ A, 2 ≤ ((S \ A).filter (T.Adj v)).card) := by
    by_cases hor : ∀ u ∈ S, ∀ v ∈ S, T.Adj u v → ¬ T.Adj v u
    · exact h₁ m ((le_max_left f₁ f₂).trans (le_max_right 3 _)) V T S hS hTloop hTdeg hstrong hor
    · push Not at hor
      exact h₂ m ((le_max_right f₁ f₂).trans (le_max_right 3 _)) V T S hS hTloop hTdeg hstrong hor
  obtain ⟨A, _, hA, hB, hdegA, hdegB⟩ := hlocal
  apply extend_partition D (fun v => (le_max_left 3 _).trans (hdeg v)) A (S \ A) hA hB
  · intro v hv
    exact mem_compl.mpr fun hb => (mem_sdiff.mp hb).2 hv
  · exact fun v hv => (hdegA v hv).trans (outdegree_mono Subset.rfl (hTD v))
  · exact fun v hv => (hdegB v hv).trans (outdegree_mono Subset.rfl (hTD v))

end OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2_H1_R1
