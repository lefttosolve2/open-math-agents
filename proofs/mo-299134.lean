import OMAStatements.S_mo_299134
import Mathlib

namespace OMA.X_mo_299134
open OMA.S_mo_299134

lemma unit_mem_closure {X : Type*} [TopologicalSpace X] [DiscreteTopology X] (D : Set X) (y : X)
    (h : stoneCechUnit y ∈ closure (stoneCechUnit '' D)) : y ∈ D := by
  classical
  let f : X → Bool := fun x => decide (x ∈ D)
  have hf : Continuous f := continuous_of_discreteTopology
  have hcl : closure (stoneCechUnit '' D) ⊆ (stoneCechExtend hf) ⁻¹' {true} := by
    apply closure_minimal
    · rintro _ ⟨x, hx, rfl⟩
      have e : stoneCechExtend hf (stoneCechUnit x) = f x := congrFun (stoneCechExtend_extends hf) x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, e, f, decide_eq_true_eq]
      exact hx
    · exact isClosed_singleton.preimage (continuous_stoneCechExtend hf)
  have h2 := hcl h
  have e : stoneCechExtend hf (stoneCechUnit y) = f y := congrFun (stoneCechExtend_extends hf) y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, e, f, decide_eq_true_eq] at h2
  exact h2

lemma mem_beta_iff {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    (mul : X → X → X → Prop) (A : Set X) (y : X) :
    stoneCechUnit y ∈ betaDomains mul A ↔ ∀ x ∈ A, y ∈ rightDomain mul x := by
  constructor
  · intro h x hx
    exact unit_mem_closure _ _ (h x hx)
  · intro h x hx
    exact subset_closure ⟨y, h x hx, rfl⟩

def mulF (a b : Finset ℕ) : Option (Finset ℕ) := if Disjoint a b then some (a ∪ b) else none

lemma mulF_assoc : associative mulF := by
  intro a b c
  unfold mulF
  by_cases hab : Disjoint a b <;> by_cases hbc : Disjoint b c <;> by_cases hac : Disjoint a c <;>
    simp [hab, hbc, hac, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.union_assoc]

lemma mulF_eq {a b z : Finset ℕ} (h : mulF a b = some z) : z = a ∪ b := by
  unfold mulF at h
  split_ifs at h with hd
  · exact (Option.some.inj h).symm

lemma fin1 (i : Fin 1) : i = 0 := Subsingleton.elim _ _

/-- Every finite family of tuples has a common right partner of the form `{N}`. -/
lemma partner (F : Finset (Fin 1 → Finset ℕ)) :
    ∃ N : ℕ, ∀ x ∈ F, productRelation mulF 1 x (fun _ => {N}) (fun i => x i ∪ {N}) := by
  refine ⟨F.sup (fun x => (x 0).sup id) + 1, fun x hx i => ?_⟩
  rw [fin1 i]
  unfold mulF
  rw [if_pos]
  rw [Finset.disjoint_singleton_right]
  intro hN
  have h1 : F.sup (fun x => (x 0).sup id) + 1 ≤ (x 0).sup id :=
    Finset.le_sup (f := id) hN
  have h2 : (x 0).sup id ≤ F.sup (fun x => (x 0).sup id) :=
    Finset.le_sup (f := fun x => (x 0).sup id) hx
  omega

end OMA.X_mo_299134

open OMA.S_mo_299134 OMA.X_mo_299134 in
theorem OMA.solution : type_of% @OMA.S_mo_299134.main := by
  refine ⟨?_, ?_⟩
  · intro h
    letI : TopologicalSpace (Finset ℕ) := ⊥
    haveI : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
    have := h (Finset ℕ) 1 mulF mulF_assoc Set.univ {x | (x 0).Nonempty}
      (fun _ _ _ _ _ _ => trivial)
      (fun F _ => by
        obtain ⟨N, hN⟩ := partner F
        exact ⟨fun _ => {N}, trivial, fun x hx => ⟨_, hN x hx⟩⟩)
      (fun F _ => ⟨F, Set.subset_univ _, fun y _ hy x hx => hy x hx⟩)
      (fun _ => trivial)
      ⟨Set.subset_univ _, fun x hx y _ z hz => by
        show (z 0).Nonempty
        rcases hz with hz | hz
        · rw [mulF_eq (hz 0)]
          exact hx.mono Finset.subset_union_left
        · rw [mulF_eq (hz 0)]
          exact hx.mono Finset.subset_union_right⟩
      (fun F _ => by
        obtain ⟨N, hN⟩ := partner F
        exact ⟨fun _ => {N}, Finset.singleton_nonempty N, fun x hx => ⟨_, hN x hx⟩⟩)
      (fun F _ => by
        classical
        refine ⟨F.filter (fun x => (x 0).Nonempty), ?_, ?_⟩
        · intro x hx
          exact (Finset.mem_filter.mp hx).2
        · intro y _ hy x hx
          by_cases hne : (x 0).Nonempty
          · exact hy x (Finset.mem_filter.mpr ⟨hx, hne⟩)
          · refine ⟨y, fun i => ?_⟩
            rw [fin1 i]
            rw [Finset.not_nonempty_iff_eq_empty] at hne
            unfold mulF
            rw [hne, if_pos (Finset.disjoint_empty_left _), Finset.empty_union])
    have hx0 : (fun _ : Fin 1 => ({0} : Finset ℕ)) ∈ {x : Fin 1 → Finset ℕ | (x 0).Nonempty} :=
      Finset.singleton_nonempty 0
    have hb := this ⟨_, hx0, rfl⟩
    rw [mem_beta_iff] at hb
    obtain ⟨c, hc⟩ := hb _ hx0
    have := hc 0
    unfold mulF at this
    rw [if_neg (by simp)] at this
    exact absurd this (by simp)
  · intro S _ _ mul _ y
    rw [mem_beta_iff]
    constructor
    · intro h x
      obtain ⟨c, hc⟩ := h x (Set.mem_univ _)
      rw [hc]; rfl
    · intro h x _
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h x)
      exact ⟨c, hc⟩
