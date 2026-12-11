import OMAReductions.R_mo_454499_R1

/-!
# An increasing metrizable cover from normal finite unions

Find a countable metrizable open cover whose initial finite unions are normal.
Shrink each two-set cover inside its normal union to two closed metrizable
pieces. A finite closed gluing lemma then gives metrizability by induction.

Source: https://mathoverflow.net/questions/454499
-/

namespace OMA.R_mo_454499_R1_H1_R1

open Set Topology TopologicalSpace

private theorem metrizable_of_subspace_embedding {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    {A : Set X} {B : Set Y} (h : A ⊆ f ⁻¹' B) (hm : MetrizableSpace B) :
    MetrizableSpace A := by
  let := hm
  exact ((hf.comp IsEmbedding.subtypeVal).codRestrict B (fun x ↦ h x.property)).metrizableSpace

/-- Choose a new countable metrizable open cover with normal initial finite unions. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] (U : ℕ → Set X),
    (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) → (⋃ n, U n) = univ →
      ∃ V : ℕ → Set X,
        (∀ n, IsOpen (V n)) ∧ (∀ n, MetrizableSpace (V n)) ∧ (⋃ n, V n) = univ ∧
          ∀ n, NormalSpace (⋃ i ≤ n, V i : Set X)

/-- A Hausdorff space covered by two closed metrizable subspaces is metrizable. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (A B : Set X),
    IsClosed A → IsClosed B → A ∪ B = univ →
    MetrizableSpace A → MetrizableSpace B → MetrizableSpace X

theorem main : H1 → H2 → OMA.R_mo_454499_R1.H1 := by
  intro hnormal hglue X _ _ U ho hm hu
  obtain ⟨V, hVo, hVm, hVu, hVn⟩ := hnormal X U ho hm hu
  let W : ℕ → Set X := fun n ↦ ⋃ i ≤ n, V i
  have hmono : Monotone W := by
    intro a b hab
    exact iUnion_mono fun i ↦ iUnion_mono' fun hi ↦ ⟨hi.trans hab, Subset.rfl⟩
  have hstep (n : ℕ) : W (n + 1) = W n ∪ V (n + 1) := by
    ext x
    simp only [W, mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi, hxi⟩
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact Or.inl ⟨i, Nat.le_of_lt_succ hlt, hxi⟩
      · exact Or.inr hxi
    · rintro (⟨i, hi, hxi⟩ | hxi)
      · exact ⟨i, hi.step, hxi⟩
      · exact ⟨n + 1, le_rfl, hxi⟩
  have hWo (n : ℕ) : IsOpen (W n) := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hVo i
  have hWm (n : ℕ) : MetrizableSpace (W n) := by
    induction n with
    | zero =>
      have hzero : W 0 = V 0 := by
        ext x
        simp [W, Nat.le_zero]
      rw [hzero]
      exact hVm 0
    | succ n ih =>
      let Y := W (n + 1)
      let incl : Y → X := Subtype.val
      let : NormalSpace Y := hVn (n + 1)
      let A : Set Y := incl ⁻¹' W n
      let B : Set Y := incl ⁻¹' V (n + 1)
      have ha : IsOpen A := (hWo n).preimage continuous_subtype_val
      have hb : IsOpen B := (hVo (n + 1)).preimage continuous_subtype_val
      have hba : Bᶜ ⊆ A := by
        intro x hx
        have hy : x.val ∈ W (n + 1) := x.property
        rw [hstep n, mem_union] at hy
        exact hy.resolve_right hx
      obtain ⟨G, hGo, hBG, hGA⟩ := normal_exists_closure_subset hb.isClosed_compl ha hba
      have hgB : Gᶜ ⊆ B := by
        simpa using compl_subset_compl.mpr hBG
      have hGcover : closure G ∪ Gᶜ = univ :=
        eq_univ_of_forall fun y ↦ (em (y ∈ G)).imp (fun hy ↦ subset_closure hy) id
      apply hglue Y (closure G) Gᶜ isClosed_closure hGo.isClosed_compl hGcover
      · exact metrizable_of_subspace_embedding (f := incl) IsEmbedding.subtypeVal hGA ih
      · exact metrizable_of_subspace_embedding (f := incl) IsEmbedding.subtypeVal hgB
          (hVm (n + 1))
  refine ⟨W, hmono, hWo, hWm, iUnion_eq_univ_iff.mpr fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hVu x
  exact ⟨i, mem_iUnion₂.mpr ⟨i, le_rfl, hi⟩⟩

end OMA.R_mo_454499_R1_H1_R1
