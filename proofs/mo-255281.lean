import OMAStatements.S_mo_255281
import Mathlib

open scoped Matrix

lemma OMA.key255281 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Sym2 V → ℝ) (ha : ∀ v ∉ G.edgeSet, a v = 0) (i : V) :
    (G.incMatrix ℝ *ᵥ a) i = ∑ j, a s(i, j) := by
  have h1 : ∑ j, a s(i, j) = ∑ e ∈ (Finset.univ.image (fun j => s(i, j))), a e := by
    rw [Finset.sum_image]
    intro x _ y _ h
    exact Sym2.congr_right.mp h
  rw [h1]
  show ∑ e, G.incMatrix ℝ i e * a e = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun j => s(i, j))))]
  · refine Finset.sum_congr rfl ?_
    intro e he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
    by_cases hij : G.Adj i j
    · rw [SimpleGraph.incMatrix_of_mem_incidenceSet, one_mul]
      exact (G.mk'_mem_incidenceSet_left_iff).mpr hij
    · rw [ha _ (by simpa using hij), mul_zero]
  · intro e _ he
    rw [SimpleGraph.incMatrix_of_notMem_incidenceSet, zero_mul]
    intro hmem
    apply he
    obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hmem.2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  intro V _ _ G _
  refine ⟨{ toFun := fun a => ⟨fun i j => a.1 s(i, j), ?_, ?_, ?_, ?_⟩,
            invFun := fun b => ⟨Sym2.lift ⟨fun i j => b.1 i j, b.2.1⟩, ?_, ?_⟩,
            left_inv := ?_, right_inv := ?_ }, fun a i j => rfl⟩
  · intro i j
    show a.1 s(i, j) = a.1 s(j, i)
    rw [Sym2.eq_swap]
  · intro i j hij
    exact a.2.1 _ (by simpa using hij)
  · intro i
    rw [← OMA.key255281 G a.1 a.2.1 i, a.2.2]
    rfl
  · intro j
    have : ∀ i, a.1 s(i, j) = a.1 s(j, i) := fun i => by rw [Sym2.eq_swap]
    simp only [this]
    rw [← OMA.key255281 G a.1 a.2.1 j, a.2.2]
    rfl
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [Sym2.lift_mk]
      exact b.2.2.1 i j (by simpa using he)
  · funext i
    rw [OMA.key255281 G _ ?_ i]
    · simp only [Sym2.lift_mk]
      exact b.2.2.2.1 i
    · intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rw [Sym2.lift_mk]
        exact b.2.2.1 i j (by simpa using he)
  · intro a
    apply Subtype.ext
    funext e
    induction e using Sym2.ind with
    | _ i j => simp [Sym2.lift_mk]
  · intro b
    apply Subtype.ext
    funext i j
    simp
