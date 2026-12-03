import OMAStatements.S_mo_255281
import Mathlib

namespace OMA.P255281

theorem key {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Sym2 V → ℝ) (ha : ∀ v ∉ G.edgeSet, a v = 0) (i : V) :
    (G.incMatrix ℝ).mulVec a i = ∑ j, a s(i, j) := by
  have hinj : Set.InjOn (fun j => s(i, j)) (Finset.univ : Finset V) := by
    intro x _ y _ h
    exact Sym2.congr_right.mp h
  rw [← Finset.sum_image (f := a) hinj]
  have himg : (Finset.univ.image fun j => s(i, j)) = Finset.univ.filter (fun e => i ∈ e) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Sym2.mem_iff]
      constructor
      · rintro ⟨j, hj⟩
        rw [Sym2.eq_iff] at hj
        rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (h | h)
        · exact ⟨y, by rw [h]⟩
        · exact ⟨x, by rw [h, Sym2.eq_swap]⟩
  rw [himg, Finset.sum_filter]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ G.edgeSet
  · by_cases hi : i ∈ e
    · rw [if_pos hi, SimpleGraph.incMatrix_of_mem_incidenceSet (G := G) (R := ℝ) ⟨he, hi⟩, one_mul]
    · rw [if_neg hi, SimpleGraph.incMatrix_of_notMem_incidenceSet (G := G) (R := ℝ) (fun h => hi h.2), zero_mul]
  · rw [ha e he]; simp

end OMA.P255281

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  intro V _ _ G _
  refine ⟨{
    toFun := fun a => ⟨fun i j => a.1 s(i, j), fun i j => by show a.1 s(i, j) = a.1 s(j, i); rw [Sym2.eq_swap],
      fun i j h => a.2.1 _ (by simpa using h),
      fun i => by rw [← OMA.P255281.key G a.1 a.2.1 i]; exact congrFun a.2.2 i,
      fun j => by
        have := congrFun a.2.2 j
        rw [OMA.P255281.key G a.1 a.2.1 j, Pi.zero_apply] at this
        show ∑ i, a.1 s(i, j) = 0
        exact (Finset.sum_congr rfl fun i _ => by rw [Sym2.eq_swap]).trans this⟩
    invFun := fun b => ⟨Sym2.lift ⟨b.1, b.2.1⟩, by
        intro v hv
        induction v using Sym2.ind with
        | h x y => simpa using b.2.2.1 x y (by simpa using hv),
      by
        have hsupp : ∀ v ∉ G.edgeSet, Sym2.lift ⟨b.1, b.2.1⟩ v = 0 := by
          intro v hv
          induction v using Sym2.ind with
          | h x y => simpa using b.2.2.1 x y (by simpa using hv)
        funext i
        rw [OMA.P255281.key G _ hsupp i]
        simpa using b.2.2.2.1 i⟩
    left_inv := fun a => by
      apply Subtype.ext
      funext e
      induction e using Sym2.ind with
      | h x y => simp
    right_inv := fun b => by
      apply Subtype.ext
      funext i j
      simp }, fun a i j => rfl⟩
