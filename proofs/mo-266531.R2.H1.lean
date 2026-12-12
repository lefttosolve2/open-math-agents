import OMAReductions.R_mo_266531_R2
import Mathlib

-- Credit: @sunidhiashtekar

/-! An ordered principal submatrix certificate and a recurrence for its maximum size. -/
namespace TriangleFreeNeighborhood

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

def Ordered (l : List (Fin n)) := l.Pairwise fun i j => A j i = 0

def Cap (S : Finset (Fin n)) (r : ℕ) :=
  ∀ l : List (Fin n), (∀ x ∈ l, x ∈ S) → Ordered A l → l.length ≤ r

def Bound (r b : ℕ) := ∀ S : Finset (Fin n), Cap A S r → S.card ≤ b

theorem rank_caps (diag : ∀ i, A i i ≠ 0) (S : Finset (Fin n)) : Cap A S A.rank := by
  intro l _ ho
  let B := A.submatrix l.get l.get
  have tri : B.IsUpperTriangular := fun {i j} h => (List.pairwise_iff_get.mp ho) j i h
  have det : B.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => diag _
  simpa [Matrix.rank_of_det_ne_zero det] using
    (show B.rank ≤ A.rank from Matrix.rank_submatrix_le _ _ _)

theorem zero_bound : Bound A 0 0 := by
  intro S h
  by_contra! pos
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  have := h [x] (by simpa using hx) (by simp [Ordered])
  simp at this

theorem bound_step
    (diag : ∀ i, A i i ≠ 0)
    (tri : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k)
    {r b d : ℕ} (prev : Bound A r b) (half : Bound A (r/2) d) :
    Bound A (r+1) (b+d+1) := by
  classical
  intro S cap
  by_cases nonempty : S.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  obtain ⟨p,hp⟩ := nonempty
  let T := S.erase p
  let I := T.filter fun x => A x p ≠ 0
  let O := T.filter fun x => A p x ≠ 0
  have in_mem {l : List (Fin n)} (hl : ∀ x ∈ l, x ∈ I) {x} (hx : x ∈ l) :=
    Finset.mem_filter.mp (hl x hx)
  have out_mem {l : List (Fin n)} (hl : ∀ x ∈ l, x ∈ O) {x} (hx : x ∈ l) :=
    Finset.mem_filter.mp (hl x hx)
  have small : Cap A I (r/2) ∨ Cap A O (r/2) := by
    by_contra! bad
    rcases bad with ⟨hi,ho⟩
    simp only [Cap, not_forall, not_le] at hi ho
    obtain ⟨u, hu, htu, hlu⟩ := hi
    obtain ⟨v, hv, htv, hlv⟩ := ho
    have combined := cap (u ++ p :: v) (by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact Finset.mem_of_mem_erase (in_mem hu h).1
      · rcases List.mem_cons.mp h with rfl|h
        · exact hp
        · exact Finset.mem_of_mem_erase (out_mem hv h).1) (by
      apply List.pairwise_append.mpr
      refine ⟨htu, List.pairwise_cons.mpr ⟨?_, htv⟩, ?_⟩
      · intro y hy
        by_contra h
        exact (Finset.mem_erase.mp (out_mem hv hy).1).1
          (tri y p p h (diag p) (out_mem hv hy).2).1
      · intro x hx y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · by_contra h
          exact (Finset.mem_erase.mp (in_mem hu hx).1).1
            (tri x y y (in_mem hu hx).2 (diag y) h).1
        · by_contra h
          exact (Finset.mem_erase.mp (in_mem hu hx).1).1
            (tri x p y (in_mem hu hx).2 (out_mem hv hy).2 h).1)
    simp only [List.length_append, List.length_cons] at combined
    omega
  have sizeT : T.card + 1 = S.card := by
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
    dsimp [T]
    rw [Finset.card_erase_of_mem hp]
    omega
  rcases small with hI | hO
  · have c := half I hI
    have z := prev (T.filter fun x => ¬ A x p ≠ 0) (by
      intro l hS hL
      have hb := cap (p :: l) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact hp
        · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hS x h)).1) (by
          apply List.pairwise_cons.mpr
          exact ⟨fun x hx => not_ne_iff.mp (Finset.mem_filter.mp (hS x hx)).2, hL⟩)
      simpa using hb)
    have split := Finset.card_filter_add_card_filter_not (s:=T) (fun x => A x p ≠ 0)
    change (T.filter _).card ≤ d at c
    omega
  · have c := half O hO
    have z := prev (T.filter fun x => ¬ A p x ≠ 0) (by
      intro l hS hL
      have hb := cap (l ++ [p]) (by
        intro x hx
        rcases List.mem_append.mp hx with h|h
        · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hS x h)).1
        · simpa only [List.mem_singleton.mp h] using hp) (by
          apply List.pairwise_append.mpr
          refine ⟨hL, by simp, ?_⟩
          intro x hx y hy
          simpa only [List.mem_singleton.mp hy] using not_ne_iff.mp (Finset.mem_filter.mp (hS x hx)).2)
      simpa using hb)
    have split := Finset.card_filter_add_card_filter_not (s:=T) (fun x => A p x ≠ 0)
    change (T.filter _).card ≤ d at c
    omega

/-- With no ordered principal submatrix of size r+1, there are at most capacity r vertices. -/
def capacity : ℕ → ℕ
  | 0 => 0
  | r+1 => capacity r + capacity (r/2) + 1
termination_by r => r
decreasing_by all_goals omega

theorem capacity_bound
    (diag : ∀ i, A i i ≠ 0)
    (tri : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i=j ∧ j=k)
    (r : ℕ) : Bound A r (capacity r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => simpa [capacity] using zero_bound A
    | succ k =>
      rw [capacity]
      exact bound_step A diag tri (ih k (by omega)) (ih (k/2) (by omega))

theorem small_case
    (diag : ∀ i, A i i ≠ 0)
    (tri : ∀ i j k, A i j * A j k * A k i ≠ 0 → i=j ∧ j=k)
    (small : n ≤ 27 ∨ A.rank ≤ 8) : n^2 ≤ A.rank^3 := by
  have bound := capacity_bound A diag
    (fun i j k a b c => tri i j k (mul_ne_zero (mul_ne_zero a b) c))
    A.rank Finset.univ (rank_caps A diag Finset.univ)
  simp only [Finset.card_univ, Fintype.card_fin] at bound
  by_cases h : A.rank ≤ 8
  · have table : ∀ i : Fin 9, (capacity i.val)^2 ≤ i.val^3 := by
      intro i
      fin_cases i <;> norm_num [capacity]
    exact (Nat.pow_le_pow_left bound 2).trans (table ⟨A.rank, by omega⟩)
  · have low : 9 ≤ A.rank := by omega
    have hn : n ≤ 27 := small.resolve_right h
    exact (Nat.pow_le_pow_left hn 2).trans (show 27^2 ≤ A.rank^3 from
      Nat.pow_le_pow_left low 3)

end TriangleFreeNeighborhood

theorem OMA.solution : OMA.R_mo_266531_R2.H1 := by
  intro n A diag tri small
  exact TriangleFreeNeighborhood.small_case A diag tri small
