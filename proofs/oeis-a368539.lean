import OMAStatements.S_oeis_a368539
import Mathlib

namespace A368539

open OMA.S_oeis_a368539 Finset

variable {n : ℕ}
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

private def row (A : Mat n) (i : Fin n) : ℤ := ∑ j, (A i j : ℤ)
private def col (A : Mat n) := row A.transpose
private def total (A : Mat n) : ℤ := ∑ i, col A i * row A i

private theorem total_eq (A : Mat n) : total A = (score A : ℤ) := by
  simp only [total, col, row, Matrix.transpose_apply, score, Matrix.mul_apply,
    Nat.cast_sum, Nat.cast_mul, sum_mul, mul_sum]
  trans ∑ i, ∑ j, ∑ k, (A j i : ℤ) * A i k
  · exact sum_congr rfl fun _ _ => sum_comm
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {A B : Mat n} {j k : Fin n}

private theorem maximal (h : Optimal n A) (b : Admissible n B) : total B ≤ total A := by
  rw [total_eq, total_eq]
  exact_mod_cast h.2 B b

private def perm (i j k r : Fin n) : Equiv.Perm (Fin n) :=
  if r = i then Equiv.swap j k else Equiv.refl _

/-- Exchange two entries in row i. -/
private def swap (A : Mat n) (i j k : Fin n) : Mat n :=
  Matrix.of fun r c => A r (perm i j k r c)

private theorem valid (h : Admissible n A) (i j k : Fin n) : Admissible n (swap A i j k) :=
  ⟨fun r _ => h.1 r _, h.2.comp (Equiv.prodCongrRight (perm i j k)).injective⟩

private theorem rows (A : Mat n) (i j k r : Fin n) : row (swap A i j k) r = row A r :=
  Equiv.sum_comp (perm i j k r) (fun c => (A r c : ℤ))

private theorem cols (A : Mat n) (i c : Fin n) (h : j ≠ k) :
    col (swap A i j k) c = col A c + (if c = j then (A i k : ℤ) - A i j else 0) +
      (if c = k then (A i j : ℤ) - A i k else 0) := by
  unfold col row
  rw [← univ.add_sum_erase _ (mem_univ i), ← univ.add_sum_erase (fun r => (A.transpose c r : ℤ)) (mem_univ i)]
  have same : ∑ r ∈ univ.erase i, ((swap A i j k) r c : ℤ) = ∑ r ∈ univ.erase i, (A r c : ℤ) := by
    exact sum_congr rfl fun r hr => by simp [swap, perm, (mem_erase.mp hr).1]
  simp only [Matrix.transpose_apply] at *
  rw [same]
  by_cases u : c = j <;> by_cases v : c = k <;>
    simp_all [swap, perm, Equiv.swap_apply_of_ne_of_ne] <;> ring

private theorem gain (A : Mat n) (i : Fin n) (h : j ≠ k) :
    total (swap A i j k) = total A + ((A i j : ℤ) - A i k) * (row A k - row A j) := by
  simp only [total, rows, cols _ _ _ h, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true]
  ring

private theorem distinct (h : Admissible n A) (i : Fin n) (jk : j ≠ k) : A i j ≠ A i k :=
  fun e => jk (congrArg Prod.snd (h.2 (a₁ := (i,j)) (a₂ := (i,k)) e))

private theorem entry (h : Optimal n A) (lt : row A j < row A k) (i : Fin n) : A i j < A i k := by
  have jk : j ≠ k := fun e => lt.ne (congrArg _ e)
  have bound := maximal h (valid h.1 i j k)
  rw [gain _ _ jk] at bound
  by_contra! rev
  have rev' : (A i k : ℤ) < A i j := by exact_mod_cast lt_of_le_of_ne rev (distinct h.1 i jk).symm
  linarith [mul_pos (sub_pos.mpr rev') (sub_pos.mpr lt)]

private theorem admT (h : Admissible n A) : Admissible n A.transpose :=
  ⟨fun i j => h.1 j i, h.2.comp (Equiv.prodComm _ _).injective⟩

private theorem totalT (A : Mat n) : total A.transpose = total A :=
  sum_congr rfl fun _ _ => mul_comm _ _

private theorem optT (h : Optimal n A) : Optimal n A.transpose := by
  refine ⟨admT h.1, fun B b => ?_⟩
  have t := maximal h (admT b)
  rw [totalT, ← totalT A, total_eq, total_eq] at t
  exact_mod_cast t

private theorem ordered (h : Optimal n A) (lt : row A j < row A k) : col A j < col A k := by
  have h' (i : Fin n) : (A i j : ℤ) < A i k := by exact_mod_cast entry h lt i
  exact sum_lt_sum (fun i _ => (h' i).le) ⟨j, mem_univ _, h' j⟩

private theorem tie (h : Optimal n A) (e : row A j = row A k) : col A j = col A k := by
  rcases lt_trichotomy (col A j) (col A k) with lt | eq | gt
  · exact ((ordered (optT h) lt).ne e).elim
  · exact eq
  · exact ((ordered (optT h) gt).ne e.symm).elim

/-- A tie survives the row exchange, which breaks the corresponding column tie. -/
private theorem inj (h : Optimal n A) : Function.Injective (row A) := by
  intro j k e
  by_contra jk
  let B := swap A j j k
  have same : total B = total A := by simp [B, gain _ _ jk, e]
  have opt : Optimal n B := by
    refine ⟨valid h.1 j j k, fun D d => ?_⟩
    have t := maximal h d
    rw [← same, total_eq, total_eq] at t
    exact_mod_cast t
  have eq := tie opt (show row B j = row B k by simpa only [B, rows] using e)
  simp [B, cols _ _ _ jk, jk, Ne.symm jk, tie h e] at eq
  exact distinct h.1 j jk (by omega)

private theorem diag (h : Optimal n A) (d : A j j < A k k) : row A j < row A k := by
  rcases lt_trichotomy (row A j) (row A k) with lt | e | gt
  · exact lt
  · exact (d.ne (congrArg (fun i => A i i) (inj h e))).elim
  · exact (d.asymm ((entry h gt k).trans (entry (optT h) (ordered h gt) j))).elim

end A368539

open A368539 in
theorem OMA.solution : type_of% @OMA.S_oeis_a368539.main := by
  intro n A σ h d
  exact ⟨fun i _ _ lt => entry h (diag h (d lt)) (σ i),
    fun i _ _ lt => entry (optT h) (ordered h (diag h (d lt))) (σ i)⟩
