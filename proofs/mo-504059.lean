import OMAStatements.S_mo_504059
import Mathlib

/-!
The statement is false. Take the complex with cells (0,0), (1,1), (0,1) and (3,3): a segment
with its two endpoints plus an isolated vertex. For t > 0 its lattice points are Icc 0 t together
with 3 t, so there are t + 2 of them, and p = X + 2 matches. But -(p (-1)) = -1 < 0.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504059.main) := by
  intro h
  let P : OMA.S_mo_504059.LatticeComplex :=
    { cells := {(0, 0), (1, 1), (0, 1), (3, 3)}
      ordered := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> norm_num
      endpoints := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> simp
      commonFace := by
        intro c hc d hd hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;> simp_all
      oneDimensional := ⟨(0, 1), by simp, by norm_num⟩ }
  have hcard : ∀ t : ℤ, 0 < t →
      ((OMA.S_mo_504059.latticePoints P t).card : ℤ) = t + 2 := by
    intro t ht
    have hset : OMA.S_mo_504059.latticePoints P t = insert (3 * t) (Finset.Icc 0 t) := by
      ext x
      simp [OMA.S_mo_504059.latticePoints, P]
      omega
    rw [hset, Finset.card_insert_of_notMem (by simp; omega), Int.card_Icc, Nat.cast_add,
      Int.toNat_of_nonneg (by omega)]
    omega
  have := h P (Polynomial.X + Polynomial.C 2) (fun t ht => by rw [hcard t ht]; simp) 1 one_pos
  norm_num at this
