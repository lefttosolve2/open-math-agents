import OMAStatements.S_mo_441200
import Mathlib

namespace OMA.P441200

open OMA.S_mo_441200

/-- x_n is s (E_ab - E_ba) for the entry (a, b, s) at position n - 1. -/
def dat : List (Fin 6 × Fin 6 × ℤ) :=
  [(0, 1, 1), (0, 2, 1), (1, 2, -1), (1, 3, 1), (0, 3, 1), (0, 4, 1), (1, 4, -1), (0, 5, 1),
   (1, 5, -1), (2, 4, -1), (2, 5, -1), (2, 3, 1), (4, 5, -1), (3, 4, 1), (3, 5, -1)]

def ent (n : ℕ) : Fin 6 × Fin 6 × ℤ := dat.getD (n - 1) (0, 0, 0)

def xZ (n : ℕ) : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun r c =>
  if r = (ent n).1 ∧ c = (ent n).2.1 then (ent n).2.2
  else if r = (ent n).2.1 ∧ c = (ent n).1 then -(ent n).2.2 else 0

theorem skewZ : ∀ i ∈ Finset.Icc 1 15, (xZ i).transpose = -(xZ i) := by decide +kernel

theorem triZ : ∀ t ∈ triples,
    xZ t.1 * xZ t.2.1 - xZ t.2.1 * xZ t.1 = xZ t.2.2 ∧
    xZ t.2.1 * xZ t.2.2 - xZ t.2.2 * xZ t.2.1 = xZ t.1 ∧
    xZ t.2.2 * xZ t.1 - xZ t.1 * xZ t.2.2 = xZ t.2.1 := by decide +kernel

theorem zeroZ : ∀ i ∈ Finset.Icc 1 15, ∀ j ∈ Finset.Icc 1 15, ¬ together i j →
    xZ i * xZ j - xZ j * xZ i = 0 := by
  unfold together
  decide +kernel

theorem dualZ : ∀ i j : Fin 15,
    xZ (j.val + 1) (ent (i.val + 1)).1 (ent (i.val + 1)).2.1 * (ent (i.val + 1)).2.2 =
      if i = j then 1 else 0 := by decide +kernel

end OMA.P441200

open OMA.S_mo_441200 OMA.P441200 in
theorem OMA.solution : type_of% @OMA.S_mo_441200.main := by
  let φ := (Int.castRingHom ℂ).mapMatrix (m := Fin 6)
  refine ⟨fun n => φ (xZ n), ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h := congrArg φ (skewZ i hi)
    rw [map_neg] at h
    simpa [φ, RingHom.mapMatrix_apply, Matrix.transpose_map] using h
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrFun (congrFun hg (ent (i.val + 1)).1) (ent (i.val + 1)).2.1
    rw [Matrix.sum_apply] at h
    simp only [Matrix.smul_apply, φ, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.zero_apply, eq_intCast] at h
    have h2 : ∑ j : Fin 15, g j *
        ((xZ (j.val + 1) (ent (i.val + 1)).1 (ent (i.val + 1)).2.1 *
          (ent (i.val + 1)).2.2 : ℤ) : ℂ) = 0 := by
      simp only [Int.cast_mul, ← mul_assoc, ← Finset.sum_mul, h, zero_mul]
    simp only [dualZ i] at h2
    simpa using h2
  · intro t ht
    beta_reduce
    obtain ⟨h1, h2, h3⟩ := triZ t ht
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1, map_sub, map_mul, map_mul]
    · rw [← h2, map_sub, map_mul, map_mul]
    · rw [← h3, map_sub, map_mul, map_mul]
  · intro i hi j hj hn
    beta_reduce
    rw [← map_mul, ← map_mul, ← map_sub, zeroZ i hi j hj hn, map_zero]
