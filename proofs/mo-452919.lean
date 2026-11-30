import OMAStatements.S_mo_452919
import Mathlib

open Matrix OMA.S_mo_452919

private def M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 1; 0, 1, 1; 1, 0, 1]
private def G : Digraph (Fin 3) := ⟨fun i j => M i j = 1⟩
private instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (M i j = 1))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452919.main) := by
  intro h
  obtain ⟨P, d, hP, hPD⟩ := h (Fin 3) G fun u v huv =>
    ⟨if u = v then [v] else if u = v + 1 then [v, u] else [v, v + 1, u], by revert u v huv; decide⟩
  let A := adjMatrix G
  let x : Fin 3 → ℂ := ![1, -1, 0]
  let y : Fin 3 → ℂ := ![-1, -1, 1]
  have hxy : A *ᵥ x = y ∧ A *ᵥ y = 0 := by
    constructor <;> funext i <;> fin_cases i <;> norm_num [A, adjMatrix, G, M, x, y, mulVec, dotProduct, Fin.sum_univ_three]
  have hm (v : Fin 3 → ℂ) : A *ᵥ (P *ᵥ v) = P *ᵥ fun i => d i * v i := by
    rw [mulVec_mulVec, hPD, ← mulVec_mulVec]; exact congrArg P.mulVec (funext (mulVec_diagonal d v))
  have hu : IsUnit P := (isUnit_iff_isUnit_det P).2 hP
  obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 hu x
  let t (i : Fin 3) := d i * z i
  have ht : P *ᵥ t = y := by dsimp [t]; rw [← hm, hz, hxy.1]
  have hz0 : (fun i => d i * t i) = 0 := mulVec_injective_iff_isUnit.2 hu (by rw [← hm, ht, hxy.2, mulVec_zero])
  have ht0 : t = 0 := funext fun i => (mul_eq_zero.1 (congrFun hz0 i)).elim (fun hd => by simp [t, hd]) id
  simpa [y, ht0] using congrFun ht 1
