import OMAStatements.S_arxiv_2112_10247
import Mathlib
namespace Dis
open OMA.S_arxiv_2112_10247 Matrix

abbrev R2 := ZMod 2
instance st : StarRing R2 := starRingOfComm
instance : TrivialStar R2 := ⟨fun _ => rfl⟩

def mk1 (a : R2) : Herm R2 := ⟨1, !![a], by ext i j; fin_cases i; fin_cases j; rfl⟩
def O3 : Herm R2 := ⟨3, Matrix.of (fun _ _ => 1), by ext i j; rfl⟩
def D3 : Herm R2 := hermSum (mk1 1) (hermSum (mk1 0) (mk1 0))
def D4 : Herm R2 := hermSum (mk1 1) (hermSum (mk1 0) (hermSum (mk1 0) (mk1 0)))
def B4 : Herm R2 := hermSum (mk1 0) O3

lemma D3_eq : D3.2.1 = Matrix.diagonal ![1,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma U4 : HermEquivalent D4 B4 := by
  refine ⟨rfl, Matrix.of (fun i j => if i = j then 0 else 1), ⟨?_, ?_⟩, ?_⟩
  all_goals (ext i j; fin_cases i <;> fin_cases j <;> decide)

lemma core (U : Matrix (Fin 3) (Fin 3) R2) (hU : Uᵀ * U = 1)
    (hA : (Matrix.of (fun _ _ => 1) : Matrix (Fin 3) (Fin 3) R2) = U * Matrix.diagonal ![1,0,0] * Uᵀ) : False := by
  have e : ∀ i j : Fin 3, U i 0 * U j 0 = 1 := by
    intro i j
    have := congrFun (congrFun hA i) j
    simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal] at this
    exact this.symm
  have h1 := congrFun (congrFun hU 0) 1
  have h2 := congrFun (congrFun hU 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h1 h2
  have u0 : ∀ i, U i 0 = 1 := fun i => by
    have := e i i
    generalize U i 0 = x at this ⊢; revert x; decide
  simp only [u0, one_mul] at h1
  have : ∀ x : R2, x * x = x := by decide
  rw [this, this, this] at h2
  rw [h1] at h2; exact absurd h2 (by decide)

lemma notE : ¬ HermEquivalent O3 D3 := by
  rintro ⟨h, U, ⟨_, hU⟩, hA⟩
  apply core U
  · have := hU
    simp only [conjTranspose_eq_transpose_of_trivial] at this
    exact this
  · have := hA
    simp only [conjTranspose_eq_transpose_of_trivial] at this
    rw [D3_eq] at this
    exact this

end Dis

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_10247.main) := by
  intro h
  obtain ⟨⟨G, L, -, hrel, hadd⟩, -⟩ := @h Dis.R2 _ Dis.st
  have e := (hrel _ _).2 Dis.U4
  simp only [Dis.D4, Dis.B4, hadd] at e
  have e2 : L Dis.O3 = L Dis.D3 := by
    simp only [Dis.D3, hadd]
    apply add_left_cancel (a := L (Dis.mk1 0))
    rw [← e]; abel
  exact Dis.notE ((hrel _ _).1 e2)
