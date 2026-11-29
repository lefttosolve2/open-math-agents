import OMAStatements.S_mo_283193
import Mathlib

namespace Am83AL

def P0 : Equiv.Perm (Fin 4) := ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
lemma sg0 : Equiv.Perm.sign P0 = 1 := by decide
def P1 : Equiv.Perm (Fin 4) := ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
lemma sg1 : Equiv.Perm.sign P1 = -1 := by decide
def P2 : Equiv.Perm (Fin 4) := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
lemma sg2 : Equiv.Perm.sign P2 = -1 := by decide
def P3 : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
lemma sg3 : Equiv.Perm.sign P3 = 1 := by decide
def P4 : Equiv.Perm (Fin 4) := ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩
lemma sg4 : Equiv.Perm.sign P4 = 1 := by decide
def P5 : Equiv.Perm (Fin 4) := ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
lemma sg5 : Equiv.Perm.sign P5 = -1 := by decide
def P6 : Equiv.Perm (Fin 4) := ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩
lemma sg6 : Equiv.Perm.sign P6 = -1 := by decide
def P7 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
lemma sg7 : Equiv.Perm.sign P7 = 1 := by decide
def P8 : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
lemma sg8 : Equiv.Perm.sign P8 = 1 := by decide
def P9 : Equiv.Perm (Fin 4) := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
lemma sg9 : Equiv.Perm.sign P9 = -1 := by decide
def P10 : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
lemma sg10 : Equiv.Perm.sign P10 = -1 := by decide
def P11 : Equiv.Perm (Fin 4) := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩
lemma sg11 : Equiv.Perm.sign P11 = 1 := by decide
def P12 : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
lemma sg12 : Equiv.Perm.sign P12 = 1 := by decide
def P13 : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩
lemma sg13 : Equiv.Perm.sign P13 = -1 := by decide
def P14 : Equiv.Perm (Fin 4) := ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
lemma sg14 : Equiv.Perm.sign P14 = -1 := by decide
def P15 : Equiv.Perm (Fin 4) := ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩
lemma sg15 : Equiv.Perm.sign P15 = 1 := by decide
def P16 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
lemma sg16 : Equiv.Perm.sign P16 = 1 := by decide
def P17 : Equiv.Perm (Fin 4) := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
lemma sg17 : Equiv.Perm.sign P17 = -1 := by decide
def P18 : Equiv.Perm (Fin 4) := ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩
lemma sg18 : Equiv.Perm.sign P18 = -1 := by decide
def P19 : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩
lemma sg19 : Equiv.Perm.sign P19 = 1 := by decide
def P20 : Equiv.Perm (Fin 4) := ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩
lemma sg20 : Equiv.Perm.sign P20 = 1 := by decide
def P21 : Equiv.Perm (Fin 4) := ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩
lemma sg21 : Equiv.Perm.sign P21 = -1 := by decide
def P22 : Equiv.Perm (Fin 4) := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩
lemma sg22 : Equiv.Perm.sign P22 = -1 := by decide
def P23 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
lemma sg23 : Equiv.Perm.sign P23 = 1 := by decide
def allP : List (Equiv.Perm (Fin 4)) := [P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13, P14, P15, P16, P17, P18, P19, P20, P21, P22, P23]

lemma univ_eq : (Finset.univ : Finset (Equiv.Perm (Fin 4))) = allP.toFinset := by
  decide +kernel
lemma nodup : allP.Nodup := by decide +kernel
lemma sum_eq {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 4) → M) :
    ∑ σ : Equiv.Perm (Fin 4), f σ = (allP.map f).sum := by
  rw [univ_eq, List.sum_toFinset _ nodup]

lemma al2 (R : Type) [CommRing R] (x : Fin 4 → Matrix (Fin 2) (Fin 2) R) :
    ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) • (x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3)) = 0 := by
  rw [sum_eq]
  simp only [allP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [sg0, sg1, sg2, sg3, sg4, sg5, sg6, sg7, sg8, sg9, sg10, sg11, sg12, sg13, sg14, sg15, sg16, sg17, sg18, sg19, sg20, sg21, sg22, sg23]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13, P14, P15, P16, P17, P18, P19, P20, P21, P22, P23, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Am83AL

theorem OMA.solution : type_of% @OMA.S_mo_283193.main := by
  intro R _ x
  exact Am83AL.al2 R x
