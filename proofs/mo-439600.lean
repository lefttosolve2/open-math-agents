import OMAStatements.S_mo_439600
import Mathlib

namespace W259A

def E : GL (Fin 2) (ZMod 3) :=
  ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

def F : GL (Fin 2) (ZMod 3) :=
  ⟨!![1, 0; 1, 1], !![1, 0; 2, 1], by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

def D : GL (Fin 2) (ZMod 3) :=
  ⟨!![2, 0; 0, 1], !![2, 0; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

lemma sq_cases : ∀ a : ZMod 3, a * a = 0 ∨ a * a = 1 := by decide

lemma center_det (z : GL (Fin 2) (ZMod 3)) (hz : z ∈ Subgroup.center (GL (Fin 2) (ZMod 3))) :
    Matrix.GeneralLinearGroup.det z = 1 := by
  rw [Subgroup.mem_center_iff] at hz
  have h1 := congrArg Units.val (hz E)
  have h2 := congrArg Units.val (hz F)
  have hu := (Matrix.GeneralLinearGroup.det z).isUnit
  apply Units.ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, Units.val_mul] at hu h1 h2 ⊢
  generalize (z : Matrix (Fin 2) (Fin 2) (ZMod 3)) = m at hu h1 h2 ⊢
  rw [Matrix.eta_fin_two m] at hu h1 h2 ⊢
  simp only [E, F, Matrix.det_fin_two_of] at hu h1 h2 ⊢
  simp at h1 h2
  revert hu h1 h2
  generalize m 0 0 = a
  generalize m 0 1 = b
  generalize m 1 0 = c
  generalize m 1 1 = d
  revert a b c d
  decide

end W259A

theorem OMA.solution : type_of% @OMA.S_mo_439600.main := by
  intro h
  let N := Subgroup.center (GL (Fin 2) (ZMod 3))
  let f : GL (Fin 2) (ZMod 3) ⧸ N →* (ZMod 3)ˣ :=
    QuotientGroup.lift N Matrix.GeneralLinearGroup.det (fun z hz => W259A.center_det z hz)
  have hk : commutator (GL (Fin 2) (ZMod 3) ⧸ N) ≤ f.ker := Abelianization.commutator_subset_ker f
  have hm : (QuotientGroup.mk W259A.D : GL (Fin 2) (ZMod 3) ⧸ N) ∈ f.ker := hk (h ▸ Subgroup.mem_top _)
  rw [MonoidHom.mem_ker] at hm
  have e : f (QuotientGroup.mk W259A.D) = Matrix.GeneralLinearGroup.det W259A.D := rfl
  rw [e] at hm
  have := congrArg Units.val hm
  rw [Matrix.GeneralLinearGroup.val_det_apply] at this
  simp [W259A.D, Matrix.det_fin_two] at this
  exact absurd this (by decide)
