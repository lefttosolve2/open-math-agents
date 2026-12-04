import OMAStatements.S_arxiv_1810_12693
import Mathlib

namespace OMA

def phiM {D : Type*} [Ring D] (m : ℕ) (A : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) : Matrix (Fin m) (Fin m) D :=
  A.transpose.map MulOpposite.unop

theorem phiM_mul {D : Type*} [Ring D] (m : ℕ) (A B : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) :
    phiM m (A * B) = phiM m B * phiM m A := by
  ext i j
  simp [phiM, Matrix.mul_apply]

theorem phiM_one {D : Type*} [Ring D] (m : ℕ) :
    phiM m (1 : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [phiM]
  · simp [phiM, h]

def unitsMap {D : Type*} [Ring D] (m : ℕ) (g : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ) :
    (Matrix (Fin m) (Fin m) D)ˣ where
  val := phiM m ↑g⁻¹
  inv := phiM m ↑g
  val_inv := by rw [← phiM_mul, Units.mul_inv, phiM_one]
  inv_val := by rw [← phiM_mul, Units.inv_mul, phiM_one]

theorem phiM_bij {D : Type*} [Ring D] (m : ℕ) : Function.Bijective (phiM (D := D) m) := by
  constructor
  · intro A B h
    ext i j
    have := congrFun (congrFun h j) i
    simpa [phiM] using this
  · intro B
    refine ⟨B.transpose.map MulOpposite.op, ?_⟩
    ext i j; simp [phiM]

theorem unitsMap_bij {D : Type*} [Ring D] (m : ℕ) : Function.Bijective (unitsMap (D := D) m) := by
  constructor
  · intro g h hgh
    have : phiM m g.val = phiM m h.val := congrArg Units.inv hgh
    exact Units.ext ((phiM_bij m).1 this)
  · intro u
    obtain ⟨A, hA⟩ := (phiM_bij (D := D) m).2 ↑u⁻¹
    obtain ⟨B, hB⟩ := (phiM_bij (D := D) m).2 ↑u
    have h1 : A * B = 1 := (phiM_bij m).1 (by rw [phiM_mul, hA, hB, phiM_one, Units.mul_inv])
    have h2 : B * A = 1 := (phiM_bij m).1 (by rw [phiM_mul, hA, hB, phiM_one, Units.inv_mul])
    refine ⟨⟨A, B, h1, h2⟩, ?_⟩
    apply Units.ext
    show phiM m B = ↑u
    exact hB

def unitsHom {D : Type*} [Ring D] (m : ℕ) :
    (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ →* (Matrix (Fin m) (Fin m) D)ˣ where
  toFun := unitsMap m
  map_one' := by
    apply Units.ext; show phiM m _ = 1; simp [phiM_one]
  map_mul' := by
    intro g h; apply Units.ext; show phiM m ((g*h)⁻¹).val = phiM m (g⁻¹).val * phiM m (h⁻¹).val
    rw [mul_inv_rev, Units.val_mul, phiM_mul]

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12693.main := by
  intro D _ m
  exact ⟨MulEquiv.ofBijective (OMA.unitsHom m) (OMA.unitsMap_bij m), fun g => rfl⟩
