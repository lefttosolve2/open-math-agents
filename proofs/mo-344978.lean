import OMAStatements.S_mo_344978
import Mathlib

namespace OMA.S_mo_344978.Proof

/-- The ring of endomorphisms of the sequence space. -/
abbrev R : Type := Module.End ℚ (ℕ → ℚ)

/-- Right shift. -/
def s : R where
  toFun f := fun n => if n = 0 then 0 else f (n - 1)
  map_add' f g := by
    funext n; by_cases h : n = 0 <;> simp [h]
  map_smul' c f := by
    funext n; by_cases h : n = 0 <;> simp [h]

/-- Left shift. -/
def t : R where
  toFun f := fun n => f (n + 1)
  map_add' f g := by funext n; simp
  map_smul' c f := by funext n; simp

lemma ts : t * s = 1 := by
  apply LinearMap.ext; intro f; funext n
  simp [t, s, Module.End.mul_apply]

lemma tsz (z : R) : t * (s * z) = z := by rw [← mul_assoc, ts, one_mul]

lemma st_ne : s * t ≠ 1 := by
  intro h
  have := congrArg (fun g : R => g (fun _ => (1 : ℚ)) 0) h
  simp [t, s, Module.End.mul_apply] at this

end OMA.S_mo_344978.Proof

open OMA.S_mo_344978.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_344978.main := by
  refine ⟨R, inferInstance, R, inferInstance, inferInstance, inferInstance, ?_⟩
  refine ⟨LinearMap.toSpanSingleton R R (s * t), ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    simp only [mul_assoc, tsz]
  · intro h
    have := congrArg (fun g : R →ₗ[R] R => g 1) h
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, LinearMap.id_apply] at this
    exact st_ne this
  · have hts : ∀ x : R, x * t * (s * t) = x * t := fun x => by
      simp only [mul_assoc, tsz]
    refine ⟨{ toFun := fun y => y.1 * s
              map_add' := fun y z => by simp [add_mul]
              map_smul' := fun c y => by simp [mul_assoc]
              invFun := fun x => ⟨x * t, x * t, by
                simpa only [LinearMap.toSpanSingleton_apply, smul_eq_mul] using hts x⟩
              left_inv := ?_
              right_inv := ?_ }⟩
    · rintro ⟨y, x, rfl⟩
      apply Subtype.ext
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
      simp only [mul_assoc, tsz]
    · intro x
      show x * t * s = x
      rw [mul_assoc, ts, mul_one]
