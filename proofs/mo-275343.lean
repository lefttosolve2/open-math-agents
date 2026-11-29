import OMAStatements.S_mo_275343
import Mathlib

/-!
Modulo 2 the all-ones row vector is killed by `A`, so `det A` is even.
-/

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hA
  have hdet : ((A.det : ℤ) : ZMod 2) = 0 := by
    have h1 : ((A.det : ℤ) : ZMod 2) = ((Int.castRingHom (ZMod 2)).mapMatrix A).det :=
      (Int.castRingHom (ZMod 2)).map_det A
    rw [h1]
    by_contra hne
    have hv : Matrix.vecMul (fun _ => (1 : ZMod 2)) ((Int.castRingHom (ZMod 2)).mapMatrix A) = 0 := by
      ext j
      obtain ⟨k, hk⟩ := hA j
      have : ∑ i : Fin n, ((A i j : ℤ) : ZMod 2) = 0 := by
        rw [← Int.cast_sum, hk]
        push_cast
        exact CharTwo.add_self_eq_zero _
      simpa [Matrix.vecMul, dotProduct] using this
    have h0 : (1 : ZMod 2) = 0 := congrFun (Matrix.eq_zero_of_vecMul_eq_zero hne hv) ⟨0, hn⟩
    exact absurd h0 (by decide)
  have h2 : ((2 : ℕ) : ℤ) ∣ A.det := (ZMod.intCast_zmod_eq_zero_iff_dvd A.det 2).mp hdet
  have h2' : (2 : ℤ) ∣ A.det := by simpa using h2
  constructor <;> intro h <;> omega
