import OMAStatements.S_mo_65280
import Mathlib
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65280.main) := by
  rintro ⟨π, ha, hc, s, hs⟩
  have ht : ∀ x : DihedralGroup 0, x ^ 3 = 1 → x = 1 := by
    intro x hx
    cases x <;> simp_all [pow_succ]
    rename_i i
    change DihedralGroup.r _ = DihedralGroup.r 0 at hx
    have hi := DihedralGroup.r.inj hx
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
    rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_zero] at hi
    have hj : j + j + j = 0 := Int.cast_injective hi
    have hj0 : j = 0 := by omega
    simp [hj0]
  let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have t3 : t ^ 3 = 1 := by decide
  have st : s t = 1 := ht _ (by rw [← map_pow, t3, map_one])
  have eq := DFunLike.congr_fun hs t
  have : t = 1 := by simpa [st] using eq.symm
  have : t ≠ 1 := by decide
  contradiction
