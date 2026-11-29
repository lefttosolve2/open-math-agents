import OMAStatements.S_mo_243357
import Mathlib

/-!
# MO 243357: two quartic forms with infinitely many common primitive values

Source: https://mathoverflow.net/questions/243357
AI-assisted (Claude). Credit: @timlantin

Proof: G (7a) b = F a (7b) identically. With a = 1 and b = 7k+1 both
representations are primitive, and k ↦ F 1 (7(7k+1)) is strictly increasing
on ℕ, hence injective, so the common value set is infinite.
-/

namespace OMA.P243357

open OMA.S_mo_243357

def val (k : ℕ) : ℤ := F 1 (7 * (7 * (k : ℤ) + 1))

theorem poly_lt {y z : ℤ} (hy : 0 ≤ y) (h : y < z) :
    2401 + 98 * y + 3 * y ^ 2 + 4 * y ^ 3 + 5 * y ^ 4
      < 2401 + 98 * z + 3 * z ^ 2 + 4 * z ^ 3 + 5 * z ^ 4 := by
  have h2 : y ^ 2 < z ^ 2 := pow_lt_pow_left₀ h hy (by norm_num)
  have h3 : y ^ 3 < z ^ 3 := pow_lt_pow_left₀ h hy (by norm_num)
  have h4 : y ^ 4 < z ^ 4 := pow_lt_pow_left₀ h hy (by norm_num)
  linarith

theorem val_strictMono : StrictMono val := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have h := poly_lt (y := 7 * (7 * (k : ℤ) + 1)) (z := 7 * (7 * ((k + 1 : ℕ) : ℤ) + 1))
    (by positivity) (by push_cast; linarith)
  simp only [val, F]
  linarith

theorem val_mem (k : ℕ) :
    val k ∈ {n : ℤ | PrimitivelyRep F n ∧ PrimitivelyRep G n} := by
  refine ⟨⟨1, 7 * (7 * (k : ℤ) + 1), isCoprime_one_left, rfl⟩,
    ⟨7, 7 * (k : ℤ) + 1, ⟨-(k : ℤ), 1, by ring⟩, ?_⟩⟩
  simp only [val, F, G]
  ring

end OMA.P243357

theorem OMA.solution : type_of% @OMA.S_mo_243357.main :=
  Set.infinite_of_injective_forall_mem OMA.P243357.val_strictMono.injective OMA.P243357.val_mem
