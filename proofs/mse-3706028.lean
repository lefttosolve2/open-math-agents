import OMAStatements.S_mse_3706028
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3706028.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    have h11 : 11 ∣ x ^ 2 + y ^ 2 := dvd_trans (by norm_num : 11 ∣ 121) h
    have hz : ((x ^ 2 + y ^ 2 : ℕ) : ZMod 11) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h11
    push_cast at hz
    have key : ∀ u v : ZMod 11, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
    obtain ⟨hu, hv⟩ := key _ _ hz
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hu, (ZMod.natCast_eq_zero_iff _ _).mp hv⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a ^ 2 + b ^ 2, by ring⟩
