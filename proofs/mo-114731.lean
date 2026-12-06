import OMAStatements.S_mo_114731
import Mathlib
open OMA.S_mo_114731

theorem OMA.solution : type_of% @OMA.S_mo_114731.main := by
  classical
  have hz : z ≠ 1 := by decide
  have hc : ∀ a b : Q, (a = 1 ∨ a = z) → a * b = b * a := by decide
  have hk : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ = 1 ∨ a * b * a⁻¹ * b⁻¹ = z := by decide
  refine ⟨inferInstance, fun n g => Prod.ext (hc _ _ n.2) (mul_comm _ _), fun g => ⟨g.1, .inl (mul_inv_cancel _)⟩, fun g h => hk g.1 h.1, fun g h => by simp, Finite.of_injective (fun g : {g : G // g.2 = 1} => g.1.1) fun a b h => Subtype.ext (Prod.ext h (a.2.trans b.2.symm)), by simp [chi], fun n m => ?_, fun n => by unfold chi; split_ifs <;> simp, fun ⟨f, hf⟩ => ?_⟩
  · rcases n.2 with hn | hn <;> rcases m.2 with hm | hm <;> simp [chi, hn, hm, hz, show z * z = 1 by decide]
  obtain ⟨a, b, hab⟩ : ∃ a b : G, a * b * a⁻¹ * b⁻¹ = (z, 1) := ⟨(.a 1, 1), (.xa 0, 1), Prod.ext (by decide) rfl⟩
  have h : f (z, 1) = -1 := by simpa [chi, hz] using hf ⟨(z, 1), .inr rfl⟩
  rw [← hab, map_mul, map_mul, map_mul, mul_right_comm (f a), ← map_mul, mul_assoc, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, one_mul] at h
  norm_num at h
