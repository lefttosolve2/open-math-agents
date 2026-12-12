import OMAStatements.S_mo_224341
import Mathlib

/-!
# Positivity count for a trace-zero 2×2 Rademacher quadratic form

Proves `OMA.S_mo_224341.main`: for `form a b v = a*(sign v.1)^2 + 2*b*(sign v.1)*(sign v.2) - a*(sign v.2)^2`,
at least 2 of the 4 sign pairs make `form a b v ≥ 0`, and when `b ≠ 0`, exactly 2 do.
-/

namespace OMA.P_mo_224341

open OMA.S_mo_224341

private lemma main_proof : type_of% @OMA.S_mo_224341.main := by
  intro a b
  have hval : ∀ v : Bool × Bool, form a b v =
      if v.1 == v.2 then 2 * b else -(2 * b) := by
    intro ⟨u, v⟩
    cases u <;> cases v <;> simp [form, sign] <;> ring
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · have hf : Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v) =
        {(true, false), (false, true)} := by
      ext ⟨u, v⟩
      rw [Finset.mem_filter, hval]
      cases u <;> cases v <;> simp <;> linarith
    have hc : count a b = 2 := by
      unfold count
      rw [hf]
      decide
    exact ⟨by omega, fun _ => hc⟩
  · have hf : Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a 0 v) = Finset.univ := by
      ext ⟨u, v⟩
      rw [Finset.mem_filter, hval]
      cases u <;> cases v <;> simp
    have hc : count a 0 = 4 := by
      unfold count
      rw [hf]
      decide
    exact ⟨by omega, fun h => absurd rfl h⟩
  · have hf : Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v) =
        {(true, true), (false, false)} := by
      ext ⟨u, v⟩
      rw [Finset.mem_filter, hval]
      cases u <;> cases v <;> simp <;> linarith
    have hc : count a b = 2 := by
      unfold count
      rw [hf]
      decide
    exact ⟨by omega, fun _ => hc⟩

end OMA.P_mo_224341

theorem OMA.solution : type_of% @OMA.S_mo_224341.main := OMA.P_mo_224341.main_proof
