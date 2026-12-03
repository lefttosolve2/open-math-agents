import OMAStatements.S_mo_368023
namespace D8Cocycle
lemma binary (a : ZMod 2) : a = 0 ∨ a = 1 := by
  simpa only [ZMod.natCast_zmod_val] using CharTwo.natCast_cases (ZMod 2) a.val

noncomputable def d (a b c : ZMod 2) : ℂˣ :=
  if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1
lemma whole : ∃ d : ZMod 2 → ZMod 2 → ZMod 2 → ℂˣ,
    (∀ a b c x : ZMod 2,
      d b c x * (d (a + b) c x)⁻¹ * d a (b + c) x * (d a b (c + x))⁻¹ * d a b c = 1) ∧
    (∀ a b c : ZMod 2,
      d a b c * (d a c b)⁻¹ * d b c a * (d b a c)⁻¹ * d c a b * (d c b a)⁻¹ = 1) ∧
    ¬ ∃ e : ZMod 2 → ZMod 2 → ℂˣ, ∀ a b c : ZMod 2,
      d a b c = e b c * (e (a + b) c)⁻¹ * e a (b + c) * (e a b)⁻¹ := by
  refine ⟨d, ?_, ?_, ?_⟩
  · intro a b c x
    rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
      rcases binary c with rfl | rfl <;> rcases binary x with rfl | rfl <;>
      simp [d, CharTwo.add_self_eq_zero]
  · intro a b c
    rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
      rcases binary c with rfl | rfl <;> simp [d]
  · rintro ⟨e, he⟩
    have h01 := he 1 0 1
    have h111 := he 1 1 1
    have heq : e 0 1 = e 1 0 := by
      have hh : 1 = e 0 1 * (e 1 0)⁻¹ := by simpa [d, mul_assoc] using h01
      exact (mul_inv_eq_one.mp hh.symm)
    have hh : (-1 : ℂˣ) = 1 := by
      simpa [d, CharTwo.add_self_eq_zero, heq, mul_comm, mul_left_comm, mul_assoc] using h111
    have hv := congrArg (fun u : ℂˣ => (u : ℂ)) hh
    norm_num at hv
end D8Cocycle

theorem OMA.solution : type_of% @OMA.S_mo_368023.main := D8Cocycle.whole
