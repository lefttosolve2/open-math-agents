import OMAStatements.S_oeis_a375775

namespace OMA.X_oeis_a375775

private theorem admissible (q : ℕ) (hq : q.Prime) :
    ∃ x : ℤ, ∀ j : ℕ, ¬ (q : ℤ) ∣ x + (j : ℤ) * (j + 1 : ℤ) := by
  by_cases ht : q = 2
  · subst q
    have hprod : ∀ a : ZMod 2, a * (a + 1) = 0 := by decide
    refine ⟨1, fun j hd ↦ ?_⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hd
    push_cast at hz
    rw [hprod, add_zero] at hz
    exact one_ne_zero hz
  let : Fact q.Prime := ⟨hq⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by simpa [ZMod.ringChar_zmod_n]
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod q) hchar
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 hz
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    exact ht (le_antisymm hle hq.two_le)
  have h4 : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  let z : ZMod q := (1 - a) / 4
  have hz : 4 * z = 1 - a := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ h4
  refine ⟨z.val, fun j hd ↦ ha ?_⟩
  have hj := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hd
  push_cast at hj
  rw [ZMod.natCast_zmod_val] at hj
  refine ⟨2 * (j : ZMod q) + 1, ?_⟩
  calc
    a = 1 - 4 * z := by rw [hz]; ring
    _ = (2 * (j : ZMod q) + 1) * (2 * (j : ZMod q) + 1) := by
      linear_combination -4 * hj

end OMA.X_oeis_a375775

theorem OMA.solution : type_of% @OMA.S_oeis_a375775.main := by
  intro h K
  let b : Fin (K + 2) → ℤ := fun i ↦ (i.val : ℤ) * (i.val + 1 : ℤ)
  obtain ⟨p, hp, hpall⟩ := h (K + 2) (fun _ ↦ 1) b (by omega) (by simp)
    (by
      intro q hq
      obtain ⟨x, hx⟩ := OMA.X_oeis_a375775.admissible q hq
      exact ⟨x, fun i ↦ by simpa [b] using hx i.val⟩) 0
  have hprime (j : ℕ) (hj : j < K + 2) : (p + j * (j + 1)).Prime := by
    have hcast : ((p : ℤ) + (j : ℤ) * (j + 1 : ℤ)).toNat =
        p + j * (j + 1) := by exact_mod_cast Int.toNat_natCast (p + j * (j + 1))
    simpa [b, hcast] using hpall ⟨j, hj⟩
  refine ⟨p, ?_, ?_, fun i _ hi ↦ hprime i (by omega)⟩
  · simpa using hprime 0 (by omega)
  · simpa using hprime 1 (by omega)
