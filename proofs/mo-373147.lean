import OMAStatements.S_mo_373147
import Mathlib

theorem OMA.W296.key (m a b : ℕ) (h : a * (m + 1) % (2 * m + 1) = b * (m + 1) % (2 * m + 1)) :
    a % (2 * m + 1) = b % (2 * m + 1) := by
  have h2 : (a * (m + 1) * 2) % (2 * m + 1) = (b * (m + 1) * 2) % (2 * m + 1) :=
    Nat.ModEq.mul_right 2 h
  have ea : a * (m + 1) * 2 = a + a * (2 * m + 1) := by ring
  have eb : b * (m + 1) * 2 = b + b * (2 * m + 1) := by ring
  rw [ea, eb, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h2
  exact h2

theorem OMA.W296.key2 (m : ℕ) (i j l : Fin (2 * m + 1))
    (h : (i.val + j.val) * (m + 1) % (2 * m + 1) = (i.val + l.val) * (m + 1) % (2 * m + 1)) :
    j = l := by
  have h1 := OMA.W296.key m _ _ h
  have h2 : j.val ≡ l.val [MOD (2 * m + 1)] := Nat.ModEq.add_left_cancel' i.val h1
  have h3 : j.val = l.val := by
    have := h2
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt l.isLt] at this
  exact Fin.ext h3

theorem OMA.solution : type_of% @OMA.S_mo_373147.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := hn
  constructor
  · refine ⟨fun i => i, fun i j => ⟨(i.val + j.val) * (m + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩,
      ?_, ?_, ?_, ?_⟩
    · intro i j
      apply Fin.ext
      simp only [add_comm]
    · intro i j h; exact h
    · intro i j hij h
      apply hij
      have h1 : (i.val + j.val) * (m + 1) % (2 * m + 1) = i.val := congrArg Fin.val h
      have h2 : (i.val + i.val) * (m + 1) % (2 * m + 1) = i.val := by
        have e : (i.val + i.val) * (m + 1) = i.val + i.val * (2 * m + 1) := by ring
        rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      exact (OMA.W296.key2 m i j i (h1.trans h2.symm)).symm
    · intro i j l _ _ hjl h
      apply hjl
      exact OMA.W296.key2 m i j l (congrArg Fin.val h)
  · rintro k ⟨cv, ce, _, hcv, _, _⟩
    have hinj : Function.Injective cv := by
      intro i j h
      by_contra hne
      exact hcv i j hne h
    simpa using Fintype.card_le_of_injective cv hinj
