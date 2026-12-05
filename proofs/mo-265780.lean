import OMAStatements.S_mo_265780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265780.main := by
  intro n hn
  apply Finset.card_bij (fun p _ => p.1)
  · intro ⟨a,b⟩ h
    exact Nat.mem_divisors.mpr ⟨⟨b, (Nat.mem_divisorsAntidiagonal.mp h).1.symm⟩, hn.ne'⟩
  · intro ⟨a,b⟩ h ⟨c,d⟩ h' e
    change a = c at e
    subst c
    have hb : a * b = n := (Nat.mem_divisorsAntidiagonal.mp h).1
    have hd : a * d = n := (Nat.mem_divisorsAntidiagonal.mp h').1
    have ha : 0 < a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hb; omega
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha (hb.trans hd.symm))
  · intro a h
    obtain ⟨⟨b, hb⟩, _⟩ := Nat.mem_divisors.mp h
    exact ⟨(a,b), Nat.mem_divisorsAntidiagonal.mpr ⟨hb.symm, hn.ne'⟩, rfl⟩
