import OMAStatements.S_mo_262500
import Mathlib

namespace OMA.P262500

theorem key (c m : ℕ) : (c + 1).choose 2 + (m + 1).choose 2 ≤ (c + m + 1).choose 2 := by
  have h : (((c + 1).choose 2 + (m + 1).choose 2 : ℕ) : ℚ) + (c * m : ℕ) =
      ((c + m + 1).choose 2 : ℕ) := by
    push_cast
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    ring
  have h2 : (c + 1).choose 2 + (m + 1).choose 2 + c * m = (c + m + 1).choose 2 := by
    exact_mod_cast h
  omega

theorem gen : ∀ (q : ℕ) (i : Fin q → ℕ), (∀ j, 1 ≤ i j) →
    ∑ j, (i j).choose 2 ≤ (∑ j, (i j - 1) + 1).choose 2 := by
  intro q
  induction q with
  | zero => intro i _; simp
  | succ q ih =>
    intro i hi
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h1 := ih (fun j => i j.succ) (fun j => hi j.succ)
    have h0 := hi 0
    obtain ⟨c, hc⟩ : ∃ c, i 0 = c + 1 := ⟨i 0 - 1, by omega⟩
    rw [hc]
    simp only [Nat.add_sub_cancel]
    calc (c + 1).choose 2 + ∑ j : Fin q, (i j.succ).choose 2
        ≤ (c + 1).choose 2 + (∑ j : Fin q, (i j.succ - 1) + 1).choose 2 := by omega
      _ ≤ (c + ∑ j : Fin q, (i j.succ - 1) + 1).choose 2 := key _ _

end OMA.P262500

theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i hq hi hn
  have hs : ∑ j, (i j - 1) + q = n := by
    rw [← hn]
    have : ∑ j, (i j - 1 + 1) = ∑ j, i j :=
      Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hi j))
    rw [← this, Finset.sum_add_distrib]
    simp
  have := OMA.P262500.gen q i hi
  have e : n - q + 1 = ∑ j, (i j - 1) + 1 := by omega
  rw [e]
  exact this
