import OMAStatements.S_mo_106542
import Mathlib

/-!
Credit: the MathOverflow question https://mathoverflow.net/questions/106542
(Ilya Bogdanov's answer says the claim is false, and the comments add the
requirement that both families cover `[n]`).

In the formal statement the hypotheses are inconsistent. At `n = 1`, covering
forces `T 1` and `S 1` each to be nonempty, so `|T 1| + |S 1| ≥ 2`. The size
bound requires `|T 1| + |S 1| ≤ 1 ^ C = 1`. So `main` holds vacuously.
-/

theorem OMA.solution : type_of% @OMA.S_mo_106542.main := by
  intro t T S _ _ _ _ hT hS hC _ _
  exfalso
  obtain ⟨C, hC⟩ := hC
  obtain ⟨A, hA, _⟩ := hT 1 0
  obtain ⟨B, hB, _⟩ := hS 1 0
  have h1 := hC 1
  have h2 : 0 < (T 1).card := Finset.card_pos.mpr ⟨A, hA⟩
  have h3 : 0 < (S 1).card := Finset.card_pos.mpr ⟨B, hB⟩
  rw [one_pow] at h1
  omega
