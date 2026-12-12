import OMAStatements.S_mse_768574
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_768574.main := by
  intro X _
  have h : Cardinal.mk (X × ℤ) = Cardinal.mk X := by
    first | rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_int, Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk X)] | simp [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk X)]
  obtain ⟨e⟩ := Cardinal.eq.1 h.symm
  refine ⟨fun x => e.symm ((e x).1, (e x).2 + 1), ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    have h1 := congrArg e hxy
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h1
    exact e.injective (Prod.ext h1.1 (by omega))
  · intro y
    refine ⟨e.symm ((e y).1, (e y).2 - 1), ?_⟩
    simp
  · intro x n hn hx
    have key : ∀ m : ℕ, e ((fun x => e.symm ((e x).1, (e x).2 + 1))^[m] x) = ((e x).1, (e x).2 + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Equiv.apply_symm_apply, ih]
        refine Prod.ext rfl ?_
        show (e x).2 + (m : ℤ) + 1 = (e x).2 + ((m + 1 : ℕ) : ℤ)
        push_cast
        ring
    have h1 := congrArg e hx
    rw [key] at h1
    have h2 : (e x).2 + (n : ℤ) = (e x).2 := congrArg Prod.snd h1
    omega
