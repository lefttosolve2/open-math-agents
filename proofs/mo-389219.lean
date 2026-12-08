import OMAStatements.S_mo_389219
import Mathlib

open OMA.S_mo_389219

private noncomputable def invF (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2, 5 * (p.2 ^ 2 - p.1 - 1))

private lemma F_invF (p : ℂ × ℂ) : F (invF p) = p := by
  ext
  · simp [F, invF]
    ring_nf
  · simp [F, invF]

private lemma invF_F (p : ℂ × ℂ) : invF (F p) = p := by
  ext
  · simp [F, invF]
  · simp [F, invF]
    ring_nf

private lemma F_injective : Function.Injective F := by
  intro p q h
  calc
    p = invF (F p) := (invF_F p).symm
    _ = invF (F q) := by rw [h]
    _ = q := invF_F q

private lemma F_surjective : Function.Surjective F := by
  intro p
  exact ⟨invF p, F_invF p⟩

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  intro n
  have h_inj : Function.Injective (F^[n]) := F_injective.iterate n
  have h_surj : Function.Surjective (F^[n]) := F_surjective.iterate n
  obtain ⟨p, hp⟩ := h_surj (0, 0)
  refine ⟨p, hp, ?_⟩
  intro q hq
  apply h_inj
  rw [hq, hp]
