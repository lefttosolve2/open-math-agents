import OMAStatements.S_mo_330494
import Mathlib.Tactic.Positivity

open Module OMA.S_mo_330494

theorem OMA.solution : type_of% @OMA.S_mo_330494.main := by
  intro G _ _ E _ _ _ ρ x y char
  let : Invertible (Nat.card G : ℝ) :=
    invertibleOfNonzero (by exact_mod_cast (Nat.card_pos (α := G)).ne')
  have count (n) : mult x y n = (finrank ℝ (ρ n).invariants : ℝ) := by
    have h := (ρ n).card_inv_mul_sum_char_eq_finrank
    simp_rw [char] at h
    exact h
  refine ⟨count, fun lam => ?_⟩
  constructor
  · rintro ⟨n,he,v,hv,fix⟩
    refine ⟨n,he,?_⟩
    rw [count, Nat.cast_pos, finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v,fix⟩,fun h => hv (congrArg Subtype.val h)⟩
  · rintro ⟨n,he,h⟩
    rw [count, Nat.cast_pos, finrank_pos_iff_exists_ne_zero] at h
    obtain ⟨v,hv⟩ := h
    exact ⟨n,he,v.val,fun eq => hv (Subtype.ext eq),v.property⟩
