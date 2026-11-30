import OMAStatements.S_mo_203357
import Mathlib.LinearAlgebra.Vandermonde

open OMA.S_mo_203357

theorem OMA.solution : type_of% @OMA.S_mo_203357.main := by
  intro K _ _ n
  constructor
  · rintro ⟨H, hH⟩
    have hfirst (i : Fin n) : H 0 i ≠ 0 := by
      let c : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
      have h := hH 1 (by decide) c
      rw [Matrix.det_fin_one] at h
      exact h
    let ratio (i : Fin n) : K := H 1 i / H 0 i
    have hratio : Function.Injective ratio := by
      intro i j h
      by_contra hij
      let c : Fin 2 ↪ Fin n :=
        ⟨![i, j], by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
      have hminor : H 0 i * H 1 j - H 0 j * H 1 i ≠ 0 := by
        have hm := hH 2 (by decide) c
        rw [Matrix.det_fin_two] at hm
        exact hm
      have hc := (div_eq_div_iff (hfirst i) (hfirst j)).mp h
      apply hminor
      linear_combination -hc
    simpa using Fintype.card_le_of_injective ratio hratio
  · intro hn
    obtain ⟨f⟩ : Nonempty (Fin n ↪ K) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
    refine ⟨fun i j => f j ^ i.val, ?_⟩
    intro d hd c
    change (Matrix.vandermonde (fun i => f (c i))).transpose.det ≠ 0
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact f.injective.comp c.injective
