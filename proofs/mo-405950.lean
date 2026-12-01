import OMAStatements.S_mo_405950
import Mathlib

open OMA.S_mo_405950

theorem OMA.solution : type_of% @OMA.S_mo_405950.main := by
  have h2 : (2 : ℚ_[2]) / 2 = 1 := div_self two_ne_zero
  have h12 : (1 : ℚ_[2]) ≠ 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro K _ q π N
    constructor
    · rintro ⟨P, hP⟩ i j hij
      rw [← hP i, ← hP j, hij]
    · intro h
      classical
      let s : Finset K := Finset.univ.image (fun i : Fin (N + 1) => (q / π) ^ (i : ℕ))
      let r : K → K := fun t =>
        if ht : ∃ i : Fin (N + 1), (q / π) ^ (i : ℕ) = t then π ^ ((Classical.choose ht : Fin (N + 1)) : ℕ) else 0
      refine ⟨Lagrange.interpolate s id r, fun i => ?_⟩
      have hi : (q / π) ^ (i : ℕ) ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have := Lagrange.eval_interpolate_at_node (s := s) (v := id) r (Set.injOn_id _) hi
      simp only [id] at this
      rw [this]
      have ht : ∃ j : Fin (N + 1), (q / π) ^ (j : ℕ) = (q / π) ^ (i : ℕ) := ⟨i, rfl⟩
      simp only [r, dif_pos ht]
      exact h _ _ (Classical.choose_spec ht)
  · rintro ⟨f, hf⟩
    have a0 := hf 0
    have a1 := hf 1
    simp only [h2, one_pow, pow_zero, pow_one] at a0 a1
    exact h12 (a0.symm.trans a1)
  · rintro N hN ⟨P, hP⟩
    have a0 := hP 0
    have a1 := hP ⟨1, by omega⟩
    simp only [h2, one_pow, Fin.val_zero, pow_zero, pow_one] at a0 a1
    exact h12 (a0.symm.trans a1)
