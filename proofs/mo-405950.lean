import OMAStatements.S_mo_405950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405950.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K _ q π N
    set a := q / π
    constructor
    · rintro ⟨P, hP⟩ i j h
      rw [← hP i, ← hP j, h]
    · intro h
      let g : K → K := fun x => if hx : ∃ i : Fin (N+1), a ^ (i:ℕ) = x then π ^ ((Classical.choose hx : Fin (N+1)) : ℕ) else 0
      refine ⟨Lagrange.interpolate (Finset.univ.image fun i : Fin (N+1) => a ^ (i:ℕ)) id g, fun i => ?_⟩
      have := Lagrange.eval_interpolate_at_node g (s := Finset.univ.image fun i : Fin (N+1) => a ^ (i:ℕ)) (v := id) (Set.injOn_id _) (i := a ^ (i:ℕ)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp only [id] at this
      rw [this]
      have hx : ∃ j : Fin (N+1), a ^ (j:ℕ) = a ^ (i:ℕ) := ⟨i, rfl⟩
      simp only [g, dif_pos hx]
      exact h _ _ (Classical.choose_spec hx)
  · rintro ⟨f, hf⟩
    have h0 := hf 0
    have h1 := hf 1
    rw [div_self (by norm_num)] at h0 h1
    simp at h0 h1
    rw [h0] at h1
    norm_num at h1
  · intro N hN ⟨P, hP⟩
    have h0 := hP ⟨0, by omega⟩
    have h1 := hP ⟨1, by omega⟩
    simp only [div_self (two_ne_zero : (2:ℚ_[2]) ≠ 0), one_pow] at h0 h1
    simp at h0 h1
    rw [h0] at h1
    norm_num at h1
