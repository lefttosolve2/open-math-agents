import OMAStatements.S_mo_187525

namespace OMA.X_mo_187525
open OMA.S_mo_187525

theorem const_part (b : Bool) : HasMonochromaticPartition (fun (_ _ : Fin 1) => b) 1 := by
  refine ⟨fun _ => Finset.univ, fun _ => Finset.univ, fun _ => b, ?_, ?_, ?_⟩
  · intro r; exact ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
  · intro i j
    refine ⟨0, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    intro r _; exact Subsingleton.elim _ _
  · intro r i j _ _; rfl

theorem part_one_const {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (h : HasMonochromaticPartition A 1) : ∃ b, ∀ i j, A i j = b := by
  obtain ⟨rows, cols, color, -, hcov, hcol⟩ := h
  refine ⟨color 0, fun i j => ?_⟩
  obtain ⟨r, ⟨hi, hj⟩, -⟩ := hcov i j
  rw [hcol r i j hi hj, Subsingleton.elim r 0]

end OMA.X_mo_187525

open OMA.X_mo_187525 in
theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro h
  obtain ⟨c, d, -, -, hm⟩ := h 1 one_pos
  obtain ⟨A, k, hk, hA, hocc⟩ := hm 1 one_pos
  have hk1 : k = 1 := by
    have : (k : ℝ) = 1 := by rw [hk, Nat.cast_one]; exact Real.one_rpow d
    exact_mod_cast this
  subst hk1
  obtain ⟨b, hb⟩ := part_one_const A hA
  obtain ⟨r1, c1, -, -, h1⟩ := hocc _ (const_part true)
  obtain ⟨r2, c2, -, -, h2⟩ := hocc _ (const_part false)
  have e1 := h1 0 0
  have e2 := h2 0 0
  rw [hb] at e1 e2
  simp only at e1 e2
  rw [e1] at e2
  exact Bool.noConfusion e2
