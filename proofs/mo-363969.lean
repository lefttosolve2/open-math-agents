import OMAStatements.S_mo_363969

open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_363969.main := by
  intro adjacent Word cyc prime trail
  let p : Word := ⟨8, ![0, 1, 2, 0, 1, 2, 0, 3, 4]⟩
  have hp : prime p := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [adjacent, cyc, p]
      revert i
      decide +kernel
    · intro i
      simp only [cyc, p]
      revert i
      decide +kernel
    · intro d
      simp only [cyc, p]
      revert d
      decide +kernel
  have hnt : ¬ trail p := by
    intro h
    have h03 : (0 : Fin 9) = 3 := h (a₁ := 0) (a₂ := 3) (by
      simp only [cyc, p]
      decide +kernel)
    exact absurd h03 (by decide)
  refine ⟨p, hp, hnt, ?_⟩
  intro S hS z hz0 hz1
  have hpS : p ∉ S := fun h => hnt (hS p h).2
  rw [Finset.prod_insert hpS]
  have hpos : 0 < ∏ w ∈ S, (1 - z ^ (w.1 + 1))⁻¹ := by
    apply Finset.prod_pos
    intro w _
    have : z ^ (w.1 + 1) < 1 := pow_lt_one₀ hz0.le hz1 (Nat.succ_ne_zero _)
    exact inv_pos.2 (by linarith)
  have h1 : 1 < (1 - z ^ (p.1 + 1))⁻¹ := by
    have h9 : 0 < z ^ (p.1 + 1) := pow_pos hz0 _
    have h10 : z ^ (p.1 + 1) < 1 := pow_lt_one₀ hz0.le hz1 (Nat.succ_ne_zero _)
    rw [lt_inv_comm₀ one_pos (by linarith)]
    simpa using h9
  nlinarith
