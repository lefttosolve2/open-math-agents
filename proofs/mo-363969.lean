import OMAStatements.S_mo_363969

open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_363969.main := by
  dsimp only
  let p : Σ n : ℕ, Fin (n + 1) → Fin 5 := ⟨8, ![0, 1, 2, 0, 1, 2, 0, 3, 4]⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · classical
    have walk : ∀ i : Fin 9,
        let u := p.2 i
        let v := p.2 ⟨(i + 1) % 9, Nat.mod_lt _ (by decide)⟩
        u ≠ v ∧ ((u ≤ 2 ∧ v ≤ 2) ∨ ((u = 0 ∨ 3 ≤ u) ∧ (v = 0 ∨ 3 ≤ v))) := by
      decide
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simpa [Nat.mod_eq_of_lt i.isLt] using walk i
    · intro i
      have h : ∀ i : Fin 9, p.2 i ≠ p.2 ⟨(i + 2) % 9, Nat.mod_lt _ (by decide)⟩ := by
        decide
      simpa [Nat.mod_eq_of_lt i.isLt] using h i
    · intro d hd hdiv
      have h : ∀ d : Fin 9, 0 < d.val → d.val ∣ 9 →
          ∃ i : Fin 9, p.2 i ≠ p.2 ⟨(i + d.val) % 9, Nat.mod_lt _ (by decide)⟩ := by
        decide
      obtain ⟨i, hi⟩ := h d hd hdiv
      exact ⟨i, by simpa [show p.1 + 1 = 9 from rfl, Nat.mod_eq_of_lt i.isLt] using hi⟩
  · intro h
    have he := h (a₁ := (0 : Fin 9)) (a₂ := (3 : Fin 9)) (by rfl)
    exact (by decide : (0 : Fin 9) ≠ 3) he
  · intro S hS z hz hz1
    have hp : p ∉ S := by
      intro hm
      have ht := (hS p hm).2
      have he := ht (a₁ := (0 : Fin 9)) (a₂ := (3 : Fin 9)) (by rfl)
      exact (by decide : (0 : Fin 9) ≠ 3) he
    rw [Finset.prod_insert hp]
    have hpos (w : Σ n : ℕ, Fin (n + 1) → Fin 5) :
        0 < 1 - z ^ (w.1 + 1) :=
      sub_pos.mpr (pow_lt_one₀ hz.le hz1 (Nat.succ_ne_zero _))
    have hprod : 0 < ∏ w ∈ S, (1 - z ^ (w.1 + 1))⁻¹ :=
      Finset.prod_pos fun w _ => inv_pos.mpr (hpos w)
    have hfac : 1 < (1 - z ^ (p.1 + 1))⁻¹ := by
      apply (lt_inv_comm₀ zero_lt_one (hpos p)).2
      simpa using (pow_pos hz (p.1 + 1))
    simpa using mul_lt_mul_of_pos_right hfac hprod
