import OMAStatements.S_mo_26276

open scoped BigOperators
open OMA.S_mo_26276

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26276.main) := by
  intro h
  -- The coefficient +5 forces the projective singular locus to be empty.
  have : IsEmpty ↥(singularPoints 0) := by
    refine ⟨?_⟩
    rintro ⟨p, hp⟩
    rcases hp with ⟨x, hx, _, _, hgrad⟩
    let P : ℂ := ∏ i, x i
    have hcoord (i : Fin 5) : x i ^ 5 = -P := by
      have hprod : x i * (∏ j ∈ Finset.univ.erase i, x j) = P :=
        Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)
      have hi := hgrad i
      rw [add_zero] at hi
      linear_combination x i / 5 * hi - hprod
    have hpower : P ^ 5 = (-P) ^ 5 := by
      calc
        P ^ 5 = ∏ i, x i ^ 5 := (Finset.prod_pow Finset.univ 5 x).symm
        _ = ∏ _i : Fin 5, (-P) := Finset.prod_congr rfl fun i _ => hcoord i
        _ = (-P) ^ 5 := by simp
    have hzero : (2 : ℂ) * P ^ 5 = 0 := by linear_combination hpower
    have hP : P = 0 := (pow_eq_zero_iff (by decide : (5 : ℕ) ≠ 0)).mp
      ((mul_eq_zero.mp hzero).resolve_left (by norm_num))
    apply hx
    funext i
    apply (pow_eq_zero_iff (by decide : (5 : ℕ) ≠ 0)).mp
    simpa [hP] using hcoord i
  have hcard := h.1
  rw [Nat.card_of_isEmpty] at hcard
  exact (by decide : (0 : ℕ) ≠ 125) hcard
