import OMAReductions.R_oeis_a375204_R1_H2_R1

/-!
# Step `oeis-a375204.R1.H2.R1.H1`

For every `n < 43`, a finite check over coordinates `< 7` shows that either `n` has a
three-square representation with first coordinate `< 3` (giving `a n ≤ 2 < 3`), or `n` has no
three-square representation at all (giving `a n = -1 < 3`).
-/

namespace A375204R1H2R1H1Proof

open OMA.S_oeis_a375204

private lemma cases_lt_43 :
    ∀ m : Fin 43,
      (∃ x : Fin 3, ∃ y z : Fin 7, m.val = x.val ^ 2 + y.val ^ 2 + z.val ^ 2) ∨
      (∀ x y z : Fin 7, x.val ^ 2 + y.val ^ 2 + z.val ^ 2 ≠ m.val) := by
  decide

private lemma lt_seven_of_sq_lt_43 {v : ℕ} (hv : v ^ 2 < 43) : v < 7 := by
  by_contra hge
  have h7 : 7 ≤ v := Nat.le_of_not_lt hge
  have h49 : 49 ≤ v ^ 2 := Nat.pow_le_pow_left h7 2
  omega

end A375204R1H2R1H1Proof

theorem OMA.solution : OMA.R_oeis_a375204_R1_H2_R1.H1 := by
  classical
  intro n hn
  rcases A375204R1H2R1H1Proof.cases_lt_43 ⟨n, hn⟩ with ⟨x, y, z, hsum⟩ | hnone
  · have hw : ∃ y' z' : ℤ, (n : ℤ) = (x.val : ℤ) ^ 2 + y' ^ 2 + z' ^ 2 := by
      refine ⟨(y.val : ℤ), (z.val : ℤ), ?_⟩
      exact_mod_cast hsum
    have hex : ∃ u : ℕ, ∃ y' z' : ℤ, (n : ℤ) = (u : ℤ) ^ 2 + y' ^ 2 + z' ^ 2 := ⟨x.val, hw⟩
    have hle : Nat.find hex ≤ x.val := Nat.find_min' hex hw
    have hlt : Nat.find hex < 3 := lt_of_le_of_lt hle x.isLt
    unfold OMA.S_oeis_a375204.a
    rw [dif_pos hex]
    exact_mod_cast hlt
  · have hneg : ¬ ∃ u : ℕ, ∃ y' z' : ℤ, (n : ℤ) = (u : ℤ) ^ 2 + y' ^ 2 + z' ^ 2 := by
      rintro ⟨u, y', z', heq⟩
      have hnat : u ^ 2 + y'.natAbs ^ 2 + z'.natAbs ^ 2 = n := by
        have hcast : (u : ℤ) ^ 2 + (y'.natAbs : ℤ) ^ 2 + (z'.natAbs : ℤ) ^ 2 = (n : ℤ) := by
          simpa only [Int.natCast_natAbs, sq_abs] using heq.symm
        exact_mod_cast hcast
      have hu : u < 7 := A375204R1H2R1H1Proof.lt_seven_of_sq_lt_43 (by omega)
      have hy : y'.natAbs < 7 := A375204R1H2R1H1Proof.lt_seven_of_sq_lt_43 (by omega)
      have hz : z'.natAbs < 7 := A375204R1H2R1H1Proof.lt_seven_of_sq_lt_43 (by omega)
      exact hnone ⟨u, hu⟩ ⟨y'.natAbs, hy⟩ ⟨z'.natAbs, hz⟩ hnat
    unfold OMA.S_oeis_a375204.a
    rw [dif_neg hneg]
    decide
