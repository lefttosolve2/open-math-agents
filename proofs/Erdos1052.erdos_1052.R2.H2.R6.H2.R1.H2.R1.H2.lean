import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.OrderIsoNat

private lemma fixed_length (t : ℚ) (k : ℕ) :
    {a : ℕ | ∃ d : Fin k → ℕ, (∀ j, 0 < d j) ∧
      (1 + 1 / (2 : ℚ)^a) * (∏ j, (1 + 1 / (d j : ℚ))) = t}.Finite := by
  classical
  by_contra hinf
  let A := {a : ℕ | ∃ d : Fin k → ℕ, (∀ j, 0 < d j) ∧
      (1 + 1 / (2 : ℚ)^a) * (∏ j, (1 + 1 / (d j : ℚ))) = t}
  have : Infinite A := Set.infinite_coe_iff.mpr hinf
  let a := Nat.Subtype.orderIsoOfNat A
  choose d hd he using fun n : ℕ => (a n).property
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le d
  have ha : (a m).val < (a n).val := a.strictMono hmn
  have hp : (∏ j, (1 + 1 / (d n j : ℚ))) ≤ ∏ j, (1 + 1 / (d m j : ℚ)) := by
    apply Finset.prod_le_prod
    · intros
      positivity
    · intro j _
      apply add_le_add_right
      exact one_div_le_one_div_of_le (show 0 < (d m j : ℚ) by exact_mod_cast hd m j)
        (by exact_mod_cast hle j)
  have hpow : (2 : ℚ)^(a m).val < 2^(a n).val := pow_lt_pow_right₀ (by norm_num) ha
  have hfactor := add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) hpow) (1 : ℚ)
  have hprod : 0 < ∏ j, (1 + 1 / (d n j : ℚ)) :=
    Finset.prod_pos fun _ _ => by positivity
  have h := mul_lt_mul_of_pos_right hfactor hprod
  have h' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 + 1 / (2 : ℚ)^(a m).val by positivity)
  exact (lt_irrefl t) (by simpa only [he n, he m] using h.trans_le h')

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1.H2 := by
  classical
  intro t K
  apply (Set.finite_iUnion fun k : Fin (K + 1) => fixed_length t k.val).subset
  rintro a ⟨S, hsize, hpos, he⟩
  refine Set.mem_iUnion.mpr ⟨⟨S.card, by omega⟩, ?_⟩
  let e := S.equivFin.symm
  refine ⟨fun j => (e j).val, fun j => hpos _ (e j).property, ?_⟩
  have hp := Fintype.prod_equiv e (fun j => 1 + 1 / ((e j).val : ℚ))
    (fun p : S => 1 + 1 / (p.val : ℚ)) (fun _ => rfl)
  rw [hp]
  rw [← Finset.prod_finset_coe (fun p : ℕ => 1 + 1 / (p : ℚ)) S] at he
  exact he
