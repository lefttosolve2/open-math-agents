import OMAStatements.S_mo_387185
import Mathlib

open BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_387185.main := by
  intro m
  classical
  have col : ∀ j : Fin (m + 1),
      (Finset.univ.filter
        (fun i : Fin m => OMA.S_mo_387185.A m i j ≠ 0)).card ≤ 2 := by
    cases m with
    | zero =>
        intro j
        simp
    | succ n =>
        intro j
        let a : Fin (n + 1) :=
          if h : ∃ i : Fin (n + 1), j = Fin.castSucc i then
            Classical.choose h
          else 0
        let b : Fin (n + 1) :=
          if h : ∃ i : Fin (n + 1), j = Fin.succ i then
            Classical.choose h
          else 0
        have ha (h : ∃ i : Fin (n + 1), j = Fin.castSucc i) :
            j = Fin.castSucc a := by
          simp only [a, dif_pos h]
          exact Classical.choose_spec h
        have hb (h : ∃ i : Fin (n + 1), j = Fin.succ i) :
            j = Fin.succ b := by
          simp only [b, dif_pos h]
          exact Classical.choose_spec h
        have hsub :
            (Finset.univ.filter
              (fun i : Fin (n + 1) =>
                OMA.S_mo_387185.A (n + 1) i j ≠ 0)) ⊆
              ({a, b} : Finset (Fin (n + 1))) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have hcases : j = Fin.castSucc i ∨ j = Fin.succ i := by
            by_cases h₁ : j = Fin.castSucc i
            · exact Or.inl h₁
            · by_cases h₂ : j = Fin.succ i
              · exact Or.inr h₂
              · exfalso
                apply hi
                simp [OMA.S_mo_387185.A, h₁, h₂]
          rcases hcases with h | h
          · apply Or.inl
            apply Fin.ext
            have hval := congrArg Fin.val (h.symm.trans (ha ⟨i, h⟩))
            simpa only [Fin.val_castSucc] using hval
          · apply Or.inr
            apply Fin.ext
            have hval := congrArg Fin.val (h.symm.trans (hb ⟨i, h⟩))
            simp only [Fin.val_succ] at hval
            omega
        refine (Finset.card_le_card hsub).trans ?_
        simpa using
          (Finset.card_insert_le a ({b} : Finset (Fin (n + 1))))
  have eval : ∀ (v : Fin (m + 1) → ℤ) (i : Fin m),
      (OMA.S_mo_387185.A m).mulVec v i =
        -2 * v (Fin.castSucc i) + v (Fin.succ i) := by
    intro v i
    have hne : Fin.castSucc i ≠ Fin.succ i := by
      intro h
      have hval : i.val = i.val + 1 := by
        simpa only [Fin.val_castSucc, Fin.val_succ] using congrArg Fin.val h
      omega
    change (∑ j : Fin (m + 1), OMA.S_mo_387185.A m i j * v j) =
      -2 * v (Fin.castSucc i) + v (Fin.succ i)
    have hsum :
        (∑ j : Fin (m + 1), OMA.S_mo_387185.A m i j * v j) =
          Finset.sum ({Fin.castSucc i, Fin.succ i} : Finset (Fin (m + 1)))
            (fun j => OMA.S_mo_387185.A m i j * v j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [OMA.S_mo_387185.A, hx.1, hx.2]
    rw [hsum, Finset.sum_pair hne]
    simp [OMA.S_mo_387185.A, hne.symm]
  have row : ∀ i : Fin m,
      (Finset.univ.filter
        (fun j : Fin (m + 1) => OMA.S_mo_387185.A m i j ≠ 0)).card ≤ 2 := by
    intro i
    have hsub :
        (Finset.univ.filter
          (fun j : Fin (m + 1) => OMA.S_mo_387185.A m i j ≠ 0)) ⊆
          ({Fin.castSucc i, Fin.succ i} : Finset (Fin (m + 1))) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h₁ : j = Fin.castSucc i
      · exact Or.inl h₁
      · by_cases h₂ : j = Fin.succ i
        · exact Or.inr h₂
        · exfalso
          apply hj
          simp [OMA.S_mo_387185.A, h₁, h₂]
    refine (Finset.card_le_card hsub).trans ?_
    simpa using
      (Finset.card_insert_le (Fin.castSucc i)
        ({Fin.succ i} : Finset (Fin (m + 1))))
  have kernel : ∀ v : Fin (m + 1) → ℤ,
      (OMA.S_mo_387185.A m).mulVec v = 0 →
        ∃ c : ℤ, v = c • OMA.S_mo_387185.g m := by
    intro v hv
    have step : ∀ i : Fin m,
        v (Fin.succ i) = 2 * v (Fin.castSucc i) := by
      intro i
      have hi := congrFun hv i
      rw [eval v i] at hi
      simp only [Pi.zero_apply] at hi
      linarith
    have formula : ∀ i : Fin (m + 1),
        v i = v 0 * (2 : ℤ) ^ i.val := by
      intro i
      refine Fin.induction ?_ ?_ i
      · simp
      · intro j hj
        rw [step j, hj]
        simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
        ring
    refine ⟨v 0, ?_⟩
    funext i
    simpa only [Pi.smul_apply, smul_eq_mul, OMA.S_mo_387185.g] using formula i
  have gker : (OMA.S_mo_387185.A m).mulVec (OMA.S_mo_387185.g m) = 0 := by
    funext i
    rw [eval (OMA.S_mo_387185.g m) i]
    simp only [Pi.zero_apply, OMA.S_mo_387185.g, Fin.val_castSucc,
      Fin.val_succ, pow_succ]
    ring
  have norm : ∀ v : Fin (m + 1) → ℤ,
      (OMA.S_mo_387185.A m).mulVec v = 0 → v ≠ 0 →
        (∑ i : Fin (m + 1), (v i) ^ 2) ≥ (4 : ℤ) ^ m := by
    intro v hv hv0
    obtain ⟨c, hcv⟩ := kernel v hv
    have hc : c ≠ 0 := by
      intro hc0
      apply hv0
      rw [hcv, hc0]
      simp
    have hlast : v (Fin.last m) = c * (2 : ℤ) ^ m := by
      rw [hcv]
      simp only [Pi.smul_apply, smul_eq_mul, OMA.S_mo_387185.g, Fin.val_last]
    have hsum : (v (Fin.last m)) ^ 2 ≤ ∑ i : Fin (m + 1), (v i) ^ 2 := by
      exact Finset.single_le_sum
        (fun i _ => sq_nonneg (v i)) (Finset.mem_univ (Fin.last m))
    have hc2 : 1 ≤ c ^ 2 := by
      have hpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      omega
    have hpow : (4 : ℤ) ^ m = ((2 : ℤ) ^ m) ^ 2 := by
      calc
        (4 : ℤ) ^ m = (2 ^ 2 : ℤ) ^ m := by norm_num
        _ = (2 : ℤ) ^ (2 * m) := (pow_mul (2 : ℤ) 2 m).symm
        _ = (2 : ℤ) ^ (m * 2) := by rw [Nat.mul_comm]
        _ = ((2 : ℤ) ^ m) ^ 2 := pow_mul (2 : ℤ) m 2
    have hfinal : (4 : ℤ) ^ m ≤ (v (Fin.last m)) ^ 2 := by
      rw [hpow, hlast, mul_pow]
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hc2 (sq_nonneg ((2 : ℤ) ^ m)))
    exact hfinal.trans hsum
  exact ⟨row, col, kernel, norm, gker⟩
