import OMAStatements.S_mo_112703
open OMA.S_mo_112703
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_112703.main := by
  classical
  intro N target w δ hN htarget hw hw₁ hδ hδ₁ C t m
  let L := Real.log (1 / δ)
  let g := target / w - target
  let A := (N : ℝ) * L * Real.exp (target * t)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hδ).2 (by simpa using hδ₁))
  have hg : 0 < g := by
    change 0 < target / w - target
    exact sub_pos.mpr ((lt_div_iff₀ hw).2 (by nlinarith))
  have hC : 1 ≤ C := by
    change 1 ≤ (N : ℝ) * L + 1
    linarith [mul_nonneg hN'.le hL.le]
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hCδ : 1 < C / δ := (lt_div_iff₀ hδ).2 (by simpa using hδ₁.trans_le hC)
  have ht : 0 ≤ t := div_nonneg (Real.log_pos hCδ).le hg.le
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hN'.le hL.le) (Real.exp_pos _).le
  have hm : A ≤ (m : ℝ) := Nat.le_ceil A
  have hm' : (m : ℝ) ≤ A + 1 := (Nat.ceil_lt_add_one hA).le
  have hgap : Real.exp (-(g * t)) = δ / C := by
    have hgt : g * t = Real.log (C / δ) := by
      change g * (Real.log (C / δ) / g) = _
      field_simp [hg.ne']
    rw [hgt, Real.exp_neg, Real.exp_log (div_pos hCpos hδ)]
    field_simp [hCpos.ne', hδ.ne']
  have hinv : Real.exp (target * t) * Real.exp (-(target * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hEt : Real.exp (-(target * t)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [mul_nonneg htarget.le ht])
  have hmEt : (m : ℝ) * Real.exp (-(target * t)) ≤ C := by
    calc
      _ ≤ (A + 1) * Real.exp (-(target * t)) :=
        mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
      _ = (N : ℝ) * L + Real.exp (-(target * t)) := by
        dsimp only [A]
        rw [add_mul, mul_assoc ((N : ℝ) * L), hinv, mul_one, one_mul]
      _ ≤ C := by
        change (N : ℝ) * L + Real.exp (-(target * t)) ≤ (N : ℝ) * L + 1
        exact add_le_add (le_refl _) hEt
  have hupper : (m : ℝ) * Real.exp (-(target / w) * t) ≤ δ := by
    have he : Real.exp (-(target / w) * t) =
        Real.exp (-(target * t)) * Real.exp (-(g * t)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [g]
      ring
    calc
      _ = ((m : ℝ) * Real.exp (-(target * t))) * Real.exp (-(g * t)) := by
        rw [he, mul_assoc]
      _ ≤ C * Real.exp (-(g * t)) := mul_le_mul_of_nonneg_right hmEt (Real.exp_pos _).le
      _ = δ := by
        rw [hgap]
        field_simp [hCpos.ne']
  refine ⟨ht, ?_⟩
  intro rates hsep Ω inst μ hprob X hX hind htail
  let p := mixtureTail N rates t
  change ∀ j, μ.real (X j ⁻¹' Ioi t) = p at htail
  constructor
  · intro habsent
    have hp : p ≤ Real.exp (-(target / w) * t) := by
      change (∑ j, Real.exp (-(rates j) * t)) / (N : ℝ) ≤ _
      apply (div_le_iff₀ hN').2
      calc
        _ ≤ ∑ _j : Fin N, Real.exp (-(target / w) * t) :=
          Finset.sum_le_sum (fun j _ => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg ((hsep j).resolve_left (habsent j))) ht))
        _ = _ := by simp [mul_comm]
    calc
      _ ≤ ∑ j, μ.real (X j ⁻¹' Ioi t) := measureReal_iUnion_fintype_le _
      _ = (m : ℝ) * p := by simp [htail]
      _ ≤ (m : ℝ) * Real.exp (-(target / w) * t) :=
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ ≤ δ := hupper
  · rintro ⟨j, hj⟩
    have hp : Real.exp (-(target * t)) / (N : ℝ) ≤ p := by
      change _ ≤ (∑ i, Real.exp (-(rates i) * t)) / (N : ℝ)
      apply div_le_div_of_nonneg_right _ hN'.le
      simpa only [hj, neg_mul] using
        (Finset.single_le_sum (f := fun i : Fin N => Real.exp (-(rates i) * t))
          (fun i _ => (Real.exp_pos (-(rates i) * t)).le) (Finset.mem_univ j))
    have hmp : L ≤ (m : ℝ) * p := by
      calc
        L = A * (Real.exp (-(target * t)) / (N : ℝ)) := by
          symm
          calc
            _ = L * (Real.exp (target * t) * Real.exp (-(target * t))) := by
              dsimp only [A]
              field_simp [hN'.ne']
            _ = L := by rw [hinv, mul_one]
        _ ≤ (m : ℝ) * (Real.exp (-(target * t)) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hm (div_nonneg (Real.exp_pos _).le hN'.le)
        _ ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    have hcomp (i : Fin m) : μ.real (X i ⁻¹' Iic t) = 1 - p := by
      have heq : X i ⁻¹' Iic t = (X i ⁻¹' Ioi t)ᶜ := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_Ioi, not_lt]
      rw [heq, measureReal_compl (hX i measurableSet_Ioi), htail i]
      simp
    have hinter : μ.real (⋂ i, X i ⁻¹' Iic t) = ∏ i, μ.real (X i ⁻¹' Iic t) := by
      have h := hind.measure_inter_preimage_eq_mul Finset.univ
        (sets := fun _ => Iic t) (fun _ _ => measurableSet_Iic)
      simp only [Finset.mem_univ, iInter_true] at h
      simpa only [measureReal_def, ENNReal.toReal_prod] using congrArg ENNReal.toReal h
    calc
      _ = ∏ i, μ.real (X i ⁻¹' Iic t) := hinter
      _ ≤ ∏ _i : Fin m, Real.exp (-p) := by
        refine Finset.prod_le_prod (fun i _ => measureReal_nonneg) ?_
        intro i _
        rw [hcomp i]
        linarith [Real.add_one_le_exp (-p)]
      _ = Real.exp (-((m : ℝ) * p)) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
          mul_neg]
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (neg_le_neg hmp)
      _ = δ := by
        dsimp only [L]
        rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]
        simp
