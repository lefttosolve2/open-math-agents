import OMAStatements.S_mo_417611

open Finset OMA.S_mo_417611

private theorem sum_graph {d : ℕ} {S : Type} [Fintype S] (w z : S → ℚ) :
    (∑ h : Edge d → S, (∏ e, w (h e)) *
      ∏ v : Fin d, ∑ e : Incident v, z (h e.val)) =
    ∑ f : (v : Fin d) → Incident v, ∏ e : Edge d,
      ∑ s : S, w s * z s ^ Fintype.card {v : Fin d // (f v).val = e} := by
  classical
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  let g (v : Fin d) := (f v).val
  have group (h : Edge d → S) :
      (∏ v, z (h (g v))) =
        ∏ e, z (h e) ^ Fintype.card {v : Fin d // g v = e} := by
    simpa only [Finset.prod_const, card_univ] using
      (Fintype.prod_fiberwise' g (fun e ↦ z (h e))).symm
  change (∑ h : Edge d → S, (∏ e, w (h e)) * ∏ v, z (h (g v))) =
    ∑ h : Edge d → S, ∏ e, w (h e) * z (h e) ^ Fintype.card {v : Fin d // g v = e}
  simp only [group, Finset.prod_mul_distrib]

private theorem incidence_card_le_two {d : ℕ} (f : (v : Fin d) → Incident v) (e : Edge d) :
    Fintype.card {v : Fin d // (f v).val = e} ≤ 2 := by
  classical
  have hsub : (univ.filter (fun v : Fin d ↦ (f v).val = e)) ⊆ {e.val.1, e.val.2} := by
    intro v hv
    have hf := (f v).prop
    rw [(mem_filter.mp hv).2] at hf
    simpa [eq_comm] using hf
  have hc := card_le_card hsub
  rw [card_insert_of_notMem (by simpa using e.prop.ne), card_singleton] at hc
  simpa only [Fintype.card_subtype] using hc

private theorem first_moment (r : ℕ) :
    (∑ i : Fin r, ((i.val : ℚ) + 1)) = (r : ℚ) * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, ih, Fin.val_last, Nat.cast_succ]
    ring

private theorem second_moment (r : ℕ) :
    (∑ i : Fin r, ((i.val : ℚ) + 1) ^ 2) =
      (r : ℚ) * (r + 1) * (2 * r + 1) / 6 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, ih, Fin.val_last, Nat.cast_succ]
    ring

private theorem moments_eq (r m : ℕ) (hm : m ≤ 2) :
    (∑ i : Fin r, 1 * ((i.val : ℚ) + 1) ^ m) =
      ∑ b : Bool, (if b then weight r else (r : ℚ) - weight r) *
        (if b then node r else 0) ^ m := by
  have hn : node r ≠ 0 := by unfold node; positivity
  interval_cases m
  · simp [nsmul_eq_mul]
  · simp only [pow_one, one_mul, Fintype.sum_bool, Bool.false_eq_true, if_false,
      if_true, mul_zero, first_moment]
    unfold weight
    field_simp
    ring
  · simp only [one_mul, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true,
      zero_pow (by decide : 2 ≠ 0), mul_zero, second_moment]
    unfold weight
    field_simp
    unfold node
    ring

theorem OMA.solution : type_of% @OMA.S_mo_417611.main := by
  intro d r
  calc
    _ = ∑ f : (v : Fin d) → Incident v, ∏ e : Edge d,
           ∑ i : Fin r, 1 * ((i.val : ℚ) + 1) ^ Fintype.card {v : Fin d // (f v).val = e} := by
           simpa only [Finset.prod_const_one, one_mul] using
             (sum_graph (d := d) (S := Fin r) (fun _ ↦ 1) (fun i ↦ (i.val : ℚ) + 1))
    _ = _ := by
      rw [sum_graph (d := d) (S := Bool)
        (fun b ↦ if b then weight r else (r : ℚ) - weight r)
        (fun b ↦ if b then node r else 0)]
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.prod_congr rfl
      intro e _
      exact moments_eq r _ (incidence_card_le_two f e)
