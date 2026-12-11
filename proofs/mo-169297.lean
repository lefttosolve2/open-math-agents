import OMAStatements.S_mo_169297
import Mathlib

namespace OMA.Mo169297
open Finset OMA.S_mo_169297
noncomputable section

variable {n d k : ℕ}

private theorem moves_ge (d k : ℕ) : 1 ≤ (moves d k : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := Move d k))

private theorem moves_pos (d k : ℕ) : 0 < (moves d k : ℝ) :=
  zero_lt_one.trans_le (moves_ge d k)

private theorem tail_eq (t : ℕ) (x : Config n d k) : tail t x = survival t x := by
  have count : ∀ t (x : Config n d k),
      (∑ w : Fin t → Move d k, pathSafe t x w) =
        survival t x * (moves d k : ℝ)^t := by
    intro t
    induction t with
    | zero =>
      intro x
      simp [pathSafe, survival]
    | succ t ih =>
      intro x
      by_cases h : adjacent x
      · simp [pathSafe, survival, h]
      · let e := Fin.consEquiv (fun _ : Fin (t+1) => Move d k)
        calc
          _ = ∑ p : Move d k × (Fin t → Move d k), pathSafe (t+1) x (e p) :=
            (Equiv.sum_comp e _).symm
          _ = (∑ m : Move d k, survival t (advance x m)) * (moves d k : ℝ)^t := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            simp [e, pathSafe, h, ih]
          _ = _ := by
            rw [survival, if_neg h, pow_succ]
            field_simp [ne_of_gt (moves_pos d k)]
  rw [tail, count, mul_div_cancel_right₀ _ (pow_ne_zero _ (moves_pos d k).ne')]

private theorem survival_nonneg (t : ℕ) (x : Config n d k) : 0 ≤ survival t x := by
  induction t generalizing x with
  | zero =>
    rw [survival]
    split <;> norm_num
  | succ t ih =>
    rw [survival]
    split
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun m _ => ih _) (moves_pos d k).le

private theorem survival_le_one (t : ℕ) (x : Config n d k) : survival t x ≤ 1 := by
  induction t generalizing x with
  | zero =>
    rw [survival]
    split <;> norm_num
  | succ t ih =>
    rw [survival]
    split
    · norm_num
    · apply (div_le_iff₀ (moves_pos d k)).2
      simpa [moves] using
        (Finset.sum_le_sum (s := (univ : Finset (Move d k))) fun m _ => ih (advance x m))

private def distance (x : Config n d k) : ℕ :=
  ∑ h : Fin (d+1), (shift (x 1) 0 true h - x 0 h).val

private theorem distance_le (x : Config n d k) : distance x ≤ block n d := by
  unfold distance block
  calc
    _ ≤ ∑ _h : Fin (d+1), (n+2) :=
      Finset.sum_le_sum fun _ _ => (ZMod.val_lt _).le
    _ = _ := by simp

private theorem adjacent_of_distance_zero (x : Config n d k)
    (h : distance x = 0) : adjacent x := by
  refine ⟨0, 1, ?_, 0, true, ?_⟩
  · intro e
    have := congrArg Fin.val e
    simp at this
  · funext i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (mem_univ i)
    exact (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz)).symm

private theorem distance_step (x : Config n d k) (hx : ¬ adjacent x) :
    ∃ m : Move d k, distance (advance x m) < distance x := by
  classical
  have h : ∃ i : Fin (d+1), (shift (x 1) 0 true i - x 0 i).val ≠ 0 := by
    by_contra! h
    exact hx (adjacent_of_distance_zero x (by simp [distance, h]))
  obtain ⟨i, hi⟩ := h
  let m : Move d k := (0, i, true)
  let z := shift (x 1) 0 true i - x 0 i
  have hcast : ((z.val - 1 : ℕ) : ZMod (n+2)) = z - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi), ZMod.natCast_zmod_val, Nat.cast_one]
  have hval : (z - 1).val < z.val := by
    rw [← hcast, ZMod.val_natCast_of_lt (by have := ZMod.val_lt z; omega)]
    exact Nat.sub_lt (Nat.pos_of_ne_zero hi) (by decide)
  have h10 : (1 : Fin (k+2)) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    simp at this
  refine ⟨m, ?_⟩
  unfold distance
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst j
      simpa [m, advance, shift, h10, z, sub_sub] using hval.le
    · simp [m, advance, shift, h10, hj]
  · refine ⟨i, mem_univ i, ?_⟩
    simpa [m, advance, shift, h10, z, sub_sub] using hval

private theorem inv_moves_le (d k : ℕ) : 1 / (moves d k : ℝ) ≤ 1 := by
  apply (div_le_iff₀ (moves_pos d k)).2
  simpa using moves_ge d k

private theorem escape (t : ℕ) (x : Config n d k) (hx : distance x ≤ t) :
    (1 / (moves d k : ℝ))^t ≤ 1 - survival t x := by
  induction t generalizing x with
  | zero =>
    have h := adjacent_of_distance_zero x (Nat.eq_zero_of_le_zero hx)
    simp [survival, h]
  | succ t ih =>
    by_cases h : adjacent x
    · simpa [survival, h] using
        (pow_le_one₀ (div_nonneg zero_le_one (moves_pos d k).le)
          (inv_moves_le d k) (n := t+1))
    · obtain ⟨m, hm⟩ := distance_step x h
      have hm' : distance (advance x m) ≤ t := by omega
      have hs : (∑ _m : Move d k, (1 : ℝ)) = (moves d k : ℝ) := by simp [moves]
      calc
        _ = (1 / (moves d k : ℝ))^t / (moves d k : ℝ) := by
          rw [pow_succ, mul_one_div]
        _ ≤ (1 - survival t (advance x m)) / (moves d k : ℝ) :=
          div_le_div_of_nonneg_right (ih _ hm') (moves_pos d k).le
        _ ≤ (∑ v : Move d k, (1 - survival t (advance x v))) / (moves d k : ℝ) := by
          apply div_le_div_of_nonneg_right _ (moves_pos d k).le
          exact Finset.single_le_sum (fun v _ => sub_nonneg.mpr (survival_le_one t _))
            (mem_univ m)
        _ = _ := by
          rw [Finset.sum_sub_distrib, hs, sub_div, div_self (moves_pos d k).ne',
            survival, if_neg h]

private theorem unit_pos (n d k : ℕ) : 0 < unitError n d k := by
  unfold unitError
  positivity [moves_pos d k]

private theorem unit_le_one (n d k : ℕ) : unitError n d k ≤ 1 :=
  pow_le_one₀ (div_nonneg zero_le_one (moves_pos d k).le) (inv_moves_le d k)

private theorem survival_block (x : Config n d k) :
    survival (block n d) x ≤ 1 - unitError n d k := by
  have h := escape (block n d) x (distance_le x)
  change unitError n d k ≤ 1 - survival (block n d) x at h
  linarith

private theorem survival_add_le {s : ℕ} {c : ℝ}
    (hc : ∀ y : Config n d k, survival s y ≤ c) (t : ℕ) (x : Config n d k) :
    survival (t+s) x ≤ c * survival t x := by
  induction t generalizing x with
  | zero =>
    cases s with
    | zero =>
      by_cases h : adjacent x
      · simp [survival, h]
      · simpa [survival, h] using hc x
    | succ s =>
      by_cases h : adjacent x
      · simp [survival, h]
      · simpa [survival, h] using hc x
  | succ t ih =>
    by_cases h : adjacent x
    · simp [Nat.succ_add, survival, h]
    · rw [Nat.succ_add, survival, if_neg h, survival, if_neg h,
        ← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ih (advance x m))
        (moves_pos d k).le

private theorem partial_mono {l m : ℕ} (h : l ≤ m) (x : Config n d k) :
    partialMean l x ≤ partialMean m x := by
  unfold partialMean
  exact Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h)
    (fun t _ _ => survival_nonneg t x)

private theorem partial_le_length (t : ℕ) (x : Config n d k) :
    partialMean t x ≤ (t : ℝ) := by
  unfold partialMean
  simpa using (Finset.sum_le_sum (s := range t) fun i _ => survival_le_one i x)

private theorem partial_add_le {m : ℕ} {c : ℝ}
    (hc : ∀ y : Config n d k, survival m y ≤ c) (l : ℕ) (x : Config n d k) :
    partialMean (m+l) x ≤ partialMean m x + c * partialMean l x := by
  unfold partialMean
  rw [Finset.sum_range_add, Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro t _
  rw [Nat.add_comm m t]
  exact survival_add_le hc t x

private theorem partial_uniform (m : ℕ) (x : Config n d k) :
    partialMean m x ≤ (block n d : ℝ) / unitError n d k := by
  have hB : 0 < block n d := by unfold block; positivity
  have he := unit_pos n d k
  have hr : 0 ≤ 1 - unitError n d k := sub_nonneg.mpr (unit_le_one n d k)
  have heq : unitError n d k * ((block n d : ℝ) / unitError n d k) = (block n d : ℝ) := by
    field_simp [he.ne']
  have aux : ∀ j : ℕ, partialMean (j * block n d) x ≤
      (block n d : ℝ) / unitError n d k := by
    intro j
    induction j with
    | zero => simpa [partialMean] using
        (div_nonneg (Nat.cast_nonneg (block n d)) he.le)
    | succ j ih =>
      rw [Nat.succ_mul, Nat.add_comm]
      calc
        _ ≤ partialMean (block n d) x +
              (1 - unitError n d k) * partialMean (j * block n d) x :=
            partial_add_le survival_block _ x
        _ ≤ (block n d : ℝ) +
              (1 - unitError n d k) * ((block n d : ℝ) / unitError n d k) :=
            add_le_add (partial_le_length _ x) (mul_le_mul_of_nonneg_left ih hr)
        _ = _ := by linarith only [heq]
  refine (partial_mono (x := x) ?_).trans (aux m)
  simpa using (Nat.mul_le_mul_left m hB)

private theorem survival_summable (x : Config n d k) :
    Summable (fun t => survival t x) :=
  summable_of_sum_range_le (fun t => survival_nonneg t x) (fun m => partial_uniform m x)

private theorem mean_eq (x : Config n d k) : mean x = ∑' t, survival t x := by
  simp only [mean, tail_eq]

private theorem partial_le_mean (m : ℕ) (x : Config n d k) :
    partialMean m x ≤ mean x := by
  rw [mean_eq]
  exact (survival_summable x).sum_le_tsum (range m) (fun t _ => survival_nonneg t x)

private theorem mean_le {m : ℕ} {c C : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ y : Config n d k, survival m y ≤ c)
    (hC : ∀ l (y : Config n d k), partialMean l y ≤ C) (x : Config n d k) :
    mean x ≤ partialMean m x + c * C := by
  rw [mean_eq]
  apply Real.tsum_le_of_sum_range_le (fun t => survival_nonneg t x)
  intro l
  exact (partial_mono (Nat.le_add_left l m) x).trans
    ((partial_add_le hc l x).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hC l x) hc0) _))

private theorem survival_blocks (j : ℕ) (x : Config n d k) :
    survival (j * block n d) x ≤ (1 - unitError n d k)^j := by
  induction j with
  | zero => simpa using survival_le_one 0 x
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ']
    exact (survival_add_le survival_block _ x).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (unit_le_one n d k)))

private theorem le_worst (f : Config n d k → ℝ) (x : Config n d k) :
    f x ≤ worst f :=
  Finset.le_sup' f (mem_univ x)

private theorem worst_le (f : Config n d k → ℝ) {c : ℝ} (h : ∀ x, f x ≤ c) :
    worst f ≤ c :=
  (Finset.sup'_le_iff Finset.univ_nonempty f).mpr (fun x _ => h x)

end
end OMA.Mo169297

open OMA.Mo169297 OMA.S_mo_169297 in
theorem OMA.solution : type_of% @OMA.S_mo_169297.main := by
  intro n d k
  refine ⟨tail_eq, ?_, ?_⟩
  · intro j x
    refine ⟨partial_le_mean _ x, ?_⟩
    exact mean_le (pow_nonneg (sub_nonneg.mpr (unit_le_one n d k)) j)
      (survival_blocks j) partial_uniform x
  · intro m hm
    let q := worst (@survival n d k m)
    let a := worst (@partialMean n d k m)
    let W := worst (@mean n d k)
    change q < 1 ∧ a ≤ W ∧ W ≤ a / (1 - q)
    have hq : q < 1 := by
      have hb : ∀ x : Config n d k, survival m x ≤ 1 - unitError n d k := by
        intro x
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
        exact (survival_add_le (fun y => survival_le_one s y) (block n d) x).trans
          (by simpa using survival_block x)
      exact (worst_le _ hb).trans_lt (sub_lt_self _ (unit_pos n d k))
    have hq0 : 0 ≤ q :=
      (survival_nonneg m (default : Config n d k)).trans (le_worst _ _)
    have ha : a ≤ W := worst_le _ fun x => (partial_le_mean m x).trans (le_worst _ x)
    refine ⟨hq, ha, (le_div_iff₀ (sub_pos.mpr hq)).2 ?_⟩
    have hW : W ≤ a + q * W := by
      apply worst_le
      intro x
      exact (mean_le hq0 (le_worst _) (fun l y =>
        (partial_le_mean l y).trans (le_worst _ y)) x).trans
        (add_le_add_left (le_worst _ x) _)
    linarith only [hW]
