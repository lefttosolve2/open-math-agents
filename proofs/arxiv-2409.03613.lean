import OMAStatements.S_arxiv_2409_03613

open OMA.S_arxiv_2409_03613
open Finset Real

namespace OMA.S_arxiv_2409_03613

variable {N : ℕ} [NeZero N]

-- adapted from `shift_add_sum` in proofs/Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H1.R2.H2.R1.H1.lean
private lemma shift_add_sum (a : ZMod N) (f : ZMod N → ℝ) :
    ∑ i, f (i + a) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

private def residueEquiv : Fin N ≃ ZMod N where
  toFun k := (k.val : ZMod N)
  invFun i := ⟨i.val, i.val_lt⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv := ZMod.natCast_zmod_val

private noncomputable def arcSum (Y : ZMod N → ℝ) (i : ZMod N) (k : ℕ) : ℝ :=
  ∑ m ∈ range k, Y (i + (m : ZMod N))

omit [NeZero N] in
private lemma arcSum_succ (Y : ZMod N → ℝ) (i : ZMod N) (k : ℕ) :
    arcSum Y i (k + 1) = arcSum Y i k + Y (i + (k : ZMod N)) :=
  sum_range_succ _ _

omit [NeZero N] in
private lemma arcSum_succ_start (Y : ZMod N → ℝ) (i : ZMod N) (k : ℕ) :
    arcSum Y i (k + 1) = Y i + arcSum Y (i + 1) k := by
  simp only [arcSum, sum_range_succ', Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro m _
  congr 1
  abel

private lemma arcSum_full (Y : ZMod N → ℝ) (i : ZMod N) :
    arcSum Y i N = ∑ j, Y j := by
  calc
    arcSum Y i N = ∑ m : Fin N, Y (i + (m.val : ZMod N)) :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ j : ZMod N, Y (j + i) := by
      refine Fintype.sum_equiv residueEquiv _ _ fun m => ?_
      change Y (i + (m.val : ZMod N)) = Y ((m.val : ZMod N) + i)
      rw [add_comm]
    _ = _ := shift_add_sum i Y

private noncomputable def weight (Y : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  ∑ k ∈ range N, exp (arcSum Y i (k + 1))

private lemma weight_eq (Y : ZMod N → ℝ) (i : ZMod N) :
    weight Y i = ∑ j, exp (cycSum Y i j) := by
  let e := (residueEquiv (N := N)).trans (Equiv.addLeft i)
  calc
    weight Y i = ∑ k : Fin N, exp (arcSum Y i (k.val + 1)) :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ j, exp (cycSum Y i j) := by
      refine Fintype.sum_equiv e _ _ fun k => ?_
      have hk : e k - i = (k.val : ZMod N) := by
        change i + (k.val : ZMod N) - i = _
        abel
      rw [cycSum, hk, ZMod.val_natCast_of_lt k.isLt]
      rfl

private lemma weight_pos (Y : ZMod N → ℝ) (i : ZMod N) : 0 < weight Y i := by
  apply sum_pos (fun _ _ => exp_pos _)
  exact ⟨0, mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne N))⟩

private lemma T_eq (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) :
    T X₁ X₂ i = X₁ i +
      log (weight (fun j => X₂ j - X₁ j) i / weight (fun j => X₂ j - X₁ j) (i + 1)) := by
  rw [T, weight_eq, weight_eq]

private lemma sum_T (X₁ X₂ : ZMod N → ℝ) :
    ∑ i, T X₁ X₂ i = ∑ i, X₁ i := by
  simp_rw [T_eq, log_div (weight_pos _ _).ne' (weight_pos _ _).ne']
  rw [sum_add_distrib, sum_sub_distrib,
    shift_add_sum 1 (fun i => log (weight (fun j => X₂ j - X₁ j) i)), sub_self, add_zero]

-- Shifting the start of each arc replaces the empty arc by a full turn.
private lemma weight_shift (Y : ZMod N → ℝ) (i : ZMod N) :
    weight Y i = exp (Y i) * (weight Y (i + 1) + 1 - exp (∑ j, Y j)) := by
  have h := sum_range_sub (fun k => exp (arcSum Y (i + 1) k)) N
  rw [sum_sub_distrib, ← weight, arcSum_full] at h
  have h₀ : arcSum Y (i + 1) 0 = 0 := by simp [arcSum]
  rw [h₀, exp_zero] at h
  calc
    weight Y i = exp (Y i) * ∑ k ∈ range N, exp (arcSum Y (i + 1) k) := by
      simp only [weight, arcSum_succ_start, exp_add, mul_sum]
    _ = _ := by congr 1; linarith

private noncomputable def gap (U₁ U₂ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  1 - exp (U₁ i - U₂ i)

private lemma gap_T (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) :
    gap (T X₁ X₂) X₂ i =
      (exp (∑ j, (X₂ j - X₁ j)) - 1) / weight (fun j => X₂ j - X₁ j) (i + 1) := by
  let Y : ZMod N → ℝ := fun j => X₂ j - X₁ j
  rw [gap, T_eq]
  change 1 - exp (X₁ i + log (weight Y i / weight Y (i + 1)) - X₂ i) =
    (exp (∑ j, Y j) - 1) / weight Y (i + 1)
  rw [show X₁ i + log (weight Y i / weight Y (i + 1)) - X₂ i =
      log (weight Y i / weight Y (i + 1)) - Y i by dsimp [Y]; ring]
  rw [exp_sub, exp_log (div_pos (weight_pos _ _) (weight_pos _ _)), weight_shift Y i]
  field_simp [ne_of_gt (weight_pos Y (i + 1)), exp_ne_zero]
  ring

private lemma forward (X₁ X₂ : ZMod N → ℝ) (hne : ∑ i, X₁ i ≠ ∑ i, X₂ i) :
    InR (T X₁ X₂) X₂ ∧
      ∑ i, T X₁ X₂ i = ∑ i, X₁ i ∧ L (T X₁ X₂) X₂ = X₁ := by
  let Y : ZMod N → ℝ := fun j => X₂ j - X₁ j
  let c := exp (∑ j, Y j) - 1
  have hc : c ≠ 0 := by
    intro h
    have he : exp (∑ j, Y j) = 1 := sub_eq_zero.mp h
    have hs := (exp_eq_one_iff _).mp he
    exact hne (sub_eq_zero.mp (by simpa only [Y, sum_sub_distrib] using hs)).symm
  have hg (i : ZMod N) : gap (T X₁ X₂) X₂ i = c / weight Y (i + 1) := gap_T _ _ _
  refine ⟨?_, sum_T _ _, ?_⟩
  · rcases lt_or_gt_of_ne hc with hneg | hpos
    · right
      intro i
      have hgap : gap (T X₁ X₂) X₂ i < 0 := by
        rw [hg]
        exact div_neg_of_neg_of_pos hneg (weight_pos _ _)
      exact sub_pos.mp (one_lt_exp_iff.mp (sub_neg.mp hgap))
    · left
      intro i
      have hgap : 0 < gap (T X₁ X₂) X₂ i := by
        rw [hg]
        exact div_pos hpos (weight_pos _ _)
      exact sub_neg.mp (exp_lt_one_iff.mp (sub_pos.mp hgap))
  · funext i
    change T X₁ X₂ i + log (gap (T X₁ X₂) X₂ (i - 1) / gap (T X₁ X₂) X₂ i) = X₁ i
    rw [hg, hg, sub_add_cancel]
    have hratio : (c / weight Y i) / (c / weight Y (i + 1)) =
        weight Y (i + 1) / weight Y i := by
      field_simp [hc, (weight_pos Y i).ne', (weight_pos Y (i + 1)).ne']
    rw [hratio, T_eq]
    change X₁ i + log (weight Y i / weight Y (i + 1)) +
      log (weight Y (i + 1) / weight Y i) = X₁ i
    rw [log_div (weight_pos Y i).ne' (weight_pos Y (i + 1)).ne',
      log_div (weight_pos Y (i + 1)).ne' (weight_pos Y i).ne']
    ring

private lemma backward (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) :
    ∑ i, L U₁ U₂ i = ∑ i, U₁ i ∧
      ∑ i, L U₁ U₂ i ≠ ∑ i, U₂ i ∧ T (L U₁ U₂) U₂ = U₁ := by
  let d := gap U₁ U₂
  let V : ZMod N → ℝ := fun j => U₂ j - U₁ j
  let Y : ZMod N → ℝ := fun j => U₂ j - L U₁ U₂ j
  have hL (i : ZMod N) : L U₁ U₂ i = U₁ i + log (d (i - 1) / d i) := rfl
  have hsign : (∀ i, 0 < d i) ∨ (∀ i, d i < 0) := by
    rcases h with hlt | hgt
    · exact Or.inl fun i => sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr (hlt i)))
    · exact Or.inr fun i => sub_neg.mpr (one_lt_exp_iff.mpr (sub_pos.mpr (hgt i)))
  have hd (i : ZMod N) : d i ≠ 0 :=
    hsign.elim (fun hp => (hp i).ne') (fun hn => (hn i).ne)
  have hratio_pos (i : ZMod N) : 0 < d (i - 1) / d i :=
    hsign.elim (fun hp => div_pos (hp _) (hp _)) (fun hn => div_pos_of_neg_of_neg (hn _) (hn _))
  have hsum : ∑ i, L U₁ U₂ i = ∑ i, U₁ i := by
    simp_rw [hL, log_div (hd _) (hd _), sub_eq_add_neg]
    rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib,
      shift_add_sum (-1) (fun i => log (d i)), add_neg_cancel, add_zero]
  have hne : ∑ i, U₁ i ≠ ∑ i, U₂ i := by
    rcases h with hlt | hgt
    · exact (sum_lt_sum_of_nonempty univ_nonempty fun i _ => hlt i).ne
    · exact (sum_lt_sum_of_nonempty univ_nonempty fun i _ => hgt i).ne'
  refine ⟨hsum, hsum ▸ hne, ?_⟩
  have hstep (j : ZMod N) : exp (Y j) * d (j - 1) = exp (V j) * d j := by
    change exp (U₂ j - L U₁ U₂ j) * d (j - 1) = _
    rw [hL, sub_add_eq_sub_sub, exp_sub, exp_log (hratio_pos j)]
    change exp (V j) / (d (j - 1) / d j) * d (j - 1) = exp (V j) * d j
    field_simp [hd]
  have hend (i : ZMod N) (k : ℕ) :
      i + ((k + 1 : ℕ) : ZMod N) - 1 = i + (k : ZMod N) := by
    push_cast
    abel
  -- The gap factors telescope along an arc, leaving only its endpoints.
  have hprefix (i : ZMod N) (k : ℕ) :
      exp (arcSum Y i k) * d (i - 1) =
        exp (arcSum V i k) * d (i + (k : ZMod N) - 1) := by
    induction k with
    | zero => simp [arcSum]
    | succ k ih =>
      rw [hend, arcSum_succ, arcSum_succ, exp_add, exp_add]
      calc
        exp (arcSum Y i k) * exp (Y (i + (k : ZMod N))) * d (i - 1) =
            (exp (arcSum Y i k) * d (i - 1)) * exp (Y (i + (k : ZMod N))) := by ring
        _ = exp (arcSum V i k) * (exp (Y (i + (k : ZMod N))) *
            d (i + (k : ZMod N) - 1)) := by rw [ih]; ring
        _ = _ := by rw [hstep, mul_assoc]
  have hgap (j : ZMod N) : d j = 1 - exp (-(V j)) := by
    simp only [d, gap, V, neg_sub]
  -- The weighted sum telescopes from the empty arc to a full turn.
  have hweight (i : ZMod N) :
      weight Y i * d (i - 1) = exp (∑ j, V j) - 1 := by
    rw [weight, sum_mul]
    calc
      ∑ k ∈ range N, exp (arcSum Y i (k + 1)) * d (i - 1) =
          ∑ k ∈ range N, (exp (arcSum V i (k + 1)) - exp (arcSum V i k)) := by
        apply sum_congr rfl
        intro k _
        rw [hprefix, hend, hgap, arcSum_succ, exp_add, exp_neg]
        field_simp [exp_ne_zero]
      _ = _ := by
        rw [sum_range_sub (fun k => exp (arcSum V i k)), arcSum_full]
        simp [arcSum]
  funext i
  rw [T_eq]
  change L U₁ U₂ i + log (weight Y i / weight Y (i + 1)) = U₁ i
  have hratio : weight Y i / weight Y (i + 1) = d i / d (i - 1) := by
    apply (div_eq_div_iff (weight_pos Y (i + 1)).ne' (hd (i - 1))).mpr
    rw [hweight, mul_comm (d i)]
    simpa only [add_sub_cancel_right] using (hweight (i + 1)).symm
  rw [hratio, hL, log_div (hd (i - 1)) (hd i), log_div (hd i) (hd (i - 1))]
  ring

end OMA.S_arxiv_2409_03613

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_03613.main := by
  intro N hN
  exact ⟨forward, backward⟩
