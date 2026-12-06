import OMAStatements.S_oeis_a248520
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a248520
open Filter Topology OMA.S_oeis_a248520
open Real (sin cos cot sinc)

private noncomputable def ang (n : ℕ) : ℝ := Real.pi / (2 * (n : ℝ))

private lemma sap {n : ℕ} (hn : 0 < n) : 0 < sin (ang n) :=
  Real.sin_pos_of_pos_of_lt_pi (by unfold ang; positivity)
    ((div_lt_iff₀ (by positivity)).2 (by have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn; nlinarith [Real.pi_pos]))

private lemma al : Tendsto ang atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 2)).congr fun _ => by unfold ang; ring

private lemma sl {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => sinc (f n)) atTop (𝓝 1) := by
  simpa only [Real.sinc_zero, Function.comp_def] using (Real.continuous_sinc.tendsto 0).comp h

private lemma cr : Tendsto (fun n : ℕ => cot (ang n) / n) atTop (𝓝 (2 / Real.pi)) := by
  have hc : Tendsto (fun n => cos (ang n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp al
  have h := (hc.div (sl al) one_ne_zero).const_mul (2 / Real.pi); rw [div_one, mul_one] at h
  refine h.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : ang n ≠ 0 := by unfold ang; positivity
  have hs := (sap hn).ne'
  change 2 / Real.pi * (cos (ang n) / sinc (ang n)) = cot (ang n) / n
  rw [Real.sinc_of_ne_zero ha, Real.cot_eq_cos_div_sin]
  have hc' : ang n * (2 * (n : ℝ)) = Real.pi := by unfold ang; field_simp
  field_simp [Real.pi_ne_zero, ha, hs, hn']; linear_combination cos (ang n) * hc'

private lemma cg : Tendsto (fun n : ℕ => cot (ang (n + 1)) - cot (ang n)) atTop (𝓝 (2 / Real.pi)) := by
  have hx : Tendsto (fun n => ang (n + 1)) atTop (𝓝 0) := al.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto (fun n => ang n - ang (n + 1)) atTop (𝓝 0) := by simpa using al.sub hx
  have h := ((sl hd).const_mul (2 / Real.pi)).div ((sl hx).mul (sl al)) (by norm_num); simp only [mul_one, div_one] at h
  refine h.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : ang (n + 1) ≠ 0 := by unfold ang; positivity
  have hb : ang n ≠ 0 := by unfold ang; positivity
  have hsa := (sap (Nat.succ_pos n)).ne'; have hsb := (sap hn).ne'
  have sc : Real.pi * (ang n - ang (n + 1)) = 2 * ang (n + 1) * ang n := by
    unfold ang; push_cast; field_simp [Real.pi_ne_zero, hn'.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  have hd0 : ang n - ang (n + 1) ≠ 0 := fun h0 => by rw [h0, mul_zero] at sc; exact absurd sc.symm (by positivity)
  change (2 / Real.pi) * sinc (ang n - ang (n + 1)) / (sinc (ang (n + 1)) * sinc (ang n)) = _
  rw [Real.sinc_of_ne_zero hd0, Real.sinc_of_ne_zero ha, Real.sinc_of_ne_zero hb, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hs' : cot (ang (n + 1)) - cot (ang n) = sin (ang n - ang (n + 1)) / (sin (ang (n + 1)) * sin (ang n)) := by
    rw [Real.sin_sub, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]; field_simp [hsa, hsb]
  rw [← Real.cot_eq_cos_div_sin, ← Real.cot_eq_cos_div_sin, hs']
  field_simp [Real.pi_ne_zero, hsa, hsb, ha, hb, hd0]; linear_combination -sin (ang n - ang (n + 1)) * sc

private lemma sol : type_of% @main := by
  classical
  have hl1 : 2 / Real.pi < 1 := (div_lt_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have hdn : 0 < 1 - 2 / Real.pi := by linarith
  have hHl : Tendsto (fun n : ℕ => (((n : ℤ) - height n : ℤ) : ℝ) / n) atTop (𝓝 (1 - 2 / Real.pi)) := by
    have hlo := cr.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)); rw [sub_zero] at hlo
    have hfl : Tendsto (fun n : ℕ => (height n : ℝ) / n) atTop (𝓝 (2 / Real.pi)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo cr ?_
        (Eventually.of_forall fun _ => div_le_div_of_nonneg_right (Int.floor_le _) (Nat.cast_nonneg _))
      filter_upwards [eventually_gt_atTop 0] with n _
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by
        have := Int.lt_floor_add_one (cot (ang n)); change cot (ang n) - 1 ≤ (⌊cot (ang n)⌋ : ℤ); linarith) (Nat.cast_nonneg n)
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hfl).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change 1 - (height n : ℝ) / n = _; push_cast; field_simp
  have hst : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℤ) - height (n + 1) = ((n : ℤ) - height n) + if selected n then 1 else 0 := by
    filter_upwards [cg.eventually_const_lt (by positivity : 0 < 2 / Real.pi), cg.eventually_lt_const hl1, eventually_gt_atTop 0] with n lo hi hn
    change 0 < cot (ang (n + 1)) - cot (ang n) at lo
    change cot (ang (n + 1)) - cot (ang n) < 1 at hi
    unfold ang at lo hi
    have lb : height n ≤ height (n + 1) := Int.floor_mono (by linarith)
    have ub : height (n + 1) < height n + 2 := Int.floor_lt.mpr (by
      have := Int.lt_floor_add_one (cot (Real.pi / (2 * (n : ℝ))))
      change cot (Real.pi / (2 * ((n + 1 : ℕ) : ℝ))) < ((⌊cot (Real.pi / (2 * (n : ℝ)))⌋ + 2 : ℤ) : ℝ); push_cast at hi ⊢; linarith)
    rcases (by omega : height (n + 1) = height n ∨ height (n + 1) = height n + 1) with s | s
    · simp [selected, hn, s]; omega
    · simp [selected, hn, s]
  obtain ⟨b, hb⟩ := eventually_atTop.1 hst
  have hcq : ∀ n ≥ b, (Nat.count selected n : ℤ) = ((n : ℤ) - height n) + ((Nat.count selected b : ℤ) - ((b : ℤ) - height b)) := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih => rw [Nat.count_succ, Nat.cast_add, hb n hn]; split_ifs <;> simp_all <;> omega
  have hct : Tendsto (fun n : ℕ => (Nat.count selected n : ℝ) / n) atTop (𝓝 (1 - 2 / Real.pi)) := by
    set c : ℤ := (Nat.count selected b : ℤ) - ((b : ℤ) - height b)
    have h := hHl.add (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)); rw [add_zero] at h
    refine h.congr' ?_; filter_upwards [eventually_ge_atTop b] with n hn
    change (((n : ℤ) - height n : ℤ) : ℝ) / n + (c : ℝ) / n = _; rw [← add_div]; congr 1; exact_mod_cast (hcq n hn).symm
  have hif : (Set.ofPred selected).Infinite := fun hf => hdn.ne' (tendsto_nhds_unique hct
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (hf.toFinset.card : ℝ))
      (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hf n) (Nat.cast_nonneg n))))
  have hrt : Tendsto (fun n : ℕ => (n : ℝ) / (Nat.nth selected n : ℝ)) atTop (𝓝 (1 - 2 / Real.pi)) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite hif] using hct.comp (Nat.nth_strictMono hif).tendsto_atTop
  rw [show Real.pi / (Real.pi - 2) = (1 - 2 / Real.pi)⁻¹ by field_simp [Real.pi_ne_zero, hdn.ne', (by linarith [Real.pi_gt_three] : Real.pi - 2 ≠ 0)]]
  have hfn := (hrt.inv₀ hdn.ne').mul (tendsto_natCast_div_add_atTop (1 : ℝ)); rw [mul_one] at hfn
  refine hfn.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change ((n : ℝ) / (Nat.nth selected n : ℝ))⁻¹ * ((n : ℝ) / ((n : ℝ) + 1)) = _; rw [inv_div, div_mul_div_cancel₀ hn']

end OMA.P_oeis_a248520

theorem OMA.solution : type_of% @OMA.S_oeis_a248520.main := OMA.P_oeis_a248520.sol
