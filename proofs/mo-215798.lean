import OMAStatements.S_mo_215798

namespace OMA.X_mo_215798
open OMA.S_mo_215798 Filter Asymptotics
open scoped Filter
universe u

lemma extend_tail (f : ℝ → ℝ) (s : ℝ) (hf : ContinuousOn f (Set.Ioi s)) :
    ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hc : Continuous (fun x : ℝ => max x (n : ℝ)) := continuous_id.max continuous_const
  let g : FunctionRep := ⟨fun x => f (max x n), continuousOn_univ.mp
    (hf.comp hc.continuousOn (fun x _ => hn.trans_le (le_max_right x (n : ℝ))))⟩
  exact ⟨g, n, fun x hx => congrArg f (max_eq_left hx)⟩

lemma ratio_bounded (a b C : ℝ) (hC : 0 ≤ C) :
    |a| ≤ C * |b| ↔ ((↑(-C) : EReal) ≤ ratio a b ∧ ratio a b ≤ (↑C : EReal)) := by
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      simp [ratio, hC]
    · simp [ratio, ha]
  have hba : 0 < |b| := abs_pos.mpr hb
  rw [ratio, if_neg (fun h => hb h.1), EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
    ← abs_le, abs_div, div_le_iff₀ hba]

lemma bigO_iff_limits (f g : FunctionRep) :
    ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g := by
  change ((f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ)) ↔ _
  rw [Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨c, hc⟩
    let C := |c|
    have hC : 0 ≤ C := abs_nonneg c
    have h : ∀ᶠ x in (atTop : Filter ℝ),
        (↑(-C) : EReal) ≤ ratio (f x) (g x) ∧ ratio (f x) (g x) ≤ (↑C : EReal) := by
      filter_upwards [hc] with x hx
      exact (ratio_bounded _ _ _ hC).mp
        (hx.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg (g x))))
    exact ⟨(EReal.bot_lt_coe _).trans_le (le_liminf_of_le (by isBoundedDefault) (h.mono fun _ hx => hx.1)),
      (limsup_le_of_le (by isBoundedDefault) (h.mono fun _ hx => hx.2)).trans_lt (EReal.coe_lt_top _)⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨a, _, ha⟩ := EReal.lt_iff_exists_real_btwn.mp hlo
    obtain ⟨b, hb, _⟩ := EReal.lt_iff_exists_real_btwn.mp hhi
    let C := max |a| |b|
    have hC : 0 ≤ C := (abs_nonneg a).trans (le_max_left _ _)
    have hCa : -C ≤ a := by
      have h := (neg_le_abs a).trans (le_max_left |a| |b|)
      linarith
    have hCb : b ≤ C := (le_abs_self b).trans (le_max_right _ _)
    refine ⟨C, ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf ha, eventually_lt_of_limsup_lt hb] with x hx hy
    exact (ratio_bounded _ _ _ hC).mpr
      ⟨(EReal.coe_le_coe_iff.mpr hCa).trans hx.le, hy.le.trans (EReal.coe_le_coe_iff.mpr hCb)⟩

noncomputable def plus : FunctionRep :=
  ⟨fun x => 1 + x ^ 2 * (1 + Real.cos (Real.pi * x)), by fun_prop⟩

noncomputable def minus : FunctionRep :=
  ⟨fun x => 1 + x ^ 2 * (1 - Real.cos (Real.pi * x)), by fun_prop⟩

lemma positive_cos (x : ℝ) : 0 < plus x ∧ 0 < minus x := by
  change 0 < 1 + x ^ 2 * (1 + Real.cos (Real.pi * x)) ∧
    0 < 1 + x ^ 2 * (1 - Real.cos (Real.pi * x))
  have hp := mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + Real.cos (Real.pi * x) by
    linarith [Real.neg_one_le_cos (Real.pi * x)])
  have hm := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (Real.cos_le_one (Real.pi * x)))
  constructor <;> linarith

lemma enough_large (a c : ℝ) (e : ℝ) (he : 0 ≤ e) :
    ∃ n : ℕ, a ≤ 2 * (n : ℝ) + e ∧ c < 1 + (2 * (n : ℝ) + e) ^ 2 * 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max a (max c 1))
  have ha : a < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hc : c < (n : ℝ) := ((le_max_left c 1).trans (le_max_right a _)).trans_lt hn
  have h1 : 1 < (n : ℝ) := ((le_max_right c 1).trans (le_max_right a _)).trans_lt hn
  have hx : (n : ℝ) ≤ 2 * (n : ℝ) + e := by linarith
  refine ⟨n, ha.le.trans hx, ?_⟩
  have hprod : 0 ≤ (2 * (n : ℝ) + e) * (2 * (n : ℝ) + e - 1) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

lemma plus_not_minus : ¬ ofFunction none plus ≤ ofFunction none minus := by
  change ¬ ((plus : ℝ → ℝ) =O[atTop] (minus : ℝ → ℝ))
  intro h
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨a, ha⟩ := eventually_atTop.mp hc
  obtain ⟨n, hn, hlarge⟩ := enough_large a c 0 le_rfl
  let x : ℝ := 2 * (n : ℝ) + 0
  have hcos : Real.cos (Real.pi * x) = 1 := by
    rw [show Real.pi * x = (n : ℝ) * (2 * Real.pi) by dsimp [x]; ring]
    exact Real.cos_nat_mul_two_pi n
  have hx := ha x hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (positive_cos x).1,
    abs_of_pos (positive_cos x).2] at hx
  change 1 + x ^ 2 * (1 + Real.cos (Real.pi * x)) ≤
    c * (1 + x ^ 2 * (1 - Real.cos (Real.pi * x))) at hx
  rw [hcos] at hx
  linarith

lemma minus_not_plus : ¬ ofFunction none minus ≤ ofFunction none plus := by
  change ¬ ((minus : ℝ → ℝ) =O[atTop] (plus : ℝ → ℝ))
  intro h
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨a, ha⟩ := eventually_atTop.mp hc
  obtain ⟨n, hn, hlarge⟩ := enough_large a c 1 zero_le_one
  let x : ℝ := 2 * (n : ℝ) + 1
  have hcos : Real.cos (Real.pi * x) = -1 := by
    rw [show Real.pi * x = (n : ℝ) * (2 * Real.pi) + Real.pi by dsimp [x]; ring]
    exact Real.cos_nat_mul_two_pi_add_pi n
  have hx := ha x hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (positive_cos x).2,
    abs_of_pos (positive_cos x).1] at hx
  change 1 + x ^ 2 * (1 - Real.cos (Real.pi * x)) ≤
    c * (1 + x ^ 2 * (1 + Real.cos (Real.pi * x))) at hx
  rw [hcos] at hx
  linarith

lemma witnessed (f g : FunctionRep) (h : ofFunction none f ≤ ofFunction none g) :
    ∃ n : ℕ, ofFunction (some n) f ≤ ofFunction (some n) g := by
  change (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) at h
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨x, hx⟩ := eventually_atTop.mp hc
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ⟨n, ?_⟩
  change (f : ℝ → ℝ) =O[𝓟 (Set.Ici (n : ℝ))] (g : ℝ → ℝ)
  exact Asymptotics.isBigO_iff.mpr
    ⟨c, eventually_principal.mpr (fun y hy => hx y (hn.le.trans hy))⟩

lemma legs_commute (n m : ℕ) (h : n ≤ m) (x : Stage (some n)) :
    inclusion m (transition n m h x) = inclusion n x := by
  induction x using Antisymmetrization.induction_on
  rfl

lemma colimit (P : Type u) [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P)
    (compatible : ∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)),
      F m (transition n m h x) = F n x) :
    ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x := by
  let eval (f : Representative none) := F 0 (ofFunction (some 0) f.val)
  have heval (n : ℕ) (f : Representative none) : F n (ofFunction (some n) f.val) = eval f :=
    compatible 0 n (Nat.zero_le _) (ofFunction (some 0) f.val)
  have heval_le {f g : Representative none} (h : f ≤ g) : eval f ≤ eval g := by
    obtain ⟨n, hn⟩ := witnessed f.val g.val h
    rw [← heval n f, ← heval n g]
    exact (F n).monotone hn
  let v' : Stage none → P := Quotient.lift eval
    (fun _ _ h => le_antisymm (heval_le h.1) (heval_le h.2))
  let v : Stage none →o P := ⟨v', fun x y =>
    Quotient.inductionOn₂ x y (fun _ _ h => heval_le h)⟩
  have hv (n : ℕ) (x : Stage (some n)) : v (inclusion n x) = F n x := by
    induction x using Antisymmetrization.induction_on with
    | h f => exact (heval n ⟨f.val⟩).symm
  refine ⟨v, hv, ?_⟩
  intro w hw
  ext x
  induction x using Antisymmetrization.induction_on with
  | h f =>
    exact (hw 0 (ofFunction (some 0) f.val)).trans (hv 0 (ofFunction (some 0) f.val)).symm

end OMA.X_mo_215798

theorem OMA.solution : type_of% @OMA.S_mo_215798.main := by
  exact ⟨OMA.X_mo_215798.extend_tail, OMA.X_mo_215798.bigO_iff_limits,
    ⟨OMA.X_mo_215798.plus, OMA.X_mo_215798.minus, OMA.X_mo_215798.positive_cos,
      OMA.X_mo_215798.plus_not_minus, OMA.X_mo_215798.minus_not_plus⟩,
    OMA.X_mo_215798.legs_commute, OMA.X_mo_215798.colimit⟩
