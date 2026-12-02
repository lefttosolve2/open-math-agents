import OMAStatements.S_mo_215798
import Mathlib

namespace OMA.W205

open OMA.S_mo_215798

theorem part1 : ∀ (f : ℝ → ℝ) (s : ℝ), ContinuousOn f (Set.Ioi s) →
      ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x := by
  intro f s hf
  have hn : s < ((⌈s⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil s]
  refine ⟨⟨fun x => f (max x ((⌈s⌉₊ + 1 : ℕ) : ℝ)), ?_⟩, ⌈s⌉₊ + 1, ?_⟩
  · exact hf.comp_continuous (continuous_id.max continuous_const)
      (fun x => lt_of_lt_of_le hn (le_max_right _ _))
  · intro x hx
    show f (max x _) = f x
    rw [max_eq_left hx]

theorem ratio_bound (a b C : ℝ) (hC0 : 0 ≤ C) (h : ‖a‖ ≤ C * ‖b‖) :
    ((-C : ℝ) : EReal) ≤ ratio a b ∧ ratio a b ≤ ((C : ℝ) : EReal) := by
  by_cases hb : b = 0
  · have ha : a = 0 := by
      rw [hb, norm_zero, mul_zero] at h
      exact norm_le_zero_iff.mp h
    simp only [ratio, hb, ha, ne_eq, not_true_eq_false, and_false, if_false, div_zero]
    constructor <;> exact_mod_cast (by linarith : _)
  · have hr : ratio a b = ((a / b : ℝ) : EReal) := by simp [ratio, hb]
    rw [hr]
    have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hq : |a / b| ≤ C := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hb)]
      simpa [Real.norm_eq_abs] using h
    rw [abs_le] at hq
    exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩

theorem part2 (f g : FunctionRep) : ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g := by
  unfold ofFunction
  rw [toAntisymmetrization_le_toAntisymmetrization_iff]
  change (f : ℝ → ℝ) =O[Filter.atTop] (g : ℝ → ℝ) ↔ _
  constructor
  · intro h
    obtain ⟨C, hCpos, hC⟩ := h.exists_pos
    have hb := hC.bound
    have hev : ∀ᶠ x in Filter.atTop, ((-C : ℝ) : EReal) ≤ ratio (f x) (g x) ∧
        ratio (f x) (g x) ≤ ((C : ℝ) : EReal) :=
      hb.mono fun x hx => ratio_bound _ _ _ hCpos.le hx
    constructor
    · calc (⊥ : EReal) < ((-C : ℝ) : EReal) := EReal.bot_lt_coe _
        _ ≤ _ := Filter.le_liminf_of_le (by isBoundedDefault) (hev.mono fun x hx => hx.1)
    · calc _ ≤ ((C : ℝ) : EReal) :=
            Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun x hx => hx.2)
        _ < ⊤ := EReal.coe_lt_top _
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm1, hm2⟩ := EReal.lt_iff_exists_real_btwn.mp h1
    obtain ⟨M, hM1, hM2⟩ := EReal.lt_iff_exists_real_btwn.mp h2
    have e1 := Filter.eventually_lt_of_lt_liminf hm2
    have e2 := Filter.eventually_lt_of_limsup_lt hM1
    refine Asymptotics.IsBigO.of_bound (max |m| |M|) ?_
    filter_upwards [e1, e2] with x hx1 hx2
    by_cases hg : g x = 0
    · have hf : f x = 0 := by
        by_contra hne
        have : ratio (f x) (g x) = ⊤ := by simp [ratio, hg, hne]
        rw [this] at hx2
        exact absurd hx2 (not_lt.mpr le_top)
      simp [hf, hg]
    · have hr : ratio (f x) (g x) = ((f x / g x : ℝ) : EReal) := by simp [ratio, hg]
      rw [hr] at hx1 hx2
      have l1 : m < f x / g x := by exact_mod_cast hx1
      have l2 : f x / g x < M := by exact_mod_cast hx2
      have hq : |f x / g x| ≤ max |m| |M| := by
        rw [abs_le]
        constructor
        · have := neg_abs_le m
          have := le_max_left |m| |M|
          linarith
        · have := le_abs_self M
          have := le_max_right |m| |M|
          linarith
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hg)] at hq
      simpa [Real.norm_eq_abs] using hq

noncomputable def osc : FunctionRep := ⟨fun x => Real.exp (x * Real.sin x), by fun_prop⟩
def one' : FunctionRep := ⟨fun _ => 1, continuous_const⟩

theorem part3 : ∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
      ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f := by
  refine ⟨osc, one', fun x => ⟨Real.exp_pos _, one_pos⟩, ?_, ?_⟩
  · unfold ofFunction
    rw [toAntisymmetrization_le_toAntisymmetrization_iff]
    change ¬ (osc : ℝ → ℝ) =O[Filter.atTop] (one' : ℝ → ℝ)
    intro h
    obtain ⟨C, hC⟩ := h.bound
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
    obtain ⟨k, hk⟩ := exists_nat_gt (max N C + 2)
    set x : ℝ := Real.pi / 2 + k * (2 * Real.pi) with hx
    have hpi := Real.pi_gt_three
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hxge : max N C < x := by
      have : (k : ℝ) ≤ k * (2 * Real.pi) := by nlinarith
      linarith
    have hsin : Real.sin x = 1 := by
      rw [hx, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have := hN x (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hxge))
    change ‖Real.exp (x * Real.sin x)‖ ≤ C * ‖(1 : ℝ)‖ at this
    rw [hsin, mul_one, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    have := Real.add_one_le_exp x
    have := le_max_right N C
    linarith
  · unfold ofFunction
    rw [toAntisymmetrization_le_toAntisymmetrization_iff]
    change ¬ (one' : ℝ → ℝ) =O[Filter.atTop] (osc : ℝ → ℝ)
    intro h
    obtain ⟨C, hC⟩ := h.bound
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
    obtain ⟨k, hk⟩ := exists_nat_gt (max N C + 2)
    set x : ℝ := -(Real.pi / 2) + k * (2 * Real.pi) with hx
    have hpi := Real.pi_gt_three
    have hpi4 := Real.pi_lt_four
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hxge : max N C < x := by
      have : (k : ℝ) ≤ k * (2 * Real.pi) := by nlinarith
      linarith
    have hsin : Real.sin x = -1 := by
      rw [hx, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have := hN x (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hxge))
    change ‖(1 : ℝ)‖ ≤ C * ‖Real.exp (x * Real.sin x)‖ at this
    rw [hsin, mul_neg_one, norm_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_neg] at this
    have hpos := Real.exp_pos x
    have h2 : Real.exp x ≤ C := by
      have := mul_le_mul_of_nonneg_left this hpos.le
      rwa [mul_one, mul_comm C, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
    have := Real.add_one_le_exp x
    have := le_max_right N C
    linarith

theorem part4 : ∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)),
      inclusion m (transition n m h x) = inclusion n x := by
  intro n m h x
  induction x using Quotient.inductionOn
  rfl

universe u

theorem part5 : ∀ (P : Type u) [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P),
      (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x) = F n x) →
      ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x := by
  intro P _ F hF
  let v0 : Representative none → P := fun r => F 0 (ofFunction (some 0) r.val)
  have v0mono : ∀ a b : Representative none, a ≤ b → v0 a ≤ v0 b := by
    intro a b hab
    change (a.val : ℝ → ℝ) =O[Filter.atTop] (b.val : ℝ → ℝ) at hab
    obtain ⟨c, hc⟩ := hab.bound
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
    have hle : ofFunction (some ⌈N⌉₊) a.val ≤ ofFunction (some ⌈N⌉₊) b.val := by
      unfold ofFunction
      rw [toAntisymmetrization_le_toAntisymmetrization_iff]
      change (a.val : ℝ → ℝ) =O[Filter.principal (Set.Ici ((⌈N⌉₊ : ℕ) : ℝ))] (b.val : ℝ → ℝ)
      refine Asymptotics.IsBigO.of_bound c (Filter.eventually_principal.mpr ?_)
      intro x hx
      exact hN x (le_trans (Nat.le_ceil N) hx)
    have e1 := hF 0 ⌈N⌉₊ (Nat.zero_le _) (ofFunction (some 0) a.val)
    have e2 := hF 0 ⌈N⌉₊ (Nat.zero_le _) (ofFunction (some 0) b.val)
    change F 0 (ofFunction (some 0) a.val) ≤ F 0 (ofFunction (some 0) b.val)
    rw [← e1, ← e2]
    exact (F ⌈N⌉₊).mono hle
  let vf : Stage none → P := fun q => Quotient.lift (s := AntisymmRel.setoid (Representative none) (· ≤ ·)) v0
    (fun a b (hab : AntisymmRel (· ≤ ·) a b) => le_antisymm (v0mono a b hab.1) (v0mono b a hab.2)) q
  have vfmono : Monotone vf := by
    intro q1 q2
    induction q1 using Quotient.inductionOn
    induction q2 using Quotient.inductionOn
    intro h
    exact v0mono _ _ h
  refine ⟨⟨vf, vfmono⟩, ?_, ?_⟩
  · intro n x
    induction x using Quotient.inductionOn with
    | h r =>
      have e := hF 0 n (Nat.zero_le _) (ofFunction (some 0) r.val)
      exact e.symm
  · intro w hw
    ext q
    induction q using Quotient.inductionOn with
    | h r =>
      exact hw 0 (ofFunction (some 0) r.val)

end OMA.W205

theorem OMA.solution : type_of% @OMA.S_mo_215798.main :=
  ⟨OMA.W205.part1, OMA.W205.part2, OMA.W205.part3, OMA.W205.part4, OMA.W205.part5⟩
