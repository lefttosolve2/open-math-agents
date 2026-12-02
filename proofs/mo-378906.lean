import OMAStatements.S_mo_378906
import Mathlib

namespace W253

open MeasureTheory

def cl (x : ℝ) : ℝ := max 0 (min 1 x)

lemma cl_mem (x : ℝ) : cl x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma cl_mono : Monotone cl := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma cl_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : cl x = x := by
  unfold cl; rw [min_eq_right hx.2, max_eq_right hx.1]

lemma hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a * Real.exp a ≤ b * Real.exp b :=
  mul_le_mul hab (Real.exp_le_exp.2 hab) (Real.exp_pos _).le (ha.trans hab)

lemma hstrict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a * Real.exp a < b * Real.exp b :=
  mul_lt_mul hab (Real.exp_le_exp.2 hab.le) (Real.exp_pos _) (ha.trans hab.le)

lemma ii2 {φ : ℝ × ℝ → ℝ} (hm : Measurable φ) (C : ℝ)
    (hC : ∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ y ∈ Set.Ioc (0:ℝ) 1, |φ (x, y)| ≤ C) :
    Integrable φ ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
  rw [Measure.prod_restrict]
  refine IntegrableOn.of_bound ?_ hm.aestronglyMeasurable C ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  · refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simpa [Real.norm_eq_abs] using hC x hx y hy

lemma bnd (a g c B : ℝ) (ha0 : 0 ≤ a) (haB : a ≤ B) (hg : 1 ≤ g) (hc : |c| ≤ 1) :
    |a / g * Real.exp (a / g) * (c + a / g - a)| ≤ B * (Real.exp B * (1 + 2 * B)) := by
  have hg0 : 0 < g := by linarith
  have hu0 : 0 ≤ a / g := div_nonneg ha0 hg0.le
  have hua : a / g ≤ a := div_le_self ha0 hg
  have h3 : |c + a / g - a| ≤ 1 + 2 * B := by
    rw [abs_le] at hc ⊢; constructor <;> linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  have hB : 0 ≤ B := ha0.trans haB
  refine mul_le_mul (mul_le_mul (hua.trans haB) (Real.exp_le_exp.2 (hua.trans haB))
    (Real.exp_pos _).le hB) h3 (abs_nonneg _) (mul_nonneg hB (Real.exp_pos _).le) |>.trans ?_
  rw [mul_assoc]

lemma antik (G : ℝ → ℝ) (hG : Monotone G) (hG1 : ∀ y, 1 ≤ G y) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Antitone (fun y => 1 / G y ^ (n+1) * Real.exp (t / G y)) := by
  intro a b hab
  have ha := hG1 a; have hb := hG1 b; have hgab := hG hab
  have h1 : 1 / G b ^ (n+1) ≤ 1 / G a ^ (n+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hgab _)
  have h2 : t / G b ≤ t / G a := div_le_div_of_nonneg_left ht (by linarith) hgab
  exact mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by positivity)

theorem key (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G) (hF0 : ∀ x, 0 ≤ F x)
    (hG1 : ∀ y, 1 ≤ G y) (B : ℝ) (hFB : ∀ x, F x ≤ B)
    (e1 : ∀ x ∈ Set.Icc (0:ℝ) 1,
      ∫ y in (0 : ℝ)..1, 1 / G y * Real.exp (F x / G y) * (x + F x / G y - F x) = 0)
    (e2 : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..1, F x / G y ^ 2 * Real.exp (F x / G y) * (y + F x / G y - F x) = 0) :
    False := by
  have hGp : ∀ y, 0 < G y := fun y => by linarith [hG1 y]
  have hFm : Measurable F := hF.measurable
  have hGm : Measurable G := hG.measurable
  -- strictness
  have hstr : F (1/3) < F (2/3) := by
    rcases (hF (by norm_num : (1/3:ℝ) ≤ 2/3)).lt_or_eq with h | h
    · exact h
    exfalso
    set t := F (1/3) with ht
    have k0 := antik G hG hG1 t (hF0 _) 0
    have k1 := antik G hG hG1 t (hF0 _) 1
    have ik0 := k0.intervalIntegrable (μ := volume) (a := 0) (b := 1)
    have ik1 := k1.intervalIntegrable (μ := volume) (a := 0) (b := 1)
    have E : ∀ c : ℝ, ∫ y in (0 : ℝ)..1, 1 / G y * Real.exp (t / G y) * (c + t / G y - t)
        = (c - t) * (∫ y in (0 : ℝ)..1, 1 / G y ^ (0+1) * Real.exp (t / G y))
          + t * (∫ y in (0 : ℝ)..1, 1 / G y ^ (1+1) * Real.exp (t / G y)) := by
      intro c
      rw [← intervalIntegral.integral_const_mul (c - t), ← intervalIntegral.integral_const_mul t,
        ← intervalIntegral.integral_add (ik0.const_mul _) (ik1.const_mul _)]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have := hGp y
      field_simp
      ring
    have a1 := e1 (1/3) ⟨by norm_num, by norm_num⟩
    have a2 := e1 (2/3) ⟨by norm_num, by norm_num⟩
    rw [← h, E] at a2
    rw [E] at a1
    have pos : 0 < ∫ y in (0 : ℝ)..1, 1 / G y ^ (0+1) * Real.exp (t / G y) := by
      have : ∫ y in (0 : ℝ)..1, (1 / G 1 ^ (0+1) * Real.exp (t / G 1))
          ≤ ∫ y in (0 : ℝ)..1, 1 / G y ^ (0+1) * Real.exp (t / G y) :=
        intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ik0
          (fun y hy => k0 hy.2)
      refine lt_of_lt_of_le ?_ this
      have := hGp 1
      simp only [intervalIntegral.integral_const]
      positivity
    nlinarith
  set ν := volume.restrict (Set.Ioc (0:ℝ) 1) with hν
  have hB : ∀ z : ℝ, z ∈ Set.Ioc (0:ℝ) 1 → |z| ≤ 1 := fun z hz => by
    rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  have iT1 : Integrable (fun z : ℝ × ℝ => F z.1 * (1 / G z.2 * Real.exp (F z.1 / G z.2) *
      (z.1 + F z.1 / G z.2 - F z.1))) (ν.prod ν) := by
    refine ii2 (by fun_prop) (B * (Real.exp B * (1 + 2 * B))) fun x hx y _ => ?_
    have := hGp y
    have e : F x * (1 / G y * Real.exp (F x / G y) * (x + F x / G y - F x))
        = F x / G y * Real.exp (F x / G y) * (x + F x / G y - F x) := by ring
    simp only [e]
    exact bnd _ _ _ _ (hF0 x) (hFB x) (hG1 y) (hB x hx)
  have iT2 : Integrable (fun z : ℝ × ℝ => G z.2 * (F z.1 / G z.2 ^ 2 * Real.exp (F z.1 / G z.2) *
      (z.2 + F z.1 / G z.2 - F z.1))) (ν.prod ν) := by
    refine ii2 (by fun_prop) (B * (Real.exp B * (1 + 2 * B))) fun x _ y hy => ?_
    have := hGp y
    have e : G y * (F x / G y ^ 2 * Real.exp (F x / G y) * (y + F x / G y - F x))
        = F x / G y * Real.exp (F x / G y) * (y + F x / G y - F x) := by field_simp
    simp only [e]
    exact bnd _ _ _ _ (hF0 x) (hFB x) (hG1 y) (hB y hy)
  have hT1 : ∫ z, F z.1 * (1 / G z.2 * Real.exp (F z.1 / G z.2) *
      (z.1 + F z.1 / G z.2 - F z.1)) ∂(ν.prod ν) = 0 := by
    rw [integral_prod _ iT1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [Pi.zero_apply]
    rw [integral_const_mul, hν, ← intervalIntegral.integral_of_le zero_le_one,
      e1 x (Set.Ioc_subset_Icc_self hx), mul_zero]
  have hT2 : ∫ z, G z.2 * (F z.1 / G z.2 ^ 2 * Real.exp (F z.1 / G z.2) *
      (z.2 + F z.1 / G z.2 - F z.1)) ∂(ν.prod ν) = 0 := by
    rw [integral_prod_symm _ iT2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simp only [Pi.zero_apply]
    rw [integral_const_mul, hν, ← intervalIntegral.integral_of_le zero_le_one,
      e2 y (Set.Ioc_subset_Icc_self hy), mul_zero]
  set Q : ℝ × ℝ → ℝ := fun z => F z.1 / G z.2 * Real.exp (F z.1 / G z.2) * (z.1 - z.2) with hQ
  have eQ : Q = fun z : ℝ × ℝ => F z.1 * (1 / G z.2 * Real.exp (F z.1 / G z.2) *
      (z.1 + F z.1 / G z.2 - F z.1)) - G z.2 * (F z.1 / G z.2 ^ 2 * Real.exp (F z.1 / G z.2) *
      (z.2 + F z.1 / G z.2 - F z.1)) := by
    funext z
    have := hGp z.2
    simp only [hQ]
    field_simp
    ring
  have iQ : Integrable Q (ν.prod ν) := by rw [eQ]; exact iT1.sub iT2
  have hQ0 : ∫ z, Q z ∂(ν.prod ν) = 0 := by
    rw [eQ, integral_sub iT1 iT2, hT1, hT2, sub_zero]
  have iQs : Integrable (fun z => Q z.swap) (ν.prod ν) := iQ.swap
  have hQs : ∫ z, Q z.swap ∂(ν.prod ν) = 0 := by
    rw [integral_prod_swap Q, hQ0]
  set D : ℝ × ℝ → ℝ := fun z => Q z + Q z.swap with hD
  have hD0 : ∫ z, D z ∂(ν.prod ν) = 0 := by
    rw [hD, integral_add iQ iQs, hQ0, hQs, add_zero]
  have Dnn : 0 ≤ D := by
    rintro ⟨x, y⟩
    simp only [hD, hQ, Prod.swap, Pi.zero_apply]
    have gx := hGp x; have gy := hGp y
    rcases le_total y x with h | h
    · have r : F y / G x ≤ F x / G y :=
        (div_le_div_of_nonneg_left (hF0 y) gy (hG h)).trans
          (div_le_div_of_nonneg_right (hF h) gy.le)
      have := hmono (div_nonneg (hF0 y) gx.le) r
      nlinarith
    · have r : F x / G y ≤ F y / G x :=
        (div_le_div_of_nonneg_left (hF0 x) gx (hG h)).trans
          (div_le_div_of_nonneg_right (hF h) gx.le)
      have := hmono (div_nonneg (hF0 x) gy.le) r
      nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg Dnn (iQ.add iQs)).1 hD0
  have hnull : (ν.prod ν) (Set.Ioc (2/3:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) (1/3)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [hD, hQ, Prod.swap, Pi.zero_apply]
    have gx := hGp x; have gy := hGp y
    have g13 := hGp (1/3)
    have Gy : G y ≤ G (1/3) := hG hy.2
    have Gx : G (1/3) ≤ G x := hG (by linarith [hx.1])
    have Fx : F (2/3) ≤ F x := hF hx.1.le
    have Fy : F y ≤ F (1/3) := hF hy.2
    have r1 : F y / G x ≤ F (1/3) / G (1/3) :=
      (div_le_div_of_nonneg_left (hF0 y) g13 Gx).trans
          (div_le_div_of_nonneg_right Fy g13.le)
    have r2 : F (1/3) / G (1/3) < F (2/3) / G (1/3) := div_lt_div_of_pos_right hstr g13
    have r3 : F (2/3) / G (1/3) ≤ F x / G y :=
      (div_le_div_of_nonneg_left (hF0 _) gy Gy).trans
          (div_le_div_of_nonneg_right Fx gy.le)
    have := (hmono (div_nonneg (hF0 y) gx.le) r1).trans_lt
      ((hstrict (div_nonneg (hF0 _) g13.le) r2).trans_le (hmono (div_nonneg (hF0 _) g13.le) r3))
    have hxy : 0 < x - y := by linarith [hx.1, hy.2]
    have key := mul_pos (sub_pos.2 this) hxy
    apply ne_of_gt
    linarith [key]
  rw [Measure.prod_prod, hν, Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc] at hnull
  rw [Set.inter_eq_left.2 (Set.Ioc_subset_Ioc (by norm_num) le_rfl),
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc le_rfl (by norm_num))] at hnull
  simp at hnull
  norm_num at hnull

end W253

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378906.main) := by
  rintro ⟨f, g, hf, hg, hf0, hg0, hfn, _, e1, e2⟩
  have m1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hFeq : ∀ x ∈ Set.Icc (0:ℝ) 1, f (W253.cl x) = f x := fun x hx => by rw [W253.cl_of_mem hx]
  have hGeq : ∀ x ∈ Set.Icc (0:ℝ) 1, g (W253.cl x) = g x := fun x hx => by rw [W253.cl_of_mem hx]
  refine W253.key (fun x => f (W253.cl x)) (fun y => g (W253.cl y))
    (fun a b h => hf (W253.cl_mem a) (W253.cl_mem b) (W253.cl_mono h))
    (fun a b h => hg (W253.cl_mem a) (W253.cl_mem b) (W253.cl_mono h))
    (fun x => hfn _ (W253.cl_mem x))
    (fun y => by have := hg m0 (W253.cl_mem y) (W253.cl_mem y).1; rw [hg0] at this; exact this)
    (f 1) (fun x => hf (W253.cl_mem x) m1 (W253.cl_mem x).2) ?_ ?_
  · intro x hx
    simp only [hFeq x hx]
    refine (intervalIntegral.integral_congr fun y hy => ?_).trans (e1 x hx)
    rw [Set.uIcc_of_le zero_le_one] at hy
    simp only [hGeq y hy]
  · intro y hy
    simp only [hGeq y hy]
    refine (intervalIntegral.integral_congr fun x hx => ?_).trans (e2 y hy)
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [hFeq x hx]

