import OMAStatements.S_mo_371057
import Mathlib

open Topology Filter
open scoped ENNReal

theorem OMA.k_nonneg371 (a : ℝ × ℝ) (ha : a.1 ^ 2 ≤ a.2) : 0 ≤ a.1 ^ 2 / a.2 :=
  div_nonneg (sq_nonneg _) ((sq_nonneg _).trans ha)

theorem OMA.k_le_one371 (a : ℝ × ℝ) (ha : a.1 ^ 2 ≤ a.2) : a.1 ^ 2 / a.2 ≤ 1 := by
  rcases ((sq_nonneg a.1).trans ha).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · exact (div_le_one h).2 ha

theorem OMA.lower371 (x y μ : ℝ) (h : x ^ 2 ≤ y) : 2 * μ * x - μ ^ 2 * y ≤ x ^ 2 / y := by
  rcases ((sq_nonneg x).trans h).eq_or_lt with hy | hy
  · have hx2 : x ^ 2 = 0 := le_antisymm (hy ▸ h) (sq_nonneg x)
    have hx : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx2
    rw [← hy, hx]; simp
  · rw [le_div_iff₀ hy]
    nlinarith [sq_nonneg (x - μ * y)]

theorem OMA.persp371 (x y x' y' t : ℝ) (h : x ^ 2 ≤ y) (h' : x' ^ 2 ≤ y') (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (t * x + (1 - t) * x') ^ 2 / (t * y + (1 - t) * y') ≤
      t * (x ^ 2 / y) + (1 - t) * (x' ^ 2 / y') := by
  have hy : 0 ≤ y := (sq_nonneg x).trans h
  have hy' : 0 ≤ y' := (sq_nonneg x').trans h'
  have h1t : 0 ≤ 1 - t := by linarith
  have hk : 0 ≤ x ^ 2 / y := div_nonneg (sq_nonneg _) hy
  have hk' : 0 ≤ x' ^ 2 / y' := div_nonneg (sq_nonneg _) hy'
  set Y := t * y + (1 - t) * y' with hYdef
  set X := t * x + (1 - t) * x' with hXdef
  have hY : 0 ≤ Y := by positivity
  rcases hY.eq_or_lt with hY0 | hYpos
  · rw [← hY0, div_zero]
    positivity
  · set μ := X / Y with hμ
    have e : X ^ 2 / Y = 2 * μ * X - μ ^ 2 * Y := by
      rw [hμ]; field_simp; ring
    have l1 := OMA.lower371 x y μ h
    have l2 := OMA.lower371 x' y' μ h'
    have m1 := mul_le_mul_of_nonneg_left l1 ht0
    have m2 := mul_le_mul_of_nonneg_left l2 h1t
    rw [e, hXdef, hYdef]
    nlinarith [m1, m2]

theorem OMA.sqconv371 (b a a' t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (b - (t * a + (1 - t) * a')) ^ 2 ≤ t * (b - a) ^ 2 + (1 - t) * (b - a') ^ 2 := by
  have h1t : 0 ≤ 1 - t := by linarith
  have := mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg (a - a'))
  nlinarith [this]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371057.main) := by
  intro H
  let A : Set (ℝ × ℝ) := {p | p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ 1}
  let B : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun a x =>
    a.1 ^ 2 / a.2 * (1 - (min x.2 0) ^ 2 / 2) + ((x.1 - a.1) ^ 2 + (x.2 - a.2) ^ 2)
  let f : ℝ × ℝ → ℝ × ℝ → ℝ≥0∞ := fun a x => ENNReal.ofReal (F a x)
  have psi_nonneg : ∀ x ∈ B, 0 ≤ 1 - (min x.2 0) ^ 2 / 2 := by
    intro x hx
    have h1 : -1 ≤ x.2 := hx.2.1
    have h2 : -1 ≤ min x.2 0 := le_min h1 (by norm_num)
    have h3 : min x.2 0 ≤ 0 := min_le_right _ _
    nlinarith
  have F_nonneg : ∀ a ∈ A, ∀ x ∈ B, 0 ≤ F a x := by
    intro a ha x hx
    have := OMA.k_nonneg371 a ha.1
    have := psi_nonneg x hx
    simp only [F]
    positivity
  have hAc : Convex ℝ A := by
    intro x hx y hy s t hs ht hst
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have := mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x.1 - y.1))
      have e : t = 1 - s := by linarith
      subst e
      nlinarith [hx.1, hy.1]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      nlinarith [hx.2, hy.2]
  have hAB : A ⊆ B := by
    intro a ha
    have h1 := ha.1
    have h2 := ha.2
    have h0 : 0 ≤ a.2 := (sq_nonneg _).trans h1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have hAk : IsCompact A := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hAB
    exact (isClosed_le (continuous_fst.pow 2) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  have hAn : A.Nonempty := ⟨(0, 0), by simp [A]⟩
  have hBc : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
  have hBk : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hlsc : ∀ b ∈ B, LowerSemicontinuousOn (fun a => f a b) A := by
    intro b hb
    have hr : LowerSemicontinuousOn (fun a => F a b) A := by
      intro a0 ha0 y hy
      have hq : Continuous (fun a : ℝ × ℝ => (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by fun_prop
      by_cases h2 : 0 < a0.2
      · have hc : ContinuousAt (fun a => F a b) a0 := by
          simp only [F]
          refine ContinuousAt.add (ContinuousAt.mul ?_ continuousAt_const) hq.continuousAt
          exact (continuous_fst.pow 2).continuousAt.div continuous_snd.continuousAt h2.ne'
        exact (hc.tendsto.eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
      · have h20 : a0.2 = 0 := le_antisymm (not_lt.1 h2) ((sq_nonneg _).trans ha0.1)
        have hval : F a0 b = (b.1 - a0.1) ^ 2 + (b.2 - a0.2) ^ 2 := by
          simp only [F, h20, div_zero, zero_mul, zero_add]
        have hy : y < F a0 b := hy
        rw [hval] at hy
        have e1 := (hq.continuousAt.tendsto.eventually (lt_mem_nhds hy)).filter_mono
          (nhdsWithin_le_nhds (s := A))
        filter_upwards [e1, self_mem_nhdsWithin] with a h1 h2
        have := OMA.k_nonneg371 a h2.1
        have := psi_nonneg b hb
        have : 0 ≤ a.1 ^ 2 / a.2 * (1 - (min b.2 0) ^ 2 / 2) := mul_nonneg ‹_› ‹_›
        simp only [F]
        linarith
    exact ENNReal.continuous_ofReal.comp_lowerSemicontinuousOn hr
      (fun _ _ h => ENNReal.ofReal_le_ofReal h)
  have hconv : ∀ b ∈ B, OMA.S_mo_371057.ConvexOnENN A (fun a => f a b) := by
    intro b hb
    refine ⟨hAc, fun x hx y hy t ht0 ht1 => ?_⟩
    have h1t : 0 ≤ 1 - t := by linarith
    have hp := psi_nonneg b hb
    have hk := OMA.persp371 x.1 x.2 y.1 y.2 t hx.1 hy.1 ht0 ht1
    have q1 := OMA.sqconv371 b.1 x.1 y.1 t ht0 ht1
    have q2 := OMA.sqconv371 b.2 x.2 y.2 t ht0 ht1
    have hreal : F (t • x + (1 - t) • y) b ≤ t * F x b + (1 - t) * F y b := by
      simp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have := mul_le_mul_of_nonneg_right hk hp
      nlinarith [this, q1, q2]
    simp only [f]
    rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul h1t,
      ← ENNReal.ofReal_add (mul_nonneg ht0 (F_nonneg x hx b hb))
        (mul_nonneg h1t (F_nonneg y hy b hb))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hcont : ∀ a ∈ A, ContinuousOn (fun b => f a b) B := by
    intro a _
    apply Continuous.continuousOn
    apply ENNReal.continuous_ofReal.comp
    simp only [F]
    exact (continuous_const.mul (continuous_const.sub
      (((continuous_snd.min continuous_const).pow 2).div_const 2))).add (by fun_prop)
  have hmin : ∀ a ∈ A, ∀ b ∈ B, b ≠ a → f a a < f a b := by
    intro a ha x hx hxa
    have ha0 : 0 ≤ a.2 := (sq_nonneg _).trans ha.1
    have hk0 := OMA.k_nonneg371 a ha.1
    have hk1 := OMA.k_le_one371 a ha.1
    have hd : 0 < (x.1 - a.1) ^ 2 + (x.2 - a.2) ^ 2 := by
      by_contra hcon
      push_neg at hcon
      have e1 : (x.1 - a.1) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (x.2 - a.2)]) (sq_nonneg _)
      have e2 : (x.2 - a.2) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (x.1 - a.1)]) (sq_nonneg _)
      apply hxa
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e1
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e2
      exact Prod.ext (by linarith) (by linarith)
    have hm : (min x.2 0) ^ 2 ≤ (x.2 - a.2) ^ 2 := by
      rcases le_total x.2 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith [sq_nonneg (x.2 - a.2)]
    have hpa : min a.2 0 = 0 := min_eq_right ha0
    have hpx := psi_nonneg x hx
    simp only [f, F, hpa, sub_self]
    rw [ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (mul_nonneg hk0 hpx) hd)]
    have : a.1 ^ 2 / a.2 * ((min x.2 0) ^ 2 / 2) ≤ (x.2 - a.2) ^ 2 / 2 := by
      have := mul_le_mul hk1 (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 2))
        (by positivity) (by norm_num)
      linarith
    nlinarith [sq_nonneg (x.1 - a.1)]
  have hb : ((0 : ℝ), (-1 : ℝ)) ∈ B := by simp [B]
  obtain ⟨a, ha, hall⟩ := H (ℝ × ℝ) A B f hAc hAk hAn hBc hBk hAB hlsc hconv hcont hmin _ hb
  have ha0 : 0 ≤ a.2 := (sq_nonneg _).trans ha.1
  have hk0 := OMA.k_nonneg371 a ha.1
  have hk1 := OMA.k_le_one371 a ha.1
  have hpa : min a.2 0 = 0 := min_eq_right ha0
  have hval : ∀ a ∈ A, f a (0, -1) - f a a =
      ENNReal.ofReal (a.1 ^ 2 + (1 + a.2) ^ 2 - a.1 ^ 2 / a.2 / 2) := by
    intro a ha
    have ha0 : 0 ≤ a.2 := (sq_nonneg _).trans ha.1
    have hpa : min a.2 0 = 0 := min_eq_right ha0
    have hk0 := OMA.k_nonneg371 a ha.1
    simp only [f, F, hpa]
    rw [← ENNReal.ofReal_sub _ (by norm_num; positivity)]
    congr 1
    norm_num
    ring
  have hV : 1 / 2 < a.1 ^ 2 + (1 + a.2) ^ 2 - a.1 ^ 2 / a.2 / 2 := by
    rcases ha0.eq_or_lt with h | h
    · have hx2 : a.1 ^ 2 = 0 := le_antisymm (h ▸ ha.1) (sq_nonneg _)
      rw [hx2, ← h]
      norm_num
    · nlinarith [sq_nonneg a.1]
  set V := a.1 ^ 2 + (1 + a.2) ^ 2 - a.1 ^ 2 / a.2 / 2 with hVdef
  set δ : ℝ := min 1 ((V - 1 / 2) / 8) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (V - 1 / 2) / 8 := min_le_right _ _
  let a' : ℝ × ℝ := (Real.sqrt δ, δ)
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδpos.le
  have ha' : a' ∈ A := ⟨by simp [a', hsq], hδ1⟩
  have hle := hall a' ha'
  rw [hval a ha, hval a' ha'] at hle
  have hk' : a'.1 ^ 2 / a'.2 = 1 := by
    simp only [a', hsq]
    exact div_self hδpos.ne'
  rw [hk'] at hle
  have hV' : a'.1 ^ 2 + (1 + a'.2) ^ 2 - 1 / 2 < V := by
    simp only [a', hsq]
    nlinarith
  rw [ENNReal.ofReal_le_ofReal_iff (by simp only [a', hsq]; nlinarith)] at hle
  linarith
