import OMAStatements.S_mo_232493
import Mathlib

namespace OMA.P232493

lemma f0 (f : ℝ → ℝ) (hf : ∀ x, f (f x) = f x + 2 * x) : f 0 = 0 := by
  have hy : f (f 0) = f 0 := by simpa using hf 0
  have h := hf (f 0)
  rw [hy, hy] at h
  linarith

lemma hit (f : ℝ → ℝ) (hf : ∀ x, f (f x) = f x + 2 * x) (x : ℝ) (n : ℕ) :
    f^[n] x + f (f^[n] x) = 2 ^ n * (x + f x) ∧
      f (f^[n] x) - 2 * f^[n] x = (-1) ^ n * (f x - 2 * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hf]
    obtain ⟨i1, i2⟩ := ih
    constructor
    · linear_combination 2 * i1
    · linear_combination (-1 : ℝ) * i2

lemma decr_pos (f : ℝ → ℝ) (hf : ∀ x, f (f x) = f x + 2 * x) (ha : StrictAnti f)
    (x : ℝ) (hx : 0 < x) : f x = -x := by
  have h0 := f0 f hf
  have hpos : ∀ z, 0 < z → f z < 0 := fun z hz => by simpa [h0] using ha hz
  have hneg : ∀ z, z < 0 → 0 < f z := fun z hz => by simpa [h0] using ha hz
  have hsg : ∀ m : ℕ, 0 < f^[2 * m] x := by
    intro m
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact hneg _ (hpos _ ih)
  have p1 : ∀ m : ℕ, (2 : ℝ) ^ (2 * m) = 4 ^ m := fun m => by rw [pow_mul]; norm_num
  have p2 : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m) = 1 := fun m => by rw [pow_mul]; norm_num
  have e0 : ∀ m : ℕ, 3 * f^[2 * m] x = 4 ^ m * (x + f x) - (f x - 2 * x) := by
    intro m
    obtain ⟨h1, h2⟩ := hit f hf x (2 * m)
    rw [p1] at h1
    rw [p2] at h2
    linear_combination h1 - h2
  have e1 : ∀ m : ℕ, 3 * f (f^[2 * m] x) = 2 * 4 ^ m * (x + f x) + (f x - 2 * x) := by
    intro m
    obtain ⟨h1, h2⟩ := hit f hf x (2 * m)
    rw [p1] at h1
    rw [p2] at h2
    linear_combination 2 * h1 + h2
  by_contra hne
  have hA0 : x + f x ≠ 0 := by
    intro h
    apply hne
    linarith
  have hAabs : 0 < |x + f x| := abs_pos.mpr hA0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|f x - 2 * x| / |x + f x|) (by norm_num : (1 : ℝ) < 4)
  have hm' : |f x - 2 * x| < 4 ^ m * |x + f x| := by
    rw [div_lt_iff₀ hAabs] at hm
    linarith
  have s0 := hsg m
  have s1 := hpos _ (hsg m)
  have q0 := e0 m
  have q1 := e1 m
  have hB1 := neg_abs_le (f x - 2 * x)
  have hB2 := le_abs_self (f x - 2 * x)
  rcases lt_or_gt_of_ne hA0 with h | h
  · rw [abs_of_neg h] at hm'
    nlinarith
  · rw [abs_of_pos h] at hm'
    nlinarith

lemma incr_pos (f : ℝ → ℝ) (hc : Continuous f) (hf : ∀ x, f (f x) = f x + 2 * x)
    (hm : StrictMono f) (x : ℝ) (hx : 0 < x) : f x = 2 * x := by
  have h0 := f0 f hf
  have hmono : Monotone f := hm.monotone
  have hsurj : Function.Surjective f := by
    apply hc.surjective
    · refine Filter.tendsto_atTop_atTop.2 ?_
      intro b
      refine ⟨f |b|, fun a ha => ?_⟩
      have h1 : 0 ≤ f |b| := by simpa [h0] using hmono (abs_nonneg b)
      have h2 : f (f |b|) ≤ f a := hmono ha
      rw [hf] at h2
      linarith [le_abs_self b, abs_nonneg b]
    · refine Filter.tendsto_atBot_atBot.2 ?_
      intro b
      refine ⟨f (-|b|), fun a ha => ?_⟩
      have h1 : f (-|b|) ≤ 0 := by simpa [h0] using hmono (neg_nonpos.mpr (abs_nonneg b))
      have h2 : f a ≤ f (f (-|b|)) := hmono ha
      rw [hf] at h2
      linarith [neg_abs_le b, abs_nonneg b]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ w, f (g w) = w :=
    ⟨Function.surjInv hsurj, Function.surjInv_eq hsurj⟩
  have gpos : ∀ w, 0 < w → 0 < g w := by
    intro w hw
    by_contra h
    push_neg at h
    have := hmono h
    rw [hg, h0] at this
    linarith
  have hit2 : ∀ k : ℕ, x + f x = 2 ^ k * (g^[k] x + f (g^[k] x)) ∧
      f (g^[k] x) - 2 * g^[k] x = (-1) ^ k * (f x - 2 * x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hz := hg (g^[k] x)
      have e := hf (g (g^[k] x))
      rw [hz] at e
      obtain ⟨i1, i2⟩ := ih
      rw [e] at i1 i2
      rw [hz]
      constructor
      · linear_combination i1
      · linear_combination (-1 : ℝ) * i2
  have hsg : ∀ k : ℕ, 0 < g^[k] x := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact gpos _ ih
  by_contra hne
  have hB0 : f x - 2 * x ≠ 0 := by
    intro h
    apply hne
    linarith
  have hBabs : 0 < |f x - 2 * x| := abs_pos.mpr hB0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|x + f x| / |f x - 2 * x|) (by norm_num : (1 : ℝ) < 4)
  have hm' : |x + f x| < 4 ^ m * |f x - 2 * x| := by
    rw [div_lt_iff₀ hBabs] at hm
    linarith
  have p1 : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  have p2 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have p3 : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
  have p4 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  have hA1 := le_abs_self (x + f x)
  have hA2 := abs_nonneg (x + f x)
  rcases lt_or_gt_of_ne hB0 with h | h
  · rw [abs_of_neg h] at hm'
    obtain ⟨i1, i2⟩ := hit2 (2 * m + 1)
    rw [p3] at i1
    rw [p4] at i2
    have s := hsg (2 * m + 1)
    have hH : -(f x - 2 * x) < g^[2 * m + 1] x + f (g^[2 * m + 1] x) := by linarith
    have := mul_lt_mul_of_pos_left hH (by positivity : (0 : ℝ) < 2 * 4 ^ m)
    nlinarith
  · rw [abs_of_pos h] at hm'
    obtain ⟨i1, i2⟩ := hit2 (2 * m)
    rw [p1] at i1
    rw [p2] at i2
    have s := hsg (2 * m)
    have hH : f x - 2 * x < g^[2 * m] x + f (g^[2 * m] x) := by linarith
    have := mul_lt_mul_of_pos_left hH h4
    nlinarith

lemma flip_eq (f : ℝ → ℝ) (hf : ∀ x, f (f x) = f x + 2 * x) (y : ℝ) :
    -f (-(-f (-y))) = -f (-y) + 2 * y := by
  rw [neg_neg, hf]
  ring

end OMA.P232493

open OMA.P232493 in
theorem OMA.solution : type_of% @OMA.S_mo_232493.main := by
  intro f hc hf
  have h0 := f0 f hf
  have hinj : Function.Injective f := by
    intro a b hab
    have ha := hf a
    have hb := hf b
    rw [hab] at ha
    linarith
  set f' : ℝ → ℝ := fun y => -f (-y) with hf'def
  have hc' : Continuous f' := by
    simp only [hf'def]
    fun_prop
  have hf' : ∀ y, f' (f' y) = f' y + 2 * y := fun y => by
    simp only [hf'def]
    exact flip_eq f hf y
  rcases hc.strictMono_of_inj hinj with hm | ha
  · right
    have hm' : StrictMono f' := fun a b hab => by
      simp only [hf'def]
      exact neg_lt_neg (hm (neg_lt_neg hab))
    intro x
    rcases lt_trichotomy x 0 with h | h | h
    · have := incr_pos f' hc' hf' hm' (-x) (by linarith)
      simp only [hf'def, neg_neg] at this
      linarith
    · subst h
      simp [h0]
    · exact incr_pos f hc hf hm x h
  · left
    have ha' : StrictAnti f' := fun a b hab => by
      simp only [hf'def]
      exact neg_lt_neg (ha (neg_lt_neg hab))
    intro x
    rcases lt_trichotomy x 0 with h | h | h
    · have := decr_pos f' hf' ha' (-x) (by linarith)
      simp only [hf'def, neg_neg] at this
      linarith
    · subst h
      simp [h0]
    · exact decr_pos f hf ha x h
