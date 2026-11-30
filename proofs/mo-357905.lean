-- Adapted from lefttosolve2/open-math-agents#84380 (Apache-2.0); modified.
import OMAStatements.S_mo_357905
import Mathlib

open Set

namespace OMA.P_mo_357905

noncomputable def f (x y : ℝ) : ℝ := if 0 < x ∧ y = x ^ 2 then 2 * x else 0

noncomputable def g (x : ℝ) : ℝ := if 0 < x then x ^ 2 else 0

lemma f_nonneg (x y : ℝ) : 0 ≤ f x y := by
  unfold f; split_ifs with h
  · linarith [h.1]
  · exact le_rfl

lemma f_le (x y : ℝ) (hx : 0 ≤ x) : f x y ≤ 2 * x := by
  unfold f; split_ifs <;> linarith

lemma g_deriv (x : ℝ) : HasDerivAt g (f x (g x)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hfx : f x (g x) = 0 := by
      unfold f; rw [if_neg]; intro h; linarith [h.1]
    rw [hfx]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with z hz
    simp only [g, if_neg (not_lt.mpr (le_of_lt (show z < 0 from hz)))]
  · have hfx : f 0 (g 0) = 0 := by unfold f; rw [if_neg]; intro h; exact lt_irrefl _ h.1
    rw [hfx]
    have h1 : HasDerivWithinAt g 0 (Ici 0) 0 := by
      have := ((hasDerivAt_pow 2 (0:ℝ)).hasDerivWithinAt (s := Ici 0))
      simp at this
      apply this.congr
      · intro z hz
        simp only [g]; split_ifs with h
        · rfl
        · have : z = 0 := le_antisymm (not_lt.mp h) hz
          subst this; simp
      · simp [g]
    have h2 : HasDerivWithinAt g 0 (Iic 0) 0 := by
      apply (hasDerivWithinAt_const (0:ℝ) (Iic 0) (0:ℝ)).congr
      · intro z hz; simp only [g, if_neg (not_lt.mpr (show z ≤ 0 from hz))]
      · simp [g]
    have := h1.union h2
    rw [Ici_union_Iic, hasDerivWithinAt_univ] at this
    exact this
  · have hfx : f x (g x) = 2 * x := by
      unfold f; rw [if_pos]; exact ⟨hx, by simp [g, hx]⟩
    rw [hfx]
    have := hasDerivAt_pow 2 x
    simp at this
    apply this.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with z hz
    simp only [g, if_pos (show 0 < z from hz)]

lemma uniq (y : ℝ → ℝ) (hy0 : y 0 = 0) (hd : ∀ x, HasDerivAt y (f x (y x)) x) :
    y = 0 ∨ y = g := by
  have hdiff : Differentiable ℝ y := fun x => (hd x).differentiableAt
  have hcont : Continuous y := hdiff.continuous
  have hmono : Monotone y :=
    monotone_of_deriv_nonneg hdiff (fun x => by rw [(hd x).deriv]; exact f_nonneg _ _)
  -- y = 0 on (-∞, 0]
  have hneg : ∀ x ≤ 0, y x = 0 := by
    intro x hx
    have := constant_of_has_deriv_right_zero (f := y) (a := x) (b := 0) hcont.continuousOn
      (fun z hz => by
        have hz' : z < 0 := hz.2
        have : f z (y z) = 0 := by unfold f; rw [if_neg]; intro h; linarith [h.1]
        rw [← this]; exact (hd z).hasDerivWithinAt) 0 ⟨hx, le_rfl⟩
    rw [← this, hy0]
  -- w = x^2 - y is monotone on [0, ∞)
  set w : ℝ → ℝ := fun x => x ^ 2 - y x with hw
  have hwd : ∀ x, HasDerivAt w (2 * x - f x (y x)) x := by
    intro x
    have h := (hasDerivAt_pow 2 x).sub (hd x)
    have e : ((2 : ℕ) : ℝ) * x ^ (2 - 1) - f x (y x) = 2 * x - f x (y x) := by norm_num
    rw [e] at h
    exact h
  have hwmono : MonotoneOn w (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_pow 2 |>.sub hcont).continuousOn
    · exact fun x _ => (hwd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hwd x).deriv]
      linarith [f_le x (y x) (le_of_lt hx)]
  have hle : ∀ x, 0 ≤ x → y x ≤ x ^ 2 := by
    intro x hx
    have := hwmono (self_mem_Ici) hx hx
    simp only [hw, hy0] at this
    linarith
  by_cases hS : ∃ a, 0 < a ∧ y a < a ^ 2
  · left
    set S : Set ℝ := {x | 0 < x ∧ y x < x ^ 2} with hSdef
    have hSne : S.Nonempty := hS
    have hSbdd : BddBelow S := ⟨0, fun x hx => le_of_lt hx.1⟩
    set t := sInf S with ht
    have ht0 : 0 ≤ t := le_csInf hSne (fun x hx => le_of_lt hx.1)
    have hup : ∀ x, t < x → x ∈ S := by
      intro x hx
      obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hSne hx
      have hws := hwmono (le_of_lt hs.1) (le_of_lt (hs.1.trans hsx)) (le_of_lt hsx)
      simp only [hw] at hws
      exact ⟨hs.1.trans hsx, by linarith [hs.2]⟩
    have hlow : ∀ x, 0 < x → x < t → y x = x ^ 2 := by
      intro x hx hxt
      have : x ∉ S := notMem_of_lt_csInf hxt hSbdd
      have h2 : ¬ y x < x ^ 2 := fun h => this ⟨hx, h⟩
      linarith [hle x (le_of_lt hx)]
    have hanti : AntitoneOn y (Ici t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici t) hcont.continuousOn
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hxS := hup x hx
        rw [(hd x).deriv]
        have : f x (y x) = 0 := by
          unfold f; rw [if_neg]; intro h; exact absurd h.2 (ne_of_lt hxS.2)
        rw [this]
    have hconst : ∀ x ∈ Ici t, y x = y t := by
      intro x hx
      exact le_antisymm (hanti self_mem_Ici hx hx) (hmono hx)
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · funext x
      rcases le_or_gt x 0 with hx | hx
      · simpa using hneg x hx
      · have := hconst x (by rw [← h0]; exact le_of_lt hx)
        rw [← h0, hy0] at this
        simpa using this
    · exfalso
      have hyt : y t = t ^ 2 := by
        have heq : EqOn y (fun x => x ^ 2) (Ioo 0 t) := fun x hx => hlow x hx.1 hx.2
        have := heq.closure hcont (continuous_pow 2)
        rw [closure_Ioo (ne_of_lt hpos)] at this
        exact this ⟨ht0, le_rfl⟩
      have h1 : HasDerivWithinAt y 0 (Ici t) t := by
        apply (hasDerivWithinAt_const t (Ici t) (y t)).congr
        · intro x hx; exact hconst x hx
        · rfl
      have h2 : HasDerivWithinAt y (f t (y t)) (Ici t) t := (hd t).hasDerivWithinAt
      have heq := (uniqueDiffWithinAt_Ici t).eq_deriv _ h2 h1
      have : f t (y t) = 2 * t := by unfold f; rw [if_pos ⟨hpos, hyt⟩]
      rw [this] at heq
      linarith
  · right
    push Not at hS
    funext x
    rcases le_or_gt x 0 with hx | hx
    · rw [hneg x hx]; simp [g, not_lt.mpr hx]
    · simp only [g, if_pos hx]
      exact le_antisymm (hle x (le_of_lt hx)) (hS x hx)

end OMA.P_mo_357905

open OMA.P_mo_357905 in
theorem OMA.solution : type_of% @OMA.S_mo_357905.main := by
  refine ⟨f, 0, 0, ?_⟩
  have hg0 : g ≠ 0 := by
    intro h
    have := congrFun h 1
    simp [g] at this
  have : {y : ℝ → ℝ | y 0 = 0 ∧ ∀ x : ℝ, HasDerivAt y (f x (y x)) x} = {0, g} := by
    ext y
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h0, hd⟩; exact uniq y h0 hd
    · rintro (rfl | rfl)
      · refine ⟨rfl, fun x => ?_⟩
        have : f x ((0 : ℝ → ℝ) x) = 0 := by
          unfold f; rw [if_neg]; rintro ⟨hx, h⟩; simp at h; nlinarith
        rw [this]; exact hasDerivAt_const x (0:ℝ)
      · exact ⟨by simp [g], g_deriv⟩
  rw [this, ncard_pair (Ne.symm hg0)]

