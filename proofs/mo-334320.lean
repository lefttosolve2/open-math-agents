import OMAStatements.S_mo_334320
import Mathlib.Tactic

open OMA.S_mo_334320
open Filter
open scoped Topology

namespace OMA.P_mo_334320

lemma root4 (P A B Y V : ℝ → ℝ) (t : ℝ)
    (hA : ∀ s, HasDerivAt A ((P s * A s - B s) / 3) s)
    (hY : ∀ s, HasDerivAt Y (V s) s) (hpow : ∀ s, Y s ^ 4 = A s)
    (hn : A t ≠ 0) : V t = Y t * (P t - B t / A t) / 12 := by
  have hny : Y t ≠ 0 := by
    intro h
    exact hn (by rw [← hpow, h]; norm_num)
  have he := (((hY t).pow 4).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (hpow s).symm)).unique (hA t)
  norm_num at he
  rw [← hpow t] at he ⊢
  field_simp
  linear_combination 3 * he

lemma root6 (P A B Y V : ℝ → ℝ) (t : ℝ)
    (hB : ∀ s, HasDerivAt B ((P s * B s - A s ^ 2) / 2) s)
    (hY : ∀ s, HasDerivAt Y (V s) s) (hpow : ∀ s, Y s ^ 6 = B s)
    (hn : B t ≠ 0) : V t = Y t * (P t - A t ^ 2 / B t) / 12 := by
  have hny : Y t ≠ 0 := by
    intro h
    exact hn (by rw [← hpow, h]; norm_num)
  have he := (((hY t).pow 6).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (hpow s).symm)).unique (hB t)
  norm_num at he
  rw [← hpow t] at he ⊢
  field_simp
  linear_combination 2 * he

lemma hyper (b : ℝ) (P R X Y V : ℝ → ℝ) (t : ℝ)
    (hp : HasDerivAt P ((P t ^ 2 - R t ^ 2 / (1 - X t)) / 12) t)
    (hr : HasDerivAt R (P t * R t / 6 - (b + 1 / 12) * (R t ^ 2 / (1 - X t)) +
       (b - 1 / 12) * R t ^ 2) t)
    (hx : HasDerivAt X (R t * X t) t)
    (hy : HasDerivAt Y (V t) t)
    (he : ∀ᶠ s in 𝓝 t, V s = Y s * (P s - R s) / 12)
    (hnr : R t ≠ 0) (hnx : X t ≠ 0) (hn1 : 1 - X t ≠ 0) :
    ∃ v, HasDerivAt (fun s => V s / (R s * X s)) v t ∧
      hypODE (1 / 12) b 1 (X t) (Y t) (V t / (R t * X t)) (v / (R t * X t)) = 0 := by
  have hy' := hy.congr_deriv he.self_of_nhds
  have hd := (((hy'.mul (hp.sub hr)).div_const 12).div (hr.mul hx)
    (mul_ne_zero hnr hnx))
  refine ⟨_, hd.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [he] with s hs
    simp [hs]
  · rw [he.self_of_nhds]
    unfold hypODE
    dsimp
    field_simp
    <;> ring

lemma pfaff (a b c : ℝ) (F G H : ℝ → ℝ) (z : ℝ)
    (hf : ∀ s, HasDerivAt F (G s) s) (hg : ∀ s, HasDerivAt G (H s) s)
    (hz : z < 1) (hode : hypODE a b c (z / (z - 1)) (F (z / (z - 1)))
      (G (z / (z - 1))) (H (z / (z - 1))) = 0) :
    hypODE a (c - b) c z (pfaffTransform a F z)
      (deriv (pfaffTransform a F) z) (deriv (deriv (pfaffTransform a F)) z) = 0 := by
  let q : ℝ → ℝ := fun s => s / (s - 1)
  let p : ℝ → ℝ := fun s => Real.exp (-a * Real.log (1 - s))
  have hp (s : ℝ) (hs : s < 1) : HasDerivAt p (p s * a / (1 - s)) s := by
    have hn : 1 - s ≠ 0 := by linarith
    refine (((((hasDerivAt_id s).const_sub 1).log hn).const_mul (-a)).exp).congr_deriv ?_
    dsimp [p]
    field_simp
    <;> ring
  have hq (s : ℝ) (hs : s < 1) : HasDerivAt q (-1 / (s - 1)^2) s := by
    have hn : s - 1 ≠ 0 := by linarith
    refine ((hasDerivAt_id s).div ((hasDerivAt_id s).sub_const 1) hn).congr_deriv ?_
    dsimp
    ring
  have h1 (s : ℝ) (hs : s < 1) : HasDerivAt (pfaffTransform a F)
      (p s * a / (1 - s) * F (q s) + p s * (G (q s) * (-1 / (s - 1)^2))) s := by
    exact (hp s hs).mul ((hf (q s)).comp s (hq s hs))
  have hn : 1 - z ≠ 0 := by linarith
  have hn' : z - 1 ≠ 0 := by linarith
  have hp' := (((hp z hz).mul_const a).div ((hasDerivAt_id z).const_sub 1) hn)
  have hq' := (hasDerivAt_const z (-1 : ℝ)).div (((hasDerivAt_id z).sub_const 1).pow 2)
    (pow_ne_zero 2 hn')
  have h2 := (hp'.mul ((hf (q z)).comp z (hq z hz))).add
    ((hp z hz).mul (((hg (q z)).comp z (hq z hz)).mul hq'))
  have h2' := h2.congr_of_eventuallyEq (f₁ := deriv (pfaffTransform a F)) (by
    filter_upwards [gt_mem_nhds hz] with s hs
    exact (h1 s hs).deriv)
  rw [(h1 z hz).deriv, h2'.deriv]
  change hypODE a (c-b) c z (p z * F (q z)) _ _ = 0
  unfold hypODE at hode ⊢
  dsimp [q] at *
  field_simp at hode ⊢
  ring_nf at hode ⊢
  linear_combination -(p z * (z - 1)^2) * hode

lemma coeff (a b c : ℝ) (n : ℕ) (hc : ∀ k : ℕ, c + k ≠ 0) :
    ((n : ℝ) + 1) * (c + n) * hypCoeff a b c (n+1) =
      (a+n) * (b+n) * hypCoeff a b c n := by
  have hn : poch c n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hc k
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [hypCoeff, poch, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  unfold poch at hn
  field_simp [hc n]
  <;> ring

end OMA.P_mo_334320

open OMA.P_mo_334320

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_334320.main := by
  refine ⟨?_, ?_, pfaff, ?_⟩
  · intro P A B Y V t hp ha hb hy he hA hB hD
    dsimp
    let x : ℝ → ℝ := fun s => 1 - B s ^ 2 / A s ^ 3
    let r : ℝ → ℝ := fun s => B s / A s
    have hrn : r t ≠ 0 := div_ne_zero hB hA
    have hxn : x t ≠ 0 := by
      intro h
      dsimp [x] at h
      field_simp at h
      exact hD (by linarith)
    have h1n : 1 - x t ≠ 0 := by
      simp [x, sub_sub_cancel, hA, hB]
    have hrel : r t ^ 2 / (1 - x t) = A t := by
      simp only [x, r, sub_sub_cancel]
      field_simp
      <;> ring
    have hx : HasDerivAt x (r t * x t) t := by
      refine ((((hb t).pow 2).div ((ha t).pow 3) (pow_ne_zero 3 hA)).const_sub 1).congr_deriv ?_
      dsimp [r, x]
      field_simp
      <;> ring
    have hr : HasDerivAt r (P t * r t / 6 - (5 / 12 + 1 / 12) * A t +
        (5 / 12 - 1 / 12) * r t ^ 2) t := by
      refine ((hb t).div (ha t) hA).congr_deriv ?_
      dsimp [r]
      field_simp
      <;> ring
    refine ⟨hx, hyper (5/12) P r x Y V t (by rw [hrel]; exact hp t)
        (by rw [hrel]; exact hr) hx (hy t) ?_ hrn hxn h1n⟩
    filter_upwards [(ha t).continuousAt.eventually_ne hA] with s hs
    exact root4 P A B Y V s ha hy he hs
  · intro P A B Y V t hp ha hb hy he hA hB hD
    dsimp
    let x : ℝ → ℝ := fun s => 1 - B s ^ 2 / A s ^ 3
    let z : ℝ → ℝ := fun s => 1 - A s ^ 3 / B s ^ 2
    let r : ℝ → ℝ := fun s => A s ^ 2 / B s
    have hrn : r t ≠ 0 := div_ne_zero (pow_ne_zero 2 hA) hB
    have hzn : z t ≠ 0 := by
      intro h
      dsimp [z] at h
      field_simp at h
      exact hD (by linarith)
    have h1n : 1 - z t ≠ 0 := by
      simp [z, sub_sub_cancel, hA, hB]
    have hrel : r t ^ 2 / (1 - z t) = A t := by
      simp only [z, r, sub_sub_cancel]
      field_simp
      <;> ring
    have hz : HasDerivAt z (r t * z t) t := by
      refine ((((ha t).pow 3).div ((hb t).pow 2) (pow_ne_zero 2 hB)).const_sub 1).congr_deriv ?_
      dsimp [r, z]
      field_simp
      <;> ring
    have hr : HasDerivAt r (P t * r t / 6 - (7 / 12 + 1 / 12) * A t +
        (7 / 12 - 1 / 12) * r t ^ 2) t := by
      refine (((ha t).pow 2).div (hb t) hB).congr_deriv ?_
      dsimp [r]
      field_simp
      <;> ring
    refine ⟨?_, hz, hyper (7/12) P r z Y V t (by rw [hrel]; exact hp t)
        (by rw [hrel]; exact hr) hz (hy t) ?_ hrn hzn h1n⟩
    · change z t = x t / (x t - 1)
      dsimp [z, x]
      rw [show 1 - B t ^ 2 / A t ^ 3 - 1 = -(B t ^ 2 / A t ^ 3) by ring]
      field_simp
      <;> ring
    · filter_upwards [(hb t).continuousAt.eventually_ne hB] with s hs
      exact root6 P A B Y V s hb hy he hs
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b c u hc
      constructor
      · rintro ⟨h0, hrec⟩ n
        induction n with
        | zero => simpa [hypCoeff, poch] using h0
        | succ n ih =>
          have hne : ((n : ℝ) + 1) * (c + n) ≠ 0 := mul_ne_zero (by positivity) (hc n)
          apply (mul_left_cancel₀ hne)
          rw [hrec, coeff a b c n hc, ih]
      · intro hh
        refine ⟨by rw [hh]; simp [hypCoeff, poch], fun n => ?_⟩
        rw [hh, hh]
        exact coeff a b c n hc
    all_goals norm_num [hypCoeff, poch, Finset.prod_range_succ]
