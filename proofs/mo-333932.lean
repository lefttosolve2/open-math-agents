import OMAStatements.S_mo_333932
import Mathlib

/-! Layer by layer, if `lo ≤ hi` then `relu (a · clip lo hi t + b)` equals the clip of `a t + b` to
the interval between `relu (a lo + b)` and `relu (a hi + b)` (check the three positions of `t`
relative to `[lo, hi]`, for `a ≥ 0` and `a ≤ 0`); by induction the tracked state computes the
network on `[l, r]`, where the initial state is the identity. For the second claim, with
`y = 1/s > 0` it reads `arctan (2y) < 2 arctan y`, which holds because `2 arctan y - arctan (2y)`
vanishes at `0` and has derivative `2/(1+y²) - 2/(1+4y²) > 0`. -/

open OMA.S_mo_333932

private theorem relu_clip (m M w : ℝ) :
    relu (max m (min M w)) = max (relu m) (min (relu M) w) := by
  unfold relu
  simp only [max_def, min_def]
  split_ifs <;> linarith

private theorem min_max_swap (A B w : ℝ) (h : B ≤ A) :
    min A (max B w) = max B (min A w) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

private theorem layer (lo hi a b t : ℝ) (h : lo ≤ hi) :
    relu (a * clip lo hi t + b) =
      clip (min (relu (a * lo + b)) (relu (a * hi + b)))
        (max (relu (a * lo + b)) (relu (a * hi + b))) (a * t + b) := by
  have hrelu : Monotone relu := fun x y hxy => max_le_max le_rfl hxy
  have hclip : a * clip lo hi t + b =
      clip (min (a * lo + b) (a * hi + b)) (max (a * lo + b) (a * hi + b)) (a * t + b) := by
    unfold clip
    rcases le_total 0 a with ha | ha
    · have hf : Monotone (fun z => a * z + b) := fun x y hxy => by
        have := mul_le_mul_of_nonneg_left hxy ha
        simp only; linarith
      have e12 : a * lo + b ≤ a * hi + b := hf h
      have h1 := hf.map_max (a := lo) (b := min hi t)
      have h2 := hf.map_min (a := hi) (b := t)
      beta_reduce at h1 h2
      rw [h1, h2, min_eq_left e12, max_eq_right e12]
    · have hf : Antitone (fun z => a * z + b) := fun x y hxy => by
        have := mul_le_mul_of_nonpos_left hxy ha
        simp only; linarith
      have e12 : a * hi + b ≤ a * lo + b := hf h
      have h1 := hf.map_max (a := lo) (b := min hi t)
      have h2 := hf.map_min (a := hi) (b := t)
      beta_reduce at h1 h2
      rw [h1, h2, min_eq_right e12, max_eq_left e12, min_max_swap _ _ _ e12]
  rw [hclip]
  unfold clip
  rw [relu_clip, hrelu.map_min, hrelu.map_max]

private theorem arctan_two_mul_lt (y : ℝ) (hy : 0 < y) : Real.arctan (2 * y) < 2 * Real.arctan y := by
  let g : ℝ → ℝ := fun x => 2 * Real.arctan x - Real.arctan (2 * x)
  have hd : ∀ x, HasDerivAt g (2 * (1 / (1 + x ^ 2)) - 1 / (1 + (2 * x) ^ 2) * 2) x := by
    intro x
    have h1 := (Real.hasDerivAt_arctan x).const_mul 2
    have h2 := (Real.hasDerivAt_arctan (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    simp only [id, mul_one] at h2
    exact h1.sub h2
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hd x).deriv]
      have h1 : 0 < 1 + x ^ 2 := by positivity
      have h2 : 1 + x ^ 2 < 1 + (2 * x) ^ 2 := by nlinarith
      have : 1 / (1 + (2 * x) ^ 2) < 1 / (1 + x ^ 2) := one_div_lt_one_div_of_lt h1 h2
      linarith
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy
  simp only [g, mul_zero, Real.arctan_zero, sub_zero] at this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_333932.main := by
  refine ⟨fun l r x layers hl hr => ?_, fun s hs => ?_⟩
  · have key : ∀ (layers : List (ℝ × ℝ)) (st : State) (y : ℝ), st.lo ≤ st.hi →
        y = st.value x →
        layers.foldl (fun y p => relu (p.1 * y + p.2)) y = (layers.foldl State.step st).value x := by
      intro layers
      induction layers with
      | nil => intro st y _ hy; simpa using hy
      | cons p rest ih =>
        intro st y hst hy
        simp only [List.foldl_cons]
        apply ih
        · simp only [State.step]
          exact min_le_max
        · rw [hy]
          simp only [State.value, State.step]
          rw [layer st.lo st.hi p.1 p.2 _ hst]
          congr 1
          ring
    have hlr : l ≤ r := le_trans hl hr
    apply key layers (initial l r) x hlr
    simp only [State.value, initial, clip, one_mul, add_zero]
    rw [min_eq_right hr, max_eq_right hl]
  · unfold oneLayerMean
    have hy : 0 < 1 / s := by positivity
    have h := arctan_two_mul_lt (1 / s) hy
    have e : 2 / s = 2 * (1 / s) := by ring
    rw [zero_div, Real.arctan_zero, sub_zero, e]
    have hpi := Real.pi_pos
    have : (Real.arctan (2 * (1 / s)) - Real.arctan (1 / s)) / Real.pi <
        Real.arctan (1 / s) / Real.pi := by
      apply div_lt_div_of_pos_right _ hpi
      linarith
    linarith
