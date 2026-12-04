import OMAStatements.S_mo_356279

open OMA.S_mo_356279

lemma mo356279_cut (u v : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hv' : v < 1) (h : (12 * u - 4) * v = 3 * u) :
    HasCut (0, 0) (3, 0) (0, 4) (u * v) := by
  have ha : 0 < (u * 3) * (v * 4) := by positivity
  have h3 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have h4 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have h5 : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  refine ⟨u, v, hu, hu', hv, hv', ?_⟩
  dsimp only
  constructor
  · norm_num [area, smul_eq_mul, abs_of_pos ha]
    <;> ring
  · have hu3 : 0 < u * 3 := by positivity
    have hv4 : 0 < v * 4 := by positivity
    norm_num [sideLength, smul_eq_mul, Real.sqrt_sq_eq_abs, abs_of_pos hu3,
      abs_of_pos hv4, h3, h4, h5]
    <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_356279.main := by
  refine ⟨(0, 0), (3, 0), (0, 4), by norm_num [area], ?_⟩
  intro n
  let x : Fin n → ℝ := fun i => 1 - 1 / ((i.val : ℝ) + 5)
  have hx (i : Fin n) : 3 / 4 < x i ∧ x i < 1 := by
    have hi : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
    have hden : 0 < (i.val : ℝ) + 5 := by positivity
    have hlow : 1 / ((i.val : ℝ) + 5) < 1 / 4 :=
      (div_lt_div_iff₀ hden (by norm_num)).2 (by linarith)
    have hhigh : (0 : ℝ) < 1 / ((i.val : ℝ) + 5) := by positivity
    dsimp [x]
    constructor <;> linarith
  have hxmono : StrictMono x := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hijr : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij'
    have hdiv : 1 / ((j.val : ℝ) + 5) < 1 / ((i.val : ℝ) + 5) :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
    dsimp [x]
    linarith
  have hd (i : Fin n) : 0 < 12 * x i - 4 := by linarith [(hx i).1]
  let t : Fin n → ℝ := fun i => (x i * (3 * x i)) / (12 * x i - 4)
  have htmono : StrictMono t := by
    intro i j hij
    apply (div_lt_div_iff₀ (hd i) (hd j)).2
    have hdiff : 0 < x j - x i := sub_pos.mpr (hxmono hij)
    have hprod : 0 < (x i - 3 / 4) * (x j - 3 / 4) :=
      mul_pos (sub_pos.mpr (hx i).1) (sub_pos.mpr (hx j).1)
    have hfac : 0 < 12 * x i * x j - 4 * (x i + x j) := by
      nlinarith [(hx i).1, (hx j).1]
    apply sub_pos.mp
    calc
      0 < 3 * (x j - x i) * (12 * x i * x j - 4 * (x i + x j)) := by positivity
      _ = x j * (3 * x j) * (12 * x i - 4) -
          x i * (3 * x i) * (12 * x j - 4) := by ring
  refine ⟨t, htmono.injective, ?_⟩
  intro i
  let v : ℝ := (3 * x i) / (12 * x i - 4)
  have hu : 0 < x i := by linarith [(hx i).1]
  have hv : 0 < v := div_pos (by positivity) (hd i)
  have hv' : v < 1 :=
    (div_lt_iff₀ (hd i)).2 (by linarith [(hx i).1])
  have ht : t i = x i * v := mul_div_assoc _ _ _
  rw [ht]
  refine ⟨mul_pos hu hv, ?_, mo356279_cut (x i) v hu (hx i).2 hv hv' ?_⟩
  · nlinarith [mul_pos (sub_pos.mpr (hx i).2) hv]
  · calc
      (12 * x i - 4) * v = v * (12 * x i - 4) := mul_comm _ _
      _ = 3 * x i := div_mul_cancel₀ _ (ne_of_gt (hd i))
