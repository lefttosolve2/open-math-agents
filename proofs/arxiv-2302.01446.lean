import OMAStatements.S_arxiv_2302_01446

/-!
A triangular-wave perturbation of diag(1, 10, 100) has two affine branch
matrices, each of linear distortion at most 80. Composing each map with
itself gives essential distortion at most 6400 and converges uniformly
to diag(1, 100, 10000). Its distortion 10000 exceeds √2 times 6400.
-/

open Set Filter MeasureTheory Topology

noncomputable section

namespace DistortionCounterexample

open OMA.S_arxiv_2302_01446

def diagonal (x : Space) : Space := ![x 0, 10 * x 1, 100 * x 2]

def diagonalInv (x : Space) : Space := ![x 0, x 1 / 10, x 2 / 100]

def vector : Space := ![1, 97/20, 103/10]

def functional (x : Space) : ℝ :=
  (33/50) * x 0 - (117/40) * x 1 + (660/103) * x 2

def branch (s : ℝ) (x : Space) : Space :=
  diagonal x + (s * functional x) • vector

lemma squareNorm_nonneg (x : Space) : 0 ≤ squareNorm x := by
  unfold squareNorm
  positivity

lemma diagonal_sub (x y : Space) : diagonal (x-y) = diagonal x - diagonal y := by
  funext i
  fin_cases i <;> simp [diagonal, Pi.sub_apply] <;> ring

lemma functional_sub (x y : Space) : functional (x-y) = functional x - functional y := by
  simp [functional, Pi.sub_apply]
  ring

lemma branch_sub (s : ℝ) (x y : Space) : branch s (x-y) = branch s x - branch s y := by
  rw [branch, diagonal_sub, functional_sub]
  funext i
  simp [branch, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  ring

lemma sqNorm_bound (x : Space) : squareNorm x ≤ 3 * dist x 0 ^ 2 := by
  rw [dist_zero_right]
  have h (i : Fin 3) : (x i)^2 ≤ ‖x‖^2 := by
    have h1 := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h1
    nlinarith [sq_abs (x i), abs_nonneg (x i), norm_nonneg x]
  dsimp [squareNorm]
  linarith [h 0,h 1,h 2]

lemma coord_bound (x : Space) (i : Fin 3) : (x i)^2 ≤ squareNorm x := by
  fin_cases i
  · change (x 0)^2 ≤ _
    unfold squareNorm
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  · change (x 1)^2 ≤ _
    unfold squareNorm
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  · change (x 2)^2 ≤ _
    unfold squareNorm
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

-- The next four inequalities are rational sum-of-squares certificates for
-- the squared upper and lower Euclidean stretching factors of the branches.
lemma branch0 (s : ℝ) (x : Space) : branch s x 0 = x 0 + s * functional x * 1 := rfl
lemma branch1 (s : ℝ) (x : Space) : branch s x 1 = 10*x 1 + s * functional x * (97/20) := rfl
lemma branch2 (s : ℝ) (x : Space) : branch s x 2 = 100*x 2 + s * functional x * (103/10) := rfl

lemma upper_plus (x : Space) : squareNorm (branch 1 x) ≤ (173 / 1 : ℝ)^2 * squareNorm x := by
  have h : 0 ≤ (5973957039 / 200000 : ℝ) * (x 0 + (59483315 / 7965276052 : ℝ) * x 1 + (-8504947000 / 205105858339 : ℝ) * x 2)^2 +
      (115470964636149 / 3982638026 : ℝ) * (x 1 + (705462440791600 / 3964503119174449 : ℝ) * x 2)^2 + (161988849179325530463 / 408343821274968247 : ℝ) * (x 2)^2 := by positivity
  simp only [squareNorm, branch0, branch1, branch2, functional]
  linear_combination h

lemma lower_plus (x : Space) : (217 / 100 : ℝ)^2 * squareNorm x ≤ squareNorm (branch 1 x) := by
  have h : 0 ≤ (10901181 / 200000 : ℝ) * (x 0 + (-59483315 / 14534908 : ℝ) * x 1 + (8504947000 / 374273881 : ℝ) * x 2)^2 +
      (9399368152677 / 581396320000 : ℝ) * (x 1 + (-95306061660000 / 18983037641681 : ℝ) * x 2)^2 + (102534682952572989273 / 19552528770931430000 : ℝ) * (x 2)^2 := by positivity
  simp only [squareNorm, branch0, branch1, branch2, functional]
  linear_combination h

lemma upper_minus (x : Space) : squareNorm (branch (-1) x) ≤ (48 / 1 : ℝ)^2 * squareNorm x := by
  have h : 0 ≤ (449485039 / 200000 : ℝ) * (x 0 + (224985945 / 1797940156 : ℝ) * x 1 + (2756919000 / 46296959017 : ℝ) * x 2)^2 +
      (5520476717201 / 7191760624 : ℝ) * (x 1 + (-200511747904800 / 568609101871703 : ℝ) * x 2)^2 + (2207712358912684336 / 58566737492785409 : ℝ) * (x 2)^2 := by positivity
  simp only [squareNorm, branch0, branch1, branch2, functional]
  linear_combination h

lemma lower_minus (x : Space) : (3 / 5 : ℝ)^2 * squareNorm x ≤ squareNorm (branch (-1) x) := by
  have h : 0 ≤ (11242961 / 200000 : ℝ) * (x 0 + (-224985945 / 44971844 : ℝ) * x 1 + (-2756919000 / 1158024983 : ℝ) * x 2)^2 +
      (26387773751 / 281074025 : ℝ) * (x 1 + (-12031654575000 / 2717940696353 : ℝ) * x 2)^2 + (29282469951430769 / 6998697293108975 : ℝ) * (x 2)^2 := by positivity
  simp only [squareNorm, branch0, branch1, branch2, functional]
  linear_combination h

-- A scaled distance to the integer lattice is a triangular wave with slopes ±1.
def grid (m : ℝ) : Set ℝ := range fun k : ℤ => (k : ℝ) / m
def wave (m x : ℝ) : ℝ := Metric.infDist x (grid m)

lemma wave_lip (m : ℝ) : LipschitzWith 1 (wave m) := Metric.lipschitz_infDist_pt (grid m)

lemma wave_formula {m x : ℝ} (hm : 0 < m) (k : ℤ)
    (ha : (k : ℝ) / m ≤ x) (hb : x ≤ ((k : ℝ) + 1) / m) :
    wave m x = min (x - (k : ℝ) / m) (((k : ℝ) + 1) / m - x) := by
  unfold wave
  apply le_antisymm
  · apply le_min
    · simpa [grid, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha)] using
        (Metric.infDist_le_dist_of_mem (x := x) (mem_range_self k : (k : ℝ) / m ∈ grid m))
    · simpa [grid, Int.cast_add, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb)] using
        (Metric.infDist_le_dist_of_mem (x := x)
          (mem_range_self (k+1) : ((↑(k+1) : ℝ) / m) ∈ grid m))
  · refine (Metric.le_infDist (range_nonempty _)).2 ?_
    rintro _ ⟨j,rfl⟩
    rw [Real.dist_eq]
    by_cases hj : j ≤ k
    · have e : (j : ℝ) / m ≤ (k : ℝ) / m := div_le_div_of_nonneg_right (by exact_mod_cast hj) hm.le
      exact (min_le_left _ _).trans (le_abs.mpr (Or.inl (by linarith)))
    · have hj' : k+1 ≤ j := by omega
      have e : ((k : ℝ) + 1) / m ≤ (j : ℝ) / m :=
        div_le_div_of_nonneg_right (by exact_mod_cast hj') hm.le
      exact (min_le_right _ _).trans (le_abs.mpr (Or.inr (by linarith)))

lemma wave_bound {m : ℝ} (hm : 0 < m) (x : ℝ) :
    0 ≤ wave m x ∧ wave m x ≤ 1 / m := by
  let k := ⌊m*x⌋
  have hk : (k : ℝ) ≤ m*x := Int.floor_le _
  have hk' : m*x < (k : ℝ)+1 := Int.lt_floor_add_one _
  have ha := (div_le_iff₀ hm).2 (by linarith : (k : ℝ) ≤ x*m)
  have hb := (le_div_iff₀ hm).2 (by linarith : x*m ≤ (k : ℝ)+1)
  rw [wave_formula hm k ha hb]
  constructor
  · exact le_min (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  · have hh : ((k : ℝ)+1)/m = (k : ℝ)/m + 1/m := add_div _ _ _
    have := min_le_left (x - (k : ℝ)/m) (((k : ℝ)+1)/m - x)
    linarith

def seams (m : ℝ) : Set ℝ := range fun k : ℤ => (k : ℝ) / (2*m)

lemma wave_affine {m x : ℝ} (hm : 0 < m) (hx : x ∉ seams m) :
    ∃ s ∈ ({1,-1} : Set ℝ), ∀ᶠ y in 𝓝 x, wave m y - wave m x = s * (y-x) := by
  let k := ⌊m*x⌋
  let a : ℝ := (k : ℝ)/m
  let b : ℝ := ((k : ℝ)+1)/m
  let c : ℝ := ((k : ℝ)+1/2)/m
  have ha : a < x := by
    refine lt_of_le_of_ne ((div_le_iff₀ hm).mpr (by
      have := Int.floor_le (m*x)
      dsimp [k]
      linarith)) ?_
    intro hx'
    apply hx
    refine ⟨2*k, ?_⟩
    rw [← hx']
    push_cast
    dsimp [a]
    ring
  have hb : x < b := (lt_div_iff₀ hm).2 (by
    have := Int.lt_floor_add_one (m*x)
    dsimp [k]
    linarith)
  have hc : x ≠ c := by
    intro h
    apply hx
    refine ⟨2*k+1, ?_⟩
    rw [h]
    push_cast
    dsimp [c]
    ring
  have hmid : a + b = 2*c := by dsimp [a,b,c]; ring
  rcases lt_or_gt_of_ne hc with h | h
  · refine ⟨1, by simp, ?_⟩
    filter_upwards [Ioo_mem_nhds ha h] with y hy
    rw [wave_formula hm k hy.1.le (by linarith [hy.2] : y ≤ b),
      wave_formula hm k ha.le hb.le, min_eq_left (by linarith [hy.2]),
      min_eq_left (by linarith)]
    ring
  · refine ⟨-1, by simp, ?_⟩
    filter_upwards [Ioo_mem_nhds h hb] with y hy
    rw [wave_formula hm k (by linarith [hy.1] : a ≤ y) hy.2.le,
      wave_formula hm k ha.le hb.le, min_eq_right (by linarith [hy.1]),
      min_eq_right (by linarith)]
    ring

def diagonalL : Space →L[ℝ] Space :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,
    (10 : ℝ) • ContinuousLinearMap.proj 1, (100 : ℝ) • ContinuousLinearMap.proj 2]

def diagonalInvL : Space →L[ℝ] Space :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,
    (1/10 : ℝ) • ContinuousLinearMap.proj 1, (1/100 : ℝ) • ContinuousLinearMap.proj 2]

lemma diagL_eq (x : Space) : diagonalL x = diagonal x := by
  funext i
  fin_cases i <;> rfl

lemma diagInvL_eq (x : Space) : diagonalInvL x = diagonalInv x := by
  funext i
  fin_cases i
  · rfl
  · change (1/10 : ℝ) * x 1 = x 1 / 10
    ring
  · change (1/100 : ℝ) * x 2 = x 2 / 100
    ring

def diagE : Space ≃L[ℝ] Space where
  toFun := diagonal
  invFun := diagonalInv
  left_inv x := by
    funext i
    fin_cases i
    · rfl
    · change 10*x 1/10 = x 1
      ring
    · change 100*x 2/100 = x 2
      ring
  right_inv x := by
    funext i
    fin_cases i
    · rfl
    · change 10*(x 1/10) = x 1
      ring
    · change 100*(x 2/100) = x 2
      ring
  map_add' := by simp [← diagL_eq]
  map_smul' := by simp [← diagL_eq]
  continuous_toFun := by
    rw [← show (⇑diagonalL : Space → Space) = diagonal from funext diagL_eq]
    exact diagonalL.continuous
  continuous_invFun := by
    rw [← show (⇑diagonalInvL : Space → Space) = diagonalInv from funext diagInvL_eq]
    exact diagonalInvL.continuous

def functionalL : Space →L[ℝ] ℝ :=
  (33/50 : ℝ) • ContinuousLinearMap.proj 0 -
    (117/40 : ℝ) • ContinuousLinearMap.proj 1 +
    (660/103 : ℝ) • ContinuousLinearMap.proj 2

lemma functionalL_eq (x : Space) : functionalL x = functional x := rfl

def direction : Space := diagonalInv vector

def coupling : ℝ := functionalL direction

lemma coupling_bound : |coupling| ≤ 1/2 := by
  change |(33/50 : ℝ)*1 - (117/40)*((97/20)/10) + (660/103)*((103/10)/100)| ≤ _
  norm_num

def scalarMap (m t : ℝ) : ℝ := t + coupling * wave m t

lemma scalar_anti (m : ℝ) : AntilipschitzWith 2 (scalarMap m) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro a b
  have hw := (wave_lip m).dist_le_mul a b
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hw ⊢
  have hh : a-b = (scalarMap m a-scalarMap m b) - coupling*(wave m a-wave m b) := by
    unfold scalarMap
    ring
  have ht : |a-b| ≤ |scalarMap m a-scalarMap m b| + |coupling*(wave m a-wave m b)| := by
    calc
      _ = |(scalarMap m a-scalarMap m b) - coupling*(wave m a-wave m b)| := congrArg abs hh
      _ ≤ _ := by simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (scalarMap m a-scalarMap m b) (-(coupling*(wave m a-wave m b)))
  rw [abs_mul] at ht
  have hh' := mul_le_mul coupling_bound hw (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/2)
  norm_num at *
  linarith

lemma scalar_surj {m : ℝ} (hm : 0 < m) : Function.Surjective (scalarMap m) := by
  intro t
  have hcont : Continuous (scalarMap m) :=
    continuous_id.add (continuous_const.mul (wave_lip m).continuous)
  let a := t - 1/m
  let b := t + 1/m
  have hp : 0 < 1/m := one_div_pos.mpr hm
  have h₁ : scalarMap m a ≤ t := by
    have h := wave_bound hm a
    have hl := (le_abs_self coupling).trans coupling_bound
    have he := mul_le_mul hl h.2 h.1 (by norm_num : 0 ≤ (1:ℝ)/2)
    unfold scalarMap
    dsimp [a]
    linarith
  have h₂ : t ≤ scalarMap m b := by
    have h := wave_bound hm b
    have hl := (neg_le_abs coupling).trans coupling_bound
    have he := mul_le_mul hl h.2 h.1 (by norm_num : 0 ≤ (1:ℝ)/2)
    unfold scalarMap
    dsimp [b]
    linarith
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (by dsimp [a,b]; linarith : a ≤ b)
    hcont.continuousOn ⟨h₁,h₂⟩
  exact ⟨r,hr⟩

def shear (m : ℝ) (x : Space) : Space := x + wave m (functionalL x) • direction

def ripple (m : ℝ) (x : Space) : Space := diagE (shear m x)

lemma functional_shear (m : ℝ) (x : Space) :
    functionalL (shear m x) = scalarMap m (functionalL x) := by
  simp [shear, scalarMap, coupling, mul_comm]

lemma shear_surj {m : ℝ} (hm : 0 < m) : Function.Surjective (shear m) := by
  intro y
  obtain ⟨r,hr⟩ := scalar_surj hm (functionalL y)
  let x : Space := y - wave m r • direction
  have hx : functionalL x = r := by
    simp only [x, map_sub, map_smul, smul_eq_mul]
    dsimp [scalarMap, coupling] at hr
    linarith [mul_comm (wave m r) (functionalL direction)]
  refine ⟨x,?_⟩
  rw [shear, hx]
  exact sub_add_cancel _ _

def directionL : ℝ →L[ℝ] Space :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight direction

lemma shear_lip (m : ℝ) : ∃ K, LipschitzWith K (shear m) := by
  exact ⟨_, LipschitzWith.id.add
    (directionL.lipschitz.comp ((wave_lip m).comp functionalL.lipschitz))⟩

lemma shear_anti (m : ℝ) : ∃ K, AntilipschitzWith K (shear m) := by
  refine ⟨1 + ‖directionL‖₊ * 2 * ‖functionalL‖₊, AntilipschitzWith.of_le_mul_dist ?_⟩
  intro x y
  have ht := (scalar_anti m).le_mul_dist (functionalL x) (functionalL y)
  rw [← functional_shear, ← functional_shear] at ht
  have hf := functionalL.lipschitz.dist_le_mul (shear m x) (shear m y)
  have hw := ((wave_lip m).comp (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ))).dist_le_mul
    (functionalL x) (functionalL y)
  simp only [Function.comp_apply, id_eq, mul_one, NNReal.coe_one, one_mul] at hw
  have hdir := directionL.lipschitz.dist_le_mul (wave m (functionalL x)) (wave m (functionalL y))
  have q (z : Space) : z = shear m z - directionL (wave m (functionalL z)) := by
    change z = (z + wave m (functionalL z) • direction) - wave m (functionalL z) • direction
    abel
  conv_lhs => rw [q x, q y]
  have hsum := dist_sub_sub_le (shear m x) (directionL (wave m (functionalL x)))
    (shear m y) (directionL (wave m (functionalL y)))
  refine hsum.trans ?_
  have hp : 0 ≤ (‖directionL‖₊ : ℝ) := NNReal.coe_nonneg _
  have hh : 0 ≤ (‖functionalL‖₊ : ℝ) := NNReal.coe_nonneg _
  norm_num at ht ⊢
  calc
    _ ≤ dist (shear m x) (shear m y) +
        (‖directionL‖₊ : ℝ) * (2 * ((‖functionalL‖₊ : ℝ) * dist (shear m x) (shear m y))) := by
      gcongr
      exact hdir.trans (mul_le_mul_of_nonneg_left
        (hw.trans (ht.trans (mul_le_mul_of_nonneg_left hf (by norm_num)))) hp)
    _ = _ := by simp only [coe_nnnorm]; ring

lemma ripple_lip (m : ℝ) : ∃ K, LipschitzWith K (ripple m) := by
  obtain ⟨K,hK⟩ := shear_lip m
  exact ⟨_, diagE.lipschitz.comp hK⟩

lemma ripple_anti (m : ℝ) : ∃ K, AntilipschitzWith K (ripple m) := by
  obtain ⟨K,hK⟩ := shear_anti m
  exact ⟨_, diagE.antilipschitz.comp hK⟩

lemma ripple_isOpenEmbedding {m : ℝ} (hm : 0 < m) :
    IsOpenEmbedding (ripple m) := by
  obtain ⟨K,hK⟩ := ripple_anti m
  obtain ⟨L,hL⟩ := ripple_lip m
  have hs : Function.Surjective (ripple m) := diagE.surjective.comp (shear_surj hm)
  exact ⟨hK.isEmbedding hL.continuous, by rw [hs.range_eq]; exact isOpen_univ⟩


lemma ripple_formula (m : ℝ) (x : Space) :
    ripple m x = diagonal x + wave m (functionalL x) • vector := by
  unfold ripple shear
  rw [map_add, map_smul]
  change diagonal x + wave m (functionalL x) • diagE (diagE.symm vector) = _
  rw [diagE.apply_symm_apply]

lemma ripple_local {m : ℝ} (hm : 0 < m) {x : Space} (hx : functionalL x ∉ seams m) :
    ∃ s ∈ ({1,-1} : Set ℝ), ∀ᶠ y in 𝓝 x, ripple m y - ripple m x = branch s (y-x) := by
  obtain ⟨s,hs,he⟩ := wave_affine hm hx
  refine ⟨s,hs,?_⟩
  filter_upwards [functionalL.continuous.continuousAt.tendsto.eventually he] with y hy
  rw [ripple_formula, ripple_formula, branch, diagonal_sub, ← functionalL_eq, map_sub]
  rw [← hy, sub_smul]
  abel

lemma unsplit_volume (m : ℝ) : volume (functionalL ⁻¹' seams m) = 0 := by
  have hs : Function.Surjective functionalL := by
    intro t
    refine ⟨![t/(33/50),0,0],?_⟩
    change (33/50 : ℝ)*(t/(33/50)) - (117/40)*0 + (660/103)*0 = t
    ring
  obtain ⟨c,_,hc⟩ := functionalL.toLinearMap.exists_map_addHaar_eq_smul_addHaar
    (volume : Measure Space) (volume : Measure ℝ) hs
  have hcount : (seams m).Countable := countable_range _
  change Measure.map (⇑functionalL) (volume : Measure Space) = c • (volume : Measure ℝ) at hc
  rw [← Measure.map_apply functionalL.continuous.measurable hcount.measurableSet, hc,
    Measure.smul_apply, hcount.measure_zero volume, smul_zero]

-- Each seam set is null. The inverse Lipschitz estimate also makes its
-- preimage null, so both factors have affine formulas almost everywhere.
lemma both_unsplit (m : ℝ) : ∀ᵐ x ∂(volume : Measure Space),
    functionalL x ∉ seams m ∧ functionalL (ripple m x) ∉ seams m := by
  have h₁ : ∀ᵐ x ∂(volume : Measure Space), functionalL x ∉ seams m := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure Space) (functionalL ⁻¹' seams m) = 0
    exact unsplit_volume m
  obtain ⟨K,hK⟩ := ripple_anti m
  have h₂ : ∀ᵐ x ∂(volume : Measure Space), functionalL (ripple m x) ∉ seams m := by
    rw [ae_iff]
    simp only [not_not]
    change volume (ripple m ⁻¹' (functionalL ⁻¹' seams m)) = 0
    have hb := hK.hausdorffMeasure_preimage_le (by norm_num : 0 ≤ (3 : ℝ))
      (functionalL ⁻¹' seams m)
    have hh : (μH[3] : Measure Space) = volume := by
      simpa using (hausdorffMeasure_pi_real (ι := Fin 3))
    rw [hh, unsplit_volume, mul_zero] at hb
    exact le_antisymm hb bot_le
  exact h₁.and h₂

lemma branch_bounds {s : ℝ} (hs : s ∈ ({1,-1} : Set ℝ)) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ u ≤ 80*l ∧
      ∀ x, l^2 * squareNorm x ≤ squareNorm (branch s x) ∧
        squareNorm (branch s x) ≤ u^2 * squareNorm x := by
  simp only [mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl
  · exact ⟨217/100,173,by norm_num,by norm_num,by norm_num,
      fun x => ⟨lower_plus x, by simpa only [div_one] using upper_plus x⟩⟩
  · exact ⟨3/5,48,by norm_num,by norm_num,by norm_num,
      fun x => ⟨lower_minus x, by simpa only [div_one] using upper_minus x⟩⟩

def doubled (m : ℝ) : Space → Space := ripple m ∘ ripple m

lemma doubled_dist {m : ℝ} (hm : 0 < m) : essentialDistortionLE (doubled m) (6400^2) := by
  filter_upwards [both_unsplit m] with x hx
  obtain ⟨s,hs,h₁⟩ := ripple_local hm hx.1
  obtain ⟨t,ht,h₂⟩ := ripple_local hm hx.2
  obtain ⟨l,u,hl,hu,hul,hb⟩ := branch_bounds hs
  obtain ⟨l',u',hl',hu',hul',hb'⟩ := branch_bounds ht
  obtain ⟨K,hK⟩ := ripple_lip m
  have hlocal : ∀ᶠ y in 𝓝 x, doubled m y - doubled m x = branch t (branch s (y-x)) := by
    filter_upwards [h₁, hK.continuous.continuousAt.tendsto.eventually h₂] with y hy hz
    exact hz.trans (congrArg (branch t) hy)
  obtain ⟨r,hr,hlocal⟩ := Metric.eventually_nhds_iff.mp hlocal
  intro R hR
  refine ⟨r,hr,?_⟩
  intro y z hy hz hsquare
  rw [hlocal hy, hlocal hz]
  have hratio : (u'*u)^2 ≤ (6400 : ℝ)^2 * (l'*l)^2 := by
    have he : u'*u ≤ (80*l')*(80*l) := mul_le_mul hul' hul hu.le (by positivity)
    have hs := mul_le_mul he he (by positivity) (by positivity)
    nlinarith
  calc
    squareNorm (branch t (branch s (y-x))) ≤ u'^2 * squareNorm (branch s (y-x)) :=
      (hb' _).2
    _ ≤ (u'*u)^2 * squareNorm (y-x) := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb _).2 (sq_nonneg _)
    _ ≤ (6400 : ℝ)^2 * ((l'*l)^2 * squareNorm (z-x)) := by
      rw [hsquare, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hratio (squareNorm_nonneg _)
    _ ≤ R * squareNorm (branch t (branch s (z-x))) := by
      apply mul_le_mul hR.le _ (mul_nonneg (sq_nonneg _) (squareNorm_nonneg _)) (by linarith)
      rw [mul_pow, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hb _).1 (sq_nonneg _)).trans (hb' _).1

lemma sq_dist_lower (x : Space) : dist x 0 ^ 2 ≤ squareNorm x := by
  rw [dist_zero_right]
  have hn : ‖x‖ ≤ Real.sqrt (squareNorm x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 ?_
    intro i
    rw [Real.norm_eq_abs]
    nlinarith [coord_bound x i, Real.sq_sqrt (squareNorm_nonneg x),
      abs_nonneg (x i), Real.sqrt_nonneg (squareNorm x), sq_abs (x i)]
  nlinarith [Real.sq_sqrt (squareNorm_nonneg x), norm_nonneg x, Real.sqrt_nonneg (squareNorm x)]

lemma distortion_of_bilip {f : Space → Space} {L K : NNReal}
    (hf : LipschitzWith L f) (hg : AntilipschitzWith K f) : boundedDistortion f := by
  refine ⟨9 * (L : ℝ)^2 * (K : ℝ)^2, fun x R hR => ⟨1,by norm_num,?_⟩⟩
  intro y z _ _ h
  have h₁ := hf.dist_le_mul y x
  have h₂ := hg.le_mul_dist z x
  have hp (a b : Space) : dist (a-b) 0 = dist a b := by simp [dist_eq_norm]
  have h₃ := mul_le_mul h₁ h₁ dist_nonneg (by positivity)
  have h₄ := mul_le_mul h₂ h₂ dist_nonneg (by positivity)
  calc
    squareNorm (f y-f x) ≤ 3 * dist (f y) (f x)^2 := by simpa [hp] using sqNorm_bound (f y-f x)
    _ ≤ 3 * (L : ℝ)^2 * dist y x^2 := by nlinarith
    _ ≤ 3 * (L : ℝ)^2 * squareNorm (y-x) := by
      gcongr
      simpa [hp] using sq_dist_lower (y-x)
    _ = 3 * (L : ℝ)^2 * squareNorm (z-x) := by rw [h]
    _ ≤ 3 * (L : ℝ)^2 * (3 * dist z x^2) := by
      gcongr
      simpa [hp] using sqNorm_bound (z-x)
    _ ≤ 3 * (L : ℝ)^2 * (3 * (K : ℝ)^2 * dist (f z) (f x)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    _ ≤ R * squareNorm (f z-f x) := by
      rw [show 3*(L : ℝ)^2*(3*(K : ℝ)^2*dist (f z) (f x)^2) =
        (9*(L : ℝ)^2*(K : ℝ)^2)*dist (f z) (f x)^2 by ring]
      exact mul_le_mul hR.le (by simpa [hp] using sq_dist_lower (f z-f x))
        (sq_nonneg _) (by linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (sq_nonneg (L:ℝ))) (sq_nonneg (K:ℝ))])

lemma doubled_bounded (m : ℝ) : boundedDistortion (doubled m) := by
  obtain ⟨L,hL⟩ := ripple_lip m
  obtain ⟨K,hK⟩ := ripple_anti m
  exact distortion_of_bilip (hL.comp hL) (hK.comp hK)

def limitMap : Space ≃L[ℝ] Space := diagE.trans diagE

lemma ripple_error {m : ℝ} (hm : 0 < m) (x : Space) :
    dist (ripple m x) (diagE x) ≤ ‖vector‖ / m := by
  rw [ripple_formula]
  change dist (diagE x + wave m (functionalL x) • vector) (diagE x) ≤ _
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (wave_bound hm _).1]
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using
    mul_le_mul_of_nonneg_right (wave_bound hm (functionalL x)).2 (norm_nonneg vector)

lemma uniform_limit : TendstoUniformly (fun n : ℕ => doubled ((n : ℝ)+1)) limitMap atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  let C : ℝ := ‖vector‖ + ‖diagE.toContinuousLinearMap‖ * ‖vector‖
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x
  let m : ℝ := (n : ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hcn : C / ε < m := by
    have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [m]
    linarith
  have hcm : C / m < ε := (div_lt_iff₀ hm).2 (by
    have := (div_lt_iff₀ hε).1 hcn
    linarith)
  rw [dist_comm]
  change dist (ripple m (ripple m x)) (diagE (diagE x)) < ε
  calc
    _ ≤ dist (ripple m (ripple m x)) (diagE (ripple m x)) +
        dist (diagE (ripple m x)) (diagE (diagE x)) := dist_triangle _ _ _
    _ ≤ ‖vector‖ / m + ‖diagE.toContinuousLinearMap‖ * (‖vector‖ / m) := by
      apply add_le_add (ripple_error hm _)
      exact (diagE.toContinuousLinearMap.lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (ripple_error hm _) (norm_nonneg _))
    _ = C / m := by dsimp [C]; ring
    _ < ε := hcm

lemma limit_bad (x : Space) : ¬ distortionLE limitMap x (2*6400^2) := by
  intro h
  obtain ⟨r,hr,hh⟩ := h (90000000 : ℝ) (by norm_num)
  let u : Space := ![0,0,1]
  let v : Space := ![1,0,0]
  have he (t : ℝ) :
      squareNorm ((x+t • u)-x) = squareNorm ((x+t • v)-x) := by
    change (x 0+t*0-x 0)^2+(x 1+t*0-x 1)^2+(x 2+t*1-x 2)^2 =
      (x 0+t*1-x 0)^2+(x 1+t*0-x 1)^2+(x 2+t*0-x 2)^2
    ring
  have htu : Tendsto (fun t : ℝ => x+t • u) (𝓝 0) (𝓝 x) := by
    have hcon : Continuous (fun t : ℝ => x+t • u) := by fun_prop
    simpa only [zero_smul, add_zero] using (hcon.continuousAt (x := (0:ℝ))).tendsto
  have htv : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
    have hcon : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using (hcon.continuousAt (x := (0:ℝ))).tendsto
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, dist (x+t • u) x < r ∧ dist (x+t • v) x < r :=
    (htu.eventually (Metric.ball_mem_nhds x hr)).and (htv.eventually (Metric.ball_mem_nhds x hr))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  have hb : dist (δ/2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < δ/2)]
    linarith
  obtain ⟨ha,hb'⟩ := hball hb
  have hres := hh _ _ ha hb' (he _)
  simp only [map_add, map_smul, add_sub_cancel_left] at hres
  have hlu : limitMap u = ![0,0,10000] := by
    funext i
    fin_cases i
    · rfl
    · change (10:ℝ)*(10*0)=0
      ring
    · change (100:ℝ)*(100*1)=10000
      ring
  have hlv : limitMap v = ![1,0,0] := by
    funext i
    fin_cases i
    · rfl
    · change (10:ℝ)*(10*0)=0
      ring
    · change (100:ℝ)*(100*0)=0
      ring
  rw [hlu, hlv] at hres
  change (δ/2*0)^2+(δ/2*0)^2+(δ/2*10000)^2 ≤
    90000000*((δ/2*1)^2+(δ/2*0)^2+(δ/2*0)^2) at hres
  nlinarith [sq_pos_of_pos hδ]

end DistortionCounterexample

open DistortionCounterexample OMA.S_arxiv_2302_01446

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_01446.main) := by
  intro h
  have hle := h (fun n => doubled ((n : ℝ)+1)) limitMap 0 (6400^2) (by norm_num)
    (fun n => ⟨(ripple_isOpenEmbedding (by positivity : 0 < (n:ℝ)+1)).comp
      (ripple_isOpenEmbedding (by positivity : 0 < (n:ℝ)+1)), doubled_bounded _⟩)
    (fun K hK => Eventually.of_forall fun n => by
      filter_upwards [doubled_dist (by positivity : 0 < (n:ℝ)+1)] with x hx
      exact fun K' hK' => hx K' (hK.trans hK'))
    (by simpa only [add_zero] using uniform_limit.tendstoLocallyUniformly)
  have hh : ∀ᵐ x ∂(volume : Measure Space), False := by
    filter_upwards [hle] with x hx
    exact limit_bad x (by simpa only [add_zero] using hx)
  have hz : (volume : Measure Space) univ = 0 := by simpa using (ae_iff.1 hh)
  exact (isOpen_univ.measure_pos (μ := (volume : Measure Space)) univ_nonempty).ne' hz

