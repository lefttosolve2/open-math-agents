import OMAStatements.S_mo_361044
import Mathlib

open scoped ENNReal
open OMA.S_mo_361044

private def good {X : Type} [MetricSpace X] (f : X → ℝ) (e : ℝ) (x : X) (k : ℝ) :=
  0 ≤ k ∧ ∀ y z, f y - f z - 2*e ≤ k * (dist x y + dist x z)

private theorem pick {X : Type} [MetricSpace X] (f : X → ℝ) (hf : Continuous f)
    (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (e : ℝ) (he : 0 < e) (x : X) :
    ∃ k, good f e x k ∧ ∀ t, good f e x t → k ≤ t := by
  let S := {k | good f e x k}
  have hc : IsClosed S := by
    change IsClosed ({k : ℝ | 0 ≤ k} ∩ {k | ∀ y z, f y - f z - 2*e ≤ k * (dist x y + dist x z)})
    apply IsClosed.inter (isClosed_le continuous_const continuous_id)
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro y
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro z
    apply isClosed_le continuous_const
    fun_prop
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) e he
  have hn : S.Nonempty := by
    refine ⟨1/d, (by positivity : 0 ≤ 1/d), ?_⟩
    intro y z
    by_cases H : dist x y + dist x z < d
    · have hy := h (x := y) (by rw [dist_comm]; linarith [dist_nonneg (x:=x) (y:=z)])
      have hz := h (x := z) (by rw [dist_comm]; linarith [dist_nonneg (x:=x) (y:=y)])
      rw [Real.dist_eq, abs_lt] at hy hz
      have hn : 0 ≤ (1/d)*(dist x y + dist x z) := by positivity
      linarith
    · have H' : 1 ≤ (dist x y + dist x z)/d := (le_div_iff₀ hd).2 (by linarith)
      rw [div_eq_inv_mul] at H'
      rw [one_div]
      linarith [(hb y).2, (hb z).1]
  have hl : BddBelow S := ⟨0, fun _ h => h.1⟩
  exact ⟨sInf S, hc.csInf_mem hn hl, fun _ h => csInf_le hl h⟩

private theorem fromLip {X : Type} [MetricSpace X] (f : X → ℝ) (x y : X) (M : ℝ)
    (hM : 0 ≤ M) (h : lipConst f x ≤ ENNReal.ofReal M) :
    |f x - f y| ≤ M * dist x y := by
  by_cases hy : y = x
  · simp [hy]
  apply (div_le_iff₀ (dist_pos.mpr (Ne.symm hy))).1
  apply (ENNReal.ofReal_le_ofReal_iff hM).1
  apply le_trans _ h
  unfold lipConst
  apply le_iSup_of_le y
  exact le_iSup (fun _ : y ≠ x => ENNReal.ofReal (|f x - f y| / dist x y)) hy

private theorem toLip {X : Type} [MetricSpace X] (f : X → ℝ) (x : X) (M : ℝ)
    (h : ∀ y, |f x - f y| ≤ M * dist x y) : lipConst f x ≤ ENNReal.ofReal M := by
  apply iSup_le
  intro y
  apply iSup_le
  intro hy
  exact ENNReal.ofReal_mono ((div_le_iff₀ (dist_pos.mpr (Ne.symm hy))).2 (h y))

theorem OMA.solution : type_of% @OMA.S_mo_361044.main := by
  classical
  intro X _ f hf hb e he
  choose k hk hmin using pick f hf hb e he
  let g (x : X) := ⨆ y, f y - e - k x * dist x y
  have lo (x y : X) : f y - e - k x * dist x y ≤ g x := by
    apply le_ciSup (c := y)
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    linarith [(hb z).2, mul_nonneg (hk x).1 (dist_nonneg (x:=x) (y:=z))]
  have hi (x z : X) : g x ≤ f z + e + k x * dist x z := by
    have : Nonempty X := ⟨x⟩
    apply ciSup_le
    intro y
    linarith only [(hk x).2 y z]
  have close (x : X) : f x - e ≤ g x ∧ g x ≤ f x + e := by
    simpa using And.intro (lo x x) (hi x x)
  have ordered (x w : X) (H : k w ≤ k x) : |g x - g w| ≤ k w * dist x w := by
    have : Nonempty X := ⟨x⟩
    have L (y : X) : f y - e - k x * dist x y ≤ g w + k w * dist x w := by
      have h := mul_le_mul_of_nonneg_left (dist_triangle_left w y x) (hk w).1
      nlinarith [lo w y, mul_le_mul_of_nonneg_right H (dist_nonneg (x:=x) (y:=y))]
    apply abs_sub_le_iff.2
    constructor
    · have h : g x ≤ g w + k w * dist x w := ciSup_le L
      linarith
    · by_cases eq : k x = k w
      · have h : g w ≤ g x + k w * dist x w := by
          apply ciSup_le
          intro y
          have h := mul_le_mul_of_nonneg_left (dist_triangle x w y) (hk w).1
          have hh := lo x y
          rw [eq] at hh
          linarith only [hh, h]
        linarith
      · by_contra! bad
        let a := g w - k w * dist x w - g x
        have ha : 0 < a := by dsimp [a]; linarith
        have U (z : X) : g x + a ≤ f z + e + k x * dist x z := by
          have h := mul_le_mul_of_nonneg_left (dist_triangle_left w z x) (hk w).1
          dsimp [a]
          nlinarith [hi w z, mul_le_mul_of_nonneg_right H (dist_nonneg (x:=x) (y:=z))]
        have hh : good f e x (k x / (1+a)) := by
          refine ⟨div_nonneg (hk x).1 (by linarith), ?_⟩
          intro y z
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1+a)]
          have h1 := lo x y
          have h2 := U z
          have h3 : f y - f z - 2*e ≤ 1 := by linarith [(hb y).2, (hb z).1]
          nlinarith [mul_le_mul_of_nonneg_right h3 ha.le]
        exact (not_lt_of_ge (hmin x _ hh)) (div_lt_self (by linarith [(hk w).1, lt_of_le_of_ne H (Ne.symm eq)]) (by linarith))
  have slope (x y : X) : |g x - g y| ≤ k x * dist x y := by
    rcases le_total (k x) (k y) with h|h
    · simpa [abs_sub_comm (g y), dist_comm y x] using ordered y x h
    · exact (ordered x y h).trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  have bound (F : X → ℝ) (x : X) (M : ℝ) (hm : 0 ≤ M) (H : lipConst F x ≤ ENNReal.ofReal M)
      (hc : ∀ y, f y - e ≤ F y ∧ F y ≤ f y + e) : k x ≤ M := by
    apply hmin x
    refine ⟨hm, ?_⟩
    intro y z
    have h1 := abs_sub_le_iff.1 (fromLip F x y M hm H)
    have h2 := abs_sub_le_iff.1 (fromLip F x z M hm H)
    nlinarith [(hc y).1, (hc z).2, h1.2, h2.1]
  have K (x : X) : lipConst g x = ENNReal.ofReal (k x) := by
    have H := toLip g x _ (slope x)
    have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top H
    apply le_antisymm H
    apply (ENNReal.ofReal_le_iff_le_toReal fin).2
    apply bound g _ _ ENNReal.toReal_nonneg _ close
    rw [ENNReal.ofReal_toReal fin]
  have orig (x : X) : ENNReal.ofReal (k x) ≤ lipConst f x := by
    by_cases ht : lipConst f x = ⊤
    · simp [ht]
    apply (ENNReal.ofReal_le_iff_le_toReal ht).2
    apply bound f _ _ ENNReal.toReal_nonneg _ (fun y => by constructor <;> linarith)
    rw [ENNReal.ofReal_toReal ht]
  have smooth (x w : X) (M : ℝ) (hm : 0 ≤ M) (hw : lipConst f w ≤ ENNReal.ofReal M) (hxm : k x ≤ M) :
      k w ≤ k x + e⁻¹ * dist x w * M^2 := by
    apply hmin w
    refine ⟨add_nonneg (hk x).1 (by positivity), ?_⟩
    intro y z
    let D := dist w y + dist w z
    have hd : 0 ≤ D := by dsimp [D]; positivity
    change f y - f z - 2*e ≤ (k x + e⁻¹ * dist x w * M^2)*D
    by_cases hp : f y - f z ≤ 2*e
    · have hn : 0 ≤ (k x + e⁻¹ * dist x w * M^2)*D := mul_nonneg (add_nonneg (hk x).1 (by positivity)) hd
      linarith
    have h1 := abs_sub_le_iff.1 (fromLip f w y M hm hw)
    have h2 := abs_sub_le_iff.1 (fromLip f w z M hm hw)
    have hD : 2*e ≤ M*D := by dsimp [D]; nlinarith [h1.2, h2.1]
    have hdist : dist x y + dist x z ≤ D + 2 * dist x w := by dsimp [D]; linarith [dist_triangle x w y, dist_triangle x w z]
    have hh := ((hk x).2 y z).trans (mul_le_mul_of_nonneg_left hdist (hk x).1)
    have hprod := mul_le_mul_of_nonneg_left hD (show 0 ≤ e⁻¹ * dist x w * M by positivity)
    have hcancel : e⁻¹ * e = 1 := inv_mul_cancel₀ he.ne'
    nlinarith [mul_le_mul_of_nonneg_right hxm (dist_nonneg (x:=x) (y:=w)), congrArg (fun t : ℝ => t * dist x w * M) hcancel]
  refine ⟨fun x => (g x - f x)/e, ?_, ?_⟩
  · intro x
    constructor
    · apply (le_div_iff₀ he).2
      linarith [(close x).1]
    · apply (div_le_iff₀ he).2
      linarith [(close x).2]
  have heq : (fun x => f x + e * ((g x - f x)/e)) = g := by
    funext x
    field_simp
    <;> ring
  rw [heq]
  constructor
  · intro x
    rw [K]; exact orig x
  · intro x w _
    by_cases eq : x = w
    · simp [eq]
    let A := max (lipConst f x) (lipConst f w)
    change _ ≤ ENNReal.ofReal (e⁻¹ * dist x w) * A^2
    by_cases ht : A = ⊤
    · have hp : 0 < e⁻¹ * dist x w := mul_pos (inv_pos.2 he) (dist_pos.2 eq)
      simp [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne']
    let M := A.toReal
    have hx : lipConst f x ≤ ENNReal.ofReal M := by dsimp [M]; rw [ENNReal.ofReal_toReal ht]; exact le_max_left _ _
    have hw : lipConst f w ≤ ENNReal.ofReal M := by dsimp [M]; rw [ENNReal.ofReal_toReal ht]; exact le_max_right _ _
    have hm : 0 ≤ M := ENNReal.toReal_nonneg
    have s1 := smooth x w M hm hw ((ENNReal.ofReal_le_ofReal_iff hm).1 ((orig x).trans hx))
    have s2 := smooth w x M hm hx ((ENNReal.ofReal_le_ofReal_iff hm).1 ((orig w).trans hw))
    rw [dist_comm w x] at s2
    rw [K, K, ← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_pow hm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (hk w).1, ← ENNReal.ofReal_sub _ (hk x).1]
    exact max_le (ENNReal.ofReal_mono (by linarith)) (ENNReal.ofReal_mono (by linarith))
