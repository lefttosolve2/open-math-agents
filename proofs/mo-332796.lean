import OMAStatements.S_mo_332796
import Mathlib.Analysis.Calculus.Deriv.Add

open OMA.S_mo_332796
open Set Filter
open scoped Topology BigOperators ContDiff

noncomputable section

private lemma dot_add_left (x y z : V) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, Pi.add_apply]; ring

private lemma dot_smul_left (a : ℝ) (x y : V) : dot (a • x) y = a * dot x y := by
  simp [dot, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot_sub_left (x y z : V) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, Pi.sub_apply]; ring

private lemma dot_symm (x y : V) : dot x y = dot y x := by unfold dot; ring

private lemma dot_smul_right (a : ℝ) (x y : V) : dot x (a • y) = a * dot x y := by
  simp [dot, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot_sub_right (x y z : V) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, Pi.sub_apply]; ring

private lemma omega_add_left (x y z : V) : omega (x + y) z = omega x z + omega y z := by
  simp [omega, Pi.add_apply]; ring

private lemma omega_smul_left (a : ℝ) (x y : V) : omega (a • x) y = a * omega x y := by
  simp [omega, Pi.smul_apply, smul_eq_mul]; ring

private lemma omega_skew (x y : V) : omega x y = -omega y x := by unfold omega; ring

private lemma omega_self (x : V) : omega x x = 0 := by unfold omega; ring

private lemma dot_rot (x y : V) : dot (rot x) y = omega x y := by
  norm_num [dot, omega, rot, Fin.val_natCast] <;> ring

private lemma rot_dot_rot (x : V) : dot (rot x) (rot x) = dot x x := by
  norm_num [dot, rot, Fin.val_natCast] <;> ring

private lemma rot_add (x y : V) : rot (x + y) = rot x + rot y := by
  funext i
  by_cases hi : i.val = 0 <;> by_cases hj : i.val = 1 <;> by_cases hk : i.val = 2 <;>
    simp [rot, hi, hj, hk, Pi.add_apply, add_comm]

private lemma rot_smul (t : ℝ) (x : V) : rot (t • x) = t • rot x := by
  funext i
  by_cases hi : i.val = 0 <;> by_cases hj : i.val = 1 <;> by_cases hk : i.val = 2 <;>
    simp [rot, hi, hj, hk, Pi.smul_apply, smul_eq_mul]

private lemma dot_self_nonneg (x : V) : 0 ≤ dot x x := by
  unfold dot
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private lemma dot_self_pos {x : V} (hx : x ≠ 0) : 0 < dot x x := by
  apply lt_of_le_of_ne (dot_self_nonneg x)
  intro h
  apply hx
  funext i
  unfold dot at h
  fin_cases i
  · change x 0 = 0; apply mul_self_eq_zero.mp
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  · change x 1 = 0; apply mul_self_eq_zero.mp
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
  · change x 2 = 0; apply mul_self_eq_zero.mp
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
  · change x 3 = 0; apply mul_self_eq_zero.mp
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma scale_pos (x : V) : 0 < scale x := by
  unfold scale; linarith [dot_self_nonneg x]

private lemma denom_pos (x : V) : 0 < scale x * (scale x + 2 * dot x x) :=
  mul_pos (scale_pos x) (by linarith [scale_pos x, dot_self_nonneg x])

private lemma metric_symm (x u v : V) : metric x u v = metric x v u := by
  unfold metric
  rw [dot_symm u v]
  ring

private lemma metric_dot_inverse (x y w : V) : metric x (inverseMetric x y) w = dot y w := by
  unfold metric inverseMetric
  simp only [← dot_rot x, dot_sub_left, dot_smul_left, dot_sub_right, dot_smul_right, rot_dot_rot]
  field_simp [(scale_pos x).ne', (denom_pos x).ne',
    (show 0 < scale x + 2 * dot x x by linarith [scale_pos x, dot_self_nonneg x]).ne']
  ring

private lemma connection_symm (x u v : V) : connection x u v = connection x v u := by
  apply congrArg (inverseMetric x)
  funext i
  simp only [lower, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [dot_symm u v]
  ring

private def metricChange (x h u v : V) : ℝ :=
  dot x h * dot u v + 2 * (omega h u * omega x v + omega x u * omega h v)

private lemma metricChange_lower (x h u v : V) :
    metricChange x h u v = dot (lower x h u) v + dot (lower x h v) u := by
  simp only [metricChange, lower, dot_add_left, dot_sub_left, dot_smul_left, dot_rot]
  rw [dot_symm v u, omega_skew v u]
  ring

private lemma hasDotDerivative {f g : ℝ → V} {df dg : V}
    (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) 0)
    (hg : ∀ i, HasDerivAt (fun t ↦ g t i) (dg i) 0) :
    HasDerivAt (fun t ↦ dot (f t) (g t)) (dot df (g 0) + dot (f 0) dg) 0 := by
  refine (HasDerivAt.add (HasDerivAt.add (HasDerivAt.add ((hf 0).mul (hg 0))
    ((hf 1).mul (hg 1))) ((hf 2).mul (hg 2))) ((hf 3).mul (hg 3))).congr_deriv ?_
  unfold dot
  ring

private lemma hasOmegaDerivative {f g : ℝ → V} {df dg : V}
    (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (df i) 0)
    (hg : ∀ i, HasDerivAt (fun t ↦ g t i) (dg i) 0) :
    HasDerivAt (fun t ↦ omega (f t) (g t)) (omega df (g 0) + omega (f 0) dg) 0 := by
  refine (HasDerivAt.add (HasDerivAt.sub ((hf 0).mul (hg 1)) ((hf 1).mul (hg 0)))
    (HasDerivAt.sub ((hf 2).mul (hg 3)) ((hf 3).mul (hg 2)))).congr_deriv ?_
  unfold omega
  ring

private lemma hasMetricDerivative {x y : ℝ → V} {dx dy : V} (w : V)
    (hx : ∀ i, HasDerivAt (fun t ↦ x t i) (dx i) 0)
    (hy : ∀ i, HasDerivAt (fun t ↦ y t i) (dy i) 0) :
    HasDerivAt (fun t ↦ metric (x t) (y t) w)
      (metricChange (x 0) dx (y 0) w + metric (x 0) dy w) 0 := by
  have hw : ∀ i : Fin 4, HasDerivAt (fun _ : ℝ ↦ w i) ((0 : V) i) 0 :=
    fun i ↦ hasDerivAt_const 0 (w i)
  have hscale := HasDerivAt.add (hasDerivAt_const (0 : ℝ) (1 : ℝ)) ((hasDotDerivative hx hx).div_const 2)
  have hterm := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).mul (hasOmegaDerivative hx hy)).mul
    (hasOmegaDerivative hx hw)
  refine (HasDerivAt.add (HasDerivAt.mul hscale (hasDotDerivative hy hw)) hterm).congr_deriv ?_
  simp [metric, scale, metricChange, dot, omega]
  ring

private lemma pathDerivative (x h : V) (i : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ (x + t • h) i) (h i) 0 := by
  change HasDerivAt (fun t : ℝ ↦ x i + t * h i) (h i) 0
  exact (HasDerivAt.add (hasDerivAt_const (0 : ℝ) (x i))
    ((hasDerivAt_id (0 : ℝ)).mul_const (h i))).congr_deriv (by simp)

private lemma metricCompatible (x u v w : V) :
    along (fun p ↦ metric p v w) x u =
      metric x (connection x u v) w + metric x v (connection x u w) := by
  have h := (hasMetricDerivative w (pathDerivative x u)
    (dy := (0 : V)) (fun i ↦ hasDerivAt_const (0 : ℝ) (v i))).deriv
  have hzero : metric x 0 w = 0 := by simp [metric, dot, omega]
  rw [zero_smul, add_zero, hzero, add_zero] at h
  rw [metric_symm x v, connection, connection, metric_dot_inverse, metric_dot_inverse]
  exact h.trans (metricChange_lower x u v w)

private lemma smoothConnection : ContDiff ℝ ∞ (fun p : V × V × V ↦ connection p.1 p.2.1 p.2.2) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;>
    simp [connection, inverseMetric, lower, scale, dot, omega, rot, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] <;>
    fun_prop (disch := intro p; first | exact (denom_pos p.1).ne' | exact (scale_pos p.1).ne')

private lemma loweredDerivative (x h u v z : V) :
    HasDerivAt (fun t : ℝ ↦ dot (lower (x + t • h) u v) z) (dot (lower h u v) z) 0 := by
  have heq : (fun t : ℝ ↦ dot (lower (x + t • h) u v) z) =
      (fun t : ℝ ↦ dot (lower x u v) z + t * dot (lower h u v) z) := by
    funext t
    simp only [lower, dot_add_left, dot_sub_left, dot_smul_left, omega_add_left, omega_smul_left]
    ring
  rw [heq]
  exact (HasDerivAt.add (hasDerivAt_const (0 : ℝ) (dot (lower x u v) z))
    ((hasDerivAt_id (0 : ℝ)).mul_const (dot (lower h u v) z))).congr_deriv (by simp)

private lemma connectionDerivative (x h u v z : V) :
    metric x (along (fun p ↦ connection p u v) x h) z =
      dot (lower h u v) z - metricChange x h (connection x u v) z := by
  have hp : Differentiable ℝ (fun t : ℝ ↦ (x + t • h, u, v)) := by fun_prop
  have hc : DifferentiableAt ℝ (fun t : ℝ ↦ connection (x + t • h) u v) 0 :=
    ((smoothConnection.differentiable (by simp)).comp hp).differentiableAt
  have hy := hasDerivAt_pi.mp hc.hasDerivAt
  have hd := (hasMetricDerivative z (pathDerivative x h) hy).deriv
  have heq :
      (fun t : ℝ ↦ metric (x + t • h) (connection (x + t • h) u v) z) =
      (fun t : ℝ ↦ dot (lower (x + t • h) u v) z) := by
    funext t
    exact metric_dot_inverse _ _ _
  change deriv (fun t : ℝ ↦ metric (x + t • h) (connection (x + t • h) u v) z) 0 = _ at hd
  rw [heq, (loweredDerivative x h u v z).deriv] at hd
  simp only [zero_smul, add_zero] at hd
  change _ = metricChange x h (connection x u v) z +
    metric x (along (fun p ↦ connection p u v) x h) z at hd
  linarith

private lemma metric_add_left (x u v z : V) : metric x (u + v) z = metric x u z + metric x v z := by
  simp [metric, dot, omega, Pi.add_apply]
  ring

private lemma metric_sub_left (x u v z : V) : metric x (u - v) z = metric x u z - metric x v z := by
  simp [metric, dot, omega, Pi.sub_apply]; ring

private def curvatureOrigin (u v z w : V) : ℝ :=
  dot (lower u v w) z - dot (lower v u w) z

private def pairing (x a b : V) : ℝ :=
  (1 / scale x) * dot a b - (2 / (scale x * (scale x + 2 * dot x x))) * omega x a * omega x b

private lemma dot_connection_eq (x a u v : V) :
    dot a (connection x u v) = pairing x a (lower x u v) := by
  simp only [connection, inverseMetric, pairing, dot_sub_right, dot_smul_right]
  rw [dot_symm a (rot x), dot_rot, dot_rot]
  ring

private def curvatureFormula (x u v z w : V) : ℝ :=
  curvatureOrigin u v z w - pairing x (lower x u z) (lower x v w) +
    pairing x (lower x v z) (lower x u w)

private lemma curvature_eq (x u v z w : V) : curvature x u v z w = curvatureFormula x u v z w := by
  simp only [curvature, curvatureFormula, curvatureOrigin, metric_sub_left, metric_add_left, connectionDerivative,
    metricChange_lower]
  rw [show metric x (connection x u (connection x v w)) z = dot (lower x u (connection x v w)) z
      from metric_dot_inverse _ _ _,
    show metric x (connection x v (connection x u w)) z = dot (lower x v (connection x u w)) z
      from metric_dot_inverse _ _ _, dot_connection_eq, dot_connection_eq]
  ring

private lemma curvatureOrigin_eq (u v z w : V) : curvatureOrigin u v z w =
    dot u w * dot v z - dot u z * dot v w -
      2 * (omega u z * omega v w - omega u w * omega v z + 2 * omega u v * omega z w) := by
  norm_num [curvatureOrigin, lower, dot, omega, rot, Fin.val_natCast,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma lower_zero (u v : V) : lower 0 u v = 0 := by
  simp [lower, dot, omega]

private lemma curvature_at_origin (u v z w : V) : curvature 0 u v z w = curvatureOrigin u v z w := by
  simp [curvature_eq, curvatureFormula, lower_zero, pairing, dot, omega]

private lemma curvatureOrigin_section (u v : V) : curvatureOrigin u v u v =
    (dot u v) ^ 2 - dot u u * dot v v - 6 * (omega u v) ^ 2 := by
  rw [curvatureOrigin_eq, dot_symm v u, omega_self, omega_self, omega_skew v u]
  ring

private lemma lower_symm (x u v : V) : lower x u v = lower x v u := by
  funext i
  simp only [lower, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [dot_symm u v]
  ring

private lemma lower_mix (x u v : V) (a b c : ℝ) :
    lower x (a • u) (b • v + c • u) = (a * b) • lower x u v + (a * c) • lower x u u := by
  funext i
  simp only [lower, rot_add, rot_smul, dot, omega, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma lower_square (x u v : V) (b c : ℝ) :
    lower x (b • v + c • u) (b • v + c • u) =
      b ^ 2 • lower x v v + (2 * b * c) • lower x u v + c ^ 2 • lower x u u := by
  funext i
  simp only [lower, rot_add, rot_smul, dot, omega, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma curvature_change (x u v : V) (a b c : ℝ) :
    curvature x (a • u) (b • v + c • u) (a • u) (b • v + c • u) =
      (a * b) ^ 2 * curvature x u v u v := by
  have ha : lower x (a • u) (a • u) = a ^ 2 • lower x u u := by
    simpa [pow_two] using lower_mix x u u a a 0
  simp only [curvature_eq, curvatureFormula, curvatureOrigin_section, ha, lower_square,
    lower_mix, lower_symm x (b • v + c • u) (a • u), lower_symm x v u]
  simp [pairing, dot, omega, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma curvature_zero_first (x v : V) : curvature x 0 v 0 v = 0 := by
  simp [curvature_eq, curvatureFormula, curvatureOrigin_eq, pairing, lower, dot, omega, rot]

private lemma formula_continuous : Continuous (fun p : V × (V × V) ↦ curvatureFormula p.1 p.2.1 p.2.2 p.2.1 p.2.2) := by
  have hconn := smoothConnection.continuous
  unfold curvatureFormula curvatureOrigin pairing
  have hlower : Continuous (fun p : V × V × V ↦ lower p.1 p.2.1 p.2.2) := by
    apply continuous_pi fun i ↦ ?_
    fin_cases i <;>
      norm_num [lower, dot, omega, rot, Fin.val_natCast, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] <;> fun_prop
  have hdot : Continuous (fun p : V × V ↦ dot p.1 p.2) := by unfold dot; fun_prop
  have homega : Continuous (fun p : V × V ↦ omega p.1 p.2) := by unfold omega; fun_prop
  have hscale : Continuous scale := by unfold scale dot; fun_prop
  fun_prop (disch := intro p; first | exact (denom_pos p.1).ne' | exact (scale_pos p.1).ne')

private lemma dot_sub_smul (c : ℝ) (u v : V) :
    dot u (v - c • u) = dot u v - c * dot u u := by
  simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma dot_normalized_self (u : V) (hu : 0 < dot u u) :
    dot ((Real.sqrt (dot u u))⁻¹ • u) ((Real.sqrt (dot u u))⁻¹ • u) = 1 := by
  let q := Real.sqrt (dot u u)
  have hq : q ^ 2 = dot u u := Real.sq_sqrt hu.le
  have hqne : q ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  change dot (q⁻¹ • u) (q⁻¹ • u) = 1
  rw [dot_smul_left, dot_smul_right, ← hq]
  field_simp [hqne]

private lemma nonpos_of_orthonormal (R : V → V → V → V → ℝ)
    (hchange : ∀ (u v : V) (a b c : ℝ),
      R (a • u) (b • v + c • u) (a • u) (b • v + c • u) = (a * b) ^ 2 * R u v u v)
    (hzero : ∀ v, R 0 v 0 v = 0)
    (hnegative : ∀ u v, dot u u = 1 → dot v v = 1 → dot u v = 0 → R u v u v < 0) :
    ∀ u v, R u v u v ≤ 0 := by
  intro u v
  by_cases hu : u = 0
  · simpa [hu, hzero]
  have hu_pos := dot_self_pos hu
  let c : ℝ := dot u v / dot u u
  let w : V := v - c • u
  have horth : dot u w = 0 := by
    change dot u (v - c • u) = 0
    rw [dot_sub_smul]
    dsimp [c]
    rw [div_mul_cancel₀ _ hu_pos.ne', sub_self]
  by_cases hw : w = 0
  · have hv : v = c • u := sub_eq_zero.mp hw
    have hv' : (0 : ℝ) • v + c • u = v := by simpa using hv.symm
    have hh := hchange u v 1 0 c
    rw [one_smul, hv'] at hh
    have hz : R u v u v = 0 := by simpa using hh
    exact hz.le
  have hw_pos := dot_self_pos hw
  let a : ℝ := (Real.sqrt (dot u u))⁻¹
  let b : ℝ := (Real.sqrt (dot w w))⁻¹
  have hU : dot (a • u) (a • u) = 1 := dot_normalized_self u hu_pos
  have hW : dot (b • w) (b • w) = 1 := dot_normalized_self w hw_pos
  have hUW : dot (a • u) (b • w) = 0 := by
    rw [dot_smul_left, dot_smul_right, horth, mul_zero, mul_zero]
  have hneg := hnegative _ _ hU hW hUW
  have hwn : b • w = b • v + (-(b * c)) • u := by
    dsimp [w]
    rw [smul_sub, ← mul_smul, neg_smul, sub_eq_add_neg]
  have heq := hchange u v a b (-(b * c))
  rw [hwn, heq] at hneg
  exact (neg_of_mul_neg_right hneg (sq_nonneg (a * b))).le

private lemma isCompact_orthonormalPairs :
    IsCompact {uv : V × V | dot uv.1 uv.1 = 1 ∧ dot uv.2 uv.2 = 1 ∧ dot uv.1 uv.2 = 0} := by
  let box : Set V := Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hb : IsCompact box := isCompact_Icc
  have hc₁ : Continuous (fun uv : V × V ↦ dot uv.1 uv.1) := by unfold dot; fun_prop
  have hc₂ : Continuous (fun uv : V × V ↦ dot uv.2 uv.2) := by unfold dot; fun_prop
  have hc₃ : Continuous (fun uv : V × V ↦ dot uv.1 uv.2) := by unfold dot; fun_prop
  have hbox : ∀ u : V, dot u u = 1 → u ∈ box := by
    intro u hu
    have hbound (i : Fin 4) : u i ^ 2 ≤ (1 : ℝ) ^ 2 := by
      unfold dot at hu
      fin_cases i
      · change u 0 ^ 2 ≤ (1 : ℝ) ^ 2
        nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
      · change u 1 ^ 2 ≤ (1 : ℝ) ^ 2
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 2), sq_nonneg (u 3)]
      · change u 2 ^ 2 ≤ (1 : ℝ) ^ 2
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 3)]
      · change u 3 ^ 2 ≤ (1 : ℝ) ^ 2
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    exact ⟨fun i ↦ (abs_le_of_sq_le_sq' (hbound i) zero_le_one).1,
      fun i ↦ (abs_le_of_sq_le_sq' (hbound i) zero_le_one).2⟩
  refine (hb.prod hb).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq hc₁ continuous_const).inter
      ((isClosed_eq hc₂ continuous_const).inter (isClosed_eq hc₃ continuous_const))
  · rintro ⟨u, v⟩ ⟨hu, hv, _⟩
    exact ⟨hbox u hu, hbox v hv⟩

set_option maxHeartbeats 600000 in
private lemma nonpositive_on_open : ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧
    (∀ x ∈ U, ∀ u v, curvature x u v u v ≤ 0) := by
  let K : Set (V × V) := {uv | dot uv.1 uv.1 = 1 ∧ dot uv.2 uv.2 = 1 ∧ dot uv.1 uv.2 = 0}
  let W : Set (V × (V × V)) := {p | curvatureFormula p.1 p.2.1 p.2.2 p.2.1 p.2.2 < 0}
  have hW : IsOpen W := isOpen_lt formula_continuous continuous_const
  have hsub : ({(0 : V)} ×ˢ K) ⊆ W := by
    intro p hp
    have hx0 : p.1 = 0 := Set.mem_singleton_iff.mp hp.1
    have hk : p.2 ∈ K := hp.2
    obtain ⟨hu, hv, huv⟩ := hk
    change curvatureFormula p.1 p.2.1 p.2.2 p.2.1 p.2.2 < 0
    rw [hx0, ← curvature_eq 0 p.2.1 p.2.2 p.2.1 p.2.2, curvature_at_origin,
      curvatureOrigin_section, hu, hv, huv]
    nlinarith [sq_nonneg (omega p.2.1 p.2.2)]
  obtain ⟨U, T, hU, _, hx, hK, hprod⟩ :=
    generalized_tube_lemma (s := ({(0 : V)} : Set V)) (t := K)
      isCompact_singleton (show IsCompact K from isCompact_orthonormalPairs) hW hsub
  have h0 : 0 ∈ U := hx (mem_singleton 0)
  refine ⟨U, hU, h0, fun x hxU ↦ nonpos_of_orthonormal (curvature x)
    (curvature_change x) (curvature_zero_first x) ?_⟩
  intro u v hu hv huv
  rw [curvature_eq]
  have hpT : (u, v) ∈ T := hK (show (u, v) ∈ K from ⟨hu, hv, huv⟩)
  have hpW : (x, (u, v)) ∈ W := hprod ⟨hxU, hpT⟩
  exact hpW

private lemma hermitian_witness : ∃ u v : Fin 4 → ℂ, hermitian 0 u v = 4 := by
  let u : Fin 4 → ℂ := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then Complex.I else 0
  let v : Fin 4 → ℂ := fun i ↦ if i.val = 2 then 1 else if i.val = 3 then Complex.I else 0
  refine ⟨u, v, ?_⟩
  apply Complex.ext <;>
    norm_num [hermitian, Fin.sum_univ_four, u, v, Fin.val_natCast] <;>
    norm_num [curvature_at_origin, curvatureOrigin_eq, unit, dot, omega, Fin.ext_iff, Fin.val_natCast,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

theorem OMA.solution : type_of% @OMA.S_mo_332796.main := by
  refine ⟨?_, metric_symm, ?_, connection_symm, metricCompatible, ?_⟩
  · unfold metric scale dot omega
    fun_prop
  · intro x u hu
    unfold metric
    have h := mul_pos (scale_pos x) (dot_self_pos hu)
    nlinarith [sq_nonneg (omega x u)]
  · obtain ⟨U, hU, hu, hsec⟩ := nonpositive_on_open
    exact ⟨U, hU, hu, hsec, hermitian_witness⟩

end
