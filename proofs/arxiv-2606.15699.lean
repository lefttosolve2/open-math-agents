import OMAStatements.S_arxiv_2606_15699

/-!
On the real line, use speed 1 on the positive ray and speed 2 + x² on the
negative ray. The two flatness equations hold separately on the two
components of every slit tangent line. The ratio of the two speeds varies
with the base point. A change of parameter can rescale both speeds or
interchange them, so it cannot make this metric locally Minkowskian.
-/

open Set Filter
open scoped BigOperators ContDiff Topology
open OMA.S_arxiv_2606_15699

namespace AlmostRationalLine

private noncomputable def c : Coords ℝ 1 :=
  (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).symm

private theorem coord (x : ℝ) (i : Fin 1) : c x i = x := rfl

private theorem axis_one (i : Fin 1) : axis c i = (1 : ℝ) := by
  fin_cases i
  change (@Pi.single (Fin 1) (fun _ => ℝ) _ _ 0 1) 0 = 1
  simp

private def speed (x : ℝ) : ℝ := 2 + x^2

private noncomputable def F (x y : ℝ) : ℝ := if 0 ≤ y then y else speed x * (-y)

private noncomputable def weight (x y : ℝ) : ℝ := if 0 ≤ y then 1 else speed x ^ 2

private theorem speed_pos (x : ℝ) : 0 < speed x := by
  dsimp [speed]
  positivity

private theorem smooth_branch {A B : ℝ × ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => if 0 ≤ z.2 then A z else B z)
      (slit (univ : Set ℝ)) := by
  let U : Set (ℝ × ℝ) := {z | 0 < z.2}
  let V : Set (ℝ × ℝ) := {z | z.2 < 0}
  have hoU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hoV : IsOpen V := isOpen_lt continuous_snd continuous_const
  have hU : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => if 0 ≤ z.2 then A z else B z) U :=
    hA.contDiffOn.congr (fun z hz => if_pos (le_of_lt hz))
  have hV : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => if 0 ≤ z.2 then A z else B z) V :=
    hB.contDiffOn.congr (fun z hz => if_neg (not_le_of_gt hz))
  apply (hU.union_of_isOpen hV hoU hoV).mono
  intro z hz
  rcases lt_or_gt_of_ne hz.2 with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem locally_sign (y : ℝ) (hy : y ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, (0 ≤ y+t ↔ 0 ≤ y) := by
  have hcont : ContinuousAt (fun t : ℝ => y+t) 0 := by fun_prop
  rcases lt_or_gt_of_ne hy with hy | hy
  · have h : ∀ᶠ t : ℝ in 𝓝 0, y+t < 0 :=
      hcont.eventually_lt continuousAt_const (by simpa using hy)
    filter_upwards [h] with t ht
    exact iff_of_false (not_le_of_gt ht) (not_le_of_gt hy)
  · have h : ∀ᶠ t : ℝ in 𝓝 0, 0 < y+t :=
      continuousAt_const.eventually_lt hcont (by simpa using hy)
    filter_upwards [h] with t ht
    exact iff_of_true ht.le hy.le

private theorem second_fibre (x y : ℝ) (hy : y ≠ 0) (i j : Fin 1) :
    fibreDeriv c (fibreDeriv c (fun a b => F a b ^ 2) i) j x y = 2 * weight x y := by
  have first (w : ℝ) (hw : w ≠ 0) :
      fibreDeriv c (fun a b => F a b ^ 2) i x w = 2 * weight x w * w := by
    rw [fibreDeriv, axis_one]
    simp only [smul_eq_mul, mul_one]
    have hsign := locally_sign w hw
    by_cases hp : 0 ≤ w
    · have he : (fun t : ℝ => F x (w+t)^2) =ᶠ[𝓝 0] (fun t => (w+t)^2) := by
        filter_upwards [hsign] with t ht
        simp [F, ht.mpr hp]
      rw [he.deriv_eq]
      have h := ((hasDerivAt_const 0 w).add (hasDerivAt_id 0)).pow 2
      have hd := h.deriv
      change deriv (fun t : ℝ => (w+t)^2) 0 = _ at hd
      rw [hd]
      simp [weight, hp, id] <;> ring
    · have he : (fun t : ℝ => F x (w+t)^2) =ᶠ[𝓝 0]
          (fun t => (speed x)^2 * (w+t)^2) := by
        filter_upwards [hsign] with t ht
        rw [F, if_neg (fun h => hp (ht.mp h))]
        ring
      rw [he.deriv_eq]
      have h := (((hasDerivAt_const 0 w).add (hasDerivAt_id 0)).pow 2).const_mul (speed x ^ 2)
      have hd := h.deriv
      change deriv (fun t : ℝ => speed x ^ 2 * (w+t)^2) 0 = _ at hd
      rw [hd]
      simp [weight, hp, id] <;> ring
  rw [fibreDeriv, axis_one]
  simp only [smul_eq_mul, mul_one]
  have hcont : ContinuousAt (fun t : ℝ => y+t) 0 := by fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 0, y+t ≠ 0 := hcont.eventually_ne (by simpa using hy)
  have he : (fun t => fibreDeriv c (fun a b => F a b^2) i x (y+t)) =ᶠ[𝓝 0]
      (fun t => 2 * weight x y * (y+t)) := by
    filter_upwards [hn, locally_sign y hy] with t ht hs
    simp [first _ ht, weight, hs]
  rw [he.deriv_eq]
  have h := ((hasDerivAt_const 0 y).add (hasDerivAt_id 0)).const_mul (2 * weight x y)
  simpa using h.deriv

private theorem fund (x y : ℝ) (hy : y ≠ 0) (i j : Fin 1) :
    fundamental c F x y i j = weight x y := by
  unfold fundamental
  rw [second_fibre x y hy]
  ring

private theorem weight_pos (x y : ℝ) : 0 < weight x y := by
  unfold weight
  split
  · norm_num
  · exact pow_pos (speed_pos x) 2

private theorem positive_scalar (a : ℝ) (ha : 0 < a) :
    PositiveMatrix (fun _ _ : Fin 1 => a) := by
  refine ⟨fun _ _ => rfl, fun z hz => ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hn : z 0 ≠ 0 := by
    intro h
    apply hz
    funext i
    fin_cases i
    exact h
  nlinarith [sq_pos_of_ne_zero hn, mul_pos ha (sq_pos_of_ne_zero hn)]

private theorem scale_sign (y t : ℝ) (ht : 0 < t) : (0 ≤ t • y) ↔ 0 ≤ y := by
  rw [smul_eq_mul, mul_nonneg_iff_of_pos_left ht]

private theorem finsler : Finsler c univ F := by
  refine ⟨smooth_branch (by fun_prop) (by unfold speed; fun_prop), ?_, ?_, ?_⟩
  · intro x _
    constructor
    · simp [F]
    · intro y hy
      by_cases hp : 0 ≤ y
      · simp [F, hp, lt_of_le_of_ne hp (Ne.symm hy)]
      · simpa [F, hp] using mul_pos (speed_pos x) (neg_pos.mpr (lt_of_not_ge hp))
  · intro x _ y t ht
    unfold F
    simp only [scale_sign y t ht]
    split <;> simp only [smul_eq_mul] <;> ring
  · intro x _ y hy
    have he : fundamental c F x y = fun _ _ : Fin 1 => weight x y := by
      funext i j
      exact fund x y hy i j
    exact he.symm ▸ positive_scalar _ (weight_pos _ _)

private theorem almost : AlmostRational c univ F := by
  refine ⟨weight, fun _ _ _ _ => 1, smooth_branch (by fun_prop)
    (by unfold speed; fun_prop), ?_, ?_, ?_⟩
  · intro x _ y hy
    refine ⟨weight_pos _ _, positive_scalar 1 (by norm_num), ?_⟩
    funext i j
    change fundamental c F x y i j = weight x y * 1
    rw [fund x y hy i j, mul_one]
  · intro x _ y _ t ht
    exact ⟨by simp only [weight, scale_sign y t ht], rfl⟩
  · intro x _ i j
    exact ⟨1, 1, fun y _ => by simp⟩

private theorem non_riemannian : ¬ Riemannian c univ F := by
  rintro ⟨A, _, hA⟩
  have h1 := hA 0 (mem_univ _) 1
  have h2 := hA 0 (mem_univ _) (-1)
  norm_num [F, speed, coord, Fin.sum_univ_one] at h1 h2
  linarith

private noncomputable def identityChart : Chart ℝ :=
  ⟨univ, univ, id, id, isOpen_univ, isOpen_univ, fun _ _ => mem_univ _,
    fun _ _ => mem_univ _, fun _ _ => rfl, fun _ _ => rfl,
    contDiff_id.contDiffOn, contDiff_id.contDiffOn⟩

private theorem identity_express : express identityChart F = F := by
  funext x y
  simp [express, identityChart, fderiv_id]

private noncomputable def speedDeriv (r : ℕ) (x : ℝ) :=
  deriv (fun t : ℝ => speed (x+t)^r) 0

private theorem base_power (r : ℕ) (x y : ℝ) (i : Fin 1) :
    baseDeriv c (fun a b => F a b ^ r) i x y =
      if 0 ≤ y then 0 else speedDeriv r x * (-y)^r := by
  rw [baseDeriv, axis_one]
  simp only [smul_eq_mul, mul_one]
  by_cases hb : 0 ≤ y
  · simp [F, hb]
  · simp only [F, if_neg hb, mul_pow, speedDeriv]
    have hd : DifferentiableAt ℝ (fun t : ℝ => speed (x+t)^r) 0 := by
      unfold speed
      fun_prop
    exact deriv_mul_const hd ((-y)^r)

private theorem power_identity (r : ℕ) (hr : r = 1 ∨ r = 2)
    (x y : ℝ) (hy : y ≠ 0) (j : Fin 1) :
    (∑ i, fibreDeriv c (baseDeriv c (fun a b => F a b^r) i) j x y * c y i) =
      (r : ℝ) * baseDeriv c (fun a b => F a b^r) j x y := by
  rw [Fin.sum_univ_one, coord, fibreDeriv, axis_one]
  simp only [smul_eq_mul, mul_one, base_power]
  have hs := locally_sign y hy
  by_cases hp : 0 ≤ y
  · have he :
        (fun t : ℝ => if 0 ≤ y+t then 0 else speedDeriv r x * (-(y+t))^r) =ᶠ[𝓝 0]
          (fun _ => 0) := by
      filter_upwards [hs] with t ht
      simp [ht.mpr hp]
    rw [he.deriv_eq]
    simp [hp]
  · have he :
        (fun t : ℝ => if 0 ≤ y+t then 0 else speedDeriv r x * (-(y+t))^r) =ᶠ[𝓝 0]
          (fun t => speedDeriv r x * (-(y+t))^r) := by
      filter_upwards [hs] with t ht
      exact if_neg (fun h => hp (ht.mp h))
    rw [he.deriv_eq, if_neg hp]
    have h := (((hasDerivAt_const 0 y).add (hasDerivAt_id 0)).neg.pow r).const_mul
      (speedDeriv r x)
    have hd := h.deriv
    change deriv (fun t : ℝ => speedDeriv r x * (-(y+t))^r) 0 = _ at hd
    rw [hd]
    rcases hr with rfl | rfl <;> norm_num <;> ring

private theorem flat (r : ℕ) (hr : r = 1 ∨ r = 2) :
    CoordinateFlat c univ F r := by
  intro x _
  refine ⟨identityChart, mem_univ _, subset_univ _, ?_⟩
  intro a _ b hb j
  rw [identity_express]
  exact power_identity r hr a b hb j

private theorem scale (N : ℝ → ℝ)
    (hN : ∀ (y t : ℝ), 0 < t → N (t • y) = t*N y)
    (t : ℝ) (ht : 0 < t) :
    N t = t*N 1 ∧ N (-t) = t*N (-1) := by
  constructor
  · simpa [smul_eq_mul] using hN 1 t ht
  · simpa [smul_eq_mul] using hN (-1) t ht

private theorem not_minkowski : ¬ LocallyMinkowskian univ F := by
  intro hm
  obtain ⟨φ, hφ, _, N, hN0, hN, he⟩ := hm 1 (mem_univ _)
  have signs (x : ℝ) (hx : x ∈ φ.source) : ∃ t : ℝ, 0 < t ∧
      ((t*N 1 = 1 ∧ t*N (-1) = speed x) ∨
       (t*N (-1) = 1 ∧ t*N 1 = speed x)) := by
    let d := fderiv ℝ φ.forward x 1
    have hpos : N d = 1 := by
      simpa [F, d] using (he x hx 1).symm
    have hneg : N (-d) = speed x := by
      have h := (he x hx (-1)).symm
      norm_num [F] at h
      simpa [d] using h
    have hd : d ≠ 0 := by
      intro hd
      rw [hd, hN0] at hpos
      norm_num at hpos
    rcases lt_or_gt_of_ne hd with h | h
    · obtain ⟨h1,h2⟩ := scale N hN (-d) (neg_pos.mpr h)
      exact ⟨-d, neg_pos.mpr h, Or.inr
        ⟨by rw [← h2, neg_neg]; exact hpos, h1.symm.trans hneg⟩⟩
    · obtain ⟨h1,h2⟩ := scale N hN d h
      exact ⟨d, h, Or.inl ⟨h1.symm.trans hpos, h2.symm.trans hneg⟩⟩
  have same (x : ℝ) (hx : x ∈ φ.source) : speed x = speed 1 := by
    obtain ⟨s, _, hs | hs⟩ := signs 1 hφ
    all_goals obtain ⟨t, _, ht | ht⟩ := signs x hx
    · have hn : N 1 ≠ 0 := by
        intro h
        simp [h] at hs
      have teq : t = s := mul_right_cancel₀ hn (ht.1.trans hs.1.symm)
      exact ht.2.symm.trans (teq ▸ hs.2)
    · exfalso
      have hmul : speed x * speed 1 = 1 := by
        calc
          _ = (t * N 1) * (s * N (-1)) := by rw [ht.2, hs.2]
          _ = (t * N (-1)) * (s * N 1) := by ring
          _ = 1 := by rw [ht.1, hs.1, mul_one]
      norm_num [speed] at hmul
      nlinarith [sq_nonneg x]
    · exfalso
      have hmul : speed x * speed 1 = 1 := by
        calc
          _ = (t * N (-1)) * (s * N 1) := by rw [ht.2, hs.2]
          _ = (t * N 1) * (s * N (-1)) := by ring
          _ = 1 := by rw [ht.1, hs.1, mul_one]
      norm_num [speed] at hmul
      nlinarith [sq_nonneg x]
    · have hn : N (-1) ≠ 0 := by
        intro h
        simp [h] at hs
      have teq : t = s := mul_right_cancel₀ hn (ht.1.trans hs.1.symm)
      exact ht.2.symm.trans (teq ▸ hs.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.sourceOpen 1 hφ
  have hx : (1 + ε/2 : ℝ) ∈ φ.source := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, show (1+ε/2:ℝ)-1 = ε/2 by ring,
      abs_of_pos (by linarith)]
    linarith
  have hconst := same (1+ε/2) hx
  unfold speed at hconst
  nlinarith [sq_pos_of_ne_zero (show ε ≠ 0 by linarith)]

theorem refute : ¬ (type_of% @OMA.S_arxiv_2606_15699.main) := by
  intro h
  exact not_minkowski (h ℝ 1 (by decide) c univ isOpen_univ F finsler almost
    non_riemannian (flat 2 (Or.inr rfl)) (flat 1 (Or.inl rfl)))

end AlmostRationalLine

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2606_15699.main) := AlmostRationalLine.refute
