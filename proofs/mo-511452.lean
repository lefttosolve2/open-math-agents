import OMAStatements.S_mo_511452
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

noncomputable section

namespace OMA.P_mo_511452

open OMA.S_mo_511452

section Intrinsic

variable {X : Type*} [PseudoEMetricSpace X]

private theorem intrinsic_le_curveLength {T : Set X} {x y : X} (p : Path x y)
    (hp : range p ⊆ T) : intrinsic T x y ≤ curveLength p := by
  unfold intrinsic
  exact iInf_le (fun q : {q : Path x y // range q ⊆ T} => curveLength q.1) ⟨p, hp⟩

private theorem edist_le_intrinsic (T : Set X) (x y : X) : edist x y ≤ intrinsic T x y := by
  refine le_iInf fun p => ?_
  simpa only [curveLength, Path.extend_zero, Path.extend_one] using
    (eVariationOn.edist_le p.1.extend
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num))

private theorem intrinsic_self {T : Set X} {x : X} (hx : x ∈ T) : intrinsic T x x = 0 := by
  apply le_antisymm _ zero_le
  refine (intrinsic_le_curveLength (Path.refl x) (by simpa using hx)).trans ?_
  rw [nonpos_iff_eq_zero, curveLength, eVariationOn.eq_zero_iff]
  intro a ha b hb
  simp

private theorem curveLength_trans_le {x y z : X} (p : Path x y) (q : Path y z) :
    curveLength (p.trans q) ≤ curveLength p + curveLength q := by
  unfold curveLength
  have hsplit := eVariationOn.Icc_add_Icc (p.trans q).extend
    (s := (univ : Set ℝ)) (a := 0) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (mem_univ _)
  simp only [univ_inter] at hsplit
  rw [← hsplit]
  apply add_le_add
  · rw [eVariationOn.congr (g := p.extend ∘ fun t => 2 * t)
      (fun t ht => Path.extend_trans_of_le_half p q ht.2)]
    apply eVariationOn.comp_le_of_monotoneOn
    · intro a ha b hb hab
      change 2 * a ≤ 2 * b
      linarith
    · intro t ht
      change 0 ≤ 2 * t ∧ 2 * t ≤ 1
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [eVariationOn.congr (g := q.extend ∘ fun t => 2 * t - 1)
      (fun t ht => Path.extend_trans_of_half_le p q ht.1)]
    apply eVariationOn.comp_le_of_monotoneOn
    · intro a ha b hb hab
      change 2 * a - 1 ≤ 2 * b - 1
      linarith
    · intro t ht
      change 0 ≤ 2 * t - 1 ∧ 2 * t - 1 ≤ 1
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem intrinsic_triangle (T : Set X) (x y z : X) :
    intrinsic T x z ≤ intrinsic T x y + intrinsic T y z := by
  apply ENNReal.le_iInf_add_iInf
  intro p q
  refine (intrinsic_le_curveLength (p.1.trans q.1) ?_).trans
    (curveLength_trans_le p.1 q.1)
  rw [Path.trans_range]
  exact union_subset p.2 q.2

private theorem curveLength_map_isometry {x y : X} (p : Path x y) {f : X → X}
    (hf : Isometry f) : curveLength (p.map hf.continuous) = curveLength p := by
  unfold curveLength
  rw [eVariationOn.congr (g := f ∘ p.extend) (fun t ht => by
    rw [Path.extend_apply _ ht, Function.comp_apply, Path.extend_apply _ ht]
    rfl)]
  unfold eVariationOn
  simp only [Function.comp_apply, hf.edist_eq]

end Intrinsic

section Translation

variable {E : Type*} [NormedAddCommGroup E]

private theorem intrinsic_translate_le {T : Set E} (x y a : E)
    (ha : ∀ t ∈ T, t + a ∈ T) : intrinsic T (x + a) (y + a) ≤ intrinsic T x y := by
  refine le_iInf fun p => ?_
  have hIso : Isometry (fun t : E => t + a) := Isometry.of_dist_eq fun s t => by
    simp only [dist_eq_norm]
    congr 1
    abel
  rw [← curveLength_map_isometry p.1 hIso]
  apply intrinsic_le_curveLength
  rintro t ⟨u, rfl⟩
  exact ha (p.1 u) (p.2 (mem_range_self u))

private theorem intrinsic_add_le {T : Set E} (a b : E) (ha : ∀ t ∈ T, t + a ∈ T) :
    intrinsic T 0 (a + b) ≤ intrinsic T 0 a + intrinsic T 0 b := by
  refine (intrinsic_triangle T 0 a (a + b)).trans (add_le_add le_rfl ?_)
  simpa only [zero_add, add_comm b a] using intrinsic_translate_le 0 b a ha

end Translation

private theorem gaps_add_int {α x : ℝ} (j : ℤ) (hx : x ∈ gaps α) :
    x + (j : ℝ) ∈ gaps α := by
  rcases hx with ⟨m, k, p, hp, hl, hr⟩
  refine ⟨m + j, k, p, hp, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem zero_mem_gaps {α : ℝ} (hα : 0 < α) : (0 : ℝ) ∈ gaps α := by
  refine ⟨0, 0, (-1 / 2, 1 / 2), rfl, ?_, ?_⟩ <;> norm_num <;> linarith

private theorem lattice_mem_tubes {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα : 0 < α)
    (z : Fin n → ℤ) : lattice z ∈ tubes n α := by
  have hn₀ : 0 < n := by omega
  refine ⟨⟨0, hn₀⟩, ?_⟩
  simpa only [lattice, PiLp.toLp_apply, zero_add] using
    gaps_add_int (z ⟨0, hn₀⟩) (zero_mem_gaps hα)

private theorem tubes_add_lattice {n : ℕ} {α : ℝ} (z : Fin n → ℤ)
    (x : E n) (hx : x ∈ tubes n α) : x + lattice z ∈ tubes n α := by
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, by
    simpa only [PiLp.add_apply, lattice, PiLp.toLp_apply] using gaps_add_int (z i) hi⟩

private theorem lattice_add {n : ℕ} (z w : Fin n → ℤ) :
    lattice (z + w) = lattice z + lattice w := by
  ext i
  simp [lattice, PiLp.toLp_apply, PiLp.add_apply]

private theorem lattice_zero (n : ℕ) : lattice (0 : Fin n → ℤ) = 0 := by
  ext i
  simp [lattice]

private theorem profile_lattice_subadditive {n : ℕ} {α : ℝ} {u : E n → ℝ}
    (hn : 2 ≤ n) (hα : 0 < α)
    (hu : ∀ x ∈ tubes n α,
      0 ≤ u x ∧ intrinsic (tubes n α) 0 x = ENNReal.ofReal (u x))
    (z w : Fin n → ℤ) : u (lattice (z + w)) ≤ u (lattice z) + u (lattice w) := by
  have hz := hu (lattice z) (lattice_mem_tubes hn hα z)
  have hw := hu (lattice w) (lattice_mem_tubes hn hα w)
  have hzw := hu (lattice (z + w)) (lattice_mem_tubes hn hα (z + w))
  have h := intrinsic_add_le (lattice z) (lattice w) (tubes_add_lattice (α := α) z)
  rw [← lattice_add, hzw.2, hz.2, hw.2, ← ENNReal.ofReal_add hz.1 hw.1] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hz.1 hw.1)).mp h

private theorem dense_gaps {α : ℝ} (hα : 0 < α) : Dense (gaps α) := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : x ∈ gaps α
  · exact ⟨x, by simpa only [Metric.mem_ball, dist_self] using hε, hx⟩
  let j := ⌊x + 1 / 2⌋
  have hjlo : (j : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have hjhi : x + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hs (k : ℕ) : ∃ p ∈ stages α k, p.1 ≤ x - (j : ℝ) ∧ x - (j : ℝ) ≤ p.2 ∧
      p.2 - p.1 ≤ (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero =>
      refine ⟨(-1 / 2, 1 / 2), rfl, ?_, ?_, by norm_num⟩
      · dsimp
        linarith
      · dsimp
        linarith
    | succ k ih =>
      obtain ⟨p, hp, hpl, hpr, hpw⟩ := ih
      have hgap : 0 < α ^ (k + 1) := pow_pos hα _
      by_cases hl : x - (j : ℝ) ≤ (p.1 + p.2 - α ^ (k + 1)) / 2
      · refine ⟨(p.1, (p.1 + p.2 - α ^ (k + 1)) / 2),
          ⟨p, hp, Or.inl rfl⟩, hpl, hl, ?_⟩
        dsimp
        rw [pow_succ (1 / 2 : ℝ) k]
        linarith
      · have hr : (p.1 + p.2 + α ^ (k + 1)) / 2 ≤ x - (j : ℝ) := by
          apply le_of_not_gt
          intro h
          exact hx ⟨j, k, p, hp, lt_of_not_ge hl, h⟩
        refine ⟨((p.1 + p.2 + α ^ (k + 1)) / 2, p.2),
          ⟨p, hp, Or.inr rfl⟩, hr, hpr, ?_⟩
        dsimp
        rw [pow_succ (1 / 2 : ℝ) k]
        linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨p, hp, hpl, hpr, hpw⟩ := hs k
  let y := (p.1 + p.2) / 2 + (j : ℝ)
  refine ⟨y, ?_, ⟨j, k, p, hp, ?_, ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [y]
    constructor <;> linarith
  · dsimp [y]
    linarith [pow_pos hα (k + 1)]
  · dsimp [y]
    linarith [pow_pos hα (k + 1)]

private theorem dense_tubes {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα : 0 < α) : Dense (tubes n α) := by
  rw [Metric.dense_iff]
  intro x r hr
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨y, hyr, hy⟩ := Metric.dense_iff.mp (dense_gaps hα) (x i) r hr
  let d : E n := EuclideanSpace.single i (y - x i)
  refine ⟨x + d, ?_, ⟨i, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, show (x + d) - x = d by abel]
    simpa only [d, PiLp.norm_single, Real.norm_eq_abs, Metric.mem_ball, Real.dist_eq] using hyr
  · simpa [d, PiLp.add_apply, PiLp.single_eq_same] using hy

private theorem lattice_near {n : ℕ} (x : E n) :
    ∃ z : Fin n → ℤ, dist x (lattice z) ≤ Real.sqrt n := by
  let z : Fin n → ℤ := fun i => ⌊x i⌋
  refine ⟨z, ?_⟩
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : dist (x i) ((lattice z) i) ≤ 1 := by
        change dist (x i) ((z i : ℤ) : ℝ) ≤ 1
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one (x i)]
      nlinarith [dist_nonneg (x := x i) (y := (lattice z) i)]
    _ = (n : ℝ) := by simp

private theorem body_subset_ball {n : ℕ} {u : E n → ℝ} (hlo : ∀ x, ‖x‖ ≤ u x) :
    effectiveBody u ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  rintro x ⟨z, a, ha, hu, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (hlo _) ha).trans hu

section Shape

variable {n : ℕ} {u : E n → ℝ} {L : ℝ≥0}

private theorem isCompact_effectiveBody (h_lower : ∀ x, ‖x‖ ≤ u x) :
    IsCompact (effectiveBody u) :=
  (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure
    (body_subset_ball h_lower)

private theorem lattice_nat_smul (k : ℕ) (z : Fin n → ℤ) :
    lattice (k • z) = (k : ℝ) • lattice z := by
  induction k with
  | zero =>
    simp [lattice]
    rfl
  | succ k ih =>
    rw [succ_nsmul, lattice_add, ih, Nat.cast_succ, add_smul, one_smul]

private theorem repeated_upper (h_zero : u 0 = 0)
    (h_subadd : ∀ z w, u (lattice (z + w)) ≤ u (lattice z) + u (lattice w))
    (k : ℕ) (z : Fin n → ℤ) :
    u ((k : ℝ) • lattice z) ≤ (k : ℝ) * u (lattice z) := by
  induction k with
  | zero => simp [h_zero]
  | succ k ih =>
    rw [← lattice_nat_smul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    refine (h_subadd (k • z) z).trans ?_
    rw [lattice_nat_smul]
    exact add_le_add ih le_rfl

private theorem eventually_speedPoint (h_lip : LipschitzWith L u)
    (h_lower : ∀ x, ‖x‖ ≤ u x) (h_zero : u 0 = 0)
    (h_subadd : ∀ z w, u (lattice (z + w)) ≤ u (lattice z) + u (lattice w))
    {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) {y : E n} (hy : y ∈ speedPoints u) :
    ∀ᶠ t : ℝ in atTop, u (t • (r • y)) ≤ t * (r + d) := by
  obtain ⟨z, a, ha, hau, rfl⟩ := hy
  filter_upwards [eventually_ge_atTop (max 0 (((L : ℝ) * ‖lattice z‖) / d))] with t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have htr : 0 ≤ t * r := mul_nonneg ht0 hr
  let m : ℕ := ⌊t * r * a⌋₊
  have hmle : (m : ℝ) ≤ t * r * a := Nat.floor_le (mul_nonneg htr ha)
  have hmlt : t * r * a < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdist : dist (t • (r • (a • lattice z))) ((m : ℝ) • lattice z) ≤ ‖lattice z‖ := by
    rw [dist_eq_norm, smul_smul, smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hmle)]
    simpa using mul_le_mul_of_nonneg_right (show t * r * a - (m : ℝ) ≤ 1 by linarith)
      (norm_nonneg (lattice z))
  have hcost : (m : ℝ) * u (lattice z) ≤ t * r := by
    calc
      (m : ℝ) * u (lattice z) ≤ (t * r * a) * u (lattice z) :=
        mul_le_mul_of_nonneg_right hmle ((norm_nonneg _).trans (h_lower _))
      _ = t * r * (a * u (lattice z)) := by ring
      _ ≤ t * r := by simpa using mul_le_mul_of_nonneg_left hau htr
  have herr : (L : ℝ) * ‖lattice z‖ ≤ t * d :=
    (div_le_iff₀ hd).mp ((le_max_right _ _).trans ht)
  calc
    u (t • (r • (a • lattice z))) ≤ u ((m : ℝ) • lattice z) + (L : ℝ) * ‖lattice z‖ :=
      (h_lip.le_add_mul _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist L.coe_nonneg))
    _ ≤ t * r + t * d :=
      add_le_add ((repeated_upper h_zero h_subadd m z).trans hcost) herr
    _ = t * (r + d) := by ring

private theorem eventually_smul_effectiveBody_subset_normalized (h_lip : LipschitzWith L u)
    (h_lower : ∀ x, ‖x‖ ≤ u x) (h_zero : u 0 = 0)
    (h_subadd : ∀ z w, u (lattice (z + w)) ≤ u (lattice z) + u (lattice w))
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ t : ℝ in atTop, r • effectiveBody u ⊆ normalized u t := by
  classical
  let d := (1 - r) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let ε := d / ((L : ℝ) + 1)
  have hdenom : 0 < (L : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hd hdenom
  let U (y : speedPoints u) := Metric.ball (y : E n) ε
  have hcover : effectiveBody u ⊆ ⋃ y, U y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩
  obtain ⟨F, hF⟩ := (isCompact_effectiveBody h_lower).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcover
  have hcenters : ∀ᶠ t : ℝ in atTop, ∀ y ∈ F, u (t • (r • (y : E n))) ≤ t * (r + d) := by
    apply (F.eventually_all).2
    intro y _
    exact eventually_speedPoint h_lip h_lower h_zero h_subadd hr.le hd y.property
  filter_upwards [eventually_ge_atTop (0 : ℝ), hcenters] with t ht htcenters
  rw [smul_set_subset_iff]
  intro x hx
  obtain ⟨y, hxy⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨hy, hxy⟩ := mem_iUnion.mp hxy
  have hxy' : dist x (y : E n) ≤ ε := (Metric.mem_ball.mp hxy).le
  have hdist : dist (t • (r • x)) (t • (r • (y : E n))) ≤ t * ε := by
    have htr : 0 ≤ t * r := mul_nonneg ht hr.le
    rw [smul_smul, smul_smul, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg htr]
    calc
      t * r * dist x (y : E n) ≤ t * r * ε := mul_le_mul_of_nonneg_left hxy' htr
      _ = (t * ε) * r := by ring
      _ ≤ t * ε := by simpa using mul_le_mul_of_nonneg_left hr1.le (mul_nonneg ht hε.le)
  have hLε : (L : ℝ) * ε ≤ d := by
    calc
      (L : ℝ) * ε ≤ ((L : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
      _ = d := by dsimp [ε]; rw [mul_comm, div_mul_cancel₀ _ hdenom.ne']
  change u (t • (r • x)) ≤ t
  calc
    u (t • (r • x)) ≤ u (t • (r • (y : E n))) + (L : ℝ) * (t * ε) :=
      (h_lip.le_add_mul _ _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist L.coe_nonneg))
    _ ≤ t * (r + d) + t * d := by
      apply add_le_add (htcenters y hy)
      rw [← mul_assoc, mul_comm (L : ℝ) t, mul_assoc]
      exact mul_le_mul_of_nonneg_left hLε ht
    _ = t := by dsimp [d]; ring

end Shape

private theorem normalized_outer {n : ℕ} {u : E n → ℝ} {L : ℝ≥0}
    (hlip : LipschitzWith L u) (hlo : ∀ x, ‖x‖ ≤ u x) {t : ℝ} (ht : 0 < t) :
    normalized u t ⊆ cthickening ((Real.sqrt n + (L : ℝ) * Real.sqrt n) / t) (effectiveBody u) := by
  let R : ℝ := Real.sqrt n
  let B : ℝ := (L : ℝ) * R
  have hB : 0 ≤ B := by dsimp [B, R]; positivity
  intro x hx
  change u (t • x) ≤ t at hx
  obtain ⟨z, hz⟩ := lattice_near (t • x)
  have hcost : u (lattice z) ≤ t + B := by
    have hl := hlip.dist_le_mul (lattice z) (t • x)
    rw [dist_comm (lattice z) (t • x), Real.dist_eq] at hl
    have hm := mul_le_mul_of_nonneg_left hz L.coe_nonneg
    linarith [le_abs_self (u (lattice z) - u (t • x))]
  have htB : 0 < t + B := by positivity
  let y : E n := (t + B)⁻¹ • lattice z
  have hy : y ∈ effectiveBody u := by
    apply subset_closure
    refine ⟨z, (t + B)⁻¹, (inv_pos.mpr htB).le, ?_, rfl⟩
    rw [inv_mul_le_iff₀ htB, mul_one]
    exact hcost
  have hz' : (t + B) • y = lattice z := by
    rw [show y = (t + B)⁻¹ • lattice z from rfl, smul_smul,
      mul_inv_cancel₀ htB.ne', one_smul]
  have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp (body_subset_ball hlo hy)
  apply mem_cthickening_of_dist_le x y _ _ hy
  change dist x y ≤ (R + B) / t
  rw [le_div_iff₀ ht, mul_comm, dist_eq_norm, ← Real.norm_of_nonneg ht.le, ← norm_smul]
  have hv : t • (x - y) = (t • x - lattice z) + B • y := by
    rw [← hz', add_smul, smul_sub]
    abel
  rw [hv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [← dist_eq_norm]
  · rw [norm_smul, Real.norm_of_nonneg hB]
    simpa using mul_le_mul_of_nonneg_left hy' hB

private theorem volume_limit {n : ℕ} {u : E n → ℝ} {L : ℝ≥0}
    (hlip : LipschitzWith L u) (hlo : ∀ x, ‖x‖ ≤ u x)
    (hinner : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ t : ℝ in atTop,
      r • effectiveBody u ⊆ normalized u t) :
    Tendsto (fun t : ℝ => volume (normalized u t)) atTop (𝓝 (volume (effectiveBody u))) := by
  let K := effectiveBody u
  have hK : IsCompact K := isCompact_effectiveBody hlo
  have hscale : Tendsto (fun r : ℝ => volume (r • K)) (𝓝 1) (𝓝 (volume K)) := by
    have h : Continuous (fun r : ℝ => ENNReal.ofReal |r ^ Module.finrank ℝ (E n)|) := by
      exact ENNReal.continuous_ofReal.comp ((continuous_id.pow _).abs)
    simpa only [Measure.addHaar_smul, one_pow, abs_one, ENNReal.ofReal_one, one_mul] using
      (ENNReal.Tendsto.mul_const (h.tendsto 1) (b := volume K)
        (Or.inr hK.measure_lt_top.ne))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have hFilt : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), a < volume (r • K) :=
      (Filter.Tendsto.eventually_const_lt ha hscale).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    have hlt : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
    obtain ⟨r, har, hr, hr'⟩ := (hev.and (hpos.and hlt)).exists
    filter_upwards [hinner r hr hr'] with t ht
    exact har.trans_le (measure_mono ht)
  · intro a ha
    let C : ℝ := Real.sqrt n + (L : ℝ) * Real.sqrt n
    have hT : Tendsto (fun t : ℝ => volume (cthickening (C / t) K)) atTop (𝓝 (volume K)) :=
      (tendsto_measure_cthickening_of_isCompact hK).comp (tendsto_id.const_div_atTop C)
    filter_upwards [Filter.Tendsto.eventually_lt_const ha hT,
      eventually_gt_atTop (0 : ℝ)] with t ht ht'
    exact (measure_mono (normalized_outer hlip hlo ht')).trans_lt ht

private theorem tendsto_ratio {n : ℕ} {u : E n → ℝ}
    (hlo : ∀ x, ‖x‖ ≤ u x)
    (hV : Tendsto (fun t : ℝ => volume (normalized u t)) atTop (𝓝 (volume (effectiveBody u)))) :
    Tendsto (fun t : ℝ => (volume {x : E n | u x ≤ t}).toReal /
      (volume (closedBall (0 : E n) t)).toReal) atTop
      (𝓝 ((volume (effectiveBody u)).toReal / (volume (closedBall (0 : E n) 1)).toReal)) := by
  let B := closedBall (0 : E n) 1
  have hfinite : volume (effectiveBody u) ≠ ∞ :=
    ((measure_mono (body_subset_ball hlo)).trans_lt (measure_closedBall_lt_top (μ := volume))).ne
  have hVreal := (ENNReal.tendsto_toReal hfinite).comp hV
  refine (hVreal.div_const (volume B).toReal).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hS : t • normalized u t = {x : E n | u x ≤ t} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨t⁻¹ • x, ?_, ?_⟩
      swap
      · change t • (t⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      simpa [normalized, smul_smul, mul_inv_cancel₀ ht.ne'] using hx
  change (volume (normalized u t)).toReal / (volume B).toReal = _
  rw [← hS, ← smul_unitClosedBall_of_nonneg (E := E n) ht.le]
  rw [Measure.addHaar_smul_of_nonneg _ ht.le, Measure.addHaar_smul_of_nonneg _ ht.le,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  exact (mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')).symm

end OMA.P_mo_511452

open OMA.S_mo_511452 OMA.P_mo_511452

theorem OMA.solution : type_of% @OMA.S_mo_511452.main := by
  intro n α L u hn hα _ hlip hvalue
  have hdense := dense_tubes hn hα
  have hat : ∀ z : Fin n → ℤ, lattice z ∈ tubes n α := lattice_mem_tubes hn hα
  have ht0 : (0 : E n) ∈ tubes n α := by
    rw [← lattice_zero n]
    exact hat 0
  have hzero : u 0 = 0 := by
    rw [← ENNReal.toReal_ofReal (hvalue 0 ht0).1, ← (hvalue 0 ht0).2, intrinsic_self ht0]
    rfl
  have hlo : ∀ x, ‖x‖ ≤ u x := by
    apply hdense.induction (P := fun x => ‖x‖ ≤ u x) _ (isClosed_le continuous_norm hlip.continuous)
    intro x hx
    have h := edist_le_intrinsic (tubes n α) 0 x
    rw [edist_dist, dist_zero_left, (hvalue x hx).2] at h
    exact (ENNReal.ofReal_le_ofReal_iff (hvalue x hx).1).mp h
  have hbody :
      effectiveBody (fun z : E n => (intrinsic (tubes n α) 0 z).toReal) = effectiveBody u := by
    unfold effectiveBody
    congr 1
    ext x
    have hcost (z : Fin n → ℤ) : (intrinsic (tubes n α) 0 (lattice z)).toReal = u (lattice z) := by
      rw [(hvalue _ (hat z)).2, ENNReal.toReal_ofReal (hvalue _ (hat z)).1]
    simp only [speedPoints, Set.mem_ofPred_eq, hcost]
  rw [hbody]
  apply tendsto_ratio hlo
  apply volume_limit hlip hlo
  intro r hr hr1
  exact eventually_smul_effectiveBody_subset_normalized hlip hlo hzero
    (profile_lattice_subadditive hn hα hvalue) hr hr1
