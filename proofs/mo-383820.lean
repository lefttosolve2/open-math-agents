import OMAStatements.S_mo_383820

-- Credit: @faddat

namespace OMA.P383820

open Set Topology

open Classical in
/-- A function with graph dense in the square: `W (s √2 + q) = s` for rationals `s, q`, `|s| ≤ 1`. -/
noncomputable def W (y : ℝ) : ℝ :=
  if h : ∃ s : ℚ, |(s : ℝ)| ≤ 1 ∧ ∃ q : ℚ, y = s * √2 + q then ((Classical.choose h : ℚ) : ℝ) else 0

theorem W_abs (y : ℝ) : |W y| ≤ 1 := by
  unfold W
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · simp

theorem W_eq (s q : ℚ) (hs : |(s : ℝ)| ≤ 1) : W (s * √2 + q) = s := by
  have h : ∃ s' : ℚ, |(s' : ℝ)| ≤ 1 ∧ ∃ q' : ℚ, (s : ℝ) * √2 + q = s' * √2 + q' := ⟨s, hs, q, rfl⟩
  unfold W
  rw [dif_pos h]
  obtain ⟨_, q', hq'⟩ := Classical.choose_spec h
  by_contra hne
  have hne' : (s - Classical.choose h : ℚ) ≠ 0 := by
    intro h0
    apply hne
    have : s = Classical.choose h := by linarith [sub_eq_zero.mp h0]
    rw [← this]
  have hirr : Irrational (((s - Classical.choose h : ℚ) : ℝ) * √2) := irrational_sqrt_two.ratCast_mul hne'
  apply hirr.ne_rat (q' - q)
  push_cast
  linarith

noncomputable def tau (u : Fin 3 → ℝ) : ℝ :=
  if 0 < u 0 then 1 else if u 0 < 0 then -1 else W (u 1)

theorem tau_abs (u : Fin 3 → ℝ) : |tau u| ≤ 1 := by
  unfold tau
  split_ifs
  · simp
  · simp
  · exact W_abs _

def A : Set (Fin 3 → ℝ) :=
  {p | ∃ u : Fin 3 → ℝ, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ p = ![u 0 + tau u, u 1, u 2]}

theorem dense_graph (y0 s0 ε : ℝ) (hy : |y0| ≤ 1) (hs : |s0| ≤ 1) (hε : 0 < ε) :
    ∃ y, |y| ≤ 1 ∧ |y - y0| < ε ∧ |W y - s0| < ε := by
  rw [abs_le] at hy hs
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show max (s0 - ε) (-1) < min (s0 + ε) 1 by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by norm_num⟩)
  rw [max_lt_iff] at hs1
  rw [lt_min_iff] at hs2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show max (y0 - ε) (-1) - s * √2 < min (y0 + ε) 1 - s * √2 by
      have : max (y0 - ε) (-1) < min (y0 + ε) 1 := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        refine ⟨⟨by linarith, by linarith⟩, by linarith, by norm_num⟩
      linarith)
  have hq1' : max (y0 - ε) (-1) < s * √2 + q := by linarith
  have hq2' : s * √2 + q < min (y0 + ε) 1 := by linarith
  rw [max_lt_iff] at hq1'
  rw [lt_min_iff] at hq2'
  have hsabs : |(s : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hs1.2], by linarith [hs2.2]⟩
  refine ⟨s * √2 + q, abs_le.mpr ⟨by linarith [hq1'.2], by linarith [hq2'.2]⟩, ?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hq1'.1, hq2'.1]
  · rw [W_eq s q hsabs, abs_lt]
    constructor <;> linarith [hs1.1, hs2.1]

theorem ruling_mem_closure (y0 s0 σ : ℝ) (hy : |y0| ≤ 1) (hs : |s0| ≤ 1) (hσ : σ = 1 ∨ σ = -1) :
    ![s0, y0, σ * √(1 - y0 ^ 2)] ∈ closure A := by
  let G : ℝ × ℝ → (Fin 3 → ℝ) := fun z => ![z.2, z.1, σ * √(1 - z.1 ^ 2)]
  have hG : Continuous G := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [G] <;> fun_prop
  let Gr : Set (ℝ × ℝ) := {z | |z.1| ≤ 1 ∧ z.2 = W z.1}
  have h1 : (y0, s0) ∈ closure Gr := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy1, hy2, hy3⟩ := dense_graph y0 s0 ε hy hs hε
    refine ⟨(y, W y), ⟨hy1, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_comm y0, abs_sub_comm s0]
    exact ⟨hy2, hy3⟩
  have h2 : G '' Gr ⊆ A := by
    rintro _ ⟨⟨y, s⟩, ⟨hy1, hs1⟩, rfl⟩
    simp only at hy1 hs1
    refine ⟨![0, y, σ * √(1 - y ^ 2)], ?_, ?_⟩
    · have h0 : 0 ≤ 1 - y ^ 2 := by nlinarith [abs_le.mp hy1]
      have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [mul_pow, Real.sq_sqrt h0, hσ2]
      ring
    · have ht : tau ![0, y, σ * √(1 - y ^ 2)] = W y := by simp [tau]
      rw [ht, hs1]
      simp [G]
  have h3 : G (y0, s0) ∈ closure (G '' Gr) :=
    image_closure_subset_closure_image hG (mem_image_of_mem G h1)
  exact closure_mono h2 h3

end OMA.P383820

namespace OMA.P383820

open Set Topology

theorem phi_apply (φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : Fin 3 → ℝ) :
    φ p = φ ![1, 0, 0] * p 0 + φ ![0, 1, 0] * p 1 + φ ![0, 0, 1] * p 2 := by
  have hp : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hp]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem cs (v0 v1 v2 u0 u1 u2 N : ℝ) (hN : 0 ≤ N) (hv : N ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2)
    (hu : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ 1) : v0 * u0 + v1 * u1 + v2 * u2 ≤ N := by
  have h1 : (v0 * u0 + v1 * u1 + v2 * u2) ^ 2 ≤
      (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by
    nlinarith [sq_nonneg (v0 * u1 - v1 * u0), sq_nonneg (v0 * u2 - v2 * u0),
      sq_nonneg (v1 * u2 - v2 * u1)]
  have h2 : (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ≤ N ^ 2 := by
    rw [← hv]
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg N)]
  exact (abs_le_of_sq_le_sq' (h1.trans h2) hN).2

theorem cs_eq (v0 v1 v2 u0 u1 u2 N : ℝ) (hN : 0 < N) (hv : N ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2)
    (hu : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ 1) (h : N ≤ v0 * u0 + v1 * u1 + v2 * u2) :
    N * u0 = v0 ∧ N * u1 = v1 ∧ N * u2 = v2 := by
  have h1 := mul_le_mul_of_nonneg_left hu (sq_nonneg N)
  have h2 := mul_le_mul_of_nonneg_left h hN.le
  have h3 : (v0 - N * u0) ^ 2 + (v1 - N * u1) ^ 2 + (v2 - N * u2) ^ 2 ≤ 0 := by nlinarith
  have e0 : v0 - N * u0 = 0 := by
    nlinarith [sq_nonneg (v0 - N * u0), sq_nonneg (v1 - N * u1), sq_nonneg (v2 - N * u2)]
  have e1 : v1 - N * u1 = 0 := by
    nlinarith [sq_nonneg (v0 - N * u0), sq_nonneg (v1 - N * u1), sq_nonneg (v2 - N * u2)]
  have e2 : v2 - N * u2 = 0 := by
    nlinarith [sq_nonneg (v0 - N * u0), sq_nonneg (v1 - N * u1), sq_nonneg (v2 - N * u2)]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem tau_le (v0 : ℝ) (u : Fin 3 → ℝ) : v0 * tau u ≤ |v0| :=
  calc v0 * tau u ≤ |v0 * tau u| := le_abs_self _
    _ = |v0| * |tau u| := abs_mul _ _
    _ ≤ |v0| * 1 := mul_le_mul_of_nonneg_left (tau_abs u) (abs_nonneg _)
    _ = |v0| := mul_one _

theorem bound (v0 v1 v2 N : ℝ) (hN : 0 ≤ N) (hv : N ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2)
    (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    v0 * (u 0 + tau u) + v1 * u 1 + v2 * u 2 ≤ N + |v0| := by
  have h1 := cs v0 v1 v2 (u 0) (u 1) (u 2) N hN hv hu.le
  have h2 := tau_le v0 u
  linarith

theorem tau_star (v0 N : ℝ) (u : Fin 3 → ℝ) (hN : 0 < N) (h0 : N * u 0 = v0) :
    v0 * tau u = |v0| := by
  have hu0 : u 0 = v0 / N := by
    field_simp
    linarith
  unfold tau
  rcases lt_trichotomy v0 0 with h | h | h
  · have hneg : u 0 < 0 := by
      rw [hu0]
      exact div_neg_of_neg_of_pos h hN
    rw [if_neg (not_lt.mpr hneg.le), if_pos hneg, abs_of_neg h]
    ring
  · rw [h]
    simp
  · have hpos : 0 < u 0 := by
      rw [hu0]
      exact div_pos h hN
    rw [if_pos hpos, abs_of_pos h]
    ring

theorem star (v0 v1 v2 N : ℝ) (hN : 0 < N) (hv : N ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2) :
    ![v0 / N + tau ![v0 / N, v1 / N, v2 / N], v1 / N, v2 / N] ∈ A ∧
    v0 * (v0 / N + tau ![v0 / N, v1 / N, v2 / N]) + v1 * (v1 / N) + v2 * (v2 / N) = N + |v0| := by
  constructor
  · refine ⟨![v0 / N, v1 / N, v2 / N], ?_, by simp⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp
    linarith
  · have ht := tau_star v0 N ![v0 / N, v1 / N, v2 / N] hN (by simp; field_simp)
    have h1 : v0 * (v0 / N) + v1 * (v1 / N) + v2 * (v2 / N) = N := by
      field_simp
      linarith
    linarith

theorem cond1 (φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    ∃! x, x ∈ A ∧ ∀ y ∈ A, φ y ≤ φ x := by
  set v0 := φ ![1, 0, 0] with hv0
  set v1 := φ ![0, 1, 0] with hv1
  set v2 := φ ![0, 0, 1] with hv2
  have hpos : 0 < v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := by
    by_contra hc
    have hz : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 0 :=
      le_antisymm (not_lt.mp hc) (by positivity)
    have e0 : v0 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2]
    have e1 : v1 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2]
    have e2 : v2 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2]
    apply hφ
    apply LinearMap.ext
    intro p
    rw [phi_apply, ← hv0, ← hv1, ← hv2, e0, e1, e2]
    simp
  set N := √(v0 ^ 2 + v1 ^ 2 + v2 ^ 2) with hNdef
  have hN : 0 < N := Real.sqrt_pos.mpr hpos
  have hv : N ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := Real.sq_sqrt hpos.le
  obtain ⟨hmem, hval⟩ := star v0 v1 v2 N hN hv
  have hmax : ∀ y ∈ A, φ y ≤ N + |v0| := by
    rintro _ ⟨u, hu, rfl⟩
    rw [phi_apply]
    simpa using bound v0 v1 v2 N hN.le hv u hu
  have hstar : φ ![v0 / N + tau ![v0 / N, v1 / N, v2 / N], v1 / N, v2 / N] = N + |v0| := by
    rw [phi_apply]
    simpa using hval
  refine ⟨_, ⟨hmem, fun y hy => by rw [hstar]; exact hmax y hy⟩, ?_⟩
  rintro x ⟨⟨u, hu, rfl⟩, hx⟩
  have h1 := hx _ hmem
  rw [hstar, phi_apply] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h1
  have h2 := tau_le v0 u
  obtain ⟨e0, e1, e2⟩ := cs_eq v0 v1 v2 (u 0) (u 1) (u 2) N hN hv hu.le (by linarith)
  have hu' : u = ![v0 / N, v1 / N, v2 / N] := by
    ext i
    fin_cases i <;> simp <;> field_simp <;> linarith
  rw [hu']
  simp

theorem cond2 (x : Fin 3 → ℝ) (hx : x ∈ A) :
    ∃ φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ y ∈ A, φ y ≤ φ x := by
  obtain ⟨u, hu, rfl⟩ := hx
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    u 0 • LinearMap.proj 0 + u 1 • LinearMap.proj 1 + u 2 • LinearMap.proj 2
  have hφ : ∀ p : Fin 3 → ℝ, φ p = u 0 * p 0 + u 1 * p 1 + u 2 * p 2 := fun p => by simp [φ]
  refine ⟨φ, ?_, ?_⟩
  · intro h0
    have := hφ u
    rw [h0] at this
    simp at this
    nlinarith
  · have hval : φ ![u 0 + tau u, u 1, u 2] = 1 + |u 0| := by
      rw [hφ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have := tau_star (u 0) 1 u one_pos (one_mul _)
      nlinarith
    rintro _ ⟨w, hw, rfl⟩
    rw [hval, hφ]
    simpa using bound (u 0) (u 1) (u 2) 1 zero_le_one (by rw [one_pow]; exact hu.symm) w hw

end OMA.P383820

namespace OMA.P383820

open Set Topology

theorem support_bound (w0 w1 w2 : ℝ) (p : Fin 3 → ℝ) (hp : p ∈ closure (convexHull ℝ A)) :
    w0 * p 0 + w1 * p 1 + w2 * p 2 ≤ √(w0 ^ 2 + w1 ^ 2 + w2 ^ 2) + |w0| := by
  have hM : 0 ≤ √(w0 ^ 2 + w1 ^ 2 + w2 ^ 2) := Real.sqrt_nonneg _
  have hM2 : √(w0 ^ 2 + w1 ^ 2 + w2 ^ 2) ^ 2 = w0 ^ 2 + w1 ^ 2 + w2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  generalize √(w0 ^ 2 + w1 ^ 2 + w2 ^ 2) = M at hM hM2
  let H : Set (Fin 3 → ℝ) := {q | w0 * q 0 + w1 * q 1 + w2 * q 2 ≤ M + |w0|}
  have hA : A ⊆ H := by
    rintro _ ⟨u, hu, rfl⟩
    simpa [H] using bound w0 w1 w2 M hM hM2 u hu
  have hconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have e : w0 * (a * x 0 + b * y 0) + w1 * (a * x 1 + b * y 1) + w2 * (a * x 2 + b * y 2) =
        a * (w0 * x 0 + w1 * x 1 + w2 * x 2) + b * (w0 * y 0 + w1 * y 1 + w2 * y 2) := by ring
    rw [e]
    calc a * (w0 * x 0 + w1 * x 1 + w2 * x 2) + b * (w0 * y 0 + w1 * y 1 + w2 * y 2)
        ≤ a * (M + |w0|) + b * (M + |w0|) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = M + |w0| := by rw [← add_mul, hab, one_mul]
  have hclosed : IsClosed H := isClosed_le (by fun_prop) continuous_const
  exact closure_minimal (convexHull_min hA hconv) hclosed hp

theorem capR (a b : ℝ) (h : a ^ 2 + b ^ 2 = 16 / 25) : ![8 / 5, a, b] ∈ A := by
  refine ⟨![3 / 5, a, b], ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linarith
  · have ht : tau ![3 / 5, a, b] = 1 := by
      unfold tau
      simp
    rw [ht]
    ext i
    fin_cases i <;> simp
    norm_num

theorem capL (a b : ℝ) (h : a ^ 2 + b ^ 2 = 16 / 25) : ![-(8 / 5), a, b] ∈ A := by
  refine ⟨![-(3 / 5), a, b], ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linarith
  · have ht : tau ![-(3 / 5), a, b] = -1 := by
      unfold tau
      simp
      norm_num
    rw [ht]
    ext i
    fin_cases i <;> simp
    norm_num

theorem mid_mem (a b : ℝ) (h : a ^ 2 + b ^ 2 = 16 / 25) : ![0, a, b] ∈ convexHull ℝ A := by
  have h1 := subset_convexHull ℝ A (capR a b h)
  have h2 := subset_convexHull ℝ A (capL a b h)
  have h3 := (convex_convexHull ℝ A) h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h3 using 1
  ext i
  fin_cases i <;> simp <;> ring

theorem pole_mem (s : ℝ) (hs : s = 1 ∨ s = -1) : ![2 * s, 0, 0] ∈ convexHull ℝ A := by
  apply subset_convexHull
  refine ⟨![s, 0, 0], ?_, ?_⟩
  · rcases hs with rfl | rfl <;> simp
  · have ht : tau ![s, 0, 0] = s := by
      unfold tau
      rcases hs with rfl | rfl <;> simp
    rw [ht]
    ext i
    fin_cases i <;> simp
    ring

theorem interior_nonempty : (interior (convexHull ℝ A)).Nonempty := by
  let U : Set (Fin 3 → ℝ) := {q | |q 0| / 2 + 5 / 4 * |q 1| + 5 / 4 * |q 2| < 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : Fin 3 → ℝ) ∈ U := by simp [U]
  have hK : Convex ℝ (convexHull ℝ A) := convex_convexHull ℝ A
  have hzero : (0 : Fin 3 → ℝ) ∈ convexHull ℝ A := by
    have h3 := hK (pole_mem 1 (Or.inl rfl)) (pole_mem (-1) (Or.inr rfl))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert h3 using 1
    ext i
    fin_cases i <;> simp
  have hsub : U ⊆ convexHull ℝ A := by
    intro q hq
    simp only [U, Set.mem_ofPred_eq] at hq
    have sg : ∀ x : ℝ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |x| * s = x := by
      intro x
      rcases le_total 0 x with h | h
      · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, mul_one]⟩
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
    obtain ⟨s0, hs0, e0⟩ := sg (q 0)
    obtain ⟨s1, hs1, e1⟩ := sg (q 1)
    obtain ⟨s2, hs2, e2⟩ := sg (q 2)
    have hs1' : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2' : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
    have m0 := pole_mem s0 hs0
    have m1 := mid_mem (4 / 5 * s1) 0 (by nlinarith)
    have m2 := mid_mem 0 (4 / 5 * s2) (by nlinarith)
    have hsum := hK.sum_mem (t := (Finset.univ : Finset (Fin 4)))
      (w := ![|q 0| / 2, 5 / 4 * |q 1|, 5 / 4 * |q 2|,
        1 - (|q 0| / 2 + 5 / 4 * |q 1| + 5 / 4 * |q 2|)])
      (z := ![![2 * s0, 0, 0], ![0, 4 / 5 * s1, 0], ![0, 0, 4 / 5 * s2], 0])
      (by
        intro i _
        fin_cases i <;> simp <;> first | positivity | linarith)
      (by
        simp [Fin.sum_univ_four])
      (by
        intro i _
        fin_cases i
        · exact m0
        · exact m1
        · exact m2
        · exact hzero)
    convert hsum using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> linarith
  exact ⟨0, interior_maximal hsub hU h0⟩

end OMA.P383820

namespace OMA.P383820

open Set Topology

theorem case_ne (v0 v1 v2 N e : ℝ) (hN : 0 < N) (hv : N ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2)
    (he : e = 1 ∨ e = -1) (hev : 0 < e * v0) (p : Fin 3 → ℝ)
    (E : v0 * p 0 + v1 * p 1 + v2 * p 2 = N + e * v0)
    (S : ∀ w0 w1 w2 : ℝ,
      w0 * p 0 + w1 * p 1 + w2 * p 2 ≤ √(w0 ^ 2 + w1 ^ 2 + w2 ^ 2) + |w0|) :
    N * (p 0 - e) = v0 ∧ N * p 1 = v1 ∧ N * p 2 = v2 := by
  have hE' : v0 * (p 0 - e) + v1 * p 1 + v2 * p 2 = N := by linear_combination E
  have hP : (p 0 - e) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨μ, hμ0, hμ1, hμz⟩ :
        ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ 0 ≤ e * (v0 + μ * (N * (p 0 - e) - v0)) := by
      have hd : 0 < |N * (p 0 - e) - v0| + 1 := by positivity
      have hm : min 1 (e * v0 / (|N * (p 0 - e) - v0| + 1)) ≤
          e * v0 / (|N * (p 0 - e) - v0| + 1) := min_le_right _ _
      have hm0 : 0 < min 1 (e * v0 / (|N * (p 0 - e) - v0| + 1)) :=
        lt_min one_pos (div_pos hev hd)
      have hm1 : min 1 (e * v0 / (|N * (p 0 - e) - v0| + 1)) ≤ 1 := min_le_left _ _
      generalize min 1 (e * v0 / (|N * (p 0 - e) - v0| + 1)) = μ at hm hm0 hm1
      refine ⟨μ, hm0, hm1, ?_⟩
      rw [le_div_iff₀ hd] at hm
      have hz : -|N * (p 0 - e) - v0| ≤ e * (N * (p 0 - e) - v0) := by
        rcases he with rfl | rfl
        · rw [one_mul]
          exact neg_abs_le _
        · have := le_abs_self (N * (p 0 - -1) - v0)
          linarith
      have hz' := mul_le_mul_of_nonneg_left hz hm0.le
      nlinarith [abs_nonneg (N * (p 0 - e) - v0)]
    have hS := S (v0 + μ * (N * (p 0 - e) - v0)) (v1 + μ * (N * p 1 - v1))
      (v2 + μ * (N * p 2 - v2))
    have hw0 : |v0 + μ * (N * (p 0 - e) - v0)| = e * (v0 + μ * (N * (p 0 - e) - v0)) := by
      rcases he with rfl | rfl
      · rw [one_mul] at hμz ⊢
        exact abs_of_nonneg hμz
      · rw [abs_of_nonpos (by linarith)]
        ring
    rw [hw0] at hS
    have hsq : (v0 + μ * (N * (p 0 - e) - v0)) ^ 2 + (v1 + μ * (N * p 1 - v1)) ^ 2 +
        (v2 + μ * (N * p 2 - v2)) ^ 2 =
        N ^ 2 * (1 - μ ^ 2 + μ ^ 2 * ((p 0 - e) ^ 2 + p 1 ^ 2 + p 2 ^ 2)) := by
      linear_combination (-(1 - μ) ^ 2) * hv + 2 * μ * (1 - μ) * N * hE'
    have hdot : (v0 + μ * (N * (p 0 - e) - v0)) * p 0 + (v1 + μ * (N * p 1 - v1)) * p 1 +
        (v2 + μ * (N * p 2 - v2)) * p 2 - e * (v0 + μ * (N * (p 0 - e) - v0)) =
        N + μ * N * (((p 0 - e) ^ 2 + p 1 ^ 2 + p 2 ^ 2) - 1) := by
      linear_combination (1 - μ) * hE'
    rw [hsq] at hS
    generalize (p 0 - e) ^ 2 + p 1 ^ 2 + p 2 ^ 2 = P at hc hS hdot
    have hY : 0 ≤ N ^ 2 * (1 - μ ^ 2 + μ ^ 2 * P) := by
      have : 0 ≤ 1 - μ ^ 2 + μ ^ 2 * P := by nlinarith [sq_nonneg μ]
      positivity
    have h1 := Real.sq_sqrt hY
    have h2 := Real.sqrt_nonneg (N ^ 2 * (1 - μ ^ 2 + μ ^ 2 * P))
    have hX : N + μ * N * (P - 1) ≤ √(N ^ 2 * (1 - μ ^ 2 + μ ^ 2 * P)) := by linarith
    have hXpos : 0 < N + μ * N * (P - 1) :=
      add_pos hN (mul_pos (mul_pos hμ0 hN) (sub_pos.mpr hc))
    have hsq2 : (N + μ * N * (P - 1)) ^ 2 ≤ N ^ 2 * (1 - μ ^ 2 + μ ^ 2 * P) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hX) (add_nonneg h2 hXpos.le)]
    have hid : (N + μ * N * (P - 1)) ^ 2 - N ^ 2 * (1 - μ ^ 2 + μ ^ 2 * P) =
        N ^ 2 * μ * (P - 1) * (2 + μ * (P - 1) - μ) := by ring
    have hlast : 0 < 2 + μ * (P - 1) - μ := by nlinarith [mul_pos hμ0 (sub_pos.mpr hc)]
    have hpos := mul_pos (mul_pos (mul_pos (pow_pos hN 2) hμ0) (sub_pos.mpr hc)) hlast
    linarith
  exact cs_eq v0 v1 v2 (p 0 - e) (p 1) (p 2) N hN hv hP hE'.ge

theorem case_zero (v1 v2 N : ℝ) (hN : 0 < N) (hv : N ^ 2 = v1 ^ 2 + v2 ^ 2) (p : Fin 3 → ℝ)
    (E : v1 * p 1 + v2 * p 2 = N)
    (S : ∀ w0 w1 w2 : ℝ,
      w0 * p 0 + w1 * p 1 + w2 * p 2 ≤ √(w0 ^ 2 + w1 ^ 2 + w2 ^ 2) + |w0|) :
    p ∈ closure A := by
  have hQ : p 1 ^ 2 + p 2 ^ 2 ≤ 1 := by
    have h := S 0 (p 1) (p 2)
    have hq : 0 ≤ p 1 ^ 2 + p 2 ^ 2 := by positivity
    have e1 : (0 : ℝ) ^ 2 + p 1 ^ 2 + p 2 ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by ring
    rw [e1] at h
    have h1 := Real.sq_sqrt hq
    have h2 := Real.sqrt_nonneg (p 1 ^ 2 + p 2 ^ 2)
    rw [abs_zero, zero_mul, zero_add, add_zero] at h
    by_contra hc
    push Not at hc
    have hr1 : 1 < √(p 1 ^ 2 + p 2 ^ 2) := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr hr1) (lt_trans one_pos hr1)]
  obtain ⟨_, e1, e2⟩ := cs_eq 0 v1 v2 0 (p 1) (p 2) N hN (by rw [hv]; ring) (by nlinarith)
    (by linarith)
  have hQ1 : p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have h3 : N ^ 2 * (p 1 ^ 2 + p 2 ^ 2) = N ^ 2 * 1 := by
      linear_combination (N * p 1 + v1) * e1 + (N * p 2 + v2) * e2 - hv
    exact mul_left_cancel₀ (pow_ne_zero 2 hN.ne') h3
  have hp0 : ∀ e : ℝ, (e = 1 ∨ e = -1) → e * p 0 ≤ 1 := by
    intro e he
    by_contra hc
    push Not at hc
    have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    have hea : |e| = 1 := by rcases he with rfl | rfl <;> simp
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = e * p 0 - 1 := ⟨_, rfl⟩
    have hδpos : 0 < δ := by linarith
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 / (δ * N) := ⟨_, rfl⟩
    have hlpos : 0 < l := by rw [hl]; positivity
    have hlδ : l * δ * N = 1 := by rw [hl]; field_simp
    have h := S e (l * v1) (l * v2)
    have hsq : e ^ 2 + (l * v1) ^ 2 + (l * v2) ^ 2 = 1 + l ^ 2 * N ^ 2 := by
      rw [he2, hv]
      ring
    rw [hsq, hea] at h
    have hY : 0 ≤ 1 + l ^ 2 * N ^ 2 := by positivity
    have h1 := Real.sq_sqrt hY
    have h2 := Real.sqrt_nonneg (1 + l ^ 2 * N ^ 2)
    have hX : δ + l * N ≤ √(1 + l ^ 2 * N ^ 2) := by
      have : l * v1 * p 1 + l * v2 * p 2 = l * N := by rw [← E]; ring
      linarith
    have hXpos : 0 < δ + l * N := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) (add_nonneg h2 hXpos.le)]
  have hp0abs : |p 0| ≤ 1 := abs_le.mpr
    ⟨by have := hp0 (-1) (Or.inr rfl); linarith, by have := hp0 1 (Or.inl rfl); linarith⟩
  have hp1abs : |p 1| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (p 2)], by nlinarith [sq_nonneg (p 2)]⟩
  rcases le_total 0 (p 2) with h | h
  · have hp2 : p 2 = √(1 - p 1 ^ 2) := by
      have : 1 - p 1 ^ 2 = p 2 ^ 2 := by linarith
      rw [this, Real.sqrt_sq h]
    have hp : p = ![p 0, p 1, 1 * √(1 - p 1 ^ 2)] := by
      ext i
      fin_cases i <;> simp
      exact hp2
    rw [hp]
    exact ruling_mem_closure (p 1) (p 0) 1 hp1abs hp0abs (Or.inl rfl)
  · have hp2 : p 2 = -√(1 - p 1 ^ 2) := by
      have : 1 - p 1 ^ 2 = (-p 2) ^ 2 := by linarith [neg_sq (p 2)]
      rw [this, Real.sqrt_sq (by linarith)]
      ring
    have hp : p = ![p 0, p 1, (-1) * √(1 - p 1 ^ 2)] := by
      ext i
      fin_cases i <;> simp
      exact hp2
    rw [hp]
    exact ruling_mem_closure (p 1) (p 0) (-1) hp1abs hp0abs (Or.inr rfl)

theorem cond3 : frontier (convexHull ℝ A) ⊆ closure A := by
  intro p hp
  have hKc : Convex ℝ (convexHull ℝ A) := convex_convexHull ℝ A
  have hpcl : p ∈ closure (convexHull ℝ A) := hp.1
  have hpint : p ∉ interior (convexHull ℝ A) := hp.2
  obtain ⟨c, hc⟩ := interior_nonempty
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKc.interior isOpen_interior hpint
  have hfle : ∀ a ∈ closure (convexHull ℝ A), f a ≤ f p := by
    intro a ha
    rw [← hKc.closure_interior_eq_closure_of_nonempty_interior ⟨c, hc⟩] at ha
    exact closure_minimal (fun a ha => (hf a ha).le)
      (isClosed_le f.continuous continuous_const) ha
  have happ : ∀ q : Fin 3 → ℝ,
      f q = f ![1, 0, 0] * q 0 + f ![0, 1, 0] * q 1 + f ![0, 0, 1] * q 2 :=
    fun q => phi_apply (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) q
  generalize f ![1, 0, 0] = v0 at happ
  generalize f ![0, 1, 0] = v1 at happ
  generalize f ![0, 0, 1] = v2 at happ
  have hpos : 0 < v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := by
    by_contra hcon
    have hz : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 0 := le_antisymm (not_lt.mp hcon) (by positivity)
    have e0 : v0 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2]
    have e1 : v1 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2]
    have e2 : v2 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2]
    have h1 := hf c hc
    rw [happ c, happ p, e0, e1, e2] at h1
    simp at h1
  have hN : 0 < √(v0 ^ 2 + v1 ^ 2 + v2 ^ 2) := Real.sqrt_pos.mpr hpos
  have hv : √(v0 ^ 2 + v1 ^ 2 + v2 ^ 2) ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2 := Real.sq_sqrt hpos.le
  have S : ∀ w0 w1 w2 : ℝ,
      w0 * p 0 + w1 * p 1 + w2 * p 2 ≤ √(w0 ^ 2 + w1 ^ 2 + w2 ^ 2) + |w0| :=
    fun w0 w1 w2 => support_bound w0 w1 w2 p hpcl
  have h2 := S v0 v1 v2
  generalize √(v0 ^ 2 + v1 ^ 2 + v2 ^ 2) = N at hN hv h2
  obtain ⟨hmem, hval⟩ := star v0 v1 v2 N hN hv
  have h1 : N + |v0| ≤ v0 * p 0 + v1 * p 1 + v2 * p 2 := by
    have h3 := hfle _ (subset_closure (subset_convexHull ℝ A hmem))
    rw [happ, happ p] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h3
    linarith
  have E : v0 * p 0 + v1 * p 1 + v2 * p 2 = N + |v0| := le_antisymm h2 h1
  rcases lt_trichotomy v0 0 with h | h | h
  · obtain ⟨a0, a1, a2⟩ := case_ne v0 v1 v2 N (-1) hN hv (Or.inr rfl) (by linarith) p
      (by rw [E, abs_of_neg h]; ring) S
    have hneg : v0 / N < 0 := div_neg_of_neg_of_pos h hN
    have ht : tau ![v0 / N, v1 / N, v2 / N] = -1 := by
      simp [tau, hneg, not_lt.mpr hneg.le]
    have b0 : p 0 + 1 = v0 / N := (eq_div_iff hN.ne').mpr (by linarith)
    have b1 : p 1 = v1 / N := (eq_div_iff hN.ne').mpr (by linarith)
    have b2 : p 2 = v2 / N := (eq_div_iff hN.ne').mpr (by linarith)
    have hp' : p = ![v0 / N + tau ![v0 / N, v1 / N, v2 / N], v1 / N, v2 / N] := by
      rw [ht]
      ext i
      fin_cases i
      · show p 0 = v0 / N + -1
        linarith
      · exact b1
      · exact b2
    rw [hp']
    exact subset_closure hmem
  · apply case_zero v1 v2 N hN (by rw [hv, h]; ring) p _ S
    rw [h] at E
    simpa using E
  · obtain ⟨a0, a1, a2⟩ := case_ne v0 v1 v2 N 1 hN hv (Or.inl rfl) (by linarith) p
      (by rw [E, abs_of_pos h]; ring) S
    have hpos' : 0 < v0 / N := div_pos h hN
    have ht : tau ![v0 / N, v1 / N, v2 / N] = 1 := by
      simp [tau, hpos']
    have b0 : p 0 - 1 = v0 / N := (eq_div_iff hN.ne').mpr (by linarith)
    have b1 : p 1 = v1 / N := (eq_div_iff hN.ne').mpr (by linarith)
    have b2 : p 2 = v2 / N := (eq_div_iff hN.ne').mpr (by linarith)
    have hp' : p = ![v0 / N + tau ![v0 / N, v1 / N, v2 / N], v1 / N, v2 / N] := by
      rw [ht]
      ext i
      fin_cases i
      · show p 0 = v0 / N + 1
        linarith
      · exact b1
      · exact b2
    rw [hp']
    exact subset_closure hmem

end OMA.P383820

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383820.main) := by
  intro h
  have hcl := h 3 OMA.P383820.A OMA.P383820.cond1 OMA.P383820.cond2 OMA.P383820.cond3
  have hq : ![1 / 2, 1, 0] ∈ closure OMA.P383820.A := by
    have h1 := OMA.P383820.ruling_mem_closure 1 (1 / 2) 1 (by simp)
      (by rw [abs_le]; constructor <;> norm_num) (Or.inl rfl)
    simpa using h1
  rw [hcl.closure_eq] at hq
  obtain ⟨u, hu, he⟩ := hq
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  have e2 := congrFun he 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at e0 e1 e2
  have hu0 : u 0 = 0 := by
    have : u 0 ^ 2 = 0 := by rw [← e1, ← e2] at hu; linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hW : OMA.P383820.W 1 = 0 := by
    have h1 := OMA.P383820.W_eq 0 1 (by simp)
    simpa using h1
  have ht : OMA.P383820.tau u = 0 := by
    unfold OMA.P383820.tau
    rw [hu0, ← e1]
    simpa using hW
  rw [hu0, ht] at e0
  norm_num at e0
