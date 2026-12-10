import OMAStatements.S_mo_484796
import Mathlib

-- Problem: mo-484796
-- Upstream: https://mathoverflow.net/questions/484796
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_484796
open OMA.S_mo_484796 Matrix

theorem tr_sq {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    (Kᵀ * K).trace = ∑ i, ∑ j, K j i ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

theorem tr_nonneg {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ (Kᵀ * K).trace := by
  rw [tr_sq]; positivity

theorem tr_zero {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (h : (Kᵀ * K).trace = 0) : K = 0 := by
  rw [tr_sq] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h
  ext i j
  have h1 := h j (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h1
  have h2 := h1 i (Finset.mem_univ _)
  simpa using h2

theorem br_skew {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (matBracket X Y)ᵀ = -matBracket X Y := by
  simp [matBracket, transpose_sub, transpose_mul, hX, hY]

theorem trc {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) :
    trace (matBracket (matBracket X Y) X * Y) = trace (matBracket X Y * matBracket X Y) := by
  simp only [matBracket]
  calc trace (((X * Y - Y * X) * X - X * (X * Y - Y * X)) * Y)
      = trace ((X * Y - Y * X) * X * Y) - trace (X * (X * Y - Y * X) * Y) := by
        rw [Matrix.sub_mul, trace_sub]
    _ = trace ((X * Y - Y * X) * X * Y) - trace ((X * Y - Y * X) * Y * X) := by
        rw [trace_mul_cycle X (X * Y - Y * X) Y, trace_mul_cycle Y X (X * Y - Y * X)]
    _ = trace ((X * Y - Y * X) * (X * Y - Y * X)) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← trace_sub, ← Matrix.mul_sub]

theorem neg_br {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matBracket (-A) B = -matBracket A B := by
  unfold matBracket; noncomm_ring

theorem tr_self {d : ℕ} (Z X : Matrix (Fin d) (Fin d) ℝ) :
    trace (matBracket Z X * X) = 0 := by
  simp only [matBracket]
  rw [Matrix.sub_mul, trace_sub, trace_mul_cycle Z X X, sub_self]

theorem lt_of_span {d : ℕ} (H E F : Matrix (Fin d) (Fin d) ℝ) (x1 x2 y1 y2 : ℝ)
    (c1 : H * E - E * H = (2:ℝ) • E) (c2 : H * F - F * H = (-2:ℝ) • F)
    (c3 : E * F - F * E = H) :
    isLieTriple2D (x1 • H + x2 • (E + F)) (y1 • H + y2 • (E + F)) := by
  have hXY : matBracket (x1 • H + x2 • (E + F)) (y1 • H + y2 • (E + F))
      = (2 * (x1 * y2 - x2 * y1)) • (E - F) := by
    simp only [matBracket, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_smul]
    linear_combination (norm := module) (x1 * y2 - x2 * y1) • c1 + (x1 * y2 - x2 * y1) • c2
  refine ⟨?_, ?_⟩
  · rw [Submodule.mem_span_pair]
    refine ⟨4 * (x2 * y2 + x1 * y1), -4 * (x1 ^ 2 + x2 ^ 2), ?_⟩
    rw [hXY]
    simp only [matBracket, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul]
    linear_combination (norm := module) (2 * (x1 * y2 - x2 * y1) * x1) • c1
      - (2 * (x1 * y2 - x2 * y1) * x1) • c2 - (4 * (x1 * y2 - x2 * y1) * x2) • c3
  · rw [Submodule.mem_span_pair]
    refine ⟨4 * (y1 ^ 2 + y2 ^ 2), -4 * (x2 * y2 + x1 * y1), ?_⟩
    rw [hXY]
    simp only [matBracket, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul]
    linear_combination (norm := module) (2 * (x1 * y2 - x2 * y1) * y1) • c1
      - (2 * (x1 * y2 - x2 * y1) * y1) • c2 - (4 * (x1 * y2 - x2 * y1) * y2) • c3

theorem triple_of_eqs {d : ℕ} (X Y Z : Matrix (Fin d) (Fin d) ℝ) (k : ℝ) (hk : 0 < k)
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (hZt : Zᵀ = -Z)
    (hZ : Z = X * Y - Y * X) (e1 : Z * X - X * Z = (-k) • Y) (e2 : Z * Y - Y * Z = k • X) :
    ∃ H E F : Matrix (Fin d) (Fin d) ℝ,
      isCartanSl2Triple H E F ∧
      X ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ)) ∧
      Y ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨r, hr0, hrr⟩ : ∃ r : ℝ, 0 < r ∧ r * r = k :=
    ⟨Real.sqrt k, Real.sqrt_pos.mpr hk, Real.mul_self_sqrt hk.le⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, r * s = 1 := ⟨r⁻¹, mul_inv_cancel₀ hr0.ne'⟩
  have hss : s * s * k = 1 := by rw [← hrr]; nlinarith
  have g1 : (s * s) • (Z * X - X * Z) = -Y := by
    rw [e1, smul_smul, show s * s * -k = -1 by linarith]; simp
  have g2 : (s * s) • (Z * Y - Y * Z) = X := by
    rw [e2, smul_smul, hss, one_smul]
  refine ⟨(2 * s) • X, s • Y + (s * s) • Z, s • Y - (s * s) • Z, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [matBracket, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
    linear_combination (norm := module) (-(2 * s * s)) • hZ - (2 * s) • g1
  · simp only [matBracket, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
    linear_combination (norm := module) (-(2 * s * s)) • hZ + (2 * s) • g1
  · simp only [matBracket, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul]
    linear_combination (norm := module) (2 * s) • g2
  · rw [transpose_smul, hX]
  · rw [transpose_add, transpose_smul, transpose_smul, hY, hZt]; module
  · rw [Submodule.mem_span_pair]
    refine ⟨r / 2, 0, ?_⟩
    rw [smul_smul, show r / 2 * (2 * s) = 1 by linarith]; simp
  · rw [Submodule.mem_span_pair]
    refine ⟨0, r / 2, ?_⟩
    have : s • Y + (s * s) • Z + (s • Y - (s * s) • Z) = (2 * s) • Y := by module
    rw [this, zero_smul, zero_add, smul_smul, show r / 2 * (2 * s) = 1 by linarith, one_smul]

theorem part1 {d : ℕ} (X Y Z : Matrix (Fin d) (Fin d) ℝ)
    (hX : isInP X) (hY : isInP Y) (hZ : isInP Z) :
    isInK (matBracket X Y) ∧
    isInP (matBracket (matBracket X Y) Z) ∧
    Matrix.trace (matBracket (matBracket X Y) X * Y) =
      -Matrix.trace ((matBracket X Y).transpose * matBracket X Y) ∧
    Matrix.trace (matBracket (matBracket X Y) X * Y) ≤ 0 ∧
    (Matrix.trace (matBracket (matBracket X Y) X * Y) = 0 ↔ matBracket X Y = 0) := by
  have hK := br_skew X Y hX.1 hY.1
  have hc : Matrix.trace (matBracket (matBracket X Y) X * Y) =
      -Matrix.trace ((matBracket X Y).transpose * matBracket X Y) := by
    rw [trc, hK, Matrix.neg_mul, trace_neg, neg_neg]
  refine ⟨hK, ⟨?_, ?_⟩, hc, ?_, ?_⟩
  · generalize matBracket X Y = K at hK
    simp [matBracket, transpose_sub, transpose_mul, hK, hZ.1]; abel
  · generalize matBracket X Y = K
    simp [matBracket, trace_sub, trace_mul_comm K Z]
  · rw [hc]; linarith [tr_nonneg (matBracket X Y)]
  · rw [hc, neg_eq_zero]
    exact ⟨tr_zero _, fun h => by rw [h]; simp⟩

theorem part2 {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ)
    (hXP : isInP X) (hYP : isInP Y)
    (hXX : Matrix.trace (X * X) = 1) (hYY : Matrix.trace (Y * Y) = 1)
    (hXY : Matrix.trace (X * Y) = 0) (hne : matBracket X Y ≠ 0) (k : ℝ)
    (hkdef : k = Matrix.trace ((matBracket X Y).transpose * matBracket X Y)) :
    0 < k ∧
    (isLieTriple2D X Y ↔
      (matBracket (matBracket X Y) X = (-k) • Y ∧
       matBracket (matBracket X Y) Y = k • X)) ∧
    (isLieTriple2D X Y ↔
      ∃ H E F : Matrix (Fin d) (Fin d) ℝ,
        isCartanSl2Triple H E F ∧
        X ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ)) ∧
        Y ∈ Submodule.span ℝ ({H, E + F} : Set (Matrix (Fin d) (Fin d) ℝ))) := by
  have hZt := br_skew X Y hXP.1 hYP.1
  have hkpos : 0 < k := by
    rw [hkdef]
    exact lt_of_le_of_ne (tr_nonneg _) (fun h => hne (tr_zero _ h.symm))
  have hZZ : trace (matBracket X Y * matBracket X Y) = -k := by
    rw [hkdef, hZt, Matrix.neg_mul, trace_neg, neg_neg]
  have t1 : trace (matBracket (matBracket X Y) X * Y) = -k := (trc X Y).trans hZZ
  have t2 : trace (matBracket (matBracket X Y) X * X) = 0 := tr_self _ _
  have t3 : trace (matBracket (matBracket X Y) Y * Y) = 0 := tr_self _ _
  have t4 : trace (matBracket (matBracket X Y) Y * X) = k := by
    have h := trc Y X
    have e : matBracket Y X = -matBracket X Y := by unfold matBracket; noncomm_ring
    rw [e] at h
    simp only [neg_br, Matrix.neg_mul, Matrix.mul_neg, trace_neg, neg_neg] at h
    linarith
  have trYX : trace (Y * X) = 0 := by rw [trace_mul_comm]; exact hXY
  have fwd : isLieTriple2D X Y →
      (matBracket (matBracket X Y) X = (-k) • Y ∧ matBracket (matBracket X Y) Y = k • X) := by
    rintro ⟨h1, h2⟩
    rw [Submodule.mem_span_pair] at h1 h2
    obtain ⟨a, b, hab⟩ := h1
    obtain ⟨a', b', hab'⟩ := h2
    have ha : a = 0 := by
      have h := congrArg (fun M => trace (M * X)) hab
      simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, hXX, trYX,
        t2] at h
      linarith
    have hb : b = -k := by
      have h := congrArg (fun M => trace (M * Y)) hab
      simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, hYY, hXY,
        t1] at h
      linarith
    have ha' : a' = k := by
      have h := congrArg (fun M => trace (M * X)) hab'
      simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, hXX, trYX,
        t4] at h
      linarith
    have hb' : b' = 0 := by
      have h := congrArg (fun M => trace (M * Y)) hab'
      simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, hYY, hXY,
        t3] at h
      linarith
    constructor
    · rw [← hab, ha, hb]; simp
    · rw [← hab', ha', hb']; simp
  have bwd : (matBracket (matBracket X Y) X = (-k) • Y ∧
      matBracket (matBracket X Y) Y = k • X) → isLieTriple2D X Y := by
    rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [e1]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [e2]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  refine ⟨hkpos, ⟨fwd, bwd⟩, ?_, ?_⟩
  · intro h
    obtain ⟨e1, e2⟩ := fwd h
    exact triple_of_eqs X Y (matBracket X Y) k hkpos hXP.1 hYP.1 hZt rfl e1 e2
  · rintro ⟨H, E, F, ⟨c1, c2, c3, -, -⟩, hXs, hYs⟩
    rw [Submodule.mem_span_pair] at hXs hYs
    obtain ⟨x1, x2, rfl⟩ := hXs
    obtain ⟨y1, y2, rfl⟩ := hYs
    exact lt_of_span H E F x1 x2 y1 y2 c1 c2 c3

end OMA.Aux_mo_484796

theorem OMA.solution : type_of% @OMA.S_mo_484796.main := by
  refine ⟨fun {d} X Y Z hX hY hZ => OMA.Aux_mo_484796.part1 X Y Z hX hY hZ,
    fun {d} X Y hX hY h1 h2 h3 h4 => OMA.Aux_mo_484796.part2 X Y hX hY h1 h2 h3 h4 _ rfl,
    ?_, ?_, ?_⟩
  · refine ⟨!![1, 0; 0, -1], !![0, 1; 0, 0], !![0, 0; 1, 0], ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [OMA.S_mo_484796.matBracket]; try norm_num)
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [OMA.S_mo_484796.matBracket]; try norm_num)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_484796.matBracket]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · intro X hX
      rw [Submodule.mem_span_pair]
      refine ⟨X 0 0, X 0 1, ?_⟩
      have h10 : X 1 0 = X 0 1 := by
        have := congrFun (congrFun hX.1 0) 1
        simpa [Matrix.transpose_apply] using this
      have htr : X 0 0 + X 1 1 = 0 := by
        have := hX.2
        simpa [Matrix.trace, Fin.sum_univ_two] using this
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · refine ⟨!![1, 0, 0; 0, -1, 0; 0, 0, 0], !![0, 1, 0; 1, 0, 1; 0, 1, 0], ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · simp [Matrix.trace, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · simp [Matrix.trace, Fin.sum_univ_three]
    · intro h
      have e1 := congrFun (congrFun h 0) 1
      simp [OMA.S_mo_484796.matBracket] at e1
    · rintro ⟨h1, -⟩
      rw [Submodule.mem_span_pair] at h1
      obtain ⟨a, b, hab⟩ := h1
      have e1 := congrFun (congrFun hab 0) 1
      have e2 := congrFun (congrFun hab 1) 2
      simp [OMA.S_mo_484796.matBracket] at e1 e2
      linarith
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r * r = 2 := ⟨Real.sqrt 2, Real.mul_self_sqrt (by norm_num)⟩
    refine ⟨!![2, 0, 0; 0, 0, 0; 0, 0, -2],
      !![2, 0, 0; 0, 0, 0; 0, 0, -2], !![0, r, 0; 0, 0, r; 0, 0, 0], !![0, 0, 0; r, 0, 0; 0, r, 0],
      !![1, 0, 0; 0, 0, 0; 0, 0, -1], !![0, 0, 1; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 1, 0, 0],
      ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · simp [Matrix.trace, Fin.sum_univ_three]
    · intro h
      have e1 := congrFun (congrFun h 0) 0
      simp at e1
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [OMA.S_mo_484796.matBracket]; try ring)
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [OMA.S_mo_484796.matBracket]; try ring)
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [OMA.S_mo_484796.matBracket]; try linarith)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [OMA.S_mo_484796.matBracket]; try norm_num)
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [OMA.S_mo_484796.matBracket]; try norm_num)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_484796.matBracket]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    · exact Submodule.subset_span (by simp)
    · rw [Submodule.mem_span_pair]
      refine ⟨2, 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro h
      have hm : (!![0, 0, 1; 0, 0, 0; 0, 0, 0] + !![0, 0, 0; 0, 0, 0; 1, 0, 0] :
          Matrix (Fin 3) (Fin 3) ℝ) ∈ Submodule.span ℝ
          ({!![1, 0, 0; 0, 0, 0; 0, 0, -1], !![0, 0, 1; 0, 0, 0; 0, 0, 0] +
            !![0, 0, 0; 0, 0, 0; 1, 0, 0]} : Set (Matrix (Fin 3) (Fin 3) ℝ)) :=
        Submodule.subset_span (by simp)
      rw [← h, Submodule.mem_span_pair] at hm
      obtain ⟨a, b, hab⟩ := hm
      have e1 := congrFun (congrFun hab 0) 2
      simp at e1
