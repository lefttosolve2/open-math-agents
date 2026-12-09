import OMAStatements.S_mo_308001

namespace OMA.X_mo_308001

open Matrix OMA.S_mo_308001

variable {N : ℕ} {T : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ}

theorem coef (horth : ∀ a b, (T a * T b).trace = delta a b / 2)
    (hspan : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → X.trace = 0 →
      ∃ c : Fin (N ^ 2 - 1) → ℝ, X = ∑ a, (c a : ℂ) • T a)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X.IsHermitian) (h0 : X.trace = 0) :
    ∑ a, (2 * (X * T a).trace) • T a = X := by
  obtain ⟨c, hc⟩ := hspan X hX h0
  have key : ∀ a, (X * T a).trace = (c a : ℂ) / 2 := by
    intro a
    rw [hc, Finset.sum_mul, trace_sum]
    simp only [smul_mul_assoc, trace_smul, horth, delta, smul_eq_mul]
    simp [mul_ite, div_eq_mul_inv]
  simp_rw [key]
  conv_rhs => rw [hc]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

theorem coef_all (hN : N ≠ 0) (horth : ∀ a b, (T a * T b).trace = delta a b / 2)
    (hspan : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → X.trace = 0 →
      ∃ c : Fin (N ^ 2 - 1) → ℝ, X = ∑ a, (c a : ℂ) • T a)
    (h0 : ∀ a, (T a).trace = 0) (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a, (2 * (M * T a).trace) • T a = M - (M.trace / N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  set M' := M - (M.trace / N) • (1 : Matrix (Fin N) (Fin N) ℂ) with hM'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have htr : M'.trace = 0 := by
    rw [hM', trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
    ring
  have hTa : ∀ a, (M * T a).trace = (M' * T a).trace := by
    intro a
    rw [hM', sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, h0, smul_zero, sub_zero]
  set H1 : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℂ) • (M' + M'ᴴ) with hH1
  set H2 : Matrix (Fin N) (Fin N) ℂ := (-Complex.I / 2) • (M' - M'ᴴ) with hH2
  have hdec : M' = H1 + Complex.I • H2 := by
    rw [hH1, hH2, smul_smul]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [show Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 by ring, Complex.I_mul_I]
      norm_num
    rw [this, ← smul_add]
    rw [show M' + M'ᴴ + (M' - M'ᴴ) = (2 : ℂ) • M' by rw [two_smul]; abel, smul_smul]
    norm_num
  have hH1h : H1.IsHermitian := by
    rw [hH1, IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      add_comm]
    congr 1
    simp
  have hH2h : H2.IsHermitian := by
    rw [hH2, IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have : star (-Complex.I / 2) = Complex.I / 2 := by simp [Complex.conj_I]
    rw [this, ← neg_sub, smul_neg, ← neg_smul]
    congr 1
    ring
  have hH1t : H1.trace = 0 := by
    rw [hH1, trace_smul, trace_add, trace_conjTranspose, htr]
    simp
  have hH2t : H2.trace = 0 := by
    rw [hH2, trace_smul, trace_sub, trace_conjTranspose, htr]
    simp
  have e1 := coef horth hspan H1 hH1h hH1t
  have e2 := coef horth hspan H2 hH2h hH2t
  clear_value H1 H2 M'
  simp_rw [hTa]
  conv_rhs => rw [hdec, ← e1, ← e2]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (M' * T a).trace = (H1 * T a).trace + Complex.I * (H2 * T a).trace := by
    rw [hdec, add_mul, trace_add, smul_mul_assoc, trace_smul, smul_eq_mul]
  rw [this, smul_smul, ← add_smul]
  congr 1
  ring

theorem bil (hN : N ≠ 0) (horth : ∀ a b, (T a * T b).trace = delta a b / 2)
    (hspan : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → X.trace = 0 →
      ∃ c : Fin (N ^ 2 - 1) → ℝ, X = ∑ a, (c a : ℂ) • T a)
    (h0 : ∀ a, (T a).trace = 0) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a, (A * T a).trace * (B * T a).trace = ((A * B).trace - A.trace * B.trace / N) / 2 := by
  have e := congrArg (fun X => (B * X).trace) (coef_all hN horth hspan h0 A)
  simp only [Finset.mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul, mul_sub,
    trace_sub, mul_one] at e
  rw [trace_mul_comm B A] at e
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have : ∑ a, (A * T a).trace * (B * T a).trace =
      (∑ a, 2 * (A * T a).trace * (B * T a).trace) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [this, e]
  ring

theorem dsym (a b c : Fin (N ^ 2 - 1)) : d T a b c = 2 * (acomm (T b) (T c) * T a).trace := by
  unfold d acomm
  simp only [add_mul, trace_add]
  have h1 : (T b * T c * T a).trace = (T a * T b * T c).trace := trace_mul_cycle _ _ _
  have h2 : (T c * T b * T a).trace = (T b * T a * T c).trace := by
    rw [trace_mul_cycle, trace_mul_cycle]
  rw [h1, h2]

theorem tr3 (x y : Fin (N ^ 2 - 1) → ℂ) (C : Matrix (Fin N) (Fin N) ℂ) :
    ((∑ b, x b • T b) * (∑ c, y c • T c) * C).trace =
      ∑ b, ∑ c, x b * y c * (T b * T c * C).trace := by
  simp only [Finset.sum_mul, Finset.mul_sum, trace_sum, smul_mul_assoc, mul_smul_comm,
    trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem part1 (hN : N ≠ 0) (horth : ∀ a b, (T a * T b).trace = delta a b / 2)
    (hspan : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → X.trace = 0 →
      ∃ c : Fin (N ^ 2 - 1) → ℝ, X = ∑ a, (c a : ℂ) • T a)
    (h0 : ∀ a, (T a).trace = 0) (a b : Fin (N ^ 2 - 1)) :
    acomm (T a) (T b) = (delta a b / N) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ c, d T a b c • T c := by
  have e := coef_all hN horth hspan h0 (acomm (T a) (T b))
  have ht : (acomm (T a) (T b)).trace = delta a b := by
    unfold acomm
    rw [trace_add, trace_mul_comm (T b), horth]
    ring
  rw [ht] at e
  have : ∑ c, d T a b c • T c = ∑ c, (2 * (acomm (T a) (T b) * T c).trace) • T c := rfl
  rw [this, e]
  abel

theorem part2 (hN : N ≠ 0) (horth : ∀ a b, (T a * T b).trace = delta a b / 2)
    (hspan : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → X.trace = 0 →
      ∃ c : Fin (N ^ 2 - 1) → ℝ, X = ∑ a, (c a : ℂ) • T a)
    (h0 : ∀ a, (T a).trace = 0) (b c g h : Fin (N ^ 2 - 1)) :
    ∑ a, d T a b c * d T a g h =
      2 * (acomm (T b) (T c) * acomm (T g) (T h)).trace - 2 / N * delta b c * delta g h := by
  have ht : ∀ x y, (acomm (T x) (T y)).trace = delta x y := by
    intro x y
    unfold acomm
    rw [trace_add, trace_mul_comm (T y), horth]
    ring
  simp_rw [dsym]
  have e := bil hN horth hspan h0 (acomm (T b) (T c)) (acomm (T g) (T h))
  rw [ht, ht] at e
  have : ∑ a, 2 * (acomm (T b) (T c) * T a).trace * (2 * (acomm (T g) (T h) * T a).trace) =
      4 * ∑ a, (acomm (T b) (T c) * T a).trace * (acomm (T g) (T h) * T a).trace := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [this, e]
  ring

theorem F3gen (horth : ∀ a b, (T a * T b).trace = delta a b / 2)
    (hspan : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → X.trace = 0 →
      ∃ c : Fin (N ^ 2 - 1) → ℝ, X = ∑ a, (c a : ℂ) • T a)
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) (hH0 : H.trace = 0) (a : Fin (N ^ 2 - 1)) :
    ∑ b, ∑ c, (2 * (H * T b).trace) * (2 * (H * T c).trace) * d T a b c =
      4 * (H * H * T a).trace := by
  set v : Fin (N ^ 2 - 1) → ℂ := fun b => 2 * (H * T b).trace with hv
  have F1 : ∑ b, v b • T b = H := coef horth hspan H hH hH0
  show ∑ b, ∑ c, v b * v c * d T a b c = 4 * (H * H * T a).trace
  simp_rw [dsym, acomm, add_mul, trace_add, mul_add, Finset.sum_add_distrib]
  have e1 := tr3 (T := T) v v (T a)
  rw [F1] at e1
  have e2 : ∑ b, ∑ c, v b * v c * (2 * (T c * T b * T a).trace) =
      2 * ∑ c, ∑ b, v c * v b * (T c * T b * T a).trace := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have e3 : ∑ b, ∑ c, v b * v c * (2 * (T b * T c * T a).trace) =
      2 * ∑ b, ∑ c, v b * v c * (T b * T c * T a).trace := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e2, e3, ← e1]
  ring

theorem key2 (hN : N ≠ 0) (horth : ∀ a b, (T a * T b).trace = delta a b / 2)
    (hspan : ∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → X.trace = 0 →
      ∃ c : Fin (N ^ 2 - 1) → ℝ, X = ∑ a, (c a : ℂ) • T a)
    (h0 : ∀ a, (T a).trace = 0) (α β γ : ℂ)
    (hyp : ∀ b c g h, ∑ a, d T a b c * d T a g h =
      α * delta b c * delta g h + β * delta b g * delta c h + γ * delta b h * delta c g)
    (H K : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) (hH0 : H.trace = 0)
    (hK : K.IsHermitian) (hK0 : K.trace = 0) :
    8 * ((H * H * (K * K)).trace - (H * H).trace * (K * K).trace / N) =
      α * ((2 * (H * H).trace) * (2 * (K * K).trace)) +
        (β + γ) * ((2 * (H * K).trace) * (2 * (H * K).trace)) := by
  set v : Fin (N ^ 2 - 1) → ℂ := fun b => 2 * (H * T b).trace with hv
  set w : Fin (N ^ 2 - 1) → ℂ := fun b => 2 * (K * T b).trace with hw
  have G : ∀ A B : Matrix (Fin N) (Fin N) ℂ, A.trace = 0 →
      ∑ b, (2 * (A * T b).trace) * (2 * (B * T b).trace) = 2 * (A * B).trace := by
    intro A B hA
    have e := bil hN horth hspan h0 A B
    rw [hA] at e
    have : ∑ b, (2 * (A * T b).trace) * (2 * (B * T b).trace) =
        4 * ∑ a, (A * T a).trace * (B * T a).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [this, e]
    ring
  have Fvv : ∑ b, v b * v b = 2 * (H * H).trace := G H H hH0
  have Fww : ∑ b, w b * w b = 2 * (K * K).trace := G K K hK0
  have Fvw : ∑ b, v b * w b = 2 * (H * K).trace := G H K hH0
  have F3v : ∀ a, ∑ b, ∑ c, v b * v c * d T a b c = 4 * (H * H * T a).trace :=
    F3gen horth hspan H hH hH0
  have F3w : ∀ a, ∑ b, ∑ c, w b * w c * d T a b c = 4 * (K * K * T a).trace :=
    F3gen horth hspan K hK hK0
  set S := ∑ a, (∑ g, ∑ h, w g * w h * d T a g h) * (∑ b, ∑ c, v b * v c * d T a b c) with hS
  have S1 : S = 8 * ((H * H * (K * K)).trace - (H * H).trace * (K * K).trace / N) := by
    rw [hS]
    simp_rw [F3v, F3w]
    have e := bil hN horth hspan h0 (H * H) (K * K)
    have : ∑ a, 4 * (K * K * T a).trace * (4 * (H * H * T a).trace) =
        16 * ∑ a, (H * H * T a).trace * (K * K * T a).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [this, e]
    ring
  have S2 : S = ∑ b, ∑ c, ∑ g, ∑ h, v b * v c * w g * w h * ∑ a, d T a b c * d T a g h := by
    rw [hS]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have inner : ∀ b c, ∑ g, ∑ h, w g * w h * (α * delta b c * delta g h +
      β * delta b g * delta c h + γ * delta b h * delta c g) =
      α * delta b c * (∑ g, w g * w g) + (β + γ) * (w b * w c) := by
    intro b c
    simp only [delta, mul_add, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hbc : b = c
    · subst hbc
      simp only [if_true, ← Finset.sum_mul]
      ring
    · simp only [hbc, if_false, Finset.sum_const_zero]
      ring
  have S4 : S = ∑ b, ∑ c, v b * v c *
      (α * delta b c * (∑ g, w g * w g) + (β + γ) * (w b * w c)) := by
    rw [S2]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hyp]
    ring
  have S3 : S = α * ((∑ b, v b * v b) * (∑ b, w b * w b)) +
      (β + γ) * ((∑ b, v b * w b) * (∑ b, v b * w b)) := by
    rw [S4]
    simp only [delta, mul_add, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e1 : ∑ x, v x * v x * (α * ∑ g, w g * w g) =
        α * ((∑ b, v b * v b) * (∑ b, w b * w b)) := by
      rw [← Finset.sum_mul]
      ring
    have e2 : ∑ x, ∑ y, v x * v y * ((β + γ) * (w x * w y)) =
        (β + γ) * ((∑ b, v b * w b) * (∑ b, v b * w b)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [e1, e2]
  rw [← S1, S3, Fvv, Fww, Fvw]

end OMA.X_mo_308001

open OMA.X_mo_308001 in
theorem OMA.solution : type_of% @OMA.S_mo_308001.main := by
  intro N T hT
  obtain ⟨_, h0, horth, hspan⟩ := hT
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨fun a b => Subsingleton.elim _ _, fun b c g h => absurd b.isLt (by simp),
      fun h3 => by omega⟩
  have hN0 : N ≠ 0 := by omega
  refine ⟨part1 hN0 horth hspan h0, part2 hN0 horth hspan h0, fun h3 ⟨α, β, γ, hyp⟩ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = 3 + n := ⟨N - 3, by omega⟩
  set i0 : Fin (3 + n) := ⟨0, by omega⟩
  set i1 : Fin (3 + n) := ⟨1, by omega⟩
  set i2 : Fin (3 + n) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h10 := h01.symm
  have h20 := h02.symm
  have h21 := h12.symm
  set H : Matrix (Fin (3 + n)) (Fin (3 + n)) ℂ := Matrix.single i0 i0 1 - Matrix.single i1 i1 1
  set K : Matrix (Fin (3 + n)) (Fin (3 + n)) ℂ :=
    Matrix.single i0 i0 1 + Matrix.single i1 i1 1 - Matrix.single i2 i2 2
  set K' : Matrix (Fin (3 + n)) (Fin (3 + n)) ℂ := Matrix.single i0 i2 1 + Matrix.single i2 i0 1
  have hH : H.IsHermitian := by
    simp [H, Matrix.IsHermitian, Matrix.conjTranspose_single]
  have hK : K.IsHermitian := by
    simp [K, Matrix.IsHermitian, Matrix.conjTranspose_single]
  have hK' : K'.IsHermitian := by
    simp [K', Matrix.IsHermitian, Matrix.conjTranspose_single, add_comm]
  have tH : H.trace = 0 := by
    simp [H, Matrix.trace_single_eq_same]
  have tK : K.trace = 0 := by
    simp [K, Matrix.trace_single_eq_same]
    norm_num
  have tK' : K'.trace = 0 := by
    simp [K', Matrix.trace_single_eq_of_ne, h02, h20]
  have k1 := key2 hN0 horth hspan h0 α β γ hyp H K hH tH hK tK
  have k2 := key2 hN0 horth hspan h0 α β γ hyp H K' hH tH hK' tK'
  have a1 : (H * H * (K * K)).trace = 2 := by
    simp [H, K, add_mul, mul_add, sub_mul, mul_sub, h01, h02, h12, h10, h20, h21,
      Matrix.trace_single_eq_same]
    norm_num
  have a2 : (H * H).trace = 2 := by
    simp [H, add_mul, mul_add, sub_mul, mul_sub, h01, h10, Matrix.trace_single_eq_same]
    norm_num
  have a3 : (K * K).trace = 6 := by
    simp [K, add_mul, mul_add, sub_mul, mul_sub, h01, h02, h12, h10, h20, h21,
      Matrix.trace_single_eq_same]
    norm_num
  have a4 : (H * K).trace = 0 := by
    simp [H, K, add_mul, mul_add, sub_mul, mul_sub, h01, h02, h12, h10, h20, h21,
      Matrix.trace_single_eq_same]
  have b1 : (H * H * (K' * K')).trace = 1 := by
    simp [H, K', add_mul, mul_add, sub_mul, mul_sub, h01, h02, h12, h10, h20, h21,
      Matrix.trace_single_eq_same]
  have b3 : (K' * K').trace = 2 := by
    simp [K', add_mul, mul_add, h01, h02, h12, h10, h20, h21, Matrix.trace_single_eq_same]
    norm_num
  have b4 : (H * K').trace = 0 := by
    simp [H, K', add_mul, mul_add, sub_mul, mul_sub, h01, h02, h12, h10, h20, h21,
      Matrix.trace_single_eq_same, Matrix.trace_single_eq_of_ne]
  rw [a1, a2, a3, a4] at k1
  rw [b1, a2, b3, b4] at k2
  have : (-1 : ℂ) / 6 = 0 := by linear_combination k1 / 48 - k2 / 16
  norm_num at this
