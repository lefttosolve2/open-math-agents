import OMAStatements.S_mo_434449

namespace OMA.P_mo_434449

open OMA.S_mo_434449
open scoped ENNReal

private lemma selfAdjoint_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (x y : H) :
    inner ℝ (T x) y = inner ℝ x (T y) := by
  have hadj : ContinuousLinearMap.adjoint T = T := hT
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]

private lemma pos_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H} (hpos : ∀ x : H, x ≠ 0 → 0 < inner ℝ (A x) x) (x : H) :
    0 ≤ inner ℝ (A x) x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · exact le_of_lt (hpos x hx)

private lemma pos_eq_zero_of_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →L[ℝ] H}
    (hpos : ∀ x : H, x ≠ 0 → 0 < inner ℝ (A x) x) {x : H}
    (h0 : inner ℝ (A x) x = 0) : x = 0 := by
  by_contra hx
  exact (ne_of_gt (hpos x hx)) h0

private lemma hansen_resolvent_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A A_inv P PAP_inv : H →L[ℝ] H)
    (hAsa : IsSelfAdjoint A)
    (hApos : ∀ x : H, x ≠ 0 → 0 < inner ℝ (A x) x)
    (hPsa : IsSelfAdjoint P)
    (hPidem : P * P = P)
    (hAinv : A * A_inv = 1)
    (hLP : P * PAP_inv = PAP_inv)
    (hRP : PAP_inv * P = PAP_inv)
    (hPAP : (P * A * P) * PAP_inv = P) :
    (∀ u : H,
      inner ℝ (A (A_inv (P u) - PAP_inv (P u))) (A_inv (P u) - PAP_inv (P u)) =
        inner ℝ (A_inv (P u)) (P u) - inner ℝ (PAP_inv (P u)) (P u)) ∧
    (∀ u : H, inner ℝ (PAP_inv (P u)) (P u) ≤ inner ℝ (A_inv (P u)) (P u)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ u : H,
      inner ℝ ((P - t • (P * A_inv * P)) u) u ≤ inner ℝ ((P - t • PAP_inv) u) u) ∧
    ((∀ u : H, inner ℝ (PAP_inv (P u)) (P u) = inner ℝ (A_inv (P u)) (P u)) ↔
      P * A = A * P) := by
  have hdiff : ∀ u : H,
      inner ℝ (A (A_inv (P u) - PAP_inv (P u))) (A_inv (P u) - PAP_inv (P u)) =
        inner ℝ (A_inv (P u)) (P u) - inner ℝ (PAP_inv (P u)) (P u) := by
    intro u
    set x : H := P u
    set z : H := A_inv x
    set y : H := PAP_inv x
    have hAz : A z = x := congrArg (fun T => T x) hAinv
    have hPy : P y = y := congrArg (fun T => T x) hLP
    have hPAy : P (A y) = x := by
      have h1 : ((P * A * P) * PAP_inv) (P u) = P (P u) :=
        congrArg (fun T => T (P u)) hPAP
      have hPPu : P (P u) = x := congrArg (fun T => T u) hPidem
      change P (A (P y)) = P (P u) at h1
      rw [hPy, hPPu] at h1
      exact h1
    have h1 : inner ℝ (A z) z = inner ℝ z x := by
      rw [hAz, real_inner_comm]
    have h2 : inner ℝ (A z) y = inner ℝ y x := by
      rw [hAz, real_inner_comm]
    have h3 : inner ℝ (A y) z = inner ℝ y x := by
      rw [selfAdjoint_inner hAsa, hAz]
    have h4 : inner ℝ (A y) y = inner ℝ y x := by
      calc inner ℝ (A y) y = inner ℝ (A y) (P y) := by rw [hPy]
        _ = inner ℝ (P (A y)) y := (selfAdjoint_inner hPsa _ _).symm
        _ = inner ℝ y x := by rw [hPAy, real_inner_comm]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4]
    ring
  have hineq : ∀ u : H, inner ℝ (PAP_inv (P u)) (P u) ≤ inner ℝ (A_inv (P u)) (P u) := by
    intro u
    have hnn := pos_nonneg hApos (A_inv (P u) - PAP_inv (P u))
    rw [hdiff u] at hnn
    linarith
  have hft : ∀ t : ℝ, 0 ≤ t → ∀ u : H,
      inner ℝ ((P - t • (P * A_inv * P)) u) u ≤ inner ℝ ((P - t • PAP_inv) u) u := by
    intro t ht u
    have h1 : inner ℝ ((P - t • (P * A_inv * P)) u) u =
        inner ℝ (P u) u - t * inner ℝ (A_inv (P u)) (P u) := by
      change inner ℝ (P u - t • P (A_inv (P u))) u = _
      rw [inner_sub_left, real_inner_smul_left, selfAdjoint_inner hPsa (A_inv (P u)) u]
    have h2 : inner ℝ ((P - t • PAP_inv) u) u =
        inner ℝ (P u) u - t * inner ℝ (PAP_inv (P u)) (P u) := by
      change inner ℝ (P u - t • PAP_inv u) u = _
      have hPAPu : PAP_inv u = P (PAP_inv (P u)) := by
        have hL : P (PAP_inv (P u)) = PAP_inv (P u) := congrArg (fun T => T (P u)) hLP
        have hR : PAP_inv (P u) = PAP_inv u := congrArg (fun T => T u) hRP
        rw [hL, hR]
      rw [hPAPu, inner_sub_left, real_inner_smul_left, selfAdjoint_inner hPsa (PAP_inv (P u)) u]
    rw [h1, h2]
    have := hineq u
    nlinarith
  have hrig : (∀ u : H, inner ℝ (PAP_inv (P u)) (P u) = inner ℝ (A_inv (P u)) (P u)) ↔
      P * A = A * P := by
    constructor
    · intro heq
      have hinv_eq : ∀ u : H, A_inv (P u) = PAP_inv (P u) := by
        intro u
        have h0 : inner ℝ (A (A_inv (P u) - PAP_inv (P u))) (A_inv (P u) - PAP_inv (P u)) = 0 := by
          rw [hdiff u, heq u, sub_self]
        exact sub_eq_zero.mp (pos_eq_zero_of_inner_eq_zero hApos h0)
      have hPAP_eq : P * A * P = A * P := by
        ext v
        set y : H := P v
        set d : H := PAP_inv (P (A y)) - y
        have hPy : P y = y := congrArg (fun T => T v) hPidem
        have hPd : P d = d := by
          change P (PAP_inv (P (A y)) - y) = PAP_inv (P (A y)) - y
          have hL : P (PAP_inv (P (A y))) = PAP_inv (P (A y)) :=
            congrArg (fun T => T (P (A y))) hLP
          rw [map_sub, hL, hPy]
        have hPAd : P (A d) = 0 := by
          change P (A (PAP_inv (P (A y)) - y)) = 0
          rw [map_sub, map_sub]
          have h1 : P (A (PAP_inv (P (A y)))) = P (A y) := by
            have h := congrArg (fun T => T (A y)) hPAP
            change P (A (P (PAP_inv (A y)))) = P (A y) at h
            have hR : PAP_inv (P (A y)) = PAP_inv (A y) := congrArg (fun T => T (A y)) hRP
            have hL : P (PAP_inv (A y)) = PAP_inv (A y) := congrArg (fun T => T (A y)) hLP
            rw [hR, ← hL]
            exact h
          rw [h1, sub_self]
        have hd0 : d = 0 := by
          apply pos_eq_zero_of_inner_eq_zero hApos
          calc inner ℝ (A d) d = inner ℝ (A d) (P d) := by rw [hPd]
            _ = inner ℝ (P (A d)) d := (selfAdjoint_inner hPsa _ _).symm
            _ = 0 := by rw [hPAd, inner_zero_left]
        have hPAPy : PAP_inv (P (A y)) = y := sub_eq_zero.mp hd0
        have hAinv_y : A_inv (P (A y)) = y := (hinv_eq (A y)).trans hPAPy
        have hAy : P (A y) = A y := by
          have h1 : A (A_inv (P (A y))) = P (A y) := congrArg (fun T => T (P (A y))) hAinv
          rw [hAinv_y] at h1
          exact h1.symm
        exact hAy
      have hstar : star (P * A * P) = star (A * P) := congrArg star hPAP_eq
      have hPstar : star P = P := hPsa
      have hAstar : star A = A := hAsa
      simp only [star_mul, hPstar, hAstar, mul_assoc] at hstar
      rw [← mul_assoc] at hstar
      exact hstar.symm.trans hPAP_eq
    · intro hcomm u
      set w : H := A_inv (P u) - PAP_inv (P u)
      have hAw : A w = 0 := by
        change A (A_inv (P u) - PAP_inv (P u)) = 0
        rw [map_sub]
        have h1 : A (A_inv (P u)) = P u := congrArg (fun T => T (P u)) hAinv
        have h2 : A (PAP_inv (P u)) = P u := by
          have hPy : P (PAP_inv (P u)) = PAP_inv (P u) := congrArg (fun T => T (P u)) hLP
          have h3 : (P * A * P) (PAP_inv (P u)) = P (P u) := congrArg (fun T => T (P u)) hPAP
          have hPPu : P (P u) = P u := congrArg (fun T => T u) hPidem
          have hcomm' : P * A * P = A * P := by
            rw [hcomm, mul_assoc, hPidem]
          rw [hcomm'] at h3
          change A (P (PAP_inv (P u))) = P (P u) at h3
          rw [hPy, hPPu] at h3
          exact h3
        rw [h1, h2, sub_self]
      have hw0 : w = 0 := by
        apply pos_eq_zero_of_inner_eq_zero hApos
        rw [hAw, inner_zero_left]
      have heq : A_inv (P u) = PAP_inv (P u) := sub_eq_zero.mp hw0
      rw [heq]
  exact ⟨hdiff, hineq, hft, hrig⟩

private lemma matToEnd2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (x : H2) (i : Fin 2) :
    matToEnd2 M x i = M i 0 * x 0 + M i 1 * x 1 := by
  change Matrix.mulVec M (fun j => x j) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma matToEnd2_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    matToEnd2 M * matToEnd2 N = matToEnd2 (M * N) := by
  ext x i
  change matToEnd2 M (matToEnd2 N x) i = matToEnd2 (M * N) x i
  simp only [matToEnd2_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma matToEnd2_one : matToEnd2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext x i
  fin_cases i <;> simp [matToEnd2_apply]

private lemma matToEnd2_isSelfAdjoint (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M 0 1 = M 1 0) :
    IsSelfAdjoint (matToEnd2 M) := by
  change ContinuousLinearMap.adjoint (matToEnd2 M) = matToEnd2 M
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    matToEnd2_apply, hM]
  ring

private lemma concrete_2d_witness :
    IsSelfAdjoint opB2 ∧
      (∀ x : H2, x ≠ 0 → 0 < inner ℝ (opB2 x) x) ∧
      IsSelfAdjoint opP2 ∧
      opP2 * opP2 = opP2 ∧
      opB2 * opB2Inv = 1 ∧
      opP2 * opPBP2Inv = opPBP2Inv ∧
      opPBP2Inv * opP2 = opPBP2Inv ∧
      (opP2 * opB2 * opP2) * opPBP2Inv = opP2 ∧
      inner ℝ (opPBP2Inv (opP2 e0)) (opP2 e0) = 1 / 2 ∧
      inner ℝ (opB2Inv (opP2 e0)) (opP2 e0) = 2 / 3 ∧
      inner ℝ (opPBP2Inv (opP2 e0)) (opP2 e0) < inner ℝ (opB2Inv (opP2 e0)) (opP2 e0) ∧
      opP2 * opB2 ≠ opB2 * opP2 := by
  have hBsa : IsSelfAdjoint opB2 := matToEnd2_isSelfAdjoint _ (by norm_num)
  have hBpos : ∀ x : H2, x ≠ 0 → 0 < inner ℝ (opB2 x) x := by
    intro x hx
    have hval : inner ℝ (opB2 x) x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        opB2, matToEnd2_apply]
      norm_num
      ring
    rw [hval]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hPsa : IsSelfAdjoint opP2 := matToEnd2_isSelfAdjoint _ (by norm_num)
  have hPidem : opP2 * opP2 = opP2 := by
    simp only [opP2, matToEnd2_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hBinv : opB2 * opB2Inv = 1 := by
    rw [opB2, opB2Inv, matToEnd2_mul, ← matToEnd2_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLP : opP2 * opPBP2Inv = opPBP2Inv := by
    simp only [opP2, opPBP2Inv, matToEnd2_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hRP : opPBP2Inv * opP2 = opPBP2Inv := by
    simp only [opP2, opPBP2Inv, matToEnd2_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hPAP : (opP2 * opB2 * opP2) * opPBP2Inv = opP2 := by
    simp only [opP2, opB2, opPBP2Inv, matToEnd2_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have he0_0 : e0 0 = 1 := rfl
  have he0_1 : e0 1 = 0 := rfl
  have hv1 : inner ℝ (opPBP2Inv (opP2 e0)) (opP2 e0) = 1 / 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      opPBP2Inv, opP2, matToEnd2_apply, he0_0, he0_1]
    norm_num
  have hv2 : inner ℝ (opB2Inv (opP2 e0)) (opP2 e0) = 2 / 3 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      opB2Inv, opP2, matToEnd2_apply, he0_0, he0_1]
    norm_num
  have hlt : inner ℝ (opPBP2Inv (opP2 e0)) (opP2 e0) < inner ℝ (opB2Inv (opP2 e0)) (opP2 e0) := by
    rw [hv1, hv2]
    norm_num
  have hnc : opP2 * opB2 ≠ opB2 * opP2 := by
    intro hcomm
    have hval := congrArg (fun T : H2 →L[ℝ] H2 => T e0 1) hcomm
    change opP2 (opB2 e0) 1 = opB2 (opP2 e0) 1 at hval
    simp only [opP2, opB2, matToEnd2_apply, he0_0, he0_1] at hval
    norm_num at hval
  exact ⟨hBsa, hBpos, hPsa, hPidem, hBinv, hLP, hRP, hPAP, hv1, hv2, hlt, hnc⟩

end OMA.P_mo_434449

theorem OMA.solution : type_of% @OMA.S_mo_434449.main := by
  refine ⟨?_, ?_, OMA.P_mo_434449.concrete_2d_witness⟩
  · intro H _ _ _ A A_inv P PAP_inv hAsa hApos hPsa hPidem hAinv hLP hRP hPAP
    exact OMA.P_mo_434449.hansen_resolvent_core A A_inv P PAP_inv
      hAsa hApos hPsa hPidem hAinv hLP hRP hPAP
  · intro H Ω _ _ _ _ μ w c hc P hPsa hPidem A A_inv PAP_inv hAsa hApos hAinv hLP hRP hPAP
    dsimp only
    have hform : ∀ u : H,
        (∫⁻ ω, w ω * ENNReal.ofReal (inner ℝ (P u) (P u) - c ω * inner ℝ (A_inv ω (P u)) (P u)) ∂μ) ≤
        (∫⁻ ω, w ω * ENNReal.ofReal (inner ℝ (P u) (P u) - c ω * inner ℝ (PAP_inv ω (P u)) (P u)) ∂μ) := by
      intro u
      refine MeasureTheory.lintegral_mono fun ω => ?_
      have hcore := (OMA.P_mo_434449.hansen_resolvent_core (A ω) (A_inv ω) P (PAP_inv ω)
        (hAsa ω) (hApos ω) hPsa hPidem (hAinv ω) (hLP ω) (hRP ω) (hPAP ω)).2.1 u
      have hreal : inner ℝ (P u) (P u) - c ω * inner ℝ (A_inv ω (P u)) (P u) ≤
          inner ℝ (P u) (P u) - c ω * inner ℝ (PAP_inv ω (P u)) (P u) := by
        have := hc ω
        nlinarith
      gcongr
    refine ⟨hform, fun u hu => lt_of_le_of_lt (hform u) hu⟩
