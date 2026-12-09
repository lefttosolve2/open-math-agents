import OMAStatements.S_mo_422918

namespace MO422918Proof

open OMA.S_mo_422918 MvPolynomial

section PolyDecomp

variable {k : Type*} [CommRing k]

private lemma mvpoly2_decomp (f : MvPolynomial (Fin 2) k) :
    ∃ p r : MvPolynomial (Fin 2) k, f = C (eval 0 f) + X 0 * p + X 1 * r := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, 0, ?_⟩
    simp
  | add f g ihf ihg =>
    rcases ihf with ⟨pf, rf, hf⟩
    rcases ihg with ⟨pg, rg, hg⟩
    refine ⟨pf + pg, rf + rg, ?_⟩
    rw [map_add, map_add]
    calc f + g = (C (eval 0 f) + X 0 * pf + X 1 * rf) +
            (C (eval 0 g) + X 0 * pg + X 1 * rg) := by rw [← hf, ← hg]
      _ = C (eval 0 f) + C (eval 0 g) + X 0 * (pf + pg) + X 1 * (rf + rg) := by ring
  | mul_X f i _ =>
    fin_cases i
    · refine ⟨f, 0, ?_⟩
      simp [mul_comm]
    · refine ⟨0, f, ?_⟩
      simp [mul_comm]

private lemma eval_zero_pderiv_of_decomp {f p r : MvPolynomial (Fin 2) k}
    (h : f = C (eval 0 f) + X 0 * p + X 1 * r) :
    eval 0 (pderiv 0 f) = eval 0 p ∧ eval 0 (pderiv 1 f) = eval 0 r := by
  constructor
  · conv_lhs => rw [h]
    simp [map_add, map_mul, pderiv_X]
  · conv_lhs => rw [h]
    simp [map_add, map_mul, pderiv_X]

private lemma liftBase_add (f g : MvPolynomial (Fin 2) k) :
    ConicBundleLocal.liftBase (f + g) =
      ConicBundleLocal.liftBase f + ConicBundleLocal.liftBase g :=
  map_add _ f g

private lemma liftBase_mul (f g : MvPolynomial (Fin 2) k) :
    ConicBundleLocal.liftBase (f * g) =
      ConicBundleLocal.liftBase f * ConicBundleLocal.liftBase g :=
  map_mul _ f g

private lemma liftBase_C (a : k) :
    ConicBundleLocal.liftBase (C a) = C a := by
  simp [ConicBundleLocal.liftBase]

private lemma liftBase_one :
    ConicBundleLocal.liftBase (1 : MvPolynomial (Fin 2) k) = 1 :=
  map_one _

private lemma liftBase_zero :
    ConicBundleLocal.liftBase (0 : MvPolynomial (Fin 2) k) = 0 :=
  map_zero _

private lemma liftBase_X0 :
    ConicBundleLocal.liftBase (X (0 : Fin 2) : MvPolynomial (Fin 2) k) = X 3 := by
  simp [ConicBundleLocal.liftBase]

private lemma liftBase_X1 :
    ConicBundleLocal.liftBase (X (1 : Fin 2) : MvPolynomial (Fin 2) k) = X 4 := by
  simp [ConicBundleLocal.liftBase]

private lemma eval_aeval_eq {σ τ : Type*} (g : σ → MvPolynomial τ k) (a : τ → k)
    (f : MvPolynomial σ k) :
    eval a (aeval g f) = eval (fun i => eval a (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ihp => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ihp]

private lemma eval_liftBase (f : MvPolynomial (Fin 2) k) (x y z s t : k) :
    eval ![x, y, z, s, t] (ConicBundleLocal.liftBase f) = eval ![s, t] f := by
  unfold ConicBundleLocal.liftBase
  rw [eval_aeval_eq]
  have hfn : (fun i : Fin 2 => eval ![x, y, z, s, t] (![X (3 : Fin 5), X (4 : Fin 5)] i)) =
      ![s, t] := by
    ext i; fin_cases i <;> simp
  rw [hfn]

private noncomputable def q1 (B : ConicBundleLocal k) (y z : k) : k :=
  eval 0 (pderiv 0 B.cYY) * y ^ 2 +
  eval 0 (pderiv 0 B.cYZ) * y * z +
  eval 0 (pderiv 0 B.cZZ) * z ^ 2

private noncomputable def q2 (B : ConicBundleLocal k) (y z : k) : k :=
  eval 0 (pderiv 1 B.cYY) * y ^ 2 +
  eval 0 (pderiv 1 B.cYZ) * y * z +
  eval 0 (pderiv 1 B.cZZ) * z ^ 2

private lemma poly_decomp (B : ConicBundleLocal k) (hF : B.HasDoubleLineFiber) :
    ∃ P R : MvPolynomial (Fin 5) k,
      B.poly = X 0 ^ 2 + X 3 * P + X 4 * R ∧
      (∀ y z : k, eval ![0, y, z, 0, 0] P = q1 B y z) ∧
      (∀ y z : k, eval ![0, y, z, 0, 0] R = q2 B y z) := by
  rcases hF with ⟨hXX, hXY, hXZ, hYY, hYZ, hZZ⟩
  obtain ⟨pXX, rXX, eXX⟩ := mvpoly2_decomp B.cXX
  obtain ⟨pXY, rXY, eXY⟩ := mvpoly2_decomp B.cXY
  obtain ⟨pXZ, rXZ, eXZ⟩ := mvpoly2_decomp B.cXZ
  obtain ⟨pYY, rYY, eYY⟩ := mvpoly2_decomp B.cYY
  obtain ⟨pYZ, rYZ, eYZ⟩ := mvpoly2_decomp B.cYZ
  obtain ⟨pZZ, rZZ, eZZ⟩ := mvpoly2_decomp B.cZZ
  have dYY := eval_zero_pderiv_of_decomp eYY
  have dYZ := eval_zero_pderiv_of_decomp eYZ
  have dZZ := eval_zero_pderiv_of_decomp eZZ
  let P : MvPolynomial (Fin 5) k :=
    ConicBundleLocal.liftBase pXX * X 0 ^ 2 +
    ConicBundleLocal.liftBase pXY * X 0 * X 1 +
    ConicBundleLocal.liftBase pXZ * X 0 * X 2 +
    ConicBundleLocal.liftBase pYY * X 1 ^ 2 +
    ConicBundleLocal.liftBase pYZ * X 1 * X 2 +
    ConicBundleLocal.liftBase pZZ * X 2 ^ 2
  let R : MvPolynomial (Fin 5) k :=
    ConicBundleLocal.liftBase rXX * X 0 ^ 2 +
    ConicBundleLocal.liftBase rXY * X 0 * X 1 +
    ConicBundleLocal.liftBase rXZ * X 0 * X 2 +
    ConicBundleLocal.liftBase rYY * X 1 ^ 2 +
    ConicBundleLocal.liftBase rYZ * X 1 * X 2 +
    ConicBundleLocal.liftBase rZZ * X 2 ^ 2
  refine ⟨P, R, ?_, ?_, ?_⟩
  · unfold ConicBundleLocal.poly
    rw [eXX, eXY, eXZ, eYY, eYZ, eZZ, hXX, hXY, hXZ, hYY, hYZ, hZZ]
    simp only [liftBase_add, liftBase_mul, liftBase_one, liftBase_zero,
      liftBase_X0, liftBase_X1, map_one, map_zero, P, R]
    ring
  · intro y z
    have hz : (![0, 0] : Fin 2 → k) = 0 := by ext i; fin_cases i <;> rfl
    simp only [P, map_add, map_mul, map_pow, eval_X, eval_liftBase]
    rw [hz, ← dYY.1, ← dYZ.1, ← dZZ.1]
    simp [q1]
  · intro y z
    have hz : (![0, 0] : Fin 2 → k) = 0 := by ext i; fin_cases i <;> rfl
    simp only [R, map_add, map_mul, map_pow, eval_X, eval_liftBase]
    rw [hz, ← dYY.2, ← dYZ.2, ← dZZ.2]
    simp [q2]

private lemma pderiv_poly_at_fiber (B : ConicBundleLocal k) (hF : B.HasDoubleLineFiber)
    (y z : k) :
    eval ![0, y, z, 0, 0] (pderiv 0 B.poly) = 0 ∧
    eval ![0, y, z, 0, 0] (pderiv 1 B.poly) = 0 ∧
    eval ![0, y, z, 0, 0] (pderiv 2 B.poly) = 0 ∧
    eval ![0, y, z, 0, 0] (pderiv 3 B.poly) = q1 B y z ∧
    eval ![0, y, z, 0, 0] (pderiv 4 B.poly) = q2 B y z := by
  obtain ⟨P, R, hQ, hP, hR⟩ := poly_decomp B hF
  rw [hQ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [map_add, map_mul, pderiv_X, hP, hR, pow_two]

private lemma isSmoothAlongFiber_iff (B : ConicBundleLocal k) (hF : B.HasDoubleLineFiber) :
    B.IsSmoothAlongFiber ↔ ∀ y z : k, (y ≠ 0 ∨ z ≠ 0) → q1 B y z ≠ 0 ∨ q2 B y z ≠ 0 := by
  constructor
  · intro hS y z hyz
    obtain ⟨i, hi⟩ := hS y z hyz
    obtain ⟨h0, h1, h2, h3, h4⟩ := pderiv_poly_at_fiber B hF y z
    fin_cases i
    · exact absurd h0 hi
    · exact absurd h1 hi
    · exact absurd h2 hi
    · exact Or.inl (h3 ▸ hi)
    · exact Or.inr (h4 ▸ hi)
  · intro h y z hyz
    obtain ⟨_, _, _, h3, h4⟩ := pderiv_poly_at_fiber B hF y z
    rcases h y z hyz with hq1 | hq2
    · exact ⟨3, h3.symm ▸ hq1⟩
    · exact ⟨4, h4.symm ▸ hq2⟩

private lemma pderiv_blowupChartS_at_exc (B : ConicBundleLocal k) (hF : B.HasDoubleLineFiber)
    (y z τ : k) :
    eval ![0, y, z, 0, τ] (pderiv 0 B.blowupChartS) = 0 ∧
    eval ![0, y, z, 0, τ] (pderiv 1 B.blowupChartS) = 0 ∧
    eval ![0, y, z, 0, τ] (pderiv 2 B.blowupChartS) = 0 ∧
    eval ![0, y, z, 0, τ] (pderiv 3 B.blowupChartS) = q1 B y z + τ * q2 B y z ∧
    eval ![0, y, z, 0, τ] (pderiv 4 B.blowupChartS) = 0 := by
  obtain ⟨P, R, hQ, hP, hR⟩ := poly_decomp B hF
  let φ : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
    MvPolynomial.aeval ![X (0 : Fin 5), X 1, X 2, X 3, X 3 * X 4]
  have hBS : B.blowupChartS = X 0 ^ 2 + X 3 * (φ P + X 4 * φ R) := by
    unfold ConicBundleLocal.blowupChartS
    change φ B.poly = _
    rw [hQ]
    simp only [map_add, map_mul, map_pow, φ, aeval_X, Matrix.cons_val_zero, Matrix.cons_val]
    ring
  have hev : ∀ F : MvPolynomial (Fin 5) k,
      eval ![0, y, z, 0, τ] (φ F) = eval ![0, y, z, 0, 0] F := by
    intro F
    simp only [φ, eval_aeval_eq]
    have hfn : (fun i : Fin 5 =>
        eval ![0, y, z, 0, τ] (![X (0 : Fin 5), X 1, X 2, X 3, X 3 * X 4] i)) =
        ![0, y, z, 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [hfn]
  rw [hBS]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [map_add, map_mul, pderiv_X, pow_two, hev, hP, hR]

private lemma pderiv_blowupChartT_at_exc (B : ConicBundleLocal k) (hF : B.HasDoubleLineFiber)
    (y z σ : k) :
    eval ![0, y, z, 0, σ] (pderiv 0 B.blowupChartT) = 0 ∧
    eval ![0, y, z, 0, σ] (pderiv 1 B.blowupChartT) = 0 ∧
    eval ![0, y, z, 0, σ] (pderiv 2 B.blowupChartT) = 0 ∧
    eval ![0, y, z, 0, σ] (pderiv 3 B.blowupChartT) = σ * q1 B y z + q2 B y z ∧
    eval ![0, y, z, 0, σ] (pderiv 4 B.blowupChartT) = 0 := by
  obtain ⟨P, R, hQ, hP, hR⟩ := poly_decomp B hF
  let ψ : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
    MvPolynomial.aeval ![X (0 : Fin 5), X 1, X 2, X 3 * X 4, X 3]
  have hBT : B.blowupChartT = X 0 ^ 2 + X 3 * (X 4 * ψ P + ψ R) := by
    unfold ConicBundleLocal.blowupChartT
    change ψ B.poly = _
    rw [hQ]
    simp only [map_add, map_mul, map_pow, ψ, aeval_X, Matrix.cons_val_zero, Matrix.cons_val]
    ring
  have hev : ∀ F : MvPolynomial (Fin 5) k,
      eval ![0, y, z, 0, σ] (ψ F) = eval ![0, y, z, 0, 0] F := by
    intro F
    simp only [ψ, eval_aeval_eq]
    have hfn : (fun i : Fin 5 =>
        eval ![0, y, z, 0, σ] (![X (0 : Fin 5), X 1, X 2, X 3 * X 4, X 3] i)) =
        ![0, y, z, 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [hfn]
  rw [hBT]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [map_add, map_mul, pderiv_X, pow_two, hev, hP, hR]

private lemma affChart_decomp (B : ConicBundleLocal k) (hF : B.HasDoubleLineFiber)
    (useZ : Bool) :
    ∃ P R : MvPolynomial (Fin 4) k,
      B.affChart useZ = X 0 ^ 2 + X 2 * P + X 3 * R ∧
      (∀ w : k, eval ![0, w, 0, 0] P = if useZ then q1 B w 1 else q1 B 1 w) ∧
      (∀ w : k, eval ![0, w, 0, 0] R = if useZ then q2 B w 1 else q2 B 1 w) := by
  obtain ⟨P5, R5, hQ, hP, hR⟩ := poly_decomp B hF
  cases useZ
  · let χ : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 4) k :=
      MvPolynomial.aeval ![X (0 : Fin 4), 1, X 1, X 2, X 3]
    have hev : ∀ F : MvPolynomial (Fin 5) k, ∀ w : k,
        eval ![0, w, 0, 0] (χ F) = eval ![0, 1, w, 0, 0] F := by
      intro F w
      simp only [χ, eval_aeval_eq]
      have hfn : (fun i : Fin 5 =>
          eval ![0, w, 0, 0] (![X (0 : Fin 4), 1, X 1, X 2, X 3] i)) =
          ![0, 1, w, 0, 0] := by
        ext i; fin_cases i <;> simp
      rw [hfn]
    refine ⟨χ P5, χ R5, ?_, ?_, ?_⟩
    · simp only [ConicBundleLocal.affChart, Bool.false_eq_true, ↓reduceIte]
      change χ B.poly = _
      rw [hQ]
      simp [χ]
    · intro w; simp [hev, hP]
    · intro w; simp [hev, hR]
  · let χ : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 4) k :=
      MvPolynomial.aeval ![X (0 : Fin 4), X 1, 1, X 2, X 3]
    have hev : ∀ F : MvPolynomial (Fin 5) k, ∀ w : k,
        eval ![0, w, 0, 0] (χ F) = eval ![0, w, 1, 0, 0] F := by
      intro F w
      simp only [χ, eval_aeval_eq]
      have hfn : (fun i : Fin 5 =>
          eval ![0, w, 0, 0] (![X (0 : Fin 4), X 1, 1, X 2, X 3] i)) =
          ![0, w, 1, 0, 0] := by
        ext i; fin_cases i <;> simp
      rw [hfn]
    refine ⟨χ P5, χ R5, ?_, ?_, ?_⟩
    · simp only [ConicBundleLocal.affChart, ↓reduceIte]
      change χ B.poly = _
      rw [hQ]
      simp [χ]
    · intro w; simp [hev, hP]
    · intro w; simp [hev, hR]

end PolyDecomp

section FieldGeometry

variable {k : Type*} [Field k]

private lemma fin2_ne_zero_iff (v : Fin 2 → k) : v ≠ 0 ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  constructor
  · intro hv
    by_contra h
    push Not at h
    apply hv
    ext i; fin_cases i
    · exact h.1
    · exact h.2
  · rintro (h0 | h1) hv
    · exact h0 (congrFun hv 0)
    · exact h1 (congrFun hv 1)

private lemma mk_eq_mk_iff_det (v w : Fin 2 → k) (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk k v hv = Projectivization.mk k w hw ↔ v 0 * w 1 = v 1 * w 0 := by
  rw [Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    have h0 : (a : k) * w 0 = v 0 := congrFun ha 0
    have h1 : (a : k) * w 1 = v 1 := congrFun ha 1
    rw [← h0, ← h1]; ring
  · intro hdet
    rcases (fin2_ne_zero_iff w).mp hw with hw0 | hw1
    · have hv0 : v 0 ≠ 0 := by
        intro hv0
        have : v 1 * w 0 = 0 := by rw [← hdet, hv0, zero_mul]
        have hv1 : v 1 = 0 := (mul_eq_zero.mp this).resolve_right hw0
        exact hv (by ext i; fin_cases i <;> assumption)
      refine ⟨Units.mk0 (v 0 / w 0) (div_ne_zero hv0 hw0), ?_⟩
      ext i; fin_cases i
      · change (v 0 / w 0) * w 0 = v 0
        exact div_mul_cancel₀ _ hw0
      · change (v 0 / w 0) * w 1 = v 1
        rw [div_mul_eq_mul_div, hdet, mul_div_cancel_right₀ _ hw0]
    · have hv1 : v 1 ≠ 0 := by
        intro hv1
        have : v 0 * w 1 = 0 := by rw [hdet, hv1, zero_mul]
        have hv0 : v 0 = 0 := (mul_eq_zero.mp this).resolve_right hw1
        exact hv (by ext i; fin_cases i <;> assumption)
      refine ⟨Units.mk0 (v 1 / w 1) (div_ne_zero hv1 hw1), ?_⟩
      ext i; fin_cases i
      · change (v 1 / w 1) * w 0 = v 0
        rw [div_mul_eq_mul_div, ← hdet, mul_div_cancel_right₀ _ hw1]
      · change (v 1 / w 1) * w 1 = v 1
        exact div_mul_cancel₀ _ hw1

private lemma q1_smul (B : ConicBundleLocal k) (c y z : k) :
    q1 B (c * y) (c * z) = c ^ 2 * q1 B y z := by
  simp only [q1]; ring

private lemma q2_smul (B : ConicBundleLocal k) (c y z : k) :
    q2 B (c * y) (c * z) = c ^ 2 * q2 B y z := by
  simp only [q2]; ring

private lemma isSingOnExceptional_mk_iff (B : ConicBundleLocal k) (hF : B.HasDoubleLineFiber)
    (v w : Fin 2 → k) (hv : v ≠ 0) (hw : w ≠ 0) :
    B.IsSingOnExceptional (Projectivization.mk k v hv) (Projectivization.mk k w hw) ↔
      w 0 * q1 B (v 0) (v 1) + w 1 * q2 B (v 0) (v 1) = 0 := by
  constructor
  · rintro ⟨v', w', hv', hw', hp, hq, hS, hT⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k v v' hv hv').mp hp
    obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff k w w' hw hw').mp hq
    have hv0 : v 0 = (a : k) * v' 0 := (congrFun ha 0).symm
    have hv1 : v 1 = (a : k) * v' 1 := (congrFun ha 1).symm
    have hw0 : w 0 = (b : k) * w' 0 := (congrFun hb 0).symm
    have hw1 : w 1 = (b : k) * w' 1 := (congrFun hb 1).symm
    have hprime : w' 0 * q1 B (v' 0) (v' 1) + w' 1 * q2 B (v' 0) (v' 1) = 0 := by
      rcases (fin2_ne_zero_iff w').mp hw' with hw'0 | hw'1
      · have h3 := (pderiv_blowupChartS_at_exc B hF (v' 0) (v' 1) (w' 1 / w' 0)).2.2.2.1
        have hzero : q1 B (v' 0) (v' 1) + (w' 1 / w' 0) * q2 B (v' 0) (v' 1) = 0 :=
          h3.symm.trans (hS hw'0 3)
        have hmul := congrArg (fun x => w' 0 * x) hzero
        rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hw'0] at hmul
        exact hmul
      · have h3 := (pderiv_blowupChartT_at_exc B hF (v' 0) (v' 1) (w' 0 / w' 1)).2.2.2.1
        have hzero : (w' 0 / w' 1) * q1 B (v' 0) (v' 1) + q2 B (v' 0) (v' 1) = 0 :=
          h3.symm.trans (hT hw'1 3)
        have hmul := congrArg (fun x => w' 1 * x) hzero
        rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ _ hw'1] at hmul
        exact hmul
    rw [hv0, hv1, hw0, hw1, q1_smul, q2_smul]
    linear_combination (b : k) * (a : k) ^ 2 * hprime
  · intro heq
    refine ⟨v, w, hv, hw, rfl, rfl, ?_, ?_⟩
    · intro hw0 i
      obtain ⟨h0, h1, h2, h3, h4⟩ := pderiv_blowupChartS_at_exc B hF (v 0) (v 1) (w 1 / w 0)
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · change eval ![0, v 0, v 1, 0, w 1 / w 0] (pderiv 3 B.blowupChartS) = 0
        rw [h3]
        have : w 0 * (q1 B (v 0) (v 1) + w 1 / w 0 * q2 B (v 0) (v 1)) = 0 := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hw0]; exact heq
        exact (mul_eq_zero.mp this).resolve_left hw0
      · exact h4
    · intro hw1 i
      obtain ⟨h0, h1, h2, h3, h4⟩ := pderiv_blowupChartT_at_exc B hF (v 0) (v 1) (w 0 / w 1)
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · change eval ![0, v 0, v 1, 0, w 0 / w 1] (pderiv 3 B.blowupChartT) = 0
        rw [h3]
        have : w 1 * (w 0 / w 1 * q1 B (v 0) (v 1) + q2 B (v 0) (v 1)) = 0 := by
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hw1]; exact heq
        exact (mul_eq_zero.mp this).resolve_left hw1
      · exact h4

private lemma exists_sq_eq [IsAlgClosed k] (d : k) : ∃ δ : k, δ ^ 2 = d := by
  let f : Polynomial k := Polynomial.X ^ 2 - Polynomial.C d
  have hdeg : f.degree ≠ 0 := by
    have h1 : f.degree = (2 : WithBot ℕ) := by
      have hX2 : (Polynomial.X ^ 2 : Polynomial k).degree = 2 := by simp
      have hC : (Polynomial.C d : Polynomial k).degree <
          (Polynomial.X ^ 2 : Polynomial k).degree := by
        rw [hX2]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      exact (Polynomial.degree_sub_eq_left_of_degree_lt hC).trans hX2
    rw [h1]; decide
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_root f hdeg
  refine ⟨δ, ?_⟩
  have h0 : δ ^ 2 - d = 0 := by simpa [f, Polynomial.IsRoot] using hδ
  exact sub_eq_zero.mp h0

private lemma quad_exists_root [IsAlgClosed k] (A B C : k) :
    ∃ y z : k, (y ≠ 0 ∨ z ≠ 0) ∧ A * y ^ 2 + B * y * z + C * z ^ 2 = 0 := by
  by_cases hA : A = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simp [hA]
  · let f : Polynomial k := Polynomial.C A * Polynomial.X ^ 2 +
      Polynomial.C B * Polynomial.X + Polynomial.C C
    have hdeg : f.degree = 2 := by
      have hAX2 : (Polynomial.C A * Polynomial.X ^ 2 : Polynomial k).degree = 2 := by
        rw [Polynomial.degree_C_mul_X_pow 2 hA]; rfl
      have hlin : (Polynomial.C B * Polynomial.X + Polynomial.C C : Polynomial k).degree <
          (Polynomial.C A * Polynomial.X ^ 2 : Polynomial k).degree := by
        rw [hAX2]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
        rw [max_lt_iff]
        constructor
        · exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
            (by
              have hB : (Polynomial.C B : Polynomial k).degree ≤ 0 := Polynomial.degree_C_le
              have hX : (Polynomial.X : Polynomial k).degree = 1 := Polynomial.degree_X
              rw [hX]
              calc (Polynomial.C B : Polynomial k).degree + 1 ≤ 0 + 1 := by gcongr
                _ < 2 := by decide)
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      have hfeq : f = Polynomial.C A * Polynomial.X ^ 2 +
          (Polynomial.C B * Polynomial.X + Polynomial.C C) := by
        simp [f, add_assoc]
      rw [hfeq, Polynomial.degree_add_eq_left_of_degree_lt hlin, hAX2]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f (by rw [hdeg]; decide)
    refine ⟨r, 1, Or.inr one_ne_zero, ?_⟩
    simpa [f, Polynomial.IsRoot] using hr

private lemma quad_roots_card_two [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (A B C : k)
    (hD : B ^ 2 - 4 * A * C ≠ 0) :
    ∃ p₁ p₂ : P1 k, p₁ ≠ p₂ ∧
      ∀ (v : Fin 2 → k) (hv : v ≠ 0),
        A * v 0 ^ 2 + B * v 0 * v 1 + C * v 1 ^ 2 = 0 ↔
          Projectivization.mk k v hv = p₁ ∨ Projectivization.mk k v hv = p₂ := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := by
      intro hB; apply hD; simp [hA, hB]
    have hv1 : (![1, 0] : Fin 2 → k) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hv2 : (![-C, B] : Fin 2 → k) ≠ 0 := fun h => hB (congrFun h 1)
    refine ⟨Projectivization.mk k ![1, 0] hv1, Projectivization.mk k ![-C, B] hv2, ?_, ?_⟩
    · rw [ne_eq, mk_eq_mk_iff_det]; simp [hB]
    · intro v hv
      rw [mk_eq_mk_iff_det, mk_eq_mk_iff_det]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, zero_mul, zero_add]
      constructor
      · intro heq
        have hfac : v 1 * (B * v 0 + C * v 1) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp hfac with hz | hlin
        · left; simp [hz]
        · right; linear_combination hlin
      · rintro (h1 | h2')
        · have hz : v 1 = 0 := by simpa using h1.symm
          simp [hz]
        · linear_combination v 1 * h2'
  · obtain ⟨δ, hδ⟩ := exists_sq_eq (B ^ 2 - 4 * A * C)
    have hδ0 : δ ≠ 0 := by intro h; apply hD; rw [← hδ, h]; ring
    have h2A : 2 * A ≠ 0 := mul_ne_zero h2 hA
    have hv1 : (![-B + δ, 2 * A] : Fin 2 → k) ≠ 0 := fun h => h2A (congrFun h 1)
    have hv2 : (![-B - δ, 2 * A] : Fin 2 → k) ≠ 0 := fun h => h2A (congrFun h 1)
    refine ⟨Projectivization.mk k ![-B + δ, 2 * A] hv1,
      Projectivization.mk k ![-B - δ, 2 * A] hv2, ?_, ?_⟩
    · rw [ne_eq, mk_eq_mk_iff_det]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      intro heq
      have : 2 * (2 * A) * δ = 0 := by linear_combination heq
      exact mul_ne_zero (mul_ne_zero h2 h2A) hδ0 this
    · intro v hv
      rw [mk_eq_mk_iff_det, mk_eq_mk_iff_det]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : (2 * A * v 0 + B * v 1) ^ 2 - (δ * v 1) ^ 2 =
          4 * A * (A * v 0 ^ 2 + B * v 0 * v 1 + C * v 1 ^ 2) := by
        linear_combination -v 1 ^ 2 * hδ
      have h4A : (4 : k) * A ≠ 0 := by
        have h4 : (4 : k) ≠ 0 := by
          have : (4 : k) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero h2 h2
        exact mul_ne_zero h4 hA
      constructor
      · intro heq
        have hdiff : (2 * A * v 0 + B * v 1 - δ * v 1) *
            (2 * A * v 0 + B * v 1 + δ * v 1) = 0 := by
          linear_combination hsq + 4 * A * heq
        rcases mul_eq_zero.mp hdiff with h1 | h2'
        · left; linear_combination h1
        · right; linear_combination h2'
      · rintro (h1 | h2')
        · have hzero : 4 * A * (A * v 0 ^ 2 + B * v 0 * v 1 + C * v 1 ^ 2) = 0 := by
            rw [← hsq]
            have : 2 * A * v 0 + B * v 1 = δ * v 1 := by linear_combination h1
            rw [this, sub_self]
          exact (mul_eq_zero.mp hzero).resolve_left h4A
        · have hzero : 4 * A * (A * v 0 ^ 2 + B * v 0 * v 1 + C * v 1 ^ 2) = 0 := by
            rw [← hsq]
            have : 2 * A * v 0 + B * v 1 = -(δ * v 1) := by linear_combination h2'
            rw [this, neg_sq, sub_self]
          exact (mul_eq_zero.mp hzero).resolve_left h4A

private lemma quad_roots_card_one (h2 : (2 : k) ≠ 0) (A B C : k)
    (hne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (hD : B ^ 2 - 4 * A * C = 0) :
    ∃ p₀ : P1 k,
      ∀ (v : Fin 2 → k) (hv : v ≠ 0),
        A * v 0 ^ 2 + B * v 0 * v 1 + C * v 1 ^ 2 = 0 ↔
          Projectivization.mk k v hv = p₀ := by
  by_cases hA : A = 0
  · have hB : B = 0 := by
      have : B ^ 2 = 0 := by linear_combination hD + 4 * C * hA
      exact eq_zero_of_pow_eq_zero this
    have hC : C ≠ 0 := by
      rcases hne with hA' | hB' | hC'
      · exact absurd hA hA'
      · exact absurd hB hB'
      · exact hC'
    have hv0 : (![1, 0] : Fin 2 → k) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    refine ⟨Projectivization.mk k ![1, 0] hv0, ?_⟩
    intro v hv
    rw [mk_eq_mk_iff_det]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB, zero_mul, zero_add,
      mul_zero, mul_one]
    constructor
    · intro heq
      have : v 1 ^ 2 = 0 := (mul_eq_zero.mp heq).resolve_left hC
      exact (eq_zero_of_pow_eq_zero this).symm
    · intro h1
      rw [← h1]; simp
  · have h2A : 2 * A ≠ 0 := mul_ne_zero h2 hA
    have h4A : (4 : k) * A ≠ 0 := by
      have : (4 : k) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) hA
    have hv0 : (![-B, 2 * A] : Fin 2 → k) ≠ 0 := fun h => h2A (congrFun h 1)
    refine ⟨Projectivization.mk k ![-B, 2 * A] hv0, ?_⟩
    intro v hv
    rw [mk_eq_mk_iff_det]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : (2 * A * v 0 + B * v 1) ^ 2 =
        4 * A * (A * v 0 ^ 2 + B * v 0 * v 1 + C * v 1 ^ 2) := by
      linear_combination v 1 ^ 2 * hD
    constructor
    · intro heq
      have : (2 * A * v 0 + B * v 1) ^ 2 = 0 := by rw [hsq, heq, mul_zero]
      have hlin := eq_zero_of_pow_eq_zero this
      linear_combination hlin
    · intro hlin
      have hzero : 4 * A * (A * v 0 ^ 2 + B * v 0 * v 1 + C * v 1 ^ 2) = 0 := by
        rw [← hsq]
        have : 2 * A * v 0 + B * v 1 = 0 := by linear_combination hlin
        rw [this]; ring
      exact (mul_eq_zero.mp hzero).resolve_left h4A

private lemma resultant_ne_zero_of_no_common_zero [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ : k)
    (hno : ∀ y z : k, (y ≠ 0 ∨ z ≠ 0) →
      a₁ * y ^ 2 + b₁ * y * z + c₁ * z ^ 2 ≠ 0 ∨
      a₂ * y ^ 2 + b₂ * y * z + c₂ * z ^ 2 ≠ 0) :
    (a₁ * c₂ - a₂ * c₁) ^ 2 - (a₁ * b₂ - a₂ * b₁) * (b₁ * c₂ - b₂ * c₁) ≠ 0 := by
  intro hres
  by_cases ha1 : a₁ = 0
  · by_cases ha2 : a₂ = 0
    · rcases hno 1 0 (Or.inl one_ne_zero) with h1 | h2'
      · exact h1 (by simp [ha1])
      · exact h2' (by simp [ha2])
    · by_cases hb1 : b₁ = 0
      · have hc1 : c₁ = 0 := by
          have : (a₂ * c₁) ^ 2 = 0 := by
            rw [ha1, hb1] at hres
            linear_combination hres
          exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero this)).resolve_left ha2
        obtain ⟨y, z, hyz, hz2⟩ := quad_exists_root a₂ b₂ c₂
        rcases hno y z hyz with h1 | h2'
        · exact h1 (by simp [ha1, hb1, hc1])
        · exact h2' hz2
      · have hq2 : a₂ * (-c₁) ^ 2 + b₂ * (-c₁) * b₁ + c₂ * b₁ ^ 2 = 0 := by
          have hfac : a₂ * (a₂ * (-c₁) ^ 2 + b₂ * (-c₁) * b₁ + c₂ * b₁ ^ 2) = 0 := by
            rw [ha1] at hres
            linear_combination hres
          exact (mul_eq_zero.mp hfac).resolve_left ha2
        rcases hno (-c₁) b₁ (Or.inr hb1) with h1 | h2'
        · exact h1 (by rw [ha1]; ring)
        · exact h2' hq2
  · obtain ⟨δ, hδ⟩ := exists_sq_eq (b₁ ^ 2 - 4 * a₁ * c₁)
    let r₁ : k := (-b₁ + δ) / (2 * a₁)
    let r₂ : k := (-b₁ - δ) / (2 * a₁)
    have h2a1 : 2 * a₁ ≠ 0 := mul_ne_zero h2 ha1
    have hb1_eq : b₁ = -a₁ * (r₁ + r₂) := by
      dsimp only [r₁, r₂]
      field_simp [h2a1]
      ring
    have hc1_eq : c₁ = a₁ * r₁ * r₂ := by
      dsimp only [r₁, r₂]
      field_simp [h2a1]
      linear_combination hδ
    have hfac : a₁ ^ 2 * (a₂ * r₁ ^ 2 + b₂ * r₁ + c₂) * (a₂ * r₂ ^ 2 + b₂ * r₂ + c₂) = 0 := by
      rw [hb1_eq, hc1_eq] at hres
      linear_combination hres
    have hr1_q1 : a₁ * r₁ ^ 2 + b₁ * r₁ * 1 + c₁ * 1 ^ 2 = 0 := by
      rw [hb1_eq, hc1_eq]; ring
    have hr2_q1 : a₁ * r₂ ^ 2 + b₁ * r₂ * 1 + c₁ * 1 ^ 2 = 0 := by
      rw [hb1_eq, hc1_eq]; ring
    have ha1sq : a₁ ^ 2 ≠ 0 := pow_ne_zero 2 ha1
    have hprod : (a₂ * r₁ ^ 2 + b₂ * r₁ + c₂) * (a₂ * r₂ ^ 2 + b₂ * r₂ + c₂) = 0 := by
      have : a₁ ^ 2 * ((a₂ * r₁ ^ 2 + b₂ * r₁ + c₂) * (a₂ * r₂ ^ 2 + b₂ * r₂ + c₂)) = 0 := by
        linear_combination hfac
      exact (mul_eq_zero.mp this).resolve_left ha1sq
    rcases mul_eq_zero.mp hprod with hq2_1 | hq2_2
    · rcases hno r₁ 1 (Or.inr one_ne_zero) with h1 | h2'
      · exact h1 hr1_q1
      · exact h2' (by linear_combination hq2_1)
    · rcases hno r₂ 1 (Or.inr one_ne_zero) with h1 | h2'
      · exact h1 hr2_q1
      · exact h2' (by linear_combination hq2_2)

private lemma part1 [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (B : ConicBundleLocal k)
    (hF : B.HasDoubleLineFiber) (hS : B.IsSmoothAlongFiber) :
    (∀ p : P1 k, ∃! q : P1 k, B.IsSingOnExceptional p q) ∧
    (∃ b₁ b₂ : P1 k, b₁ ≠ b₂ ∧
      (∀ q : P1 k, q ≠ b₁ → q ≠ b₂ →
        ∃ p₁ p₂ : P1 k, p₁ ≠ p₂ ∧
          ∀ p : P1 k, B.IsSingOnExceptional p q ↔ p = p₁ ∨ p = p₂) ∧
      (∀ q : P1 k, (q = b₁ ∨ q = b₂) →
        ∃! p : P1 k, B.IsSingOnExceptional p q)) := by
  have hno := (isSmoothAlongFiber_iff B hF).mp hS
  constructor
  · intro p
    induction p using Projectivization.ind with
    | h v hv =>
      have hne : (![-q2 B (v 0) (v 1), q1 B (v 0) (v 1)] : Fin 2 → k) ≠ 0 := by
        rw [fin2_ne_zero_iff]
        rcases hno (v 0) (v 1) ((fin2_ne_zero_iff v).mp hv) with h1 | h2'
        · exact Or.inr h1
        · exact Or.inl (neg_ne_zero.mpr h2')
      refine ⟨Projectivization.mk k ![-q2 B (v 0) (v 1), q1 B (v 0) (v 1)] hne, ?_, ?_⟩
      · dsimp only
        rw [isSingOnExceptional_mk_iff B hF]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · intro q hq
        induction q using Projectivization.ind with
        | h w hw =>
          rw [isSingOnExceptional_mk_iff B hF] at hq
          rw [mk_eq_mk_iff_det]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination hq
  · let a₁ := eval 0 (pderiv 0 B.cYY)
    let b₁ := eval 0 (pderiv 0 B.cYZ)
    let c₁ := eval 0 (pderiv 0 B.cZZ)
    let a₂ := eval 0 (pderiv 1 B.cYY)
    let b₂ := eval 0 (pderiv 1 B.cYZ)
    let c₂ := eval 0 (pderiv 1 B.cZZ)
    have hres : (a₁ * c₂ - a₂ * c₁) ^ 2 - (a₁ * b₂ - a₂ * b₁) * (b₁ * c₂ - b₂ * c₁) ≠ 0 :=
      resultant_ne_zero_of_no_common_zero h2 a₁ b₁ c₁ a₂ b₂ c₂ hno
    let α := b₁ ^ 2 - 4 * a₁ * c₁
    let β := 2 * b₁ * b₂ - 4 * (a₁ * c₂ + a₂ * c₁)
    let γ := b₂ ^ 2 - 4 * a₂ * c₂
    have hD_disc : β ^ 2 - 4 * α * γ ≠ 0 := by
      have hid : β ^ 2 - 4 * α * γ =
          16 * ((a₁ * c₂ - a₂ * c₁) ^ 2 - (a₁ * b₂ - a₂ * b₁) * (b₁ * c₂ - b₂ * c₁)) := by
        dsimp only [α, β, γ]; ring
      rw [hid]
      have h16 : (16 : k) ≠ 0 := by
        have : (16 : k) = 2 ^ 4 := by norm_num
        rw [this]; exact pow_ne_zero 4 h2
      exact mul_ne_zero h16 hres
    obtain ⟨br₁, br₂, hbr_ne, hbr_iff⟩ := quad_roots_card_two h2 α β γ hD_disc
    have hcoeff_ne : ∀ (w : Fin 2 → k), w ≠ 0 →
        w 0 * a₁ + w 1 * a₂ ≠ 0 ∨ w 0 * b₁ + w 1 * b₂ ≠ 0 ∨ w 0 * c₁ + w 1 * c₂ ≠ 0 := by
      intro w hw
      by_contra h
      push Not at h
      rcases h with ⟨hA, hB, hC⟩
      have hlin : ∀ y z : k, w 0 * q1 B y z + w 1 * q2 B y z = 0 := by
        intro y z
        dsimp only [q1, q2]
        linear_combination y ^ 2 * hA + y * z * hB + z ^ 2 * hC
      rcases (fin2_ne_zero_iff w).mp hw with hw0 | hw1
      · obtain ⟨y, z, hyz, hz2⟩ := quad_exists_root a₂ b₂ c₂
        have hz1 : q1 B y z = 0 := by
          have : w 0 * q1 B y z = 0 := by
            have := hlin y z
            dsimp only [q2] at this
            linear_combination this - w 1 * hz2
          exact (mul_eq_zero.mp this).resolve_left hw0
        rcases hno y z hyz with h1 | h2'
        · exact h1 hz1
        · exact h2' hz2
      · obtain ⟨y, z, hyz, hz1⟩ := quad_exists_root a₁ b₁ c₁
        have hz2 : q2 B y z = 0 := by
          have : w 1 * q2 B y z = 0 := by
            have := hlin y z
            dsimp only [q1] at this
            linear_combination this - w 0 * hz1
          exact (mul_eq_zero.mp this).resolve_left hw1
        rcases hno y z hyz with h1 | h2'
        · exact h1 hz1
        · exact h2' hz2
    have hdisc_eq : ∀ w : Fin 2 → k,
        (w 0 * b₁ + w 1 * b₂) ^ 2 - 4 * (w 0 * a₁ + w 1 * a₂) * (w 0 * c₁ + w 1 * c₂) =
        α * w 0 ^ 2 + β * w 0 * w 1 + γ * w 1 ^ 2 := by
      intro w; dsimp only [α, β, γ]; ring
    have hform_eq : ∀ (v w : Fin 2 → k),
        w 0 * q1 B (v 0) (v 1) + w 1 * q2 B (v 0) (v 1) =
        (w 0 * a₁ + w 1 * a₂) * v 0 ^ 2 +
        (w 0 * b₁ + w 1 * b₂) * v 0 * v 1 +
        (w 0 * c₁ + w 1 * c₂) * v 1 ^ 2 := by
      intro v w; dsimp only [q1, q2, a₁, b₁, c₁, a₂, b₂, c₂]; ring
    refine ⟨br₁, br₂, hbr_ne, ?_, ?_⟩
    · intro q hq1 hq2
      induction q using Projectivization.ind with
      | h w hw =>
        have hDw : (w 0 * b₁ + w 1 * b₂) ^ 2 -
            4 * (w 0 * a₁ + w 1 * a₂) * (w 0 * c₁ + w 1 * c₂) ≠ 0 := by
          rw [hdisc_eq w]
          intro hz
          rcases (hbr_iff w hw).mp hz with h1 | h2'
          · exact hq1 h1
          · exact hq2 h2'
        obtain ⟨p₁, p₂, hp_ne, hp_iff⟩ := quad_roots_card_two h2
          (w 0 * a₁ + w 1 * a₂) (w 0 * b₁ + w 1 * b₂) (w 0 * c₁ + w 1 * c₂) hDw
        refine ⟨p₁, p₂, hp_ne, ?_⟩
        intro p
        induction p using Projectivization.ind with
        | h v hv =>
          rw [isSingOnExceptional_mk_iff B hF, hform_eq, hp_iff v hv]
    · intro q hq
      induction q using Projectivization.ind with
      | h w hw =>
        have hDw : (w 0 * b₁ + w 1 * b₂) ^ 2 -
            4 * (w 0 * a₁ + w 1 * a₂) * (w 0 * c₁ + w 1 * c₂) = 0 := by
          rw [hdisc_eq w]
          exact (hbr_iff w hw).mpr hq
        obtain ⟨p₀, hp₀⟩ := quad_roots_card_one h2
          (w 0 * a₁ + w 1 * a₂) (w 0 * b₁ + w 1 * b₂) (w 0 * c₁ + w 1 * c₂)
          (hcoeff_ne w hw) hDw
        refine ⟨p₀, ?_, ?_⟩
        · induction p₀ using Projectivization.ind with
          | h v hv =>
            rw [isSingOnExceptional_mk_iff B hF, hform_eq, hp₀ v hv]
        · intro p hp
          induction p using Projectivization.ind with
          | h v hv =>
            rw [isSingOnExceptional_mk_iff B hF, hform_eq, hp₀ v hv] at hp
            exact hp

private lemma part2 (h2 : (2 : k) ≠ 0) (x y z : k) (q : P1 k) :
    IsSingLocalModel x y z q ↔ x = 0 ∧ y = 0 ∧ q = p1ZeroOne k := by
  constructor
  · rintro ⟨w, hw, rfl, hU, hV⟩
    have hw0 : w 0 = 0 := by
      by_contra hw0
      have h1 := (hU hw0).2 1
      have hp1 : pderiv (1 : Fin 4) (localModelChartU k) = -1 := by
        simp [localModelChartU, pderiv_X]
      rw [hp1, map_neg, map_one] at h1
      exact neg_ne_zero.mpr one_ne_zero h1
    have hw1 : w 1 ≠ 0 := by
      rcases (fin2_ne_zero_iff w).mp hw with h | h
      · exact absurd hw0 h
      · exact h
    have hV_all := (hV hw1).2
    have h0 := hV_all 0
    have h3 := hV_all 3
    have hp0 : pderiv (0 : Fin 4) (localModelChartV k) = 2 * X 0 := by
      simp [localModelChartV, pderiv_X, pow_two]; ring
    have hp3 : pderiv (3 : Fin 4) (localModelChartV k) = -X 1 := by
      simp [localModelChartV, pderiv_X]
    rw [hp0, map_mul, map_ofNat, eval_X] at h0
    have hx : x = 0 := (mul_eq_zero.mp h0).resolve_left h2
    rw [hp3, map_neg, eval_X] at h3
    have hy : y = 0 := neg_eq_zero.mp h3
    refine ⟨hx, hy, ?_⟩
    unfold p1ZeroOne
    rw [mk_eq_mk_iff_det]
    simp [hw0]
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨![0, 1], fun h => one_ne_zero (congrFun h 1), rfl, ?_, ?_⟩
    · intro h0; exact absurd rfl h0
    · intro _
      constructor
      · simp [localModelChartV]
      · intro i
        fin_cases i <;>
          simp [localModelChartV, pderiv_X, pow_two]

private lemma det_jacobian4_helper (p r : k) (swapST : Bool) :
    (Matrix.of (fun i j : Fin 4 =>
      match i, j with
      | 0, 0 => (0 : k)
      | 0, 1 => 0
      | 0, 2 => if swapST then r else p
      | 0, 3 => if swapST then p else r
      | 1, 0 => 1
      | 1, _ => 0
      | 2, 2 => if swapST then 0 else 1
      | 2, 3 => if swapST then 1 else 0
      | 2, _ => 0
      | 3, 1 => 1
      | 3, _ => 0)).det = if swapST then -r else r := by
  cases swapST
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove]
    ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove]

private lemma part3_jac (Q P R : MvPolynomial (Fin 4) k) (swapST : Bool) (w₀ : k)
    (hQ : Q = X 0 ^ 2 + (if swapST then X 3 else X 2) * P +
      (if swapST then X 2 else X 3) * R)
    (hR0 : eval ![0, w₀, 0, 0] R ≠ 0) :
    (jacobian4 Q (X 0) (if swapST then X 3 else X 2) (X 1) ![0, w₀, 0, 0]).det ≠ 0 := by
  have hmat : jacobian4 Q (X 0) (if swapST then X 3 else X 2) (X 1) ![0, w₀, 0, 0] =
      Matrix.of (fun i j : Fin 4 =>
        match i, j with
        | 0, 0 => (0 : k)
        | 0, 1 => 0
        | 0, 2 => if swapST then eval ![0, w₀, 0, 0] R else eval ![0, w₀, 0, 0] P
        | 0, 3 => if swapST then eval ![0, w₀, 0, 0] P else eval ![0, w₀, 0, 0] R
        | 1, 0 => 1
        | 1, _ => 0
        | 2, 2 => if swapST then 0 else 1
        | 2, 3 => if swapST then 1 else 0
        | 2, _ => 0
        | 3, 1 => 1
        | 3, _ => 0) := by
    ext i j
    unfold jacobian4
    fin_cases i
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero]
      rw [hQ]
      cases swapST <;> fin_cases j <;> simp [map_add, map_mul, pderiv_X, pow_two]
    · fin_cases j <;> simp [pderiv_X]
    · cases swapST <;> fin_cases j <;> simp [pderiv_X]
    · fin_cases j <;> simp [pderiv_X]
  rw [hmat, det_jacobian4_helper]
  cases swapST
  · simpa using hR0
  · simpa using neg_ne_zero.mpr hR0

private lemma part3_ideal (Q P R : MvPolynomial (Fin 4) k) (swapST : Bool)
    (hQ : Q = X 0 ^ 2 + (if swapST then X 3 else X 2) * P +
      (if swapST then X 2 else X 3) * R) :
    let c : MvPolynomial (Fin 4) k := if swapST then X 3 else X 2
    let mk : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 4) k ⧸ Ideal.span {Q} :=
      Ideal.Quotient.mk (Ideal.span {Q})
    let φ : MvPolynomial (Fin 4) k →+* Localization.Away (mk R) :=
      (algebraMap _ (Localization.Away (mk R))).comp mk
    Ideal.span ({φ (X 2), φ (X 3)} : Set (Localization.Away (mk R))) =
      Ideal.span ({φ (X 0) ^ 2, φ c} : Set (Localization.Away (mk R))) := by
  intro c mk φ
  let c' : MvPolynomial (Fin 4) k := if swapST then X 2 else X 3
  have hQzero : φ Q = 0 := by
    change algebraMap _ (Localization.Away (mk R)) (mk Q) = 0
    have : mk Q = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton Q))
    rw [this, map_zero]
  have hrel : φ (X 0) ^ 2 + φ c * φ P + φ c' * φ R = 0 := by
    have h1 := congrArg φ hQ
    rw [hQzero, map_add, map_add, map_pow, map_mul, map_mul] at h1
    exact h1.symm
  have hunit : IsUnit (φ R) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (mk R)) (mk R)
  obtain ⟨u, hu⟩ := hunit
  have hspan_st : Ideal.span ({φ (X 2), φ (X 3)} : Set (Localization.Away (mk R))) =
      Ideal.span ({φ c, φ c'} : Set (Localization.Away (mk R))) := by
    cases swapST
    · rfl
    · change Ideal.span ({φ (X 2), φ (X 3)} : Set (Localization.Away (mk R))) =
        Ideal.span ({φ (X 3), φ (X 2)} : Set (Localization.Away (mk R)))
      rw [Set.pair_comm]
  rw [hspan_st]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro a (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · have hc' : φ c' = (-(↑u⁻¹ : Localization.Away (mk R))) * φ (X 0) ^ 2 +
          (-(↑u⁻¹ : Localization.Away (mk R)) * φ P) * φ c := by
        have hmul : φ c' * (u : Localization.Away (mk R)) =
            -(φ (X 0) ^ 2 + φ c * φ P) := by
          rw [hu]; linear_combination hrel
        calc φ c' = (φ c' * (u : Localization.Away (mk R))) * ↑u⁻¹ := by
                rw [mul_assoc, Units.mul_inv, mul_one]
          _ = (-(φ (X 0) ^ 2 + φ c * φ P)) * ↑u⁻¹ := by rw [hmul]
          _ = (-(↑u⁻¹ : Localization.Away (mk R))) * φ (X 0) ^ 2 +
              (-(↑u⁻¹ : Localization.Away (mk R)) * φ P) * φ c := by ring
      rw [hc']
      refine Ideal.add_mem _ ?_ ?_
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Ideal.span_le]
    rintro a (rfl | rfl)
    · have hx2 : φ (X 0) ^ 2 = (-φ P) * φ c + (-φ R) * φ c' := by
        linear_combination hrel
      rw [hx2]
      refine Ideal.add_mem _ ?_ ?_
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact Ideal.subset_span (Set.mem_insert _ _)

private lemma part3_blowup_eq (Q P R : MvPolynomial (Fin 4) k) (swapST : Bool)
    (hQ : Q = X 0 ^ 2 + (if swapST then X 3 else X 2) * P +
      (if swapST then X 2 else X 3) * R)
    (x w s t S T : k) (hQev : eval ![x, w, s, t] Q = 0) :
    let S' := if swapST then T else S
    let T' := if swapST then S else T
    let cv := if swapST then t else s
    let cv' := if swapST then s else t
    let U := -(eval ![x, w, s, t] P) * S' - (eval ![x, w, s, t] R) * T'
    let V := S'
    V * x ^ 2 - U * cv = eval ![x, w, s, t] R * (cv * T' - cv' * S') := by
  have hQeq : x ^ 2 + (if swapST then t else s) * eval ![x, w, s, t] P +
      (if swapST then s else t) * eval ![x, w, s, t] R = 0 := by
    rw [hQ] at hQev
    cases swapST <;> simpa [map_add, map_mul, map_pow, eval_X] using hQev
  cases swapST
  · simp only [Bool.false_eq_true, ↓reduceIte] at hQeq ⊢
    linear_combination S * hQeq
  · simp only [↓reduceIte] at hQeq ⊢
    linear_combination T * hQeq

private lemma part3_reconcile (h2 : (2 : k) ≠ 0) (B : ConicBundleLocal k)
    (hF : B.HasDoubleLineFiber) (useZ swapST : Bool) (P R : MvPolynomial (Fin 4) k)
    (hP_ev : ∀ w : k, eval ![0, w, 0, 0] P =
      if swapST then (if useZ then q2 B w 1 else q2 B 1 w)
      else (if useZ then q1 B w 1 else q1 B 1 w))
    (hR_ev : ∀ w : k, eval ![0, w, 0, 0] R =
      if swapST then (if useZ then q1 B w 1 else q1 B 1 w)
      else (if useZ then q2 B w 1 else q2 B 1 w))
    (w S T : k) (hRw : eval ![0, w, 0, 0] R ≠ 0) (hST : (![S, T] : Fin 2 → k) ≠ 0) :
    let S' := if swapST then T else S
    let T' := if swapST then S else T
    let U := -(eval ![0, w, 0, 0] P) * S' - (eval ![0, w, 0, 0] R) * T'
    let V := S'
    (![U, V] : Fin 2 → k) ≠ 0 ∧
    ∀ hUV : (![U, V] : Fin 2 → k) ≠ 0,
      B.IsSingOnExceptional (p1ChartPoint useZ w) (Projectivization.mk k ![S, T] hST) ↔
        IsSingLocalModel 0 0 w (Projectivization.mk k ![U, V] hUV) := by
  have hneUV : (![-(eval ![0, w, 0, 0] P) * (if swapST then T else S) -
      (eval ![0, w, 0, 0] R) * (if swapST then S else T),
      if swapST then T else S] : Fin 2 → k) ≠ 0 := by
    rw [fin2_ne_zero_iff]
    by_cases hV : (if swapST then T else S) = 0
    · left
      have hT' : (if swapST then S else T) ≠ 0 := by
        rcases (fin2_ne_zero_iff ![S, T]).mp hST with hS0 | hT0
        · cases swapST
          · exact absurd hV hS0
          · exact hS0
        · cases swapST
          · exact hT0
          · exact absurd hV hT0
      simp only [Matrix.cons_val_zero, hV, mul_zero, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hRw hT')
    · right; simpa using hV
  refine ⟨hneUV, ?_⟩
  intro hUV
  rw [part2 h2]
  have hp1 : Projectivization.mk k ![
      -(eval ![0, w, 0, 0] P) * (if swapST then T else S) -
      (eval ![0, w, 0, 0] R) * (if swapST then S else T),
      if swapST then T else S] hUV = p1ZeroOne k ↔
      -(eval ![0, w, 0, 0] P) * (if swapST then T else S) -
      (eval ![0, w, 0, 0] R) * (if swapST then S else T) = 0 := by
    unfold p1ZeroOne
    rw [mk_eq_mk_iff_det]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsing : B.IsSingOnExceptional (p1ChartPoint useZ w)
      (Projectivization.mk k ![S, T] hST) ↔
      S * (if useZ then q1 B w 1 else q1 B 1 w) +
      T * (if useZ then q2 B w 1 else q2 B 1 w) = 0 := by
    unfold p1ChartPoint
    cases useZ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [isSingOnExceptional_mk_iff B hF]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp only [↓reduceIte]
      rw [isSingOnExceptional_mk_iff B hF]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsing, hp1]
  simp only [true_and, hP_ev w, hR_ev w]
  cases swapST
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor <;> intro h <;> linear_combination -h
  · simp only [↓reduceIte]
    constructor <;> intro h <;> linear_combination -h

private lemma part3 (h2 : (2 : k) ≠ 0) (B : ConicBundleLocal k)
    (hF : B.HasDoubleLineFiber) (hS : B.IsSmoothAlongFiber) (useZ : Bool) (w₀ : k) :
    ∃ (swapST : Bool) (P R : MvPolynomial (Fin 4) k),
      let Q := B.affChart useZ
      let c : MvPolynomial (Fin 4) k := if swapST then X 3 else X 2
      let c' : MvPolynomial (Fin 4) k := if swapST then X 2 else X 3
      let mk : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 4) k ⧸ Ideal.span {Q} :=
        Ideal.Quotient.mk (Ideal.span {Q})
      let φ : MvPolynomial (Fin 4) k →+* Localization.Away (mk R) :=
        (algebraMap _ (Localization.Away (mk R))).comp mk
      Q = X 0 ^ 2 + c * P + c' * R ∧
      eval ![0, w₀, 0, 0] R ≠ 0 ∧
      (jacobian4 Q (X 0) c (X 1) ![0, w₀, 0, 0]).det ≠ 0 ∧
      Ideal.span ({φ (X 2), φ (X 3)} : Set (Localization.Away (mk R))) =
        Ideal.span ({φ (X 0) ^ 2, φ c} : Set (Localization.Away (mk R))) ∧
      (∀ x w s t S T : k, eval ![x, w, s, t] Q = 0 →
        let S' := if swapST then T else S
        let T' := if swapST then S else T
        let cv := if swapST then t else s
        let cv' := if swapST then s else t
        let U := -(eval ![x, w, s, t] P) * S' - (eval ![x, w, s, t] R) * T'
        let V := S'
        V * x ^ 2 - U * cv = eval ![x, w, s, t] R * (cv * T' - cv' * S')) ∧
      (∀ w S T : k, eval ![0, w, 0, 0] R ≠ 0 →
        ∀ hST : (![S, T] : Fin 2 → k) ≠ 0,
        let S' := if swapST then T else S
        let T' := if swapST then S else T
        let U := -(eval ![0, w, 0, 0] P) * S' - (eval ![0, w, 0, 0] R) * T'
        let V := S'
        (![U, V] : Fin 2 → k) ≠ 0 ∧
        ∀ hUV : (![U, V] : Fin 2 → k) ≠ 0,
          B.IsSingOnExceptional (p1ChartPoint useZ w) (Projectivization.mk k ![S, T] hST) ↔
            IsSingLocalModel 0 0 w (Projectivization.mk k ![U, V] hUV)) := by
  obtain ⟨P₀, R₀, hQ₀, hP₀, hR₀⟩ := affChart_decomp B hF useZ
  have hno := (isSmoothAlongFiber_iff B hF).mp hS
  have hnonzero : eval ![0, w₀, 0, 0] P₀ ≠ 0 ∨ eval ![0, w₀, 0, 0] R₀ ≠ 0 := by
    rw [hP₀ w₀, hR₀ w₀]
    cases useZ
    · simpa using hno 1 w₀ (Or.inl one_ne_zero)
    · simpa using hno w₀ 1 (Or.inr one_ne_zero)
  rcases hnonzero with hP0 | hR0
  · have hQ : B.affChart useZ = X 0 ^ 2 + (if true then X 3 else X 2) * R₀ +
        (if true then X 2 else X 3) * P₀ := by
      simp only [↓reduceIte]; rw [hQ₀]; ring
    refine ⟨true, R₀, P₀, hQ, hP0,
      part3_jac (B.affChart useZ) R₀ P₀ true w₀ hQ hP0,
      part3_ideal (B.affChart useZ) R₀ P₀ true hQ,
      part3_blowup_eq (B.affChart useZ) R₀ P₀ true hQ,
      part3_reconcile h2 B hF useZ true R₀ P₀ (fun w => by simp [hR₀ w])
        (fun w => by simp [hP₀ w])⟩
  · have hQ : B.affChart useZ = X 0 ^ 2 + (if false then X 3 else X 2) * P₀ +
        (if false then X 2 else X 3) * R₀ := by
      simp only [Bool.false_eq_true, ↓reduceIte]; exact hQ₀
    refine ⟨false, P₀, R₀, hQ, hR0,
      part3_jac (B.affChart useZ) P₀ R₀ false w₀ hQ hR0,
      part3_ideal (B.affChart useZ) P₀ R₀ false hQ,
      part3_blowup_eq (B.affChart useZ) P₀ R₀ false hQ,
      part3_reconcile h2 B hF useZ false P₀ R₀ (fun w => by simp [hP₀ w])
        (fun w => by simp [hR₀ w])⟩

private lemma part4 :
    ∃ B : ConicBundleLocal k, B.HasDoubleLineFiber ∧ B.IsSmoothAlongFiber := by
  let B : ConicBundleLocal k := ⟨1, 0, 0, X 1, 0, X 0⟩
  have hF : B.HasDoubleLineFiber := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [B]
  refine ⟨B, hF, ?_⟩
  rw [isSmoothAlongFiber_iff B hF]
  intro y z hyz
  have hq1 : q1 B y z = z ^ 2 := by
    simp [q1, B, pderiv_X]
  have hq2 : q2 B y z = y ^ 2 := by
    simp [q2, B, pderiv_X]
  rw [hq1, hq2]
  rcases hyz with hy | hz
  · exact Or.inr (pow_ne_zero 2 hy)
  · exact Or.inl (pow_ne_zero 2 hz)

end FieldGeometry

end MO422918Proof

theorem OMA.solution : type_of% @OMA.S_mo_422918.main := by
  intro k _ _ h2
  exact ⟨fun B hF hS => MO422918Proof.part1 h2 B hF hS,
    MO422918Proof.part2 h2,
    fun B hF hS useZ w₀ => MO422918Proof.part3 h2 B hF hS useZ w₀,
    MO422918Proof.part4⟩
