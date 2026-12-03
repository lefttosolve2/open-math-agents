import OMAStatements.S_mo_296908
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

open Matrix OMA.S_mo_296908

namespace OMA.P_mo_296908

private abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℂ
private abbrev GTop : Subgroup GL2 := ⊤
private abbrev m2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ![![a, b], ![c, d]]

private lemma m2_eq {a b c d e f g h : ℂ} (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    m2 a b c d = m2 e f g h := by subst h1 h2 h3 h4; rfl

private lemma m2_eta (A : Matrix (Fin 2) (Fin 2) ℂ) : A = m2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma m2_one : (1 : Matrix (Fin 2) (Fin 2) ℂ) = m2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m2]

private lemma m2_mul (a b c d e f g h : ℂ) :
    m2 a b c d * m2 e f g h =
      m2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [m2]

private lemma m2_transpose (a b c d : ℂ) : (m2 a b c d)ᵀ = m2 a c b d := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma m2_det (a b c d : ℂ) : (m2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; simp [m2]

private lemma complex_exists_sq (z : ℂ) : ∃ w : ℂ, w * w = z := by
  let R : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hR_sq : R ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hR_ge : |z.re| ≤ R := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.im])
  have h1 : 0 ≤ (R + z.re) / 2 := by linarith [(abs_le.mp hR_ge).1]
  have h2 : 0 ≤ (R - z.re) / 2 := by linarith [(abs_le.mp hR_ge).2]
  let x : ℝ := Real.sqrt ((R + z.re) / 2)
  let s : ℝ := if 0 ≤ z.im then 1 else -1
  let y : ℝ := s * Real.sqrt ((R - z.re) / 2)
  refine ⟨⟨x, y⟩, Complex.ext ?_ ?_⟩
  · change x * x - y * y = z.re
    have hs : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hx : x * x = (R + z.re) / 2 := Real.mul_self_sqrt h1
    have hy : y * y = (R - z.re) / 2 := by have hsq := Real.mul_self_sqrt h2; dsimp [y]; nlinarith
    linarith
  · change x * y + y * x = z.im
    have hprod : Real.sqrt ((R + z.re) / 2) * Real.sqrt ((R - z.re) / 2) = |z.im| / 2 := by
      rw [← Real.sqrt_mul h1, show (R + z.re) / 2 * ((R - z.re) / 2) = (z.im / 2) ^ 2 by nlinarith,
        Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show x * y + y * x = 2 * s * (|z.im| / 2) by dsimp [x, y]; rw [← hprod]; ring]
    dsimp [s]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring

private lemma exists_principal_open {ι : Type*} {U : Set (ι → ℂ)}
    (hU : @IsOpen _ (zariskiTop ι) U) :
    ∀ {x : ι → ℂ}, x ∈ U → ∃ p : MvPolynomial ι ℂ, MvPolynomial.eval x p ≠ 0 ∧
      {y | MvPolynomial.eval y p ≠ 0} ⊆ U := by
  induction hU with
  | basic _ hp => rcases hp with ⟨p, rfl⟩; exact fun hx => ⟨p, hx, Set.Subset.rfl⟩
  | univ => exact fun _ => ⟨1, by simp, Set.subset_univ _⟩
  | inter _ _ _ _ ih₁ ih₂ =>
    rintro x ⟨hx₁, hx₂⟩; obtain ⟨p₁, hp₁, h₁⟩ := ih₁ hx₁; obtain ⟨p₂, hp₂, h₂⟩ := ih₂ hx₂
    refine ⟨p₁ * p₂, by simp [hp₁, hp₂], fun y hy => ?_⟩
    have hy' : MvPolynomial.eval y p₁ * MvPolynomial.eval y p₂ ≠ 0 := by simpa using hy
    exact ⟨h₁ (left_ne_zero_of_mul hy'), h₂ (right_ne_zero_of_mul hy')⟩
  | sUnion _ _ ih =>
    rintro x ⟨V, hV, hxV⟩; obtain ⟨p, hp, hsub⟩ := ih V hV hxV
    exact ⟨p, hp, hsub.trans (Set.subset_sUnion_of_mem hV)⟩

private def sym2Mat (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![A 0 0 * A 0 0, 2 * A 0 0 * A 0 1, A 0 1 * A 0 1],
    ![A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, A 0 1 * A 1 1],
    ![A 1 0 * A 1 0, 2 * A 1 0 * A 1 1, A 1 1 * A 1 1]]

private lemma sym2Mat_one : sym2Mat (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat]

private lemma sym2Mat_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    sym2Mat (A * B) = sym2Mat A * sym2Mat B := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def v₀ : Fin 3 → ℂ := ![1, 0, 1]

private lemma sym2Mat_mulVec_v₀ (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (sym2Mat A).mulVec v₀ =
      ![A 0 0 * A 0 0 + A 0 1 * A 0 1, A 0 0 * A 1 0 + A 0 1 * A 1 1,
        A 1 0 * A 1 0 + A 1 1 * A 1 1] := by
  ext i; fin_cases i <;> simp [sym2Mat, v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private def sym2Rep : GTop →* Matrix.GeneralLinearGroup (Fin 3) ℂ where
  toFun g :=
    { val := sym2Mat g.1.1, inv := sym2Mat g.1⁻¹.1
      val_inv := by rw [← sym2Mat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, sym2Mat_one]
      inv_val := by rw [← sym2Mat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, sym2Mat_one] }
  map_one' := Units.ext sym2Mat_one
  map_mul' g h := Units.ext (sym2Mat_mul g.1.1 h.1.1)

private lemma sym2Rep_isRegular : IsRegularRep GTop sym2Rep := by
  intro i j; let X : Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℂ := MvPolynomial.X
  fin_cases i <;> fin_cases j
  · exact ⟨X (0, 0) * X (0, 0), 0, fun g => by simp [sym2Rep, sym2Mat, X, Function.uncurry]⟩
  · exact ⟨2 * X (0, 0) * X (0, 1), 0, fun g => by simp [sym2Rep, sym2Mat, X, Function.uncurry]⟩
  · exact ⟨X (0, 1) * X (0, 1), 0, fun g => by simp [sym2Rep, sym2Mat, X, Function.uncurry]⟩
  · exact ⟨X (0, 0) * X (1, 0), 0, fun g => by simp [sym2Rep, sym2Mat, X, Function.uncurry]⟩
  · exact ⟨X (0, 0) * X (1, 1) + X (0, 1) * X (1, 0), 0, fun g => by simp [sym2Rep, sym2Mat, X, Function.uncurry]⟩
  · exact ⟨X (0, 1) * X (1, 1), 0, fun g => by simp [sym2Rep, sym2Mat, X, Function.uncurry]⟩
  · exact ⟨X (1, 0) * X (1, 0), 0, fun g => by simp [sym2Rep, sym2Mat, X, Function.uncurry]⟩
  · exact ⟨2 * X (1, 0) * X (1, 1), 0, fun g => by simp [sym2Rep, sym2Mat, X, Function.uncurry]⟩
  · exact ⟨X (1, 1) * X (1, 1), 0, fun g => by simp [sym2Rep, sym2Mat, X, Function.uncurry]⟩

private lemma sym2Rep_orbit :
    (Set.range fun g : GTop => (sym2Rep g).1.mulVec v₀) =
      {w : Fin 3 → ℂ | w 0 * w 2 - w 1 * w 1 ≠ 0} := by
  ext w; constructor
  · rintro ⟨g, rfl⟩
    change (sym2Mat g.1.1).mulVec v₀ 0 * (sym2Mat g.1.1).mulVec v₀ 2 -
      (sym2Mat g.1.1).mulVec v₀ 1 * (sym2Mat g.1.1).mulVec v₀ 1 ≠ 0
    rw [sym2Mat_mulVec_v₀]
    have hdet : Matrix.det g.1.1 ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit).ne_zero
    have hid : (g.1.1 0 0 * g.1.1 0 0 + g.1.1 0 1 * g.1.1 0 1) *
        (g.1.1 1 0 * g.1.1 1 0 + g.1.1 1 1 * g.1.1 1 1) -
        (g.1.1 0 0 * g.1.1 1 0 + g.1.1 0 1 * g.1.1 1 1) *
        (g.1.1 0 0 * g.1.1 1 0 + g.1.1 0 1 * g.1.1 1 1) = (Matrix.det g.1.1) ^ 2 := by
      rw [Matrix.det_fin_two]; ring
    simpa [hid] using pow_ne_zero 2 hdet
  · intro hw; change w 0 * w 2 - w 1 * w 1 ≠ 0 at hw
    by_cases h0 : w 0 ≠ 0
    · obtain ⟨r, hr⟩ := complex_exists_sq (w 0)
      have hr0 : r ≠ 0 := fun h => h0 (by simpa [h] using hr.symm)
      let s : ℂ := w 1 / r; obtain ⟨t, ht⟩ := complex_exists_sq (w 2 - s * s)
      have hdet : (m2 r 0 s t).det ≠ 0 := by
        rw [m2_det]; intro hrt; have hrt0 : r * t = 0 := by linear_combination hrt
        have hsq : (r * t) * (r * t) = w 0 * w 2 - w 1 * w 1 := by
          have : r * r * (t * t) = w 0 * (w 2 - (w 1 / r) * (w 1 / r)) := by rw [hr, ht]
          calc (r * t) * (r * t) = r * r * (t * t) := by ring
            _ = w 0 * w 2 - (w 0 / (r * r)) * (w 1 * w 1) := by rw [this]; field_simp
            _ = w 0 * w 2 - w 1 * w 1 := by rw [hr, div_self h0, one_mul]
        rw [hrt0, zero_mul] at hsq; exact hw hsq.symm
      refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (m2 r 0 s t) hdet, trivial⟩, ?_⟩
      change (sym2Mat (m2 r 0 s t)).mulVec v₀ = w; rw [sym2Mat_mulVec_v₀]; ext i; fin_cases i
      · simp [m2, hr]
      · simp [m2, s, mul_div_cancel₀ _ hr0]
      · simp [m2]; linear_combination ht
    · push Not at h0
      by_cases h2 : w 2 ≠ 0
      · obtain ⟨r, hr⟩ := complex_exists_sq (w 2)
        have hr0 : r ≠ 0 := fun h => h2 (by simpa [h] using hr.symm)
        let s : ℂ := w 1 / r; obtain ⟨t, ht⟩ := complex_exists_sq (-(s * s))
        have hdet : (m2 s t r 0).det ≠ 0 := by
          rw [m2_det]; intro htr; have htr0 : t * r = 0 := by linear_combination -htr
          have hsq : (t * r) * (t * r) = w 0 * w 2 - w 1 * w 1 := by
            calc (t * r) * (t * r) = (t * t) * (r * r) := by ring
              _ = -(w 1 / r * (w 1 / r)) * (r * r) := by rw [ht]
              _ = -(w 1 * w 1) := by field_simp
              _ = w 0 * w 2 - w 1 * w 1 := by rw [h0]; ring
          rw [htr0, zero_mul] at hsq; exact hw hsq.symm
        refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (m2 s t r 0) hdet, trivial⟩, ?_⟩
        change (sym2Mat (m2 s t r 0)).mulVec v₀ = w; rw [sym2Mat_mulVec_v₀]; ext i; fin_cases i
        · simp [m2]; rw [h0]; linear_combination ht
        · simp [m2, s, div_mul_cancel₀ _ hr0]
        · simp [m2, hr]
      · push Not at h2
        have h1 : w 1 ≠ 0 := fun h1 => hw (by simp [h0, h1, h2])
        obtain ⟨u, hu⟩ := complex_exists_sq (w 1 / 2)
        have hdet : (m2 u (-Complex.I * u) u (Complex.I * u)).det ≠ 0 := by
          rw [m2_det, show u * (Complex.I * u) - -Complex.I * u * u = Complex.I * w 1 by
            linear_combination 2 * Complex.I * hu]
          exact mul_ne_zero Complex.I_ne_zero h1
        refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (m2 u (-Complex.I * u) u (Complex.I * u)) hdet, trivial⟩, ?_⟩
        change (sym2Mat (m2 u (-Complex.I * u) u (Complex.I * u))).mulVec v₀ = w
        rw [sym2Mat_mulVec_v₀]; ext i; fin_cases i
        · simp [m2]; rw [h0]; linear_combination (u * u) * Complex.I_sq
        · simp [m2]; linear_combination 2 * hu - (u * u) * Complex.I_sq
        · simp [m2]; rw [h2]; linear_combination (u * u) * Complex.I_sq

private lemma gl2_zariski_connected : @IsConnected _ (glZariskiTop 2) (GTop : Set GL2) := by
  let _ : TopologicalSpace GL2 := glZariskiTop 2
  have _ : Infinite ℂ := Infinite.of_injective Nat.cast Nat.cast_injective
  refine ⟨⟨1, trivial⟩, fun U V hU hV _ ⟨g₁, _, hg₁⟩ ⟨g₂, _, hg₂⟩ => ?_⟩
  rcases (@isOpen_induced_iff _ _ (zariskiTop (Fin 2 × Fin 2)) _ _).mp hU with ⟨U', hU', rfl⟩
  rcases (@isOpen_induced_iff _ _ (zariskiTop (Fin 2 × Fin 2)) _ _).mp hV with ⟨V', hV', rfl⟩
  obtain ⟨p, hp, hpU⟩ := exists_principal_open hU' hg₁
  obtain ⟨q, hq, hqV⟩ := exists_principal_open hV' hg₂
  let d : MvPolynomial (Fin 2 × Fin 2) ℂ :=
    MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)
  have hd0 : d ≠ 0 := fun h => by
    have h1 := congrArg (MvPolynomial.eval (Function.uncurry (1 : Matrix (Fin 2) (Fin 2) ℂ))) h
    simp [d, Function.uncurry] at h1
  have hprod : p * q * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fun h => hp (by simp [h])) (fun h => hq (by simp [h]))) hd0
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x (p * q * d) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod (MvPolynomial.funext fun x => by simpa using hall x)
  simp only [map_mul, mul_ne_zero_iff] at hx
  let A : Matrix (Fin 2) (Fin 2) ℂ := Function.curry x
  have hdetA : Matrix.det A ≠ 0 := by rw [Matrix.det_fin_two]; simpa [d, A] using hx.2
  let g : GL2 := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdetA
  have hfg : Function.uncurry g.1 = x := by ext ⟨i, j⟩; rfl
  exact ⟨g, trivial, hpU (by simpa [hfg] using hx.1.1), hqV (by simpa [hfg] using hx.1.2)⟩

private lemma pow_mulVec_of_eig {N : Matrix (Fin 2) (Fin 2) ℂ} {v : Fin 2 → ℂ} {ev : ℂ}
    (hv : N.mulVec v = ev • v) : ∀ k : ℕ, (N ^ k).mulVec v = (ev ^ k) • v
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, pow_mulVec_of_eig hv k,
      smul_smul, mul_comm, pow_succ]

private lemma nilpotent_two_trace_and_sq {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : IsNilpotent N) :
    N 0 0 + N 1 1 = 0 ∧ N * N = 0 := by
  obtain ⟨k, hk⟩ := hN
  have heig : ∀ ev : ℂ, (N 0 0 - ev) * (N 1 1 - ev) - N 0 1 * N 1 0 = 0 → ev = 0 := by
    intro ev hdet
    have hv : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ N.mulVec v = ev • v := by
      by_cases h01 : N 0 1 ≠ 0
      · refine ⟨![N 0 1, -(N 0 0 - ev)], fun h => h01 (by simpa using congrFun h 0), ?_⟩
        ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hdet
      · push Not at h01
        by_cases h11 : N 1 1 - ev = 0
        · refine ⟨![0, 1], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 1), ?_⟩
          ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination h11
        · have h00 : N 0 0 - ev = 0 := by
            rw [h01, zero_mul, sub_zero] at hdet; exact (mul_eq_zero.mp hdet).resolve_right h11
          refine ⟨![N 1 1 - ev, -N 1 0], fun h => h11 (by simpa using congrFun h 0), ?_⟩
          ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]; exact Or.inl (sub_eq_zero.mp h00)
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rcases hv with ⟨v, hv0, hve⟩
    have hpow := pow_mulVec_of_eig hve k; rw [hk, Matrix.zero_mulVec] at hpow
    have hevk : ev ^ k = 0 := by
      by_contra hne; apply hv0; ext i
      have hi := congrFun hpow.symm i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hne
    exact eq_zero_of_pow_eq_zero hevk
  let tr : ℂ := N 0 0 + N 1 1; let dt : ℂ := N 0 0 * N 1 1 - N 0 1 * N 1 0
  obtain ⟨δ, hδ⟩ := complex_exists_sq (tr * tr - 4 * dt)
  have h1 : (tr + δ) / 2 = 0 := heig _ (by dsimp [tr, dt]; linear_combination (1 / 4 : ℂ) * hδ)
  have h2 : (tr - δ) / 2 = 0 := heig _ (by dsimp [tr, dt]; linear_combination (1 / 4 : ℂ) * hδ)
  have htr : tr = 0 := by linear_combination h1 + h2
  have hδ0 : δ = 0 := by linear_combination h1 - h2
  have hdt : dt = 0 := by rw [htr, hδ0] at hδ; linear_combination (1 / 4 : ℂ) * hδ
  refine ⟨htr, ?_⟩
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  · linear_combination N 0 0 * htr - hdt
  · linear_combination N 0 1 * htr
  · linear_combination N 1 0 * htr
  · linear_combination N 1 1 * htr - hdt

private lemma gl2_isReductive : IsReductive GTop := by
  intro U hUnorm _ _ hUunip
  rw [eq_bot_iff]; intro u hu; change u = 1; by_contra hu1
  let A : Matrix (Fin 2) (Fin 2) ℂ := u.1.1; let N : Matrix (Fin 2) (Fin 2) ℂ := A - 1
  have hN0 : N ≠ 0 := fun hN => hu1 (Subtype.ext <| Units.ext <| sub_eq_zero.mp hN)
  have ⟨_, hNsq⟩ := nilpotent_two_trace_and_sq (hUunip u hu)
  obtain ⟨v, hw0⟩ : ∃ v : Fin 2 → ℂ, N.mulVec v ≠ 0 := by
    by_contra h; push Not at h; apply hN0; ext i j
    fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (h ![1, 0]) i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (h ![0, 1]) i
  let w : Fin 2 → ℂ := N.mulVec v
  have hNw : N.mulVec w = 0 := by
    change N.mulVec (N.mulVec v) = 0; rw [Matrix.mulVec_mulVec, hNsq, Matrix.zero_mulVec]
  let P : Matrix (Fin 2) (Fin 2) ℂ := m2 (w 0) (v 0) (w 1) (v 1)
  have hdetP : P.det ≠ 0 := by
    rw [m2_det]; intro hdet; have hlin : w 0 * v 1 = v 0 * w 1 := sub_eq_zero.mp hdet
    by_cases hw00 : w 0 ≠ 0
    · have hveq : v = (v 0 / w 0) • w := by
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ hw00]
        · simp only [Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, eq_div_iff hw00, mul_comm]; exact hlin
      exact hw0 (by rw [hveq, Matrix.mulVec_smul, hNw, smul_zero])
    · push Not at hw00
      have hw10 : w 1 ≠ 0 := fun hw1 => hw0 (by ext i; fin_cases i <;> assumption)
      have hv00 : v 0 = 0 := by
        rw [hw00, zero_mul] at hlin; exact (mul_eq_zero.mp hlin.symm).resolve_right hw10
      have hveq : v = (v 1 / w 1) • w := by
        ext i; fin_cases i <;> simp [hv00, hw00, div_mul_cancel₀ _ hw10]
      exact hw0 (by rw [hveq, Matrix.mulVec_smul, hNw, smul_zero])
  let gP : GTop := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero P hdetP, trivial⟩
  let J : Matrix (Fin 2) (Fin 2) ℂ := m2 1 1 0 1
  have hNP : A * P = P * J := by
    have hAP : N * P = P * m2 0 1 0 0 := by
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      have hiw := congrFun hNw i; have hiv : (N.mulVec v) i = w i := rfl
      fin_cases i <;> fin_cases j <;> simp [P, m2]
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hiw
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hiv
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hiw
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hiv
    have hJ : J = m2 0 1 0 0 + 1 := by
      ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp [J, m2]
    rw [(sub_add_cancel A 1).symm, add_mul, one_mul, hAP, hJ, mul_add, mul_one]
  let uJ : GTop := gP⁻¹ * u * gP
  have huJ_mem : uJ ∈ U := by simpa [uJ, mul_assoc] using hUnorm.conj_mem u hu gP⁻¹
  have huJ_val : uJ.1.1 = J := by
    have hPP : gP.1.1 * gP.1⁻¹.1 = 1 := gP.1.mul_inv
    have hPP' : gP.1⁻¹.1 * gP.1.1 = 1 := gP.1.inv_mul
    have hmul : gP.1.1 * uJ.1.1 = gP.1.1 * J := by
      change P * (gP.1⁻¹.1 * A * P) = P * J
      rw [← mul_assoc, ← mul_assoc, show P * gP.1⁻¹.1 = 1 from hPP, one_mul, hNP]
    calc uJ.1.1 = (gP.1⁻¹.1 * gP.1.1) * uJ.1.1 := by rw [hPP', one_mul]
      _ = gP.1⁻¹.1 * (gP.1.1 * J) := by rw [mul_assoc, hmul]
      _ = J := by rw [← mul_assoc, hPP', one_mul]
  let W : Matrix (Fin 2) (Fin 2) ℂ := m2 0 1 1 0
  have hWW : W * W = 1 := by rw [m2_mul, m2_one]; exact m2_eq (by ring) (by ring) (by ring) (by ring)
  let gW : GTop := ⟨⟨W, W, hWW, hWW⟩, trivial⟩
  let uJT : GTop := gW * uJ * gW⁻¹
  have huJT_mem : uJT ∈ U := hUnorm.conj_mem uJ huJ_mem gW
  have huJT_val : uJT.1.1 = m2 1 0 1 1 := by
    change W * uJ.1.1 * W = m2 1 0 1 1
    rw [huJ_val, m2_mul, m2_mul]; exact m2_eq (by ring) (by ring) (by ring) (by ring)
  have htr := (nilpotent_two_trace_and_sq (hUunip (uJ * uJT) (U.mul_mem huJ_mem huJT_mem))).1
  have hval : (uJ * uJT).1.1 = m2 2 1 1 1 := by
    change uJ.1.1 * uJT.1.1 = m2 2 1 1 1
    rw [huJ_val, huJT_val, m2_mul]; exact m2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Matrix.sub_apply, Matrix.sub_apply, hval] at htr; simp [m2] at htr; norm_num at htr

private def SO2 : Subgroup GTop where
  carrier := {g : GTop | g.1.1 * g.1.1ᵀ = 1 ∧ Matrix.det g.1.1 = 1}
  mul_mem' {a b} ha hb := ⟨by
    change (a.1.1 * b.1.1) * (a.1.1 * b.1.1)ᵀ = 1
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc b.1.1, hb.1, one_mul, ha.1],
    by change Matrix.det (a.1.1 * b.1.1) = 1; rw [Matrix.det_mul, ha.2, hb.2, mul_one]⟩
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' {a} ha := by
    have hinv : a.1⁻¹.1 = a.1.1ᵀ := by
      calc a.1⁻¹.1 = a.1⁻¹.1 * (a.1.1 * a.1.1ᵀ) := by rw [ha.1, mul_one]
        _ = (a.1⁻¹.1 * a.1.1) * a.1.1ᵀ := by rw [mul_assoc]
        _ = a.1.1ᵀ := by rw [a.1.inv_mul, one_mul]
    exact ⟨by change a.1⁻¹.1 * (a.1⁻¹.1)ᵀ = 1; rw [hinv, Matrix.transpose_transpose, ← hinv]; exact a.1.inv_mul,
      by change Matrix.det a.1⁻¹.1 = 1; rw [hinv, Matrix.det_transpose, ha.2]⟩

private noncomputable def phiMat (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  m2 ((t + t⁻¹) / 2) (Complex.I * (t⁻¹ - t) / 2) (Complex.I * (t - t⁻¹) / 2) ((t + t⁻¹) / 2)

private lemma phiMat_det {t : ℂ} (ht : t ≠ 0) : (phiMat t).det = 1 := by
  rw [phiMat, m2_det]; field_simp [ht]; linear_combination (t ^ 2 - 1) ^ 2 * Complex.I_sq

private lemma phiMat_orth {t : ℂ} (ht : t ≠ 0) : phiMat t * (phiMat t)ᵀ = 1 := by
  rw [phiMat, m2_transpose, m2_mul, m2_one]
  refine m2_eq ?_ (by ring) (by ring) ?_
  · field_simp [ht]; linear_combination (t ^ 2 - 1) ^ 2 * Complex.I_sq
  · field_simp [ht]; linear_combination (t ^ 2 - 1) ^ 2 * Complex.I_sq

private noncomputable def phi (t : ℂˣ) : SO2 :=
  ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (phiMat t.1) (by rw [phiMat_det t.ne_zero]; exact one_ne_zero),
    trivial⟩, ⟨phiMat_orth t.ne_zero, phiMat_det t.ne_zero⟩⟩

private lemma so2_eq_phi (g : SO2) : ∃ t : ℂˣ, phi t = g := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := g.1.1.1
  have h00 : A 0 0 * A 0 0 + A 0 1 * A 0 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.2.1 0) 0
  have h01 : A 0 0 * A 1 0 + A 0 1 * A 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun g.2.1 0) 1
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2.2
  have hd : A 1 1 = A 0 0 := by linear_combination A 0 0 * hdet + A 0 1 * h01 - A 1 1 * h00
  have hb : A 0 1 = -A 1 0 := by linear_combination -(A 0 1 * hdet) + A 0 0 * h01 - A 1 0 * h00
  have hsq : A 0 0 * A 0 0 + A 1 0 * A 1 0 = 1 := by rw [hb] at h00; linear_combination h00
  let tval : ℂ := A 0 0 - Complex.I * A 1 0; let tinv : ℂ := A 0 0 + Complex.I * A 1 0
  have hmul : tval * tinv = 1 := by dsimp [tval, tinv]; linear_combination hsq - (A 1 0) ^ 2 * Complex.I_sq
  let t : ℂˣ := ⟨tval, tinv, hmul, by rw [mul_comm]; exact hmul⟩
  refine ⟨t, Subtype.ext <| Subtype.ext <| Units.ext ?_⟩
  change phiMat t.1 = A; have htinv : t.1⁻¹ = tinv := inv_eq_of_mul_eq_one_right hmul
  rw [phiMat, m2_eta A, htinv]; dsimp [t, tval, tinv]
  exact m2_eq (by ring) (by rw [hb]; linear_combination A 1 0 * Complex.I_sq)
    (by linear_combination -A 1 0 * Complex.I_sq) (by rw [hd]; ring)

private lemma eval_phiMat_poly (r : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    ∃ (k : ℕ) (Q : Polynomial ℂ), ∀ t : ℂ, t ≠ 0 →
      t ^ k * MvPolynomial.eval (Function.uncurry (phiMat t)) r = Q.eval t := by
  induction r using MvPolynomial.induction_on with
  | C c => exact ⟨0, Polynomial.C c, fun _ _ => by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨kp, Qp, hQp⟩; rcases ihq with ⟨kq, Qq, hQq⟩
    refine ⟨kp + kq, Polynomial.X ^ kq * Qp + Polynomial.X ^ kp * Qq, fun t ht => ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, ← hQp t ht, ← hQq t ht]; ring
  | mul_X p ij ihp =>
    rcases ihp with ⟨kp, Qp, hQp⟩; rcases ij with ⟨i, j⟩
    have hentry : ∃ P : Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → t * phiMat t i j = P.eval t := by
      fin_cases i <;> fin_cases j
      · exact ⟨Polynomial.C (1 / 2) * (Polynomial.X ^ 2 + 1), fun t ht => by simp [phiMat, m2]; field_simp [ht]⟩
      · exact ⟨Polynomial.C (Complex.I / 2) * (1 - Polynomial.X ^ 2), fun t ht => by simp [phiMat, m2]; field_simp [ht]⟩
      · exact ⟨Polynomial.C (Complex.I / 2) * (Polynomial.X ^ 2 - 1), fun t ht => by simp [phiMat, m2]; field_simp [ht]⟩
      · exact ⟨Polynomial.C (1 / 2) * (Polynomial.X ^ 2 + 1), fun t ht => by simp [phiMat, m2]; field_simp [ht]⟩
    rcases hentry with ⟨P, hP⟩
    refine ⟨kp + 1, Qp * P, fun t ht => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, Polynomial.eval_mul, ← hQp t ht, ← hP t ht]
    change t ^ (kp + 1) * (MvPolynomial.eval (Function.uncurry (phiMat t)) p * phiMat t i j) = _; ring

private lemma so2_isReductive : IsReductive (SO2.map GTop.subtype) := by
  intro U _ _ _ hUunip
  rw [eq_bot_iff]; intro u hu; change u = 1
  rcases u.2 with ⟨g, hg, hge⟩; obtain ⟨t, ht⟩ := so2_eq_phi ⟨g, hg⟩
  have htr := (nilpotent_two_trace_and_sq (hUunip u hu)).1
  have hA : u.1.1 = phiMat t.1 :=
    (congrArg Units.val hge.symm).trans (congrArg (fun z : SO2 => z.1.1.1) ht.symm)
  rw [Matrix.sub_apply, Matrix.sub_apply, hA] at htr
  simp only [phiMat, m2, cons_val_zero, cons_val_one, Matrix.one_apply_eq] at htr
  have ht1 : t.1 = 1 := by
    have hsum : t.1 + t.1⁻¹ = 2 := by linear_combination htr
    have hmul : (t.1 - 1) ^ 2 = 0 := by
      have := congrArg (fun z => t.1 * z) hsum
      simp only [mul_add, mul_inv_cancel₀ t.ne_zero] at this; linear_combination this
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hmul)
  apply Subtype.ext; apply Units.ext; change u.1.1 = 1; rw [hA, ht1, phiMat, m2_one]
  exact m2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma so2_le_commutator (g : SO2) : (g : GTop) ∈ commutator GTop := by
  obtain ⟨t, rfl⟩ := so2_eq_phi g
  let P : Matrix (Fin 2) (Fin 2) ℂ := m2 1 1 (-Complex.I) Complex.I
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := m2 (1 / 2) (Complex.I / 2) (1 / 2) (-Complex.I / 2)
  have hPPinv : P * Pinv = 1 := by
    rw [m2_mul, m2_one]; exact m2_eq (by ring) (by ring) (by ring) (by ring_nf; rw [Complex.I_sq]; ring)
  have hPinvP : Pinv * P = 1 := by
    rw [m2_mul, m2_one]
    exact m2_eq (by ring_nf; rw [Complex.I_sq]; ring) (by ring_nf; rw [Complex.I_sq]; ring)
      (by ring_nf; rw [Complex.I_sq]; ring) (by ring_nf; rw [Complex.I_sq]; ring)
  let D : Matrix (Fin 2) (Fin 2) ℂ := m2 t.1⁻¹ 0 0 1
  let Dinv : Matrix (Fin 2) (Fin 2) ℂ := m2 t.1 0 0 1
  let W : Matrix (Fin 2) (Fin 2) ℂ := m2 0 1 1 0
  have hDD : D * Dinv = 1 := by
    rw [m2_mul, m2_one]; exact m2_eq (by simp) (by ring) (by ring) (by ring)
  have hDD' : Dinv * D = 1 := by
    rw [m2_mul, m2_one]; exact m2_eq (by simp) (by ring) (by ring) (by ring)
  have hWW : W * W = 1 := by rw [m2_mul, m2_one]; exact m2_eq (by ring) (by ring) (by ring) (by ring)
  let gP : GTop := ⟨⟨P, Pinv, hPPinv, hPinvP⟩, trivial⟩
  let gD : GTop := ⟨⟨D, Dinv, hDD, hDD'⟩, trivial⟩
  let gW : GTop := ⟨⟨W, W, hWW, hWW⟩, trivial⟩
  let X : GTop := gP * gD * gP⁻¹; let Y : GTop := gP * gW * gP⁻¹
  have hcomm : X * Y * X⁻¹ * Y⁻¹ = (phi t : GTop) := by
    rw [show X * Y * X⁻¹ * Y⁻¹ = gP * (gD * gW * gD⁻¹ * gW⁻¹) * gP⁻¹ by dsimp [X, Y]; group]
    apply Subtype.ext; apply Units.ext; change P * (D * W * Dinv * W) * Pinv = phiMat t.1
    rw [phiMat, m2_mul, m2_mul, m2_mul, m2_mul, m2_mul]
    exact m2_eq (by ring) (by ring) (by ring) (by ring_nf; rw [Complex.I_sq]; ring)
  rw [commutator_eq_closure]
  exact Subgroup.subset_closure ⟨X, Y, by rw [commutatorElement_def, hcomm]⟩

private lemma so2_comm (a b : SO2) : a * b = b * a := by
  obtain ⟨ta, rfl⟩ := so2_eq_phi a; obtain ⟨tb, rfl⟩ := so2_eq_phi b
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  change phiMat ta.1 * phiMat tb.1 = phiMat tb.1 * phiMat ta.1
  rw [phiMat, phiMat, m2_mul, m2_mul]; exact m2_eq (by ring) (by ring) (by ring) (by ring)

end OMA.P_mo_296908

open OMA.P_mo_296908 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296908.main) := by
  intro hmain
  let Stab := {g : GTop // (sym2Rep g).1.mulVec v₀ = v₀}
  let tG : TopologicalSpace GTop := (glZariskiTop 2).induced Subtype.val
  let tStab : TopologicalSpace Stab := tG.induced Subtype.val
  have htop_eq : tStab = (zariskiTop (Fin 2 × Fin 2)).induced
      (fun x : Stab => Function.uncurry x.1.1.1) := by
    simp only [tStab, tG, glZariskiTop, induced_compose]; rfl
  have hstab_iff : ∀ g : GTop, (sym2Rep g).1.mulVec v₀ = v₀ ↔ g.1.1 * g.1.1ᵀ = 1 := by
    intro g; change (sym2Mat g.1.1).mulVec v₀ = v₀ ↔ g.1.1 * g.1.1ᵀ = 1
    rw [sym2Mat_mulVec_v₀]; constructor
    · intro h; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j
      · simpa [v₀] using congrFun h 0
      · simpa [v₀] using congrFun h 1
      · have h1 := congrFun h 1; simp [v₀] at h1; simp; linear_combination h1
      · simpa [v₀] using congrFun h 2
    · intro h; ext i; fin_cases i
      · simpa [v₀, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
      · simpa [v₀, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
      · simpa [v₀, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
  have horbit_open : @IsOpen _ (zariskiTop (Fin 3))
      (Set.range fun g : GTop => (sym2Rep g).1.mulVec v₀) := by
    rw [sym2Rep_orbit]
    exact TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 1,
        Set.ext fun w => by simp [MvPolynomial.eval_X]⟩
  have hZ_cc : ∀ g : GTop, g ∈ SO2 ↔ ∃ hg : (sym2Rep g).1.mulVec v₀ = v₀,
      (⟨g, hg⟩ : Stab) ∈ @connectedComponent Stab tStab ⟨1, by simp⟩ := by
    let S : Set Stab := {x : Stab | Matrix.det x.1.1.1 = 1}
    have hS_one : (⟨1, by simp⟩ : Stab) ∈ S := by
      change Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1; simp
    have hdet_pm : ∀ x : Stab, Matrix.det x.1.1.1 = 1 ∨ Matrix.det x.1.1.1 = -1 := by
      intro x
      have hsq : Matrix.det x.1.1.1 * Matrix.det x.1.1.1 = 1 := by
        calc Matrix.det x.1.1.1 * Matrix.det x.1.1.1
            = Matrix.det x.1.1.1 * Matrix.det x.1.1.1ᵀ := by rw [Matrix.det_transpose]
          _ = Matrix.det (x.1.1.1 * x.1.1.1ᵀ) := (Matrix.det_mul _ _).symm
          _ = 1 := by rw [(hstab_iff x.1).mp x.2, Matrix.det_one]
      rcases mul_eq_zero.mp (show (Matrix.det x.1.1.1 - 1) * (Matrix.det x.1.1.1 + 1) = 0 by
        linear_combination hsq) with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hS_open : @IsOpen Stab tStab S := by
      let p : MvPolynomial (Fin 2 × Fin 2) ℂ :=
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) + 1
      have hS_eq : S = (fun x : Stab => Function.uncurry x.1.1.1) ⁻¹' {y | MvPolynomial.eval y p ≠ 0} := by
        ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, p, map_add, map_sub, map_mul,
          MvPolynomial.eval_X, map_one, Function.uncurry]
        rw [← Matrix.det_fin_two x.1.1.1]
        rcases hdet_pm x with h1 | h2
        · simp [h1]
        · simp [h2]; norm_num
      rw [htop_eq, hS_eq]
      exact @isOpen_induced _ _ (zariskiTop (Fin 2 × Fin 2)) _ _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, rfl⟩)
    have hS_closed : @IsClosed Stab tStab S := by
      let p : MvPolynomial (Fin 2 × Fin 2) ℂ :=
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) - 1
      have hSc_eq : Sᶜ = (fun x : Stab => Function.uncurry x.1.1.1) ⁻¹' {y | MvPolynomial.eval y p ≠ 0} := by
        ext x; simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, p, map_sub,
          map_mul, MvPolynomial.eval_X, map_one, Function.uncurry]
        rw [← Matrix.det_fin_two x.1.1.1]; exact sub_ne_zero.symm
      rw [← @isOpen_compl_iff Stab S tStab, htop_eq, hSc_eq]
      exact @isOpen_induced _ _ (zariskiTop (Fin 2 × Fin 2)) _ _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, rfl⟩)
    have hS_conn : @IsConnected Stab tStab S := by
      let _ : TopologicalSpace Stab := tStab
      have _ : Infinite ℂ := Infinite.of_injective Nat.cast Nat.cast_injective
      refine ⟨⟨⟨1, by simp⟩, hS_one⟩, fun U V hU hV _ ⟨x₁, hx₁S, hx₁U⟩ ⟨x₂, hx₂S, hx₂V⟩ => ?_⟩
      rw [htop_eq] at hU hV
      rcases (@isOpen_induced_iff _ _ (zariskiTop (Fin 2 × Fin 2)) _ _).mp hU with ⟨U', hU', rfl⟩
      rcases (@isOpen_induced_iff _ _ (zariskiTop (Fin 2 × Fin 2)) _ _).mp hV with ⟨V', hV', rfl⟩
      obtain ⟨p, hp, hpU⟩ := exists_principal_open hU' hx₁U
      obtain ⟨q, hq, hqV⟩ := exists_principal_open hV' hx₂V
      obtain ⟨t₁, ht₁⟩ := so2_eq_phi ⟨x₁.1, (hstab_iff x₁.1).mp x₁.2, hx₁S⟩
      obtain ⟨t₂, ht₂⟩ := so2_eq_phi ⟨x₂.1, (hstab_iff x₂.1).mp x₂.2, hx₂S⟩
      obtain ⟨k₁, Q₁, hQ₁⟩ := eval_phiMat_poly p; obtain ⟨k₂, Q₂, hQ₂⟩ := eval_phiMat_poly q
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 => by
        have h1 := hQ₁ t₁.1 t₁.ne_zero; rw [h0, Polynomial.eval_zero] at h1
        have heq : Function.uncurry (phiMat t₁.1) = Function.uncurry x₁.1.1.1 :=
          congrArg (fun z : SO2 => Function.uncurry z.1.1.1) ht₁
        rw [heq] at h1; exact mul_ne_zero (pow_ne_zero k₁ t₁.ne_zero) hp h1
      have hQ₂_ne : Q₂ ≠ 0 := fun h0 => by
        have h2 := hQ₂ t₂.1 t₂.ne_zero; rw [h0, Polynomial.eval_zero] at h2
        have heq : Function.uncurry (phiMat t₂.1) = Function.uncurry x₂.1.1.1 :=
          congrArg (fun z : SO2 => Function.uncurry z.1.1.1) ht₂
        rw [heq] at h2; exact mul_ne_zero (pow_ne_zero k₂ t₂.ne_zero) hq h2
      let Q : Polynomial ℂ := Polynomial.X * Q₁ * Q₂
      have hQ_ne : Q ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hQ₁_ne) hQ₂_ne
      obtain ⟨t, _, ht⟩ := Set.Infinite.exists_notMem_finset
        (Set.infinite_univ : (Set.univ : Set ℂ).Infinite) Q.roots.toFinset
      have hQev : Q.eval t ≠ 0 := fun hev => ht ((Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hQ_ne).mpr hev))
      have ht0 : t ≠ 0 := fun h => hQev (by simp [Q, h])
      have htQ₁ : Q₁.eval t ≠ 0 := fun h => hQev (by simp [Q, h])
      have htQ₂ : Q₂.eval t ≠ 0 := fun h => hQev (by simp [Q, h])
      let tu : ℂˣ := Units.mk0 t ht0
      let x : Stab := ⟨(phi tu).1, (hstab_iff _).mpr (phi tu).2.1⟩
      refine ⟨x, (phi tu).2.2, hpU fun h0 => htQ₁ ?_, hqV fun h0 => htQ₂ ?_⟩
      · have h1 := hQ₁ t ht0; change t ^ k₁ * MvPolynomial.eval (Function.uncurry x.1.1.1) p = _ at h1
        rw [h0, mul_zero] at h1; exact h1.symm
      · have h2 := hQ₂ t ht0; change t ^ k₂ * MvPolynomial.eval (Function.uncurry x.1.1.1) q = _ at h2
        rw [h0, mul_zero] at h2; exact h2.symm
    have hcc_eq : @connectedComponent Stab tStab ⟨1, by simp⟩ = S := by
      let _ : TopologicalSpace Stab := tStab
      exact Set.Subset.antisymm (IsClopen.connectedComponent_subset ⟨hS_closed, hS_open⟩ hS_one)
        (hS_conn.isPreconnected.subset_connectedComponent hS_one)
    intro g; constructor
    · intro hg; exact ⟨(hstab_iff g).mpr hg.1, by rw [hcc_eq]; exact hg.2⟩
    · rintro ⟨hg_stab, hg_cc⟩; rw [hcc_eq] at hg_cc; exact ⟨(hstab_iff g).mp hg_stab, hg_cc⟩
  have hfin := hmain 2 3 GTop sym2Rep v₀ SO2 (@isClosed_univ _ (glZariskiTop 2))
    gl2_zariski_connected sym2Rep_isRegular horbit_open hZ_cc gl2_isReductive so2_isReductive
  have hinf : Set.Infinite ((Abelianization.map SO2.subtype).ker : Set (Abelianization SO2)) := by
    have _ : Infinite ℂˣ := Infinite.of_injective
      (fun n : ℕ => Units.mk0 ((n + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) fun a b h =>
        Nat.succ.inj (Nat.cast_injective (congrArg Units.val h))
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℂˣ => Abelianization.of (phi t)) ?_ fun t => ?_
    · intro t₁ t₂ h
      have hcomm_bot : commutator SO2 = ⊥ := by
        rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]
        rintro x ⟨a, b, rfl⟩
        simp only [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_def]
        rw [so2_comm a b]; group
      have hdiv : phi t₁ * (phi t₂)⁻¹ ∈ commutator SO2 :=
        (QuotientGroup.eq_one_iff _).mp
          (show Abelianization.of (phi t₁ * (phi t₂)⁻¹) = 1 by
            dsimp only at h; rw [map_mul, map_inv, h, mul_inv_cancel])
      rw [hcomm_bot, Subgroup.mem_bot] at hdiv
      have hmat : phiMat t₁.1 = phiMat t₂.1 := congrArg (fun z : SO2 => z.1.1.1) (mul_inv_eq_one.mp hdiv)
      have h00 := congrFun (congrFun hmat 0) 0; have h10 := congrFun (congrFun hmat 1) 0
      simp only [phiMat, m2, cons_val_zero, cons_val_one] at h00 h10
      apply Units.ext
      have ht : t₁.1 = (t₁.1 + t₁.1⁻¹) / 2 - Complex.I * (Complex.I * (t₁.1 - t₁.1⁻¹) / 2) := by
        ring_nf; rw [Complex.I_sq]; ring
      have ht' : t₂.1 = (t₂.1 + t₂.1⁻¹) / 2 - Complex.I * (Complex.I * (t₂.1 - t₂.1⁻¹) / 2) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [ht, ht', h00, h10]
    · change Abelianization.map SO2.subtype (Abelianization.of (phi t)) = 1
      rw [Abelianization.map_of]
      exact (QuotientGroup.eq_one_iff _).mpr (so2_le_commutator (phi t))
  exact hinf hfin
