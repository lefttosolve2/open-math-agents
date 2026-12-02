import OMAStatements.S_mo_409717
import Mathlib

namespace OMA.S_mo_409717

open Filter
open scoped Topology

private noncomputable def fEx (z : Fin 2 → ℂ) : ℂ :=
  (Complex.exp (z 1) - 1) * Complex.exp (1 / z 0)

private lemma irred_X0 : Irreducible (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) := by
  let e := MvPolynomial.finSuccEquiv ℂ 1
  have he : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hirr : Irreducible (Polynomial.X : Polynomial (MvPolynomial (Fin 1) ℂ)) :=
    Polynomial.prime_X.irreducible
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  simpa [he] using hirr

private lemma analytic_fEx : AnalyticOnNhd ℂ fEx (offZero (MvPolynomial.X 0)) := by
  intro z hz
  have hz0 : z 0 ≠ 0 := by simpa [offZero] using hz
  have hp0 : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w 0) z :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt z
  have hp1 : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w 1) z :=
    (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt z
  have hexp : ∀ c : ℂ, AnalyticAt ℂ Complex.exp c := fun c =>
    (Complex.differentiable_exp.differentiableOn (s := Set.univ)).analyticAt Filter.univ_mem
  have h1 : AnalyticAt ℂ (fun w : Fin 2 → ℂ => Complex.exp (w 1) - 1) z :=
    (AnalyticAt.comp (g := Complex.exp) (f := fun w : Fin 2 → ℂ => w 1) (hexp (z 1)) hp1).sub
      analyticAt_const
  have hinv_id : AnalyticAt ℂ (fun c : ℂ => c⁻¹) (z 0) :=
    (analyticAt_id (𝕜 := ℂ)).inv hz0
  have hinv : AnalyticAt ℂ (fun w : Fin 2 → ℂ => 1 / w 0) z := by
    have := AnalyticAt.comp (g := fun c : ℂ => c⁻¹) (f := fun w : Fin 2 → ℂ => w 0) hinv_id hp0
    simpa only [Function.comp_def, ← one_div] using this
  have h2 : AnalyticAt ℂ (fun w : Fin 2 → ℂ => Complex.exp (1 / w 0)) z :=
    AnalyticAt.comp (g := Complex.exp) (f := fun w : Fin 2 → ℂ => 1 / w 0) (hexp (1 / z 0)) hinv
  exact h1.mul h2

private lemma restrictX0_eval (b : MvPolynomial (Fin 2) ℂ) (y : ℂ) :
    (MvPolynomial.eval₂ Polynomial.C (Fin.cases 0 (fun _ => Polynomial.X)) b).eval y =
      MvPolynomial.eval ![0, y] b := by
  induction b using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, Polynomial.eval_mul, hp]
    congr 1
    fin_cases i
    · simp
    · change Polynomial.eval y Polynomial.X = y
      simp

private lemma exists_nonroot_of_inj {P : Polynomial ℂ} (hP : P ≠ 0) {φ : ℕ → ℂ}
    (hinj : Function.Injective φ) : ∃ m : ℕ, P.eval (φ m) ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : (Finset.range (P.roots.toFinset.card + 1)).image φ ⊆ P.roots.toFinset := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨m, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact h m
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  omega

private lemma not_extends :
    ¬ ∃ k : ℕ, generalOn (MvPolynomial.X 0) (extendsNear (MvPolynomial.X 0) (MvPolynomial.X 0) fEx k) := by
  rintro ⟨k, b, ⟨x0, hx0, hbx0⟩, hgen⟩
  let P : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C (Fin.cases 0 (fun _ => Polynomial.X)) b
  have hPne : P ≠ 0 := by
    intro h0
    have hx0_eq : x0 = ![0, x0 1] := by
      ext i; fin_cases i
      · simpa using hx0
      · rfl
    have hev : P.eval (x0 1) = MvPolynomial.eval x0 b := by
      rw [restrictX0_eval, ← hx0_eq]
    rw [h0, Polynomial.eval_zero] at hev
    exact hbx0 hev.symm
  have hinj1 : Function.Injective (fun j : ℕ => ((j + 1 : ℕ) : ℂ)) := by
    intro a b hab
    have hnat : a + 1 = b + 1 := Nat.cast_injective hab
    omega
  obtain ⟨m, hm⟩ := exists_nonroot_of_inj hPne hinj1
  let x : Fin 2 → ℂ := ![0, ((m + 1 : ℕ) : ℂ)]
  have hx_h : MvPolynomial.eval x (MvPolynomial.X 0) = 0 := by simp [x]
  have hx_b : x ∈ offZero b := by
    change MvPolynomial.eval x b ≠ 0
    rw [← restrictX0_eval]
    exact hm
  obtain ⟨F, hFa, hFeq⟩ := hgen x hx_h hx_b
  let seq : ℕ → Fin 2 → ℂ := fun j => ![(1 / ((j + 1 : ℕ) : ℂ)), ((m + 1 : ℕ) : ℂ)]
  have hseq_mem : ∀ j, seq j ∈ offZero (MvPolynomial.X 0) := by
    intro j
    show MvPolynomial.eval (seq j) (MvPolynomial.X 0) ≠ 0
    rw [MvPolynomial.eval_X]
    simp only [seq, Matrix.cons_val_zero]
    exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
  have hseq_tend : Tendsto seq atTop (𝓝[offZero (MvPolynomial.X 0)] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hseq_mem⟩
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp only [seq, x]
      have hreal : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hc : Tendsto (fun j : ℕ => ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hreal
      refine hc.congr fun j => ?_
      push_cast; rfl
    · simp [seq, x]
  have hFtend : Tendsto (fun j => (MvPolynomial.eval (seq j) (MvPolynomial.X 0)) ^ k * fEx (seq j))
      atTop (𝓝 (F x)) := by
    have h1 : Tendsto (F ∘ seq) atTop (𝓝 (F x)) :=
      (hFa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hseq_tend
    exact h1.congr' (hFeq.symm.comp_tendsto hseq_tend)
  have hnorm_tend : Tendsto (fun j => ‖(MvPolynomial.eval (seq j) (MvPolynomial.X 0)) ^ k * fEx (seq j)‖)
      atTop (𝓝 ‖F x‖) :=
    (continuous_norm.tendsto (F x)).comp hFtend
  have hc_pos : 0 < ‖Complex.exp ((m + 1 : ℕ) : ℂ) - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hn := congrArg norm heq
    rw [Complex.norm_exp, norm_one] at hn
    have hre : (((m + 1 : ℕ) : ℂ).re) = (m + 1 : ℝ) := by norm_cast
    rw [hre] at hn
    have hgt : (1 : ℝ) < Real.exp (m + 1 : ℝ) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have hgrow : Tendsto (fun j : ℕ => ‖Complex.exp ((m + 1 : ℕ) : ℂ) - 1‖ *
      ((j + 1 : ℝ) / ((k + 1).factorial : ℝ))) atTop atTop := by
    have hlin : Tendsto (fun j : ℕ => (j + 1 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have hpos : 0 < ‖Complex.exp ((m + 1 : ℕ) : ℂ) - 1‖ / ((k + 1).factorial : ℝ) := by positivity
    have h2 := Filter.Tendsto.const_mul_atTop hpos hlin
    refine h2.congr fun j => ?_
    ring
  have hle : ∀ j : ℕ, ‖Complex.exp ((m + 1 : ℕ) : ℂ) - 1‖ *
      ((j + 1 : ℝ) / ((k + 1).factorial : ℝ)) ≤
      ‖(MvPolynomial.eval (seq j) (MvPolynomial.X 0)) ^ k * fEx (seq j)‖ := by
    intro j
    have hjpos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    have hexp_ge : (j + 1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (j + 1 : ℝ) :=
      Real.pow_div_factorial_le_exp (x := (j + 1 : ℝ)) hjpos.le (k + 1)
    have hval : ‖(MvPolynomial.eval (seq j) (MvPolynomial.X 0)) ^ k * fEx (seq j)‖ =
        (1 / (j + 1 : ℝ)) ^ k * ‖Complex.exp ((m + 1 : ℕ) : ℂ) - 1‖ * Real.exp (j + 1 : ℝ) := by
      simp only [MvPolynomial.eval_X, fEx, seq, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_mul, norm_pow, one_div, inv_inv, Complex.norm_exp, norm_inv]
      have h1 : ‖((j + 1 : ℕ) : ℂ)‖ = (j + 1 : ℝ) := by
        rw [Complex.norm_natCast]; push_cast; rfl
      have h2 : (((j + 1 : ℕ) : ℂ).re) = (j + 1 : ℝ) := by norm_cast
      rw [h1, h2]
      ring
    rw [hval]
    have hmul : (1 / (j + 1 : ℝ)) ^ k * ((j + 1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        (j + 1 : ℝ) / ((k + 1).factorial : ℝ) := by
      rw [one_div, inv_pow, pow_succ]
      field_simp
    calc
      ‖Complex.exp ((m + 1 : ℕ) : ℂ) - 1‖ * ((j + 1 : ℝ) / ((k + 1).factorial : ℝ))
          = ‖Complex.exp ((m + 1 : ℕ) : ℂ) - 1‖ *
            ((1 / (j + 1 : ℝ)) ^ k * ((j + 1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
              rw [hmul]
      _ = (1 / (j + 1 : ℝ)) ^ k * ‖Complex.exp ((m + 1 : ℕ) : ℂ) - 1‖ *
            ((j + 1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
      _ ≤ (1 / (j + 1 : ℝ)) ^ k * ‖Complex.exp ((m + 1 : ℕ) : ℂ) - 1‖ *
            Real.exp (j + 1 : ℝ) := by gcongr
  have hatTop : Tendsto (fun j => ‖(MvPolynomial.eval (seq j) (MvPolynomial.X 0)) ^ k * fEx (seq j)‖)
      atTop atTop :=
    tendsto_atTop_mono hle hgrow
  exact not_tendsto_nhds_of_tendsto_atTop hatTop ‖F x‖ hnorm_tend

theorem w_disproof : ¬ (type_of% @OMA.S_mo_409717.main) := by
  intro H
  have hgen := H 2 (by norm_num) (MvPolynomial.X 0) (MvPolynomial.X 0)
    (MvPolynomial.X_ne_zero 0) irred_X0 (dvd_refl _) fEx analytic_fEx not_extends
  rcases hgen with ⟨b, ⟨x0, hx0, hbx0⟩, hP⟩
  let P : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C (Fin.cases 0 (fun _ => Polynomial.X)) b
  have hPne : P ≠ 0 := by
    intro h0
    have hx0_eq : x0 = ![0, x0 1] := by
      ext i; fin_cases i
      · simpa using hx0
      · rfl
    have hev : P.eval (x0 1) = MvPolynomial.eval x0 b := by
      rw [restrictX0_eval, ← hx0_eq]
    rw [h0, Polynomial.eval_zero] at hev
    exact hbx0 hev.symm
  let φ : ℕ → ℂ := fun m => (m : ℂ) * (2 * Real.pi * Complex.I)
  have hφinj : Function.Injective φ := by
    intro m1 m2 hm
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcast : (m1 : ℂ) = (m2 : ℂ) := mul_right_cancel₀ hne hm
    exact_mod_cast hcast
  obtain ⟨m, hm⟩ := exists_nonroot_of_inj hPne hφinj
  let x : Fin 2 → ℂ := ![0, φ m]
  let v : Fin 2 → ℂ := ![1, 0]
  have hx_h : MvPolynomial.eval x (MvPolynomial.X 0) = 0 := by simp [x]
  have hx_b : x ∈ offZero b := by
    change MvPolynomial.eval x b ≠ 0
    rw [← restrictX0_eval]
    exact hm
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  have hline : ∃ t : ℂ, x + t • v ∈ offZero (MvPolynomial.X 0) :=
    ⟨1, by simp [offZero, x, v]⟩
  have hnotm := hP x hx_h hx_b v hv hline
  apply hnotm
  have hzero : (fun t : ℂ => fEx (x + t • v)) = fun _ => 0 := by
    funext t
    have hcoord1 : (x + t • v) 1 = φ m := by simp [x, v]
    simp only [fEx, hcoord1, φ]
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, sub_self, zero_mul]
  rw [hzero]
  exact MeromorphicAt.const 0 0

end OMA.S_mo_409717

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409717.main) := OMA.S_mo_409717.w_disproof
