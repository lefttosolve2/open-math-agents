import OMAStatements.S_mo_111465
import Mathlib

open MonoidAlgebra

private abbrev G3 := Multiplicative (ZMod 3)
private abbrev A3 := MonoidAlgebra ℝ G3

private noncomputable def ω3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma ω3_sq : ω3 ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, ω3, Complex.mul_re]
    nlinarith [h3]
  · simp only [sq, ω3, Complex.mul_im]
    ring

private lemma ω3_cube : ω3 ^ 3 = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [pow_succ, ω3_sq]
  apply Complex.ext
  · simp only [ω3, Complex.mul_re, Complex.one_re]
    nlinarith [h3]
  · simp only [ω3, Complex.mul_im, Complex.one_im]
    ring

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private noncomputable def charωFun : ZMod 3 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => ω3
  | ⟨2, _⟩ => ω3 ^ 2

private lemma charωFun_0 : charωFun (0 : ZMod 3) = 1 := rfl
private lemma charωFun_1 : charωFun (1 : ZMod 3) = ω3 := rfl
private lemma charωFun_2 : charωFun (2 : ZMod 3) = ω3 ^ 2 := rfl

private noncomputable def charω : G3 →* ℂ where
  toFun g := charωFun (Multiplicative.toAdd g)
  map_one' := by simp [charωFun_0]
  map_mul' x y := by
    change charωFun (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      charωFun (Multiplicative.toAdd x) * charωFun (Multiplicative.toAdd y)
    have hx := zmod3_cases (Multiplicative.toAdd x)
    have hy := zmod3_cases (Multiplicative.toAdd y)
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
    · simp [charωFun_0]
    · simp [charωFun_0, charωFun_1]
    · simp [charωFun_0, charωFun_2]
    · simp [charωFun_0, charωFun_1]
    · rw [show (1 : ZMod 3) + 1 = 2 by decide, charωFun_1, charωFun_2, sq]
    · rw [show (1 : ZMod 3) + 2 = 0 by decide, charωFun_0, charωFun_1, charωFun_2,
        ← pow_succ', ω3_cube]
    · simp [charωFun_0, charωFun_2]
    · rw [show (2 : ZMod 3) + 1 = 0 by decide, charωFun_0, charωFun_1, charωFun_2,
        ← pow_succ, ω3_cube]
    · rw [show (2 : ZMod 3) + 2 = 1 by decide, charωFun_1, charωFun_2]
      calc ω3 = 1 * ω3 := (one_mul _).symm
        _ = ω3 ^ 3 * ω3 := by rw [ω3_cube]
        _ = ω3 ^ 2 * ω3 ^ 2 := by ring

private lemma charω_0 : charω (Multiplicative.ofAdd (0 : ZMod 3)) = 1 := rfl
private lemma charω_1 : charω (Multiplicative.ofAdd (1 : ZMod 3)) = ω3 := rfl
private lemma charω_2 : charω (Multiplicative.ofAdd (2 : ZMod 3)) = ω3 ^ 2 := rfl

private noncomputable def φTrue : A3 →ₐ[ℝ] ℝ :=
  MonoidAlgebra.lift ℝ ℝ G3 (1 : G3 →* ℝ)

private noncomputable def φFalse : A3 →ₐ[ℝ] ℂ :=
  MonoidAlgebra.lift ℝ ℂ G3 charω

private abbrev F3 : Bool → Type
  | true => ℝ
  | false => ℂ

private noncomputable instance instFieldF3 (b : Bool) : Field (F3 b) := by
  cases b <;> infer_instance

private noncomputable instance instAlgF3 (b : Bool) : Algebra ℝ (F3 b) := by
  cases b <;> infer_instance

private noncomputable def φAll : A3 →ₐ[ℝ] (∀ b : Bool, F3 b) :=
  AlgHom.pi (fun b => match b with | true => φTrue | false => φFalse)

private lemma A3_decomp (f : A3) :
    f = single (Multiplicative.ofAdd (0 : ZMod 3)) (f.coeff (Multiplicative.ofAdd 0)) +
        single (Multiplicative.ofAdd (1 : ZMod 3)) (f.coeff (Multiplicative.ofAdd 1)) +
        single (Multiplicative.ofAdd (2 : ZMod 3)) (f.coeff (Multiplicative.ofAdd 2)) := by
  apply MonoidAlgebra.ext
  ext g
  simp only [coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply]
  have hga : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
  rcases zmod3_cases (Multiplicative.toAdd g) with ha | ha | ha <;>
    rw [hga, ha] <;>
    simp [show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
      show (0 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 1 by decide,
      show (0 : ZMod 3) ≠ 2 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      show (1 : G3) ≠ Multiplicative.ofAdd (1 : ZMod 3) by intro h; exact (by decide : (0 : ZMod 3) ≠ 1) (congr_arg Multiplicative.toAdd h),
      show (1 : G3) ≠ Multiplicative.ofAdd (2 : ZMod 3) by intro h; exact (by decide : (0 : ZMod 3) ≠ 2) (congr_arg Multiplicative.toAdd h)]

private lemma φTrue_apply (f : A3) :
    φTrue f = f.coeff (Multiplicative.ofAdd 0) +
      f.coeff (Multiplicative.ofAdd 1) + f.coeff (Multiplicative.ofAdd 2) := by
  conv_lhs => rw [A3_decomp f]
  simp [φTrue, MonoidAlgebra.lift_single]

private lemma φFalse_apply (f : A3) :
    φFalse f = (f.coeff (Multiplicative.ofAdd 0) : ℂ) +
      (f.coeff (Multiplicative.ofAdd 1) : ℂ) * ω3 +
      (f.coeff (Multiplicative.ofAdd 2) : ℂ) * ω3 ^ 2 := by
  conv_lhs => rw [A3_decomp f]
  simp [φFalse, MonoidAlgebra.lift_single, charω_1, charω_2, Algebra.smul_def]

private lemma φAll_bijective : Function.Bijective φAll := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro f g hfg
    have ht : φTrue f = φTrue g := congr_fun hfg true
    have hf : φFalse f = φFalse g := congr_fun hfg false
    rw [φTrue_apply, φTrue_apply] at ht
    rw [φFalse_apply, φFalse_apply, ω3_sq] at hf
    have hre := congr_arg Complex.re hf
    have him := congr_arg Complex.im hf
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, ω3, Complex.add_im, Complex.mul_im, add_zero] at hre him
    have h12 : f.coeff (Multiplicative.ofAdd 1) - f.coeff (Multiplicative.ofAdd 2) =
        g.coeff (Multiplicative.ofAdd 1) - g.coeff (Multiplicative.ofAdd 2) := by
      have : (f.coeff (Multiplicative.ofAdd 1) - f.coeff (Multiplicative.ofAdd 2)) * (Real.sqrt 3 / 2) =
          (g.coeff (Multiplicative.ofAdd 1) - g.coeff (Multiplicative.ofAdd 2)) * (Real.sqrt 3 / 2) := by
        linarith
      exact mul_right_cancel₀ (by positivity) this
    have h0 : f.coeff (Multiplicative.ofAdd 0) = g.coeff (Multiplicative.ofAdd 0) := by linarith
    have h1 : f.coeff (Multiplicative.ofAdd 1) = g.coeff (Multiplicative.ofAdd 1) := by linarith
    have h2 : f.coeff (Multiplicative.ofAdd 2) = g.coeff (Multiplicative.ofAdd 2) := by linarith
    rw [A3_decomp f, A3_decomp g, h0, h1, h2]
  · intro y
    let t : ℝ := y true
    let z : ℂ := y false
    let c0 : ℝ := (t + 2 * z.re) / 3
    let c1 : ℝ := (t - z.re + Real.sqrt 3 * z.im) / 3
    let c2 : ℝ := (t - z.re - Real.sqrt 3 * z.im) / 3
    refine ⟨single (Multiplicative.ofAdd (0 : ZMod 3)) c0 +
            single (Multiplicative.ofAdd (1 : ZMod 3)) c1 +
            single (Multiplicative.ofAdd (2 : ZMod 3)) c2, ?_⟩
    funext b
    cases b
    · change φFalse (single (Multiplicative.ofAdd (0 : ZMod 3)) c0 +
          single (Multiplicative.ofAdd (1 : ZMod 3)) c1 +
          single (Multiplicative.ofAdd (2 : ZMod 3)) c2) = z
      simp [φFalse, MonoidAlgebra.lift_single, charω_1, charω_2, Algebra.smul_def]
      rw [ω3_sq]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero, ω3, c0, c1, c2]
        ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero, zero_add, ω3, c0, c1, c2]
        linear_combination (z.im / 3) * h3
    · change φTrue (single (Multiplicative.ofAdd (0 : ZMod 3)) c0 +
          single (Multiplicative.ofAdd (1 : ZMod 3)) c1 +
          single (Multiplicative.ofAdd (2 : ZMod 3)) c2) = t
      simp only [φTrue, map_add, MonoidAlgebra.lift_single, MonoidHom.one_apply,
        smul_eq_mul, mul_one, c0, c1, c2]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_111465.main := by
  refine ⟨ℝ, inferInstance, A3, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · refine (Algebra.Etale.iff_exists_algEquiv_prod ℝ A3).mpr ?_
    refine ⟨Bool, inferInstance, F3, inferInstance, inferInstance,
      AlgEquiv.ofBijective φAll φAll_bijective, ?_⟩
    intro b
    cases b
    · exact ⟨inferInstance, inferInstance⟩
    · exact ⟨inferInstance, inferInstance⟩
  · intro n ⟨e⟩
    let u : A3 := single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℝ)
    have hu3 : u ^ 3 = 1 := by
      simp only [u, MonoidAlgebra.single_pow, one_pow]
      change single (Multiplicative.ofAdd ((3 : ℕ) • (1 : ZMod 3))) (1 : ℝ) =
        single (Multiplicative.ofAdd (0 : ZMod 3)) (1 : ℝ)
      rfl
    have hu_ne : u ≠ 1 := by
      intro h
      have h1 : u.coeff (Multiplicative.ofAdd (1 : ZMod 3)) =
          (1 : A3).coeff (Multiplicative.ofAdd (1 : ZMod 3)) :=
        congr_arg (fun f : A3 => f.coeff (Multiplicative.ofAdd (1 : ZMod 3))) h
      simp [u, one_def] at h1
    have heu3 : (e u) ^ 3 = 1 := by
      rw [← map_pow, hu3, map_one]
    have heu1 : e u = 1 := by
      funext i
      change e u i = 1
      have hi : (e u i) ^ 3 = 1 := congr_fun heu3 i
      have hfac : (e u i - 1) * ((e u i + 1 / 2) ^ 2 + 3 / 4) = 0 := by nlinarith
      have hpos : (0 : ℝ) < (e u i + 1 / 2) ^ 2 + 3 / 4 := by positivity
      have : e u i - 1 = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
      linarith
    exact hu_ne (e.injective (by rw [heu1, map_one]))
