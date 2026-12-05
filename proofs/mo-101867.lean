import OMAStatements.S_mo_101867
import Mathlib

/-!
# Proof for MO 101867 (Minimizing action vs squared action under constant-density minimizers)

Over a probability space `μ`, Cauchy-Schwarz in the elementary form
`0 ≤ ∫ (L b x - ∫ L b) ^ 2` yields `(∫ L b) ^ 2 ≤ ∫ (L b ^ 2)`. When a minimizer `a₀` of `∫ L`
exists and every minimizer of `∫ L` is almost everywhere constant, any minimizer of `∫ L` achieves
`(∫ L a₀) ^ 2` for `∫ L ^ 2`, while any minimizer `a` of `∫ L ^ 2` has `(∫ L a) ^ 2 ≤ (∫ L a₀) ^ 2`
and `0 ≤ ∫ L a₀ ≤ ∫ L a`, forcing `∫ L a = ∫ L a₀`.
-/

open MeasureTheory

/-- Proof of `OMA.S_mo_101867.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hL hL2 hnn ⟨a₀, ha₀⟩ hconst a
  have hCS : ∀ b : A, (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ := by
    intro b
    let m : ℝ := ∫ x, L b x ∂μ
    have h_expand :
        (fun x => (L b x - m) ^ 2) = fun x => L b x ^ 2 - 2 * m * L b x + m ^ 2 := by
      ext x
      ring
    have h1 : Integrable (fun x => L b x ^ 2) μ := hL2 b
    have h2 : Integrable (fun x => (2 * m) * L b x) μ := (hL b).const_mul (2 * m)
    have h3 : Integrable (fun _ : X => m ^ 2) μ := integrable_const (m ^ 2)
    have h_int : 0 ≤ ∫ x, (L b x - m) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg (L b x - m)
    have h_eq1 : ∫ x, (L b x ^ 2 - 2 * m * L b x + m ^ 2) ∂μ =
        ∫ x, (L b x ^ 2 - 2 * m * L b x) ∂μ + ∫ _, m ^ 2 ∂μ :=
      integral_add (h1.sub h2) h3
    have h_eq2 : ∫ x, (L b x ^ 2 - 2 * m * L b x) ∂μ =
        (∫ x, L b x ^ 2 ∂μ) - ∫ x, (2 * m) * L b x ∂μ :=
      integral_sub h1 h2
    rw [h_expand, h_eq1, h_eq2, integral_const_mul, integral_const] at h_int
    have h_univ : μ.real Set.univ = 1 := by simp [measureReal_def]
    rw [smul_eq_mul, h_univ, one_mul] at h_int
    have hm_eq : (∫ a : X, L b a ∂μ) = m := rfl
    rw [hm_eq] at h_int
    change m ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ
    linarith
  have h_nonneg : ∀ b : A, 0 ≤ ∫ x, L b x ∂μ := fun b => integral_nonneg_of_ae (hnn b)
  obtain ⟨c, hc⟩ := hconst a₀ ha₀
  have hm0 : ∫ x, L a₀ x ∂μ = c := (integral_congr_ae hc).trans (by simp)
  have hc2 : (fun x => L a₀ x ^ 2) =ᵐ[μ] fun _ => c ^ 2 := hc.mono fun x hx => by simp [hx]
  have hm0_sq : ∫ x, L a₀ x ^ 2 ∂μ = c ^ 2 := (integral_congr_ae hc2).trans (by simp)
  have hc0 : 0 ≤ c := hm0 ▸ h_nonneg a₀
  constructor
  · intro ha b
    obtain ⟨ca, hca⟩ := hconst a ha
    have hma : ∫ x, L a x ∂μ = ca := (integral_congr_ae hca).trans (by simp)
    have hca2 : (fun x => L a x ^ 2) =ᵐ[μ] fun _ => ca ^ 2 := hca.mono fun x hx => by simp [hx]
    have hma_sq : ∫ x, L a x ^ 2 ∂μ = ca ^ 2 := (integral_congr_ae hca2).trans (by simp)
    have hca0 : 0 ≤ ca := hma ▸ h_nonneg a
    have hle : ca ≤ ∫ x, L b x ∂μ := hma ▸ ha b
    have hcs := hCS b
    nlinarith
  · intro ha2 b
    have hle_a₀ : ∫ x, L a x ^ 2 ∂μ ≤ c ^ 2 := hm0_sq ▸ ha2 a₀
    have hge_c : c ≤ ∫ x, L a x ∂μ := hm0 ▸ ha₀ a
    have hcs := hCS a
    have h_eq : ∫ x, L a x ∂μ = c := by nlinarith
    rw [h_eq, ← hm0]
    exact ha₀ b
