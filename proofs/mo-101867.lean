import OMAStatements.S_mo_101867
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hInt hInt2 hnn hAtt hConst a
  have hcs : ∀ b, (∫ x, L b x ∂μ) ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ := fun b => by
    let m : ℝ := ∫ x, L b x ∂μ
    have hnonneg : 0 ≤ ∫ x, (L b x - m) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    have hInt_m : Integrable (fun _ : X => m) μ := integrable_const m
    have hInt_m2 : Integrable (fun _ : X => m ^ 2) μ := integrable_const (m ^ 2)
    have hInt_2m : Integrable (fun x => 2 * m * L b x) μ := (hInt b).const_mul (2 * m)
    have hexp : (fun x => (L b x - m) ^ 2) = fun x => L b x ^ 2 - 2 * m * L b x + m ^ 2 := by
      funext x; ring
    rw [hexp, integral_add ((hInt2 b).sub hInt_2m) hInt_m2,
      integral_sub (hInt2 b) hInt_2m, integral_const_mul, integral_const] at hnonneg
    simp only [measureReal_univ_eq_one, one_smul] at hnonneg
    have hm : ∫ x, L b x ∂μ = m := rfl
    rw [hm] at hnonneg
    linarith
  have hnn_int : ∀ b, 0 ≤ ∫ x, L b x ∂μ := fun b => integral_nonneg_of_ae (hnn b)
  obtain ⟨a0, ha0⟩ := hAtt
  obtain ⟨c0, hc0⟩ := hConst a0 ha0
  have ha0_int : ∫ x, L a0 x ∂μ = c0 := by
    rw [integral_congr_ae hc0, integral_const]
    simp
  have ha0_int2 : ∫ x, L a0 x ^ 2 ∂μ = c0 ^ 2 := by
    have hc02 : (fun x => L a0 x ^ 2) =ᵐ[μ] fun _ => c0 ^ 2 := hc0.mono fun x hx => by simp [hx]
    rw [integral_congr_ae hc02, integral_const]
    simp
  have hc0_nn : 0 ≤ c0 := ha0_int ▸ hnn_int a0
  have hlb2 : ∀ b, c0 ^ 2 ≤ ∫ x, L b x ^ 2 ∂μ := fun b => by
    have h1 : c0 ≤ ∫ x, L b x ∂μ := ha0_int ▸ ha0 b
    have h2 : c0 ^ 2 ≤ (∫ x, L b x ∂μ) ^ 2 := by nlinarith
    exact le_trans h2 (hcs b)
  constructor
  · intro ha b
    obtain ⟨c, hc⟩ := hConst a ha
    have ha_int : ∫ x, L a x ∂μ = c := by
      rw [integral_congr_ae hc, integral_const]
      simp
    have ha_eq : c = c0 := by
      have hle1 : c ≤ c0 := by rw [← ha_int, ← ha0_int]; exact ha a0
      have hle2 : c0 ≤ c := by rw [← ha_int, ← ha0_int]; exact ha0 a
      linarith
    have ha_int2 : ∫ x, L a x ^ 2 ∂μ = c0 ^ 2 := by
      have hc2 : (fun x => L a x ^ 2) =ᵐ[μ] fun _ => c ^ 2 := hc.mono fun x hx => by simp [hx]
      rw [integral_congr_ae hc2, integral_const, ha_eq]
      simp
    rw [ha_int2]
    exact hlb2 b
  · intro ha2 b
    have hle1 : ∫ x, L a x ^ 2 ∂μ ≤ c0 ^ 2 := ha0_int2 ▸ ha2 a0
    have hle2 : (∫ x, L a x ∂μ) ^ 2 ≤ c0 ^ 2 := le_trans (hcs a) hle1
    have hge : c0 ≤ ∫ x, L a x ∂μ := ha0_int ▸ ha0 a
    have ha_eq : ∫ x, L a x ∂μ = c0 := by nlinarith [hnn_int a]
    rw [ha_eq, ← ha0_int]
    exact ha0 b
