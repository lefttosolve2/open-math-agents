import OMAStatements.S_mo_101867
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hI hI2 hpos hex hconst a
  -- (i) means are nonnegative
  have hE : ∀ a, 0 ≤ ∫ x, L a x ∂μ := fun a => integral_nonneg_of_ae (hpos a)
  -- (ii) Jensen: (E a)^2 ≤ Q a
  have hJ : ∀ a, (∫ x, L a x ∂μ) ^ 2 ≤ ∫ x, L a x ^ 2 ∂μ := by
    intro a
    have h0 : 0 ≤ ∫ x, (L a x - ∫ y, L a y ∂μ) ^ 2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg _)
    have h1 : ∫ x, (L a x - ∫ y, L a y ∂μ) ^ 2 ∂μ
        = (∫ x, L a x ^ 2 ∂μ) - 2 * (∫ y, L a y ∂μ) * (∫ x, L a x ∂μ)
          + (∫ y, L a y ∂μ) ^ 2 := by
      have e : (fun x => (L a x - ∫ y, L a y ∂μ) ^ 2)
          = fun x => (L a x ^ 2 - 2 * (∫ y, L a y ∂μ) * L a x) + (∫ y, L a y ∂μ) ^ 2 := by
        funext x; ring
      have hg : Integrable (fun x => 2 * (∫ y, L a y ∂μ) * L a x) μ := (hI a).const_mul _
      have hs : Integrable (fun x => L a x ^ 2 - 2 * (∫ y, L a y ∂μ) * L a x) μ :=
        (hI2 a).sub hg
      rw [e, integral_add hs (integrable_const _), integral_sub (hI2 a) hg,
        integral_const_mul, integral_const]
      simp
    nlinarith
  -- (iii) for a mean-minimizer, Q a = (E a)^2
  have hC : ∀ a, (∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) →
      ∫ x, L a x ^ 2 ∂μ = (∫ x, L a x ∂μ) ^ 2 := by
    intro a ha
    obtain ⟨c, hc⟩ := hconst a ha
    have h1 : ∫ x, L a x ∂μ = c := by
      rw [integral_congr_ae hc]; simp
    have h2 : ∫ x, L a x ^ 2 ∂μ = c ^ 2 := by
      have h3 : (fun x => L a x ^ 2) =ᵐ[μ] fun _ => c ^ 2 :=
        hc.mono (fun x hx => by
          have hx' : L a x = c := hx
          simp only [hx'])
      rw [integral_congr_ae h3]; simp
    rw [h1, h2]
  constructor
  · intro hmin b
    rw [hC a hmin]
    exact le_trans (pow_le_pow_left₀ (hE a) (hmin b) 2) (hJ b)
  · intro hmin b
    obtain ⟨a', ha'⟩ := hex
    have h1 := hJ a
    have h2 := hmin a'
    have h3 := hC a' ha'
    have h4 : ∫ x, L a x ∂μ ≤ ∫ x, L a' x ∂μ := by
      by_contra hlt
      have hlt' := not_le.mp hlt
      nlinarith [hE a, hE a']
    exact le_trans h4 (ha' b)
