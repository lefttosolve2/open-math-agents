import OMAStatements.S_arxiv_2512_02641

/-!
Two weighted Gauss-digit coefficient minimum.
Source: Ayreena Bakhtawar and Michal Rams, Hausdorff dimension for the weighted products of multiple digits in d-decaying Gauss like systems, Section1.2, https://arxiv.org/abs/2512.02641, https://doi.org/10.48550/arXiv.2512.02641. Cited as an unrefereed preprint; the primary author publication page also lists it as a preprint and no final journal publication was verified.
New argument and all Lean authored here; no external target code is used.
-/

namespace OwnPressure

open OMA.S_arxiv_2512_02641

lemma own_root : type_of% @OMA.S_arxiv_2512_02641.main := by
  intro s t₁ t₂ hs hs1 ht₁ ht₂
  have hs0 : 0 < s := by linarith
  have hs01 : 0 < 1-s := by linarith
  let D := s*t₁+(1-s)*t₂
  have hD : 0 < D := add_pos (mul_pos hs0 ht₁) (mul_pos hs01 ht₂)
  change IsLeast (OMA.S_arxiv_2512_02641.possibleCoefficients s t₁ t₂) (min (s/t₂) (s^2/D))
  have hmem0 : s/t₂ ∈ OMA.S_arxiv_2512_02641.possibleCoefficients s t₁ t₂ := by
    refine ⟨0,1/t₂,by positivity,by positivity,?_,?_⟩
    · field_simp
      <;> ring
    · simp only [mul_zero,add_zero]
      rw [max_eq_right (by positivity)]
      ring
  have hmemx : s^2/D ∈ OMA.S_arxiv_2512_02641.possibleCoefficients s t₁ t₂ := by
    refine ⟨s/D,(1-s)/D,by positivity,by positivity,?_,?_⟩
    · dsimp [D]
      field_simp
      <;> ring
    · have hfirst : s*(s/D)=s^2/D := by ring
      have hsecond : s*((1-s)/D)+(2*s-1)*(s/D)=s^2/D := by ring
      rw [hfirst,hsecond,max_self]
  constructor
  · rcases le_total (s/t₂) (s^2/D) with h|h
    · simpa only [min_eq_left h] using hmem0
    · simpa only [min_eq_right h] using hmemx
  · rintro a ⟨b₁,b₂,hb₁,hb₂,he,rfl⟩
    let M := max (s*b₁) (s*b₂+(2*s-1)*b₁)
    have hM₁ : s*b₁ ≤ M := le_max_left _ _
    have hM₂ : s*b₂+(2*s-1)*b₁ ≤ M := le_max_right _ _
    by_cases hA : (2*s-1)*t₂ ≤ s*t₁
    · have hA0 : 0 ≤ s*t₁-(2*s-1)*t₂ := sub_nonneg.mpr hA
      have hB0 : 0 ≤ s*t₂ := le_of_lt (mul_pos hs0 ht₂)
      have hweighted := add_le_add (mul_le_mul_of_nonneg_left hM₁ hA0)
        (mul_le_mul_of_nonneg_left hM₂ hB0)
      have hleft : (s*t₁-(2*s-1)*t₂)*(s*b₁)+
          (s*t₂)*(s*b₂+(2*s-1)*b₁)=s^2 := by
        calc
          _ = s^2*(t₁*b₁+t₂*b₂) := by ring
          _ = s^2 := by rw [he,mul_one]
      have hright : (s*t₁-(2*s-1)*t₂)*M+(s*t₂)*M=D*M := by dsimp [D];ring
      rw [hleft,hright] at hweighted
      exact le_trans (min_le_right _ _) ((div_le_iff₀ hD).mpr (by nlinarith))
    · have hp : 0 ≤ ((2*s-1)*t₂-s*t₁)*b₁ :=
        mul_nonneg (by linarith) hb₁
      have heq : t₂*(s*b₂+(2*s-1)*b₁)-s=
          ((2*s-1)*t₂-s*t₁)*b₁ := by nlinarith [he]
      have hb : s/t₂ ≤ s*b₂+(2*s-1)*b₁ :=
        (div_le_iff₀ ht₂).mpr (by nlinarith)
      exact le_trans (min_le_left _ _) (le_trans hb hM₂)

end OwnPressure

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02641.main := OwnPressure.own_root
