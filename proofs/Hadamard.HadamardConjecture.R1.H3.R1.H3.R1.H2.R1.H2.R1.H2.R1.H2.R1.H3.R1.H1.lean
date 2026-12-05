import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-!
# Twin-prime-power difference set

This is the Stanton–Sprott construction. The quadratic-character sum is
from the project's Paley II proof. The product character is filled with
opposite signs on the two punctured axes and with 1 at their intersection.
-/

namespace OMA_Hadamard_R1_H2

open Matrix Finset

section CharSums

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The basic character sum: `∑_c χ(c) χ(c + d) = -1` for `d ≠ 0`. -/
lemma sum_chi_mul_chi_add (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ c : F, quadraticChar F c * quadraticChar F (c + d) = -1 := by
  have h1 : ∀ c : F, quadraticChar F c * quadraticChar F (c + d) =
      quadraticChar F (1 + d * c⁻¹) - (if c = 0 then 1 else 0) := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp [quadraticChar_zero]
    · have hcd : c + d = c * (1 + d * c⁻¹) := by field_simp
      rw [hcd, map_mul, ← mul_assoc, if_neg hc, sub_zero]
      have hsq : quadraticChar F c * quadraticChar F c = 1 := by
        rw [← sq]; exact quadraticChar_sq_one hc
      rw [hsq, one_mul]
  have hbij : Function.Bijective (fun c : F => 1 + d * c⁻¹) := by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have : d * a⁻¹ = d * b⁻¹ := by simpa using hab
    have : a⁻¹ = b⁻¹ := mul_left_cancel₀ hd this
    exact inv_injective this
  have h2 : ∑ c : F, quadraticChar F (1 + d * c⁻¹) = 0 := by
    rw [Fintype.sum_bijective _ hbij (fun c => quadraticChar F (1 + d * c⁻¹))
      (fun e => quadraticChar F e) (fun _ => rfl)]
    exact quadraticChar_sum_zero hF
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_sub_distrib, h2]
  simp

end CharSums
end OMA_Hadamard_R1_H2

open scoped BigOperators

namespace HadamardResearch.GoethalsSeidel
def pacf {G : Type*} [AddCommGroup G] [Fintype G] (a : G → ℝ) (t : G) : ℝ :=
  ∑ z, a z * a (z+t)
end HadamardResearch.GoethalsSeidel

namespace HadamardResearch.SpenceRDS
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]
def character (x : F) : ℝ := (quadraticChar F x : ℝ)
def delta (x : F) : ℝ := if x = 0 then 1 else 0
end HadamardResearch.SpenceRDS

/- # Twin-prime-power quadratic-character core

The punctured coordinate axes complete the product of the two quadratic
characters to a ±1 function. When the field sizes differ by two, the axis
terms cancel the nonconstant terms in its periodic autocorrelation.
-/

open scoped BigOperators

namespace HadamardResearch.TwinField

open HadamardResearch.GoethalsSeidel
open HadamardResearch.SpenceRDS

variable {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]

private def cross (f g : X → ℝ) (t : X) : ℝ := ∑ x, f x * g (x+t)

private theorem separated (u u' : X → ℝ) (v v' : Y → ℝ) (s : X) (t : Y) :
    (∑ z : X × Y, (u z.1 * v z.2) * (u' (z.1+s) * v' (z.2+t))) =
      cross u u' s * cross v v' t := by
  rw [Fintype.sum_prod_type]
  change (∑ x, ∑ y, (u x * v y) * (u' (x+s) * v' (y+t))) = _
  calc
    _ = ∑ x, (u x * u' (x+s)) * (∑ y, v y * v' (y+t)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by rw [cross, cross, Finset.sum_mul]

/-- The autocorrelation of a sum of three separated functions. -/
private theorem rank_three (u₀ u₁ u₂ : X → ℝ) (v₀ v₁ v₂ : Y → ℝ) (s : X) (t : Y) :
    (∑ z : X × Y,
      ((u₀ z.1*v₀ z.2 + u₁ z.1*v₁ z.2) + u₂ z.1*v₂ z.2) *
      ((u₀ (z.1+s)*v₀ (z.2+t) + u₁ (z.1+s)*v₁ (z.2+t)) +
        u₂ (z.1+s)*v₂ (z.2+t))) =
      (cross u₀ u₀ s * cross v₀ v₀ t + cross u₀ u₁ s * cross v₀ v₁ t +
       cross u₀ u₂ s * cross v₀ v₂ t) +
      (cross u₁ u₀ s * cross v₁ v₀ t + cross u₁ u₁ s * cross v₁ v₁ t +
       cross u₁ u₂ s * cross v₁ v₂ t) +
      (cross u₂ u₀ s * cross v₂ v₀ t + cross u₂ u₁ s * cross v₂ v₁ t +
       cross u₂ u₂ s * cross v₂ v₂ t) := by
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  simp only [separated]
  ring

section FieldCorrelations

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

private theorem char_sum (hF : ringChar F ≠ 2) : ∑ x : F, character F x = 0 := by
  unfold character
  exact_mod_cast quadraticChar_sum_zero hF

private theorem char_neg (t : F) : character F (-t) = character F (-1) * character F t := by
  unfold character
  rw [show -t = (-1)*t by ring, map_mul, Int.cast_mul]

private theorem char_corr (hF : ringChar F ≠ 2) (t : F) :
    cross (character F) (character F) t = (Fintype.card F : ℝ) * delta F t - 1 := by
  by_cases ht : t = 0
  · subst t
    have h (x : F) : character F x * character F x = 1 - delta F x := by
      by_cases hx : x = 0
      · simp [character, delta, hx]
      · have hc := quadraticChar_sq_one hx
        have hc' : character F x * character F x = 1 := by
          unfold character
          exact_mod_cast (show quadraticChar F x * quadraticChar F x = 1 by simpa [pow_two] using hc)
        simp [hc', delta, hx]
    simp [cross, h, Finset.sum_sub_distrib, delta]
  · have hc : cross (character F) (character F) t = -1 := by
      unfold cross character
      exact_mod_cast OMA_Hadamard_R1_H2.sum_chi_mul_chi_add hF ht
    simp [hc, delta, ht]

private theorem char_one (hF : ringChar F ≠ 2) (t : F) :
    cross (character F) (fun _ => 1) t = 0 := by
  simpa [cross] using char_sum F hF

private theorem one_char (hF : ringChar F ≠ 2) (t : F) :
    cross (fun _ => 1) (character F) t = 0 := by
  simpa [cross, char_sum F hF] using
    (Equiv.sum_comp (Equiv.addRight t) (character F))

private theorem char_delta (t : F) :
    cross (character F) (delta F) t = character F (-t) := by
  simp [cross, delta, mul_ite, add_eq_zero_iff_eq_neg]

private theorem delta_char (t : F) :
    cross (delta F) (character F) t = character F t := by
  simp [cross, delta, ite_mul]

private theorem one_one (t : F) :
    cross (fun _ => 1) (fun _ => 1) t = (Fintype.card F : ℝ) := by simp [cross]

private theorem one_delta (t : F) : cross (fun _ => 1) (delta F) t = 1 := by
  simp [cross, delta, add_eq_zero_iff_eq_neg]

private theorem delta_one (t : F) : cross (delta F) (fun _ => 1) t = 1 := by simp [cross, delta]

private theorem delta_delta (t : F) : cross (delta F) (delta F) t = delta F t := by
  simp only [cross, delta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, zero_add]

private theorem cross_sub_left (a b c : F → ℝ) (t : F) :
    cross (fun x => a x - b x) c t = cross a c t - cross b c t := by
  simp [cross, sub_mul, Finset.sum_sub_distrib]

private theorem cross_sub_right (a b c : F → ℝ) (t : F) :
    cross a (fun x => b x - c x) t = cross a b t - cross a c t := by
  simp [cross, mul_sub, Finset.sum_sub_distrib]

end FieldCorrelations

section TwinCore

variable (F K : Type) [Field F] [Fintype F] [DecidableEq F]
  [Field K] [Fintype K] [DecidableEq K]

/-- Product of quadratic characters with the two axes filled by opposite signs. -/
def core (z : F × K) : ℝ :=
  character F z.1 * character K z.2 + delta K z.2 + delta F z.1 * (delta K z.2 - 1)

/-- Every entry of the twin-prime-power core is a sign. -/
theorem core_signs (z : F × K) : core F K z = 1 ∨ core F K z = -1 := by
  rcases z with ⟨x,y⟩
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · simp [core, character, delta, hx, hy]
  · simp [core, character, delta, hx, hy]
  · simp [core, character, delta, hx, hy]
  · rcases quadraticChar_dichotomy hx with h | h <;>
      rcases quadraticChar_dichotomy hy with h' | h' <;>
      norm_num [core, character, delta, hx, hy, h, h']

/-- The core has row sum −1 when the field sizes differ by two. -/
theorem core_sum (hF : ringChar F ≠ 2) (hK : ringChar K ≠ 2)
    (card : Fintype.card K = Fintype.card F + 2) :
    (∑ z : F × K, core F K z) = -1 := by
  have hc : (Fintype.card K : ℝ) = (Fintype.card F : ℝ) + 2 := by exact_mod_cast card
  simp only [core, Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    char_sum K hK, char_sum F hF]
  simp [delta, hc]
  ring

/-- Its periodic autocorrelation has the normalized Hadamard-core value. -/
theorem core_correlation (hF : ringChar F ≠ 2) (hK : ringChar K ≠ 2)
    (card : Fintype.card K = Fintype.card F + 2)
    (hminus : character F (-1) * character K (-1) = -1) (s : F) (t : K) :
    pacf (core F K) (s,t) =
      (((Fintype.card F : ℝ) * (Fintype.card K : ℝ) + 1) * delta F s * delta K t) - 1 := by
  have hc : (Fintype.card K : ℝ) = (Fintype.card F : ℝ) + 2 := by exact_mod_cast card
  have hcancel : character F (-s) * character K (-t) + character F s * character K t = 0 := by
    rw [char_neg F, char_neg K]
    calc
      _ = (character F (-1) * character K (-1) + 1) *
          (character F s * character K t) := by ring
      _ = 0 := by rw [hminus]; ring
  unfold pacf core
  simp only [Prod.fst_add, Prod.snd_add]
  have hr := rank_three (character F) (fun _ : F => (1 : ℝ)) (delta F)
    (character K) (delta K) (fun y : K => delta K y - 1) s t
  simp only [one_mul] at hr
  rw [hr]
  simp only [cross_sub_left, cross_sub_right, char_corr F hF, char_corr K hK,
    char_one F hF, char_one K hK, one_char F hF, one_char K hK,
    char_delta F, char_delta K, delta_char F, delta_char K, one_one F, one_one K,
    one_delta F, one_delta K, delta_one F, delta_one K, delta_delta F, delta_delta K]
  rw [hc]
  linear_combination hcancel

end TwinCore

end HadamardResearch.TwinField

open HadamardResearch.TwinField HadamardResearch.SpenceRDS HadamardResearch.GoethalsSeidel in
theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro F K _ _ _ _ _ _ card hf hk mf mk
  refine ⟨core F K, core_signs F K, core_sum F K hf hk card, ?_⟩
  rintro ⟨s,t⟩ h
  have hminus : character F (-1)*character K (-1) = -1 := by simp [character,mf,mk]
  have eq := core_correlation F K hf hk card hminus s t
  change pacf (core F K) (s,t) = -1
  rw [eq]
  by_cases hs : s=0
  · have ht : t ≠ 0 := by rintro rfl; exact h (by simp [hs])
    simp [delta,ht]
  · simp [delta,hs]
