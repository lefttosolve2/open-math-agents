import OMAStatements.S_mo_282457
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Source: Carlo Sanna and Marton Szikszai, A coprimality condition on consecutive
values of polynomials, Bulletin of the London Mathematical Society (2017),
https://doi.org/10.1112/blms.12078 (refereed), https://arxiv.org/abs/1704.01738,
Lemma 2.2, quadratic case; quoted by MacNamara in
https://mathoverflow.net/questions/282457 (unrefereed forum post).
The source congruence lemma is credited. All explicit ZMod witness, polynomial
identities and Lean are authored here. No external Lean or other agent's
mathematical note is used. Canonical statement by @yhay81.
Scope: the full registered degree-two lemma, not the cubic case or the original
higher-degree Pillai-property question.
-/

namespace OwnCloseRoots
lemma quadratic (a b c r : ℤ) (p : ℕ) (hp : p.Prime) (ha : a ≠ 0)
    (h6 : ¬ (p : ℤ) ∣ 6*a)
    (hd : (p : ℤ) ∣ a^2*r^2-(b^2-4*a*c)) :
    ∃ n : ℤ, (p : ℤ) ∣ a*n^2+b*n+c ∧
      (p : ℤ) ∣ a*(n+r)^2+b*(n+r)+c := by
  letI : Fact p.Prime := ⟨hp⟩
  have h6z : 6*(a : ZMod p) ≠ 0 := by
    intro hz
    apply h6
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa using hz
  have h2a : 2*(a : ZMod p) ≠ 0 := by
    intro hz
    apply h6z
    calc
      6*(a : ZMod p)=3*(2*a) := by ring
      _=0 := by rw [hz,mul_zero]
  have h2 : (2 : ZMod p) ≠ 0 := (mul_ne_zero_iff.mp h2a).1
  have haz : (a : ZMod p) ≠ 0 := (mul_ne_zero_iff.mp h2a).2
  have h4a : 4*(a : ZMod p) ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 2 h2) haz using 1 <;> norm_num
  have hdz : (a : ZMod p)^2*(r : ZMod p)^2-((b : ZMod p)^2-4*(a : ZMod p)*(c : ZMod p))=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  let z : ZMod p := -((a : ZMod p)*(r : ZMod p)+(b : ZMod p))/(2*(a : ZMod p))
  have hz0 : z*(2*(a : ZMod p)) = -((a : ZMod p)*(r : ZMod p)+(b : ZMod p)) := by
    exact div_mul_cancel₀ _ h2a
  have hz : 2*(a : ZMod p)*z+(a : ZMod p)*(r : ZMod p)+(b : ZMod p)=0 := by
    linear_combination hz0
  have hs : 4*(a : ZMod p)*((a : ZMod p)*z^2+(b : ZMod p)*z+(c : ZMod p))=0 := by
    linear_combination hdz+(2*(a : ZMod p)*z+(b : ZMod p)-(a : ZMod p)*(r : ZMod p))*hz
  have hf : (a : ZMod p)*z^2+(b : ZMod p)*z+(c : ZMod p)=0 :=
    (mul_eq_zero.mp hs).resolve_left h4a
  have hfr : (a : ZMod p)*(z+(r : ZMod p))^2+(b : ZMod p)*(z+(r : ZMod p))+(c : ZMod p)=0 := by
    linear_combination hf+(r : ZMod p)*hz
  refine ⟨(z.val : ℤ),?_,?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa using hf
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa using hfr
end OwnCloseRoots

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := OwnCloseRoots.quadratic
