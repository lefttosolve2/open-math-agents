import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace FourierExtraction

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

def c (f : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (f (x + h))

noncomputable def e : ℕ → (H → ℂ) → ℂ
  | 0, f => 𝔼 x, f x
  | j + 1, f => 𝔼 h, e j (c f h)

omit [AddCommGroup H] in
theorem E (f : H → ℂ) : (𝔼 x, star (f x)) = star (𝔼 x, f x) := by
  simp [Fintype.expect_eq_sum_div_card]

omit [AddCommGroup H] in
theorem D (f : H → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  simp [Fintype.expect_eq_sum_div_card]

theorem F (f : H → ℂ) (x : H) : (𝔼 h, f (x + h)) = 𝔼 h, f h := by
  exact Fintype.expect_equiv (Equiv.addLeft x) _ f (fun _ ↦ rfl)

theorem s (f : H → ℂ) :
    e 1 f = (𝔼 x, f x) * star (𝔼 x, f x) := by
  change (𝔼 h, 𝔼 x, f x * star (f (x + h))) = _
  rw [Finset.expect_comm]
  calc
    (𝔼 x, 𝔼 h, f x * star (f (x + h))) =
        𝔼 x, f x * star (𝔼 h, f h) := by
      apply Finset.expect_congr rfl
      intro x hx
      rw [← Finset.mul_expect, F (fun h ↦ star (f h)), E]
    _ = _ := (Finset.expect_mul _ _ _).symm

theorem u (j : ℕ) (f : H → ℂ) :
    0 ≤ (e (j + 1) f).re := by
  induction j generalizing f with
  | zero =>
    rw [s]
    change 0 ≤ ((𝔼 x, f x) * starRingEnd ℂ (𝔼 x, f x)).re
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  | succ j ih =>
    rw [e, D]
    exact Finset.expect_nonneg (fun h _ ↦ ih (c f h))

noncomputable def d (j : ℕ) (f : H → ℂ) : ℝ :=
  (e j f).re ^ (((2 ^ j : ℕ) : ℝ)⁻¹)

theorem J (j : ℕ) (f : H → ℂ) :
    d (j + 1) f ^ (2 ^ (j + 1)) = (e (j + 1) f).re := by
  exact Real.rpow_inv_natCast_pow (n := 2 ^ (j + 1)) (u j f)
    (pow_ne_zero _ (by norm_num))

theorem A (f : H → ℂ) : d 1 f = ‖𝔼 x, f x‖ := by
  have L : (e 1 f).re = ‖𝔼 x, f x‖ ^ 2 := by
    rw [s]
    change ((𝔼 x, f x) * starRingEnd ℂ (𝔼 x, f x)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  unfold d
  rw [L]
  norm_num only [pow_one, Nat.cast_ofNat]
  simpa using Real.pow_rpow_inv_natCast (norm_nonneg (𝔼 x : H, f x))
    (by norm_num : (2 : ℕ) ≠ 0)

theorem p (j : ℕ) (f : H → ℂ) :
    d (j + 2) f ^ (2 ^ (j + 2)) =
      𝔼 h, d (j + 1) (c f h) ^ (2 ^ (j + 1)) := by
  simp only [J]
  exact D _

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem v (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  change (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def b (f : H → ℂ) (χ : AddChar H ℂ) : ℂ :=
  𝔼 x, f x * star (χ x)

theorem I (χ : AddChar H ℂ) (x y : H) :
    χ (x - y) = χ x * star (χ y) := by
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  rfl

theorem l (f : H → ℂ) (χ : AddChar H ℂ) :
    star (b f χ) = 𝔼 x, star (f x) * χ x := by
  rw [b, ← E]
  apply Finset.expect_congr rfl
  intro x _
  simp only [star_mul, star_star]
  ring

theorem t (f : H → ℂ) (x : H) :
    (∑ χ : AddChar H ℂ, b f χ * χ x) = f x := by
  classical
  calc
    _ = 𝔼 y, f y * (∑ χ : AddChar H ℂ, χ (x - y)) := by
      simp only [b, Finset.expect_mul]
      rw [← Finset.expect_sum_comm]
      apply Finset.expect_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [I]
      ring
    _ = 𝔼 y, if x = y then (Fintype.card H : ℂ) * f x else 0 := by
      apply Finset.expect_congr rfl
      intro y _
      rw [AddChar.sum_apply_eq_ite]
      by_cases hxy : x = y
      · subst y
        simp [mul_comm]
      · simp [sub_eq_zero, hxy]
    _ = _ := by
      have O : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_eq_single x]
      · simp [O]
      · intro y _ hy
        simp only [if_neg (Ne.symm hy)]
      · simp

theorem B (f g : H → ℂ) :
    (∑ χ : AddChar H ℂ, b f χ * star (b g χ)) =
      𝔼 x, f x * star (g x) := by
  simp_rw [l, Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  calc
    _ = (∑ χ : AddChar H ℂ, b f χ * χ x) * star (g x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by rw [t]

theorem o (f : H → ℂ) :
    (∑ χ : AddChar H ℂ, ‖finiteFourierCoeff f χ‖ ^ 2) = 𝔼 x, ‖f x‖ ^ 2 := by
  have h := congrArg Complex.re (B f f)
  simpa only [Complex.re_sum, D, v] using h

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem r (f : G → ℂ) (a : G) (psi : AddChar G ℂ) :
    b (fun x => f (x - a)) psi = star (psi a) * b f psi := by
  unfold b
  calc
    (𝔼 x, f (x - a) * star (psi x)) = 𝔼 x, f x * star (psi (x + a)) := by
      apply Fintype.expect_equiv (Equiv.subRight a)
      intro x
      simp
    _ = star (psi a) * 𝔼 x, f x * star (psi x) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      rw [AddChar.map_add_eq_mul, star_mul]
      ring

end Erdos3

end

end OAI
end

section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

noncomputable def i (f g : H → ℂ) (x : H) : ℂ :=
  𝔼 y, f y * g (x - y)

end Erdos3

end

end OAI
end

section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem q (f g : G → ℂ) (χ : AddChar G ℂ) :
    b (i f g) χ = b f χ * b g χ := by
  calc
    _ = 𝔼 x, f x * b (fun y => g (y - x)) χ := by
      simp only [b, i, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro y _
      ring
    _ = 𝔼 x, f x * (star (χ x) * b g χ) := by
      simp_rw [r]
    _ = _ := by
      change (𝔼 x, f x * (star (χ x) * b g χ)) =
        (𝔼 x, f x * star (χ x)) * b g χ
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      ring

theorem k (f : G → ℂ) (χ : AddChar G ℂ) :
    b (fun x => star (f (-x))) χ = star (b f χ) := by
  rw [b, l]
  apply Fintype.expect_equiv (Equiv.neg G)
  intro x
  simp only [Equiv.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  rfl

theorem w (f : G → ℂ) :
    d 2 f ^ 4 = ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff f χ‖ ^ 4 := by
  let C := i f (fun x => star (f (-x)))
  calc
    _ = 𝔼 h, ‖𝔼 x, c f h x‖ ^ 2 := by
      simpa only [A, Nat.zero_add, show 2 ^ 2 = 4 by norm_num,
        show 2 ^ 1 = 2 by norm_num] using p 0 f
    _ = 𝔼 h, ‖C h‖ ^ 2 := by
      apply Fintype.expect_equiv (Equiv.neg G)
      intro h
      simp only [C, i, Equiv.neg_apply, neg_sub,
        sub_neg_eq_add, c]
    _ = ∑ χ : AddChar G ℂ, ‖finiteFourierCoeff C χ‖ ^ 2 := (o C).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      simp only [C, q, k,
        norm_mul, norm_star]
      ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem m {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ χ : AddChar G ℂ, d 2 f ^ 2 ≤ ‖finiteFourierCoeff f χ‖ := by
  classical
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun χ : AddChar G ℂ => ‖finiteFourierCoeff f χ‖) Finset.univ_nonempty
  have N : (∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f ψ‖ ^ 2) ≤ 1 := by
    rw [o]
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (f x)) (hf x) 2
  have M : d 2 f ^ 4 ≤ ‖finiteFourierCoeff f χ‖ ^ 2 := by
    rw [w]
    calc
      _ ≤ ∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f χ‖ ^ 2 * ‖finiteFourierCoeff f ψ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro ψ _
        have h := pow_le_pow_left₀ (norm_nonneg (b f ψ))
          (hmax ψ (Finset.mem_univ ψ)) 2
        nlinarith [sq_nonneg (‖finiteFourierCoeff f ψ‖)]
      _ = ‖finiteFourierCoeff f χ‖ ^ 2 * ∑ ψ : AddChar G ℂ, ‖finiteFourierCoeff f ψ‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ ‖finiteFourierCoeff f χ‖ ^ 2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left N (sq_nonneg ‖finiteFourierCoeff f χ‖)
  refine ⟨χ, (sq_le_sq₀ (sq_nonneg (d 2 f)) (norm_nonneg (b f χ))).mp ?_⟩
  simpa only [← pow_mul, show 2 * 2 = 4 by norm_num] using M

end Erdos3

end

end OAI
end

namespace OAI.Erdos3
open scoped BigOperators
theorem K {G : Type} [Fintype G] [AddCommGroup G] (f : G → ℂ) :
    d 2 f ^ 4 = 𝔼 h, ‖𝔼 x, f x*star (f (x+h))‖^2 := by
  simpa only [A,Nat.zero_add,show 2^2=4 by norm_num,show 2^1=2 by norm_num,c] using p 0 f

end OAI.Erdos3
end FourierExtraction
open scoped BigOperators
open FourierExtraction.OAI.Erdos3 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n f hf
  obtain ⟨c,hc⟩ := m f hf
  refine ⟨c,?_⟩
  rw [← K]
  simpa only [← pow_mul,b,show 2*2=4 by norm_num] using pow_le_pow_left₀ (sq_nonneg _) O 2
