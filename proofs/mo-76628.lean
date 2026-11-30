import OMAStatements.S_mo_76628
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.IntervalCases

-- Problem: ℤ[√-d] is not a UFD when d ≡ 1 mod 4 (MathOverflow 76628)
-- Upstream: formal-conjectures statements/mo-76628.lean (declaration OMA.S_mo_76628.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- 2 is irreducible (no element has norm a² + d b² = 2, since d ≥ 5), but not prime:
-- 2 divides (1 + √-d)² = (1 - d) + 2√-d without dividing 1 + √-d.

namespace OMA.P76628

theorem norm_eq (d : ℕ) (z : ℤ√(-(d : ℤ))) : z.norm = z.re * z.re + d * z.im * z.im := by
  rw [Zsqrtd.norm_def]; ring

theorem isUnit_of_norm (d : ℕ) (z : ℤ√(-(d : ℤ))) (h : z.norm = 1) : IsUnit z := by
  rw [Zsqrtd.isUnit_iff_norm_isUnit, h]; exact isUnit_one

theorem not_two (d : ℕ) (hd : 5 ≤ d) (z : ℤ√(-(d : ℤ))) : z.norm ≠ 2 := by
  rw [norm_eq]
  intro h
  rcases eq_or_ne z.im 0 with h0 | h0
  · rw [h0] at h
    have h1 : z.re * z.re = 2 := by linarith
    have h2 : z.re ≤ 1 ∧ -1 ≤ z.re := by constructor <;> nlinarith
    have h3 : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
    rcases h3 with h3 | h3 | h3 <;> rw [h3] at h1 <;> norm_num at h1
  · have h1 : 1 ≤ z.im * z.im := by
      rcases lt_or_gt_of_ne h0 with h | h <;> nlinarith
    have h2 : (5 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_self_nonneg z.re]

theorem aux (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * y = 4) (hx2 : x ≠ 2) (hy2 : y ≠ 2) :
    x = 1 ∨ y = 1 := by
  have hy1 : 1 ≤ y := by
    rcases eq_or_lt_of_le hy with h0 | h0
    · rw [← h0] at h; simp at h
    · omega
  have hx4 : x ≤ 4 := by nlinarith
  interval_cases x <;> omega

end OMA.P76628

open OMA.P76628 in
theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd1 hd4 _ hufd
  have hd : 5 ≤ d := by omega
  have hdz : ((-(d : ℤ)) : ℤ) ≤ 0 := by omega
  have hnn : ∀ z : ℤ√(-(d : ℤ)), 0 ≤ z.norm := Zsqrtd.norm_nonneg hdz
  have hirr : Irreducible (2 : ℤ√(-(d : ℤ))) := by
    rw [irreducible_iff]
    have h2n : (2 : ℤ√(-(d : ℤ))).norm = 4 := by
      rw [norm_eq]; norm_num
    refine ⟨?_, ?_⟩
    · rw [Zsqrtd.isUnit_iff_norm_isUnit, h2n, Int.isUnit_iff]; norm_num
    · intro a b hab
      have hn : a.norm * b.norm = 4 := by rw [← Zsqrtd.norm_mul, ← hab, h2n]
      have ha := hnn a
      have hb := hnn b
      have ha2 := not_two d hd a
      have hb2 := not_two d hd b
      have hcases := aux _ _ ha hb hn ha2 hb2
      rcases hcases with h | h
      · exact Or.inl (isUnit_of_norm d a h)
      · exact Or.inr (isUnit_of_norm d b h)
  have hp : Prime (2 : ℤ√(-(d : ℤ))) := UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr
  let w : ℤ√(-(d : ℤ)) := ⟨1, 1⟩
  have hc : ((2 : ℤ) : ℤ√(-(d : ℤ))) = 2 := by norm_num
  have hdvd : (2 : ℤ√(-(d : ℤ))) ∣ w * w := by
    rw [← hc, Zsqrtd.intCast_dvd]
    simp only [w, Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor
    · omega
    · norm_num
  have hw := hp.dvd_or_dvd hdvd
  have hw' : (2 : ℤ√(-(d : ℤ))) ∣ w := by rcases hw with h | h <;> exact h
  rw [← hc, Zsqrtd.intCast_dvd] at hw'
  simp [w] at hw'
