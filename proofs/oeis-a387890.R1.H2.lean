import OMAReductions.R_oeis_a387890_R1
import Mathlib

/-! No odd u > 1 satisfies u^2 + 1 = 2 * v^3. Classical argument in the Gaussian integers:
with u = 2m+1 and w = (m+1) - m*i we have u + i = (1+i) w and w * conj w = v^3 with w and conj w
coprime, so w is a unit times a cube, hence a cube (units of Z[i] are cubes). Writing w = (a+bi)^3,
the sum of the real and imaginary parts gives (a-b)(a^2+4ab+b^2) = 1, forcing m = 0. -/

namespace A387890H2

/-- The units of the Gaussian integers are cubes. -/
lemma unit_is_cube (μ : GaussianInt) (hμ : IsUnit μ) : ∃ e : GaussianInt, e ^ 3 = μ := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by norm_num) μ).mpr hμ
  rw [Zsqrtd.norm_def] at hn
  have h1 : μ.re ^ 2 + μ.im ^ 2 = 1 := by nlinarith
  have hre : μ.re ≤ 1 ∧ -1 ≤ μ.re := by constructor <;> nlinarith [sq_nonneg μ.im]
  have him : μ.im ≤ 1 ∧ -1 ≤ μ.im := by constructor <;> nlinarith [sq_nonneg μ.re]
  obtain ⟨a, b⟩ := μ
  simp only at h1 hre him
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num at h1
  · exact ⟨⟨-1, 0⟩, by ext <;> simp [pow_succ]⟩
  · exact ⟨⟨0, 1⟩, by ext <;> simp [pow_succ]⟩
  · exact ⟨⟨0, -1⟩, by ext <;> simp [pow_succ]⟩
  · exact ⟨⟨1, 0⟩, by ext <;> simp [pow_succ]⟩

lemma cube_re_im (a b : ℤ) :
    ((⟨a, b⟩ : GaussianInt) ^ 3).re = a ^ 3 - 3 * a * b ^ 2 ∧
    ((⟨a, b⟩ : GaussianInt) ^ 3).im = 3 * a ^ 2 * b - b ^ 3 := by
  constructor <;> simp [pow_succ] <;> ring

lemma int_cases (a b m : ℤ) (hm : 0 ≤ m)
    (h1 : a ^ 3 - 3 * a * b ^ 2 = m + 1) (h2 : 3 * a ^ 2 * b - b ^ 3 = -m) : m = 0 := by
  have hf : (a - b) * (a ^ 2 + 4 * a * b + b ^ 2) = 1 := by linear_combination h1 + h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hf with h | h
  · have hb : a = b + 1 := by linarith
    subst hb
    have h3 : (b + 1) ^ 2 + 4 * (b + 1) * b + b ^ 2 = 1 := by
      rw [h, one_mul] at hf; exact hf
    have h4 : b * (b + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · subst h5; nlinarith
    · have : b = -1 := by linarith
      subst this; nlinarith
  · have hb : a = b - 1 := by linarith
    subst hb
    have h3 : (b - 1) ^ 2 + 4 * (b - 1) * b + b ^ 2 = -1 := by
      rw [h] at hf; linarith
    have h4 : 3 * (b * (b - 1)) + 1 = 0 := by nlinarith
    omega

theorem key_eq : ∀ u v : ℕ, 1 < u → Odd u → u ^ 2 + 1 ≠ 2 * v ^ 3 := by
  intro u v hu hodd heq
  obtain ⟨m, rfl⟩ := hodd
  have hv : 2 * m ^ 2 + 2 * m + 1 = v ^ 3 := by nlinarith
  have hvz : (2 * (m : ℤ) ^ 2 + 2 * m + 1) = (v : ℤ) ^ 3 := by exact_mod_cast hv
  set w : GaussianInt := ⟨(m : ℤ) + 1, -(m : ℤ)⟩ with hw
  have hprod : w * star w = ((v : ℤ) : GaussianInt) ^ 3 := by
    ext <;> simp [hw, pow_succ] <;> nlinarith [hvz]
  have hcop : IsCoprime w (star w) := by
    refine ⟨star w - ((m : GaussianInt) ^ 2 + m) * (1 - ⟨0, 1⟩),
      -(((m : GaussianInt) ^ 2 + m) * (1 + ⟨0, 1⟩)), ?_⟩
    ext <;> simp [hw, pow_succ] <;> ring
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  obtain ⟨μ, hμ⟩ := hd
  obtain ⟨f, hf⟩ := unit_is_cube (μ : GaussianInt) μ.isUnit
  have hcube : (d * f) ^ 3 = w := by rw [mul_pow, hf]; exact hμ
  generalize d * f = e at hcube
  obtain ⟨a, b⟩ := e
  obtain ⟨c1, c2⟩ := cube_re_im a b
  have e1 := congrArg Zsqrtd.re hcube
  have e2 := congrArg Zsqrtd.im hcube
  rw [c1] at e1
  rw [c2] at e2
  simp only [hw] at e1 e2
  have := int_cases a b m (by positivity) e1 e2
  omega

end A387890H2

theorem OMA.solution : OMA.R_oeis_a387890_R1.H2 := A387890H2.key_eq
