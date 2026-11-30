import OMAStatements.S_mo_409188
import Mathlib

namespace MO409188Koranyi

abbrev H := ℝ × ℝ × ℝ

noncomputable def hmul (g h : H) : H :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 + (g.1 * h.2.1 - g.2.1 * h.1) / 2)

noncomputable def N (g : H) : ℝ :=
  Real.sqrt (Real.sqrt ((g.1 ^ 2 + g.2.1 ^ 2) ^ 2 + 16 * g.2.2 ^ 2))

private def A (g : H) : ℂ := ⟨g.1 ^ 2 + g.2.1 ^ 2, 4 * g.2.2⟩
private def B (g : H) : ℂ := ⟨g.1, g.2.1⟩
private def Bm (g : H) : ℂ := ⟨g.1, -g.2.1⟩

private theorem N_eq (g : H) : N g = Real.sqrt ‖A g‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [A, N]
  ring_nf

private theorem B_bound (g : H) : ‖B g‖ ≤ N g := by
  rw [N_eq, Complex.norm_eq_sqrt_sq_add_sq (B g)]
  exact Real.sqrt_le_sqrt (Complex.re_le_norm (A g))

private theorem Bm_eq (g : H) : ‖Bm g‖ = ‖B g‖ := by
  simp [Complex.norm_eq_sqrt_sq_add_sq, B, Bm]

private theorem A_mul (g h : H) : A (hmul g h) = A g + A h + 2 * Bm g * B h := by
  apply Complex.ext <;> simp [A, B, Bm, hmul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im] <;> ring

/-- Triangle inequality for the fourth-root Korányi norm, using the group's left product. -/
theorem subadditive (g h : H) : N (hmul g h) ≤ N g + N h := by
  have sqN (k : H) : (N k)^2 = ‖A k‖ := by rw [N_eq, Real.sq_sqrt (norm_nonneg _)]
  have nonnegN (k : H) : 0 ≤ N k := Real.sqrt_nonneg _
  have cross : ‖Bm g‖ * ‖B h‖ ≤ N g * N h := by
    rw [Bm_eq]
    exact mul_le_mul (B_bound g) (B_bound h) (norm_nonneg _) (nonnegN _)
  have tri := norm_add_le (A g + A h) (2 * Bm g * B h)
  have tri' := norm_add_le (A g) (A h)
  rw [← A_mul] at tri
  norm_num [norm_mul] at tri
  have hsq : N (hmul g h) ^ 2 ≤ (N g + N h) ^ 2 := by
    nlinarith only [sqN (hmul g h), sqN g, sqN h, cross, tri, tri']
  exact le_of_sq_le_sq hsq (add_nonneg (nonnegN _) (nonnegN _))

end MO409188Koranyi

open OMA.S_mo_409188

private theorem rho_nn (g : H) : 0 ≤ rho g := by unfold rho; positivity

private theorem fourth (p q : H) : Kdist p q ^ 4 = rho (hmul (hinv p) q) := by
  unfold Kdist
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (rho_nn _)]

private theorem same (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 4 = b ^ 4) : a = b := by
  rcases lt_trichotomy a b with h'|h'|h'
  · have : a ^ 4 < b ^ 4 := by gcongr
    linarith
  · exact h'
  · have : b ^ 4 < a ^ 4 := by gcongr
    linarith

private theorem kl (p q : H) : 0 ≤ Kdist p q := Real.sqrt_nonneg _

private theorem mulAssoc (a b c : H) : hmul (hmul a b) c = hmul a (hmul b c) := by
  ext <;> simp [hmul] <;> ring

private theorem mc : ModelChecks := by
  constructor
  · exact mulAssoc
  · intro a; constructor <;> ext <;> simp [hmul]
  · intro a; constructor <;> ext <;> simp [hmul, hinv] <;> ring
  · unfold hmul; fun_prop
  · unfold hinv; fun_prop
  · intro a b c; ext <;> simp [hmul, hinv] <;> ring
  · exact kl
  · intro a b
    constructor
    · intro h
      have hz := fourth a b
      rw [h, zero_pow (by decide)] at hz
      let k := hmul (hinv a) b
      change 0 = (k.1^2 + k.2.1^2)^2 + 16 * k.2.2^2 at hz
      have h1 : k.1^2 + k.2.1^2 = 0 := by nlinarith [sq_nonneg k.2.2, sq_nonneg (k.1^2+k.2.1^2)]
      have hx : k.1 = 0 := by nlinarith [sq_nonneg k.2.1, sq_nonneg k.1]
      have hy : k.2.1 = 0 := by nlinarith [sq_nonneg k.2.1, sq_nonneg k.1]
      have ht : k.2.2 = 0 := by nlinarith [sq_nonneg (k.1^2 + k.2.1^2), sq_nonneg k.2.2]
      change -a.1 + b.1 = 0 at hx
      change -a.2.1 + b.2.1 = 0 at hy
      change -a.2.2 + b.2.2 + ((-a.1)*b.2.1 - (-a.2.1)*b.1)/2 = 0 at ht
      have ex : a.1 = b.1 := by linarith
      have ey : a.2.1 = b.2.1 := by linarith
      rw [ex, ey] at ht
      exact Prod.ext ex (Prod.ext ey (by nlinarith))
    · rintro rfl
      apply same _ _ (kl _ _) (by positivity)
      rw [fourth]
      simp [rho, hmul, hinv] <;> ring
  · intro a b; apply same _ _ (kl _ _) (kl _ _); rw [fourth, fourth]; dsimp [rho, hmul, hinv]; ring
  · intro a b c
    have he : hmul (hmul (hinv a) b) (hmul (hinv b) c) = hmul (hinv a) c := by
      ext <;> simp [hmul, hinv] <;> ring
    have h := MO409188Koranyi.subadditive (hmul (hinv a) b) (hmul (hinv b) c)
    change MO409188Koranyi.N (hmul (hmul (hinv a) b) (hmul (hinv b) c)) ≤ Kdist a b + Kdist b c at h
    rw [he] at h
    exact h
  · intro a b c; apply same _ _ (kl _ _) (kl _ _); rw [fourth, fourth]; dsimp [rho, hmul, hinv]; ring
  · unfold Kdist rho hmul hinv; fun_prop
  · unfold dil; fun_prop
  · intro t a b; ext <;> simp [hmul, dil] <;> ring
  · intro a; ext <;> simp [dil]
  · intro s t a; ext <;> simp [dil] <;> ring
  · intro t ht a b
    apply same _ _ (kl _ _) (mul_nonneg ht.le (kl _ _))
    rw [fourth, mul_pow, fourth]; dsimp [rho, hmul, hinv, dil]; ring

private theorem fourth_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^4 < y^4) : x < y := by
  by_contra! h'
  have : y^4 ≤ x^4 := by gcongr
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_409188.main := by
  refine ⟨mc, ?_⟩
  intro M hM
  let s := M+1
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨(-s, 0, -s ^ 2), (0, -2 * s, -2 * s ^ 2), ?_, ?_, ?_⟩
  · apply fourth_lt hM.le (kl _ _)
    rw [fourth]
    have h : M ^ 4 < s ^ 4 := by dsimp [s]; gcongr <;> linarith
    dsimp [rho, hmul, hinv]; nlinarith [pow_pos hs 4]
  · apply fourth_lt (kl _ _) (kl _ _); rw [fourth, fourth]; dsimp [rho, hmul, hinv]; nlinarith [pow_pos hs 4]
  · apply fourth_lt (kl _ _) (kl _ _); rw [fourth, fourth]; dsimp [dil, rho, hmul, hinv]; nlinarith [pow_pos hs 4]
