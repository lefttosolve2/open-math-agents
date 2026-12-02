import OMAStatements.S_mo_357575
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix Complex
open scoped ComplexConjugate

namespace OMA.S_mo_357575

private lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

private lemma phase_zero : phase 0 = 1 := by simp [phase]

private lemma phase_neg (t : ℝ) : phase (-t) = star (phase t) := by
  change Complex.exp (I * ((-t : ℝ) : ℂ)) = conj (Complex.exp (I * (t : ℂ)))
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

private lemma sample_star (t : ℝ) : sample (-t) = (sample t)ᴴ := by
  have hangle : angle (-t) = -angle t := by unfold angle; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sample, hangle, phase_neg]

private lemma sample_unitary (t : ℝ) : (sample t)ᴴ * sample t = 1 := by
  have hangle : angle (-t) = -angle t := by unfold angle; ring
  have hscalar : phase (angle (-t)) * phase (angle t) = 1 := by
    rw [← phase_add, hangle, neg_add_cancel, phase_zero]
  rw [← sample_star]
  unfold sample
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hscalar]

private lemma sample_commute (t s : ℝ) : sample t * sample s = sample s * sample t := by
  simp only [sample, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private lemma sample_not_projective :
    ¬ ∃ c : ℂ, sample 1 * sample 1 = c • sample (1+1) := by
  have h1 : angle 1 = 0 := by norm_num [angle]
  have h2 : angle (1+1) = Real.pi := by unfold angle; ring
  have hp : phase Real.pi = -1 := by
    rw [phase, mul_comm I, Complex.exp_pi_mul_I]
  rintro ⟨c, hc⟩
  have hc0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hc
  have hc1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) hc
  simp [sample, h1, h2, hp, phase_zero] at hc0 hc1
  rw [← hc0] at hc1
  norm_num at hc1

private lemma projective_power {X : Type} [AddCommGroup X]
    {n : ℕ} {W : X → Matrix (Fin (n+1)) (Fin (n+1)) ℂ}
    (hW : ∀ x y, ∃ c : ℂ, c ≠ 0 ∧ W x * W y = c • W (x+y))
    (x : X) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ (W x)^(k+1) = c • W ((k+1) • x) := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ k ih =>
      obtain ⟨c, hc, hp⟩ := ih
      obtain ⟨d, hd, hprod⟩ := hW ((k+1) • x) x
      refine ⟨c*d, mul_ne_zero hc hd, ?_⟩
      have hidx : (k+1) • x + x = (k.succ+1) • x := by
        simp only [Nat.succ_eq_add_one, add_nsmul, one_nsmul]
      rw [pow_succ _ (k+1), hp, smul_mul_assoc, hprod, smul_smul, hidx]

private lemma scalar_comm_power {A : Type} [Ring A] [Algebra ℂ A]
    {U V : A} {c : ℂ} (h : U*V = c • (V*U)) (k : ℕ) :
    U^k * V = c^k • (V*U^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        _ = U^k * (U*V) := by rw [pow_succ, mul_assoc]
        _ = c • ((U^k * V)*U) := by rw [h, mul_smul_comm, mul_assoc]
        _ = c^(k+1) • (V * U^(k+1)) := by
          rw [ih, smul_mul_assoc, smul_smul, pow_succ c, pow_succ U, mul_assoc, mul_comm c]

private lemma finite_commute {X : Type} [AddCommGroup X] (n : ℕ)
    (W : X → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hDiv : ∀ x : X, ∃ x' : X, (n+1) • x' = x)
    (hDet : ∀ x, (W x).det ≠ 0)
    (hW : ∀ x y, ∃ c : ℂ, c ≠ 0 ∧ W x * W y = c • W (x+y))
    (x y : X) : W x * W y = W y * W x := by
  obtain ⟨z, hz⟩ := hDiv x
  obtain ⟨a, ha, hab⟩ := hW z y
  obtain ⟨b, hb, hba⟩ := hW y z
  let c : ℂ := a/b
  have hc : W z * W y = c • (W y * W z) := by
    rw [hab, hba, add_comm y z, smul_smul]
    have hmul : c*b=a := by dsimp [c]; field_simp
    rw [hmul]
  have hdet := congrArg Matrix.det hc
  simp only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at hdet
  have hpow : c^(n+1) = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (hDet y) (hDet z))
    simpa [mul_comm (W y).det (W z).det] using hdet.symm
  have hcomm := scalar_comm_power hc (n+1)
  rw [hpow, one_smul] at hcomm
  obtain ⟨d, hd, hpower⟩ := projective_power hW z n
  rw [hz] at hpower
  have hx : W x = d⁻¹ • (W z)^(n+1) := by
    rw [hpower, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [hx, smul_mul_assoc, mul_smul_comm, hcomm]

private lemma gauge_alternating {X A : Type} [AddCommGroup X] [Ring A] [Algebra ℂ A]
    (q : X → X → ℝ) (W : X → A)
    (hL : ∀ x y z, q (x+y) z = q x z + q y z)
    (hR : ∀ x y z, q x (y+z) = q x y + q x z)
    (hW : ∀ x y, W x * W y = phase (q x y) • W (x+y))
    (x y : X) :
    gauge q W x * gauge q W y = phase ((q x y-q y x)/2) • gauge q W (x+y) := by
  simp only [gauge, smul_mul_assoc, mul_smul_comm, hW, smul_smul, ← phase_add]
  congr 2
  rw [hL, hR x, hR y]
  ring

end OMA.S_mo_357575

open OMA.S_mo_357575 in
theorem OMA.solution : type_of% @OMA.S_mo_357575.main :=
  ⟨⟨fun t => ⟨sample_star t, sample_unitary t⟩, sample_commute, sample_not_projective⟩,
    finite_commute, gauge_alternating⟩
