import OMAStatements.S_oeis_a338193
import Mathlib

section
open PowerSeries Finset

namespace D5.S1.Recurrence.Residue.IntegralEGFComposition

noncomputable def q0 (f : PowerSeries ℚ) (n : ℕ) : ℚ := n.factorial * coeff n f

@[simp] theorem q1 (f : PowerSeries ℚ) : q0 f 0 = constantCoeff f := by
  simp [q0, coeff_zero_eq_constantCoeff]

@[simp] theorem q2 (f : PowerSeries ℚ) (n : ℕ) :
    q0 (PowerSeries.derivative (R := ℚ) f) n = q0 f (n + 1) := by
  simp [q0, coeff_derivative, Nat.factorial_succ]
  ring

@[simp] theorem q3 (f : PowerSeries ℚ) (n : ℕ) :
    q0 (X * f) (n + 1) = (n + 1 : ℚ) * q0 f n := by
  simp [q0, Nat.factorial_succ, mul_assoc]

@[simp] theorem eCoeff_exp (n : ℕ) : q0 (exp ℚ) n = 1 := by
  simp [q0, coeff_exp, Nat.factorial_ne_zero]

@[simp] theorem eCoeff_X (n : ℕ) : q0 (X : PowerSeries ℚ) n = if n = 1 then 1 else 0 := by
  by_cases h : n = 1 <;> simp [q0, coeff_X, h]

def q4 {R : Type*} [CommSemiring R] (f g : ℕ → R) : ℕ → R
  | 0 => f 0
  | n + 1 => ∑ i : Fin (n + 1), (n.choose i : R) *
      q4 (fun j => f (j + 1)) g i * g (n - i + 1)
termination_by n => n

theorem q5 {R : Type*} [CommSemiring R] {f f' g g' : ℕ → R}
    {n : ℕ} (hf : ∀ i ≤ n, f i = f' i) (hg : ∀ i ≤ n, g i = g' i) :
    q4 f g n = q4 f' g' n := by
  induction n using Nat.strong_induction_on generalizing f f' with
  | h n ih =>
    cases n with
    | zero => simpa only [q4] using hf 0 (by omega)
    | succ n =>
      simp only [q4]
      apply sum_congr rfl
      intro i _
      rw [ih i i.isLt (fun j hj => hf (j + 1) (by omega))
        (fun j hj => hg j (by omega)), hg (n - i + 1) (by omega)]

end D5.S1.Recurrence.Residue.IntegralEGFComposition

end

section
open PowerSeries Finset
open D5.S1.Recurrence.Residue.IntegralEGFComposition

namespace D5.S1.Recurrence.Residue.QuarticEGFFixedPoint

noncomputable def q6 (s : ℕ → ℚ) : PowerSeries ℚ := mk (fun n => s n / n.factorial)

@[simp] theorem q7 (s : ℕ → ℚ) (n : ℕ) : q0 (q6 s) n = s n := by
  simp only [q6, q0, coeff_mk]
  exact mul_div_cancel₀ _ (by exact_mod_cast n.factorial_ne_zero)

theorem q8 {f g : PowerSeries ℚ} (h : ∀ n, q0 f n = q0 g n) : f = g := by
  ext n
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) (h n)

@[simp] theorem q9 (s : ℕ → ℚ) : constantCoeff (q6 s) = s 0 := by
  rw [← q1, q7]

def qa {R : Type*} [Zero R] [One R] (n : ℕ) : R := if n = 1 then 1 else 0

def qb {R : Type*} [CommSemiring R] (f : ℕ → R) : ℕ → ℕ → R
  | 0 => qa
  | k + 1 => q4 f (qb f k)

theorem qc {R : Type*} [CommSemiring R] {f g : ℕ → R} {n : ℕ}
    (h : ∀ i ≤ n, f i = g i) (k : ℕ) : qb f k n = qb g k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    apply q5 h
    intro i hi
    exact ih (fun j hj => h j (hj.trans hi))

noncomputable def qd (f : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => X
  | k + 1 => f.subst (qd f k)

@[simp] theorem qe {f : PowerSeries ℚ}
    (hf : constantCoeff f = 0) (k : ℕ) : constantCoeff (qd f k) = 0 := by
  induction k with
  | zero => simp [qd]
  | succ k ih => exact constantCoeff_subst_eq_zero ih f hf

def step {R : Type*} [CommSemiring R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => (n + 1 : R) * q4 (fun _ => 1) (qb f 4) n

theorem qf {R : Type*} [CommSemiring R] {f g : ℕ → R} {d : ℕ}
    (h : ∀ i < d, f i = g i) : ∀ i < d + 1, step f i = step g i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    simp only [step]
    congr 1
    apply q5 (fun _ _ => rfl)
    intro j hj
    exact qc (fun k hk => h k (by omega)) 4

def qg : ℕ → ℕ → ℕ
  | 0 => fun n => n
  | d + 1 => step (qg d)

theorem qh {d stage : ℕ} (h : d ≤ stage) :
    ∀ i < d, qg d i = qg stage i := by
  induction d generalizing stage with
  | zero => intro i hi; omega
  | succ d ih =>
    cases stage with
    | zero => omega
    | succ stage => exact qf (ih (by omega))

def a (n : ℕ) : ℕ := qg (n + 1) n

theorem qi (d : ℕ) : ∀ i < d, a i = qg d i := by
  intro i hi
  exact qh (by omega : i + 1 ≤ d) i (by omega)

theorem qj : a = step a := by
  funext n
  have h := qf (qi (n + 1)) n (by omega)
  exact (qi (n + 2) n (by omega)).trans h.symm

@[simp] theorem a_zero : a 0 = 0 := by rw [qj]; rfl

noncomputable def A : PowerSeries ℚ := q6 (fun n => a n)

end D5.S1.Recurrence.Residue.QuarticEGFFixedPoint

end

section

open PowerSeries Finset
open D5.S1.Recurrence.Residue.IntegralEGFComposition
open D5.S1.Recurrence.Residue.QuarticEGFFixedPoint (q6 q7 q8)

namespace D5.S1.Recurrence.Algebraic.SchroderIntegralEGF

open OMA.S_oeis_a338193 (f)

private noncomputable def F (j : ℕ) : PowerSeries ℚ := q6 (fun m => f j m)
noncomputable def R : PowerSeries ℚ := largeSchroderSeries.map (Nat.castRingHom ℚ)

theorem R_eq : R = 1 + X * R + X * R ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simpa only [map_add, map_one, map_mul, map_X, map_pow, R] using h

theorem R_zero : constantCoeff R = 1 := by
  simp [R, ← coeff_zero_eq_constantCoeff, coeff_map]
private theorem qk (j : ℕ) : constantCoeff (F j) = 1 := by simp [F, f]
private theorem ql (j m : ℕ) : q0 (F j) m = (f j m : ℚ) := q7 _ _

private theorem row_eq (j : ℕ) : F (j + 1) = F j + X * (F (j + 1) + F (j + 2)) := by
  apply q8
  intro m
  cases m with
  | zero => simp [q1, qk]
  | succ m =>
    have hadd (a b : PowerSeries ℚ) (k : ℕ) : q0 (a+b) k = q0 a k + q0 b k := by
      simp [q0, mul_add]
    rw [hadd, q3, hadd, ql, ql, ql, ql, f]
    push_cast
    ring

private theorem qm (j : ℕ) : F 0 * R ^ (j+1) = F 0 * R ^ j +
    X * (F 0 * R ^ (j+1) + F 0 * R ^ (j+2)) := by
  have h := R_eq
  rw [pow_succ, show j+2 = (j+1)+1 by omega, pow_succ, pow_succ]
  linear_combination F 0 * R ^ j * h

private theorem qn (j : ℕ) : F j = F 0 * R ^ j := by
  have h : ∀ m j, coeff m (F j) = coeff m (F 0 * R ^ j) := by
    intro m
    induction m with
    | zero => intro j; simp [coeff_zero_eq_constantCoeff, qk, R_zero]
    | succ m ih =>
      intro j
      induction j with
      | zero => simp
      | succ j hj =>
        have hF := congrArg (coeff (m+1)) (row_eq j)
        have hG := congrArg (coeff (m+1)) (qm j)
        simp only [map_add, coeff_succ_X_mul] at hF hG
        rw [hj, ih, ih] at hF
        exact hF.trans hG.symm
  ext m
  exact h m j

private noncomputable def B : PowerSeries ℚ := F 0 * (1 - X * R)
private theorem B_zero : constantCoeff B = 1 := by simp [B, qk]
private theorem qo : PowerSeries.derivative (R := ℚ) B = F 0 := by
  have hb : B = F 0 - X * F 1 := by rw [qn 1]; simp only [pow_one, B]; ring
  apply q8
  intro m
  rw [q2, hb]
  have hsub (a b : PowerSeries ℚ) (k : ℕ) : q0 (a-b) k = q0 a k - q0 b k := by
    simp [q0, mul_sub]
  rw [hsub]
  rw [ql, q3, ql, ql, f]
  push_cast
  ring

private noncomputable def D : PowerSeries ℚ := 1 - X * R

private theorem qp : constantCoeff D = 1 := by simp [D]
private theorem qq : D ^ 2 - (1 + X) * D + 2 * X = 0 := by
  dsimp [D]
  linear_combination -X * R_eq

private def Algebraic (S : PowerSeries ℚ) : Prop :=
  (1 + X) * S * PowerSeries.derivative (R := ℚ) S - 2 * X * (PowerSeries.derivative (R := ℚ) S) ^ 2 - S ^ 2 = 0

private theorem qr : Algebraic B := by
  unfold Algebraic
  rw [qo]
  change (1+X) * (F 0 * D) * F 0 - 2*X*(F 0)^2 - (F 0 * D)^2 = 0
  linear_combination -(F 0)^2 * qq

private theorem qs (S : PowerSeries ℚ) (hS : constantCoeff S = 1) :
    Algebraic S ↔ D * PowerSeries.derivative (R := ℚ) S = S := by
  constructor
  · intro h
    have hz : (D * PowerSeries.derivative (R := ℚ) S - S) *
        (2*X*D*PowerSeries.derivative (R := ℚ) S - D^2*S) = 0 := by
      unfold Algebraic at h
      linear_combination -D^2 * h - D * S * PowerSeries.derivative (R := ℚ) S * qq
    have hn : 2*X*D*PowerSeries.derivative (R := ℚ) S - D^2*S ≠ 0 := by
      intro he
      have hc := congrArg constantCoeff he
      simp [qp, hS] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
  · intro h
    have hD : D ≠ 0 := by intro hz; have := congrArg constantCoeff hz; simp [qp] at this
    apply (mul_left_cancel₀ (pow_ne_zero 2 hD))
    linear_combination -S^2 * qq +
      ((1+X)*D*S - 2*X*(D*PowerSeries.derivative (R := ℚ) S+S)) * h

noncomputable def qt (S : PowerSeries ℚ) : PowerSeries ℚ :=
  mk (fun n => if n = 0 then 0 else coeff (n-1) S / n)

theorem qu (S : PowerSeries ℚ) : constantCoeff (qt S) = 0 := by
  simp [qt]

theorem qv (S : PowerSeries ℚ) : PowerSeries.derivative (R := ℚ) (qt S) = S := by
  ext n
  simp [qt, coeff_derivative, Nat.cast_add, Nat.cast_one,
    show (n : ℚ) + 1 ≠ 0 by positivity]

def qw (S : PowerSeries ℚ) : Prop :=
  constantCoeff S = 1 ∧ S = 1 + qt
    (PowerSeries.derivative (R := ℚ) (X*S⁻¹) * (PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹))⁻¹)

private theorem qx (S : PowerSeries ℚ) (hS : constantCoeff S = 1) :
    qw S ↔ PowerSeries.derivative (R := ℚ) S * PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹) = PowerSeries.derivative (R := ℚ) (X*S⁻¹) := by
  have hd : constantCoeff (PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹)) ≠ 0 := by
    simp [Derivation.leibniz, constantCoeff_inv, hS]
  constructor
  · intro h
    have he := congrArg (PowerSeries.derivative (R := ℚ)) h.2
    simp only [map_add, derivative_one, qv, zero_add] at he
    exact (eq_mul_inv_iff_mul_eq hd).mp he
  · intro h
    refine ⟨hS, PowerSeries.derivative.ext ?_ ?_⟩
    · simpa only [map_add, derivative_one, qv, zero_add] using
        (eq_mul_inv_iff_mul_eq hd).mpr h
    · simp [hS, qu]

private theorem qy (S : PowerSeries ℚ) (hS : constantCoeff S = 1) :
    qw S ↔ Algebraic S := by
  rw [qx S hS]
  have hSU : S * S⁻¹ = 1 := PowerSeries.mul_inv_cancel S (by simp [hS])
  have hS0 : S ≠ 0 := by intro hz; have := congrArg constantCoeff hz; simp [hS] at this
  have hN : PowerSeries.derivative (R := ℚ) (X*S⁻¹) * S^2 = S - X*PowerSeries.derivative (R := ℚ) S := by
    simp only [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul]
    calc
      _ = S*(S*S⁻¹) - X*PowerSeries.derivative (R := ℚ) S*(S*S⁻¹)^2 := by ring
      _ = _ := by rw [hSU]; ring
  have hQ : PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹) * S^3 = S - 2*X*PowerSeries.derivative (R := ℚ) S := by
    rw [pow_two, PowerSeries.mul_inv_rev]
    simp only [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul]
    calc
      _ = S*(S*S⁻¹)^2 - 2*X*PowerSeries.derivative (R := ℚ) S*(S*S⁻¹)^3 := by ring
      _ = _ := by rw [hSU]; ring
  have he : (PowerSeries.derivative (R := ℚ) S * PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹) - PowerSeries.derivative (R := ℚ) (X*S⁻¹)) * S^3 =
      (1+X)*S*PowerSeries.derivative (R := ℚ) S - 2*X*(PowerSeries.derivative (R := ℚ) S)^2 - S^2 := by
    calc
      _ = PowerSeries.derivative (R := ℚ) S * (PowerSeries.derivative (R := ℚ) (X*(S^2)⁻¹)*S^3) -
          S*(PowerSeries.derivative (R := ℚ) (X*S⁻¹)*S^2) := by ring
      _ = _ := by rw [hN, hQ]; ring
  unfold Algebraic
  rw [← he]
  exact ⟨fun h => by rw [h, sub_self, zero_mul],
    fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 3 hS0))⟩

private theorem qz (S T : PowerSeries ℚ) (hS : qw S) (hT : qw T) :
    S = T := by
  have hlS := (qs S hS.1).mp ((qy S hS.1).mp hS)
  have hlT := (qs T hT.1).mp ((qy T hT.1).mp hT)
  have hD : D⁻¹ * D = 1 := PowerSeries.inv_mul_cancel D (by simp [qp])
  have heS : PowerSeries.derivative (R := ℚ) S = D⁻¹ * S := by
    conv_rhs => rw [← hlS, ← mul_assoc, hD, one_mul]
  have heT : PowerSeries.derivative (R := ℚ) T = D⁻¹ * T := by
    conv_rhs => rw [← hlT, ← mul_assoc, hD, one_mul]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using hS.1.trans hT.1.symm
    | succ n =>
      have hs : coeff n (D⁻¹*S) = coeff n (D⁻¹*T) := by
        rw [coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro ij hij
        have hb := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [ih ij.2 (by omega)]
      have hS' := congrArg (coeff n) heS
      have hT' := congrArg (coeff n) heT
      rw [coeff_derivative] at hS' hT'
      exact mul_right_cancel₀ (by positivity : (n : ℚ)+1 ≠ 0)
        (hS'.trans (hs.trans hT'.symm))

private theorem qA : qw B := (qy B B_zero).mpr qr

theorem qB : ∃! S : PowerSeries ℚ, qw S :=
  ⟨B, qA, fun S hS => qz S B hS qA⟩

noncomputable def A : PowerSeries ℚ := Classical.choose qB

theorem qC : qw A := (Classical.choose_spec qB).1

theorem qD (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℚ) * PowerSeries.coeff n A = (f 0 (n - 1) : ℚ) := by
  have hBA : B = A := qz B A qA qC
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change q0 A (m+1) = (f 0 m : ℚ)
  rw [← hBA, ← q2, qo, ql]

end D5.S1.Recurrence.Algebraic.SchroderIntegralEGF

end

open PowerSeries D5.S1.Recurrence.Algebraic.SchroderIntegralEGF in
theorem OMA.solution : type_of% @OMA.S_oeis_a338193.main := by
  intro S hS hode n hn
  have hAlg : (1 + X) * S * derivative ℚ S - 2 * X * (derivative ℚ S) ^ 2 - S ^ 2 = 0 := by
    linear_combination hode
  have hO : qw S := (qy S hS).mpr hAlg
  have hSA : S = A := qz S A hO qC
  rw [hSA, mul_comm]
  exact qD n hn
