import OMAReductions.R_itp_shannon_capacity_c7_R2
import Mathlib

-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R2
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open Classical

-- The cosine identity and the rational root comparison follow @Acelogic's
-- seven-cycle cubic argument in https://github.com/lefttosolve2/open-math-agents/pull/70945.
private lemma below_theta : (331755/100000 : ℝ) < lovaszThetaOddCycle 7 := by
  let x := Real.pi / 7
  let c := Real.cos x
  let t := lovaszThetaOddCycle 7
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by dsimp [x]; linarith [Real.pi_pos],
    by dsimp [x]; linarith [Real.pi_pos]⟩
  have h : Real.cos (3*x) = -Real.cos (2*(2*x)) := by
    rw [show 3*x = Real.pi-2*(2*x) by dsimp [x]; ring, Real.cos_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul, Real.cos_two_mul] at h
  have product : (c+1)*(8*c^3-4*c^2-4*c+1)=0 := by
    dsimp [c]
    linear_combination h
  have root := (mul_eq_zero.mp product).resolve_left (by linarith)
  have cubic : t^3+7*t^2-49*t+49=0 := by
    change (7*c/(1+c))^3+7*(7*c/(1+c))^2-49*(7*c/(1+c))+49=0
    field_simp
    linear_combination 49*root
  have cosLower := Real.cos_le_cos_of_nonneg_of_le_pi
    (x:=Real.pi/7) (y:=Real.pi/6) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at cosLower
  have ht : 3 ≤ t := by
    change 3 ≤ 7*c/(1+c)
    rw [le_div_iff₀ (by linarith)]
    change Real.sqrt 3 / 2 ≤ c at cosLower
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  change 331755/100000 < t
  by_contra! bad
  have monotone : 0 ≤ t^2+t*(331755/100000)+(331755/100000)^2+7*(t+331755/100000)-49 := by
    nlinarith only [sq_nonneg (t-3), ht]
  nlinarith only [cubic, mul_nonneg (sub_nonneg.mpr bad) monotone]

/-- Every code exceeding the given power bound produces a zero-error systematic
encoder at some scale, with 53 data symbols for every 33 check symbols. -/
def H1 : Prop :=
  let near := fun a b : Fin 7 => a = b ∨ (cycleGraph 7).Adj a b
  ∀ (n : ℕ) (C : Finset (Fin n → Fin 7)),
    (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _) →
    7^(53*n) < C.card^86 →
    ∃ k : ℕ, 0 < k ∧ ∃ F : (Fin (53*k) → Fin 7) → Fin (33*k) → Fin 7,
      ∀ x y, (∀ i, near (x i) (y i)) → (∀ j, near (F x j) (F y j)) → x = y

/-- Every such encoder needs more than k/43 checks that have no cubic
separator on pairs of nearby inputs. Each check may depend on every input. -/
def H2 : Prop :=
  let near := fun a b : Fin 7 => a = b ∨ (cycleGraph 7).Adj a b
  ∀ (k : ℕ), 0 < k → ∀ F : (Fin (53*k) → Fin 7) → Fin (33*k) → Fin 7,
    let atPair (x y : Fin (53*k) → Fin 7) : Fin (53*k) ⊕ Fin (53*k) → ZMod 7 :=
      Sum.elim (fun i => ((x i).val : ZMod 7)) (fun i => ((y i).val : ZMod 7))
    let cubic (j : Fin (33*k)) : Prop :=
      ∃ P : MvPolynomial (Fin (53*k) ⊕ Fin (53*k)) (ZMod 7), P.totalDegree ≤ 3 ∧
        (∀ x, MvPolynomial.eval (atPair x x) P = 1) ∧
        ∀ x y, (∀ i, near (x i) (y i)) → ¬near (F x j) (F y j) →
          MvPolynomial.eval (atPair x y) P = 0
    (∀ x y, (∀ i, near (x i) (y i)) → (∀ j, near (F x j) (F y j)) → x = y) →
      k < 43 * (@Finset.filter (Fin (33*k)) (fun j => ¬cubic j)
        (fun j => Classical.propDecidable (¬cubic j)) univ).card

/-- The remaining collision problem for maps with more than k/43 checks
without cubic separators. The two inputs must be near in every data and check coordinate. -/
def H3 : Prop :=
  let near := fun a b : Fin 7 => a = b ∨ (cycleGraph 7).Adj a b
  ∀ (k : ℕ), 0 < k → ∀ F : (Fin (53*k) → Fin 7) → Fin (33*k) → Fin 7,
    let atPair (x y : Fin (53*k) → Fin 7) : Fin (53*k) ⊕ Fin (53*k) → ZMod 7 :=
      Sum.elim (fun i => ((x i).val : ZMod 7)) (fun i => ((y i).val : ZMod 7))
    let cubic (j : Fin (33*k)) : Prop :=
      ∃ P : MvPolynomial (Fin (53*k) ⊕ Fin (53*k)) (ZMod 7), P.totalDegree ≤ 3 ∧
        (∀ x, MvPolynomial.eval (atPair x x) P = 1) ∧
        ∀ x y, (∀ i, near (x i) (y i)) → ¬near (F x j) (F y j) →
          MvPolynomial.eval (atPair x y) P = 0
    k < 43 * (@Finset.filter (Fin (33*k)) (fun j => ¬cubic j)
        (fun j => Classical.propDecidable (¬cubic j)) univ).card →
      ∃ x y, x ≠ y ∧ (∀ i, near (x i) (y i)) ∧ (∀ j, near (F x j) (F y j))

theorem main : H1 → H2 → H3 → OMA.R_itp_shannon_capacity_c7_R2.H1 := by
  intro extract budget collide
  let b : ℝ := 331755/100000
  have bp : 0 < b := by norm_num [b]
  refine ⟨b, bp, below_theta, fun J => ⟨J, le_rfl, ?_⟩⟩
  intro C independent _
  let n := 7 * J.factorial
  have cap : C.card^86 ≤ 7^(53*n) := by
    by_contra! large
    obtain ⟨k, hk, F, code⟩ := extract n C independent large
    obtain ⟨x, y, ne, dataNear, checksNear⟩ := collide k hk F (budget k hk F code)
    exact ne (code x y dataNear checksNear)
  have hc : (C.card : ℝ)^86 ≤ (7 : ℝ)^(53*n) := by exact_mod_cast cap
  have base : (7 : ℝ)^53 ≤ b^86 := by norm_num [b]
  have bound : (C.card : ℝ)^86 ≤ (b^n)^86 := calc
    _ ≤ ((7 : ℝ)^53)^n := by simpa only [←pow_mul] using hc
    _ ≤ (b^86)^n := pow_le_pow_left₀ (by positivity) base n
    _ = _ := by rw [←pow_mul, ←pow_mul, Nat.mul_comm 86 n]
  exact le_of_not_gt fun h => (not_lt_of_ge bound) (pow_lt_pow_left₀ h
    (by positivity) (by decide : 86 ≠ 0))

end OMA.R_itp_shannon_capacity_c7_R2_H1_R2
