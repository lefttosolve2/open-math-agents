import OMAStatements.S_mo_376909
import Mathlib

/-!
# Proof of MathOverflow 376909 (Underdispersed full-support discrete distribution)

Proves `OMA.S_mo_376909.main` by taking a convex mixture `p = (1/10) * q + (9/10) * δ₁`,
where `q n = 9 * (1/10)^(n+1)` is a positive shifted geometric distribution on `ℕ`.
Bounding `n^2 ≤ 5^n` gives `n * q n ≤ n^2 * q n ≤ (1/2)^n`, yielding finite first
and second moments with `μ ≥ 9/10`, `m₂ ≤ 11/10`, and hence `m₂ - μ^2 < μ`.
-/

namespace OMA.P_mo_376909

private noncomputable def q (n : ℕ) : ℝ := 9 * (1 / 10 : ℝ) ^ (n + 1)

private noncomputable def p (n : ℕ) : ℝ :=
  (1 / 10 : ℝ) * q n + (9 / 10 : ℝ) * (if n = 1 then 1 else 0)

private lemma nat_sq_le_five_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ (5 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | m
    · norm_num
    · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hstep : ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 5 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc
        ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 5 * ((m + 1 : ℕ) : ℝ) ^ 2 := hstep
        _ ≤ 5 * (5 : ℝ) ^ (m + 1) := by linarith
        _ = (5 : ℝ) ^ (m + 1 + 1) := by ring

private lemma main_proof :
    ∃ (p' : ℕ → ℝ) (μ m₂ : ℝ),
      (∀ n, 0 < p' n) ∧ HasSum p' 1 ∧
      HasSum (fun n : ℕ => (n : ℝ) * p' n) μ ∧
      HasSum (fun n : ℕ => (n : ℝ) ^ 2 * p' n) m₂ ∧ m₂ - μ ^ 2 < μ := by
  have hgeom10 : HasSum (fun n : ℕ => (1 / 10 : ℝ) ^ n) (1 - 1 / 10 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hq : HasSum q 1 := by
    have hq_eq : q = fun n : ℕ => (9 / 10 : ℝ) * (1 / 10 : ℝ) ^ n := by
      ext n
      dsimp [q]
      ring
    have hsum := hgeom10.mul_left (9 / 10 : ℝ)
    have h1 : (9 / 10 : ℝ) * (1 - 1 / 10 : ℝ)⁻¹ = 1 := by norm_num
    rw [h1] at hsum
    rw [hq_eq]
    exact hsum
  have hgeom2 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) (1 - 1 / 2 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hn2q : ∀ n : ℕ, (n : ℝ) ^ 2 * q n ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hn2 := nat_sq_le_five_pow n
    have h9 : (n : ℝ) ^ 2 * q n ≤ (5 : ℝ) ^ n * (9 * (1 / 10 : ℝ) ^ (n + 1)) := by
      dsimp [q]
      gcongr
    have hpow : (5 : ℝ) ^ n * (9 * (1 / 10 : ℝ) ^ (n + 1)) =
        (9 / 10 : ℝ) * ((5 : ℝ) * (1 / 10 : ℝ)) ^ n := by
      rw [pow_succ', mul_pow]
      ring
    have hhalf : (9 / 10 : ℝ) * ((5 : ℝ) * (1 / 10 : ℝ)) ^ n ≤ (1 / 2 : ℝ) ^ n := by
      have h510 : (5 : ℝ) * (1 / 10 : ℝ) = 1 / 2 := by norm_num
      rw [h510]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    exact h9.trans (hpow ▸ hhalf)
  have hn1q : ∀ n : ℕ, (n : ℝ) * q n ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | m
      · norm_num
      · push_cast; nlinarith
    have hmul : (n : ℝ) * q n ≤ (n : ℝ) ^ 2 * q n := by
      dsimp [q]
      gcongr
    exact hmul.trans (hn2q n)
  have hsum1 : Summable (fun n : ℕ => (n : ℝ) * q n) :=
    Summable.of_nonneg_of_le (fun _ => by dsimp [q]; positivity) hn1q hgeom2.summable
  have hsum2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * q n) :=
    Summable.of_nonneg_of_le (fun _ => by dsimp [q]; positivity) hn2q hgeom2.summable
  let μq := ∑' n : ℕ, (n : ℝ) * q n
  let m₂q := ∑' n : ℕ, (n : ℝ) ^ 2 * q n
  have hμq_nonneg : 0 ≤ μq := tsum_nonneg fun _ => by dsimp [q]; positivity
  have hm₂q_le : m₂q ≤ 2 := by
    have hle := hsum2.tsum_le_tsum hn2q hgeom2.summable
    have h2 : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
      rw [hgeom2.tsum_eq]
      norm_num
    linarith
  let δ : ℕ → ℝ := fun n => if n = 1 then 1 else 0
  have hδ : HasSum δ 1 := hasSum_ite_eq 1 (1 : ℝ)
  have hp_pos : ∀ n, 0 < p n := by
    intro n
    dsimp [p, q]
    have h1 : (0 : ℝ) < (1 / 10 : ℝ) * (9 * (1 / 10 : ℝ) ^ (n + 1)) := by positivity
    have h2 : (0 : ℝ) ≤ (9 / 10 : ℝ) * (if n = 1 then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    linarith
  have hp_sum : HasSum p 1 := by
    have hp_eq : p = fun n : ℕ => (1 / 10 : ℝ) * q n + (9 / 10 : ℝ) * δ n := rfl
    have hsum := (hq.mul_left (1 / 10 : ℝ)).add (hδ.mul_left (9 / 10 : ℝ))
    have hval : (1 / 10 : ℝ) * 1 + (9 / 10 : ℝ) * 1 = 1 := by norm_num
    rw [hval] at hsum
    rw [hp_eq]
    exact hsum
  have hmoment : ∀ (k : ℕ) (S : ℝ),
      HasSum (fun n : ℕ => (n : ℝ) ^ k * q n) S →
      HasSum (fun n : ℕ => (n : ℝ) ^ k * p n) ((1 / 10 : ℝ) * S + 9 / 10) := by
    intro k S hS
    have h1 : HasSum (fun n : ℕ => (1 / 10 : ℝ) * ((n : ℝ) ^ k * q n)) ((1 / 10 : ℝ) * S) :=
      hS.mul_left (1 / 10 : ℝ)
    have h2 : HasSum (fun n : ℕ => (9 / 10 : ℝ) * δ n) (9 / 10 : ℝ) := by
      simpa using hδ.mul_left (9 / 10 : ℝ)
    have hfn : (fun n : ℕ => (n : ℝ) ^ k * p n) =
        fun n : ℕ => (1 / 10 : ℝ) * ((n : ℝ) ^ k * q n) + (9 / 10 : ℝ) * δ n := by
      ext n
      dsimp [p, δ]
      split_ifs with h
      · subst h; ring
      · ring
    rw [hfn]
    exact h1.add h2
  have hμ : HasSum (fun n : ℕ => (n : ℝ) * p n) ((1 / 10 : ℝ) * μq + 9 / 10) := by
    simpa using hmoment 1 μq (by simpa using hsum1.hasSum)
  have hm₂ : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * p n) ((1 / 10 : ℝ) * m₂q + 9 / 10) :=
    hmoment 2 m₂q hsum2.hasSum
  refine ⟨p, (1 / 10 : ℝ) * μq + 9 / 10, (1 / 10 : ℝ) * m₂q + 9 / 10,
    hp_pos, hp_sum, hμ, hm₂, ?_⟩
  nlinarith

end OMA.P_mo_376909

/-- Affirmative proof of `OMA.S_mo_376909.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_376909.main := OMA.P_mo_376909.main_proof
