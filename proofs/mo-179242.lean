import OMAStatements.S_mo_179242
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter OMA.S_mo_179242
open scoped Topology

private theorem primePowerBounds {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    0 < (p : ℝ) ^ (-s) ∧ (p : ℝ) ^ (-s) ≤ 1 / 2 := by
  have hp : (2 : ℝ) ≤ (p.val : ℝ) := by
    exact_mod_cast p.prop.two_le
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  calc
    (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).2 hp
    _ = 1 / 2 := (one_div _).symm

private theorem weightPositive {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    0 < primeWeight s p := by
  have h := primePowerBounds hs p
  unfold primeWeight
  exact neg_pos.mpr (Real.log_neg (by linarith [h.2]) (by linarith [h.1]))

private theorem weightUpper {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    primeWeight s p ≤ 2 * (p : ℝ) ^ (-s) := by
  let x := (p : ℝ) ^ (-s)
  have hx : 0 < x ∧ x ≤ 1 / 2 := primePowerBounds hs p
  have hpos : 0 < 1 - x := by linarith [hx.2]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hx.1.le (show 0 ≤ 1 - 2 * x by linarith [hx.2])]
  change -Real.log (1 - x) ≤ 2 * x
  linarith

private theorem contributionBounds {s : ℝ} (hs : 1 < s)
    (A B : Set Nat.Primes) (p : Nat.Primes) :
    0 ≤ contribution s A B p ∧ contribution s A B p ≤ primeWeight s p := by
  classical
  by_cases hp : p ∈ A ↔ p ∈ B <;>
    simp [contribution, hp, (weightPositive hs p).le]

private theorem sumWeightZeta {s : ℝ} (hs : 1 < s) :
    ∑' p : Nat.Primes, primeWeight s p = Real.log (riemannZeta (s : ℂ)).re := by
  have hcast (p : Nat.Primes) :
      (primeWeight s p : ℂ) = -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) := by
    have hpos : 0 ≤ 1 - (p : ℝ) ^ (-s) := by linarith [(primePowerBounds hs p).2]
    unfold primeWeight
    rw [Complex.ofReal_neg, Complex.ofReal_log hpos,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_neg, Complex.ofReal_natCast]
  have h := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) (by simpa using hs)
  simp_rw [← hcast] at h
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp] at h
  have hreal := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Real.log_exp] using congrArg Real.log hreal

theorem OMA.solution : type_of% @OMA.S_mo_179242.main := by
  classical
  intro s hs
  have hw : Summable (primeWeight s) :=
    ((Nat.Primes.summable_rpow.mpr (by linarith : -s < -1)).mul_left 2).of_nonneg_of_le
      (fun p => (weightPositive hs p).le) (weightUpper hs)
  have hsum (A B : Set Nat.Primes) : Summable (contribution s A B) :=
    hw.of_nonneg_of_le (fun p => (contributionBounds hs A B p).1)
      (fun p => (contributionBounds hs A B p).2)
  have hdist (A B : Set Nat.Primes) : 0 ≤ weightedDist s A B :=
    tsum_nonneg fun p => (contributionBounds hs A B p).1
  refine ⟨hw, hdist, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    constructor
    · intro h
      ext p
      by_contra hp
      have hle := (hsum A B).le_tsum p (fun q _ => (contributionBounds hs A B q).1)
      change contribution s A B p ≤ weightedDist s A B at hle
      have hpos : 0 < contribution s A B p := by
        simpa [contribution, hp] using weightPositive hs p
      linarith
    · rintro rfl
      simp [weightedDist, contribution]
  · intro A B
    unfold weightedDist
    congr 1
    funext p
    by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;> simp [contribution, hA, hB]
  · intro A B C
    unfold weightedDist
    rw [← (hsum A B).tsum_add (hsum B C)]
    apply (hsum A C).tsum_le_tsum _ ((hsum A B).add (hsum B C))
    intro p
    have hwpos := (weightPositive hs p).le
    by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;> by_cases hC : p ∈ C <;>
      simp [contribution, hA, hB, hC] <;> linarith
  · intro A B hdis hcover
    have hd (p : Nat.Primes) : ¬ (p ∈ A ↔ p ∈ B) := by
      have hp : p ∈ A ∪ B := by rw [hcover]; trivial
      intro he
      rcases hp with hp | hp
      · exact Set.disjoint_left.mp hdis hp (he.mp hp)
      · exact Set.disjoint_left.mp hdis (he.mpr hp) hp
    simpa [weightedDist, contribution, hd] using sumWeightZeta hs
  · intro two p hp
    let A : Set Nat.Primes := {two}
    change Tendsto (fun n => weightedDist s (insert (p n) A) A) atTop (𝓝 0)
    have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < s)).comp hp
    have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have ht' : Tendsto (fun n => 2 * (p n : ℝ) ^ (-s)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hc.mul ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    · intro n
      exact hdist _ _
    · intro n
      have he : weightedDist s (insert (p n) A) A =
          contribution s (insert (p n) A) A (p n) := by
        unfold weightedDist
        exact tsum_eq_single (p n) fun q hq => by
          simp [contribution, Set.mem_insert_iff, hq]
      calc
        weightedDist s (insert (p n) A) A = contribution s (insert (p n) A) A (p n) := he
        _ ≤ primeWeight s (p n) := (contributionBounds hs _ _ _).2
        _ ≤ 2 * (p n : ℝ) ^ (-s) := weightUpper hs _
