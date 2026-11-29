import OMAStatements.S_oeis_a397443
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The parameter in Rocchelli's asymptotic equivalence -/
namespace Conjectures.TruncatedPrimeCount
open Finset Filter Asymptotics
open scoped Topology
noncomputable section

export OMA.S_oeis_a397443 (expansion count source)

theorem leading (A : ℝ) : expansion A ~[atTop] (fun n : ℕ => (n:ℝ)*Real.log n) := by
  let L (n : ℕ) := Real.log (n:ℝ)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n => Real.log (L n)/L n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have ht : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hl
  have lim := (((tendsto_const_nhds (x:=(1:ℝ))).add hs).sub ht).add ((hs.sub (ht.const_mul A)).mul ht)
  apply isEquivalent_of_tendsto_one
  apply Tendsto.congr' _ (by simpa using lim)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have ln := (Real.log_pos hn').ne'
  have nn : (n:ℝ)≠0 := by positivity
  dsimp [expansion,L]
  field_simp
  <;> ring

theorem impossible (a : ℕ → ℝ) : ¬ (∀ A : ℝ, (expansion A ~[atTop] a) ↔ A=2) := by
  intro h
  have h2 := (h 2).2 rfl
  have h0 := ((leading 0).trans (leading 2).symm).trans h2
  exact (by norm_num : (0:ℝ)≠2) ((h 0).1 h0)

theorem main : (∀ c : ℝ, ¬ (∀ A : ℝ, (expansion A ~[atTop] source c) ↔ A=2)) ∧
    (∀ a : ℕ → ℝ, ¬ (∀ A : ℝ, (expansion A ~[atTop] a) ↔ A=2)) ∧
    (∀ A B : ℝ, expansion A ~[atTop] expansion B) ∧
    (∀ A B : ℝ, ∀ n : ℕ, 2≤n → (expansion A n-expansion B n)/((n:ℝ)/Real.log n)=B-A) := by
  refine ⟨fun c => impossible _,impossible,fun A B => (leading A).trans (leading B).symm,?_⟩
  intro A B n hn
  have hp : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hl := (Real.log_pos hp).ne'
  have hn' : (n:ℝ)≠0 := by positivity
  unfold expansion
  field_simp
  ring

end
end Conjectures.TruncatedPrimeCount

theorem OMA.solution : type_of% @OMA.S_oeis_a397443.main := Conjectures.TruncatedPrimeCount.main
