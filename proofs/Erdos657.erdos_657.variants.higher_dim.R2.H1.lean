import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R2
import Mathlib

-- Step Erdos657.erdos_657.variants.higher_dim.R2.H1: hypothesis H1 of reduction
-- Erdos657.erdos_657.variants.higher_dim.R2
--
-- Proof (diagonal construction).  Fix k ≥ 1.  The core supplies, for each M, a threshold N(M)
-- such that every isosceles-free n-point set with n ≥ N(M) has at least M n distinct distances.
-- Let Ñ(M) = max{N(M') : M' ≤ M} (monotone, Ñ(M) ≥ N(M)) and set
--   f(n) = the largest M ≤ n with Ñ(M) ≤ n   (0 if there is none).
-- Then f(n) → ∞: for a given M, every n ≥ max(Ñ(M), M) has Ñ(M) ≤ n, so M ≤ f(n).
-- And f(n)·n ≤ D(A): if f(n) ≠ 0 then Ñ(f(n)) ≤ n by maximality, hence n ≥ N(f(n)) and the core
-- with M = f(n) gives f(n)·n ≤ D(A); if f(n) = 0 the bound is trivial.

open OMA.R_Erdos657_erdos_657_variants_higher_dim_R2
open Filter
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos657_erdos_657_variants_higher_dim_R2.H1 := by
  intro h k hk
  classical
  -- thresholds given by the integer core
  let Nf : ℕ → ℕ := fun M => Classical.choose (h k hk M)
  have hNf : ∀ M : ℕ, ∀ n : ℕ, Nf M ≤ n → ∀ A : Finset (ℝ^k), A.card = n →
      (A : Set (ℝ^k)).IsIsoscelesFree → M * n ≤ distinctDistances A :=
    fun M => Classical.choose_spec (h k hk M)
  -- monotone envelope of the thresholds
  let Ñ : ℕ → ℕ := fun M => (Finset.range (M + 1)).sup Nf
  have hNÑ : ∀ M : ℕ, Nf M ≤ Ñ M := fun M =>
    Finset.le_sup (f := Nf) (Finset.mem_range.mpr (Nat.lt_succ_self M))
  -- the diagonal growth function
  let f : ℕ → ℝ := fun n => (Nat.findGreatest (fun M => Ñ M ≤ n) n : ℝ)
  refine ⟨f, ?_, ?_⟩
  · -- f tends to infinity
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt M
    refine ⟨max (Ñ M₀) M₀, fun n hn => ?_⟩
    have h1 : Ñ M₀ ≤ n := le_trans (le_max_left _ _) hn
    have h2 : M₀ ≤ n := le_trans (le_max_right _ _) hn
    have h3 : M₀ ≤ Nat.findGreatest (fun m => Ñ m ≤ n) n := Nat.le_findGreatest h2 h1
    have h4 : (M₀ : ℝ) ≤ (Nat.findGreatest (fun m => Ñ m ≤ n) n : ℝ) := by exact_mod_cast h3
    linarith
  · -- the uniform lower bound
    intro n A hcard hiso
    have hspec := (Nat.findGreatest_eq_iff (P := fun M => Ñ M ≤ n) (k := n)
      (m := Nat.findGreatest (fun M => Ñ M ≤ n) n)).mp rfl
    rcases Nat.eq_zero_or_pos (Nat.findGreatest (fun M => Ñ M ≤ n) n) with h0 | hpos
    · calc f n * (n : ℝ) = 0 := by simp [f, h0]
        _ ≤ (distinctDistances A : ℝ) := Nat.cast_nonneg _
    · have hP : Ñ (Nat.findGreatest (fun M => Ñ M ≤ n) n) ≤ n := hspec.2.1 (by omega)
      have hNle : Nf (Nat.findGreatest (fun M => Ñ M ≤ n) n) ≤ n := le_trans (hNÑ _) hP
      have hcore := hNf _ n hNle A hcard hiso
      calc f n * (n : ℝ) = ((Nat.findGreatest (fun M => Ñ M ≤ n) n : ℕ) : ℝ) * (n : ℝ) := rfl
        _ ≤ (distinctDistances A : ℝ) := by exact_mod_cast hcore
