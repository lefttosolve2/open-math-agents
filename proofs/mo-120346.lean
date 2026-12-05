import OMAStatements.S_mo_120346
import Mathlib

/-!
Call a function good when it lies in every L^p with p finite. Gaussian entries are good
(all moments of a Gaussian law are finite), constants are good, and good functions are
closed under addition, finite sums, conjugation and products (Hölder with exponents 2p, 2p, p).
Every entry of the matrix power is built from the entries of mu + Y by these operations
(induction on the exponent), so it is good, hence integrable. Independence is not needed.
-/

open MeasureTheory in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_120346.main := by
  intro Ω _ P _ N K _ A _ μ Y hY _ _ n i j
  have hmul : ∀ f g : Ω → ℂ, (∀ p : ENNReal, p ≠ ⊤ → MemLp f p P) →
      (∀ p : ENNReal, p ≠ ⊤ → MemLp g p P) →
      ∀ p : ENNReal, p ≠ ⊤ → MemLp (fun ω => f ω * g ω) p P := by
    intro f g hf hg p hp
    have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
      rw [← two_mul, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
    exact (hg (2 * p) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp)).mul'
      (hf (2 * p) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp))
  have hsum : ∀ (m : ℕ) (F : Fin m → Ω → ℂ), (∀ k, ∀ p : ENNReal, p ≠ ⊤ → MemLp (F k) p P) →
      ∀ p : ENNReal, p ≠ ⊤ → MemLp (fun ω => ∑ k, F k ω) p P := by
    intro m F hF p hp
    exact memLp_finsetSum Finset.univ (fun k _ => hF k p hp)
  have hZ : ∀ k l, ∀ p : ENNReal, p ≠ ⊤ → MemLp (fun ω => (μ + Y ω) k l) p P := by
    intro k l p hp
    exact (memLp_const (μ k l)).add ((hY k l).memLp hp)
  have hZs : ∀ k l, ∀ p : ENNReal, p ≠ ⊤ → MemLp (fun ω => star ((μ + Y ω) k l)) p P :=
    fun k l p hp => (hZ k l p hp).star
  have hB : ∀ k l, ∀ p : ENNReal, p ≠ ⊤ →
      MemLp (fun ω => ((μ + Y ω) * (μ + Y ω)ᴴ) k l) p P := by
    intro k l
    have := hsum K (fun m ω => (μ + Y ω) k m * star ((μ + Y ω) l m))
      (fun m => hmul _ _ (hZ k m) (hZs l m))
    exact this
  have hM : ∀ k l, ∀ p : ENNReal, p ≠ ⊤ →
      MemLp (fun ω => (A * ((μ + Y ω) * (μ + Y ω)ᴴ)) k l) p P := by
    intro k l
    have := hsum N (fun m ω => A k m * ((μ + Y ω) * (μ + Y ω)ᴴ) m l)
      (fun m => hmul _ _ (fun _ _ => memLp_const (A k m)) (hB m l))
    exact this
  have hP : ∀ n : ℕ, ∀ k l, ∀ p : ENNReal, p ≠ ⊤ →
      MemLp (fun ω => ((A * ((μ + Y ω) * (μ + Y ω)ᴴ)) ^ n) k l) p P := by
    intro n
    induction n with
    | zero =>
      intro k l p _
      simp only [pow_zero]
      exact memLp_const _
    | succ n ih =>
      intro k l
      simp only [pow_succ]
      have := hsum N (fun m ω => ((A * ((μ + Y ω) * (μ + Y ω)ᴴ)) ^ n) k m
        * (A * ((μ + Y ω) * (μ + Y ω)ᴴ)) m l) (fun m => hmul _ _ (ih k m) (hM m l))
      exact this
  exact memLp_one_iff_integrable.mp (hP n i j 1 ENNReal.one_ne_top)
