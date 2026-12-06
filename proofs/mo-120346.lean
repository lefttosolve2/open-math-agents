import OMAStatements.S_mo_120346

-- Problem: Moments of random matrices - when are they finite
-- Upstream: formal-conjectures statements/mo-120346.lean:0 (declaration OMA.S_mo_120346.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace OMA.Mo120346

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem memLp_mul_at_double {f g : Ω → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f (2 * p) P) (hg : MemLp g (2 * p) P) :
    MemLp (fun ω => f ω * g ω) p P := by
  have hHolder : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [← two_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  exact hg.mul' hf (hpqr := hHolder)

private theorem matrix_mul_entries {ι κ τ : Type*} [Fintype κ]
    {F : Ω → Matrix ι κ ℂ} {G : Ω → Matrix κ τ ℂ}
    (hF : ∀ i j (p : ℝ≥0∞), p ≠ ∞ → MemLp (fun ω => F ω i j) p P)
    (hG : ∀ i j (p : ℝ≥0∞), p ≠ ∞ → MemLp (fun ω => G ω i j) p P)
    (i : ι) (j : τ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω => (F ω * G ω) i j) p P := by
  have hp' : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
  simp only [Matrix.mul_apply]
  exact memLp_finsetSum Finset.univ fun k _ =>
    memLp_mul_at_double (hF i k _ hp') (hG k j _ hp')

end OMA.Mo120346

theorem OMA.solution : type_of% @OMA.S_mo_120346.main := by
  intro Ω _ P _ N K _ A _ μ Y hY _ _ n
  classical
  let Z : Ω → Matrix (Fin N) (Fin K) ℂ := fun ω => μ + Y ω
  have hZ (i : Fin N) (j : Fin K) (p : ℝ≥0∞) (hp : p ≠ ∞) :
      MemLp (fun ω => Z ω i j) p P := by
    change MemLp (fun ω => μ i j + Y ω i j) p P
    exact (memLp_const (μ i j)).add ((hY i j).memLp hp)
  have hZstar (i : Fin K) (j : Fin N) (p : ℝ≥0∞) (hp : p ≠ ∞) :
      MemLp (fun ω => (Z ω)ᴴ i j) p P := by
    change MemLp (fun ω => star (Z ω j i)) p P
    exact (hZ j i p hp).star
  have hGram (i j : Fin N) (p : ℝ≥0∞) (hp : p ≠ ∞) :
      MemLp (fun ω => (Z ω * (Z ω)ᴴ) i j) p P :=
    Mo120346.matrix_mul_entries hZ hZstar i j p hp
  let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω => A * (Z ω * (Z ω)ᴴ)
  have hM (i j : Fin N) (p : ℝ≥0∞) (hp : p ≠ ∞) :
      MemLp (fun ω => M ω i j) p P :=
    Mo120346.matrix_mul_entries (fun a b _ _ => memLp_const (A a b)) hGram i j p hp
  have hPow (m : ℕ) : ∀ (i j : Fin N) (p : ℝ≥0∞), p ≠ ∞ →
      MemLp (fun ω => (M ω ^ m) i j) p P := by
    induction m with
    | zero =>
        intro i j p _
        simp only [pow_zero]
        exact memLp_const _
    | succ m ih =>
        intro i j p hp
        simp only [pow_succ]
        exact Mo120346.matrix_mul_entries ih hM i j p hp
  intro i j
  exact memLp_one_iff_integrable.mp (hPow n i j 1 (by norm_num))
