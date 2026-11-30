import OMAStatements.S_mo_120346

namespace MatrixMoments

open MeasureTheory ProbabilityTheory Matrix BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def AllMoments (f : Ω → ℂ) : Prop :=
  ∀ p : ENNReal, p ≠ ⊤ → MemLp f p P

lemma AllMoments.mul {f g : Ω → ℂ} (hf : AllMoments (P := P) f) (hg : AllMoments (P := P) g) :
    AllMoments (P := P) (fun ω => f ω * g ω) := by
  intro p hp
  have htwo : (2 : ENNReal) ≠ ⊤ := by norm_num
  have hprod : 2 * p ≠ ⊤ := ENNReal.mul_ne_top htwo hp
  let : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [← two_mul, ENNReal.mul_inv (by simp) (Or.inl htwo), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) htwo, one_mul]⟩
  exact (hg _ hprod).mul' (hf _ hprod)

lemma mul_entries {l m n : ℕ}
    {F : Ω → Matrix (Fin l) (Fin m) ℂ} {G : Ω → Matrix (Fin m) (Fin n) ℂ}
    (hF : ∀ i j, AllMoments (P := P) (fun ω => F ω i j))
    (hG : ∀ i j, AllMoments (P := P) (fun ω => G ω i j)) :
    ∀ i j, AllMoments (P := P) (fun ω => (F ω * G ω) i j) := by
  intro i j p hp
  simpa only [Matrix.mul_apply] using memLp_finsetSum
    (f := fun k ω => F ω i k * G ω k j) Finset.univ
    (fun k _ => ((hF i k).mul (hG k j)) p hp)

lemma star_entries {m n : ℕ} {F : Ω → Matrix (Fin m) (Fin n) ℂ}
    (hF : ∀ i j, AllMoments (P := P) (fun ω => F ω i j)) :
    ∀ i j, AllMoments (P := P) (fun ω => (F ω)ᴴ i j) := by
  intro i j p hp
  exact ((hF j i) p hp).star

lemma pow_entries [IsFiniteMeasure P] {n : ℕ} {F : Ω → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ i j, AllMoments (P := P) (fun ω => F ω i j)) (k : ℕ) :
    ∀ i j, AllMoments (P := P) (fun ω => (F ω ^ k) i j) := by
  induction k with
  | zero =>
    intro i j p hp
    simpa only [pow_zero] using (memLp_const (μ := P) (p := p)
      ((1 : Matrix (Fin n) (Fin n) ℂ) i j))
  | succ k ih =>
    simpa only [pow_succ] using mul_entries (F := fun ω => F ω ^ k) (G := F) ih hF

end MatrixMoments

open MatrixMoments MeasureTheory ProbabilityTheory Matrix

theorem OMA.solution : type_of% @OMA.S_mo_120346.main := by
  intro Ω _ P _ N K _ A _ μ Y hY _ _ n i j
  let Z : Ω → Matrix (Fin N) (Fin K) ℂ := fun ω => μ + Y ω
  have hz (i : Fin N) (j : Fin K) : AllMoments (P := P) (fun ω => Z ω i j) := by
    intro p hp
    exact (memLp_const (μ i j)).add ((hY i j).memLp hp)
  have ha (i j : Fin N) : AllMoments (P := P) (fun _ : Ω => A i j) :=
    fun _ _ => memLp_const _
  have hZstar := mul_entries (F := Z) (G := fun ω => (Z ω)ᴴ) hz (star_entries hz)
  have hf := mul_entries (F := fun _ => A) ha hZstar
  exact memLp_one_iff_integrable.mp (pow_entries hf n i j 1 (by norm_num))
