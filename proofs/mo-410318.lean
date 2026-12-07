import OMAStatements.S_mo_410318

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_410318_Proof

private noncomputable def Q_fn : Bool → ℕ → ℝ≥0
  | false, i => ((2 * i + 1 : ℕ) : ℝ≥0)
  | true, i => ((2 * i + 2 : ℕ) : ℝ≥0)

private lemma Q_fn_pos (a : Bool) (i : ℕ) : 0 < Q_fn a i := by
  cases a <;> simp [Q_fn]

private lemma Q_fn_strictMono (a : Bool) : StrictMono (Q_fn a) := by
  intro i j hij
  cases a
  · simp only [Q_fn]
    exact_mod_cast (by omega : 2 * i + 1 < 2 * j + 1)
  · simp only [Q_fn]
    exact_mod_cast (by omega : 2 * i + 2 < 2 * j + 2)

private lemma Q_fn_ne (i : ℕ) : Q_fn false i ≠ Q_fn true i := by
  simp only [Q_fn]
  intro h
  have hnat : 2 * i + 1 = 2 * i + 2 := by exact_mod_cast h
  omega

private theorem main_proof :
    ∃ (P : Bool → Measure (Bool × ℕ → ℝ))
      (d : Bool → (Bool × ℕ → ℝ) → ℕ → ℝ)
      (Q : Bool → ℕ → ℝ≥0),
      (∀ a, IsProbabilityMeasure (P a)) ∧
      (∀ a i, Measurable (fun x => d a x i)) ∧
      (∀ a i, 0 < Q a i) ∧ (∀ a, StrictMono (Q a)) ∧
      (∀ i, Q false i ≠ Q true i) ∧
      (∀ a i, Measure.map (fun x => d a x i) (P a) = gaussianReal 0 (Q a i)) ∧
      P false = P true ∧
      ∀ T : (Bool × ℕ → ℝ) → Bool, Measurable T →
        ∃ a, (1 / 2 : ℝ≥0∞) ≤ P a {x | T x ≠ a} := by
  let P₀ : Measure (Bool × ℕ → ℝ) :=
    Measure.infinitePi (fun p : Bool × ℕ => gaussianReal 0 (Q_fn p.1 p.2))
  have hP₀ : IsProbabilityMeasure P₀ := inferInstance
  refine ⟨fun _ => P₀, fun a x i => x (a, i), Q_fn,
    fun _ => hP₀,
    fun a i => measurable_pi_apply (a, i),
    Q_fn_pos, Q_fn_strictMono, Q_fn_ne,
    ?_, rfl, ?_⟩
  · intro a i
    exact (measurePreserving_eval_infinitePi
      (μ := fun p : Bool × ℕ => gaussianReal 0 (Q_fn p.1 p.2)) (a, i)).map_eq
  · intro T _
    by_contra hlt
    push Not at hlt
    have hf : P₀ {x | T x ≠ false} < (1 / 2 : ℝ≥0∞) := hlt false
    have ht : P₀ {x | T x ≠ true} < (1 / 2 : ℝ≥0∞) := hlt true
    have huniv : Set.univ ⊆ {x | T x ≠ false} ∪ {x | T x ≠ true} := by
      intro x _
      cases hx : T x
      · exact Or.inr (by simp [hx])
      · exact Or.inl (by simp [hx])
    have h1 : (1 : ℝ≥0∞) ≤ P₀ {x | T x ≠ false} + P₀ {x | T x ≠ true} := by
      calc (1 : ℝ≥0∞) = P₀ Set.univ := measure_univ.symm
        _ ≤ P₀ ({x | T x ≠ false} ∪ {x | T x ≠ true}) := measure_mono huniv
        _ ≤ P₀ {x | T x ≠ false} + P₀ {x | T x ≠ true} := measure_union_le _ _
    have hsum_lt : P₀ {x | T x ≠ false} + P₀ {x | T x ≠ true} < (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) :=
      ENNReal.add_lt_add hf ht
    have hhalf : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := ENNReal.add_halves 1
    rw [hhalf] at hsum_lt
    exact (not_lt_of_ge h1) hsum_lt

end OMA.S_mo_410318_Proof

theorem OMA.solution : type_of% @OMA.S_mo_410318.main :=
  OMA.S_mo_410318_Proof.main_proof
