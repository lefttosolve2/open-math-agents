import OMAStatements.S_mo_215178
import Mathlib

open OMA.S_mo_215178

/-- The points `1 / 2 ^ k` of the interval. -/
noncomputable def OMA.p215178 (k : ℕ) : Simplex :=
  ⟨(1 / 2 : ℝ) ^ k, ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro hT1
  haveI := hT1
  have hp : ∀ k, (Quot.mk RelationOnSimplex (OMA.p215178 k) : Coequalizer)
      = Quot.mk RelationOnSimplex (OMA.p215178 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      symm
      apply Quot.sound
      show half (OMA.p215178 k) = OMA.p215178 (k + 1)
      apply Subtype.ext
      show (1 / 2 : ℝ) ^ k / 2 = (1 / 2 : ℝ) ^ (k + 1)
      rw [pow_succ]
      ring
  have hclosed : IsClosed ((Quot.mk RelationOnSimplex) ⁻¹'
      ({(Quot.mk RelationOnSimplex (OMA.p215178 0) : Coequalizer)} : Set Coequalizer)) :=
    isClosed_singleton.preimage continuous_quot_mk
  have hlim : Filter.Tendsto OMA.p215178 Filter.atTop
      (nhds (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Simplex)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmem := hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hp)
  have hmem' : (Quot.mk RelationOnSimplex (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Simplex) : Coequalizer)
      = Quot.mk RelationOnSimplex (OMA.p215178 0) := hmem
  have hinv := congrArg (Quot.lift (fun x : Simplex => x.1 = 0) (by
    intro a b hab
    have hb : b.1 = a.1 / 2 := by
      have h1 : half a = b := hab
      rw [← h1]
      rfl
    apply propext
    rw [hb]
    constructor
    · intro h
      rw [h]
      norm_num
    · intro h
      linarith)) hmem'
  have h1 : ((0 : ℝ) = 0) = ((1 / 2 : ℝ) ^ 0 = 0) := hinv
  simp at h1
