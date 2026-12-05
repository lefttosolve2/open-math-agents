import OMAStatements.S_mo_187525
import Mathlib

namespace Mo187525

lemma const_has_part (b : Bool) :
    OMA.S_mo_187525.HasMonochromaticPartition (Matrix.of fun (_ _ : Fin 1) => b) 1 := by
  refine ⟨fun _ => {0}, fun _ => {0}, fun _ => b, ?_, ?_, ?_⟩
  · intro _
    exact ⟨Finset.singleton_nonempty 0, Finset.singleton_nonempty 0⟩
  · intro i j
    refine ⟨0, ⟨?_, ?_⟩, fun r _ => Subsingleton.elim r 0⟩
    · simp [Subsingleton.elim i 0]
    · simp [Subsingleton.elim j 0]
  · intro _ _ _ _ _
    rfl

theorem main_proof :
    ¬ ∀ T : ℕ, 0 < T → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ m : ℕ, 0 < m → OMA.S_mo_187525.HasUniversalHost T m c d := by
  intro h
  obtain ⟨c, d, _, _, hm⟩ := h 1 (by norm_num)
  obtain ⟨A, k, hk, hpart, huniv⟩ := hm 1 (by norm_num)
  have hk1 : k = 1 := by
    have hk' : (k : ℝ) = (1 : ℕ) := by
      simpa [Real.one_rpow] using hk
    exact_mod_cast hk'
  subst hk1
  rcases hpart with ⟨rows, cols, color, _, huniq, hcol⟩
  have hAconst : ∀ i j, A i j = color 0 := by
    intro i j
    obtain ⟨r, ⟨hir, hjr⟩, _⟩ := huniq i j
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    exact hcol 0 i j hir hjr
  obtain ⟨r0, c0, _, _, h0⟩ := huniv (Matrix.of fun _ _ => false) (const_has_part false)
  obtain ⟨r1, c1, _, _, h1⟩ := huniv (Matrix.of fun _ _ => true) (const_has_part true)
  have e0 : color 0 = false := (hAconst (r0 0) (c0 0)).symm.trans (h0 0 0)
  have e1 : color 0 = true := (hAconst (r1 0) (c1 0)).symm.trans (h1 0 0)
  exact Bool.false_ne_true (e0.symm.trans e1)

end Mo187525

theorem OMA.solution : type_of% @OMA.S_mo_187525.main :=
  Mo187525.main_proof
