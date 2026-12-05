import OMAStatements.S_mo_204080

-- Proof against a statement another account has sent (pull request 151185); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204080.main)`.

open OMA.S_mo_204080 in
theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  let f : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  let L : E →L[ℝ] E := (-(1/2 : ℝ)) • ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  let B : E →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hf : ∀ x : E, f x = (x.1, -x.2) := fun x => rfl
  have hL : ∀ a : E, L a = (0, -(1/2) * a.1) := by
    intro a; simp [L]
  have hB : ∀ a b : E, B a b = (a.2 * b.2, a.1 * b.1) := by
    intro a b; simp [B]
  refine ⟨f, fun _ => ((1:ℝ), (0:ℝ)), fun _ => L, fun _ => B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hf, hf]; simp
  · exact map_zero f
  · exact f.contDiff
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · intro x; simp only [pullVector, hf]; simp
  · intro x a b; rw [hB, hB]; ext <;> simp [mul_comm]
  · intro x a
    simp only [pullOne, hf, hL, hB]
    ext <;> simp <;> ring
  · intro x
    refine ⟨((1:ℝ), (0:ℝ)), ?_⟩
    simp only [pullOne, hf, hL]
    intro h
    have := congrArg Prod.snd h
    norm_num at this
  · rintro ⟨Q, hQ⟩
    have h := hQ 0 ((0:ℝ), (1:ℝ)) ((0:ℝ), (1:ℝ))
    simp only [pullTwo, map_zero] at h
    have e : f ((0:ℝ), (1:ℝ)) = -((0:ℝ), (1:ℝ)) := by rw [hf]; ext <;> simp
    rw [e] at h
    simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg] at h
    rw [hB] at h
    have h1 := congrArg Prod.fst h
    rw [hf] at h1
    simp at h1
