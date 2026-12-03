import OMAStatements.S_arxiv_2308_16306
import Mathlib

/-!
Symmetry is inherited. The new diagonal entry is `B p p + B p m + B m p + B m m = B p p`, because
`B m m = B p p`, `B m p = B p m` and `B p p = -2 * B p m`. For the off-diagonal entries involving
the new vertex, add the two integers given by the hypothesis for `p` and for `m`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16306.main := by
  intro ι _ B p m hB hpp hmm
  obtain ⟨hsym, hdiag, hoff⟩ := hB
  have hd : B p p + B p m + B m p + B m m = B p p := by linarith [hsym m p]
  unfold OMA.S_arxiv_2308_16306.IsCartan
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · show B p j.1 + B m j.1 = B j.1 p + B j.1 m
      rw [hsym p j.1, hsym m j.1]
    · show B i.1 p + B i.1 m = B p i.1 + B m i.1
      rw [hsym i.1 p, hsym i.1 m]
    · exact hsym i.1 j.1
  · intro i
    rcases i with _ | i
    · obtain ⟨k, hk, hk2⟩ := hdiag p
      refine ⟨k, hk, ?_⟩
      show B p p + B p m + B m p + B m m = 2 * (k : ℤ)
      rw [hd]
      exact hk2
    · exact hdiag i.1
  · intro i j hij
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · obtain ⟨n₁, h₁⟩ := hoff p j.1 (Ne.symm j.2.1)
      obtain ⟨n₂, h₂⟩ := hoff m j.1 (Ne.symm j.2.2)
      rw [hmm] at h₂
      refine ⟨n₁ + n₂, ?_⟩
      show 2 * (B p j.1 + B m j.1)
        = -((n₁ + n₂ : ℕ) : ℤ) * (B p p + B p m + B m p + B m m)
      rw [hd]
      push_cast
      linear_combination h₁ + h₂
    · obtain ⟨n₁, h₁⟩ := hoff i.1 p i.2.1
      obtain ⟨n₂, h₂⟩ := hoff i.1 m i.2.2
      refine ⟨n₁ + n₂, ?_⟩
      show 2 * (B i.1 p + B i.1 m) = -((n₁ + n₂ : ℕ) : ℤ) * B i.1 i.1
      push_cast
      linear_combination h₁ + h₂
    · exact hoff i.1 j.1 (fun h => hij (congrArg some (Subtype.ext h)))
