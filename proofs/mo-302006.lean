import OMAStatements.S_mo_302006

open OMA.S_mo_302006
open scoped BigOperators

namespace OMA.P_mo_302006

variable {H I P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem halve_zero {A : Module.End ℂ H} (h : A + A = 0) : A = 0 := by
  have h₂ : (2 : ℂ) • A = 0 := by simpa only [two_smul] using h
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

theorem trace_test [Fintype I] (X : Matrix I I (Module.End ℂ H)) :
    Matrix.trace (X * X) = 0 ↔
      ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = 0 := by
  have htrace : Matrix.trace (X * X) = ∑ i, ∑ j, X i j * X j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [htrace]
  simp_rw [Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ j, X j i * X i j) = ∑ i, ∑ j, X i j * X j i :=
    Finset.sum_comm
  rw [hswap]
  exact ⟨fun h => by rw [h, add_zero], halve_zero⟩

theorem polarize (S : Submodule ℂ (Module.End ℂ H))
    (h : ∀ A ∈ S, A * A = 0) (A : Module.End ℂ H) (hA : A ∈ S)
    (B : Module.End ℂ H) (hB : B ∈ S) : A * B + B * A = 0 := by
  have hab := h (A + B) (S.add_mem hA hB)
  simpa [add_mul, mul_add, h A hA, h B hB, add_comm] using hab

theorem anticommute_limit (B X : Module.End ℂ H) (f : P → Module.End ℂ H)
    (hB : Compatible P B) (hf : ∀ v, HasSum (fun p => f p v) (X v))
    (h : ∀ p, B * f p + f p * B = 0) : B * X + X * B = 0 := by
  ext v
  have heq (p : P) : B (f p v) = -(f p (B v)) := by
    apply (add_eq_zero_iff_eq_neg).mp
    simpa only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (h p) v
  have hs : HasSum (fun p => B (f p v)) (-(X (B v))) := by
    simp only [heq]
    exact (hf (B v)).neg
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply]
  rw [hB (fun p => f p v) (X v) (-(X (B v))) (hf v) hs, neg_add_cancel]

end OMA.P_mo_302006

open OMA.P_mo_302006

theorem OMA.solution : type_of% @OMA.S_mo_302006.main := by
  classical
  intro H I P _ _ _ _
  refine ⟨?_, trace_test, ?_, ?_, ?_⟩
  · intro B h f x y hx hy
    rcases h with hc | hf
    · exact (hx.map B.toAddMonoidHom hc).unique hy
    · letI : Finite P := hf
      letI := Fintype.ofFinite P
      rw [hx.unique (hasSum_fintype f),
        hy.unique (hasSum_fintype (fun p => B (f p))), map_sum]
  · intro S
    constructor
    · exact ⟨fun h A hA => halve_zero (h A hA A hA), polarize S⟩
    · constructor
      · intro h X hX
        apply (trace_test X).2
        simp only [polarize S h _ (hX _ _) _ (hX _ _), Finset.sum_const_zero]
      · intro h A hA
        let i : I := Classical.choice ‹Nonempty I›
        have hm (j k : I) : Matrix.single i i A j k ∈ S := by
          rw [Matrix.single_apply]
          split <;> simp [hA]
        simpa using h (Matrix.single i i A) hm
  · intro a ha
    constructor
    · intro A hA B hB
      refine Submodule.span_induction₂
        (p := fun A B _ _ => A * B + B * A = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hB
      · rintro _ _ ⟨⟨p, i, j⟩, rfl⟩ ⟨⟨q, k, l⟩, rfl⟩
        exact ha p i j q k l
      · intros
        simp
      · intros
        simp
      · intro A B C _ _ _ h₁ h₂
        rw [add_mul, mul_add, add_add_add_comm, h₁, h₂, add_zero]
      · intro A B C _ _ _ h₁ h₂
        rw [add_mul, mul_add, add_add_add_comm, h₁, h₂, add_zero]
      · intro r A B _ _ h
        rw [smul_mul_assoc, mul_smul_comm, ← smul_add, h, smul_zero]
      · intro r A B _ _ h
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, h, smul_zero]
    · intro X haC hXC hsum
      have hgen (p : P) (i j k l : I) :
          a p i j * X k l + X k l * a p i j = 0 :=
        anticommute_limit _ _ _ (haC p i j) (hsum k l) (fun q => ha p i j q k l)
      have hX (i j k l : I) : X i j * X k l + X k l * X i j = 0 :=
        anticommute_limit _ _ _ (hXC i j) (hsum k l) (fun q => by
          rw [add_comm]
          exact hgen q k l i j)
      exact ⟨hX, (trace_test X).2 (by simp only [hX, Finset.sum_const_zero])⟩
  · let c : Module.End ℂ (H × H) :=
      (LinearMap.inl ℂ H H).comp (LinearMap.snd ℂ H H)
    let d : Module.End ℂ (H × H) :=
      (LinearMap.inr ℂ H H).comp (LinearMap.fst ℂ H H)
    refine ⟨c, d, ?_, ?_, ?_, ?_⟩
    · apply LinearMap.ext
      intro v
      simp [c]
    · apply LinearMap.ext
      intro v
      simp [d]
    · apply LinearMap.ext
      rintro ⟨x, y⟩
      simp [c, d]
    · intro T
      refine ⟨T.prodMap T, fun _ _ => rfl, ?_, ?_⟩
      · apply LinearMap.ext
        intro v
        simp [c, LinearMap.prodMap_apply]
      · apply LinearMap.ext
        intro v
        simp [d, LinearMap.prodMap_apply]
