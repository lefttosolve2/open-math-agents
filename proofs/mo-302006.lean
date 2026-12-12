import OMAStatements.S_mo_302006

namespace OMA.S_mo_302006.Aux
open OMA.S_mo_302006

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]

lemma two_zero (T : Module.End ℂ H) (h : T + T = 0) : T = 0 := by
  have : (2 : ℂ) • T = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

lemma tr_eq (X : Matrix I I (Module.End ℂ H)) :
    Matrix.trace (X * X) = ∑ i, ∑ j, X i j * X j i := by
  simp [Matrix.trace, Matrix.mul_apply]

lemma sum_eq (X : Matrix I I (Module.End ℂ H)) :
    ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = Matrix.trace (X * X) + Matrix.trace (X * X) := by
  rw [tr_eq]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma tr_zero_iff (X : Matrix I I (Module.End ℂ H)) :
    Matrix.trace (X * X) = 0 ↔ ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = 0 := by
  rw [sum_eq]
  constructor
  · intro h; rw [h, add_zero]
  · exact two_zero _

lemma tr_of_anti (X : Matrix I I (Module.End ℂ H))
    (h : ∀ i j, X i j * X j i + X j i * X i j = 0) : Matrix.trace (X * X) = 0 :=
  (tr_zero_iff X).2 (by simp [h])

lemma anti_iff (S : Submodule ℂ (Module.End ℂ H)) :
    (∀ A ∈ S, ∀ B ∈ S, A * B + B * A = 0) ↔ ∀ A ∈ S, A * A = 0 := by
  constructor
  · intro h A hA; exact two_zero _ (h A hA A hA)
  · intro h A hA B hB
    have := h (A + B) (S.add_mem hA hB)
    rw [add_mul, mul_add, mul_add, h A hA, h B hB] at this
    rw [← this]; abel

lemma span_anti (s : Set (Module.End ℂ H)) (hs : ∀ A ∈ s, ∀ B ∈ s, A * B + B * A = 0) :
    ∀ A ∈ Submodule.span ℂ s, ∀ B ∈ Submodule.span ℂ s, A * B + B * A = 0 := by
  have step : ∀ A ∈ s, ∀ B ∈ Submodule.span ℂ s, A * B + B * A = 0 := by
    intro A hA B hB
    induction hB using Submodule.span_induction with
    | mem x hx => exact hs A hA x hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, show A * x + A * y + (x * A + y * A) = (A * x + x * A) + (A * y + y * A)
        by abel, hx, hy, add_zero]
    | smul c x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hx, smul_zero]
  intro A hA B hB
  induction hA using Submodule.span_induction with
  | mem x hx => exact step x hx B hB
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, show x * B + y * B + (B * x + B * y) = (x * B + B * x) + (y * B + B * y)
      by abel, hx, hy, add_zero]
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hx, smul_zero]

end OMA.S_mo_302006.Aux

open OMA.S_mo_302006 OMA.S_mo_302006.Aux in
/-- Uniqueness of limits gives compatibility; trace(X²) is half the symmetrised double sum;
anticommutation passes to spans bilinearly and to the summed operators via compatibility. -/
theorem OMA.solution : type_of% @OMA.S_mo_302006.main := by
  intro H I P _ _ _ _
  refine ⟨?_, tr_zero_iff, fun S => ⟨anti_iff S, ?_⟩, ?_, ?_⟩
  · intro B hB f x y hx hy
    rcases hB with hc | hfin
    · exact (hx.map B hc).unique hy
    · have := Fintype.ofFinite P
      rw [hx.unique (hasSum_fintype f), hy.unique (hasSum_fintype _), map_sum]
  · constructor
    · intro h X hX
      apply tr_of_anti
      intro i j
      exact (anti_iff S).2 h _ (hX i j) _ (hX j i)
    · intro h A hA
      classical
      obtain ⟨i0⟩ := ‹Nonempty I›
      have := h (Matrix.single i0 i0 A) (fun i j => by
        simp only [Matrix.single_apply]
        split_ifs
        · exact hA
        · exact S.zero_mem)
      rwa [Matrix.single_mul_single_same, Matrix.trace_single_eq_same] at this
  · intro a ha
    refine ⟨span_anti _ ?_, ?_⟩
    · rintro _ ⟨⟨p, i, j⟩, rfl⟩ _ ⟨⟨q, k, l⟩, rfl⟩
      exact ha p i j q k l
    · intro X hA hX hsum
      have anti_v : ∀ p i j q k l (v : H), a q k l (a p i j v) = -(a p i j (a q k l v)) := by
        intro p i j q k l v
        have := congrArg (fun T : Module.End ℂ H => T v) (ha p i j q k l)
        simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at this
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact this
      have step1 : ∀ q k l i j (v : H), a q k l (X i j v) = -(X i j (a q k l v)) := by
        intro q k l i j v
        apply hA q k l (fun p => a p i j v) (X i j v) _ (hsum i j v)
        have := (hsum i j (a q k l v)).neg
        convert this using 1
        funext p
        exact anti_v p i j q k l v
      have key : ∀ i j k l (v : H), X i j (X k l v) = -(X k l (X i j v)) := by
        intro i j k l v
        apply hX i j (fun q => a q k l v) (X k l v) _ (hsum k l v)
        have := (hsum k l (X i j v)).neg
        convert this using 1
        funext q
        rw [step1 q k l i j v, neg_neg]
      have anti : ∀ i j k l, X i j * X k l + X k l * X i j = 0 := by
        intro i j k l
        ext v
        simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, key i j k l v]
        abel
      exact ⟨anti, tr_of_anti X (fun i j => anti i j j i)⟩
  · refine ⟨LinearMap.inr ℂ H H ∘ₗ LinearMap.fst ℂ H H, LinearMap.inl ℂ H H ∘ₗ LinearMap.snd ℂ H H,
      ?_, ?_, ?_, ?_⟩
    · apply LinearMap.ext; rintro ⟨x, y⟩; simp
    · apply LinearMap.ext; rintro ⟨x, y⟩; simp
    · apply LinearMap.ext; rintro ⟨x, y⟩; simp
    · intro T
      refine ⟨LinearMap.prodMap T T, fun x y => rfl, ?_, ?_⟩
      · apply LinearMap.ext; rintro ⟨x, y⟩; simp
      · apply LinearMap.ext; rintro ⟨x, y⟩; simp
