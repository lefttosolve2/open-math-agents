import OMAStatements.S_mo_302006
import Mathlib
-- Credit: @pankajarm

namespace OMA.X302006

theorem compat_of (P : Type*) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.End ℂ H) (hB : Continuous B ∨ Finite P) : OMA.S_mo_302006.Compatible P B := by
  intro f x y hf hy
  rcases hB with hB | hB
  · have h1 : HasSum (fun p => B (f p)) (B x) := hf.map B hB
    exact h1.unique hy
  · cases nonempty_fintype P
    have h1 : x = ∑ p, f p := hf.unique (hasSum_fintype f)
    have h2 : y = ∑ p, B (f p) := hy.unique (hasSum_fintype _)
    rw [h1, h2, map_sum]

theorem trace_sq {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (X : Matrix I I (Module.End ℂ H)) :
    Matrix.trace (X * X) = ∑ i, ∑ j, X i j * X j i := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem two_trace {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (X : Matrix I I (Module.End ℂ H)) :
    ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = (2 : ℂ) • Matrix.trace (X * X) := by
  rw [trace_sq, two_smul]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem part2 {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (X : Matrix I I (Module.End ℂ H)) :
    Matrix.trace (X * X) = 0 ↔ ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = 0 := by
  rw [two_trace, smul_eq_zero]
  simp

theorem part3a {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ (Module.End ℂ H)) :
    ((∀ A ∈ S, ∀ B ∈ S, A * B + B * A = 0) ↔ ∀ A ∈ S, A * A = 0) := by
  constructor
  · intro h A hA
    have h1 := h A hA A hA
    rw [← two_smul ℂ, smul_eq_zero] at h1
    simpa using h1
  · intro h A hA B hB
    have h1 := h (A + B) (S.add_mem hA hB)
    have e : (A + B) * (A + B) = A * A + (A * B + B * A) + B * B := by noncomm_ring
    rw [e, h A hA, h B hB] at h1
    simpa using h1

theorem part3b {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    [Nonempty I] (S : Submodule ℂ (Module.End ℂ H)) :
    ((∀ A ∈ S, A * A = 0) ↔
        ∀ X : Matrix I I (Module.End ℂ H), (∀ i j, X i j ∈ S) →
          Matrix.trace (X * X) = 0) := by
  constructor
  · intro h X hX
    have h' := (part3a S).2 h
    rw [part2]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact h' _ (hX i j) _ (hX j i)
  · classical
    intro h A hA
    have h1 := h (Matrix.diagonal (fun _ => A)) (by
      intro i j
      by_cases hij : i = j
      · subst hij; simpa using hA
      · simp [Matrix.diagonal_apply_ne _ hij])
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exfalso
      have : (Fintype.card I : ℂ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := I)).ne'
      exact this h1
    · exact h1

theorem span_anti {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Set (Module.End ℂ H)) (hs : ∀ A ∈ s, ∀ B ∈ s, A * B + B * A = 0) :
    ∀ A ∈ Submodule.span ℂ s, ∀ B ∈ Submodule.span ℂ s, A * B + B * A = 0 := by
  have key : ∀ B ∈ s, ∀ A ∈ Submodule.span ℂ s, A * B + B * A = 0 := by
    intro B hB A hA
    induction hA using Submodule.span_induction with
    | mem x hx => exact hs x hx B hB
    | zero => simp
    | add x y _ _ hx hy =>
      rw [show (x + y) * B + B * (x + y) = (x * B + B * x) + (y * B + B * y) by noncomm_ring,
        hx, hy, add_zero]
    | smul c x _ hx =>
      rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]
  intro A hA B hB
  induction hB using Submodule.span_induction with
  | mem x hx => exact key x hx A hA
  | zero => simp
  | add x y _ _ hx hy =>
    rw [show A * (x + y) + (x + y) * A = (A * x + x * A) + (A * y + y * A) by noncomm_ring,
      hx, hy, add_zero]
  | smul c x _ hx =>
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

theorem part4b {H I P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (a : P → I → I → Module.End ℂ H)
    (ha : ∀ p i j q k l, a p i j * a q k l + a q k l * a p i j = 0)
    (X : Matrix I I (Module.End ℂ H))
    (hac : ∀ p i j, OMA.S_mo_302006.Compatible P (a p i j))
    (hXc : ∀ i j, OMA.S_mo_302006.Compatible P (X i j))
    (hX : ∀ i j v, HasSum (fun p => a p i j v) (X i j v)) :
    (∀ i j k l, X i j * X k l + X k l * X i j = 0) ∧ Matrix.trace (X * X) = 0 := by
  have hav : ∀ p i j q k l v, a p i j (a q k l v) = - a q k l (a p i j v) := by
    intro p i j q k l v
    have := congrArg (fun F : Module.End ℂ H => F v) (ha p i j q k l)
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at this
    exact eq_neg_of_add_eq_zero_left this
  have step1 : ∀ i j p k l v, X i j (a p k l v) = - a p k l (X i j v) := by
    intro i j p k l v
    have h1 := (hX i j (a p k l v)).neg
    have h2 : HasSum (fun q => a p k l (a q i j v)) (-X i j (a p k l v)) := by
      convert h1 using 1
      funext q
      rw [hav q i j p k l v, neg_neg]
    have := hac p k l (fun q => a q i j v) _ _ (hX i j v) h2
    rw [this, neg_neg]
  have step2 : ∀ i j k l v, X i j (X k l v) = - X k l (X i j v) := by
    intro i j k l v
    have h1 := (hX k l (X i j v)).neg
    have h2 : HasSum (fun p => X i j (a p k l v)) (-X k l (X i j v)) := by
      convert h1 using 1
      funext p
      rw [step1]
    exact hXc i j (fun p => a p k l v) _ _ (hX k l v) h2
  have anti : ∀ i j k l, X i j * X k l + X k l * X i j = 0 := by
    intro i j k l
    ext v
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply]
    rw [step2]; simp
  refine ⟨anti, ?_⟩
  rw [part2]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  exact anti i j j i

theorem part5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (∃ c d : Module.End ℂ (H × H), c * c = 0 ∧ d * d = 0 ∧
      c * d + d * c = 1 ∧
      ∀ T : Module.End ℂ H, ∃ U : Module.End ℂ (H × H),
        (∀ x y, U (x,y) = (T x,T y)) ∧ U * c = c * U ∧ U * d = d * U) := by
  refine ⟨(LinearMap.inr ℂ H H).comp (LinearMap.fst ℂ H H),
    (LinearMap.inl ℂ H H).comp (LinearMap.snd ℂ H H), ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; rintro ⟨x, y⟩; simp
  · apply LinearMap.ext; rintro ⟨x, y⟩; simp
  · apply LinearMap.ext; rintro ⟨x, y⟩; simp
  · intro T
    refine ⟨T.prodMap T, fun x y => rfl, ?_, ?_⟩
    · apply LinearMap.ext; rintro ⟨x, y⟩; simp
    · apply LinearMap.ext; rintro ⟨x, y⟩; simp

theorem all302006 (H I P : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [Fintype I] [Nonempty I] :
    (∀ B : Module.End ℂ H, (Continuous B ∨ Finite P) → OMA.S_mo_302006.Compatible P B) ∧
    (∀ X : Matrix I I (Module.End ℂ H),
      Matrix.trace (X * X) = 0 ↔
        ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = 0) ∧
    (∀ S : Submodule ℂ (Module.End ℂ H),
      ((∀ A ∈ S, ∀ B ∈ S, A * B + B * A = 0) ↔
        ∀ A ∈ S, A * A = 0) ∧
      ((∀ A ∈ S, A * A = 0) ↔
        ∀ X : Matrix I I (Module.End ℂ H), (∀ i j, X i j ∈ S) →
          Matrix.trace (X * X) = 0)) ∧
    (∀ a : P → I → I → Module.End ℂ H,
      (∀ p i j q k l, a p i j * a q k l + a q k l * a p i j = 0) →
      (∀ A ∈ Submodule.span ℂ (Set.range fun t : P × I × I => a t.1 t.2.1 t.2.2),
        ∀ B ∈ Submodule.span ℂ (Set.range fun t : P × I × I => a t.1 t.2.1 t.2.2),
          A * B + B * A = 0) ∧
      ∀ X : Matrix I I (Module.End ℂ H),
        (∀ p i j, OMA.S_mo_302006.Compatible P (a p i j)) →
        (∀ i j, OMA.S_mo_302006.Compatible P (X i j)) →
        (∀ i j v, HasSum (fun p => a p i j v) (X i j v)) →
        (∀ i j k l, X i j * X k l + X k l * X i j = 0) ∧
          Matrix.trace (X * X) = 0) ∧
    (∃ c d : Module.End ℂ (H × H), c * c = 0 ∧ d * d = 0 ∧
      c * d + d * c = 1 ∧
      ∀ T : Module.End ℂ H, ∃ U : Module.End ℂ (H × H),
        (∀ x y, U (x,y) = (T x,T y)) ∧ U * c = c * U ∧ U * d = d * U) := by
  refine ⟨fun B hB => compat_of P B hB, part2, fun S => ⟨part3a S, part3b S⟩, ?_, part5⟩
  intro a ha
  refine ⟨span_anti _ ?_, fun X hac hXc hX => part4b a ha X hac hXc hX⟩
  rintro _ ⟨⟨p, i, j⟩, rfl⟩ _ ⟨⟨q, k, l⟩, rfl⟩
  exact ha p i j q k l

end OMA.X302006

theorem OMA.solution : type_of% @OMA.S_mo_302006.main := by
  intro H I P _ _ _ _
  exact OMA.X302006.all302006 H I P
