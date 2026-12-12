-- Upstream: statements/mo-302006.lean (declaration OMA.S_mo_302006.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_302006
import Mathlib

namespace OMA.S_mo_302006

theorem sb_compat (P : Type*) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Module.End ℂ H) (h : Continuous B ∨ Finite P) : Compatible P B := by
  intro f x y hx hy
  rcases h with hc | hP
  · exact (hx.map B hc).unique hy
  · have := Fintype.ofFinite P
    rw [hx.unique (hasSum_fintype f), hy.unique (hasSum_fintype _), map_sum]

theorem sb_two {M : Type*} [AddCommGroup M] [Module ℂ M] (T : M) : T + T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have : (2 : ℂ) • T = 0 := by rw [two_smul]; exact h
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  · intro h; simp [h]

theorem sb_trace {A : Type*} [Ring A] {I : Type*} [Fintype I] (X : Matrix I I A) :
    ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = Matrix.trace (X * X) + Matrix.trace (X * X) := by
  have h1 : Matrix.trace (X * X) = ∑ i, ∑ j, X i j * X j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have h2 : ∑ i, ∑ j, X j i * X i j = ∑ i, ∑ j, X i j * X j i := Finset.sum_comm
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [h2]

theorem sb_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ (Module.End ℂ H)) :
    (∀ A ∈ S, ∀ B ∈ S, A * B + B * A = 0) ↔ ∀ A ∈ S, A * A = 0 := by
  constructor
  · intro h A hA
    exact (sb_two _).mp (h A hA A hA)
  · intro h A hA B hB
    have := h (A + B) (S.add_mem hA hB)
    rw [add_mul, mul_add, mul_add, h A hA, h B hB] at this
    simpa using this

theorem sb_mat {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    [Nonempty I] (S : Submodule ℂ (Module.End ℂ H)) :
    (∀ A ∈ S, A * A = 0) ↔ ∀ X : Matrix I I (Module.End ℂ H), (∀ i j, X i j ∈ S) →
      Matrix.trace (X * X) = 0 := by
  constructor
  · intro h X hX
    have anti := (sb_pair S).mpr h
    rw [← sb_two, ← sb_trace]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      anti _ (hX i j) _ (hX j i)
  · intro h A hA
    classical
    obtain ⟨i0⟩ := ‹Nonempty I›
    have hm := h (Matrix.diagonal (Pi.single i0 A)) (by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq]
        by_cases hi : i = i0
        · subst hi; simpa using hA
        · rw [Pi.single_eq_of_ne hi]; exact S.zero_mem
      · rw [Matrix.diagonal_apply_ne _ hij]; exact S.zero_mem)
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Finset.sum_eq_single i0 (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
        (fun h => absurd (Finset.mem_univ i0) h)] at hm
    simpa using hm

theorem sb_span {H I P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : P → I → I → Module.End ℂ H)
    (ha : ∀ p i j q k l, a p i j * a q k l + a q k l * a p i j = 0) :
    ∀ A ∈ Submodule.span ℂ (Set.range fun t : P × I × I => a t.1 t.2.1 t.2.2),
      ∀ B ∈ Submodule.span ℂ (Set.range fun t : P × I × I => a t.1 t.2.1 t.2.2),
        A * B + B * A = 0 := by
  intro A hA B hB
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨p, i, j⟩, rfl⟩ := hx
    induction hB using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨q, k, l⟩, rfl⟩ := hy
      exact ha p i j q k l
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add, add_mul, add_add_add_comm, h1, h2, add_zero]
    | smul c y _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_add, h1, smul_zero]
  | zero => simp
  | add x y _ _ h1 h2 => rw [add_mul, mul_add, add_add_add_comm, h1, h2, add_zero]
  | smul c x _ h1 => rw [smul_mul_assoc, mul_smul_comm, ← smul_add, h1, smul_zero]

theorem sb_anti {H I P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : P → I → I → Module.End ℂ H)
    (ha : ∀ p i j q k l, a p i j * a q k l + a q k l * a p i j = 0)
    (X : Matrix I I (Module.End ℂ H))
    (hca : ∀ p i j, Compatible P (a p i j)) (hcX : ∀ i j, Compatible P (X i j))
    (hs : ∀ i j v, HasSum (fun p => a p i j v) (X i j v)) :
    ∀ i j k l, X i j * X k l + X k l * X i j = 0 := by
  intro i j k l
  have star : ∀ q v, a q k l (X i j v) = - X i j (a q k l v) := by
    intro q v
    refine hca q k l (fun p => a p i j v) (X i j v) _ (hs i j v) ?_
    have e : (fun p => a q k l (a p i j v)) = fun p => - a p i j (a q k l v) := by
      funext p
      have := congrArg (fun T : Module.End ℂ H => T v) (ha p i j q k l)
      simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [e]
    exact (hs i j (a q k l v)).neg
  apply LinearMap.ext
  intro v
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply]
  have h1 : X i j (X k l v) = - X k l (X i j v) := by
    refine hcX i j (fun q => a q k l v) (X k l v) _ (hs k l v) ?_
    have e : (fun q => X i j (a q k l v)) = fun q => - a q k l (X i j v) := by
      funext q; rw [star q v, neg_neg]
    rw [e]; exact (hs k l (X i j v)).neg
  rw [h1, neg_add_cancel]

end OMA.S_mo_302006

theorem OMA.solution : type_of% @OMA.S_mo_302006.main := by
  intro H I P _ _ _ _
  refine ⟨fun B hB => OMA.S_mo_302006.sb_compat P B hB,
    fun X => by rw [OMA.S_mo_302006.sb_trace, OMA.S_mo_302006.sb_two],
    fun S => ⟨OMA.S_mo_302006.sb_pair S, OMA.S_mo_302006.sb_mat S⟩,
    fun a ha => ⟨OMA.S_mo_302006.sb_span a ha, fun X hca hcX hs => ?_⟩, ?_⟩
  · have anti := OMA.S_mo_302006.sb_anti a ha X hca hcX hs
    refine ⟨anti, ?_⟩
    rw [← OMA.S_mo_302006.sb_two, ← OMA.S_mo_302006.sb_trace]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => anti i j j i
  · refine ⟨(LinearMap.inr ℂ H H).comp (LinearMap.fst ℂ H H),
      (LinearMap.inl ℂ H H).comp (LinearMap.snd ℂ H H), ?_, ?_, ?_, fun T =>
        ⟨T.prodMap T, fun x y => rfl, ?_, ?_⟩⟩ <;>
    · apply LinearMap.ext
      rintro ⟨x, y⟩
      simp
