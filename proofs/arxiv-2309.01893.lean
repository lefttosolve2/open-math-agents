import OMAStatements.S_arxiv_2309_01893
import Mathlib

open Set

-- Proof idea: the set K of points (x, y) of the rectangle with g₂ x = g₁ y is compact.
-- The projections to the y-axis of K ∩ {f ≤ 0} and K ∩ {f ≥ 0} are closed and cover
-- the connected interval [y₁, y₂] (intermediate value theorem for g₂), and each of them
-- contains one endpoint, so they meet. Injectivity of g₂ turns a common point into a zero
-- of f on K, and injectivity of g₁, g₂ shows that it is not a corner.
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01893.main := by
  intro f g₁ g₂ x₁ x₂ y₁ y₂ hx hy hf hg₁ hg₂ hm₁ hm₂ he₁ he₂ hprod
  have inj₁ : InjOn g₁ (Icc y₁ y₂) := by
    rcases hm₁ with h | h
    · exact h.injOn
    · exact h.injOn
  have inj₂ : InjOn g₂ (Icc x₁ x₂) := by
    rcases hm₂ with h | h
    · exact h.injOn
    · exact h.injOn
  have hy₁ : y₁ ∈ Icc y₁ y₂ := left_mem_Icc.2 hy
  have hy₂ : y₂ ∈ Icc y₁ y₂ := right_mem_Icc.2 hy
  have hx₁ : x₁ ∈ Icc x₁ x₂ := left_mem_Icc.2 hx
  have hx₂ : x₂ ∈ Icc x₁ x₂ := right_mem_Icc.2 hx
  -- existence of a point of the curve above every y
  have ex : ∀ y ∈ Icc y₁ y₂, ∃ x ∈ Icc x₁ x₂, g₂ x = g₁ y := by
    intro y hyI
    have hmem : g₁ y ∈ uIcc (g₂ x₁) (g₂ x₂) := by
      rw [← he₁, ← he₂, mem_uIcc]
      rcases hm₁ with h | h
      · left
        exact ⟨h.monotoneOn hy₁ hyI hyI.1, h.monotoneOn hyI hy₂ hyI.2⟩
      · right
        exact ⟨h.antitoneOn hyI hy₂ hyI.2, h.antitoneOn hy₁ hyI hyI.1⟩
    have hc : ContinuousOn g₂ (uIcc x₁ x₂) := by rwa [uIcc_of_le hx]
    have himg := intermediate_value_uIcc hc hmem
    rw [uIcc_of_le hx] at himg
    obtain ⟨x, hxI, hxe⟩ := himg
    exact ⟨x, hxI, hxe⟩
  -- the compact sets
  have hRc : IsCompact (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := isCompact_Icc.prod isCompact_Icc
  have hRcl : IsClosed (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := hRc.isClosed
  have hh : ContinuousOn (fun q : ℝ × ℝ => g₂ q.1 - g₁ q.2) (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := by
    apply ContinuousOn.sub
    · exact hg₂.comp continuousOn_fst (fun q hq => hq.1)
    · exact hg₁.comp continuousOn_snd (fun q hq => hq.2)
  have hKcl : IsClosed ((Icc x₁ x₂ ×ˢ Icc y₁ y₂) ∩
      (fun q : ℝ × ℝ => g₂ q.1 - g₁ q.2) ⁻¹' {0}) :=
    hh.preimage_isClosed_of_isClosed hRcl isClosed_singleton
  generalize hKdef : (Icc x₁ x₂ ×ˢ Icc y₁ y₂) ∩
      (fun q : ℝ × ℝ => g₂ q.1 - g₁ q.2) ⁻¹' {0} = K at hKcl
  have hKmem : ∀ q : ℝ × ℝ, q ∈ K ↔
      (q.1 ∈ Icc x₁ x₂ ∧ q.2 ∈ Icc y₁ y₂) ∧ g₂ q.1 - g₁ q.2 = 0 := by
    intro q
    rw [← hKdef]
    exact Iff.rfl
  have hKm : IsClosed (K ∩ f ⁻¹' Iic 0) := hKcl.inter (isClosed_Iic.preimage hf)
  have hKp : IsClosed (K ∩ f ⁻¹' Ici 0) := hKcl.inter (isClosed_Ici.preimage hf)
  have hAc : IsCompact (Prod.snd '' (K ∩ f ⁻¹' Iic 0)) :=
    (hRc.of_isClosed_subset hKm (fun q hq => ((hKmem q).1 hq.1).1)).image continuous_snd
  have hBc : IsCompact (Prod.snd '' (K ∩ f ⁻¹' Ici 0)) :=
    (hRc.of_isClosed_subset hKp (fun q hq => ((hKmem q).1 hq.1).1)).image continuous_snd
  have hcov : Icc y₁ y₂ ⊆
      Prod.snd '' (K ∩ f ⁻¹' Iic 0) ∪ Prod.snd '' (K ∩ f ⁻¹' Ici 0) := by
    intro y hyI
    obtain ⟨x, hxI, hxe⟩ := ex y hyI
    have hmemK : (x, y) ∈ K := (hKmem (x, y)).2 ⟨⟨hxI, hyI⟩, sub_eq_zero.2 hxe⟩
    rcases le_total (f (x, y)) 0 with h | h
    · left
      exact ⟨(x, y), ⟨hmemK, h⟩, rfl⟩
    · right
      exact ⟨(x, y), ⟨hmemK, h⟩, rfl⟩
  have hK₁ : (x₁, y₁) ∈ K := (hKmem (x₁, y₁)).2 ⟨⟨hx₁, hy₁⟩, sub_eq_zero.2 he₁.symm⟩
  have hK₂ : (x₂, y₂) ∈ K := (hKmem (x₂, y₂)).2 ⟨⟨hx₂, hy₂⟩, sub_eq_zero.2 he₂.symm⟩
  have hne₁ : f (x₁, y₁) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    exact lt_irrefl _ hprod
  have hne₂ : f (x₂, y₂) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact lt_irrefl _ hprod
  have hpre : IsPreconnected (Icc y₁ y₂) := isPreconnected_Icc
  have key : (Icc y₁ y₂ ∩
      (Prod.snd '' (K ∩ f ⁻¹' Iic 0) ∩ Prod.snd '' (K ∩ f ⁻¹' Ici 0))).Nonempty := by
    apply isPreconnected_closed_iff.1 hpre _ _ hAc.isClosed hBc.isClosed hcov
    · rcases mul_neg_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨y₂, hy₂, (x₂, y₂), ⟨hK₂, h2.le⟩, rfl⟩
      · exact ⟨y₁, hy₁, (x₁, y₁), ⟨hK₁, h1.le⟩, rfl⟩
    · rcases mul_neg_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨y₁, hy₁, (x₁, y₁), ⟨hK₁, h1.le⟩, rfl⟩
      · exact ⟨y₂, hy₂, (x₂, y₂), ⟨hK₂, h2.le⟩, rfl⟩
  obtain ⟨y, hyI, hyA, hyB⟩ := key
  obtain ⟨q, ⟨hqK, hqf⟩, hqy⟩ := hyA
  obtain ⟨q', ⟨hq'K, hq'f⟩, hq'y⟩ := hyB
  obtain ⟨hqR, hqe⟩ := (hKmem q).1 hqK
  obtain ⟨hq'R, hq'e⟩ := (hKmem q').1 hq'K
  have hqy2 : q.2 = y := hqy
  have hq'y2 : q'.2 = y := hq'y
  have e1 : g₂ q.1 = g₁ y := by
    rw [← hqy2]
    exact sub_eq_zero.1 hqe
  have e2 : g₂ q'.1 = g₁ y := by
    rw [← hq'y2]
    exact sub_eq_zero.1 hq'e
  have hqq : q.1 = q'.1 := inj₂ hqR.1 hq'R.1 (e1.trans e2.symm)
  have hq : q = (q.1, y) := Prod.ext rfl hqy2
  have hq' : q' = (q.1, y) := Prod.ext hqq.symm hq'y2
  have f1 : f (q.1, y) ≤ 0 := by
    have h : f q ≤ 0 := hqf
    rw [hq] at h
    exact h
  have f2 : 0 ≤ f (q.1, y) := by
    have h : 0 ≤ f q' := hq'f
    rw [hq'] at h
    exact h
  have hxI : q.1 ∈ Icc x₁ x₂ := hqR.1
  have f0 : f (q.1, y) = 0 := le_antisymm f1 f2
  have hyne₁ : y ≠ y₁ := by
    intro h
    have hxx : q.1 = x₁ := inj₂ hxI hx₁ (by rw [e1, h, he₁])
    apply hne₁
    rw [← hxx, ← h]
    exact f0
  have hyne₂ : y ≠ y₂ := by
    intro h
    have hxx : q.1 = x₂ := inj₂ hxI hx₂ (by rw [e1, h, he₂])
    apply hne₂
    rw [← hxx, ← h]
    exact f0
  have hxne₁ : q.1 ≠ x₁ := by
    intro h
    apply hyne₁
    exact inj₁ hyI hy₁ (by rw [← e1, h, he₁])
  have hxne₂ : q.1 ≠ x₂ := by
    intro h
    apply hyne₂
    exact inj₁ hyI hy₂ (by rw [← e1, h, he₂])
  exact ⟨q.1, ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxne₁), lt_of_le_of_ne hxI.2 hxne₂⟩, y,
    ⟨lt_of_le_of_ne hyI.1 (Ne.symm hyne₁), lt_of_le_of_ne hyI.2 hyne₂⟩, f0,
    by rw [e1, sub_self]⟩
