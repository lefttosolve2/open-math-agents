import OMAStatements.S_arxiv_2608_15856
import Mathlib

namespace Ax260815856

open DirectSum

theorem main' (k A : Type*) [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedRing 𝒜] [IsNoetherian A A]
    (h0 : (𝒜 0 : Set A) = Set.range (algebraMap k A)) :
    Algebra.FiniteType k A ∧ ∀ n, FiniteDimensional k (𝒜 n) := by
  classical
  obtain ⟨Sp, hSp⟩ : ∃ Sp : Set A, Sp = {a | ∃ n, 0 < n ∧ a ∈ 𝒜 n} := ⟨_, rfl⟩
  have hfg : (Submodule.span A Sp).FG := IsNoetherian.noetherian _
  obtain ⟨T, hTS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Sp).mp hfg
  have hdeg : ∀ t ∈ T, ∃ n, 0 < n ∧ t ∈ 𝒜 n := by
    intro t ht
    have h := hTS ht
    rw [hSp] at h
    exact h
  choose! d hdpos hdmem using hdeg
  have key : ∀ n, 0 < n → ∀ a ∈ 𝒜 n, ∃ b : A → A,
      (∀ t ∈ T, b t ∈ 𝒜 (n - d t)) ∧ a = ∑ t ∈ T, b t * t := by
    intro n hn a ha
    have ha' : a ∈ Submodule.span A (T : Set A) := by
      rw [← hspan]
      apply Submodule.subset_span
      rw [hSp]
      exact ⟨n, hn, ha⟩
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp ha'
    refine ⟨fun t => if d t ≤ n then ((decompose 𝒜 (c t) (n - d t) : 𝒜 (n - d t)) : A) else 0,
      ?_, ?_⟩
    · intro t _
      show (if d t ≤ n then ((decompose 𝒜 (c t) (n - d t) : 𝒜 (n - d t)) : A) else 0)
        ∈ 𝒜 (n - d t)
      split_ifs
      · exact SetLike.coe_mem _
      · exact Submodule.zero_mem _
    · have hproj : GradedRing.proj 𝒜 n a = a := by
        rw [GradedRing.proj_apply]
        exact decompose_of_mem_same 𝒜 ha
      calc a = GradedRing.proj 𝒜 n a := hproj.symm
        _ = GradedRing.proj 𝒜 n (∑ t ∈ T, c t • t) := by rw [hc]
        _ = ∑ t ∈ T, GradedRing.proj 𝒜 n (c t • t) := map_sum _ _ _
        _ = ∑ t ∈ T, (if d t ≤ n then ((decompose 𝒜 (c t) (n - d t) : 𝒜 (n - d t)) : A)
              else 0) * t := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [GradedRing.proj_apply, smul_eq_mul,
            coe_decompose_mul_of_right_mem 𝒜 n (hdmem t ht)]
          split_ifs <;> simp
  have hadj : ∀ n, ∀ a ∈ 𝒜 n, a ∈ Algebra.adjoin k (T : Set A) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h : a ∈ (𝒜 0 : Set A) := ha
        rw [h0] at h
        obtain ⟨r, rfl⟩ := h
        exact Subalgebra.algebraMap_mem _ r
      · obtain ⟨b, hb, rfl⟩ := key n hn a ha
        apply sum_mem
        intro t ht
        apply mul_mem
        · exact ih (n - d t) (by have := hdpos t ht; omega) (b t) (hb t ht)
        · exact Algebra.subset_adjoin ht
  have htop : Algebra.adjoin k (T : Set A) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have hsum : ∑ i ∈ (decompose 𝒜 a).support, ((decompose 𝒜 a i : 𝒜 i) : A)
        ∈ Algebra.adjoin k (T : Set A) :=
      sum_mem (fun i _ => hadj i _ (SetLike.coe_mem _))
    rw [sum_support_decompose 𝒜 a] at hsum
    exact hsum
  have hfd : ∀ n, FiniteDimensional k (𝒜 n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have e : 𝒜 0 = LinearMap.range (Algebra.linearMap k A) := by
          apply SetLike.coe_injective
          rw [h0]
          ext x
          simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range, Algebra.linearMap_apply]
        rw [e]
        infer_instance
      · have hinst : ∀ t : A, FiniteDimensional k
            ((𝒜 (n - max (d t) 1)).map (LinearMap.mulRight k t) : Submodule k A) := by
          intro t
          have h1 := ih (n - max (d t) 1) (by omega)
          infer_instance
        have hle : 𝒜 n ≤ T.sup (fun t =>
            ((𝒜 (n - max (d t) 1)).map (LinearMap.mulRight k t) : Submodule k A)) := by
          intro a ha
          obtain ⟨b, hb, rfl⟩ := key n hn a ha
          apply sum_mem
          intro t ht
          have hmem : b t * t ∈ ((𝒜 (n - max (d t) 1)).map (LinearMap.mulRight k t)
              : Submodule k A) := by
            rw [max_eq_left (hdpos t ht)]
            exact ⟨b t, hb t ht, rfl⟩
          exact (Finset.le_sup (f := fun t =>
            ((𝒜 (n - max (d t) 1)).map (LinearMap.mulRight k t) : Submodule k A)) ht) hmem
        exact Submodule.finiteDimensional_of_le hle
  exact ⟨⟨⟨T, htop⟩⟩, hfd⟩

end Ax260815856

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := fun k A _ _ _ 𝒜 _ _ h0 => Ax260815856.main' k A 𝒜 h0
