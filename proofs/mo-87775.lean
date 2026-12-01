import OMAStatements.S_mo_87775
import Mathlib

/-! Write `c i = r + 1 - m i` for the codimensions; the hypothesis on `∑ m i` says `∑ c i = r`.
Lower bound: the codimension of an intersection is at most the sum of the codimensions
(`finrank (A ⊔ B) + finrank (A ⊓ B) = finrank A + finrank B`), so every intersection has
dimension at least `1` and no `p ≤ 0` works. Attainment: take a basis `b 0, …, b r`, split
`{1, …, r}` into disjoint blocks of sizes `c i` (via `finSigmaFinEquiv`) and let `U i` be the span
of the basis vectors outside the `i`-th block; then `dim U i = m i` and the intersection is
contained in the line spanned by `b 0`. -/

private theorem low {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (U : ι → Submodule k V) (s : Finset ι) :
    Module.finrank k V ≤ Module.finrank k ↥(s.inf U) +
      ∑ i ∈ s, (Module.finrank k V - Module.finrank k (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, finrank_top]; simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U a) (s.inf U)
    have h2 := Submodule.finrank_le (U a ⊔ s.inf U)
    have h3 := Submodule.finrank_le (U a)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_87775.main := by
  intro k _ V _ _ _ r n hn hV m hm hsum
  classical
  set c : Fin n → ℕ := fun i => r + 1 - m i with hcdef
  have hc : ∑ i, c i = r := by
    have h1 : ∑ i, (c i + m i) = n * (r + 1) := by
      rw [Finset.sum_congr rfl (fun i _ => show c i + m i = r + 1 by simp only [c]; have := hm i; omega)]
      simp
    rw [Finset.sum_add_distrib, hsum] at h1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have e : (n' + 1) * (r + 1) = n' * r + n' + r + 1 := by ring
    simp only [Nat.add_sub_cancel] at h1
    omega
  constructor
  · -- attainment
    let b := Module.finBasisOfFinrankEq k V hV
    let e : (Σ i : Fin n, Fin (c i)) ≃ Fin (∑ i, c i) := finSigmaFinEquiv
    let g : (i : Fin n) → Fin (c i) → Fin (r + 1) := fun i x => (Fin.cast hc (e ⟨i, x⟩)).succ
    have hg : ∀ i, Function.Injective (g i) := by
      intro i x y hxy
      simp only [g, Fin.succ_inj, Fin.cast_inj] at hxy
      have := e.injective hxy
      exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
    let S : Fin n → Set (Fin (r + 1)) := fun i => (Set.range (g i))ᶜ
    refine ⟨fun i => Submodule.span k (b '' S i), ?_, ?_⟩
    · intro i
      have hli : LinearIndependent k (b ∘ (Subtype.val : S i → Fin (r + 1))) :=
        b.linearIndependent.comp _ Subtype.val_injective
      have := finrank_span_eq_card hli
      rw [Set.range_comp, Subtype.range_coe] at this
      rw [this, Fintype.card_compl_set, Fintype.card_fin, Set.card_range_of_injective (hg i),
        Fintype.card_fin]
      simp only [c]
      have := hm i
      omega
    · have hle : (⨅ i, Submodule.span k (b '' S i)) ≤ Submodule.span k (b '' {0}) := by
        intro x hx
        rw [Submodule.mem_iInf] at hx
        rw [b.mem_span_image]
        intro j hj
        simp only [Set.mem_singleton_iff]
        by_contra hj0
        obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 hj0
        obtain ⟨⟨i, y⟩, hy⟩ := e.surjective (Fin.cast hc.symm t)
        have hxi := (b.mem_span_image).1 (hx i) hj
        apply hxi
        refine ⟨y, ?_⟩
        simp only [g, hy]
        rfl
      have h1 := Submodule.finrank_mono hle
      rw [Set.image_singleton, finrank_span_singleton (b.ne_zero 0)] at h1
      have : ((Module.finrank k ↥(⨅ i, Submodule.span k (b '' S i)) : ℕ) : ℤ) ≤ 1 := by
        exact_mod_cast h1
      show ((Module.finrank k ↥(⨅ i, Submodule.span k (b '' S i)) : ℕ) : ℤ) < 1 + 1
      omega
  · -- lower bound
    rintro p ⟨U, hU, hlt⟩
    have h := low U Finset.univ
    rw [Finset.inf_univ_eq_iInf, hV] at h
    have hs : ∑ i, (r + 1 - Module.finrank k (U i)) = r := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [hU i])]
      exact hc
    rw [hs] at h
    have : (1 : ℤ) ≤ (Module.finrank k ↥(iInf U) : ℤ) := by
      exact_mod_cast (by omega : 1 ≤ Module.finrank k ↥(iInf U))
    have hlt' : ((Module.finrank k ↥(iInf U) : ℕ) : ℤ) < p + 1 := hlt
    omega
