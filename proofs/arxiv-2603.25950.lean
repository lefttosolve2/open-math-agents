import OMAStatements.S_arxiv_2603_25950

/-!
Proof. (Lemma 3.3) The star vector of `ξ` is `e_ξ` plus the `e_η` of the children `η` of `ξ`
(`η ≠ 0`, `ρ η = ξ`), and every child is larger than `ξ`. By induction on the number of elements of
`K` above `ξ`, every `e_ξ` lies in the span, hence so does every function `K → 𝔽₂`.
(Proposition 6.1) `IsPGroup.nonempty_fixed_point_of_prime_not_dvd_card`.
(Proposition 6.2) Fix `q₀`. The vectors `v` with `π (v + q₀) = π q₀` form a subgroup `W`, and
`v + W ↦ π (v + q₀)` is a bijection `V ⧸ W ≃ X`; so `|X|` is the index of `W`, which divides
`|V| = 2^dim V`.
-/

open OMA.S_arxiv_2603_25950

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_25950.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ K hρ
    classical
    set s := Submodule.span (ZMod 2) (Set.range (starVec ρ K))
    have key : ∀ (m : ℕ) (ξ : K), (Finset.univ.filter fun η : K => (ξ : Ordinal) < η).card = m →
        Pi.single ξ 1 ∈ s := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro ξ hm
        let C := Finset.univ.filter fun η : K => (η : Ordinal) ≠ 0 ∧ ρ η = ξ
        have hchild : ∀ η ∈ C, (ξ : Ordinal) < η := by
          intro η hη
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hη
          have := (hρ η η.2 hη.1).1
          rw [hη.2] at this
          exact this
        have hsplit : starVec ρ K ξ = Pi.single ξ 1 + ∑ η ∈ C, Pi.single η 1 := by
          funext η
          simp only [starVec, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
          rw [Finset.sum_ite_eq]
          by_cases h1 : η = ξ
          · subst h1
            have : η ∉ C := fun h => lt_irrefl _ (hchild η h)
            simp [this]
          · have : (η ∈ C) ↔ ((η : Ordinal) ≠ 0 ∧ ρ η = ξ) := by simp [C]
            by_cases h2 : (η : Ordinal) ≠ 0 ∧ ρ η = ξ
            · simp [h1, h2, this.2 h2]
            · simp [h1, h2, (not_congr this).2 h2]
        have hmem : ∀ η ∈ C, Pi.single η (1 : ZMod 2) ∈ s := by
          intro η hη
          apply ih _ _ η rfl
          rw [← hm]
          apply Finset.card_lt_card
          refine ⟨?_, ?_⟩
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact lt_trans (hchild η hη) ht
          · intro hsub
            have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ η, hchild η hη⟩)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact lt_irrefl _ this
        have hstar : starVec ρ K ξ ∈ s := Submodule.subset_span ⟨ξ, rfl⟩
        have : Pi.single ξ (1 : ZMod 2) = starVec ρ K ξ - ∑ η ∈ C, Pi.single η 1 := by
          rw [hsplit]; abel
        rw [this]
        exact s.sub_mem hstar (s.sum_mem hmem)
    rw [eq_top_iff]
    intro f _
    have hf : f = ∑ ξ : K, f ξ • Pi.single ξ (1 : ZMod 2) := by
      funext η
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    exact s.sum_mem fun ξ _ => s.smul_mem _ (key _ ξ rfl)
  · intro G _ _ S _ _ hG hS
    have hnd : ¬ 2 ∣ Nat.card S := by
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hS
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨s, hs⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card S hnd
    exact ⟨s, fun g => hs g⟩
  · intro V _ _ _ Q _ X π hπ hinv
    obtain ⟨q0⟩ := (inferInstance : Nonempty Q)
    let W : AddSubgroup V :=
      { carrier := {v | π (v +ᵥ q0) = π q0}
        zero_mem' := by simp
        add_mem' := by
          intro v w hv hw
          show π ((v + w) +ᵥ q0) = π q0
          rw [add_vadd, hinv (w +ᵥ q0) q0 v hw]
          exact hv
        neg_mem' := by
          intro v hv
          show π (-v +ᵥ q0) = π q0
          have := hinv (v +ᵥ q0) q0 (-v) hv
          rw [neg_vadd_vadd] at this
          exact this.symm }
    let φ : V ⧸ W → X := Quotient.lift (fun v => π (v +ᵥ q0)) (by
      intro v w hvw
      have h : -v + w ∈ W := QuotientAddGroup.leftRel_apply.1 hvw
      have := hinv ((-v + w) +ᵥ q0) q0 v h
      simp only [vadd_vadd, add_neg_cancel_left] at this
      exact this.symm)
    have hbij : Function.Bijective φ := by
      constructor
      · intro a b hab
        induction a using QuotientAddGroup.induction_on with
        | H v =>
        induction b using QuotientAddGroup.induction_on with
        | H w =>
        rw [QuotientAddGroup.eq]
        have hab' : π (v +ᵥ q0) = π (w +ᵥ q0) := hab
        have := hinv (v +ᵥ q0) (w +ᵥ q0) (-v) hab'
        simp only [vadd_vadd, neg_add_cancel, zero_vadd] at this
        show π ((-v + w) +ᵥ q0) = π q0
        exact this.symm
      · intro x
        obtain ⟨q, rfl⟩ := hπ x
        exact ⟨((q -ᵥ q0 : V) : V ⧸ W), by show π ((q -ᵥ q0) +ᵥ q0) = π q; rw [vsub_vadd]⟩
    have hX : Nat.card X = W.index := by
      rw [← Nat.card_eq_of_bijective φ hbij]; rfl
    have hV : ∃ n, Nat.card V = 2 ^ n := by
      have := Fintype.ofFinite V
      refine ⟨Module.finrank (ZMod 2) V, ?_⟩
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    obtain ⟨n, hn⟩ := hV
    have hdvd : Nat.card X ∣ 2 ^ n := by rw [hX, ← hn]; exact W.index_dvd_card
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    exact ⟨k, hk⟩
