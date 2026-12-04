import OMAStatements.S_arxiv_2606_26802

namespace OMA.P_arxiv_2606_26802

open OMA.S_arxiv_2606_26802

theorem solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  intro r d u hsurj hnondeg
  -- For each label a : Fin r, let f a be its first occurrence in u!
  have hfiber_ne : ∀ a : Fin r, (Finset.univ.filter fun i : Fin (r + d) => u i = a).Nonempty := by
    intro a
    obtain ⟨i, hi⟩ := hsurj a
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let f : Fin r → Fin (r + d) := fun a =>
    (Finset.univ.filter fun i : Fin (r + d) => u i = a).min' (hfiber_ne a)
  have hf_eq : ∀ a : Fin r, u (f a) = a := fun a =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hfiber_ne a))).2
  have hf_le : ∀ (a : Fin r) (i : Fin (r + d)), u i = a → f a ≤ i := fun a i hi =>
    Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 := hf_eq a
    have h2 := hf_eq b
    rw [hab] at h1
    exact h1.symm.trans h2
  -- Sort the r distinct positions {f a | a : Fin r} increasingly!
  let S : Finset (Fin (r + d)) := Finset.univ.image f
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let eS : Fin r ≃o S := S.orderIsoOfFin hS_card
  let eImg : Fin r ≃ S := Equiv.ofBijective (fun a => ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
    ⟨fun a b hab => hf_inj (congrArg Subtype.val hab), fun ⟨y, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩⟩
  -- σ sends a to the rank of f a in S, so σ (u (eS k)) = k!
  let σ : Equiv.Perm (Fin r) := eImg.trans eS.toEquiv.symm
  have hσ_eq : ∀ k : Fin r, f (σ.symm k) = (eS k : Fin (r + d)) := by
    intro k
    have h1 : eImg (σ.symm k) = eS k := by
      simp [σ]
    exact congrArg Subtype.val h1
  refine ⟨σ, ⟨?_, ?_⟩, ?_⟩
  · -- Planar (σ ∘ u)
    refine ⟨fun k => (eS k : Fin (r + d)), fun j k hjk => eS.strictMono hjk, ?_, ?_⟩
    · intro k
      change σ (u (eS k : Fin (r + d))) = k
      rw [← hσ_eq k, hf_eq, σ.apply_symm_apply]
    · intro k i hi
      change σ (u i) = k at hi
      have hui : u i = σ.symm k := by
        rw [← hi, σ.symm_apply_apply]
      dsimp only
      rw [← hσ_eq k]
      exact hf_le (σ.symm k) i hui
  · -- Nondegenerate (σ ∘ u)
    intro i j hij hEq
    exact hnondeg i j hij (σ.injective hEq)
  · -- Uniqueness of σ!
    rintro τ ⟨⟨first, hfirst_mono, hfirst_eq, hfirst_le⟩, _⟩
    have hfirst_f : ∀ k : Fin r, first k = f (τ.symm k) := by
      intro k
      apply le_antisymm
      · apply hfirst_le k (f (τ.symm k))
        change τ (u (f (τ.symm k))) = k
        rw [hf_eq, τ.apply_symm_apply]
      · apply hf_le (τ.symm k) (first k)
        have h1 : τ (u (first k)) = k := hfirst_eq k
        exact (τ.symm_apply_apply (u (first k))).symm.trans (congrArg τ.symm h1)
    -- Any two StrictMono bijections Fin r → S are equal!
    have hfirst_eq_eS : ∀ k : Fin r, first k = (eS k : Fin (r + d)) := by
      have hmono_le : ∀ (ψ : Fin r → Fin r), StrictMono ψ → ∀ k : Fin r, k.val ≤ (ψ k).val := by
        intro ψ hψ
        suffices ∀ m (hm : m < r), m ≤ (ψ ⟨m, hm⟩).val by intro k; exact this k.val k.isLt
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m ih =>
          intro hm
          have hlt := hψ (show (⟨m, by omega⟩ : Fin r) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
          have h1 := ih (by omega)
          have h2 : (ψ ⟨m, by omega⟩).val < (ψ ⟨m + 1, hm⟩).val := hlt
          omega
      let φ : Fin r ≃o Fin r :=
        { toEquiv := Equiv.ofBijective
            (fun k : Fin r => eS.symm ⟨first k, by rw [hfirst_f k]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)⟩)
            ⟨fun j k hjk => hfirst_mono.injective (congrArg Subtype.val (eS.symm.injective hjk)),
              Finite.injective_iff_surjective.mp
                (fun j k hjk => hfirst_mono.injective (congrArg Subtype.val (eS.symm.injective hjk)))⟩
          map_rel_iff' := fun {j k} => by
            change eS.symm ⟨first j, _⟩ ≤ eS.symm ⟨first k, _⟩ ↔ j ≤ k
            rw [eS.symm.le_iff_le]
            exact hfirst_mono.le_iff_le }
      have hφ_id : ∀ k : Fin r, φ k = k := fun k => by
        have h1 : k ≤ φ k := hmono_le φ φ.strictMono k
        have h2 : k ≤ φ.symm k := hmono_le φ.symm φ.symm.strictMono k
        have h3 : φ k ≤ k := by
          have := φ.monotone h2
          simpa using this
        exact le_antisymm h3 h1
      intro k
      have hk := hφ_id k
      change eS.symm ⟨first k, _⟩ = k at hk
      have := congrArg (fun x : S => x.1) (congrArg eS hk)
      simpa using this
    apply Equiv.ext
    intro a
    apply σ.symm.injective
    rw [σ.symm_apply_apply]
    apply hf_inj
    rw [hσ_eq (τ a), ← hfirst_eq_eS (τ a), hfirst_f (τ a), τ.symm_apply_apply]

end OMA.P_arxiv_2606_26802

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main :=
  OMA.P_arxiv_2606_26802.solution
