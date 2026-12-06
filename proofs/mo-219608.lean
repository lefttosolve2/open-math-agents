import OMAStatements.S_mo_219608

-- Credit: @faddat

theorem OMA.aux_219608 (K : Type) [Field K] (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ V : Finset (Fin ℓ → K), ℓ < V.card ∧
      ∀ S : Finset (Fin ℓ → K), S ⊆ V → S.card = ℓ →
        LinearIndependent K (fun v : S => (v : Fin ℓ → K)) := by
  classical
  set E : Finset (Fin ℓ → K) := Finset.univ.image (fun i : Fin ℓ => Pi.single i (1 : K)) with hE
  set o : Fin ℓ → K := fun _ => 1 with ho
  have hinj : Function.Injective (fun i : Fin ℓ => (Pi.single i (1 : K) : Fin ℓ → K)) := by
    intro a b hab
    by_contra hne
    have := congrFun hab a
    simp [hne] at this
  have hEcard : E.card = ℓ := by
    rw [hE, Finset.card_image_of_injective _ hinj]; simp
  have hoE : o ∉ E := by
    intro h
    rw [hE, Finset.mem_image] at h
    obtain ⟨i, -, hi⟩ := h
    obtain ⟨j, hj⟩ : ∃ j : Fin ℓ, j ≠ i := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
    have := congrFun hi j
    simp [hj, ho] at this
  have hsum : o = ∑ i : Fin ℓ, (Pi.single i (1 : K) : Fin ℓ → K) := by
    have := Finset.univ_sum_single o
    rw [← this]
  refine ⟨insert o E, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hoE, hEcard]; omega
  · intro S hSV hScard
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [Subtype.range_coe_subtype]
      have hspan : ∀ i : Fin ℓ, (Pi.single i (1 : K) : Fin ℓ → K) ∈ Submodule.span K (S : Set (Fin ℓ → K)) := by
        by_cases hall : ∀ i : Fin ℓ, (Pi.single i (1 : K) : Fin ℓ → K) ∈ S
        · exact fun i => Submodule.subset_span (hall i)
        · simp only [not_forall] at hall
          obtain ⟨j, hj⟩ := hall
          have hjV : (Pi.single j (1 : K) : Fin ℓ → K) ∈ insert o E :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          have hsub : S ⊆ (insert o E).erase (Pi.single j (1 : K)) := by
            intro x hx
            rw [Finset.mem_erase]
            exact ⟨fun h => hj (h ▸ hx), hSV hx⟩
          have hSeq : S = (insert o E).erase (Pi.single j (1 : K)) := by
            apply Finset.eq_of_subset_of_card_le hsub
            rw [Finset.card_erase_of_mem hjV, Finset.card_insert_of_notMem hoE, hEcard, hScard]
            omega
          have hoS : o ∈ S := by
            rw [hSeq, Finset.mem_erase]
            refine ⟨fun h => hoE ?_, Finset.mem_insert_self _ _⟩
            rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          have hiS : ∀ i : Fin ℓ, i ≠ j → (Pi.single i (1 : K) : Fin ℓ → K) ∈ S := by
            intro i hij
            rw [hSeq, Finset.mem_erase]
            exact ⟨fun h => hij (hinj h),
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
          intro i
          by_cases hij : i = j
          · subst hij
            have heq : (Pi.single i (1 : K) : Fin ℓ → K)
                = o - ∑ k ∈ Finset.univ.erase i, (Pi.single k (1 : K) : Fin ℓ → K) := by
              rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
              simp
            rw [heq]
            apply Submodule.sub_mem _ (Submodule.subset_span hoS)
            apply Submodule.sum_mem
            intro k hk
            exact Submodule.subset_span (hiS k (Finset.ne_of_mem_erase hk))
          · exact Submodule.subset_span (hiS i hij)
      rw [← (Pi.basisFun K (Fin ℓ)).span_eq]
      apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      simpa using hspan i
    · simp [hScard]

theorem OMA.solution : type_of% @OMA.S_mo_219608.main := by
  intro σ ℓ _ hℓ
  exact OMA.aux_219608 (GaloisField 2 σ) ℓ hℓ
