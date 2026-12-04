import OMAReductions.R_arxiv_2611_17855_R1_H2_R1

open OMA.S_arxiv_2611_17855

lemma OMA.fin3_pigeon_aux (x i y y' : Fin 3) (hxi : x ≠ i) (h1 : y ≠ x) (h2 : y ≠ i)
    (h3 : y' ≠ x) (h4 : y' ≠ i) : y = y' := by
  have e0 : x.val ≠ i.val := fun h => hxi (Fin.ext h)
  have e1 : y.val ≠ x.val := fun h => h1 (Fin.ext h)
  have e2 : y.val ≠ i.val := fun h => h2 (Fin.ext h)
  have e3 : y'.val ≠ x.val := fun h => h3 (Fin.ext h)
  have e4 : y'.val ≠ i.val := fun h => h4 (Fin.ext h)
  apply Fin.ext
  have hx := x.isLt
  have hi := i.isLt
  have hy := y.isLt
  have hy' := y'.isLt
  omega

theorem OMA.solution : OMA.R_arxiv_2611_17855_R1_H2_R1.H1 := by
  intro A hA
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨σ, hσ⟩
  · simp
  have key : ∀ τ ∈ A.erase σ, ∃ i : Fin 3, ∀ j, τ j = σ j ↔ j = i := by
    intro τ hτ
    obtain ⟨hne, hτA⟩ := Finset.mem_erase.mp hτ
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hA τ hτA σ hσ hne)
    refine ⟨i, fun j => ?_⟩
    have hj := Finset.ext_iff.mp hi j
    simpa using hj
  choose! f hf using key
  have hinj : Set.InjOn f (A.erase σ : Set (Equiv.Perm (Fin 3))) := by
    intro τ hτ τ' hτ' hff
    have h1 := hf τ hτ
    have h2 := hf τ' hτ'
    rw [← hff] at h2
    apply Equiv.ext
    intro x
    by_cases hx : x = f τ
    · rw [(h1 x).mpr hx, (h2 x).mpr hx]
    · have a1 : τ x ≠ σ x := fun h => hx ((h1 x).mp h)
      have a2 : τ' x ≠ σ x := fun h => hx ((h2 x).mp h)
      have b1 : τ x ≠ σ (f τ) := by
        intro h
        have e : τ (f τ) = σ (f τ) := (h1 _).mpr rfl
        exact hx (τ.injective (h.trans e.symm))
      have b2 : τ' x ≠ σ (f τ) := by
        intro h
        have e : τ' (f τ) = σ (f τ) := (h2 _).mpr rfl
        exact hx (τ'.injective (h.trans e.symm))
      have hyy := OMA.fin3_pigeon_aux x (f τ) (σ.symm (τ x)) (σ.symm (τ' x)) hx
        (fun h => a1 ((Equiv.symm_apply_eq σ).mp h))
        (fun h => b1 ((Equiv.symm_apply_eq σ).mp h))
        (fun h => a2 ((Equiv.symm_apply_eq σ).mp h))
        (fun h => b2 ((Equiv.symm_apply_eq σ).mp h))
      exact σ.symm.injective hyy
  have hcard : (A.erase σ).card ≤ 3 := by
    have hle := Finset.card_le_card_of_injOn f
      (s := A.erase σ) (t := (Finset.univ : Finset (Fin 3)))
      (fun τ _ => Finset.mem_coe.mpr (Finset.mem_univ (f τ))) hinj
    simpa using hle
  have herase := Finset.card_erase_of_mem hσ
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨σ, hσ⟩
  have h17 : (3 : ℕ) ^ 2 + 8 = 17 := by norm_num
  rw [h17]
  omega
