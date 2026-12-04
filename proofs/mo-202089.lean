import OMAStatements.S_mo_202089
import Mathlib

open Finset in
theorem OMA.notcontains_excludes {m n : ℕ} (s t : ℕ) (B : Fin n → Finset (Fin m))
    (h : ¬ OMA.S_mo_202089.contains s t B) : OMA.S_mo_202089.excludes s t B := by
  intro R hR
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨C, hC, hCc⟩ := Finset.exists_subset_card_eq hc
  apply h
  refine ⟨R, C, hR, hCc, ?_⟩
  intro j hj
  have := hC hj
  simp only [Finset.mem_filter] at this
  exact this.2

open Finset in
theorem OMA.contains_not_excludes {m n : ℕ} (s t : ℕ) (B : Fin n → Finset (Fin m))
    (h : OMA.S_mo_202089.contains s t B) : ¬ OMA.S_mo_202089.excludes s t B := by
  obtain ⟨R, C, hR, hC, hj⟩ := h
  intro he
  have h1 := he R hR
  have h2 : C ⊆ univ.filter fun j => R ⊆ B j := by
    intro j hjC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj j hjC
  have := Finset.card_le_card h2
  omega

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_202089.main := by
  intro m n s t hs ht
  have hB0 : OMA.S_mo_202089.excludes s t (fun _ : Fin n => (∅ : Finset (Fin m))) := by
    intro R hR
    have : (univ.filter fun j : Fin n => R ⊆ (∅ : Finset (Fin m))) = ∅ := by
      apply Finset.filter_false_of_mem
      intro j _ hsub
      rw [Finset.subset_empty] at hsub
      subst hsub
      simp at hR
      omega
    rw [this]
    simpa using ht
  constructor
  · intro k
    constructor
    · intro hk
      have hlt : ∀ B ∈ (univ : Finset (Fin n → Finset (Fin m))).filter
          (OMA.S_mo_202089.excludes s t), OMA.S_mo_202089.occupied B < k := by
        intro B hB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
        by_contra hc
        rw [not_lt] at hc
        exact OMA.contains_not_excludes s t B (hk B hc) hB
      have hk0 : 0 < k := by
        have := hlt (fun _ => ∅) (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hB0)
        omega
      unfold OMA.S_mo_202089.threshold
      have : ((univ : Finset (Fin n → Finset (Fin m))).filter
          (OMA.S_mo_202089.excludes s t)).sup OMA.S_mo_202089.occupied < k :=
        (Finset.sup_lt_iff (by simpa using hk0)).2 hlt
      omega
    · intro hk B hB
      by_contra hc
      have he := OMA.notcontains_excludes s t B hc
      have hmem : B ∈ (univ : Finset (Fin n → Finset (Fin m))).filter
          (OMA.S_mo_202089.excludes s t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact he
      have := Finset.le_sup (f := OMA.S_mo_202089.occupied) hmem
      unfold OMA.S_mo_202089.threshold at hk
      omega
  · intro B hB
    by_contra hc
    have he := OMA.notcontains_excludes s t B hc
    have key : ∑ j, (B j).card.choose s
        = ∑ R ∈ (univ : Finset (Fin m)).powersetCard s,
            (univ.filter fun j => R ⊆ B j).card := by
      have h1 : ∀ j, (B j).card.choose s
          = ∑ R ∈ (univ : Finset (Fin m)).powersetCard s, if R ⊆ B j then 1 else 0 := by
        intro j
        rw [← Finset.card_powersetCard, Finset.sum_boole, Nat.cast_id]
        congr 1
        ext R
        simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
        tauto
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro R _
      rw [Finset.sum_boole, Nat.cast_id]
    have hle : ∑ R ∈ (univ : Finset (Fin m)).powersetCard s,
            (univ.filter fun j => R ⊆ B j).card
          ≤ ((univ : Finset (Fin m)).powersetCard s).card * (t - 1) := by
      rw [← smul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro R hR
      rw [Finset.mem_powersetCard] at hR
      have := he R hR.2
      omega
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
    omega
