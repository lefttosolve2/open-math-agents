import OMAStatements.S_mo_287565
import Mathlib

open OMA.S_mo_287565

theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  intro n hn G _ _ M x hM
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin n × Fin n → G, ∀ p, f p = x p.2 - x p.1 := ⟨_, fun _ => rfl⟩
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      f p ∈ (Finset.univ : Finset G).erase 0 := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [Finset.mem_erase, hf]
    refine ⟨fun h => hp.2.2 ?_, Finset.mem_univ _⟩
    exact (x.injective (sub_eq_zero.1 h)).symm
  have htne : ((Finset.univ : Finset G).erase 0).Nonempty := by
    refine ⟨f (⟨0, by omega⟩, ⟨1, by omega⟩), hmaps _ ?_⟩
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    intro h
    have := congrArg Fin.val h
    simp at this
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image ((Finset.univ : Finset G).erase 0)
    (fun y => (((Finset.univ : Finset (Fin n)).offDiag).filter (fun p => f p = y)).card) htne
  have ht0 : t ≠ 0 := (Finset.mem_erase.1 ht).1
  refine ⟨t, ((Finset.univ : Finset (Fin n)).offDiag).filter (fun p => f p = t), ht0, ?_, ?_, ?_⟩
  · intro p hp
    have h1 : f p = t := (Finset.mem_filter.1 hp).2
    rw [hf] at h1
    rw [← h1]
    abel
  · have hP : ∀ p ∈ ((Finset.univ : Finset (Fin n)).offDiag).filter (fun p => f p = t),
        x p.2 = x p.1 + t ∧ p.1 ≠ p.2 := by
      intro p hp
      have h1 : f p = t := (Finset.mem_filter.1 hp).2
      rw [hf] at h1
      refine ⟨by rw [← h1]; abel, ?_⟩
      exact (Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1).2.2
    refine ⟨?_, ?_, fun p hp => (hP p hp).2, ?_⟩
    · intro p hp q hq hpq
      have h1 := (hP p hp).1
      have h2 := (hP q hq).1
      have h3 : p.1 = q.1 := hpq
      have h4 : x p.2 = x q.2 := by rw [h1, h2, h3]
      exact Prod.ext h3 (x.injective h4)
    · intro p hp q hq hpq
      have h1 := (hP p hp).1
      have h2 := (hP q hq).1
      have h3 : p.2 = q.2 := hpq
      have h4 : x p.1 = x q.1 := by
        have h5 : x p.1 + t = x q.1 + t := by rw [← h1, ← h2, h3]
        exact add_right_cancel h5
      exact Prod.ext (x.injective h4) h3
    · intro p hp q hq
      apply hM
      rw [(hP p hp).1, (hP q hq).1]
      abel
  · have hcard : ((Finset.univ : Finset (Fin n)).offDiag).card = n * (n - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f)
      (s := (Finset.univ : Finset (Fin n)).offDiag)
      (t := (Finset.univ : Finset G).erase 0) hmaps
    have hle : ∑ b ∈ (Finset.univ : Finset G).erase 0,
        (((Finset.univ : Finset (Fin n)).offDiag).filter (fun p => f p = b)).card
        ≤ ((Finset.univ : Finset G).erase 0).card
          • (((Finset.univ : Finset (Fin n)).offDiag).filter (fun p => f p = t)).card :=
      Finset.sum_le_card_nsmul _ _ _ fun b hb => htmax b hb
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, smul_eq_mul] at hle
    rw [← hcard, hsum]
    exact hle
