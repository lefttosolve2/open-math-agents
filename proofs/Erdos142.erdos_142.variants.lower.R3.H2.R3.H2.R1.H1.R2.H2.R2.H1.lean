import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R2_H2_R2
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

theorem m1_free_of_no_pos_ap {S : Finset ℕ} {k : ℕ}
    (hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hprog
  obtain ⟨a, d, hcardT, hterms⟩ := hprog
  by_cases hd : d = 0
  · have hsub : T ⊆ {a} := by
      intro x hx
      rw [hterms] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp [hd]
    have hs : T.Subsingleton := Set.subsingleton_of_subset_singleton hsub
    have hle : ENat.card T ≤ 1 :=
      (ENat.card_le_one_iff_subsingleton T).mpr ((Set.subsingleton_coe T).mpr hs)
    simpa only [hcardT] using hle
  · exfalso
    apply hf
    refine ⟨a, d, Nat.pos_of_ne_zero hd, ?_⟩
    intro i hi
    apply hT
    rw [hterms]
    refine ⟨i, ?_, ?_⟩
    · exact_mod_cast hi
    · simp
theorem m1_interval_card_le (k N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Erdos142.r k N := by
  classical
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,hS,hf,rfl⟩
  refine ⟨N,?_⟩
  rintro c ⟨T,hT,_,rfl⟩
  simpa using Finset.card_le_card hT

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R2_H2_R2.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall ?_⟩
  intro N
  obtain ⟨S, hS, hcard, hfree⟩ := addRothNumber_spec (Finset.Ico 1 (N + 1))
  have hSN : S ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨hlo, Nat.lt_succ_iff.mp hhi⟩
  have hcardN : S.card = rothNumberNat N := by
    simpa only [addRothNumber_Ico, Nat.add_sub_cancel] using hcard
  have hf : (S : Set ℕ).IsAPOfLengthFree 3 := by
    apply m1_free_of_no_pos_ap
    rintro ⟨a, d, hd, hAP⟩
    have ha : a ∈ S := by simpa only [zero_mul, add_zero] using hAP 0 (by decide)
    have hb : a + d ∈ S := by simpa only [one_mul] using hAP 1 (by decide)
    have hc : a + 2 * d ∈ S := hAP 2 (by decide)
    have h := hfree ha hb hc (by omega)
    omega
  have hc : rothNumberNat N ≤ Erdos142.r 3 N := by
    rw [← hcardN]
    exact m1_interval_card_le 3 N S hSN hf
  exact (Behrend.roth_lower_bound (N := N)).trans (Nat.cast_le.mpr hc)
