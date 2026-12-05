import OMAStatements.S_mse_22601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_22601.main := by
  intro G _ _ hG H K hH hK
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hG' : Nat.card G = 20 := by rw [Nat.card_eq_fintype_card, hG]
  have hpH : IsPGroup 5 H := IsPGroup.of_card (n := 1) (by rw [hH, pow_one])
  have hpK : IsPGroup 5 K := IsPGroup.of_card (n := 1) (by rw [hK, pow_one])
  obtain ⟨P, hP⟩ := hpH.exists_le_sylow
  obtain ⟨Q, hQ⟩ := hpK.exists_le_sylow
  have hn1 : Nat.card (Sylow 5 G) = 1 := by
    have h1 : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := by
      first
      | exact card_sylow_modEq_one 5 G
      | exact card_sylow_modEq_one
    have h2 : Nat.card (Sylow 5 G) ∣ 20 := by
      rw [← hG']
      exact P.card_dvd_index.trans (Subgroup.index_dvd_card (H := (P : Subgroup G)))
    have hm : Nat.card (Sylow 5 G) % 5 = 1 := h1
    have hle : Nat.card (Sylow 5 G) ≤ 20 := Nat.le_of_dvd (by norm_num) h2
    generalize Nat.card (Sylow 5 G) = n at hm h2 hle ⊢
    interval_cases n <;> omega
  have hPQ : P = Q := by
    have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp hn1).1
    exact Subsingleton.elim P Q
  have hcardP : Nat.card (P : Subgroup G) ≤ 5 := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (P.isPGroup' : IsPGroup 5 (P : Subgroup G))
    have hd : Nat.card (P : Subgroup G) ∣ 20 := by
      rw [← hG']
      exact Subgroup.card_subgroup_dvd_card _
    rw [hk] at hd ⊢
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k <;> norm_num
    · exfalso
      have h25 : 5 ^ 2 ∣ 5 ^ k := pow_dvd_pow 5 hk2
      have := h25.trans hd
      norm_num at this
  have e1 : H = P := Subgroup.eq_of_le_of_card_ge hP (by rw [hH]; exact hcardP)
  have e2 : K = Q := Subgroup.eq_of_le_of_card_ge hQ (by rw [hK, ← hPQ]; exact hcardP)
  rw [e1, e2, hPQ]
