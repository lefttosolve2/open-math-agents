import OMAStatements.S_mo_351421

open Finset

namespace OMA.P_mo_351421

theorem pair_card {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    ({S, Sᶜ} : Finset (Finset (Fin n))).card = 2 := by
  apply card_pair
  intro h
  have x : Fin n := ⟨0, by omega⟩
  have h1 : x ∈ S ↔ x ∈ Sᶜ := by rw [← h]
  rw [mem_compl] at h1
  tauto

theorem fiber {n : ℕ} (B : Finset (Finset (Fin n))) (hB : ∀ S ∈ B, Sᶜ ∈ B)
    (S : Finset (Fin n)) (hS : S ∈ B) :
    B.filter (fun T => ({T, Tᶜ} : Finset (Finset (Fin n))) = {S, Sᶜ}) = {S, Sᶜ} := by
  ext T
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    have : T ∈ ({S, Sᶜ} : Finset (Finset (Fin n))) := by rw [← h]; simp
    simpa using this
  · rintro (rfl | rfl)
    · exact ⟨hS, rfl⟩
    · exact ⟨hB _ hS, by rw [compl_compl, pair_comm]⟩

end OMA.P_mo_351421

theorem OMA.solution : type_of% @OMA.S_mo_351421.main := by
  intro n hn
  set B : Finset (Finset (Fin n)) :=
    univ.filter fun S : Finset (Fin n) => 2 ≤ S.card ∧ 2 ≤ Sᶜ.card with hBdef
  have hcompl : ∀ S : Finset (Fin n), Sᶜ.card = n - S.card := by
    intro S
    rw [card_compl, Fintype.card_fin]
  have hBc : ∀ S ∈ B, Sᶜ ∈ B := by
    intro S hS
    simp only [hBdef, mem_filter, mem_univ, true_and, compl_compl] at hS ⊢
    exact ⟨hS.2, hS.1⟩
  have h2 : B.card = 2 * (OMA.S_mo_351421.I n).card := by
    have hI : OMA.S_mo_351421.I n =
        B.image (fun S => ({S, Sᶜ} : Finset (Finset (Fin n)))) := rfl
    rw [hI, card_eq_sum_card_image (fun S => ({S, Sᶜ} : Finset (Finset (Fin n)))) B]
    rw [sum_congr rfl (g := fun _ => 2)]
    · rw [sum_const, smul_eq_mul, mul_comm]
    · intro a ha
      obtain ⟨S, hS, rfl⟩ := mem_image.1 ha
      rw [OMA.P_mo_351421.fiber B hBc S hS, OMA.P_mo_351421.pair_card (by omega) S]
  have hfib : ∀ k, (univ.filter fun S : Finset (Fin n) => S.card = k).card = n.choose k := by
    intro k
    have : (univ.filter fun S : Finset (Fin n) => S.card = k) = powersetCard k univ := by
      ext S
      simp
    rw [this, card_powersetCard, card_univ, Fintype.card_fin]
  have hneg : (univ.filter fun S : Finset (Fin n) =>
      ¬ (2 ≤ S.card ∧ 2 ≤ Sᶜ.card)).card = 2 * n + 2 := by
    rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := ({0, 1, n - 1, n} : Finset ℕ))]
    · have hk : ∀ k ∈ ({0, 1, n - 1, n} : Finset ℕ),
          ((univ.filter fun S : Finset (Fin n) => ¬ (2 ≤ S.card ∧ 2 ≤ Sᶜ.card)).filter
            fun S => S.card = k).card = n.choose k := by
        intro k hk
        rw [← hfib k]
        congr 1
        ext S
        simp only [mem_filter, mem_univ, true_and, hcompl]
        simp only [mem_insert, mem_singleton] at hk
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨by omega, h⟩
      rw [sum_congr rfl hk]
      rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
        sum_insert (by simp only [mem_insert, mem_singleton]; omega),
        sum_insert (by simp only [mem_insert, mem_singleton]; omega), sum_singleton]
      rw [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
        Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
      omega
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hcompl] at hS
      have hle : S.card ≤ n := by
        have := Finset.card_le_univ S
        rwa [Fintype.card_fin] at this
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
    (fun S : Finset (Fin n) => 2 ≤ S.card ∧ 2 ≤ Sᶜ.card)
  rw [← hBdef, hneg, card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega
