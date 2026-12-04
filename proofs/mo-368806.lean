import OMAStatements.S_mo_368806

namespace OMA.P_mo_368806

open OMA.S_mo_368806 Finset

private lemma alt_sum_nonempty_powerset {α : Type*} [DecidableEq α] (M : Finset α) :
    (∑ S ∈ M.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (S.card + 1)) =
      if M.Nonempty then 1 else 0 := by
  by_cases hM : M.Nonempty
  · rw [if_pos hM]
    have hfull : ∑ S ∈ M.powerset, (-1 : ℝ) ^ S.card = 0 := by
      have hbin : ∑ S ∈ M.powerset, (-1 : ℝ) ^ S.card * (1 : ℝ) ^ (M.card - S.card) =
          ((-1 : ℝ) + 1) ^ M.card := by
        have h := Finset.sum_powerset_apply_card (x := M)
          (f := fun k => (-1 : ℝ) ^ k * (1 : ℝ) ^ (M.card - k))
        rw [h]
        have h2 := add_pow (-1 : ℝ) 1 M.card
        rw [h2]
        refine Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; ring
      simp only [one_pow, mul_one, neg_add_cancel] at hbin
      rw [hbin, zero_pow (Finset.card_pos.mpr hM).ne']
    have hsplit : ∑ S ∈ M.powerset, (-1 : ℝ) ^ S.card =
        (-1 : ℝ) ^ (∅ : Finset α).card +
        ∑ S ∈ M.powerset.filter (·.Nonempty), (-1 : ℝ) ^ S.card := by
      have herase : M.powerset.erase ∅ = M.powerset.filter (·.Nonempty) := by
        ext S
        simp [Finset.nonempty_iff_ne_empty, and_comm]
      rw [← herase]
      exact (Finset.add_sum_erase _ (fun S : Finset α => (-1 : ℝ) ^ S.card)
        (Finset.empty_mem_powerset M)).symm
    have hneg : ∑ S ∈ M.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (S.card + 1) =
        -(∑ S ∈ M.powerset.filter (·.Nonempty), (-1 : ℝ) ^ S.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => by rw [pow_succ]; ring
    simp only [Finset.card_empty, pow_zero] at hsplit
    linarith
  · rw [if_neg hM]
    have hMe : M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM
    subst hMe
    simp [Finset.filter_singleton]

theorem solution :
    ∀ {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ),
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
      ∀ (n l : ℕ) (w : Fin l → A),
        (∑ x ∈ univ.filter (fun x : Fin n → A =>
          ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i),
          ∏ j, p (x j)) =
        ∑ S ∈ (starts n l).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a := by
  intro A _ _ p _ _ n l w
  let M : (Fin n → A) → Finset ℕ := fun x =>
    (starts n l).filter fun k => ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i
  have hL : (∑ x ∈ univ.filter (fun x : Fin n → A =>
      ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i),
      ∏ j, p (x j)) =
      ∑ x : Fin n → A,
        (∑ S ∈ (M x).powerset.filter (·.Nonempty), (-1 : ℝ) ^ (S.card + 1)) * ∏ j, p (x j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [alt_sum_nonempty_powerset]
    have hiff : (∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i) ↔
        (M x).Nonempty := by
      simp [M, Finset.Nonempty]
    by_cases h : (M x).Nonempty
    · rw [if_pos (hiff.mpr h), if_pos h, one_mul]
    · rw [if_neg (mt hiff.mp h), if_neg h, zero_mul]
  rw [hL]
  have hinner : ∀ x : Fin n → A,
      (∑ S ∈ (M x).powerset.filter (·.Nonempty), (-1 : ℝ) ^ (S.card + 1)) * ∏ j, p (x j) =
      ∑ S ∈ (starts n l).powerset.filter (·.Nonempty),
        if S ⊆ M x then (-1 : ℝ) ^ (S.card + 1) * ∏ j, p (x j) else 0 := by
    intro x
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hSM, hne⟩
      exact ⟨⟨hSM.trans (Finset.filter_subset _ _), hne⟩, hSM⟩
    · rintro ⟨⟨_, hne⟩, hSM⟩
      exact ⟨hSM, hne⟩
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS_sub : S ⊆ starts n l := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hfilt : (univ.filter fun x : Fin n → A => S ⊆ M x) =
      Fintype.piFinset (allowed w S) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allowed, M,
      Finset.subset_iff]
    constructor
    · intro h j k hk i hik
      exact (h hk).2 j i hik
    · intro h k hk
      exact ⟨hS_sub hk, fun j i hik => h j k hk i hik⟩
  rw [hfilt]
  exact (Finset.prod_univ_sum (t := allowed w S) (f := fun _ a => p a)).symm

end OMA.P_mo_368806

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := OMA.P_mo_368806.solution
