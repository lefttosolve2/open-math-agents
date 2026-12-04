import OMAStatements.S_mo_237441
namespace OMA.X_mo_237441
open OMA.S_mo_237441 Finset

theorem card4 {T : Type*} [Fintype T] (P : T → T → T → T → Prop)
    [∀ a b c d, Decidable (P a b c d)] :
    Nat.card {f : Fin 4 → T // P (f 0) (f 1) (f 2) (f 3)} =
      ∑ a, ∑ b, ∑ c, ∑ d, if P a b c d then 1 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card]
  let e : (Fin 4 → T) ≃ T × T × T × T :=
    { toFun := fun f => (f 0, f 1, f 2, f 3)
      invFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun x => rfl }
  rw [Fintype.card_congr (e.subtypeEquiv (p := fun f => P (f 0) (f 1) (f 2) (f 3))
      (q := fun x => P x.1 x.2.1 x.2.2.1 x.2.2.2) (fun f => Iff.rfl))]
  rw [Fintype.card_subtype, card_filter]
  simp only [Fintype.sum_prod_type]

theorem count_ne {T : Type*} [Fintype T] [DecidableEq T] (a b : T) :
    (∑ c, if a ≠ c ∧ b ≠ c then 1 else 0 : ℕ) =
      if a = b then Fintype.card T - 1 else Fintype.card T - 2 := by
  rw [← card_filter]
  have : (univ.filter fun c => a ≠ c ∧ b ≠ c) = (univ.erase a).erase b := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h2, Ne.symm h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h2, Ne.symm h1⟩
  rw [this]
  split_ifs with h
  · subst h
    rw [erase_eq_of_notMem (by simp), card_erase_of_mem (mem_univ _), card_univ]
  · rw [card_erase_of_mem (by simp [Ne.symm h]), card_erase_of_mem (mem_univ _), card_univ]
    omega

theorem square_count {T : Type*} [Fintype T] [DecidableEq T] (d : ℕ)
    (hT : Fintype.card T = d + 2) :
    Nat.card {f : Fin 4 → T // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
      (d + 2) * ((d + 1) ^ 2 + (d + 1) * d ^ 2) := by
  rw [card4 (fun a b c e => a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e)]
  have h1 : ∀ a b : T, (∑ c, ∑ e, if a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e then 1 else 0 : ℕ) =
      if a = b then (d + 1) ^ 2 else d ^ 2 := by
    intro a b
    have : ∀ c e : T, (if a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e then 1 else 0 : ℕ) =
        (if a ≠ c ∧ b ≠ c then 1 else 0) * (if a ≠ e ∧ b ≠ e then 1 else 0) := by
      intro c e
      by_cases h1 : a ≠ c <;> by_cases h2 : a ≠ e <;> by_cases h3 : b ≠ c <;>
        by_cases h4 : b ≠ e <;> simp [h1, h2, h3, h4]
    simp only [this]
    rw [← sum_mul_sum, count_ne, hT]
    have e1 : d + 2 - 1 = d + 1 := by omega
    have e2 : d + 2 - 2 = d := by omega
    rw [e1, e2]
    split_ifs <;> ring
  simp only [h1]
  have h2 : ∀ a : T, (∑ b : T, if a = b then (d + 1) ^ 2 else d ^ 2) =
      (d + 1) ^ 2 + (d + 1) * d ^ 2 := by
    intro a
    rw [sum_ite, sum_const, sum_const, filter_eq, if_pos (mem_univ _), card_singleton,
      filter_ne, card_erase_of_mem (mem_univ _), card_univ, hT]
    simp
  simp only [h2, sum_const, card_univ, hT, smul_eq_mul]

theorem H_closed (N : ℕ) :
    ∑ i ∈ range N, i * ∑ j ∈ range i, j = 2 * N.choose 3 + 3 * N.choose 4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have hS : ∑ j ∈ range N, j = N.choose 2 := by
      have h1 := sum_range_id_mul_two N
      have h2 : N.choose 2 * 2 = N * (N - 1) := by
        have := Nat.choose_succ_right_eq N 1
        simpa using this
      exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) (h1.trans h2.symm)
    rw [hS, Nat.choose_succ_succ N 2, Nat.choose_succ_succ N 3]
    have h3 := Nat.choose_succ_right_eq N 2
    rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N <;> simp [Nat.choose_eq_zero_of_lt]
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      rw [show M + 2 - 2 = M by omega] at h3
      nlinarith [h3]

theorem round_fin (N : ℕ) :
    (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ e : Fin N,
      if a < b ∧ c < e ∧ a < c then 1 else 0 : ℕ) = ∑ i ∈ range N, i * ∑ j ∈ range i, j := by
  have step1 : ∀ a : Fin N, (∑ b : Fin N, ∑ c : Fin N, ∑ e : Fin N,
      if a < b ∧ c < e ∧ a < c then 1 else 0 : ℕ) =
      ∑ c : Fin N, if a < c then (N - 1 - (a : ℕ)) * (N - 1 - (c : ℕ)) else 0 := by
    intro a
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    have : ∀ b e : Fin N, (if a < b ∧ c < e ∧ a < c then 1 else 0 : ℕ) =
        if a < c then (if a < b then 1 else 0) * (if c < e then 1 else 0) else 0 := by
      intro b e
      by_cases h1 : a < b <;> by_cases h2 : c < e <;> by_cases h3 : a < c <;> simp [h1, h2, h3]
    simp only [this]
    split_ifs with h
    · rw [← sum_mul_sum, ← card_filter, ← card_filter]
      have hf : ∀ x : Fin N, (univ.filter fun y => x < y) = Ioi x := by
        intro x; ext y; simp
      rw [hf, hf, Fin.card_Ioi, Fin.card_Ioi]
    · simp
  simp only [step1]
  have step2 : (∑ a : Fin N, ∑ c : Fin N,
      if a < c then (N - 1 - (a : ℕ)) * (N - 1 - (c : ℕ)) else 0) =
      ∑ a : Fin N, ∑ c : Fin N, if c < a then (a : ℕ) * c else 0 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    apply sum_congr rfl
    intro a _
    rw [← Equiv.sum_comp Fin.revPerm]
    apply sum_congr rfl
    intro c _
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev, Fin.val_rev]
    have ha := a.2
    have hc := c.2
    split_ifs
    · congr 1 <;> omega
    · rfl
  rw [step2]
  have step3 : (∑ i ∈ range N, ∑ j ∈ range N, if j < i then i * j else 0) =
      ∑ a : Fin N, ∑ c : Fin N, if c < a then (a : ℕ) * c else 0 := by
    rw [Finset.sum_range]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_range]
    apply sum_congr rfl
    intro c _
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.lt_def.mpr h1) h2
    · exact absurd (Fin.lt_def.mp h2) h1
    · rfl
  rw [← step3]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter, mul_sum]
  congr 1
  ext j
  simp only [mem_filter, mem_range] at hi ⊢
  omega

theorem round_count {T : Type*} [Fintype T] (k : T → ℕ) (hk : Function.Injective k) (N : ℕ)
    (hT : Fintype.card T = N) :
    Nat.card {f : Fin 4 → T // k (f 0) < k (f 1) ∧ k (f 2) < k (f 3) ∧ k (f 0) < k (f 2)} =
      ∑ i ∈ range N, i * ∑ j ∈ range i, j := by
  classical
  letI : LinearOrder T := LinearOrder.lift' k hk
  let e : T ≃o Fin N := (Fintype.orderIsoFinOfCardEq T hT).symm
  have : Nat.card {f : Fin 4 → T // k (f 0) < k (f 1) ∧ k (f 2) < k (f 3) ∧ k (f 0) < k (f 2)} =
      Nat.card {g : Fin 4 → Fin N // g 0 < g 1 ∧ g 2 < g 3 ∧ g 0 < g 2} := by
    apply Nat.card_congr
    refine (Equiv.arrowCongr (Equiv.refl _) e.toEquiv).subtypeEquiv ?_
    intro f
    change (f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2) ↔ (e (f 0) < e (f 1) ∧ e (f 2) < e (f 3) ∧ e (f 0) < e (f 2))
    simp only [OrderIso.lt_iff_lt]
  rw [this, card4 (fun a b c d => a < b ∧ c < d ∧ a < c), round_fin]

theorem sq_closed (d : ℕ) : (d + 2) * ((d + 1) ^ 2 + (d + 1) * d ^ 2) =
    2 * (d + 2).choose 2 + 12 * (d + 2).choose 3 + 24 * (d + 2).choose 4 := by
  rcases d with _ | e
  · decide
  · have h2 : (e + 3).choose 2 * 2 = (e + 3) * (e + 2) := by
      have := Nat.choose_succ_right_eq (e + 3) 1
      simpa using this
    have h3 : (e + 3).choose 3 * 3 = (e + 3).choose 2 * (e + 1) := by
      have := Nat.choose_succ_right_eq (e + 3) 2
      simpa using this
    have h4 : (e + 3).choose 4 * 4 = (e + 3).choose 3 * e := by
      have := Nat.choose_succ_right_eq (e + 3) 3
      simpa using this
    zify at h2 h3 h4 ⊢
    linear_combination (-6 : ℤ) * h4 + (-(4 + 2 * (e : ℤ))) * h3 +
      (-((e : ℤ) ^ 2 + 3 * e + 3)) * h2

end OMA.X_mo_237441

open OMA.X_mo_237441 OMA.S_mo_237441 in
theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  intro m d _ key hkey
  classical
  have hLC : ∀ S : Support m d, Fintype.card (LocalCircuit d S.val) = d + 2 := by
    intro S
    rw [Fintype.card_of_subtype (S.val.powersetCard (d + 1))
      (fun U => by rw [Finset.mem_powersetCard]), Finset.card_powersetCard, S.2]
    exact Nat.choose_succ_self_right (d + 1)
  have hSupp : Fintype.card (Support m d) = m.choose (d + 2) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  constructor
  · rw [Nat.card_sigma]
    simp only [fun S => square_count d (hLC S)]
    rw [Finset.sum_const, Finset.card_univ, hSupp, smul_eq_mul, sq_closed]
  · rw [Nat.card_sigma]
    have hk : ∀ S : Support m d, Function.Injective (fun U : LocalCircuit d S.val => key U.val) :=
      fun S U V h => Subtype.ext (hkey h)
    simp only [fun S => round_count _ (hk S) _ (hLC S), H_closed]
    rw [Finset.sum_const, Finset.card_univ, hSupp, smul_eq_mul]
