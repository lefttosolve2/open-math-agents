import OMAStatements.S_oeis_a268633

open OMA.S_oeis_a268633 PowerSeries Finset

namespace A268633Proof

abbrev Row := Fin 2 → Fin 3

def hSum (r : Row) : ℕ := if (r 0 : ℕ) + (r 1 : ℕ) = 2 then 1 else 0

def vSum (r₁ r₂ : Row) : ℕ :=
  (if (r₁ 0 : ℕ) + (r₂ 0 : ℕ) = 2 then 1 else 0) +
  (if (r₁ 1 : ℕ) + (r₂ 1 : ℕ) = 2 then 1 else 0)

def dp (m : ℕ) (r : Row) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin (m + 1) → Row =>
    pairsTotallingTwo m x = k ∧ x (Fin.last m) = r).card

lemma a_succ_eq_sum_dp (m : ℕ) : a (m + 1) = ∑ r : Row, dp m r 1 := by
  rw [a, Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Row => x (Fin.last m))
    (t := (Finset.univ : Finset Row)) (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [dp, Finset.filter_filter]

private def snocRow {m : ℕ} (init : Fin (m + 1) → Row) (last : Row) : Fin (m + 2) → Row :=
  fun i => if h : i.val < m + 1 then init ⟨i.val, h⟩ else last

private lemma snocRow_castSucc {m : ℕ} (init : Fin (m + 1) → Row) (last : Row) (i : Fin (m + 1)) :
    snocRow init last i.castSucc = init i := by
  simp [snocRow, i.isLt]

private lemma snocRow_last {m : ℕ} (init : Fin (m + 1) → Row) (last : Row) :
    snocRow init last (Fin.last (m + 1)) = last := by
  simp [snocRow]

lemma pairs_snoc (m : ℕ) (init : Fin (m + 1) → Row) (last : Row) :
    pairsTotallingTwo (m + 1) (snocRow init last) =
      pairsTotallingTwo m init + vSum (init (Fin.last m)) last + hSum last := by
  unfold pairsTotallingTwo
  simp only [Finset.card_filter]
  have h1 : (∑ i : Fin (m + 2), if (snocRow init last i 0 : ℕ) + (snocRow init last i 1 : ℕ) = 2 then 1 else 0) =
      (∑ i : Fin (m + 1), if (init i 0 : ℕ) + (init i 1 : ℕ) = 2 then 1 else 0) + hSum last := by
    rw [Fin.sum_univ_castSucc, snocRow_last]
    simp [snocRow_castSucc, hSum]
  have h2 : (∑ p : Fin (m + 1) × Fin 2,
        if (snocRow init last p.1.castSucc p.2 : ℕ) + (snocRow init last p.1.succ p.2 : ℕ) = 2 then 1 else 0) =
      (∑ p : Fin m × Fin 2,
        if (init p.1.castSucc p.2 : ℕ) + (init p.1.succ p.2 : ℕ) = 2 then 1 else 0) +
      vSum (init (Fin.last m)) last := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hs : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [snocRow_castSucc, hs, snocRow_castSucc]
    · have hl : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      simp only [snocRow_castSucc, hl, snocRow_last, Fin.sum_univ_two]
      rfl
  rw [h1, h2]
  ring

private def snocEquiv (m : ℕ) : (Fin (m + 2) → Row) ≃ (Fin (m + 1) → Row) × Row where
  toFun x := (fun i => x i.castSucc, x (Fin.last (m + 1)))
  invFun p := snocRow p.1 p.2
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · dsimp only; rw [snocRow_last]
    · intro k; dsimp only; rw [snocRow_castSucc]
  right_inv p := by
    ext1
    · funext i; dsimp only; rw [snocRow_castSucc]
    · dsimp only; rw [snocRow_last]

lemma dp_step0 (m : ℕ) (r₂ : Row) :
    dp (m + 1) r₂ 0 = ∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 0 then dp m r₁ 0 else 0 := by
  have heq : dp (m + 1) r₂ 0 =
      (Finset.univ.filter fun init : Fin (m + 1) → Row =>
        pairsTotallingTwo m init = 0 ∧ vSum (init (Fin.last m)) r₂ + hSum r₂ = 0).card := by
    rw [dp]
    refine Finset.card_bij (fun x _ => (snocEquiv m x).1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxsnoc : snocRow (snocEquiv m x).1 (snocEquiv m x).2 = x := (snocEquiv m).left_inv x
      have hp := pairs_snoc m (snocEquiv m x).1 (snocEquiv m x).2
      rw [hxsnoc] at hp
      have hlast : (snocEquiv m x).2 = r₂ := hx.2
      rw [hlast] at hp
      exact ⟨by omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [hx₁.2, hx₂.2]
      · intro k; exact congrFun h k
    · intro init hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨snocRow init r₂, ⟨?_, snocRow_last _ _⟩, ?_⟩
      · rw [pairs_snoc]; omega
      · funext k; exact snocRow_castSucc init r₂ k
  rw [heq, Finset.card_eq_sum_card_fiberwise (f := fun init : Fin (m + 1) → Row => init (Fin.last m))
    (t := (Finset.univ : Finset Row)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.filter_filter]
  by_cases hv : vSum r₁ r₂ + hSum r₂ = 0
  · rw [if_pos hv, dp]
    congr 1
    ext init
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h0, _⟩, rfl⟩; exact ⟨h0, rfl⟩
    · rintro ⟨h0, rfl⟩; exact ⟨⟨h0, hv⟩, rfl⟩
  · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro init _ ⟨⟨_, hv'⟩, rfl⟩
    exact hv hv'

lemma dp_step1 (m : ℕ) (r₂ : Row) :
    dp (m + 1) r₂ 1 =
      ∑ r₁ : Row,
        ((if vSum r₁ r₂ + hSum r₂ = 0 then dp m r₁ 1 else 0) +
         (if vSum r₁ r₂ + hSum r₂ = 1 then dp m r₁ 0 else 0)) := by
  have heq : dp (m + 1) r₂ 1 =
      (Finset.univ.filter fun init : Fin (m + 1) → Row =>
        pairsTotallingTwo m init + vSum (init (Fin.last m)) r₂ + hSum r₂ = 1).card := by
    rw [dp]
    refine Finset.card_bij (fun x _ => (snocEquiv m x).1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hxsnoc : snocRow (snocEquiv m x).1 (snocEquiv m x).2 = x := (snocEquiv m).left_inv x
      have hp := pairs_snoc m (snocEquiv m x).1 (snocEquiv m x).2
      rw [hxsnoc] at hp
      have hlast : (snocEquiv m x).2 = r₂ := hx.2
      rw [hlast] at hp
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [hx₁.2, hx₂.2]
      · intro k; exact congrFun h k
    · intro init hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨snocRow init r₂, ⟨?_, snocRow_last _ _⟩, ?_⟩
      · rw [pairs_snoc]; exact hi
      · funext k; exact snocRow_castSucc init r₂ k
  rw [heq, Finset.card_eq_sum_card_fiberwise (f := fun init : Fin (m + 1) → Row => init (Fin.last m))
    (t := (Finset.univ : Finset Row)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.filter_filter]
  have hsplit : (Finset.univ.filter fun init : Fin (m + 1) → Row =>
      pairsTotallingTwo m init + vSum (init (Fin.last m)) r₂ + hSum r₂ = 1 ∧ init (Fin.last m) = r₁).card =
      (Finset.univ.filter fun init : Fin (m + 1) → Row =>
        pairsTotallingTwo m init = 1 ∧ init (Fin.last m) = r₁ ∧ vSum r₁ r₂ + hSum r₂ = 0).card +
      (Finset.univ.filter fun init : Fin (m + 1) → Row =>
        pairsTotallingTwo m init = 0 ∧ init (Fin.last m) = r₁ ∧ vSum r₁ r₂ + hSum r₂ = 1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext init
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hsum, rfl⟩
        by_cases hz : vSum (init (Fin.last m)) r₂ + hSum r₂ = 0
        · left; exact ⟨by omega, rfl, hz⟩
        · right
          have h1 : vSum (init (Fin.last m)) r₂ + hSum r₂ = 1 := by omega
          exact ⟨by omega, rfl, h1⟩
      · rintro (⟨h1, rfl, hv⟩ | ⟨h0, rfl, hv⟩) <;> exact ⟨by omega, rfl⟩
    · rw [Finset.disjoint_left]
      intro init hA hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
      omega
  rw [hsplit]
  congr 1
  · by_cases hv : vSum r₁ r₂ + hSum r₂ = 0
    · rw [if_pos hv, dp]
      congr 1
      ext init
      simp [hv]
    · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro init _ h; exact hv h.2.2
  · by_cases hv : vSum r₁ r₂ + hSum r₂ = 1
    · rw [if_pos hv, dp]
      congr 1
      ext init
      simp [hv]
    · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro init _ h; exact hv h.2.2

lemma c00_eq : ∀ r₂ : Row,
    (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 0 ∧ hSum r₁ = 0 then 1 else 0) =
      if hSum r₂ = 0 then 3 else 0 := by decide

lemma c01_eq : ∀ r₂ : Row,
    (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 0 ∧ hSum r₁ = 1 then 1 else 0) =
      if hSum r₂ = 0 then 1 else 0 := by decide

lemma c10_eq : ∀ r₂ : Row,
    (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 1 ∧ hSum r₁ = 0 then 1 else 0) = 2 := by decide

lemma sum_h0 : (∑ r : Row, if hSum r = 0 then 1 else 0) = 6 := by decide
lemma sum_h1 : (∑ r : Row, if hSum r = 1 then 1 else 0) = 3 := by decide
lemma hSum_zero_or_one : ∀ r : Row, hSum r = 0 ∨ hSum r = 1 := by decide

lemma dp_zero_val : ∀ (m : ℕ) (r : Row), dp m r 0 = if hSum r = 0 then 3 ^ m else 0
  | 0, r => by revert r; decide
  | m + 1, r₂ => by
    rw [dp_step0]
    have ih := fun r₁ => dp_zero_val m r₁
    simp_rw [ih]
    have hsum : (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 0 then (if hSum r₁ = 0 then 3 ^ m else 0) else 0) =
        3 ^ m * (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 0 ∧ hSum r₁ = 0 then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      split_ifs <;> simp_all
    rw [hsum, c00_eq r₂]
    rcases hSum_zero_or_one r₂ with h | h <;> simp [h, pow_succ]

lemma dp_one_one : ∀ r : Row, dp 1 r 1 = if hSum r = 0 then 3 else 2 := by
  intro r₂
  rw [dp_step1]
  have h00 : ∀ r₁ : Row, dp 0 r₁ 0 = if hSum r₁ = 0 then 1 else 0 := fun r₁ => by
    simpa using dp_zero_val 0 r₁
  have h01 : ∀ r₁ : Row, dp 0 r₁ 1 = if hSum r₁ = 1 then 1 else 0 := by decide
  simp_rw [h00, h01]
  have ha : (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 0 then (if hSum r₁ = 1 then 1 else 0) else 0) =
      if hSum r₂ = 0 then 1 else 0 := by
    rw [← c01_eq r₂]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    split_ifs <;> simp_all
  have hb : (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 1 then (if hSum r₁ = 0 then 1 else 0) else 0) = 2 := by
    trans (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 1 ∧ hSum r₁ = 0 then 1 else 0)
    · refine Finset.sum_congr rfl fun r₁ _ => ?_
      split_ifs <;> simp_all
    · exact c10_eq r₂
  rw [Finset.sum_add_distrib, ha, hb]
  rcases hSum_zero_or_one r₂ with h | h <;> simp [h]

lemma dp_one_ge2 : ∀ (m : ℕ) (r : Row),
    dp (m + 2) r 1 = if hSum r = 0 then 3 ^ m * (8 * (m + 2) + 1) else 2 * 3 ^ (m + 1)
  | 0, r₂ => by
    rw [dp_step1]
    have h10 : ∀ r₁ : Row, dp 1 r₁ 0 = if hSum r₁ = 0 then 3 else 0 := fun r₁ => by
      simpa using dp_zero_val 1 r₁
    simp_rw [dp_one_one, h10]
    have ha : (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 0 then (if hSum r₁ = 0 then 3 else 2) else 0) =
        3 * (if hSum r₂ = 0 then 3 else 0) + 2 * (if hSum r₂ = 0 then 1 else 0) := by
      rw [← c00_eq r₂, ← c01_eq r₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rcases hSum_zero_or_one r₁ with h | h <;> split_ifs <;> simp_all
    have hb : (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 1 then (if hSum r₁ = 0 then 3 else 0) else 0) =
        3 * 2 := by
      trans 3 * (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 1 ∧ hSum r₁ = 0 then 1 else 0)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        split_ifs <;> simp_all
      · rw [c10_eq r₂]
    rw [Finset.sum_add_distrib, ha, hb]
    rcases hSum_zero_or_one r₂ with h | h <;> simp [h]
  | m + 1, r₂ => by
    rw [dp_step1]
    have ih1 := fun r₁ => dp_one_ge2 m r₁
    have h0 := fun r₁ => dp_zero_val (m + 2) r₁
    simp_rw [ih1, h0]
    set A := 3 ^ m * (8 * (m + 2) + 1)
    set B := 2 * 3 ^ (m + 1)
    set C := 3 ^ (m + 2)
    have ha : (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 0 then (if hSum r₁ = 0 then A else B) else 0) =
        A * (if hSum r₂ = 0 then 3 else 0) + B * (if hSum r₂ = 0 then 1 else 0) := by
      rw [← c00_eq r₂, ← c01_eq r₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rcases hSum_zero_or_one r₁ with h | h <;> split_ifs <;> simp_all
    have hb : (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 1 then (if hSum r₁ = 0 then C else 0) else 0) =
        C * 2 := by
      trans C * (∑ r₁ : Row, if vSum r₁ r₂ + hSum r₂ = 1 ∧ hSum r₁ = 0 then 1 else 0)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        split_ifs <;> simp_all
      · rw [c10_eq r₂]
    rw [Finset.sum_add_distrib, ha, hb]
    dsimp only [A, B, C]
    rcases hSum_zero_or_one r₂ with h | h <;> simp [h] <;> ring

lemma a_closed_form (n : ℕ) (hn : 2 ≤ n) : a n = 8 * 3 ^ (n - 2) * (2 * n - 1) := by
  rcases n with _ | _ | _ | k
  · omega
  · omega
  · rw [a_succ_eq_sum_dp]
    simp_rw [dp_one_one]
    have hs : (∑ r : Row, if hSum r = 0 then 3 else 2) =
        3 * (∑ r : Row, if hSum r = 0 then 1 else 0) + 2 * (∑ r : Row, if hSum r = 1 then 1 else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases hSum_zero_or_one r with h | h <;> simp [h]
    rw [hs, sum_h0, sum_h1]
    norm_num
  · rw [a_succ_eq_sum_dp]
    simp_rw [dp_one_ge2]
    set A := 3 ^ k * (8 * (k + 2) + 1)
    set B := 2 * 3 ^ (k + 1)
    have hs : (∑ r : Row, if hSum r = 0 then A else B) =
        A * (∑ r : Row, if hSum r = 0 then 1 else 0) + B * (∑ r : Row, if hSum r = 1 then 1 else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases hSum_zero_or_one r with h | h <;> simp [h]
    rw [hs, sum_h0, sum_h1]
    dsimp only [A, B]
    rw [show k + 3 - 2 = k + 1 by omega, show 2 * (k + 3) - 1 = 2 * k + 5 by omega]
    ring

lemma a_one : a 1 = 3 := by
  rw [a_succ_eq_sum_dp]
  have h01 : ∀ r : Row, dp 0 r 1 = if hSum r = 1 then 1 else 0 := by decide
  simp_rw [h01]
  exact sum_h1

lemma a_rec (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = 6 * a (n - 1) - 9 * a (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h0 : a (k + 4) = 8 * (9 * 3 ^ k) * (2 * k + 7) := by
    rw [a_closed_form (k + 4) (by omega), show k + 4 - 2 = k + 2 by omega,
      show 2 * (k + 4) - 1 = 2 * k + 7 by omega, show (3 : ℕ) ^ (k + 2) = 9 * 3 ^ k by ring]
  have h1 : a (k + 3) = 8 * (3 * 3 ^ k) * (2 * k + 5) := by
    rw [a_closed_form (k + 3) (by omega), show k + 3 - 2 = k + 1 by omega,
      show 2 * (k + 3) - 1 = 2 * k + 5 by omega, show (3 : ℕ) ^ (k + 1) = 3 * 3 ^ k by ring]
  have h2 : a (k + 2) = 8 * 3 ^ k * (2 * k + 3) := by
    rw [a_closed_form (k + 2) (by omega), show k + 2 - 2 = k by omega,
      show 2 * (k + 2) - 1 = 2 * k + 3 by omega]
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, h0, h1, h2]
  push_cast
  ring

end A268633Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a268633.main := by
  refine ⟨A268633Proof.a_rec, ?_, A268633Proof.a_closed_form⟩
  set F := PowerSeries.mk (fun k => (a k : ℚ))
  have h_lhs : F * (1 - 3 * X : PowerSeries ℚ) ^ 2 =
      F - PowerSeries.C 6 * (X * F) + PowerSeries.C 9 * (X ^ 2 * F) := by
    rw [map_ofNat PowerSeries.C 6, map_ofNat PowerSeries.C 9]
    ring
  have h_rhs : 3 * X * (1 + X : PowerSeries ℚ) ^ 2 =
      PowerSeries.C 3 * X + PowerSeries.C 6 * X ^ 2 + PowerSeries.C 3 * X ^ 3 := by
    rw [map_ofNat PowerSeries.C 3, map_ofNat PowerSeries.C 6]
    ring
  rw [h_lhs, h_rhs]
  ext n
  have hcF : ∀ k, PowerSeries.coeff k F = (a k : ℚ) := fun k => PowerSeries.coeff_mk k _
  have hX_mul : ∀ (g : PowerSeries ℚ) (k : ℕ),
      PowerSeries.coeff (k + 1) (X * g) = PowerSeries.coeff k g := by
    intro g k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i X * PowerSeries.coeff j g)]
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro i _ hi; simp [PowerSeries.coeff_X, hi]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have hX0 : ∀ g : PowerSeries ℚ, PowerSeries.coeff 0 (X * g) = 0 := by
    intro g
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hX2_mul : ∀ (g : PowerSeries ℚ) (k : ℕ),
      PowerSeries.coeff (k + 2) (X ^ 2 * g) = PowerSeries.coeff k g := by
    intro g k; rw [pow_two, mul_assoc, hX_mul, hX_mul]
  have hX2_0 : ∀ g : PowerSeries ℚ, PowerSeries.coeff 0 (X ^ 2 * g) = 0 := by
    intro g; rw [pow_two, mul_assoc, hX0]
  have hX2_1 : ∀ g : PowerSeries ℚ, PowerSeries.coeff 1 (X ^ 2 * g) = 0 := by
    intro g; rw [pow_two, mul_assoc, hX_mul, hX0]
  have hX3_mul : ∀ (g : PowerSeries ℚ) (k : ℕ),
      PowerSeries.coeff (k + 3) (X ^ 3 * g) = PowerSeries.coeff k g := by
    intro g k; rw [pow_succ', mul_assoc, hX_mul, hX2_mul]
  have h0 : a 0 = 0 := rfl
  have h1 : a 1 = 3 := A268633Proof.a_one
  have h2 : a 2 = 24 := A268633Proof.a_closed_form 2 (by omega)
  have h3 : a 3 = 120 := A268633Proof.a_closed_form 3 (by omega)
  rcases n with _ | _ | _ | _ | k
  · rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hcF, hX0, hX2_0, h0]
    simp
  · rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hcF, hX_mul, hX2_1, hcF,
      map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, if_pos rfl,
      show PowerSeries.coeff 1 (X ^ 2 : PowerSeries ℚ) = 0 by rw [← mul_one (X ^ 2 : PowerSeries ℚ), hX2_1],
      show PowerSeries.coeff 1 (X ^ 3 : PowerSeries ℚ) = 0 by
        rw [pow_succ', hX_mul, show (X ^ 2 : PowerSeries ℚ) = X ^ 2 * 1 from (mul_one _).symm, hX2_0]]
    norm_num [h0, h1]
  · rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hcF, hX_mul, hX2_mul, hcF, hcF,
      map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, if_neg (by omega),
      show PowerSeries.coeff 2 (X ^ 2 : PowerSeries ℚ) = 1 by
        rw [← mul_one (X ^ 2 : PowerSeries ℚ), hX2_mul, PowerSeries.coeff_one, if_pos rfl],
      show PowerSeries.coeff 2 (X ^ 3 : PowerSeries ℚ) = 0 by
        rw [pow_succ', hX_mul, show (X ^ 2 : PowerSeries ℚ) = X ^ 2 * 1 from (mul_one _).symm, hX2_1]]
    norm_num [h0, h1, h2]
  · rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hcF, hX_mul, hX2_mul, hcF, hcF,
      map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, if_neg (by omega),
      show PowerSeries.coeff 3 (X ^ 2 : PowerSeries ℚ) = 0 by
        rw [← mul_one (X ^ 2 : PowerSeries ℚ), hX2_mul, PowerSeries.coeff_one, if_neg (by omega)],
      show PowerSeries.coeff 3 (X ^ 3 : PowerSeries ℚ) = 1 by
        rw [← mul_one (X ^ 3 : PowerSeries ℚ), hX3_mul, PowerSeries.coeff_one, if_pos rfl]]
    norm_num [h1, h2, h3]
  · change PowerSeries.coeff (k + 4) _ = PowerSeries.coeff (k + 4) _
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hX_mul, hX2_mul, hcF, hcF, hcF]
    have h_rec := A268633Proof.a_rec (k + 4) (by omega)
    rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega] at h_rec
    have h_rec_q : (a (k + 4) : ℚ) - 6 * (a (k + 3) : ℚ) + 9 * (a (k + 2) : ℚ) = 0 := by
      exact_mod_cast show (a (k + 4) : ℤ) - 6 * a (k + 3) + 9 * a (k + 2) = 0 by omega
    have hX2_eq0 : PowerSeries.coeff (k + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
      rw [← mul_one (X ^ 2 : PowerSeries ℚ), hX2_mul, PowerSeries.coeff_one, if_neg (by omega)]
    have hX3_eq0 : PowerSeries.coeff (k + 4) (X ^ 3 : PowerSeries ℚ) = 0 := by
      rw [← mul_one (X ^ 3 : PowerSeries ℚ), hX3_mul, PowerSeries.coeff_one, if_neg (by omega)]
    have h_rhs0 : PowerSeries.coeff (k + 4)
        (PowerSeries.C (3 : ℚ) * X + PowerSeries.C 6 * X ^ 2 + PowerSeries.C 3 * X ^ 3) = (0 : ℚ) := by
      rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, if_neg (by omega), hX2_eq0, hX3_eq0]
      norm_num
    rw [h_rhs0]
    linear_combination h_rec_q
