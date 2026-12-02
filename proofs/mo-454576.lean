import OMAStatements.S_mo_454576
import Mathlib

open Finset

private lemma two_mul_choose_two_int (a : ℕ) :
    (2 : ℤ) * (a.choose 2 : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

private lemma choose_two_symm_eq {m k₁ k₂ : ℕ} (hk₁ : k₁ ≤ m) (hk₂ : k₂ ≤ m)
    (heq : k₁.choose 2 + (m - k₁).choose 2 = k₂.choose 2 + (m - k₂).choose 2) :
    k₁ = k₂ ∨ k₁ = m - k₂ := by
  have h1 := two_mul_choose_two_int k₁
  have h2 := two_mul_choose_two_int (m - k₁)
  have h3 := two_mul_choose_two_int k₂
  have h4 := two_mul_choose_two_int (m - k₂)
  have heqZ : (k₁.choose 2 : ℤ) + ((m - k₁).choose 2 : ℤ) =
      (k₂.choose 2 : ℤ) + ((m - k₂).choose 2 : ℤ) := by exact_mod_cast heq
  have hm1 : ((m - k₁ : ℕ) : ℤ) = (m : ℤ) - (k₁ : ℤ) := by omega
  have hm2 : ((m - k₂ : ℕ) : ℤ) = (m : ℤ) - (k₂ : ℤ) := by omega
  rw [hm1] at h2
  rw [hm2] at h4
  have hsq : (2 * (k₁ : ℤ) - m) ^ 2 = (2 * (k₂ : ℤ) - m) ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · left; omega
  · right; omega

private lemma card_filter_card_eq (m k : ℕ) :
    (univ.filter (fun s : Finset (Fin m) => s.card = k)).card = m.choose k := by
  have h : univ.filter (fun s : Finset (Fin m) => s.card = k) =
      powersetCard k (univ : Finset (Fin m)) := by
    ext s
    simp [mem_powersetCard]
  rw [h, card_powersetCard, card_fin]

private lemma inner_bound (m c N : ℕ) :
    (univ.filter (fun s : Finset (Fin m) =>
      c + s.card.choose 2 + (m - s.card).choose 2 = N)).card ≤ 2 * m.choose (m / 2) := by
  set P : Finset (Fin m) → Prop := fun s => c + s.card.choose 2 + (m - s.card).choose 2 = N
  set A : Finset ℕ := (range (m + 1)).filter (fun k => c + k.choose 2 + (m - k).choose 2 = N)
  have hpart : univ.filter P = A.biUnion (fun k => univ.filter (fun s : Finset (Fin m) => s.card = k)) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, A, P]
    constructor
    · intro hs
      refine ⟨s.card, ⟨?_, hs⟩, rfl⟩
      have : s.card ≤ m := by
        simpa [card_fin] using card_le_univ s
      omega
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      exact hk
  rw [hpart]
  have hdisj : (A : Set ℕ).PairwiseDisjoint (fun k => univ.filter (fun s : Finset (Fin m) => s.card = k)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
    exact hne (hs₁.symm.trans hs₂)
  rw [card_biUnion hdisj]
  have hsum_le : ∑ k ∈ A, (univ.filter (fun s : Finset (Fin m) => s.card = k)).card ≤
      ∑ _k ∈ A, m.choose (m / 2) := by
    refine sum_le_sum (fun k _ => ?_)
    rw [card_filter_card_eq]
    exact Nat.choose_le_middle k m
  have hA_card : A.card ≤ 2 := by
    rcases A.eq_empty_or_nonempty with h_empty | ⟨k₀, hk₀⟩
    · simp [h_empty]
    · have hsub : A ⊆ {k₀, m - k₀} := by
        intro k hk
        simp only [mem_insert, mem_singleton]
        simp only [A, mem_filter, mem_range] at hk hk₀
        apply choose_two_symm_eq (by omega) (by omega)
        omega
      calc A.card ≤ ({k₀, m - k₀} : Finset ℕ).card := card_le_card hsub
        _ ≤ 2 := card_le_two
  calc ∑ k ∈ A, (univ.filter (fun s : Finset (Fin m) => s.card = k)).card
      ≤ ∑ _k ∈ A, m.choose (m / 2) := hsum_le
    _ = A.card * m.choose (m / 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * m.choose (m / 2) := Nat.mul_le_mul_right _ hA_card

theorem OMA.solution : type_of% @OMA.S_mo_454576.main := by
  intro n L N
  unfold OMA.S_mo_454576.assignmentCount
  refine sum_le_sum (fun m _ => ?_)
  refine Nat.mul_le_mul_left _ ?_
  calc ∑ w : Fin (n - m) → Fin L,
        (univ.filter (fun s : Finset (Fin m) =>
          OMA.S_mo_454576.otherPairs w + s.card.choose 2 + (m - s.card).choose 2 = N)).card
      ≤ ∑ _w : Fin (n - m) → Fin L, (2 * m.choose (m / 2)) :=
        sum_le_sum (fun w _ => inner_bound m (OMA.S_mo_454576.otherPairs w) N)
    _ = L ^ (n - m) * (2 * m.choose (m / 2)) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
