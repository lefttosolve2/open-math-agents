import OMAStatements.S_arxiv_2407_20169
import Mathlib

namespace OMAsol
open Finset

lemma sumineq {n : ℕ} (r τ : Fin n → ℝ) (lam : ℝ) (hτ : ∀ i, 0 < τ i) (hl : 0 < lam) :
    ∑ j, τ j * (lam * τ j + 2 * lam * ∑ k, if r j < r k then τ k else 0) ≤ lam * (∑ j, τ j) ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ j, ∑ k, (if r j < r k then τ j * τ k else 0) := ⟨_, rfl⟩
  have hterm : ∀ j, τ j * (lam * τ j + 2 * lam * ∑ k, if r j < r k then τ k else 0)
      = lam * (∑ k, if j = k then τ j * τ k else 0) + 2 * lam * ∑ k, (if r j < r k then τ j * τ k else 0) := by
    intro j
    have h1 : (∑ k, if j = k then τ j * τ k else 0) = τ j * τ j := by simp
    have h2 : τ j * ∑ k, (if r j < r k then τ k else 0) = ∑ k, (if r j < r k then τ j * τ k else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs <;> ring
    rw [h1, ← h2]; ring
  have e1 : ∑ j, τ j * (lam * τ j + 2 * lam * ∑ k, if r j < r k then τ k else 0)
      = lam * ∑ j, ∑ k, (if j = k then τ j * τ k else 0) + 2 * lam * A := by
    rw [hA, Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have e2 : A = ∑ j, ∑ k, (if r k < r j then τ j * τ k else 0) := by
    rw [hA, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [mul_comm]
  have e3 : (∑ j, τ j) ^ 2 = ∑ j, ∑ k, τ j * τ k := by
    rw [sq, Finset.sum_mul_sum]
  have e5 : ∑ j, ∑ k, ((if j = k then τ j * τ k else 0) + (if r j < r k then τ j * τ k else 0)
      + (if r k < r j then τ j * τ k else 0)) ≤ ∑ j, ∑ k, τ j * τ k := by
    refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => ?_))
    have := mul_pos (hτ j) (hτ k)
    rcases eq_or_ne j k with rfl | hjk
    · split_ifs <;> first | linarith | (exfalso; linarith)
    · simp only [hjk, if_false]
      split_ifs <;> first | linarith | (exfalso; linarith)
  simp only [Finset.sum_add_distrib] at e5
  have e4 : ∑ j, ∑ k, (if j = k then τ j * τ k else 0) + 2 * A ≤ (∑ j, τ j) ^ 2 := by
    rw [e3]; rw [← e2] at e5; rw [← hA] at e5; linarith
  rw [e1]; nlinarith


lemma oned {n : ℕ} (s τ : Fin n → ℝ) (lam : ℝ) (hτ : ∀ i, 0 < τ i) (hl : 0 < lam)
    (hmean : ∑ j, τ j * s j = 0)
    (H : ∀ c : ℝ, (∀ j, s j + lam * τ j < c ∨ c < s j - lam * τ j) →
      (∃ j, s j + lam * τ j < c) → (∃ j, c < s j - lam * τ j) → False) :
    ∀ i, s i + lam * τ i ≤ lam * ∑ j, τ j := by
  intro i
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℝ, ∀ j, r j = s j + lam * τ j := ⟨_, fun _ => rfl⟩
  obtain ⟨l, hlr⟩ : ∃ l : Fin n → ℝ, ∀ j, l j = s j - lam * τ j := ⟨_, fun _ => rfl⟩
  have hH : ∀ c : ℝ, (∀ j, r j < c ∨ c < l j) → (∃ j, r j < c) → (∃ j, c < l j) → False := by
    intro c h1 h2 h3
    refine H c ?_ ?_ ?_
    · intro j; simpa [hr, hlr] using h1 j
    · obtain ⟨j, hj⟩ := h2; exact ⟨j, by simpa [hr] using hj⟩
    · obtain ⟨j, hj⟩ := h3; exact ⟨j, by simpa [hlr] using hj⟩
  have hrl : ∀ j, r j = l j + 2 * lam * τ j := by intro j; rw [hr, hlr]; ring
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max r
  have key : ∀ N : ℕ, ∀ c : ℝ, (univ.filter (fun k => c < r k)).card = N → (∃ j, r j ≤ c) →
      c < r m → r m - c ≤ 2 * lam * ∑ k ∈ univ.filter (fun k => c < r k), τ k := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro c hN ⟨j0, hj0⟩ hcb
      set S := univ.filter (fun k => c < r k) with hS
      have hmS : m ∈ S := by simp [hS, hcb]
      have hex : ∃ k ∈ S, l k ≤ c := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨k0, hk0, hmin⟩ := S.exists_min_image l ⟨m, hmS⟩
        have hk0l := hcon k0 hk0
        apply hH ((c + l k0) / 2)
        · intro j
          by_cases hj : j ∈ S
          · right; have := hmin j hj; linarith
          · left
            have : ¬ c < r j := by simpa [hS] using hj
            linarith
        · exact ⟨j0, by linarith⟩
        · exact ⟨k0, by linarith⟩
      obtain ⟨k, hkS, hkl⟩ := hex
      have hkc : c < r k := by simpa [hS] using hkS
      have hτk : τ k ≤ ∑ k ∈ S, τ k :=
        Finset.single_le_sum (f := τ) (fun j _ => (hτ j).le) hkS
      have hrk := hrl k
      by_cases hb : r m ≤ r k
      · nlinarith [hτ k]
      · push_neg at hb
        have hsub : univ.filter (fun j => r k < r j) ⊆ S.erase k := by
          intro j hj
          simp only [hS, mem_filter, mem_univ, true_and, mem_erase] at hj ⊢
          exact ⟨by intro h; subst h; exact lt_irrefl _ hj, by linarith⟩
        have hcard : (univ.filter (fun j => r k < r j)).card < N := by
          rw [← hN]
          calc _ ≤ (S.erase k).card := Finset.card_le_card hsub
            _ < S.card := Finset.card_erase_lt_of_mem hkS
        have := ih _ hcard (r k) rfl ⟨k, le_refl _⟩ hb
        have h2 : ∑ j ∈ univ.filter (fun j => r k < r j), τ j ≤ ∑ j ∈ S.erase k, τ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hτ j).le)
        have h3 := Finset.add_sum_erase S τ hkS
        nlinarith
  have hj : ∀ j, r m - r j ≤ 2 * lam * ∑ k, if r j < r k then τ k else 0 := by
    intro j
    rw [← Finset.sum_filter]
    by_cases h : r j < r m
    · exact key _ (r j) rfl ⟨j, le_refl _⟩ h
    · have : 0 ≤ ∑ k ∈ univ.filter (fun k => r j < r k), τ k :=
        Finset.sum_nonneg (fun k _ => (hτ k).le)
      have : r m ≤ r j := not_lt.mp h
      nlinarith
  set T := ∑ j, τ j with hT
  have hTpos : 0 < T := Finset.sum_pos (fun j _ => hτ j) ⟨i, mem_univ _⟩
  -- sum inequality
  have hsum : ∑ j, τ j * (lam * τ j + 2 * lam * ∑ k, if r j < r k then τ k else 0) ≤ lam * T ^ 2 := sumineq r τ lam hτ hl
  have hfin : ∑ j, τ j * (r m - s j) ≤ lam * T ^ 2 := by
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) hsum
    have := hj j
    have h2 : r m - s j = (r m - r j) + lam * τ j := by rw [hr j]; ring
    rw [h2]
    nlinarith [hτ j]
  have hlhs : ∑ j, τ j * (r m - s j) = T * r m := by
    have h1 : ∑ j, τ j * (r m - s j) = ∑ j, τ j * r m - ∑ j, τ j * s j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, hmean, sub_zero, ← Finset.sum_mul]
    all_goals first | rfl | (rw [hT])
  rw [hlhs] at hfin
  have : r m ≤ lam * T := by nlinarith
  have := hm i
  rw [hr i] at this
  linarith

end OMAsol

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169.main := by
  intro n x τ hτ hns
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i => i.elim0⟩
  have hTpos : 0 < ∑ j, τ j := Finset.sum_pos (fun j _ => hτ j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set T := ∑ j, τ j with hT
  set z : EuclideanSpace ℝ (Fin 2) := (1 / T) • ∑ j, τ j • x j with hz
  refine ⟨z, fun i => ?_⟩
  have hTz : T • z = ∑ j, τ j • x j := by
    rw [hz, smul_smul, mul_one_div_cancel hTpos.ne', one_smul]
  have hmean : ∑ j, τ j • (x j - z) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← hT, hTz]
    simp
  have hdist : ‖x i - z‖ + τ i ≤ T := by
    by_cases h : x i = z
    · simp [h]
      exact Finset.single_le_sum (f := τ) (fun j _ => (hτ j).le) (Finset.mem_univ i)
    · set u := x i - z with hu
      have hu0 : u ≠ 0 := sub_ne_zero.mpr h
      have hl : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have bnd : ∀ j p, p ∈ Metric.closedBall (x j) (τ j) →
          |inner ℝ u p - inner ℝ u z - inner ℝ u (x j - z)| ≤ ‖u‖ * τ j := by
        intro j p hp
        have : inner ℝ u p - inner ℝ u z - inner ℝ u (x j - z) = inner ℝ u (p - x j) := by
          simp only [inner_sub_right]; ring
        rw [this]
        refine (abs_real_inner_le_norm _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hp) (norm_nonneg _)
      have key := OMAsol.oned (fun j => inner ℝ u (x j - z)) τ ‖u‖ hτ hl ?_ ?_ i
      · have hii : inner ℝ u (x i - z) = ‖u‖ ^ 2 := by
          rw [hu]; exact real_inner_self_eq_norm_sq _
        change inner ℝ u (x i - z) + ‖u‖ * τ i ≤ ‖u‖ * ∑ j, τ j at key
        rw [hii] at key
        have : ‖u‖ + τ i ≤ T := by nlinarith
        exact this
      · beta_reduce
        have : ∑ j, τ j * inner ℝ u (x j - z) = inner ℝ u (∑ j, τ j • (x j - z)) := by
          rw [inner_sum]; simp [inner_smul_right]
        rw [this, hmean]; simp
      · intro c h1 h2 h3
        apply hns
        refine ⟨u, c + inner ℝ u z, hu0, ?_, ?_, ?_⟩
        · intro j
          rcases h1 j with h | h
          · left; intro p hp
            have := abs_le.mp (bnd j p hp); linarith
          · right; intro p hp
            have := abs_le.mp (bnd j p hp); linarith
        · obtain ⟨j, hj⟩ := h2
          refine ⟨j, fun p hp => ?_⟩
          have := abs_le.mp (bnd j p hp); linarith
        · obtain ⟨j, hj⟩ := h3
          refine ⟨j, fun p hp => ?_⟩
          have := abs_le.mp (bnd j p hp); linarith
  intro p hp
  rw [Metric.mem_closedBall] at hp ⊢
  have h1 := dist_triangle p (x i) z
  have h2 : dist (x i) z = ‖x i - z‖ := dist_eq_norm _ _
  linarith
