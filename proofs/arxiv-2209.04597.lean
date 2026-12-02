import OMAStatements.S_arxiv_2209_04597
import Mathlib

namespace OMA.S_arxiv_2209_04597

private lemma prod_dvd_of_coprime_aux {S : Finset ℕ} (hcop : (S : Set ℕ).Pairwise Nat.Coprime)
    {j : ℕ} (h : ∀ c ∈ S, c ∣ j) : (∏ c ∈ S, c) ∣ j := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (Finset.subset_insert a s)
    have hcop_a : Nat.Coprime a (∏ c ∈ s, c) :=
      Nat.Coprime.prod_right fun c hc =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hc) (fun hne => ha (hne ▸ hc))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
      (ih hcop_s fun c hc => h c (Finset.mem_insert_of_mem hc))

private lemma prod_dvd_iff {S : Finset ℕ} (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (j : ℕ) :
    (∀ c ∈ S, c ∣ j) ↔ (∏ c ∈ S, c) ∣ j := by
  constructor
  · exact prod_dvd_of_coprime_aux hcop
  · intro h c hc
    exact dvd_trans (Finset.dvd_prod_of_mem _ hc) h

private lemma sum_dvd_range {m d : ℕ} (hm : 0 < m) (hmd : m ∣ d) :
    ∑ j ∈ Finset.range d, (if m ∣ j then (m : ℤ) else 0) = (d : ℤ) := by
  obtain ⟨q, rfl⟩ := hmd
  have hset : (Finset.range (m * q)).filter (fun j => m ∣ j) =
      (Finset.range q).image (fun k => m * k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, k, rfl⟩
      exact ⟨k, Nat.lt_of_mul_lt_mul_left hj, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hk hm, k, rfl⟩
  rw [← Finset.sum_filter, hset, Finset.sum_image]
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hm hab

lemma solution_aux : ∀ (C : Finset ℕ) (d : ℕ), C.Nonempty → (∀ c ∈ C, 0 < c) →
    (C : Set ℕ).Pairwise Nat.Coprime → 0 < d → (∀ c ∈ C, c ∣ d) →
    ∑ j ∈ Finset.range d, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) = 0 := by
  intro C d hCne hCpos hCcop hd hCdvd
  have hterm : ∀ j : ℕ, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) =
      ∑ S ∈ C.powerset, (∏ c ∈ S, if c ∣ j then (c : ℤ) else 0) * (-1 : ℤ) ^ (C \ S).card := by
    intro j
    have h1 : ∀ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) =
        (if c ∣ j then (c : ℤ) else 0) + (-1 : ℤ) := by
      intro c _
      split_ifs <;> omega
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.prod_const]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ S ∈ C.powerset,
      ∑ j ∈ Finset.range d, (∏ c ∈ S, if c ∣ j then (c : ℤ) else 0) * (-1 : ℤ) ^ (C \ S).card =
        (d : ℤ) * (-1 : ℤ) ^ (C \ S).card := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [← Finset.sum_mul]
    congr 1
    have hScop : (S : Set ℕ).Pairwise Nat.Coprime := hCcop.mono hS
    have hm_pos : 0 < ∏ c ∈ S, c :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun c hc => (hCpos c (hS hc)).ne')
    have hm_dvd : (∏ c ∈ S, c) ∣ d := prod_dvd_of_coprime_aux hScop fun c hc => hCdvd c (hS hc)
    have hprod_eq : ∀ j : ℕ, (∏ c ∈ S, if c ∣ j then (c : ℤ) else 0) =
        if (∏ c ∈ S, c) ∣ j then ((∏ c ∈ S, c : ℕ) : ℤ) else 0 := by
      intro j
      by_cases hj : (∏ c ∈ S, c) ∣ j
      · rw [if_pos hj, Nat.cast_prod]
        refine Finset.prod_congr rfl fun c hc => ?_
        rw [if_pos ((prod_dvd_iff hScop j).mpr hj c hc)]
      · rw [if_neg hj]
        have hnot : ¬ ∀ c ∈ S, c ∣ j := fun hall => hj ((prod_dvd_iff hScop j).mp hall)
        push Not at hnot
        obtain ⟨c, hc, hnc⟩ := hnot
        exact Finset.prod_eq_zero hc (if_neg hnc)
    simp_rw [hprod_eq]
    exact sum_dvd_range hm_pos hm_dvd
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hzero : ∑ S ∈ C.powerset, (-1 : ℤ) ^ (C \ S).card = 0 := by
    have h := Finset.prod_add (fun _ : ℕ => (1 : ℤ)) (fun _ : ℕ => (-1 : ℤ)) C
    simp only [add_neg_cancel, Finset.prod_const, one_pow, one_mul] at h
    rw [← h]
    exact zero_pow hCne.card_pos.ne'
  rw [hzero, mul_zero]

end OMA.S_arxiv_2209_04597

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := OMA.S_arxiv_2209_04597.solution_aux
