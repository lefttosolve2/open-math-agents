import OMAReductions.R_oeis_a059958_R1

open OMA.S_oeis_a059958

namespace A059958FiniteCertificate

private def recordAt (n : ℕ) : ℕ :=
  if n = 1 then 1
  else if n = 2 then 2
  else if n = 3 then 5
  else if n = 4 then 14
  else if n = 5 then 65
  else if n = 6 then 209
  else 714

private def capAt (m : ℕ) : ℕ :=
  if m < 1 then 0
  else if m < 2 then 1
  else if m < 5 then 2
  else if m < 14 then 3
  else if m < 65 then 4
  else if m < 209 then 5
  else if m < 714 then 6
  else 7

private theorem count_product (m : ℕ) (hm : 1 ≤ m) :
    (m * (m + 1)).primeFactors.card =
      m.primeFactors.card + (m + 1).primeFactors.card := by
  have hc : m.Coprime (m + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
  have hd :
      Disjoint m.primeFactors (m + 1).primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := Nat.mem_primeFactors.mp hp
    have hq' := Nat.mem_primeFactors.mp hq
    have hdiv := Nat.dvd_gcd hp'.2.1 hq'.2.1
    rw [hc.gcd_eq_one] at hdiv
    exact hp'.1.not_dvd_one hdiv
  rw [Nat.primeFactors_mul
    (by omega : m ≠ 0)
    (by omega : m + 1 ≠ 0)]
  exact Finset.card_union_of_disjoint hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem record_data (n : ℕ)
    (hn : 0 < n) (hu : n ≤ 7) :
    1 ≤ recordAt n ∧
    recordAt n ≤ 714 ∧
    (recordAt n).primeFactors.card +
      (recordAt n + 1).primeFactors.card = n := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem check_blocks (b : Fin 23) :
    ∀ t : Fin 32,
      let j := b.val * 32 + t.val
      j < 714 →
        j.primeFactors.card +
          (j + 1).primeFactors.card ≤ capAt j := by
  fin_cases b <;> decide +kernel

private theorem check_range (j : ℕ) (hj : j < 714) :
    j.primeFactors.card +
      (j + 1).primeFactors.card ≤ capAt j := by
  let b : Fin 23 := ⟨j / 32, by omega⟩
  let t : Fin 32 := ⟨j % 32, by omega⟩
  have he : b.val * 32 + t.val = j := by
    dsimp [b, t]
    omega
  have h := check_blocks b t
  change b.val * 32 + t.val < 714 →
    (b.val * 32 + t.val).primeFactors.card +
      (b.val * 32 + t.val + 1).primeFactors.card ≤
        capAt (b.val * 32 + t.val) at h
  rw [he] at h
  exact h hj

private theorem cap_lt_record (n j : ℕ)
    (hn : 0 < n) (hu : n ≤ 7)
    (hj : j < recordAt n) :
    capAt j < n := by
  interval_cases n <;>
    simp [recordAt] at hj <;>
    unfold capAt <;>
    split_ifs <;> omega

private theorem before_record (n j : ℕ)
    (hn : 0 < n) (hu : n ≤ 7)
    (hj : j < recordAt n) :
    j.primeFactors.card +
      (j + 1).primeFactors.card < n := by
  have hm := (record_data n hn hu).2.1
  have hj' : j < 714 := by omega
  exact lt_of_le_of_lt
    (check_range j hj')
    (cap_lt_record n j hn hu hj)

private theorem finite_equality (n : ℕ)
    (hn : 0 < n) (hu : n ≤ 7) :
    a n = base n - 1 := by
  let m := recordAt n
  have hm : 1 ≤ m ∧
      m ≤ 714 ∧
      m.primeFactors.card +
        (m + 1).primeFactors.card = n :=
    record_data n hn hu

  let S : Set ℕ :=
    {j | 1 ≤ j ∧
      n ≤ (j * (j + 1)).primeFactors.card}

  let T : Set ℕ :=
    {j | 2 ≤ j ∧
      j.primeFactors.card +
        (j - 1).primeFactors.card = n}

  have hs : m ∈ S := by
    change 1 ≤ m ∧
      n ≤ (m * (m + 1)).primeFactors.card
    refine ⟨hm.1, ?_⟩
    rw [count_product m hm.1, hm.2.2]

  have ht : m + 1 ∈ T := by
    change 2 ≤ m + 1 ∧
      (m + 1).primeFactors.card +
        (m + 1 - 1).primeFactors.card = n
    refine ⟨by omega, ?_⟩
    rw [show m + 1 - 1 = m by omega, add_comm]
    exact hm.2.2

  have ha_le : a n ≤ m :=
    Nat.sInf_le hs

  have ha_mem : a n ∈ S :=
    Nat.sInf_mem ⟨m, hs⟩

  change 1 ≤ a n ∧
    n ≤ (a n * (a n + 1)).primeFactors.card at ha_mem

  have ha_eq : a n = m := by
    apply le_antisymm ha_le
    by_contra! hlt
    have hl := before_record n (a n) hn hu hlt
    have hh := ha_mem.2
    rw [count_product (a n) ha_mem.1] at hh
    omega

  have hb_le : base n ≤ m + 1 :=
    Nat.sInf_le ht

  have hb_mem : base n ∈ T :=
    Nat.sInf_mem ⟨m + 1, ht⟩

  change 2 ≤ base n ∧
    (base n).primeFactors.card +
      (base n - 1).primeFactors.card = n at hb_mem

  have hb_eq : base n = m + 1 := by
    apply le_antisymm hb_le
    by_contra! hlt
    have hj : base n - 1 < m := by omega
    have hl := before_record n (base n - 1) hn hu hj
    have he : base n - 1 + 1 = base n := by omega
    rw [he] at hl
    have hh := hb_mem.2
    omega

  rw [ha_eq, hb_eq]
  omega

end A059958FiniteCertificate

theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  intro n hn hu
  exact A059958FiniteCertificate.finite_equality n hn hu
