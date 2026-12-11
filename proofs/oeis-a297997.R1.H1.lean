import OMAReductions.R_oeis_a297997_R1

-- Step oeis-a297997.R1.H1: hypothesis H1 of reduction oeis-a297997.R1
-- Credit: @vidyakin

namespace OMA.P_oeis_a297997_R1_H1

open OMA.S_oeis_a297997

private lemma b_succ (k : ℕ) : b (k + 1) = (st k).2.1 := rfl

private lemma b_zero : b 0 = 3 := rfl

private lemma b_one : b 1 = 4 := rfl

private noncomputable def aSeq (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n = 1 then 2
  else 2 * b (n - 1) + n - b (n - 2)

private lemma aSeq_ge_two {n : ℕ} (hn : 2 ≤ n) :
    aSeq n = 2 * b (n - 1) + n - b (n - 2) := by
  unfold aSeq
  split_ifs <;> omega

private lemma mem_st_set : ∀ k x : ℕ, x ∈ (st k).2.2 ↔ ∃ i ≤ k + 1, aSeq i = x := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [st, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by simp [aSeq]⟩
      · exact ⟨1, by omega, by simp [aSeq]⟩
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [aSeq]
  | succ k ih =>
    intro x
    change x ∈ insert (2 * (st k).2.1 + (k + 2) - (st k).1) (st k).2.2 ↔ _
    rw [Finset.mem_insert, ih]
    have hval : 2 * (st k).2.1 + (k + 2) - (st k).1 = aSeq (k + 2) := by
      rw [aSeq_ge_two (by omega)]
      simp only [b, Nat.add_sub_cancel]
      rfl
    rw [hval]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k + 2, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i = k + 2
      · left; rw [h]
      · right; exact ⟨i, by omega, rfl⟩

private lemma b_next_spec (k : ℕ) :
    b (k + 1) < b (k + 2) ∧ b (k + 2) ∉ (st (k + 1)).2.2 ∧
    ∀ m, b (k + 1) < m → m < b (k + 2) → m ∈ (st (k + 1)).2.2 := by
  have hdef : b (k + 2) = sInf {m : ℕ | b (k + 1) < m ∧ m ∉ (st (k + 1)).2.2} := by
    change (st (k + 1)).2.1 = _
    simp [st, b]
  set S : Set ℕ := {m : ℕ | b (k + 1) < m ∧ m ∉ (st (k + 1)).2.2}
  have hne : S.Nonempty := by
    refine ⟨max (b (k + 1)) ((st (k + 1)).2.2.sup id) + 1, ?_, ?_⟩
    · omega
    · intro hmem
      have hle : max (b (k + 1)) ((st (k + 1)).2.2.sup id) + 1 ≤ (st (k + 1)).2.2.sup id :=
        Finset.le_sup (f := id) hmem
      omega
  have hmem : b (k + 2) ∈ S := hdef ▸ Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro m hlt1 hlt2
  by_contra hnot
  have hle : b (k + 2) ≤ m := hdef ▸ Nat.sInf_le ⟨hlt1, hnot⟩
  omega

private lemma gap_bound : ∀ k : ℕ, b k + 1 ≤ b (k + 1) ∧ b (k + 1) ≤ b k + 3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [b_zero, b_one]
      omega
    | succ n =>
      have hspec := b_next_spec n
      show b (n + 1) + 1 ≤ b (n + 2) ∧ b (n + 2) ≤ b (n + 1) + 3
      refine ⟨by omega, ?_⟩
      by_contra hgt
      push Not at hgt
      have hm1 : b (n + 1) + 1 ∈ (st (n + 1)).2.2 := hspec.2.2 _ (by omega) (by omega)
      have hm2 : b (n + 1) + 2 ∈ (st (n + 1)).2.2 := hspec.2.2 _ (by omega) (by omega)
      have hm3 : b (n + 1) + 3 ∈ (st (n + 1)).2.2 := hspec.2.2 _ (by omega) (by omega)
      obtain ⟨i₁, hi₁, hval₁⟩ := (mem_st_set (n + 1) _).mp hm1
      obtain ⟨i₂, hi₂, hval₂⟩ := (mem_st_set (n + 1) _).mp hm2
      obtain ⟨i₃, hi₃, hval₃⟩ := (mem_st_set (n + 1) _).mp hm3
      have hb_ge4 : ∀ j ≤ n + 1, 3 + j ≤ b j := by
        intro j hj
        induction j with
        | zero => rw [b_zero]
        | succ m ihm =>
          have hstep := (ih m (by omega)).1
          have := ihm (by omega)
          omega
      have hbn1 : 4 ≤ b (n + 1) := by
        have := hb_ge4 (n + 1) (le_refl _)
        omega
      have hi1_ge2 : 2 ≤ i₁ := by
        by_contra h
        have : i₁ = 0 ∨ i₁ = 1 := by omega
        rcases this with rfl | rfl <;> (simp [aSeq] at hval₁; try omega)
      have hi2_ge2 : 2 ≤ i₂ := by
        by_contra h
        have : i₂ = 0 ∨ i₂ = 1 := by omega
        rcases this with rfl | rfl <;> (simp [aSeq] at hval₂; try omega)
      have hi3_ge2 : 2 ≤ i₃ := by
        by_contra h
        have : i₃ = 0 ∨ i₃ = 1 := by omega
        rcases this with rfl | rfl <;> (simp [aSeq] at hval₃; try omega)
      have ha_step : ∀ j, 2 ≤ j → j ≤ n + 1 → aSeq j ≤ aSeq (j + 1) := by
        intro j hj2 hjn
        rw [aSeq_ge_two hj2, aSeq_ge_two (by omega)]
        have h1 := ih (j - 2) (by omega)
        have h2 := ih (j - 1) (by omega)
        have heq1 : j - 2 + 1 = j - 1 := by omega
        have heq2 : j - 1 + 1 = j := by omega
        rw [heq1] at h1
        rw [heq2] at h2
        have heq3 : j + 1 - 1 = j := by omega
        have heq4 : j + 1 - 2 = j - 1 := by omega
        rw [heq3, heq4]
        omega
      have ha_mono : ∀ p q, 2 ≤ p → p ≤ q → q ≤ n + 2 → aSeq p ≤ aSeq q := by
        intro p q hp hpq hq
        induction q with
        | zero => omega
        | succ m ihm =>
          by_cases hpm : p = m + 1
          · rw [hpm]
          · exact le_trans (ihm (by omega) (by omega)) (ha_step m (by omega) (by omega))
      have hi12 : i₁ < i₂ := by
        by_contra h
        have := ha_mono i₂ i₁ hi2_ge2 (by omega) hi₁
        omega
      have hi23 : i₂ < i₃ := by
        by_contra h
        have := ha_mono i₃ i₂ hi3_ge2 (by omega) hi₂
        omega
      by_cases hcase : i₂ = i₁ + 1
      · have hle : aSeq (i₁ + 2) ≤ aSeq i₃ := ha_mono (i₁ + 2) i₃ (by omega) (by omega) hi₃
        have he1 : aSeq i₁ = 2 * b (i₁ - 1) + i₁ - b (i₁ - 2) := aSeq_ge_two hi1_ge2
        have he2 : aSeq (i₁ + 1) = 2 * b i₁ + (i₁ + 1) - b (i₁ - 1) := by
          rw [aSeq_ge_two (by omega)]; simp
        have he3 : aSeq (i₁ + 2) = 2 * b (i₁ + 1) + (i₁ + 2) - b i₁ := by
          rw [aSeq_ge_two (by omega)]; simp
        have hg0 := ih (i₁ - 2) (by omega)
        have hg1 := ih (i₁ - 1) (by omega)
        have hg2 := ih i₁ (by omega)
        have hq0 : i₁ - 2 + 1 = i₁ - 1 := by omega
        have hq1 : i₁ - 1 + 1 = i₁ := by omega
        rw [hq0] at hg0; rw [hq1] at hg1
        rw [hcase] at hval₂
        omega
      · have hle : aSeq (i₁ + 3) ≤ aSeq i₃ := ha_mono (i₁ + 3) i₃ (by omega) (by omega) hi₃
        have he1 : aSeq i₁ = 2 * b (i₁ - 1) + i₁ - b (i₁ - 2) := aSeq_ge_two hi1_ge2
        have he4 : aSeq (i₁ + 3) = 2 * b (i₁ + 2) + (i₁ + 3) - b (i₁ + 1) := by
          rw [aSeq_ge_two (by omega)]; simp
        have hg0 := ih (i₁ - 2) (by omega)
        have hg1 := ih (i₁ - 1) (by omega)
        have hg2 := ih i₁ (by omega)
        have hg3 : b (i₁ + 1) + 1 ≤ b (i₁ + 2) ∧ b (i₁ + 2) ≤ b (i₁ + 1) + 3 :=
          ih (i₁ + 1) (by omega)
        have hq0 : i₁ - 2 + 1 = i₁ - 1 := by omega
        have hq1 : i₁ - 1 + 1 = i₁ := by omega
        rw [hq0] at hg0; rw [hq1] at hg1
        omega

end OMA.P_oeis_a297997_R1_H1

theorem OMA.solution : OMA.R_oeis_a297997_R1.H1 := by
  intro k hk
  have h := OMA.P_oeis_a297997_R1_H1.gap_bound (k - 1)
  have heq : k - 1 + 1 = k := by omega
  rw [heq] at h
  exact h
