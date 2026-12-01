import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1.H2.R1
-- Adapted from the merged file proofs/Erdos382.erdos_382.parts.ii.R1.H2.R1.H2.R1.H1.lean (same argument, new witness pair).
-- Credit: @dogaozden

/-- A prime dividing a product of factors that are all at most `B` is at most `B`. -/
lemma OMA.R382d.le_of_factors {q m B : ℕ} (hq : q.Prime) (hd : q ∣ m) (fs : List ℕ)
    (hm : m = fs.prod) (hfs : ∀ a ∈ fs, 0 < a ∧ a ≤ B) : q ≤ B := by
  subst hm
  obtain ⟨a, ha, hqa⟩ := (hq.prime.dvd_prod_iff).1 hd
  exact (Nat.le_of_dvd (hfs a ha).1 hqa).trans (hfs a ha).2

/-- The integers `12339873448110272, …, 12339873448110289` have largest prime factor `111084983`, and
`111084983 ^ 2 = 12339873448110289` is the last of them. -/
lemma OMA.R382d.witness : Erdos382.LargestPrimeRepeated 12339873448110272 12339873448110289 := by
  have hP : (∏ m ∈ Finset.Icc 12339873448110272 12339873448110289, m) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm => by
      have := (Finset.mem_Icc.1 hm).1
      omega
  have hmem : (12339873448110289 : ℕ) ∈ Finset.Icc 12339873448110272 12339873448110289 :=
    Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩
  have hsq : 111084983 ^ 2 ∣ ∏ m ∈ Finset.Icc 12339873448110272 12339873448110289, m :=
    (show 111084983 ^ 2 ∣ 12339873448110289 by norm_num).trans (Finset.dvd_prod_of_mem _ hmem)
  have hp : Nat.Prime 111084983 := by norm_num
  have h1 : 111084983 ∣ ∏ m ∈ Finset.Icc 12339873448110272 12339873448110289, m :=
    (dvd_pow_self 111084983 two_ne_zero).trans hsq
  have hlt : 1 < ∏ m ∈ Finset.Icc 12339873448110272 12339873448110289, m :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) h1)
  have hmax : Nat.maxPrimeFac (∏ m ∈ Finset.Icc 12339873448110272 12339873448110289, m) = 111084983 := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le _ _ (Nat.pos_of_ne_zero hP) hp h1
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hlt
    obtain ⟨m, hm, hqm⟩ :=
      (hq.prime.dvd_finsetProd_iff (fun m : ℕ => m)).1 Nat.maxPrimeFac_dvd
    have hb := Finset.mem_Icc.1 hm
    obtain ⟨hlo, hhi⟩ := hb
    interval_cases m
    · exact OMA.R382d.le_of_factors hq hqm [58602928, 105283762, 2] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [111084979, 37028329, 3] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [106662119, 57845623, 2] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [26724095, 92350169, 5] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [96985932, 4387367, 29] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [3070273, 298799, 13451] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [64781551, 95242189, 2] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [45252843, 90895751, 3] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [111084980, 55542493, 2] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [27957583, 10765327, 41] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [33263826, 6287623, 59] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [25341289, 3268103, 149] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [69586541, 88665662, 2] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [75864547, 54218885, 3] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [37373498, 25398239, 13] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [105576319, 195127, 599] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [107950734, 57155116, 2] (by norm_num) (by decide)
    · exact OMA.R382d.le_of_factors hq hqm [111084983, 111084983] (by norm_num) (by decide)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hmax]
  exact hsq

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k _ hk
  exact ⟨12339873448110272, 12339873448110289, OMA.R382d.witness, by omega⟩
