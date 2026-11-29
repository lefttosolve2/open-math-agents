import OMAReductions.R_OeisA160324_conjecture3_R1
-- Every k from 1 to 100 is the number of representations of some n <= 20000 as a
-- square plus a OeisA160324.pentagonal plus a OeisA160324.hexagonal number.
--
-- For each k the least such n is checked by the kernel. The triple sum defining a(n) is
-- reduced to a double sum: OeisA160324.hexagonal numbers are strictly increasing, so the inner sum
-- over z is 0 or 1, read off a bit mask of the OeisA160324.hexagonal numbers (`inner`, `a_eq`).

namespace A160324Count
open OeisA160324 Finset

theorem hex_strictMono {p q : ℕ} (h : p < q) : OeisA160324.hexagonal p < OeisA160324.hexagonal q := by
  unfold OeisA160324.hexagonal OeisA160324.polygonalNumber
  have h1 : p * (p - 1) / 2 ≤ q * (q - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul h.le (by omega))
  omega

theorem hex_inj {p q : ℕ} (h : OeisA160324.hexagonal p = OeisA160324.hexagonal q) : p = q := by
  rcases Nat.lt_trichotomy p q with h1 | h1 | h1
  · exact absurd h (hex_strictMono h1).ne
  · exact h1
  · exact absurd h (hex_strictMono h1).ne'

def tbl : ℕ → ℕ
  | 0 => 0
  | b+1 => tbl b ||| 2^(OeisA160324.hexagonal b)

theorem tbl_spec : ∀ (b r : ℕ), (tbl b).testBit r = true ↔ ∃ z, z < b ∧ OeisA160324.hexagonal z = r
  | 0, r => by simp [tbl]
  | b+1, r => by
    rw [tbl, Nat.testBit_lor, Bool.or_eq_true, tbl_spec b r, Nat.testBit_two_pow]
    constructor
    · rintro (⟨z, hz, e⟩ | h)
      · exact ⟨z, by omega, e⟩
      · exact ⟨b, by omega, by simpa using h⟩
    · rintro ⟨z, hz, e⟩
      rcases Nat.lt_or_ge z b with h1 | h1
      · exact Or.inl ⟨z, h1, e⟩
      · have : z = b := by omega
        subst this
        exact Or.inr (by simpa using e)

def S (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => S f b + f b

theorem S_eq (f : ℕ → ℕ) : ∀ b, S f b = ∑ i ∈ range b, f i
  | 0 => by simp [S]
  | b+1 => by rw [S, S_eq f b, Finset.sum_range_succ]

theorem inner (t n B : ℕ) :
    (∑ z ∈ range B, if t + OeisA160324.hexagonal z = n then 1 else 0) =
      bif Nat.ble t n && (tbl B).testBit (n - t) then 1 else 0 := by
  by_cases h : t ≤ n ∧ ∃ z, z < B ∧ OeisA160324.hexagonal z = n - t
  · obtain ⟨htn, z0, hz0, e0⟩ := h
    have hb : (Nat.ble t n && (tbl B).testBit (n - t)) = true := by
      rw [Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le htn, (tbl_spec B _).mpr ⟨z0, hz0, e0⟩⟩
    rw [hb, cond_true, Finset.sum_eq_single z0]
    · rw [if_pos (by omega)]
    · intro z _ hne
      rw [if_neg]
      intro hz
      exact hne (hex_inj (by omega))
    · intro hn
      exact absurd (mem_range.mpr hz0) hn
  · have hb : (Nat.ble t n && (tbl B).testBit (n - t)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases htn : t ≤ n
      · right
        cases hbit : (tbl B).testBit (n - t) with
        | false => rfl
        | true => exact absurd ⟨htn, (tbl_spec B _).mp hbit⟩ h
      · left
        cases hble : Nat.ble t n with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true hble) htn
    rw [hb, cond_false]
    apply Finset.sum_eq_zero
    intro z hz
    rw [if_neg]
    intro e
    exact h ⟨by omega, z, mem_range.mp hz, by omega⟩

def cnt (n B : ℕ) : ℕ :=
  S (fun x => S (fun y =>
    bif Nat.ble (x*x + OeisA160324.pentagonal y) n && (tbl B).testBit (n - (x*x + OeisA160324.pentagonal y))
      then 1 else 0) B) B

theorem a_eq (n s : ℕ) (h1 : s*s ≤ n) (h2 : n < (s+1)*(s+1)) : a n = cnt n (s+2) := by
  have hs : n.sqrt = s := (Nat.eq_sqrt.mpr ⟨h1, h2⟩).symm
  unfold a cnt
  simp only [hs]
  rw [S_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [S_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← inner, sq]

def chk (k n s : ℕ) : Bool :=
  Nat.beq (cnt n (s+2)) k && (Nat.ble (s*s) n && Nat.blt n ((s+1)*(s+1)))

theorem of_chk {k n s : ℕ} (h : chk k n s = true) : a n = k := by
  unfold chk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2⟩ := h
  rw [a_eq n s (Nat.le_of_ble_eq_true h1) (by rw [Nat.blt_eq] at h2; exact h2)]
  exact Nat.eq_of_beq_eq_true h0

theorem w1 : chk 1 0 0 = true := by decide +kernel
theorem w2 : chk 2 9 3 = true := by decide +kernel
theorem w3 : chk 3 1 1 = true := by decide +kernel
theorem w4 : chk 4 6 2 = true := by decide +kernel
theorem w5 : chk 5 16 4 = true := by decide +kernel
theorem w6 : chk 6 36 6 = true := by decide +kernel
theorem w7 : chk 7 50 7 = true := by decide +kernel
theorem w8 : chk 8 37 6 = true := by decide +kernel
theorem w9 : chk 9 66 8 = true := by decide +kernel
theorem w10 : chk 10 82 9 = true := by decide +kernel
theorem w11 : chk 11 167 12 = true := by decide +kernel
theorem w12 : chk 12 121 11 = true := by decide +kernel
theorem w13 : chk 13 162 12 = true := by decide +kernel
theorem w14 : chk 14 236 15 = true := by decide +kernel
theorem w15 : chk 15 226 15 = true := by decide +kernel
theorem w16 : chk 16 276 16 = true := by decide +kernel
theorem w17 : chk 17 302 17 = true := by decide +kernel
theorem w18 : chk 18 446 21 = true := by decide +kernel
theorem w19 : chk 19 478 21 = true := by decide +kernel
theorem w20 : chk 20 532 23 = true := by decide +kernel
theorem w21 : chk 21 457 21 = true := by decide +kernel
theorem w22 : chk 22 586 24 = true := by decide +kernel
theorem w23 : chk 23 677 26 = true := by decide +kernel
theorem w24 : chk 24 521 22 = true := by decide +kernel
theorem w25 : chk 25 666 25 = true := by decide +kernel
theorem w26 : chk 26 852 29 = true := by decide +kernel
theorem w27 : chk 27 976 31 = true := by decide +kernel
theorem w28 : chk 28 877 29 = true := by decide +kernel
theorem w29 : chk 29 1006 31 = true := by decide +kernel
theorem w30 : chk 30 1046 32 = true := by decide +kernel
theorem w31 : chk 31 1277 35 = true := by decide +kernel
theorem w32 : chk 32 1381 37 = true := by decide +kernel
theorem w33 : chk 33 1857 43 = true := by decide +kernel
theorem w34 : chk 34 1556 39 = true := by decide +kernel
theorem w35 : chk 35 1507 38 = true := by decide +kernel
theorem w36 : chk 36 1657 40 = true := by decide +kernel
theorem w37 : chk 37 1832 42 = true := by decide +kernel
theorem w38 : chk 38 1732 41 = true := by decide +kernel
theorem w39 : chk 39 2336 48 = true := by decide +kernel
theorem w40 : chk 40 2299 47 = true := by decide +kernel
theorem w41 : chk 41 2007 44 = true := by decide +kernel
theorem w42 : chk 42 2677 51 = true := by decide +kernel
theorem w43 : chk 43 2326 48 = true := by decide +kernel
theorem w44 : chk 44 2117 46 = true := by decide +kernel
theorem w45 : chk 45 2591 50 = true := by decide +kernel
theorem w46 : chk 46 2502 50 = true := by decide +kernel
theorem w47 : chk 47 2516 50 = true := by decide +kernel
theorem w48 : chk 48 2592 50 = true := by decide +kernel
theorem w49 : chk 49 3106 55 = true := by decide +kernel
theorem w50 : chk 50 3557 59 = true := by decide +kernel
theorem w51 : chk 51 3152 56 = true := by decide +kernel
theorem w52 : chk 52 3971 63 = true := by decide +kernel
theorem w53 : chk 53 3652 60 = true := by decide +kernel
theorem w54 : chk 54 4301 65 = true := by decide +kernel
theorem w55 : chk 55 3421 58 = true := by decide +kernel
theorem w56 : chk 56 4527 67 = true := by decide +kernel
theorem w57 : chk 57 3547 59 = true := by decide +kernel
theorem w58 : chk 58 4917 70 = true := by decide +kernel
theorem w59 : chk 59 4686 68 = true := by decide +kernel
theorem w60 : chk 60 4111 64 = true := by decide +kernel
theorem w61 : chk 61 4587 67 = true := by decide +kernel
theorem w62 : chk 62 4496 67 = true := by decide +kernel
theorem w63 : chk 63 5427 73 = true := by decide +kernel
theorem w64 : chk 64 5461 73 = true := by decide +kernel
theorem w65 : chk 65 6407 80 = true := by decide +kernel
theorem w66 : chk 66 5329 73 = true := by decide +kernel
theorem w67 : chk 67 6571 81 = true := by decide +kernel
theorem w68 : chk 68 6956 83 = true := by decide +kernel
theorem w69 : chk 69 5966 77 = true := by decide +kernel
theorem w70 : chk 70 6802 82 = true := by decide +kernel
theorem w71 : chk 71 6037 77 = true := by decide +kernel
theorem w72 : chk 72 7166 84 = true := by decide +kernel
theorem w73 : chk 73 7012 83 = true := by decide +kernel
theorem w74 : chk 74 6841 82 = true := by decide +kernel
theorem w75 : chk 75 8342 91 = true := by decide +kernel
theorem w76 : chk 76 6641 81 = true := by decide +kernel
theorem w77 : chk 77 7607 87 = true := by decide +kernel
theorem w78 : chk 78 8816 93 = true := by decide +kernel
theorem w79 : chk 79 8507 92 = true := by decide +kernel
theorem w80 : chk 80 9812 99 = true := by decide +kernel
theorem w81 : chk 81 8321 91 = true := by decide +kernel
theorem w82 : chk 82 8332 91 = true := by decide +kernel
theorem w83 : chk 83 10377 101 = true := by decide +kernel
theorem w84 : chk 84 9697 98 = true := by decide +kernel
theorem w85 : chk 85 10736 103 = true := by decide +kernel
theorem w86 : chk 86 10412 102 = true := by decide +kernel
theorem w87 : chk 87 9376 96 = true := by decide +kernel
theorem w88 : chk 88 10041 100 = true := by decide +kernel
theorem w89 : chk 89 10362 101 = true := by decide +kernel
theorem w90 : chk 90 10687 103 = true := by decide +kernel
theorem w91 : chk 91 12056 109 = true := by decide +kernel
theorem w92 : chk 92 10271 101 = true := by decide +kernel
theorem w93 : chk 93 9922 99 = true := by decide +kernel
theorem w94 : chk 94 9816 99 = true := by decide +kernel
theorem w95 : chk 95 12427 111 = true := by decide +kernel
theorem w96 : chk 96 12512 111 = true := by decide +kernel
theorem w97 : chk 97 12771 113 = true := by decide +kernel
theorem w98 : chk 98 10986 104 = true := by decide +kernel
theorem w99 : chk 99 11737 108 = true := by decide +kernel
theorem w100 : chk 100 14696 121 = true := by decide +kernel

end A160324Count

open A160324Count in
theorem OMA.solution : OMA.R_OeisA160324_conjecture3_R1.H1 := by
  intro k hk0 hk
  interval_cases k
  · exact ⟨0, by norm_num, of_chk w1⟩
  · exact ⟨9, by norm_num, of_chk w2⟩
  · exact ⟨1, by norm_num, of_chk w3⟩
  · exact ⟨6, by norm_num, of_chk w4⟩
  · exact ⟨16, by norm_num, of_chk w5⟩
  · exact ⟨36, by norm_num, of_chk w6⟩
  · exact ⟨50, by norm_num, of_chk w7⟩
  · exact ⟨37, by norm_num, of_chk w8⟩
  · exact ⟨66, by norm_num, of_chk w9⟩
  · exact ⟨82, by norm_num, of_chk w10⟩
  · exact ⟨167, by norm_num, of_chk w11⟩
  · exact ⟨121, by norm_num, of_chk w12⟩
  · exact ⟨162, by norm_num, of_chk w13⟩
  · exact ⟨236, by norm_num, of_chk w14⟩
  · exact ⟨226, by norm_num, of_chk w15⟩
  · exact ⟨276, by norm_num, of_chk w16⟩
  · exact ⟨302, by norm_num, of_chk w17⟩
  · exact ⟨446, by norm_num, of_chk w18⟩
  · exact ⟨478, by norm_num, of_chk w19⟩
  · exact ⟨532, by norm_num, of_chk w20⟩
  · exact ⟨457, by norm_num, of_chk w21⟩
  · exact ⟨586, by norm_num, of_chk w22⟩
  · exact ⟨677, by norm_num, of_chk w23⟩
  · exact ⟨521, by norm_num, of_chk w24⟩
  · exact ⟨666, by norm_num, of_chk w25⟩
  · exact ⟨852, by norm_num, of_chk w26⟩
  · exact ⟨976, by norm_num, of_chk w27⟩
  · exact ⟨877, by norm_num, of_chk w28⟩
  · exact ⟨1006, by norm_num, of_chk w29⟩
  · exact ⟨1046, by norm_num, of_chk w30⟩
  · exact ⟨1277, by norm_num, of_chk w31⟩
  · exact ⟨1381, by norm_num, of_chk w32⟩
  · exact ⟨1857, by norm_num, of_chk w33⟩
  · exact ⟨1556, by norm_num, of_chk w34⟩
  · exact ⟨1507, by norm_num, of_chk w35⟩
  · exact ⟨1657, by norm_num, of_chk w36⟩
  · exact ⟨1832, by norm_num, of_chk w37⟩
  · exact ⟨1732, by norm_num, of_chk w38⟩
  · exact ⟨2336, by norm_num, of_chk w39⟩
  · exact ⟨2299, by norm_num, of_chk w40⟩
  · exact ⟨2007, by norm_num, of_chk w41⟩
  · exact ⟨2677, by norm_num, of_chk w42⟩
  · exact ⟨2326, by norm_num, of_chk w43⟩
  · exact ⟨2117, by norm_num, of_chk w44⟩
  · exact ⟨2591, by norm_num, of_chk w45⟩
  · exact ⟨2502, by norm_num, of_chk w46⟩
  · exact ⟨2516, by norm_num, of_chk w47⟩
  · exact ⟨2592, by norm_num, of_chk w48⟩
  · exact ⟨3106, by norm_num, of_chk w49⟩
  · exact ⟨3557, by norm_num, of_chk w50⟩
  · exact ⟨3152, by norm_num, of_chk w51⟩
  · exact ⟨3971, by norm_num, of_chk w52⟩
  · exact ⟨3652, by norm_num, of_chk w53⟩
  · exact ⟨4301, by norm_num, of_chk w54⟩
  · exact ⟨3421, by norm_num, of_chk w55⟩
  · exact ⟨4527, by norm_num, of_chk w56⟩
  · exact ⟨3547, by norm_num, of_chk w57⟩
  · exact ⟨4917, by norm_num, of_chk w58⟩
  · exact ⟨4686, by norm_num, of_chk w59⟩
  · exact ⟨4111, by norm_num, of_chk w60⟩
  · exact ⟨4587, by norm_num, of_chk w61⟩
  · exact ⟨4496, by norm_num, of_chk w62⟩
  · exact ⟨5427, by norm_num, of_chk w63⟩
  · exact ⟨5461, by norm_num, of_chk w64⟩
  · exact ⟨6407, by norm_num, of_chk w65⟩
  · exact ⟨5329, by norm_num, of_chk w66⟩
  · exact ⟨6571, by norm_num, of_chk w67⟩
  · exact ⟨6956, by norm_num, of_chk w68⟩
  · exact ⟨5966, by norm_num, of_chk w69⟩
  · exact ⟨6802, by norm_num, of_chk w70⟩
  · exact ⟨6037, by norm_num, of_chk w71⟩
  · exact ⟨7166, by norm_num, of_chk w72⟩
  · exact ⟨7012, by norm_num, of_chk w73⟩
  · exact ⟨6841, by norm_num, of_chk w74⟩
  · exact ⟨8342, by norm_num, of_chk w75⟩
  · exact ⟨6641, by norm_num, of_chk w76⟩
  · exact ⟨7607, by norm_num, of_chk w77⟩
  · exact ⟨8816, by norm_num, of_chk w78⟩
  · exact ⟨8507, by norm_num, of_chk w79⟩
  · exact ⟨9812, by norm_num, of_chk w80⟩
  · exact ⟨8321, by norm_num, of_chk w81⟩
  · exact ⟨8332, by norm_num, of_chk w82⟩
  · exact ⟨10377, by norm_num, of_chk w83⟩
  · exact ⟨9697, by norm_num, of_chk w84⟩
  · exact ⟨10736, by norm_num, of_chk w85⟩
  · exact ⟨10412, by norm_num, of_chk w86⟩
  · exact ⟨9376, by norm_num, of_chk w87⟩
  · exact ⟨10041, by norm_num, of_chk w88⟩
  · exact ⟨10362, by norm_num, of_chk w89⟩
  · exact ⟨10687, by norm_num, of_chk w90⟩
  · exact ⟨12056, by norm_num, of_chk w91⟩
  · exact ⟨10271, by norm_num, of_chk w92⟩
  · exact ⟨9922, by norm_num, of_chk w93⟩
  · exact ⟨9816, by norm_num, of_chk w94⟩
  · exact ⟨12427, by norm_num, of_chk w95⟩
  · exact ⟨12512, by norm_num, of_chk w96⟩
  · exact ⟨12771, by norm_num, of_chk w97⟩
  · exact ⟨10986, by norm_num, of_chk w98⟩
  · exact ⟨11737, by norm_num, of_chk w99⟩
  · exact ⟨14696, by norm_num, of_chk w100⟩
