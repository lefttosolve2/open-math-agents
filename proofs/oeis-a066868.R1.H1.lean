import OMAReductions.R_oeis_a066868_R1
import Mathlib.Tactic

open OMA.S_oeis_a066868
private def isSafeBool (p : ℕ) : Bool :=
  decide p.Prime && (p % 2 == 1) && decide ((p - 1) / 2).Prime

private lemma isSafeBool_iff (p : ℕ) : isSafeBool p = true ↔ IsSafePrime p := by
  simp only [isSafeBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hp, hodd⟩, hr⟩
    exact ⟨hp, (p - 1) / 2, hr, by omega⟩
  · rintro ⟨hp, r, hr, hpeq⟩
    refine ⟨⟨hp, by omega⟩, ?_⟩
    have : (p - 1) / 2 = r := by omega
    rwa [this]

private local instance : DecidablePred IsSafePrime :=
  fun p => decidable_of_iff (isSafeBool p = true) (isSafeBool_iff p)

private lemma count_safe_between (a b : ℕ) (hab : a < b)
    (hnone : ∀ m, a < m → m < b → ¬ IsSafePrime m) :
    Nat.count IsSafePrime b = Nat.count IsSafePrime (a + 1) := by
  have haux : ∀ k, a + 1 + k ≤ b → Nat.count IsSafePrime (a + 1 + k) = Nat.count IsSafePrime (a + 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, Nat.count_succ, ih (by omega)]
      have hnp : ¬ IsSafePrime (a + 1 + k) := hnone (a + 1 + k) (by omega) (by omega)
      simp [hnp]
  have := haux (b - (a + 1)) (by omega)
  rwa [show a + 1 + (b - (a + 1)) = b by omega] at this

private lemma not_safe_of_not_prime (m : ℕ) (h : ¬ m.Prime) : ¬ IsSafePrime m := fun hs => h hs.1

private lemma not_safe_of_half_not_prime (m r : ℕ) (heq : m = 2 * r + 1) (h : ¬ r.Prime) : ¬ IsSafePrime m := by
  rintro ⟨_, r', hr', hm⟩
  have heqr : r' = r := by omega
  rw [heqr] at hr'
  exact h hr'

private lemma safe_of (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (heq : p = 2 * r + 1) : IsSafePrime p :=
  ⟨hp, r, hr, heq⟩

private lemma cs_0 : Nat.count IsSafePrime 5 = 0 := by
  have h0 : Nat.count IsSafePrime 0 = 0 := rfl
  have h1 : Nat.count IsSafePrime 1 = 0 := by rw [Nat.count_succ, h0]; simp [not_safe_of_not_prime 0 (by norm_num)]
  have h2 : Nat.count IsSafePrime 2 = 0 := by rw [Nat.count_succ, h1]; simp [not_safe_of_not_prime 1 (by norm_num)]
  have h3 : Nat.count IsSafePrime 3 = 0 := by
    rw [Nat.count_succ, h2]
    have hns2 : ¬ IsSafePrime 2 := by rintro ⟨_, r, _, hr⟩; omega
    simp [hns2]
  have h4 : Nat.count IsSafePrime 4 = 0 := by rw [Nat.count_succ, h3]; simp [not_safe_of_half_not_prime 3 1 rfl (by norm_num)]
  have h5 : Nat.count IsSafePrime 5 = 0 := by rw [Nat.count_succ, h4]; simp [not_safe_of_not_prime 4 (by norm_num)]
  exact h5

private lemma sp_0 : IsSafePrime 5 := safe_of 5 2 (by norm_num) (by norm_num) rfl
private lemma nth_0 : Nat.nth IsSafePrime 0 = 5 := by rw [← cs_0]; exact Nat.nth_count sp_0
private lemma cs_1 : Nat.count IsSafePrime 7 = 1 := by
  rw [count_safe_between 5 7 (by omega), Nat.count_succ, cs_0]
  · simp [sp_0]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 6 (by norm_num)
private lemma sp_1 : IsSafePrime 7 := safe_of 7 3 (by norm_num) (by norm_num) rfl
private lemma nth_1 : Nat.nth IsSafePrime 1 = 7 := by rw [← cs_1]; exact Nat.nth_count sp_1
private lemma cs_2 : Nat.count IsSafePrime 11 = 2 := by
  rw [count_safe_between 7 11 (by omega), Nat.count_succ, cs_1]
  · simp [sp_1]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 8 (by norm_num)
    · exact not_safe_of_not_prime 9 (by norm_num)
    · exact not_safe_of_not_prime 10 (by norm_num)
private lemma sp_2 : IsSafePrime 11 := safe_of 11 5 (by norm_num) (by norm_num) rfl
private lemma nth_2 : Nat.nth IsSafePrime 2 = 11 := by rw [← cs_2]; exact Nat.nth_count sp_2
private lemma cs_3 : Nat.count IsSafePrime 23 = 3 := by
  rw [count_safe_between 11 23 (by omega), Nat.count_succ, cs_2]
  · simp [sp_2]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 12 (by norm_num)
    · exact not_safe_of_half_not_prime 13 6 rfl (by norm_num)
    · exact not_safe_of_not_prime 14 (by norm_num)
    · exact not_safe_of_not_prime 15 (by norm_num)
    · exact not_safe_of_not_prime 16 (by norm_num)
    · exact not_safe_of_half_not_prime 17 8 rfl (by norm_num)
    · exact not_safe_of_not_prime 18 (by norm_num)
    · exact not_safe_of_half_not_prime 19 9 rfl (by norm_num)
    · exact not_safe_of_not_prime 20 (by norm_num)
    · exact not_safe_of_not_prime 21 (by norm_num)
    · exact not_safe_of_not_prime 22 (by norm_num)
private lemma sp_3 : IsSafePrime 23 := safe_of 23 11 (by norm_num) (by norm_num) rfl
private lemma nth_3 : Nat.nth IsSafePrime 3 = 23 := by rw [← cs_3]; exact Nat.nth_count sp_3
private lemma cs_4 : Nat.count IsSafePrime 47 = 4 := by
  rw [count_safe_between 23 47 (by omega), Nat.count_succ, cs_3]
  · simp [sp_3]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 24 (by norm_num)
    · exact not_safe_of_not_prime 25 (by norm_num)
    · exact not_safe_of_not_prime 26 (by norm_num)
    · exact not_safe_of_not_prime 27 (by norm_num)
    · exact not_safe_of_not_prime 28 (by norm_num)
    · exact not_safe_of_half_not_prime 29 14 rfl (by norm_num)
    · exact not_safe_of_not_prime 30 (by norm_num)
    · exact not_safe_of_half_not_prime 31 15 rfl (by norm_num)
    · exact not_safe_of_not_prime 32 (by norm_num)
    · exact not_safe_of_not_prime 33 (by norm_num)
    · exact not_safe_of_not_prime 34 (by norm_num)
    · exact not_safe_of_not_prime 35 (by norm_num)
    · exact not_safe_of_not_prime 36 (by norm_num)
    · exact not_safe_of_half_not_prime 37 18 rfl (by norm_num)
    · exact not_safe_of_not_prime 38 (by norm_num)
    · exact not_safe_of_not_prime 39 (by norm_num)
    · exact not_safe_of_not_prime 40 (by norm_num)
    · exact not_safe_of_half_not_prime 41 20 rfl (by norm_num)
    · exact not_safe_of_not_prime 42 (by norm_num)
    · exact not_safe_of_half_not_prime 43 21 rfl (by norm_num)
    · exact not_safe_of_not_prime 44 (by norm_num)
    · exact not_safe_of_not_prime 45 (by norm_num)
    · exact not_safe_of_not_prime 46 (by norm_num)
private lemma sp_4 : IsSafePrime 47 := safe_of 47 23 (by norm_num) (by norm_num) rfl
private lemma nth_4 : Nat.nth IsSafePrime 4 = 47 := by rw [← cs_4]; exact Nat.nth_count sp_4
private lemma cs_5 : Nat.count IsSafePrime 59 = 5 := by
  rw [count_safe_between 47 59 (by omega), Nat.count_succ, cs_4]
  · simp [sp_4]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 48 (by norm_num)
    · exact not_safe_of_not_prime 49 (by norm_num)
    · exact not_safe_of_not_prime 50 (by norm_num)
    · exact not_safe_of_not_prime 51 (by norm_num)
    · exact not_safe_of_not_prime 52 (by norm_num)
    · exact not_safe_of_half_not_prime 53 26 rfl (by norm_num)
    · exact not_safe_of_not_prime 54 (by norm_num)
    · exact not_safe_of_not_prime 55 (by norm_num)
    · exact not_safe_of_not_prime 56 (by norm_num)
    · exact not_safe_of_not_prime 57 (by norm_num)
    · exact not_safe_of_not_prime 58 (by norm_num)
private lemma sp_5 : IsSafePrime 59 := safe_of 59 29 (by norm_num) (by norm_num) rfl
private lemma nth_5 : Nat.nth IsSafePrime 5 = 59 := by rw [← cs_5]; exact Nat.nth_count sp_5
private lemma cs_6 : Nat.count IsSafePrime 83 = 6 := by
  rw [count_safe_between 59 83 (by omega), Nat.count_succ, cs_5]
  · simp [sp_5]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 60 (by norm_num)
    · exact not_safe_of_half_not_prime 61 30 rfl (by norm_num)
    · exact not_safe_of_not_prime 62 (by norm_num)
    · exact not_safe_of_not_prime 63 (by norm_num)
    · exact not_safe_of_not_prime 64 (by norm_num)
    · exact not_safe_of_not_prime 65 (by norm_num)
    · exact not_safe_of_not_prime 66 (by norm_num)
    · exact not_safe_of_half_not_prime 67 33 rfl (by norm_num)
    · exact not_safe_of_not_prime 68 (by norm_num)
    · exact not_safe_of_not_prime 69 (by norm_num)
    · exact not_safe_of_not_prime 70 (by norm_num)
    · exact not_safe_of_half_not_prime 71 35 rfl (by norm_num)
    · exact not_safe_of_not_prime 72 (by norm_num)
    · exact not_safe_of_half_not_prime 73 36 rfl (by norm_num)
    · exact not_safe_of_not_prime 74 (by norm_num)
    · exact not_safe_of_not_prime 75 (by norm_num)
    · exact not_safe_of_not_prime 76 (by norm_num)
    · exact not_safe_of_not_prime 77 (by norm_num)
    · exact not_safe_of_not_prime 78 (by norm_num)
    · exact not_safe_of_half_not_prime 79 39 rfl (by norm_num)
    · exact not_safe_of_not_prime 80 (by norm_num)
    · exact not_safe_of_not_prime 81 (by norm_num)
    · exact not_safe_of_not_prime 82 (by norm_num)
private lemma sp_6 : IsSafePrime 83 := safe_of 83 41 (by norm_num) (by norm_num) rfl
private lemma nth_6 : Nat.nth IsSafePrime 6 = 83 := by rw [← cs_6]; exact Nat.nth_count sp_6
private lemma cs_7 : Nat.count IsSafePrime 107 = 7 := by
  rw [count_safe_between 83 107 (by omega), Nat.count_succ, cs_6]
  · simp [sp_6]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 84 (by norm_num)
    · exact not_safe_of_not_prime 85 (by norm_num)
    · exact not_safe_of_not_prime 86 (by norm_num)
    · exact not_safe_of_not_prime 87 (by norm_num)
    · exact not_safe_of_not_prime 88 (by norm_num)
    · exact not_safe_of_half_not_prime 89 44 rfl (by norm_num)
    · exact not_safe_of_not_prime 90 (by norm_num)
    · exact not_safe_of_not_prime 91 (by norm_num)
    · exact not_safe_of_not_prime 92 (by norm_num)
    · exact not_safe_of_not_prime 93 (by norm_num)
    · exact not_safe_of_not_prime 94 (by norm_num)
    · exact not_safe_of_not_prime 95 (by norm_num)
    · exact not_safe_of_not_prime 96 (by norm_num)
    · exact not_safe_of_half_not_prime 97 48 rfl (by norm_num)
    · exact not_safe_of_not_prime 98 (by norm_num)
    · exact not_safe_of_not_prime 99 (by norm_num)
    · exact not_safe_of_not_prime 100 (by norm_num)
    · exact not_safe_of_half_not_prime 101 50 rfl (by norm_num)
    · exact not_safe_of_not_prime 102 (by norm_num)
    · exact not_safe_of_half_not_prime 103 51 rfl (by norm_num)
    · exact not_safe_of_not_prime 104 (by norm_num)
    · exact not_safe_of_not_prime 105 (by norm_num)
    · exact not_safe_of_not_prime 106 (by norm_num)
private lemma sp_7 : IsSafePrime 107 := safe_of 107 53 (by norm_num) (by norm_num) rfl
private lemma nth_7 : Nat.nth IsSafePrime 7 = 107 := by rw [← cs_7]; exact Nat.nth_count sp_7
private lemma cs_8 : Nat.count IsSafePrime 167 = 8 := by
  rw [count_safe_between 107 167 (by omega), Nat.count_succ, cs_7]
  · simp [sp_7]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 108 (by norm_num)
    · exact not_safe_of_half_not_prime 109 54 rfl (by norm_num)
    · exact not_safe_of_not_prime 110 (by norm_num)
    · exact not_safe_of_not_prime 111 (by norm_num)
    · exact not_safe_of_not_prime 112 (by norm_num)
    · exact not_safe_of_half_not_prime 113 56 rfl (by norm_num)
    · exact not_safe_of_not_prime 114 (by norm_num)
    · exact not_safe_of_not_prime 115 (by norm_num)
    · exact not_safe_of_not_prime 116 (by norm_num)
    · exact not_safe_of_not_prime 117 (by norm_num)
    · exact not_safe_of_not_prime 118 (by norm_num)
    · exact not_safe_of_not_prime 119 (by norm_num)
    · exact not_safe_of_not_prime 120 (by norm_num)
    · exact not_safe_of_not_prime 121 (by norm_num)
    · exact not_safe_of_not_prime 122 (by norm_num)
    · exact not_safe_of_not_prime 123 (by norm_num)
    · exact not_safe_of_not_prime 124 (by norm_num)
    · exact not_safe_of_not_prime 125 (by norm_num)
    · exact not_safe_of_not_prime 126 (by norm_num)
    · exact not_safe_of_half_not_prime 127 63 rfl (by norm_num)
    · exact not_safe_of_not_prime 128 (by norm_num)
    · exact not_safe_of_not_prime 129 (by norm_num)
    · exact not_safe_of_not_prime 130 (by norm_num)
    · exact not_safe_of_half_not_prime 131 65 rfl (by norm_num)
    · exact not_safe_of_not_prime 132 (by norm_num)
    · exact not_safe_of_not_prime 133 (by norm_num)
    · exact not_safe_of_not_prime 134 (by norm_num)
    · exact not_safe_of_not_prime 135 (by norm_num)
    · exact not_safe_of_not_prime 136 (by norm_num)
    · exact not_safe_of_half_not_prime 137 68 rfl (by norm_num)
    · exact not_safe_of_not_prime 138 (by norm_num)
    · exact not_safe_of_half_not_prime 139 69 rfl (by norm_num)
    · exact not_safe_of_not_prime 140 (by norm_num)
    · exact not_safe_of_not_prime 141 (by norm_num)
    · exact not_safe_of_not_prime 142 (by norm_num)
    · exact not_safe_of_not_prime 143 (by norm_num)
    · exact not_safe_of_not_prime 144 (by norm_num)
    · exact not_safe_of_not_prime 145 (by norm_num)
    · exact not_safe_of_not_prime 146 (by norm_num)
    · exact not_safe_of_not_prime 147 (by norm_num)
    · exact not_safe_of_not_prime 148 (by norm_num)
    · exact not_safe_of_half_not_prime 149 74 rfl (by norm_num)
    · exact not_safe_of_not_prime 150 (by norm_num)
    · exact not_safe_of_half_not_prime 151 75 rfl (by norm_num)
    · exact not_safe_of_not_prime 152 (by norm_num)
    · exact not_safe_of_not_prime 153 (by norm_num)
    · exact not_safe_of_not_prime 154 (by norm_num)
    · exact not_safe_of_not_prime 155 (by norm_num)
    · exact not_safe_of_not_prime 156 (by norm_num)
    · exact not_safe_of_half_not_prime 157 78 rfl (by norm_num)
    · exact not_safe_of_not_prime 158 (by norm_num)
    · exact not_safe_of_not_prime 159 (by norm_num)
    · exact not_safe_of_not_prime 160 (by norm_num)
    · exact not_safe_of_not_prime 161 (by norm_num)
    · exact not_safe_of_not_prime 162 (by norm_num)
    · exact not_safe_of_half_not_prime 163 81 rfl (by norm_num)
    · exact not_safe_of_not_prime 164 (by norm_num)
    · exact not_safe_of_not_prime 165 (by norm_num)
    · exact not_safe_of_not_prime 166 (by norm_num)
private lemma sp_8 : IsSafePrime 167 := safe_of 167 83 (by norm_num) (by norm_num) rfl
private lemma nth_8 : Nat.nth IsSafePrime 8 = 167 := by rw [← cs_8]; exact Nat.nth_count sp_8
private lemma cs_9 : Nat.count IsSafePrime 179 = 9 := by
  rw [count_safe_between 167 179 (by omega), Nat.count_succ, cs_8]
  · simp [sp_8]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 168 (by norm_num)
    · exact not_safe_of_not_prime 169 (by norm_num)
    · exact not_safe_of_not_prime 170 (by norm_num)
    · exact not_safe_of_not_prime 171 (by norm_num)
    · exact not_safe_of_not_prime 172 (by norm_num)
    · exact not_safe_of_half_not_prime 173 86 rfl (by norm_num)
    · exact not_safe_of_not_prime 174 (by norm_num)
    · exact not_safe_of_not_prime 175 (by norm_num)
    · exact not_safe_of_not_prime 176 (by norm_num)
    · exact not_safe_of_not_prime 177 (by norm_num)
    · exact not_safe_of_not_prime 178 (by norm_num)
private lemma sp_9 : IsSafePrime 179 := safe_of 179 89 (by norm_num) (by norm_num) rfl
private lemma nth_9 : Nat.nth IsSafePrime 9 = 179 := by rw [← cs_9]; exact Nat.nth_count sp_9
private lemma cs_10 : Nat.count IsSafePrime 227 = 10 := by
  rw [count_safe_between 179 227 (by omega), Nat.count_succ, cs_9]
  · simp [sp_9]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 180 (by norm_num)
    · exact not_safe_of_half_not_prime 181 90 rfl (by norm_num)
    · exact not_safe_of_not_prime 182 (by norm_num)
    · exact not_safe_of_not_prime 183 (by norm_num)
    · exact not_safe_of_not_prime 184 (by norm_num)
    · exact not_safe_of_not_prime 185 (by norm_num)
    · exact not_safe_of_not_prime 186 (by norm_num)
    · exact not_safe_of_not_prime 187 (by norm_num)
    · exact not_safe_of_not_prime 188 (by norm_num)
    · exact not_safe_of_not_prime 189 (by norm_num)
    · exact not_safe_of_not_prime 190 (by norm_num)
    · exact not_safe_of_half_not_prime 191 95 rfl (by norm_num)
    · exact not_safe_of_not_prime 192 (by norm_num)
    · exact not_safe_of_half_not_prime 193 96 rfl (by norm_num)
    · exact not_safe_of_not_prime 194 (by norm_num)
    · exact not_safe_of_not_prime 195 (by norm_num)
    · exact not_safe_of_not_prime 196 (by norm_num)
    · exact not_safe_of_half_not_prime 197 98 rfl (by norm_num)
    · exact not_safe_of_not_prime 198 (by norm_num)
    · exact not_safe_of_half_not_prime 199 99 rfl (by norm_num)
    · exact not_safe_of_not_prime 200 (by norm_num)
    · exact not_safe_of_not_prime 201 (by norm_num)
    · exact not_safe_of_not_prime 202 (by norm_num)
    · exact not_safe_of_not_prime 203 (by norm_num)
    · exact not_safe_of_not_prime 204 (by norm_num)
    · exact not_safe_of_not_prime 205 (by norm_num)
    · exact not_safe_of_not_prime 206 (by norm_num)
    · exact not_safe_of_not_prime 207 (by norm_num)
    · exact not_safe_of_not_prime 208 (by norm_num)
    · exact not_safe_of_not_prime 209 (by norm_num)
    · exact not_safe_of_not_prime 210 (by norm_num)
    · exact not_safe_of_half_not_prime 211 105 rfl (by norm_num)
    · exact not_safe_of_not_prime 212 (by norm_num)
    · exact not_safe_of_not_prime 213 (by norm_num)
    · exact not_safe_of_not_prime 214 (by norm_num)
    · exact not_safe_of_not_prime 215 (by norm_num)
    · exact not_safe_of_not_prime 216 (by norm_num)
    · exact not_safe_of_not_prime 217 (by norm_num)
    · exact not_safe_of_not_prime 218 (by norm_num)
    · exact not_safe_of_not_prime 219 (by norm_num)
    · exact not_safe_of_not_prime 220 (by norm_num)
    · exact not_safe_of_not_prime 221 (by norm_num)
    · exact not_safe_of_not_prime 222 (by norm_num)
    · exact not_safe_of_half_not_prime 223 111 rfl (by norm_num)
    · exact not_safe_of_not_prime 224 (by norm_num)
    · exact not_safe_of_not_prime 225 (by norm_num)
    · exact not_safe_of_not_prime 226 (by norm_num)
private lemma sp_10 : IsSafePrime 227 := safe_of 227 113 (by norm_num) (by norm_num) rfl
private lemma nth_10 : Nat.nth IsSafePrime 10 = 227 := by rw [← cs_10]; exact Nat.nth_count sp_10
private lemma cs_11 : Nat.count IsSafePrime 263 = 11 := by
  rw [count_safe_between 227 263 (by omega), Nat.count_succ, cs_10]
  · simp [sp_10]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 228 (by norm_num)
    · exact not_safe_of_half_not_prime 229 114 rfl (by norm_num)
    · exact not_safe_of_not_prime 230 (by norm_num)
    · exact not_safe_of_not_prime 231 (by norm_num)
    · exact not_safe_of_not_prime 232 (by norm_num)
    · exact not_safe_of_half_not_prime 233 116 rfl (by norm_num)
    · exact not_safe_of_not_prime 234 (by norm_num)
    · exact not_safe_of_not_prime 235 (by norm_num)
    · exact not_safe_of_not_prime 236 (by norm_num)
    · exact not_safe_of_not_prime 237 (by norm_num)
    · exact not_safe_of_not_prime 238 (by norm_num)
    · exact not_safe_of_half_not_prime 239 119 rfl (by norm_num)
    · exact not_safe_of_not_prime 240 (by norm_num)
    · exact not_safe_of_half_not_prime 241 120 rfl (by norm_num)
    · exact not_safe_of_not_prime 242 (by norm_num)
    · exact not_safe_of_not_prime 243 (by norm_num)
    · exact not_safe_of_not_prime 244 (by norm_num)
    · exact not_safe_of_not_prime 245 (by norm_num)
    · exact not_safe_of_not_prime 246 (by norm_num)
    · exact not_safe_of_not_prime 247 (by norm_num)
    · exact not_safe_of_not_prime 248 (by norm_num)
    · exact not_safe_of_not_prime 249 (by norm_num)
    · exact not_safe_of_not_prime 250 (by norm_num)
    · exact not_safe_of_half_not_prime 251 125 rfl (by norm_num)
    · exact not_safe_of_not_prime 252 (by norm_num)
    · exact not_safe_of_not_prime 253 (by norm_num)
    · exact not_safe_of_not_prime 254 (by norm_num)
    · exact not_safe_of_not_prime 255 (by norm_num)
    · exact not_safe_of_not_prime 256 (by norm_num)
    · exact not_safe_of_half_not_prime 257 128 rfl (by norm_num)
    · exact not_safe_of_not_prime 258 (by norm_num)
    · exact not_safe_of_not_prime 259 (by norm_num)
    · exact not_safe_of_not_prime 260 (by norm_num)
    · exact not_safe_of_not_prime 261 (by norm_num)
    · exact not_safe_of_not_prime 262 (by norm_num)
private lemma sp_11 : IsSafePrime 263 := safe_of 263 131 (by norm_num) (by norm_num) rfl
private lemma nth_11 : Nat.nth IsSafePrime 11 = 263 := by rw [← cs_11]; exact Nat.nth_count sp_11
private lemma cs_12 : Nat.count IsSafePrime 347 = 12 := by
  rw [count_safe_between 263 347 (by omega), Nat.count_succ, cs_11]
  · simp [sp_11]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 264 (by norm_num)
    · exact not_safe_of_not_prime 265 (by norm_num)
    · exact not_safe_of_not_prime 266 (by norm_num)
    · exact not_safe_of_not_prime 267 (by norm_num)
    · exact not_safe_of_not_prime 268 (by norm_num)
    · exact not_safe_of_half_not_prime 269 134 rfl (by norm_num)
    · exact not_safe_of_not_prime 270 (by norm_num)
    · exact not_safe_of_half_not_prime 271 135 rfl (by norm_num)
    · exact not_safe_of_not_prime 272 (by norm_num)
    · exact not_safe_of_not_prime 273 (by norm_num)
    · exact not_safe_of_not_prime 274 (by norm_num)
    · exact not_safe_of_not_prime 275 (by norm_num)
    · exact not_safe_of_not_prime 276 (by norm_num)
    · exact not_safe_of_half_not_prime 277 138 rfl (by norm_num)
    · exact not_safe_of_not_prime 278 (by norm_num)
    · exact not_safe_of_not_prime 279 (by norm_num)
    · exact not_safe_of_not_prime 280 (by norm_num)
    · exact not_safe_of_half_not_prime 281 140 rfl (by norm_num)
    · exact not_safe_of_not_prime 282 (by norm_num)
    · exact not_safe_of_half_not_prime 283 141 rfl (by norm_num)
    · exact not_safe_of_not_prime 284 (by norm_num)
    · exact not_safe_of_not_prime 285 (by norm_num)
    · exact not_safe_of_not_prime 286 (by norm_num)
    · exact not_safe_of_not_prime 287 (by norm_num)
    · exact not_safe_of_not_prime 288 (by norm_num)
    · exact not_safe_of_not_prime 289 (by norm_num)
    · exact not_safe_of_not_prime 290 (by norm_num)
    · exact not_safe_of_not_prime 291 (by norm_num)
    · exact not_safe_of_not_prime 292 (by norm_num)
    · exact not_safe_of_half_not_prime 293 146 rfl (by norm_num)
    · exact not_safe_of_not_prime 294 (by norm_num)
    · exact not_safe_of_not_prime 295 (by norm_num)
    · exact not_safe_of_not_prime 296 (by norm_num)
    · exact not_safe_of_not_prime 297 (by norm_num)
    · exact not_safe_of_not_prime 298 (by norm_num)
    · exact not_safe_of_not_prime 299 (by norm_num)
    · exact not_safe_of_not_prime 300 (by norm_num)
    · exact not_safe_of_not_prime 301 (by norm_num)
    · exact not_safe_of_not_prime 302 (by norm_num)
    · exact not_safe_of_not_prime 303 (by norm_num)
    · exact not_safe_of_not_prime 304 (by norm_num)
    · exact not_safe_of_not_prime 305 (by norm_num)
    · exact not_safe_of_not_prime 306 (by norm_num)
    · exact not_safe_of_half_not_prime 307 153 rfl (by norm_num)
    · exact not_safe_of_not_prime 308 (by norm_num)
    · exact not_safe_of_not_prime 309 (by norm_num)
    · exact not_safe_of_not_prime 310 (by norm_num)
    · exact not_safe_of_half_not_prime 311 155 rfl (by norm_num)
    · exact not_safe_of_not_prime 312 (by norm_num)
    · exact not_safe_of_half_not_prime 313 156 rfl (by norm_num)
    · exact not_safe_of_not_prime 314 (by norm_num)
    · exact not_safe_of_not_prime 315 (by norm_num)
    · exact not_safe_of_not_prime 316 (by norm_num)
    · exact not_safe_of_half_not_prime 317 158 rfl (by norm_num)
    · exact not_safe_of_not_prime 318 (by norm_num)
    · exact not_safe_of_not_prime 319 (by norm_num)
    · exact not_safe_of_not_prime 320 (by norm_num)
    · exact not_safe_of_not_prime 321 (by norm_num)
    · exact not_safe_of_not_prime 322 (by norm_num)
    · exact not_safe_of_not_prime 323 (by norm_num)
    · exact not_safe_of_not_prime 324 (by norm_num)
    · exact not_safe_of_not_prime 325 (by norm_num)
    · exact not_safe_of_not_prime 326 (by norm_num)
    · exact not_safe_of_not_prime 327 (by norm_num)
    · exact not_safe_of_not_prime 328 (by norm_num)
    · exact not_safe_of_not_prime 329 (by norm_num)
    · exact not_safe_of_not_prime 330 (by norm_num)
    · exact not_safe_of_half_not_prime 331 165 rfl (by norm_num)
    · exact not_safe_of_not_prime 332 (by norm_num)
    · exact not_safe_of_not_prime 333 (by norm_num)
    · exact not_safe_of_not_prime 334 (by norm_num)
    · exact not_safe_of_not_prime 335 (by norm_num)
    · exact not_safe_of_not_prime 336 (by norm_num)
    · exact not_safe_of_half_not_prime 337 168 rfl (by norm_num)
    · exact not_safe_of_not_prime 338 (by norm_num)
    · exact not_safe_of_not_prime 339 (by norm_num)
    · exact not_safe_of_not_prime 340 (by norm_num)
    · exact not_safe_of_not_prime 341 (by norm_num)
    · exact not_safe_of_not_prime 342 (by norm_num)
    · exact not_safe_of_not_prime 343 (by norm_num)
    · exact not_safe_of_not_prime 344 (by norm_num)
    · exact not_safe_of_not_prime 345 (by norm_num)
    · exact not_safe_of_not_prime 346 (by norm_num)
private lemma sp_12 : IsSafePrime 347 := safe_of 347 173 (by norm_num) (by norm_num) rfl
private lemma nth_12 : Nat.nth IsSafePrime 12 = 347 := by rw [← cs_12]; exact Nat.nth_count sp_12
private lemma cs_13 : Nat.count IsSafePrime 359 = 13 := by
  rw [count_safe_between 347 359 (by omega), Nat.count_succ, cs_12]
  · simp [sp_12]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 348 (by norm_num)
    · exact not_safe_of_half_not_prime 349 174 rfl (by norm_num)
    · exact not_safe_of_not_prime 350 (by norm_num)
    · exact not_safe_of_not_prime 351 (by norm_num)
    · exact not_safe_of_not_prime 352 (by norm_num)
    · exact not_safe_of_half_not_prime 353 176 rfl (by norm_num)
    · exact not_safe_of_not_prime 354 (by norm_num)
    · exact not_safe_of_not_prime 355 (by norm_num)
    · exact not_safe_of_not_prime 356 (by norm_num)
    · exact not_safe_of_not_prime 357 (by norm_num)
    · exact not_safe_of_not_prime 358 (by norm_num)
private lemma sp_13 : IsSafePrime 359 := safe_of 359 179 (by norm_num) (by norm_num) rfl
private lemma nth_13 : Nat.nth IsSafePrime 13 = 359 := by rw [← cs_13]; exact Nat.nth_count sp_13
private lemma cs_14 : Nat.count IsSafePrime 383 = 14 := by
  rw [count_safe_between 359 383 (by omega), Nat.count_succ, cs_13]
  · simp [sp_13]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 360 (by norm_num)
    · exact not_safe_of_not_prime 361 (by norm_num)
    · exact not_safe_of_not_prime 362 (by norm_num)
    · exact not_safe_of_not_prime 363 (by norm_num)
    · exact not_safe_of_not_prime 364 (by norm_num)
    · exact not_safe_of_not_prime 365 (by norm_num)
    · exact not_safe_of_not_prime 366 (by norm_num)
    · exact not_safe_of_half_not_prime 367 183 rfl (by norm_num)
    · exact not_safe_of_not_prime 368 (by norm_num)
    · exact not_safe_of_not_prime 369 (by norm_num)
    · exact not_safe_of_not_prime 370 (by norm_num)
    · exact not_safe_of_not_prime 371 (by norm_num)
    · exact not_safe_of_not_prime 372 (by norm_num)
    · exact not_safe_of_half_not_prime 373 186 rfl (by norm_num)
    · exact not_safe_of_not_prime 374 (by norm_num)
    · exact not_safe_of_not_prime 375 (by norm_num)
    · exact not_safe_of_not_prime 376 (by norm_num)
    · exact not_safe_of_not_prime 377 (by norm_num)
    · exact not_safe_of_not_prime 378 (by norm_num)
    · exact not_safe_of_half_not_prime 379 189 rfl (by norm_num)
    · exact not_safe_of_not_prime 380 (by norm_num)
    · exact not_safe_of_not_prime 381 (by norm_num)
    · exact not_safe_of_not_prime 382 (by norm_num)
private lemma sp_14 : IsSafePrime 383 := safe_of 383 191 (by norm_num) (by norm_num) rfl
private lemma nth_14 : Nat.nth IsSafePrime 14 = 383 := by rw [← cs_14]; exact Nat.nth_count sp_14
private lemma cs_15 : Nat.count IsSafePrime 467 = 15 := by
  rw [count_safe_between 383 467 (by omega), Nat.count_succ, cs_14]
  · simp [sp_14]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 384 (by norm_num)
    · exact not_safe_of_not_prime 385 (by norm_num)
    · exact not_safe_of_not_prime 386 (by norm_num)
    · exact not_safe_of_not_prime 387 (by norm_num)
    · exact not_safe_of_not_prime 388 (by norm_num)
    · exact not_safe_of_half_not_prime 389 194 rfl (by norm_num)
    · exact not_safe_of_not_prime 390 (by norm_num)
    · exact not_safe_of_not_prime 391 (by norm_num)
    · exact not_safe_of_not_prime 392 (by norm_num)
    · exact not_safe_of_not_prime 393 (by norm_num)
    · exact not_safe_of_not_prime 394 (by norm_num)
    · exact not_safe_of_not_prime 395 (by norm_num)
    · exact not_safe_of_not_prime 396 (by norm_num)
    · exact not_safe_of_half_not_prime 397 198 rfl (by norm_num)
    · exact not_safe_of_not_prime 398 (by norm_num)
    · exact not_safe_of_not_prime 399 (by norm_num)
    · exact not_safe_of_not_prime 400 (by norm_num)
    · exact not_safe_of_half_not_prime 401 200 rfl (by norm_num)
    · exact not_safe_of_not_prime 402 (by norm_num)
    · exact not_safe_of_not_prime 403 (by norm_num)
    · exact not_safe_of_not_prime 404 (by norm_num)
    · exact not_safe_of_not_prime 405 (by norm_num)
    · exact not_safe_of_not_prime 406 (by norm_num)
    · exact not_safe_of_not_prime 407 (by norm_num)
    · exact not_safe_of_not_prime 408 (by norm_num)
    · exact not_safe_of_half_not_prime 409 204 rfl (by norm_num)
    · exact not_safe_of_not_prime 410 (by norm_num)
    · exact not_safe_of_not_prime 411 (by norm_num)
    · exact not_safe_of_not_prime 412 (by norm_num)
    · exact not_safe_of_not_prime 413 (by norm_num)
    · exact not_safe_of_not_prime 414 (by norm_num)
    · exact not_safe_of_not_prime 415 (by norm_num)
    · exact not_safe_of_not_prime 416 (by norm_num)
    · exact not_safe_of_not_prime 417 (by norm_num)
    · exact not_safe_of_not_prime 418 (by norm_num)
    · exact not_safe_of_half_not_prime 419 209 rfl (by norm_num)
    · exact not_safe_of_not_prime 420 (by norm_num)
    · exact not_safe_of_half_not_prime 421 210 rfl (by norm_num)
    · exact not_safe_of_not_prime 422 (by norm_num)
    · exact not_safe_of_not_prime 423 (by norm_num)
    · exact not_safe_of_not_prime 424 (by norm_num)
    · exact not_safe_of_not_prime 425 (by norm_num)
    · exact not_safe_of_not_prime 426 (by norm_num)
    · exact not_safe_of_not_prime 427 (by norm_num)
    · exact not_safe_of_not_prime 428 (by norm_num)
    · exact not_safe_of_not_prime 429 (by norm_num)
    · exact not_safe_of_not_prime 430 (by norm_num)
    · exact not_safe_of_half_not_prime 431 215 rfl (by norm_num)
    · exact not_safe_of_not_prime 432 (by norm_num)
    · exact not_safe_of_half_not_prime 433 216 rfl (by norm_num)
    · exact not_safe_of_not_prime 434 (by norm_num)
    · exact not_safe_of_not_prime 435 (by norm_num)
    · exact not_safe_of_not_prime 436 (by norm_num)
    · exact not_safe_of_not_prime 437 (by norm_num)
    · exact not_safe_of_not_prime 438 (by norm_num)
    · exact not_safe_of_half_not_prime 439 219 rfl (by norm_num)
    · exact not_safe_of_not_prime 440 (by norm_num)
    · exact not_safe_of_not_prime 441 (by norm_num)
    · exact not_safe_of_not_prime 442 (by norm_num)
    · exact not_safe_of_half_not_prime 443 221 rfl (by norm_num)
    · exact not_safe_of_not_prime 444 (by norm_num)
    · exact not_safe_of_not_prime 445 (by norm_num)
    · exact not_safe_of_not_prime 446 (by norm_num)
    · exact not_safe_of_not_prime 447 (by norm_num)
    · exact not_safe_of_not_prime 448 (by norm_num)
    · exact not_safe_of_half_not_prime 449 224 rfl (by norm_num)
    · exact not_safe_of_not_prime 450 (by norm_num)
    · exact not_safe_of_not_prime 451 (by norm_num)
    · exact not_safe_of_not_prime 452 (by norm_num)
    · exact not_safe_of_not_prime 453 (by norm_num)
    · exact not_safe_of_not_prime 454 (by norm_num)
    · exact not_safe_of_not_prime 455 (by norm_num)
    · exact not_safe_of_not_prime 456 (by norm_num)
    · exact not_safe_of_half_not_prime 457 228 rfl (by norm_num)
    · exact not_safe_of_not_prime 458 (by norm_num)
    · exact not_safe_of_not_prime 459 (by norm_num)
    · exact not_safe_of_not_prime 460 (by norm_num)
    · exact not_safe_of_half_not_prime 461 230 rfl (by norm_num)
    · exact not_safe_of_not_prime 462 (by norm_num)
    · exact not_safe_of_half_not_prime 463 231 rfl (by norm_num)
    · exact not_safe_of_not_prime 464 (by norm_num)
    · exact not_safe_of_not_prime 465 (by norm_num)
    · exact not_safe_of_not_prime 466 (by norm_num)
private lemma sp_15 : IsSafePrime 467 := safe_of 467 233 (by norm_num) (by norm_num) rfl
private lemma nth_15 : Nat.nth IsSafePrime 15 = 467 := by rw [← cs_15]; exact Nat.nth_count sp_15
private lemma cs_16 : Nat.count IsSafePrime 479 = 16 := by
  rw [count_safe_between 467 479 (by omega), Nat.count_succ, cs_15]
  · simp [sp_15]
  · intro m h1 h2; interval_cases m
    · exact not_safe_of_not_prime 468 (by norm_num)
    · exact not_safe_of_not_prime 469 (by norm_num)
    · exact not_safe_of_not_prime 470 (by norm_num)
    · exact not_safe_of_not_prime 471 (by norm_num)
    · exact not_safe_of_not_prime 472 (by norm_num)
    · exact not_safe_of_not_prime 473 (by norm_num)
    · exact not_safe_of_not_prime 474 (by norm_num)
    · exact not_safe_of_not_prime 475 (by norm_num)
    · exact not_safe_of_not_prime 476 (by norm_num)
    · exact not_safe_of_not_prime 477 (by norm_num)
    · exact not_safe_of_not_prime 478 (by norm_num)
private lemma sp_16 : IsSafePrime 479 := safe_of 479 239 (by norm_num) (by norm_num) rfl
private lemma nth_16 : Nat.nth IsSafePrime 16 = 479 := by rw [← cs_16]; exact Nat.nth_count sp_16

private lemma psum_0 : ∑ i ∈ Finset.range 0, Nat.nth IsSafePrime i = 0 := rfl
private lemma psum_1 : ∑ i ∈ Finset.range 1, Nat.nth IsSafePrime i = 5 := by
  rw [Finset.sum_range_succ, psum_0, nth_0]
private lemma psum_2 : ∑ i ∈ Finset.range 2, Nat.nth IsSafePrime i = 12 := by
  rw [Finset.sum_range_succ, psum_1, nth_1]
private lemma psum_3 : ∑ i ∈ Finset.range 3, Nat.nth IsSafePrime i = 23 := by
  rw [Finset.sum_range_succ, psum_2, nth_2]
private lemma psum_4 : ∑ i ∈ Finset.range 4, Nat.nth IsSafePrime i = 46 := by
  rw [Finset.sum_range_succ, psum_3, nth_3]
private lemma psum_5 : ∑ i ∈ Finset.range 5, Nat.nth IsSafePrime i = 93 := by
  rw [Finset.sum_range_succ, psum_4, nth_4]
private lemma psum_6 : ∑ i ∈ Finset.range 6, Nat.nth IsSafePrime i = 152 := by
  rw [Finset.sum_range_succ, psum_5, nth_5]
private lemma psum_7 : ∑ i ∈ Finset.range 7, Nat.nth IsSafePrime i = 235 := by
  rw [Finset.sum_range_succ, psum_6, nth_6]
private lemma psum_8 : ∑ i ∈ Finset.range 8, Nat.nth IsSafePrime i = 342 := by
  rw [Finset.sum_range_succ, psum_7, nth_7]
private lemma psum_9 : ∑ i ∈ Finset.range 9, Nat.nth IsSafePrime i = 509 := by
  rw [Finset.sum_range_succ, psum_8, nth_8]
private lemma psum_10 : ∑ i ∈ Finset.range 10, Nat.nth IsSafePrime i = 688 := by
  rw [Finset.sum_range_succ, psum_9, nth_9]
private lemma psum_11 : ∑ i ∈ Finset.range 11, Nat.nth IsSafePrime i = 915 := by
  rw [Finset.sum_range_succ, psum_10, nth_10]
private lemma psum_12 : ∑ i ∈ Finset.range 12, Nat.nth IsSafePrime i = 1178 := by
  rw [Finset.sum_range_succ, psum_11, nth_11]
private lemma psum_13 : ∑ i ∈ Finset.range 13, Nat.nth IsSafePrime i = 1525 := by
  rw [Finset.sum_range_succ, psum_12, nth_12]
private lemma psum_14 : ∑ i ∈ Finset.range 14, Nat.nth IsSafePrime i = 1884 := by
  rw [Finset.sum_range_succ, psum_13, nth_13]
private lemma psum_15 : ∑ i ∈ Finset.range 15, Nat.nth IsSafePrime i = 2267 := by
  rw [Finset.sum_range_succ, psum_14, nth_14]
private lemma psum_16 : ∑ i ∈ Finset.range 16, Nat.nth IsSafePrime i = 2734 := by
  rw [Finset.sum_range_succ, psum_15, nth_15]
private lemma psum_17 : ∑ i ∈ Finset.range 17, Nat.nth IsSafePrime i = 3213 := by
  rw [Finset.sum_range_succ, psum_16, nth_16]

theorem OMA.solution : OMA.R_oeis_a066868_R1.H1 := by
  intro n h60
  interval_cases n
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨10, by omega, by rw [psum_10]; norm_num⟩
  · exact ⟨5, by omega, by rw [psum_5]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨12, by omega, by rw [psum_12]; norm_num⟩
  · exact ⟨5, by omega, by rw [psum_5]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨4, by omega, by rw [psum_4]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨4, by omega, by rw [psum_4]; norm_num⟩
  · exact ⟨5, by omega, by rw [psum_5]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨3, by omega, by rw [psum_3]; norm_num⟩
  · exact ⟨4, by omega, by rw [psum_4]; norm_num⟩
  · exact ⟨7, by omega, by rw [psum_7]; norm_num⟩
  · exact ⟨12, by omega, by rw [psum_12]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨4, by omega, by rw [psum_4]; norm_num⟩
  · exact ⟨7, by omega, by rw [psum_7]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨3, by omega, by rw [psum_3]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨4, by omega, by rw [psum_4]; norm_num⟩
  · exact ⟨5, by omega, by rw [psum_5]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨4, by omega, by rw [psum_4]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨6, by omega, by rw [psum_6]; norm_num⟩
  · exact ⟨17, by omega, by rw [psum_17]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨4, by omega, by rw [psum_4]; norm_num⟩
  · exact ⟨3, by omega, by rw [psum_3]; norm_num⟩
  · exact ⟨6, by omega, by rw [psum_6]; norm_num⟩
  · exact ⟨5, by omega, by rw [psum_5]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨3, by omega, by rw [psum_3]; norm_num⟩
  · exact ⟨4, by omega, by rw [psum_4]; norm_num⟩
  · exact ⟨11, by omega, by rw [psum_11]; norm_num⟩
  · exact ⟨12, by omega, by rw [psum_12]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨1, by omega, by rw [psum_1]; norm_num⟩
  · exact ⟨4, by omega, by rw [psum_4]; norm_num⟩
  · exact ⟨5, by omega, by rw [psum_5]; norm_num⟩
  · exact ⟨2, by omega, by rw [psum_2]; norm_num⟩
  · exact ⟨3, by omega, by rw [psum_3]; norm_num⟩
