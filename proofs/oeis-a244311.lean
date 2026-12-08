import OMAStatements.S_oeis_a244311

namespace OMA.X_oeis_a244311

open OMA.S_oeis_a244311

def modPower (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    let r := modPower m a k (e / 2)
    (r * r * (if e % 2 = 0 then 1 else a)) % m

theorem modPower_spec (m a k : ℕ) {e : ℕ} (he : e < 2 ^ k) :
    (modPower m a k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h, modPower, ZMod.natCast_mod]
  | succ k ih =>
    have hhalf : e / 2 < 2 ^ k := by
      rw [pow_succ] at he
      omega
    simp only [modPower, ZMod.natCast_mod, Nat.cast_mul, ih hhalf]
    have hs : e = e / 2 * 2 + e % 2 := by omega
    conv_rhs => rw [hs, pow_add, pow_mul, pow_two]
    rcases (show e % 2 = 0 ∨ e % 2 = 1 by omega) with h | h <;> simp [h]

theorem prime_dvd_product {p : ℕ} (hp : p.Prime) {ps : List ℕ}
    (h : p ∣ ps.prod) : ∃ q ∈ ps, p ∣ q := by
  induction ps with
  | nil => exact (hp.ne_one (Nat.dvd_one.mp h)).elim
  | cons q qs ih =>
    rcases hp.dvd_mul.mp h with hq | hqs
    · exact ⟨q, by simp, hq⟩
    · obtain ⟨r, hr, hpr⟩ := ih hqs
      exact ⟨r, by simp [hr], hpr⟩

theorem prime_from_certificate (p a : ℕ) (ps : List ℕ) (hps : ps.prod = p - 1)
    (hbound : p - 1 < 2 ^ 32)
    (hhigh : (modPower p a 32 (p - 1) : ZMod p) = 1)
    (hlow : ∀ q ∈ ps, q.Prime ∧ (modPower p a 32 ((p - 1) / q) : ZMod p) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rwa [← modPower_spec p a 32 hbound]
  · intro q hq hd
    rw [← hps] at hd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_product hq hd
    obtain ⟨hp, hpow⟩ := hlow r hr
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqr
    subst q
    have hsmall := (Nat.div_le_self (p - 1) r).trans_lt hbound
    rwa [← modPower_spec p a 32 hsmall]

set_option maxRecDepth 4000 in
theorem prime_109101901 : Nat.Prime 109101901 := by
  apply prime_from_certificate 109101901 6 [2, 2, 3, 5, 5, 37, 9829]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_113111311 : Nat.Prime 113111311 := by
  apply prime_from_certificate 113111311 6 [2, 3, 5, 13, 29, 73, 137]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_139131931 : Nat.Prime 139131931 := by
  apply prime_from_certificate 139131931 2 [2, 3, 5, 7, 223, 2971]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_306653 : Nat.Prime 306653 := by
  apply prime_from_certificate 306653 2 [2, 2, 31, 2473]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_193191391 : Nat.Prime 193191391 := by
  apply prime_from_certificate 193191391 6 [2, 3, 3, 5, 7, 306653]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨prime_306653, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_472193 : Nat.Prime 472193 := by
  apply prime_from_certificate 472193 3 [2, 2, 2, 2, 2, 2, 2, 7, 17, 31]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_19832107 : Nat.Prime 19832107 := by
  apply prime_from_certificate 19832107 2 [2, 3, 7, 472193]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨prime_472193, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_317313713 : Nat.Prime 317313713 := by
  apply prime_from_certificate 317313713 3 [2, 2, 2, 2, 19832107]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨prime_19832107, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_6371791 : Nat.Prime 6371791 := by
  apply prime_from_certificate 6371791 3 [2, 3, 5, 47, 4519]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_331333133 : Nat.Prime 331333133 := by
  apply prime_from_certificate 331333133 2 [2, 2, 13, 6371791]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨prime_6371791, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_1151413 : Nat.Prime 1151413 := by
  apply prime_from_certificate 1151413 2 [2, 2, 3, 229, 419]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_41450869 : Nat.Prime 41450869 := by
  apply prime_from_certificate 41450869 6 [2, 2, 3, 3, 1151413]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨prime_1151413, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_911919119 : Nat.Prime 911919119 := by
  apply prime_from_certificate 911919119 13 [2, 11, 41450869]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨prime_41450869, by decide⟩

set_option maxRecDepth 4000 in
theorem prime_991999199 : Nat.Prime 991999199 := by
  apply prime_from_certificate 991999199 7 [2, 17, 53, 211, 2609]
  · decide
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩

def agrees (p : ℕ) : Prop :=
  (p.Prime ∧ (transform p).Prime ↔
    p ∈ ({13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ))

theorem agrees_109 : agrees 109 := by
  have ht : (transform 109).Prime := by
    change Nat.Prime 109101901
    exact prime_109101901
  exact iff_of_true ⟨by norm_num, ht⟩ (by simp)

theorem agrees_113 : agrees 113 := by
  have ht : (transform 113).Prime := by
    change Nat.Prime 113111311
    exact prime_113111311
  exact iff_of_true ⟨by norm_num, ht⟩ (by simp)

theorem agrees_139 : agrees 139 := by
  have ht : (transform 139).Prime := by
    change Nat.Prime 139131931
    exact prime_139131931
  exact iff_of_true ⟨by norm_num, ht⟩ (by simp)

theorem agrees_193 : agrees 193 := by
  have ht : (transform 193).Prime := by
    change Nat.Prime 193191391
    exact prime_193191391
  exact iff_of_true ⟨by norm_num, ht⟩ (by simp)

theorem agrees_317 : agrees 317 := by
  have ht : (transform 317).Prime := by
    change Nat.Prime 317313713
    exact prime_317313713
  exact iff_of_true ⟨by norm_num, ht⟩ (by simp)

theorem agrees_331 : agrees 331 := by
  have ht : (transform 331).Prime := by
    change Nat.Prime 331333133
    exact prime_331333133
  exact iff_of_true ⟨by norm_num, ht⟩ (by simp)

theorem agrees_911 : agrees 911 := by
  have ht : (transform 911).Prime := by
    change Nat.Prime 911919119
    exact prime_911919119
  exact iff_of_true ⟨by norm_num, ht⟩ (by simp)

theorem agrees_991 : agrees 991 := by
  have ht : (transform 991).Prime := by
    change Nat.Prime 991999199
    exact prime_991999199
  exact iff_of_true ⟨by norm_num, ht⟩ (by simp)

theorem agrees_13 : agrees 13 := by norm_num [agrees, transform]
theorem agrees_19 : agrees 19 := by norm_num [agrees, transform]
theorem agrees_31 : agrees 31 := by norm_num [agrees, transform]
theorem agrees_37 : agrees 37 := by norm_num [agrees, transform]
theorem agrees_79 : agrees 79 := by norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_0 (p : ℕ) (lo : 10 ≤ p) (hi : p < 100) : agrees p := by
  interval_cases p <;> first
  | exact agrees_13
  | exact agrees_19
  | exact agrees_31
  | exact agrees_37
  | exact agrees_79
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_1 (p : ℕ) (lo : 100 ≤ p) (hi : p < 200) : agrees p := by
  interval_cases p <;> first
  | exact agrees_109
  | exact agrees_113
  | exact agrees_139
  | exact agrees_193
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_2 (p : ℕ) (lo : 200 ≤ p) (hi : p < 300) : agrees p := by
  interval_cases p <;> first
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_3 (p : ℕ) (lo : 300 ≤ p) (hi : p < 400) : agrees p := by
  interval_cases p <;> first
  | exact agrees_317
  | exact agrees_331
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_4 (p : ℕ) (lo : 400 ≤ p) (hi : p < 500) : agrees p := by
  interval_cases p <;> first
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_5 (p : ℕ) (lo : 500 ≤ p) (hi : p < 600) : agrees p := by
  interval_cases p <;> first
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_6 (p : ℕ) (lo : 600 ≤ p) (hi : p < 700) : agrees p := by
  interval_cases p <;> first
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_7 (p : ℕ) (lo : 700 ≤ p) (hi : p < 800) : agrees p := by
  interval_cases p <;> first
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_8 (p : ℕ) (lo : 800 ≤ p) (hi : p < 900) : agrees p := by
  interval_cases p <;> first
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_9 (p : ℕ) (lo : 900 ≤ p) (hi : p < 1000) : agrees p := by
  interval_cases p <;> first
  | exact agrees_911
  | exact agrees_991
  | apply iff_of_false
    · rintro ⟨hp, _⟩
      revert hp
      norm_num
    · simp
  | norm_num [agrees, transform]

set_option maxRecDepth 4000 in
theorem checked_range (p : ℕ) (lo : 10 ≤ p) (hi : p < 1000) : agrees p := by
  by_cases h100 : p < 100
  · exact checked_0 p (by omega) h100
  by_cases h200 : p < 200
  · exact checked_1 p (by omega) h200
  by_cases h300 : p < 300
  · exact checked_2 p (by omega) h300
  by_cases h400 : p < 400
  · exact checked_3 p (by omega) h400
  by_cases h500 : p < 500
  · exact checked_4 p (by omega) h500
  by_cases h600 : p < 600
  · exact checked_5 p (by omega) h600
  by_cases h700 : p < 700
  · exact checked_6 p (by omega) h700
  by_cases h800 : p < 800
  · exact checked_7 p (by omega) h800
  by_cases h900 : p < 900
  · exact checked_8 p (by omega) h900
  exact checked_9 p (by omega) hi

end OMA.X_oeis_a244311

theorem OMA.solution : type_of% @OMA.S_oeis_a244311.main := by
  exact OMA.X_oeis_a244311.checked_range
