import OMAStatements.S_mo_326224

open OMA.S_mo_326224

namespace OMA.P_mo_326224

lemma power_entry (n : ℕ) : entry n (2 ^ n) := by
  unfold entry
  have h : 0 < (2 : ℕ) ^ n := by positivity
  omega

lemma proj_power (m n : ℕ) (h : m ≤ n) : project m (2 ^ n) = 2 ^ m := by
  unfold project
  rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow (2 : ℕ) h), if_pos rfl]

lemma proj_self (n x : ℕ) (h : entry n x) : project n x = x := by
  rcases h with ⟨hl, hu⟩
  by_cases he : x = 2 ^ n
  · subst x
    exact proj_power n n le_rfl
  · have ht : x < 2 ^ n := by omega
    unfold project
    rw [Nat.mod_eq_of_lt ht, if_neg (by omega)]

lemma half_entry (n : ℕ) : entry (n + 1) (2 ^ n) := by
  unfold entry
  rw [pow_succ]
  have h : 0 < (2 : ℕ) ^ n := by positivity
  omega

lemma half_square (T : Table) (hT : IsFakeSystem T) (n : ℕ) :
    T (n + 1) (2 ^ n) (2 ^ n) = 2 ^ (n + 1) := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  have hx := half_entry n
  obtain ⟨m, hm, hinc, hend, _⟩ := hT.rows (n + 1) (2 ^ n) hx
  have hmge : n ≤ m := by
    by_contra hn
    have hlt : (2 : ℕ) ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpos : 0 < (2 : ℕ) ^ m := by positivity
    have he : entry (n + 1) (2 ^ m) := by
      unfold entry
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      omega
    have hsmall : entry n (2 ^ m) := by
      unfold entry
      omega
    have hc := hT.compatible n (n + 1) (2 ^ n) (2 ^ m) (by omega) hx he
    rw [hend, proj_power n (n + 1) (by omega), proj_power n n le_rfl,
      proj_self n (2 ^ m) hsmall, hT.leftIdentity n (2 ^ m) hsmall] at hc
    omega
  have hbound : (2 : ℕ) ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hmge
  have hstart : T (n + 1) (2 ^ n) 1 = 2 ^ n + 1 := by
    rw [hT.successor (n + 1) (2 ^ n) hx]
    apply proj_self
    unfold entry
    rw [pow_succ]
    omega
  have hgt : 2 ^ n < T (n + 1) (2 ^ n) (2 ^ n) := by
    by_cases he : (2 : ℕ) ^ n = 1
    · calc
        2 ^ n < T (n + 1) (2 ^ n) 1 := by omega
        _ = T (n + 1) (2 ^ n) (2 ^ n) := by exact congrArg (T (n + 1) (2 ^ n)) he.symm
    · have h := hinc 1 (2 ^ n) (by omega) (by omega) hbound
      omega
  have hc := hT.compatible n (n + 1) (2 ^ n) (2 ^ n) (by omega) hx hx
  rw [proj_power n n le_rfl, hT.leftIdentity n (2 ^ n) (power_entry n)] at hc
  have hmod : T (n + 1) (2 ^ n) (2 ^ n) % 2 ^ n = 0 := by
    unfold project at hc
    split at hc
    · assumption
    · have := Nat.mod_lt (T (n + 1) (2 ^ n) (2 ^ n)) hp
      omega
  have hu := (hT.closed (n + 1) (2 ^ n) (2 ^ n) hx hx).2
  rw [pow_succ] at hu ⊢
  by_contra hn
  have hlt : T (n + 1) (2 ^ n) (2 ^ n) - 2 ^ n < 2 ^ n := by omega
  have hh := Nat.mod_eq_sub_mod (show 2 ^ n ≤ T (n + 1) (2 ^ n) (2 ^ n) by omega)
  rw [hmod, Nat.mod_eq_of_lt hlt] at hh
  omega

lemma triple_word {k : ℕ} (T : Table) (X : Threads k) (hT : IsFakeSystem T)
    (hX : AreThreads X) (i : Fin k) (n : ℕ) :
    wordValue T X n [i, i, i] = T n (T n (X i n) (X i n)) (X i n) := by
  simp only [wordValue, List.foldl_cons, List.foldl_nil, hT.leftIdentity n (X i n) (hX.entries i n)]

lemma triple_compat {k : ℕ} (T : Table) (X : Threads k) (hT : IsFakeSystem T)
    (hX : AreThreads X) (i : Fin k) (m n : ℕ) (h : m ≤ n) :
    project m (wordValue T X n [i, i, i]) = wordValue T X m [i, i, i] := by
  rw [triple_word T X hT hX i n, triple_word T X hT hX i m]
  have he := hX.entries i n
  have hc := hT.compatible m n (X i n) (X i n) h he he
  have hh := hT.compatible m n (T n (X i n) (X i n)) (X i n) h
    (hT.closed n (X i n) (X i n) he he) he
  rw [hc, hX.compatible i m n h] at hh
  exact hh

end OMA.P_mo_326224

open OMA.P_mo_326224

theorem OMA.solution : type_of% @OMA.S_mo_326224.main := by
  intro k d C P hk hd
  rintro ⟨T, X, A, hT, hX, hA, _⟩
  let i : Fin k := ⟨0, hk⟩
  obtain ⟨c, _, hc, _⟩ := hA [i] (by simp)
  simp only [wordValue, List.foldl_cons, List.foldl_nil,
    hT.leftIdentity (c + 1) (X i (c + 1)) (hX.entries i (c + 1))] at hc
  have htr : wordValue T X (c + 1) [i, i, i] = 2 ^ c := by
    rw [triple_word T X hT hX, hc, half_square T hT,
      hT.leftIdentity (c + 1) (2 ^ c) (half_entry c)]
  obtain ⟨n, _, hn, hprefix⟩ := hA [i, i, i] (by simp)
  rcases lt_trichotomy n c with hlt | heq | hgt
  · have hcompat := triple_compat T X hT hX i (n + 1) (c + 1) (by omega)
    rw [htr, hn, proj_power (n + 1) c (by omega)] at hcompat
    rw [pow_succ] at hcompat
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    omega
  · subst n
    have h := hprefix 1 (by decide) (by simp)
    change wordValue T X (c + 1) [i] < 2 ^ c at h
    simp only [wordValue, List.foldl_cons, List.foldl_nil] at h
    rw [hT.leftIdentity (c + 1) (X i (c + 1)) (hX.entries i (c + 1)), hc] at h
    omega
  · have hcompat := triple_compat T X hT hX i (c + 1) (n + 1) (by omega)
    rw [hn, htr, proj_power (c + 1) n (by omega)] at hcompat
    rw [pow_succ] at hcompat
    have hp : 0 < (2 : ℕ) ^ c := by positivity
    omega
