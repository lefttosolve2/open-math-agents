import OMAReductions.R_oeis_a392155_R1

-- Proof of oeis-a392155.R1.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a392155_R1_H1

open OMA.S_oeis_a392155 OMA.R_oeis_a392155_R1

private def hasDivGo (n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 =>
    if d < 2 then false
    else if d < n && n % d == 0 then true
    else hasDivGo n d

private lemma hasDivGo_true_iff (n k : ℕ) :
    hasDivGo n k = true ↔ ∃ d, 2 ≤ d ∧ d < k ∧ d < n ∧ d ∣ n := by
  induction k with
  | zero => simp [hasDivGo]
  | succ d ih =>
    unfold hasDivGo
    by_cases hd2 : d < 2
    · rw [if_pos hd2]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨x, hx2, hxd, _, _⟩; omega
    · rw [if_neg hd2]
      by_cases hdiv : (decide (d < n) && (n % d == 0)) = true
      · rw [if_pos hdiv]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
        simp only [true_iff]
        exact ⟨d, by omega, by omega, hdiv.1, Nat.dvd_of_mod_eq_zero hdiv.2⟩
      · rw [if_neg hdiv, ih]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] at hdiv
        constructor
        · rintro ⟨x, hx2, hxd, hxn, hxdvd⟩
          exact ⟨x, hx2, by omega, hxn, hxdvd⟩
        · rintro ⟨x, hx2, hxd, hxn, hxdvd⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hxd with hlt | rfl
          · exact ⟨x, hx2, hlt, hxn, hxdvd⟩
          · exact absurd (Nat.mod_eq_zero_of_dvd hxdvd) (hdiv hxn)

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && !(hasDivGo n 72)

private lemma isPrimeB_iff {n : ℕ} (hn : n < 72 * 72) :
    isPrimeB n = true ↔ Nat.Prime n := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hn2, hndiv⟩
    rw [Nat.prime_def_lt']
    refine ⟨hn2, fun m hm2 hmn hmdvd => ?_⟩
    have hnp : ¬ n.Prime := fun hp => by
      rcases hp.eq_one_or_self_of_dvd m hmdvd with h1 | h2 <;> omega
    have hmin_le : n.minFac * n.minFac ≤ n := by
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      simpa [sq] using hsq
    have hmin_lt_B : n.minFac < 72 := by nlinarith
    have hmin_ge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmin_lt_n : n.minFac < n := by
      have : n.minFac * 2 ≤ n.minFac * n.minFac := Nat.mul_le_mul_left _ hmin_ge2
      omega
    have ht : hasDivGo n 72 = true :=
      (hasDivGo_true_iff n 72).mpr ⟨n.minFac, hmin_ge2, hmin_lt_B, hmin_lt_n, Nat.minFac_dvd n⟩
    rw [hndiv] at ht
    exact Bool.false_ne_true ht
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    cases h : hasDivGo n 72
    · rfl
    · obtain ⟨d, hd2, _, hdn, hddvd⟩ := (hasDivGo_true_iff n 72).mp h
      rcases hp.eq_one_or_self_of_dvd d hddvd with rfl | rfl <;> omega

private def anySuffixPrime : List ℕ → ℕ → Bool
  | [], m => isPrimeB m
  | x :: xs, m => isPrimeB (x + xs.sum + m) || anySuffixPrime xs m

private lemma anySuffixPrime_iff (L : List ℕ) (m : ℕ) (hb : L.sum + m < 72 * 72) :
    anySuffixPrime L m = true ↔ ∃ j ≤ L.length, Nat.Prime ((L.drop j).sum + m) := by
  induction L with
  | nil =>
    simp only [anySuffixPrime, List.length_nil, List.sum_nil, zero_add] at hb ⊢
    rw [isPrimeB_iff hb]
    constructor
    · intro hp; exact ⟨0, le_rfl, by simpa using hp⟩
    · rintro ⟨j, hj, hp⟩
      have : j = 0 := by omega
      subst this; simpa using hp
  | cons x xs ih =>
    simp only [anySuffixPrime, Bool.or_eq_true, List.sum_cons, List.length_cons] at hb ⊢
    have hb_xs : xs.sum + m < 72 * 72 := by omega
    rw [isPrimeB_iff (by omega), ih hb_xs]
    constructor
    · rintro (hp | ⟨j, hj, hp⟩)
      · exact ⟨0, Nat.zero_le _, by simpa [add_assoc] using hp⟩
      · exact ⟨j + 1, Nat.succ_le_succ hj, by simpa using hp⟩
    · rintro ⟨j, hj, hp⟩
      cases j with
      | zero => left; simpa [add_assoc] using hp
      | succ j => right; exact ⟨j, Nat.le_of_succ_le_succ hj, by simpa using hp⟩

private def checkSmaller (L : List ℕ) : ℕ → Bool
  | 0 => true
  | w + 1 =>
    (if w = 0 then true
     else if L.contains w then true
     else !(anySuffixPrime L w))
    && checkSmaller L w

private lemma checkSmaller_sound (L : List ℕ) (v : ℕ) (hb : L.sum + v < 72 * 72)
    (hchk : checkSmaller L v = true) :
    ∀ w < v, ¬ (0 < w ∧ w ∉ L ∧ ∃ j ≤ L.length, Nat.Prime ((L.drop j).sum + w)) := by
  induction v with
  | zero => intro w hw; omega
  | succ w ih =>
    simp only [checkSmaller, Bool.and_eq_true] at hchk
    intro u hu hadm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
    · exact ih (by omega) hchk.2 u hlt hadm
    · rw [heq] at hadm
      have h1 := hchk.1
      have hw0 : w ≠ 0 := by omega
      rw [if_neg hw0] at h1
      have hnotc : L.contains w = false := by
        cases hc : L.contains w
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hadm.2.1
      rw [hnotc] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1
      have hsp := (anySuffixPrime_iff L w (by omega)).mpr hadm.2.2
      rw [h1] at hsp
      exact Bool.false_ne_true hsp

private def checkStep (L : List ℕ) (v : ℕ) : Bool :=
  decide (0 < v) && !(L.contains v) &&
  decide (L.sum + v < 72 * 72) &&
  anySuffixPrime L v &&
  checkSmaller L v

private lemma checkStep_sound (L : List ℕ) (v : ℕ) (hchk : checkStep L v = true) :
    next L = v := by
  unfold checkStep at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨hvpos, hnotc⟩, hb⟩, hsp⟩, hsm⟩
  have hv_notmem : v ∉ L := fun hm => by
    have := List.contains_iff_mem.mpr hm
    rw [hnotc] at this
    exact Bool.false_ne_true this
  have hv_ex : ∃ j ≤ L.length, Nat.Prime ((L.drop j).sum + v) :=
    (anySuffixPrime_iff L v hb).mp hsp
  have hv_mem : v ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ ∃ j ≤ L.length, Nat.Prime ((L.drop j).sum + m)} :=
    ⟨hvpos, hv_notmem, hv_ex⟩
  apply le_antisymm
  · exact Nat.sInf_le hv_mem
  · apply le_csInf ⟨v, hv_mem⟩
    intro u hu
    by_contra hlt
    exact checkSmaller_sound L v hb hsm u (Nat.lt_of_not_ge hlt) hu

private def checkPrefix : List ℕ → List ℕ → Bool
  | _, [] => true
  | L, v :: vs => checkStep L v && checkPrefix (L ++ [v]) vs

private lemma checkPrefix_sound (vs : List ℕ) :
    ∀ k : ℕ, checkPrefix (pref k) vs = true → pref (k + vs.length) = pref k ++ vs := by
  induction vs with
  | nil => intro k _; simp
  | cons v vs ih =>
    intro k hchk
    simp only [checkPrefix, Bool.and_eq_true] at hchk
    have hnext : next (pref k) = v := checkStep_sound (pref k) v hchk.1
    have hsucc : pref (k + 1) = pref k ++ [v] := by rw [pref_succ, hnext]
    have hlen : k + (v :: vs).length = (k + 1) + vs.length := by simp; omega
    rw [hlen, ih (k + 1) (hsucc ▸ hchk.2), hsucc, List.append_assoc, List.singleton_append]

private def seq100 : List ℕ := [2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 18, 20, 21, 22, 23, 24, 26, 25, 28, 29, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 74, 77, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 88, 90, 91, 92, 94, 93, 95, 96, 97, 98, 99, 100]

private lemma seq100_ok : checkPrefix [] seq100 = true := by decide +kernel

private lemma all_le_100_mem :
    ∀ m : Fin 101, 1 ≤ m.val → m.val ∈ seq100 := by decide +kernel

private lemma mem_pref_exists_a :
    ∀ (k m : ℕ), m ∈ pref k → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro k
  induction k with
  | zero => intro m hm; simp [pref] at hm
  | succ k ih =>
    intro m hm
    rw [pref_succ, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm' | rfl
    · exact ih m hm'
    · exact ⟨k + 1, by omega, a_succ k⟩

end OMA.P_oeis_a392155_R1_H1

theorem OMA.solution : OMA.R_oeis_a392155_R1.H1 := by
  intro m hm1 hm100
  have hpref : OMA.S_oeis_a392155.pref OMA.P_oeis_a392155_R1_H1.seq100.length =
      OMA.P_oeis_a392155_R1_H1.seq100 := by
    have h := OMA.P_oeis_a392155_R1_H1.checkPrefix_sound OMA.P_oeis_a392155_R1_H1.seq100 0
      OMA.P_oeis_a392155_R1_H1.seq100_ok
    simpa [OMA.S_oeis_a392155.pref] using h
  have hmem : m ∈ OMA.S_oeis_a392155.pref OMA.P_oeis_a392155_R1_H1.seq100.length := by
    rw [hpref]
    exact OMA.P_oeis_a392155_R1_H1.all_le_100_mem ⟨m, by omega⟩ hm1
  exact OMA.P_oeis_a392155_R1_H1.mem_pref_exists_a _ m hmem
