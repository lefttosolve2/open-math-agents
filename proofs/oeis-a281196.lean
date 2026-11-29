import OMAStatements.S_oeis_a281196

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a281196_Proof

open OMA.S_oeis_a281196

/-- Computable 7-prime trial-division filter (exact below `19^2 = 361`, upper bound everywhere). -/
def isCand17 (k : ℕ) : Bool :=
  k == 2 || k == 3 || k == 5 || k == 7 || k == 11 || k == 13 || k == 17 ||
  (2 ≤ k && k % 2 != 0 && k % 3 != 0 && k % 5 != 0 && k % 7 != 0 &&
   k % 11 != 0 && k % 13 != 0 && k % 17 != 0)

/-- Number of `k < n` satisfying `isCand17 k`. -/
def candCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => candCount n + if isCand17 n then 1 else 0

/-- Binary-tree checker of depth `d` for `11 * candCount (k + 1) ≤ 108 + 2 * k` on `[n, n + 2^d)`. -/
def checkPow2 : ℕ → ℕ → ℕ → Option ℕ
  | 0, n, acc =>
      let acc' := acc + if isCand17 n then 1 else 0
      if 11 * acc' ≤ 108 + 2 * n then some acc' else none
  | d + 1, n, acc =>
      match checkPow2 d n acc with
      | none => none
      | some mid => checkPow2 d (n + 2 ^ d) mid

private lemma not_dvd_of_prime_ne {p k : ℕ} (hp : Nat.Prime p) (hk : Nat.Prime k) (hne : k ≠ p) :
    k % p ≠ 0 := by
  intro hmod
  have hdvd : p ∣ k := Nat.dvd_of_mod_eq_zero hmod
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hk).mp hdvd).symm

private lemma prime_imp_isCand17 {k : ℕ} (hk : Nat.Prime k) : isCand17 k = true := by
  by_cases h2 : k = 2
  · subst h2; rfl
  by_cases h3 : k = 3
  · subst h3; rfl
  by_cases h5 : k = 5
  · subst h5; rfl
  by_cases h7 : k = 7
  · subst h7; rfl
  by_cases h11 : k = 11
  · subst h11; rfl
  by_cases h13 : k = 13
  · subst h13; rfl
  by_cases h17 : k = 17
  · subst h17; rfl
  have hm2 := not_dvd_of_prime_ne (by norm_num) hk h2
  have hm3 := not_dvd_of_prime_ne (by norm_num) hk h3
  have hm5 := not_dvd_of_prime_ne (by norm_num) hk h5
  have hm7 := not_dvd_of_prime_ne (by norm_num) hk h7
  have hm11 := not_dvd_of_prime_ne (by norm_num) hk h11
  have hm13 := not_dvd_of_prime_ne (by norm_num) hk h13
  have hm17 := not_dvd_of_prime_ne (by norm_num) hk h17
  have hge : 2 ≤ k := hk.two_le
  simp [isCand17, h2, h3, h5, h7, h11, h13, h17, hge, hm3, hm5, hm7, hm11, hm13, hm17]
  omega

private lemma prime_lt_19_mem {q : ℕ} (hq : Nat.Prime q) (hlt : q < 19) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
  interval_cases q <;> first | omega | (exfalso; norm_num at hq)

private lemma isCand17_iff_prime_of_lt {k : ℕ} (hk : k < 361) :
    isCand17 k = true ↔ Nat.Prime k := by
  constructor
  · intro hc
    by_cases hs : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 11 ∨ k = 13 ∨ k = 17
    · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · have ⟨h2, h3, h5, h7, h11, h13, h17⟩ :
          k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 5 ∧ k ≠ 7 ∧ k ≠ 11 ∧ k ≠ 13 ∧ k ≠ 17 := by
        tauto
      simp [isCand17, h2, h3, h5, h7, h11, h13, h17] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨hge, hm2⟩, hm3⟩, hm5⟩, hm7⟩, hm11⟩, hm13⟩, hm17⟩
      by_contra hnp
      have hne1 : k ≠ 1 := by omega
      have hqp : Nat.Prime k.minFac := Nat.minFac_prime hne1
      have hqdvd : k.minFac ∣ k := Nat.minFac_dvd k
      have hqsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
      have hqlt : k.minFac < 19 := by nlinarith
      rcases prime_lt_19_mem hqp hqlt with hq | hq | hq | hq | hq | hq | hq <;>
        (rw [hq] at hqdvd; have hmod := Nat.mod_eq_zero_of_dvd hqdvd; omega)
  · exact prime_imp_isCand17

private lemma candCount_eq_card (n : ℕ) :
    candCount n = ((Finset.range n).filter (fun k => isCand17 k = true)).card := by
  induction n with
  | zero => simp [candCount]
  | succ n ih =>
    rw [candCount, Finset.range_add_one, Finset.filter_insert]
    by_cases h : isCand17 n = true
    · simp [h, ih, Finset.card_insert_of_notMem]
    · simp [h, ih]

private lemma primeCounting_eq_card (n : ℕ) :
    Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma primeCounting_le_candCount (n : ℕ) :
    Nat.primeCounting n ≤ candCount (n + 1) := by
  rw [primeCounting_eq_card, candCount_eq_card]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, prime_imp_isCand17 hk.2⟩

private lemma primeCounting_eq_candCount_of_lt {n : ℕ} (hn : n < 361) :
    Nat.primeCounting n = candCount (n + 1) := by
  rw [primeCounting_eq_card, candCount_eq_card]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_range] at hk
  exact (isCand17_iff_prime_of_lt (by omega)).symm

private lemma checkPow2_spec (d : ℕ) :
    ∀ n, (checkPow2 d n (candCount n)).isSome = true →
      checkPow2 d n (candCount n) = some (candCount (n + 2 ^ d)) ∧
      ∀ k, n ≤ k → k < n + 2 ^ d → 11 * candCount (k + 1) ≤ 108 + 2 * k := by
  induction d with
  | zero =>
    intro n hsome
    have hstep : candCount n + (if isCand17 n = true then 1 else 0) = candCount (n + 1) := rfl
    simp only [checkPow2] at hsome ⊢
    rw [hstep] at hsome ⊢
    split_ifs at hsome ⊢ with hle
    · refine ⟨rfl, fun k h1 h2 => ?_⟩
      have hk : k = n := by omega
      subst hk; exact hle
    · simp at hsome
  | succ d ih =>
    intro n hsome
    simp only [checkPow2] at hsome ⊢
    cases hleft : checkPow2 d n (candCount n) with
    | none => simp [hleft] at hsome
    | some mid =>
      rw [hleft] at hsome
      have hleft_some : (checkPow2 d n (candCount n)).isSome = true := by simp [hleft]
      obtain ⟨hleft_eq, hleft_bnd⟩ := ih n hleft_some
      have hmid : mid = candCount (n + 2 ^ d) := Option.some.inj (hleft.symm.trans hleft_eq)
      subst hmid
      obtain ⟨hright_eq, hright_bnd⟩ := ih (n + 2 ^ d) hsome
      have hpow : n + 2 ^ d + 2 ^ d = n + 2 ^ (d + 1) := by ring
      rw [hpow] at hright_eq
      refine ⟨hright_eq, fun k h1 h2 => ?_⟩
      by_cases hlt : k < n + 2 ^ d
      · exact hleft_bnd k h1 hlt
      · exact hright_bnd k (by omega) (by omega)

private lemma checkPow2_12 : (checkPow2 12 0 0).isSome = true := by rfl

private lemma bound_lt_4096 {n : ℕ} (hn : n < 4096) :
    11 * Nat.primeCounting n ≤ 108 + 2 * n := by
  have h1 : 11 * candCount (n + 1) ≤ 108 + 2 * n :=
    (checkPow2_spec 12 0 checkPow2_12).2 n (Nat.zero_le _) (by simpa using hn)
  have h2 : Nat.primeCounting n ≤ candCount (n + 1) := primeCounting_le_candCount n
  omega

private lemma choose_half_le_pow (n : ℕ) : Nat.choose n (n / 2) ≤ 2 ^ (2 * (n / 2)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : (k + k) / 2 = k := by omega
    rw [hk]
    have hsum := Nat.sum_range_choose (k + k)
    have hmem : k ∈ Finset.range (k + k + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => Nat.choose (k + k) i)
      (fun _ _ => Nat.zero_le _) hmem
    have h2 : 2 * k = k + k := by omega
    rw [h2]; exact hle.trans (le_of_eq hsum)
  · have hk : (2 * k + 1) / 2 = k := by omega
    rw [hk]
    have hsum := Nat.sum_range_choose (2 * k + 1)
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
      have heq : 2 * k + 1 - k = k + 1 := by omega
      rw [heq] at this
      exact this
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => Nat.choose (2 * k + 1) i)
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega : k ≠ k + 1), hsym, hsum] at hle
    have hpow : 2 ^ (2 * k + 1) = 2 ^ (2 * k) + 2 ^ (2 * k) := by ring
    omega

private lemma primeCounting_split {m n : ℕ} (hmn : m ≤ n) :
    Nat.primeCounting n = Nat.primeCounting m + ((Finset.Ioc m n).filter Nat.Prime).card := by
  rw [primeCounting_eq_card, primeCounting_eq_card]
  have hunion : Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Ioc m n := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ioc m n) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2
    omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

private lemma dyadic_prime_bound {n : ℕ} (hn : 4096 ≤ n) :
    11 * ((Finset.Ioc ((n + 1) / 2) n).filter Nat.Prime).card ≤ 2 * (n / 2) := by
  set m := (n + 1) / 2
  set k := n / 2
  set S := (Finset.Ioc m n).filter Nat.Prime
  have hmk : m + k = n := by omega
  have hkm : k ≤ m := by omega
  have hm_ge : 2048 ≤ m := by omega
  have hdvd_each : ∀ p ∈ S, p ∣ Nat.choose n k := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hmp, hpn⟩, hp_prime⟩
    have hfac : Nat.choose n k * (k.factorial * m.factorial) = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := n) (k := k) (by omega)
      have hsub : n - k = m := by omega
      rw [hsub] at this
      simpa [mul_assoc] using this
    have hp_n : p ∣ n.factorial := hp_prime.dvd_factorial.mpr hpn
    have hp_not_k : ¬ p ∣ k.factorial := by
      rw [hp_prime.dvd_factorial]; omega
    have hp_not_m : ¬ p ∣ m.factorial := by
      rw [hp_prime.dvd_factorial]; omega
    rw [← hfac] at hp_n
    rcases hp_prime.dvd_mul.mp hp_n with h1 | h2
    · exact h1
    · rcases hp_prime.dvd_mul.mp h2 with h3 | h4
      · exact absurd h3 hp_not_k
      · exact absurd h4 hp_not_m
  have hprod_dvd : (∏ p ∈ S, p) ∣ Nat.choose n k := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · exact hdvd_each
  have hchoose_pos : 0 < Nat.choose n k := Nat.choose_pos (by omega)
  have hprod_le : ∏ p ∈ S, p ≤ Nat.choose n k := Nat.le_of_dvd hchoose_pos hprod_dvd
  have hpow_le : (2 ^ 11) ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hp
    omega
  have h2pow : 2 ^ (11 * S.card) ≤ 2 ^ (2 * k) := by
    calc 2 ^ (11 * S.card)
        = (2 ^ 11) ^ S.card := by rw [pow_mul]
      _ ≤ ∏ p ∈ S, p := hpow_le
      _ ≤ Nat.choose n k := hprod_le
      _ ≤ 2 ^ (2 * k) := choose_half_le_pow n
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow

private lemma global_primeCounting_bound (n : ℕ) :
    11 * Nat.primeCounting n ≤ 108 + 2 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 4096
    · exact bound_lt_4096 hlt
    · have hge : 4096 ≤ n := by omega
      have hmn : (n + 1) / 2 < n := by omega
      have hih := ih ((n + 1) / 2) hmn
      have hsplit := primeCounting_split (m := (n + 1) / 2) (n := n) (by omega)
      have hdyad := dyadic_prime_bound hge
      omega

private lemma not_P_of_ge_54 {m : ℕ} (hm : 54 ≤ m) : ¬ P m := by
  intro hP
  have hb := global_primeCounting_bound (5 * m)
  rw [P] at hP
  omega

private def solSet : Finset ℕ :=
  {9, 10, 11, 12, 13, 14, 19, 20, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41}

private def checkSmall : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, m =>
      (decide (candCount (5 * m + 1) = m + 5) == decide (m ∈ solSet)) &&
        checkSmall steps (m + 1)

private lemma checkSmall_54 : checkSmall 54 0 = true := by rfl

private lemma checkSmall_spec (steps : ℕ) :
    ∀ n, checkSmall steps n = true →
      ∀ m, n ≤ m → m < n + steps → (candCount (5 * m + 1) = m + 5 ↔ m ∈ solSet) := by
  induction steps with
  | zero => intro n _ m h1 h2; omega
  | succ steps ih =>
    intro n hchk m h1 h2
    simp only [checkSmall, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hchk
    by_cases hmn : m = n
    · subst hmn; exact hchk.1
    · exact ih (n + 1) hchk.2 m (by omega) (by omega)

private lemma set_eq_solSet : {m : ℕ | P m} = (solSet : Set ℕ) := by
  ext m
  simp only [Set.mem_setOf_eq, Finset.mem_coe]
  by_cases hm : m < 54
  · rw [P, primeCounting_eq_candCount_of_lt (by omega)]
    exact checkSmall_spec 54 0 checkSmall_54 m (Nat.zero_le _) hm
  · constructor
    · intro hP
      exact absurd hP (not_P_of_ge_54 (by omega))
    · intro hmem
      have hlt : ∀ x ∈ solSet, x < 54 := by decide
      exact absurd (hlt m hmem) hm

end OMA.S_oeis_a281196_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a281196.main := by
  rw [OMA.S_oeis_a281196_Proof.set_eq_solSet]
  refine ⟨OMA.S_oeis_a281196_Proof.solSet.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  decide
