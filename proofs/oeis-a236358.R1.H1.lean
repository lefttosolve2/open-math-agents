import OMAReductions.R_oeis_a236358_R1

-- Step oeis-a236358.R1.H1: hypothesis H1 of reduction oeis-a236358.R1
-- Credit: @edward

open OMA.S_oeis_a236358

private def modPow (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := modPow a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by omega

private lemma modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    unfold modPow
    split_ifs with he0 he2
    · subst he0; simp
    · have hhalf := ih (e / 2) (by omega)
      rw [hhalf]
      have hdiv : e = 2 * (e / 2) := by omega
      conv_rhs => rw [hdiv, mul_comm, pow_mul, Nat.pow_mod, pow_two]
    · have hhalf := ih (e / 2) (by omega)
      rw [hhalf]
      have hdiv : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [hdiv, pow_add, pow_one, mul_comm 2 (e / 2), pow_mul,
        Nat.mul_mod, Nat.pow_mod, pow_two]
      dsimp only
      rw [Nat.mul_mod _ a, Nat.mod_mod]

private lemma prime_of_two_mul_three_pow {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a)
    (hpow : modPow a (2 * 3 ^ m) (2 * 3 ^ m + 1) = 1)
    (hgcd : Nat.gcd (modPow a (2 * 3 ^ (m - 1)) (2 * 3 ^ m + 1) - 1) (2 * 3 ^ m + 1) = 1) :
    Nat.Prime (2 * 3 ^ m + 1) := by
  set p := 2 * 3 ^ m + 1
  have h3m9 : 9 ≤ 3 ^ m := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hp2 : 2 ≤ p := by omega
  by_contra hnp
  let q := p.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ p := Nat.minFac_dvd p
  have hqsq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact q.Prime := ⟨hq⟩
  rw [modPow_eq] at hpow hgcd
  have ha_pow : (a : ZMod q) ^ (2 * 3 ^ m) = 1 := by
    have h1 : 1 ≤ a ^ (2 * 3 ^ m) := Nat.one_le_pow _ _ ha
    have hdvd : p ∣ a ^ (2 * 3 ^ m) - 1 := by
      refine ⟨a ^ (2 * 3 ^ m) / p, ?_⟩
      have := Nat.div_add_mod (a ^ (2 * 3 ^ m)) p
      omega
    have hqd : q ∣ a ^ (2 * 3 ^ m) - 1 := hqdvd.trans hdvd
    have hz : (((a ^ (2 * 3 ^ m) - 1 : ℕ) : ZMod q)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have ha_ne0 : (a : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity)] at ha_pow
    exact zero_ne_one ha_pow
  have hord_dvd : orderOf (a : ZMod q) ∣ 2 * 3 ^ m := orderOf_dvd_of_pow_eq_one ha_pow
  have hsub_ne : (a : ZMod q) ^ (2 * 3 ^ (m - 1)) ≠ 1 := by
    intro heq
    set r := a ^ (2 * 3 ^ (m - 1)) % p
    have hr0 : r ≠ 0 := by
      intro hr0
      have hpa : p ∣ a ^ (2 * 3 ^ (m - 1)) := Nat.dvd_of_mod_eq_zero hr0
      have hqa : q ∣ a ^ (2 * 3 ^ (m - 1)) := hqdvd.trans hpa
      have hqz : ((a : ZMod q) ^ (2 * 3 ^ (m - 1))) = 0 := by
        simpa [Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hqa
      rw [hqz] at heq
      exact zero_ne_one heq
    have hr_mod : p ∣ a ^ (2 * 3 ^ (m - 1)) - r := by
      refine ⟨a ^ (2 * 3 ^ (m - 1)) / p, ?_⟩
      have := Nat.div_add_mod (a ^ (2 * 3 ^ (m - 1))) p
      omega
    have hqr_cast : (r : ZMod q) = (a : ZMod q) ^ (2 * 3 ^ (m - 1)) := by
      have hq1 : q ∣ a ^ (2 * 3 ^ (m - 1)) - r := hqdvd.trans hr_mod
      have hle : r ≤ a ^ (2 * 3 ^ (m - 1)) := Nat.mod_le _ _
      have hz : ((a ^ (2 * 3 ^ (m - 1)) - r : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hq1
      rw [Nat.cast_sub hle, Nat.cast_pow, sub_eq_zero] at hz
      exact hz.symm
    have hq_sub : q ∣ r - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hr0),
        hqr_cast, heq, Nat.cast_one, sub_self]
    have hq1 : q ∣ 1 := hgcd ▸ Nat.dvd_gcd hq_sub hqdvd
    exact hq.not_dvd_one hq1
  have hord_ndvd : ¬ orderOf (a : ZMod q) ∣ 2 * 3 ^ (m - 1) :=
    fun hd => hsub_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
  have h3_dvd : 3 ^ m ∣ orderOf (a : ZMod q) := by
    set d := orderOf (a : ZMod q)
    have hp3 : Nat.Prime 3 := by norm_num
    by_cases h2d : 2 ∣ d
    · obtain ⟨c, hc⟩ := h2d
      rw [hc] at hord_dvd
      have hc1 : c ∣ 3 ^ m := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hord_dvd
      have hc2 : ¬ c ∣ 3 ^ (m - 1) := fun hcc => hord_ndvd (hc ▸ Nat.mul_dvd_mul_left 2 hcc)
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp3).mp hc1
      have hjm : j = m := by
        by_contra hne
        exact hc2 (Nat.pow_dvd_pow 3 (by omega))
      subst hjm
      rw [hc]
      exact dvd_mul_left _ _
    · have hcop : Nat.Coprime d 2 := (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2d |>.symm
      have hd1 : d ∣ 3 ^ m := hcop.dvd_of_dvd_mul_left hord_dvd
      have hd2 : ¬ d ∣ 3 ^ (m - 1) := fun hd => hord_ndvd (hd.trans (dvd_mul_left _ _))
      obtain ⟨j, hj, hdj⟩ := (Nat.dvd_prime_pow hp3).mp hd1
      have hjm : j = m := by
        by_contra hne
        exact hd2 (hdj ▸ Nat.pow_dvd_pow 3 (by omega))
      rw [hdj, hjm]
  have hflt : (a : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne0
  have hord_q : orderOf (a : ZMod q) ∣ q - 1 := orderOf_dvd_of_pow_eq_one hflt
  have h3q : 3 ^ m ∣ q - 1 := h3_dvd.trans hord_q
  have hq_sub_pos : 0 < q - 1 := by have := hq.two_le; omega
  have h3_lt_q : 3 ^ m < q := by
    have := Nat.le_of_dvd hq_sub_pos h3q
    omega
  have hsq_lt : (3 ^ m) ^ 2 < q ^ 2 := Nat.pow_lt_pow_left h3_lt_q (by norm_num)
  have hsq_big : 2 * 3 ^ m + 1 < (3 ^ m) ^ 2 := by nlinarith [h3m9]
  dsimp only [p] at hqsq
  omega

private def stripPow (p n : ℕ) : ℕ × ℕ :=
  if p ≤ 1 ∨ n = 0 then (0, n)
  else if n % p = 0 then
    let res := stripPow p (n / p)
    (res.1 + 1, res.2)
  else (0, n)
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

private lemma stripPow_spec {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    (stripPow p n).2 = 0 → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold stripPow
    split_ifs with h1 h2
    · omega
    · have hd0 : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h2)) (by omega)
      exact ih (n / p) (Nat.div_lt_self hn (by omega)) hd0
    · omega

private lemma stripPow_eq {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    n = p ^ (stripPow p n).1 * (stripPow p n).2 ∧ ¬ p ∣ (stripPow p n).2 ∧ 0 < (stripPow p n).2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold stripPow
    split_ifs with h1 h2
    · omega
    · have hd0 : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h2)) (by omega)
      obtain ⟨heq, hnd, hm0⟩ := ih (n / p) (Nat.div_lt_self hn (by omega)) hd0
      refine ⟨?_, hnd, hm0⟩
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
      conv_lhs => rw [← hmul, heq]
      rw [pow_succ']
      ring
    · refine ⟨by simp, ?_, hn⟩
      exact fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)

private def totientFast (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else
    let p := n.minFac
    let res := stripPow p n
    (p - 1) * p ^ (res.1 - 1) * totientFast res.2
termination_by n
decreasing_by
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hres := stripPow_eq hp.two_le (by omega : 0 < n)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hk1 : 1 ≤ (stripPow n.minFac n).1 := by
    by_contra hk0
    have hz : (stripPow n.minFac n).1 = 0 := by omega
    rw [hz, pow_zero, one_mul] at hres
    have hdvd' : n.minFac ∣ (stripPow n.minFac n).2 := by rwa [← hres.1]
    exact hres.2.1 hdvd'
  have hlt : 1 < n.minFac ^ (stripPow n.minFac n).1 :=
    one_lt_pow₀ hp.one_lt (by omega)
  nlinarith [hres.1, hres.2.2]

private lemma totientFast_eq (n : ℕ) : totientFast n = Nat.totient n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold totientFast
    split_ifs with h1
    · interval_cases n <;> simp
    · dsimp only
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hres := stripPow_eq hp.two_le (by omega : 0 < n)
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hk1 : 1 ≤ (stripPow p n).1 := by
        by_contra hk0
        have hz : (stripPow p n).1 = 0 := by omega
        rw [hz, pow_zero, one_mul] at hres
        have hdvd' : p ∣ (stripPow p n).2 := by rwa [← hres.1]
        exact hres.2.1 hdvd'
      have hm_lt : (stripPow p n).2 < n := by
        have hlt : 1 < p ^ (stripPow p n).1 := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith [hres.1, hres.2.2]
      rw [ih _ hm_lt]
      have hcop : Nat.Coprime (p ^ (stripPow p n).1) (stripPow p n).2 :=
        (hp.coprime_iff_not_dvd.mpr hres.2.1).pow_left _
      conv_rhs => rw [hres.1, Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega)]
      ring

private inductive BTree : Type
  | leaf : ℕ → BTree
  | node : BTree → BTree → BTree

private def ofList : ℕ → List ℕ → BTree × List ℕ
  | 0, [] => (.leaf 0, [])
  | 0, x :: xs => (.leaf x, xs)
  | d + 1, xs =>
    let (l, xs1) := ofList d xs
    let (r, xs2) := ofList d xs1
    (.node l r, xs2)

private def getTree : ℕ → BTree → ℕ → ℕ
  | 0, .leaf x, _ => x
  | 0, .node _ _, _ => 0
  | d + 1, .node l r, i =>
    let half := 2 ^ d
    if i < half then getTree d l i else getTree d r (i - half)
  | _ + 1, .leaf _, _ => 0

private lemma ofList_spec (d : ℕ) (xs : List ℕ) :
    (ofList d xs).2 = xs.drop (2 ^ d) ∧
      ∀ i : ℕ, i < 2 ^ d → getTree d (ofList d xs).1 i = xs.getD i 0 := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this; rfl
    | cons x xs =>
      refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this; rfl
  | succ d ih =>
    have ih1 := ih xs
    have ih2 := ih (ofList d xs).2
    simp only [ofList]
    refine ⟨?_, ?_⟩
    · rw [ih2.1, ih1.1, List.drop_drop, Nat.pow_succ, Nat.mul_two, Nat.add_comm]
    · intro i hi
      simp only [getTree]
      by_cases h : i < 2 ^ d
      · rw [if_pos h]; exact ih1.2 i h
      · rw [if_neg h]
        have hlt : i - 2 ^ d < 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_two] at hi; omega
        rw [ih2.2 (i - 2 ^ d) hlt, ih1.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_drop]
        have heq : 2 ^ d + (i - 2 ^ d) = i := by omega
        rw [heq]

private def certPairs : List (ℕ × ℕ) :=
  [(2, 2), (4, 2), (5, 2), (6, 3), (9, 3), (16, 2), (17, 5), (30, 3), (54, 3), (57, 3), (60, 3)]

private def goodMs : List ℕ := certPairs.map Prod.fst

private def checkCerts : Bool :=
  certPairs.all fun (m, a) =>
    2 ≤ m && 1 ≤ a &&
      modPow a (2 * 3 ^ m) (2 * 3 ^ m + 1) == 1 &&
      Nat.gcd (modPow a (2 * 3 ^ (m - 1)) (2 * 3 ^ m + 1) - 1) (2 * 3 ^ m + 1) == 1

private def findK (t : BTree) (n k : ℕ) : Bool :=
  if n ≤ k then false
  else
    let s := 6 * getTree 10 t k + getTree 10 t (n - k)
    if s % 12 == 0 && goodMs.contains (s / 12) then true
    else findK t n (k + 1)
termination_by n - k
decreasing_by omega

private def checkAll : Bool :=
  let phis := (List.range 1001).map totientFast
  let tree := (ofList 10 phis).1
  checkCerts &&
    (List.range 974).all fun i =>
      findK tree (i + 27) 1

private lemma checkAll_ok : checkAll = true := by
  decide +kernel

private lemma findK_sound (t : BTree)
    (ht : ∀ x, x ≤ 1000 → getTree 10 t x = Nat.totient x)
    (hcerts : checkCerts = true)
    (n : ℕ) (hn : n ≤ 1000) (k : ℕ) (hk0 : 1 ≤ k)
    (hres : findK t n k = true) :
    ∃ k', P n k' := by
  unfold findK at hres
  by_cases hnk : n ≤ k
  · simp [hnk] at hres
  · rw [if_neg hnk] at hres
    set s := 6 * getTree 10 t k + getTree 10 t (n - k)
    by_cases hs : (s % 12 == 0 && goodMs.contains (s / 12)) = true
    · rw [if_pos hs] at hres
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem] at hs
      rcases hs with ⟨hdvd, hmem⟩
      have hcert := List.all_eq_true.mp hcerts
      simp only [goodMs, decide_eq_true_eq, List.mem_map] at hmem
      obtain ⟨⟨m, a⟩, hma_mem, hm_eq⟩ := hmem
      have hok := hcert (m, a) hma_mem
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      have hp : Nat.Prime (2 * 3 ^ m + 1) :=
        prime_of_two_mul_three_pow hok.1.1.1 hok.1.1.2 hok.1.2 hok.2
      refine ⟨k, hk0, by omega, ?_, ?_⟩
      · rw [← ht k (by omega), ← ht (n - k) (by omega)]
        exact Nat.dvd_of_mod_eq_zero hdvd
      · rw [← ht k (by omega), ← ht (n - k) (by omega), ← hm_eq]
        exact hp
    · rw [if_neg hs] at hres
      exact findK_sound t ht hcerts n hn (k + 1) (by omega) hres
termination_by n - k
decreasing_by omega

theorem OMA.solution : OMA.R_oeis_a236358_R1.H1 := by
  have hcheck := checkAll_ok
  simp only [checkAll, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨hcerts, hall⟩
  set tree := (ofList 10 ((List.range 1001).map totientFast)).1
  have htree : ∀ x, x ≤ 1000 → getTree 10 tree x = Nat.totient x := by
    intro x hx
    have hx1024 : x < 2 ^ 10 := by omega
    rw [(ofList_spec 10 _).2 x hx1024]
    have hx_len : x < ((List.range 1001).map totientFast).length := by
      simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx_len]
    simp only [List.getElem_map, List.getElem_range]
    exact totientFast_eq x
  intro n hn26 hn1000
  have hmem : n - 27 ∈ List.range 974 := List.mem_range.mpr (by omega)
  have hok := List.all_eq_true.mp hall (n - 27) hmem
  have hnp : n - 27 + 27 = n := by omega
  rw [hnp] at hok
  obtain ⟨k, hk⟩ := findK_sound tree htree hcerts n hn1000 1 le_rfl hok
  have hfin : {t : ℕ | P n t}.Finite := by
    refine Set.Finite.subset (Finset.range n).finite_toSet ?_
    intro t ht
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr ht.2.1)
  exact (Set.ncard_pos hfin).mpr ⟨k, hk⟩
