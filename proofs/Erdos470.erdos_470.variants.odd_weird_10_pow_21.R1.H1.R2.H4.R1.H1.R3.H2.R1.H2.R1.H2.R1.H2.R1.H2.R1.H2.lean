import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of H2 of reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1`:
  - Conjunct 1: `closes [(3, 1, true), (7, 1, false), (13, 1, false), (17, 1, false)] 25 6 (10 ^ 21)`
  - Conjunct 2: `closes [(3, 1, true), (7, 1, false), (13, 1, false), (17, 1, false), (23, 1, false)] 31 5 (10 ^ 21)`

Both branches have exact `3^1`, giving `4 | sigma(n)` immediately and `E = sigma(n) - 2*n ≡ 2 (mod 4)`.
Bitmask DP + greedy `Covers` on `4641 = 3*7*13*17` (`[37, 3386]`, mod-4=2 gaps `2, 6, 26`) and
`106743 = 3*7*13*17*23` (`[20, 86773]`, mod-4=2 gaps `2, 6`), lifted via `mul_lift_iter` and
`lift_prime_pow`, reduce both branches to small excess `E ∈ {2, 6, 26}` (C1) and `E ∈ {2, 6}` (C2),
which are ruled out by certified `decide +kernel` scans using `7 ∤ sigma(n) => 2 ≤ e(13)` and O(1) `p10`.
-/

namespace OMA.Erdos470_3_1_7_13_17_H2

open ArithmeticFunction Finset

private abbrev LIM : ℕ := 1000000000000000000000

/- ### Part 1: Basic powSum, sigma, abundant/deficient/pseudoperfect lemmas -/

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sum_range (p e : ℕ) :
    powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum, ih, Finset.sum_mul, Finset.sum_range_succ' (n := k + 1)]
    simp only [pow_zero]
    congr 1

private lemma sigma_one_apply_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, powSum_eq_sum_range]
  simp

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

private lemma powSum_add_pow (p k : ℕ) :
    powSum p (k + 1) = powSum p k + p ^ (k + 1) := by
  rw [powSum_eq_sum_range, powSum_eq_sum_range, Finset.sum_range_succ]

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private lemma powSum_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    powSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powSum]; omega
  | succ k ih =>
    rw [powSum]
    have h1 : (powSum p k * p + 1) * (p - 1) = powSum p k * (p - 1) * p + (p - 1) := by ring
    have h2 : powSum p k * (p - 1) + 1 ≤ p * p ^ k := ih
    have h3 : (powSum p k * (p - 1) + 1) * p ≤ p * p ^ k * p := Nat.mul_le_mul_right p h2
    have h4 : p * p ^ (k + 1) = p * p ^ k * p := by ring
    have h5 : (powSum p k * (p - 1) + 1) * p = powSum p k * (p - 1) * p + p := by ring
    omega

private lemma powSum_ratio_le {p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p) :
    powSum p e * (q - 1) ≤ p ^ e * q := by
  have hlt := powSum_mul_pred_lt p e hp.two_le
  have hcross : (q - 1) * p ≤ (p - 1) * q := by
    have h1 : (q - 1) * p + p = q * p := by cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma powSum_13_dvd_7_of_odd {e : ℕ} (he : Odd e) : 7 ∣ powSum 13 e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    change 7 ∣ 14
    decide
  | succ k ih =>
    have heq : powSum 13 (2 * (k + 1) + 1) = powSum 13 (2 * k + 1) * 169 + 14 := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, powSum, powSum]
      ring
    rw [heq]
    rcases ih with ⟨a, ha⟩
    exact ⟨a * 169 + 2, by rw [ha]; ring⟩

private lemma sigma_eq_properDivisors_add_self {n : ℕ} (hn0 : n ≠ 0) :
    sigma 1 n = n.properDivisors.sum id + n := by
  have hnm : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnm]
  simp [add_comm]

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at ha
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma deficient_sigma {n : ℕ} (hn0 : n ≠ 0) (hd : n.Deficient) : sigma 1 n < 2 * n := by
  rw [Nat.Deficient] at hd
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma pseudoperfect_of_divisor_sum {n : ℕ} (ha : n.Abundant)
    (hElt : sigma 1 n - 2 * n < n)
    (T : Finset ℕ) (hTsub : T ⊆ n.divisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hsum_pd : n.properDivisors.sum id = sigma 1 n - n := by
    have h := sigma_eq_properDivisors_add_self hn0; omega
  have hTpd : T ⊆ n.properDivisors := by
    intro d hd
    have hd_mem := Nat.mem_divisors.mp (hTsub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hd_mem.1, ?_⟩
    have hle : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hTpd
  simp only [id_eq] at hadd hsum_pd hTsum ⊢
  omega

private lemma not_dvd_sigma_of_E {n E q : ℕ} (hqn : q ∣ n) (hqE : ¬ q ∣ E)
    (hsig : sigma 1 n = 2 * n + E) : ¬ q ∣ sigma 1 n := by
  intro hqs
  have hq2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
  have hqsub : q ∣ sigma 1 n - 2 * n := Nat.dvd_sub hqs hq2n
  have heq : sigma 1 n - 2 * n = E := by omega
  rw [heq] at hqsub
  exact hqE hqsub

/- ### Part 2: Bitmask DP, greedy covering, ResCovers, and lifting -/

private def ssBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := ssBits ds
    b ||| (b <<< d)

private lemma ssBits_sound : ∀ (ds : List ℕ), ds.Nodup →
    ∀ t, (ssBits ds).testBit t = true →
      ∃ T ⊆ ds.toFinset, T.sum id = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [ssBits, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at ht
        simp at ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [ssBits, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rcases ssBits_sound ds hnd.2 t h1 with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (by intro x hx; simp [hx]), hTsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases ssBits_sound ds hnd.2 (t - d) h2.2 with ⟨T, hTsub, hTsum⟩
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
      · rw [Finset.sum_insert hd_not, id_eq, hTsum]
        omega

private def CoversList (ds : List ℕ) (L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ ds.toFinset, T.sum id = t

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private def greedyCheck (L : ℕ) : ℕ → List ℕ → ℕ → Bool
  | U, [], target => U == target
  | U, d :: ds, target =>
    decide (d ≤ U - L + 1) && greedyCheck L (U + d) ds target

private lemma greedyCheck_sound {L : ℕ} :
    ∀ (rest acc : List ℕ) (U target : ℕ),
      L ≤ U →
      (∀ d ∈ rest, d ∉ acc) → rest.Nodup →
      CoversList acc L U →
      greedyCheck L U rest target = true →
      CoversList (acc ++ rest) L target
  | [], acc, U, target, _, _, _, hcov, hchk => by
    simp only [greedyCheck, beq_iff_eq] at hchk
    subst hchk
    simpa using hcov
  | d :: ds, acc, U, target, hLU, hdisj, hnd, hcov, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [greedyCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ acc := hdisj d (by simp)
    have hcov' : CoversList (d :: acc) L (U + d) := by
      intro t hL hU
      by_cases hle : t ≤ U
      · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
        exact ⟨T, hTsub.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), hTsum⟩
      · rcases hcov (t - d) (by omega) (by omega) with ⟨T, hTsub, hTsum⟩
        have hd_not_T : d ∉ T := fun hm => hd_not (List.mem_toFinset.mp (hTsub hm))
        refine ⟨insert d T, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
        · rw [Finset.sum_insert hd_not_T, id_eq, hTsum]; omega
    have hdisj' : ∀ x ∈ ds, x ∉ d :: acc := by
      intro x hx hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hm
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hm
    have hres := greedyCheck_sound ds (d :: acc) (U + d) target (by omega) hdisj' hnd.2 hcov' hchk.2
    intro t hL hU
    rcases hres t hL hU with ⟨T, hTsub, hTsum⟩
    refine ⟨T, hTsub.trans ?_, hTsum⟩
    intro x hx
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with (rfl | hx1) | hx2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hx1
    · exact Or.inr (Or.inr hx2)

private def checkRangeBits (ds : List ℕ) (L U : ℕ) : Bool :=
  let b := ssBits ds
  (List.range (U + 1)).all fun t => if L ≤ t then b.testBit t else true

private lemma covers_of_init_greedy {M L U0 target : ℕ} {dInit dRest : List ℕ}
    (hM0 : M ≠ 0) (hLU : L ≤ U0)
    (hnd1 : dInit.Nodup) (hnd2 : dRest.Nodup)
    (hdisj : ∀ d ∈ dRest, d ∉ dInit)
    (hdvd : ∀ d ∈ dInit ++ dRest, d ∣ M)
    (hchk1 : checkRangeBits dInit L U0 = true)
    (hchk2 : greedyCheck L U0 dRest target = true) :
    Covers M L target := by
  have hcov1 : CoversList dInit L U0 := by
    intro t hL hU
    have h1 := List.all_eq_true.mp hchk1 t (List.mem_range.mpr (Nat.lt_succ_of_le hU))
    simp only [hL, ↓reduceIte] at h1
    exact ssBits_sound dInit hnd1 t h1
  have hcovAll := greedyCheck_sound dRest dInit U0 target hLU hdisj hnd2 hcov1 hchk2
  intro t hL hU
  rcases hcovAll t hL hU with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hM0⟩

private def checkSmallMod4_3 (ds : List ℕ) (L : ℕ) : Bool :=
  let b := ssBits ds
  (List.range L).all fun t =>
    if t % 4 == 2 && (t == 2 || t == 6 || t == 26) then true
    else if t % 4 == 2 then b.testBit t
    else true

private lemma small_mod4_3_of_check {M L t : ℕ} {ds : List ℕ}
    (hM0 : M ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ M)
    (hchk : checkSmallMod4_3 ds L = true)
    (ht : t < L) (hmod : t % 4 = 2) (hne2 : t ≠ 2) (hne6 : t ≠ 6) (hne26 : t ≠ 26) :
    ∃ T ⊆ M.divisors, T.sum id = t := by
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr ht)
  have hcond1 : (t % 4 == 2 && (t == 2 || t == 6 || t == 26)) = false := by
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact Or.inr ⟨⟨hne2, hne6⟩, hne26⟩
  have hcond2 : (t % 4 == 2) = true := by simp [hmod]
  rw [hcond1, hcond2] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound ds hnd t h1 with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hM0⟩

private def checkSmallMod4_2 (ds : List ℕ) (L : ℕ) : Bool :=
  let b := ssBits ds
  (List.range L).all fun t =>
    if t % 4 == 2 && (t == 2 || t == 6) then true
    else if t % 4 == 2 then b.testBit t
    else true

private lemma small_mod4_2_of_check {M L t : ℕ} {ds : List ℕ}
    (hM0 : M ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ M)
    (hchk : checkSmallMod4_2 ds L = true)
    (ht : t < L) (hmod : t % 4 = 2) (hne2 : t ≠ 2) (hne6 : t ≠ 6) :
    ∃ T ⊆ M.divisors, T.sum id = t := by
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr ht)
  have hcond1 : (t % 4 == 2 && (t == 2 || t == 6)) = false := by
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact Or.inr ⟨hne2, hne6⟩
  have hcond2 : (t % 4 == 2) = true := by simp [hmod]
  rw [hcond1, hcond2] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound ds hnd t h1 with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hM0⟩

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private def checkResBits (ds : List ℕ) (p R : ℕ) : Bool :=
  let b := ssBits ds
  (List.range p).all fun r =>
    (List.range (R + 1)).any fun c => c % p == r && b.testBit c

private lemma resCovers_of_check {u p R : ℕ} {ds : List ℕ}
    (hu0 : u ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ u)
    (hchk : checkResBits ds p R = true) : ResCovers u p R := by
  intro r hr
  have h1 := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
  rcases List.any_eq_true.mp h1 with ⟨c, hc_mem, hc_ok⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hc_ok
  have hc_le : c ≤ R := Nat.lt_succ_iff.mp (List.mem_range.mp hc_mem)
  rcases ssBits_sound ds hnd c hc_ok.2 with ⟨T, hTsub, hTsum⟩
  refine ⟨c, hc_le, hc_ok.1, T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hu0⟩

private lemma mul_lift_step {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    Covers (u * p ^ (k + 1)) L (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have hup_ne : u * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  intro t hL hU
  by_cases hle : t ≤ U
  · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hup_ne ⟨p, by ring⟩), hTsum⟩
  · push Not at hle
    rcases hrc (t % p) (Nat.mod_lt t hp_pos) with ⟨c, hcR, hcmod, T1, hT1sub, hT1sum⟩
    have hc_le : c ≤ t := by omega
    have hdvd_tc : p ∣ (t - c) := by
      have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h2 : c = p * (c / p) + c % p := (Nat.div_add_mod c p).symm
      refine ⟨t / p - c / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    set x := (t - c) / p
    have htx : c + p * x = t := by
      have hmul : p * x = t - c := Nat.mul_div_cancel' hdvd_tc; omega
    have hxL : L ≤ x := Nat.le_of_mul_le_mul_left (by omega : p * L ≤ p * x) hp_pos
    have hxU : x ≤ U := Nat.le_of_mul_le_mul_left (by omega : p * x ≤ p * U) hp_pos
    rcases hcov x hxL hxU with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (p * ·)
    have hT1_sub' : T1 ⊆ (u * p ^ (k + 1)).divisors :=
      hT1sub.trans (Nat.divisors_subset_of_dvd hup_ne (dvd_mul_right u _))
    have hT2'_sub : T2' ⊆ (u * p ^ (k + 1)).divisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ u * p ^ k := (Nat.mem_divisors.mp (hT2sub hd)).1
      refine Nat.mem_divisors.mpr ⟨?_, hup_ne⟩
      rcases hd_dvd with ⟨q, hq⟩
      exact ⟨q, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * q) := by rw [hq]
        _ = (p * d) * q := by ring⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
      have hy_dvd : p * d ∣ u := (Nat.mem_divisors.mp (hT1sub hy1)).1
      have hp_dvd_u : p ∣ u := dvd_trans (dvd_mul_right p d) hy_dvd
      have h1 : p ∣ Nat.gcd u p := Nat.dvd_gcd hp_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum]
    have hsum2 : T2'.sum id = p * x := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
      simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
    rw [hsum2, htx]

private lemma mul_lift_iter {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    ∀ j, Covers (u * p ^ (k + j)) L (p ^ j * U) := by
  intro j
  induction j with
  | zero => simpa using hcov
  | succ j ih =>
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hLU' : p * L + R ≤ p ^ j * U := le_trans hLU (Nat.le_mul_of_pos_left U hp1)
    have hstep := mul_lift_step hu0 hp hcop hrc hLU' ih
    have heq1 : u * p ^ (k + (j + 1)) = u * p ^ (k + j + 1) := by ring
    have heq2 : p ^ (j + 1) * U = p * (p ^ j * U) := by ring
    rwa [heq1, heq2]

private lemma lift_prime_pow {a p L SA : ℕ} (ha0 : a ≠ 0) (hp : p.Prime)
    (hcop : a.Coprime p) (hL1 : 1 ≤ L) (hLSA : L ≤ SA)
    (hcond : L * (p + 1) ≤ SA + 1)
    (hcov : Covers a L SA) :
    ∀ e, Covers (a * p ^ e) L (SA * powSum p e) := by
  intro e
  induction e with
  | zero => simpa [powSum] using hcov
  | succ k ih =>
    set M := SA * powSum p k
    set q := p ^ (k + 1)
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hne : a * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero ha0 (pow_ne_zero _ hp.ne_zero)
    have hgoal_eq : SA * powSum p (k + 1) = M + SA * q := by rw [powSum_add_pow, mul_add]
    rw [hgoal_eq]
    have hLp : L * p ≤ SA := by
      have : L * p + L = L * (p + 1) := by ring
      omega
    have hLqL : q * L + L ≤ M + 1 := by
      cases k with
      | zero =>
        change p ^ 1 * L + L ≤ SA * powSum p 0 + 1
        simp only [pow_one, powSum, mul_one]; linarith
      | succ k' =>
        have hmul : L * p ^ (k' + 2) ≤ SA * p ^ (k' + 1) := by
          calc L * p ^ (k' + 2) = (L * p) * p ^ (k' + 1) := by ring
            _ ≤ SA * p ^ (k' + 1) := Nat.mul_le_mul_right _ hLp
        have hps_ge : p ^ (k' + 1) + 1 ≤ powSum p (k' + 1) := by
          rw [powSum_add_pow]; have := powSum_pos p k'; omega
        have hM_ge : SA * p ^ (k' + 1) + SA ≤ M := by
          calc SA * p ^ (k' + 1) + SA = SA * (p ^ (k' + 1) + 1) := by ring
            _ ≤ SA * powSum p (k' + 1) := Nat.mul_le_mul_left SA hps_ge
        have hqL : q * L = L * p ^ (k' + 2) := by dsimp [q]; ring
        omega
    have hLq : L + q ≤ M + 1 := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL1; omega
    intro t hL hU
    by_cases hle : t ≤ M
    · rcases ih t hL hle with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩), hTsum⟩
    · push Not at hle
      set x := min SA ((t - L) / q)
      have hx_le_SA : x ≤ SA := min_le_left _ _
      have hx_ge_L : L ≤ x := by
        apply le_min hLSA
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : L * q = q * L := mul_comm L q; omega
      have hqx_le : q * x ≤ t - L := by
        have h1 : x ≤ (t - L) / q := min_le_right _ _
        calc q * x ≤ q * ((t - L) / q) := Nat.mul_le_mul_left q h1
          _ ≤ t - L := Nat.mul_div_le (t - L) q
      have hqx_ge : t - M ≤ q * x := by
        by_cases hcase : SA ≤ (t - L) / q
        · have hx_eq : x = SA := min_eq_left hcase
          rw [hx_eq]; have : q * SA = SA * q := mul_comm q SA; omega
        · push Not at hcase
          have hx_eq : x = (t - L) / q := min_eq_right (le_of_lt hcase)
          rw [hx_eq]
          have hmod := Nat.mod_lt (t - L) hq_pos
          have hdiv := Nat.div_add_mod (t - L) q
          omega
      rcases ih (t - q * x) (by omega) (by omega) with ⟨T1, hT1sub, hT1sum⟩
      rcases hcov x hx_ge_L hx_le_SA with ⟨T2, hT2sub, hT2sum⟩
      set T2' := T2.image (q * ·)
      have hT1_sub' : T1 ⊆ (a * p ^ (k + 1)).divisors :=
        hT1sub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩)
      have hT2'_sub : T2' ⊆ (a * p ^ (k + 1)).divisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ a := (Nat.mem_divisors.mp (hT2sub hd)).1
        refine Nat.mem_divisors.mpr ⟨?_, hne⟩
        rcases hd_dvd with ⟨r, hr⟩
        exact ⟨r, by calc a * p ^ (k + 1) = (d * r) * q := by rw [hr]
          _ = (q * d) * r := by ring⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
        have hy_dvd : q * d ∣ a * p ^ k := (Nat.mem_divisors.mp (hT1sub hy1)).1
        have hq_dvd : p ^ (k + 1) ∣ a * p ^ k := dvd_trans (dvd_mul_right q d) hy_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hp_dvd_a : p ∣ a := by
          rcases hq_dvd with ⟨r, hr⟩
          have hr' : p ^ k * a = p ^ k * (p * r) := by
            calc p ^ k * a = a * p ^ k := mul_comm _ _
              _ = p ^ (k + 1) * r := hr
              _ = p ^ k * (p * r) := by ring
          exact ⟨r, Nat.eq_of_mul_eq_mul_left hpk_pos hr'⟩
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hp_dvd_a (dvd_refl p)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : T2'.sum id = q * x := by
        rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hq_pos h)]
        simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
      rw [hsum2]; omega

/- ### Concrete bases for 4641 (C1) and 106743 (C2) and ResCovers -/

private def divsInit_C1 : List ℕ := [1, 3, 7, 13, 17, 21, 39, 51, 91]
private def divsRest_C1 : List ℕ := [119, 221, 273, 357, 663, 1547]

private lemma cov_C1_base : Covers 4641 37 3386 :=
  covers_of_init_greedy (dInit := divsInit_C1) (dRest := divsRest_C1) (U0 := 206)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private lemma small_C1 {t : ℕ} (ht : t < 37) (hmod : t % 4 = 2)
    (hne2 : t ≠ 2) (hne6 : t ≠ 6) (hne26 : t ≠ 26) :
    ∃ T ⊆ (4641).divisors, T.sum id = t :=
  small_mod4_3_of_check (ds := divsInit_C1) (L := 37)
    (by decide) (by decide) (by decide) (by decide +kernel) ht hmod hne2 hne6 hne26

private def divsInit_C2 : List ℕ := [1, 3, 7, 13, 17, 21, 23]
private def divsRest_C2 : List ℕ :=
  [39, 51, 69, 91, 119, 161, 221, 273, 299, 357, 391, 483, 663, 897, 1173, 1547,
   2093, 2737, 4641, 5083, 6279, 8211, 15249, 35581]

private lemma cov_C2_base : Covers 106743 20 86773 :=
  covers_of_init_greedy (dInit := divsInit_C2) (dRest := divsRest_C2) (U0 := 65)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private lemma small_C2 {t : ℕ} (ht : t < 20) (hmod : t % 4 = 2)
    (hne2 : t ≠ 2) (hne6 : t ≠ 6) :
    ∃ T ⊆ (106743).divisors, T.sum id = t :=
  small_mod4_2_of_check (ds := divsInit_C2) (L := 20)
    (by decide) (by decide) (by decide) (by decide +kernel) ht hmod hne2 hne6

private lemma rc_7 : ResCovers 663 7 33 :=
  resCovers_of_check (ds := [1, 3, 13, 17]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_13 : ResCovers 357 13 32 :=
  resCovers_of_check (ds := [1, 3, 7, 17, 21]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_17 : ResCovers 273 17 53 :=
  resCovers_of_check (ds := [1, 3, 7, 13, 21, 39]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_23 : ResCovers 4641 23 42 :=
  resCovers_of_check (ds := [1, 3, 7, 13, 17, 21]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma lift_base_C1 {e2 e3 e4 : ℕ} (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) :
    ∃ SA4, Covers (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4) 37 SA4 ∧
      3386 ≤ SA4 ∧ 4641 * SA4 = 3386 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4) := by
  have h1 : Covers (663 * 7 ^ (1 + (e2 - 1))) 37 (7 ^ (e2 - 1) * 3386) :=
    mul_lift_iter (u := 663) (p := 7) (k := 1) (L := 37) (U := 3386) (R := 33)
      (by decide) (by decide) (by decide) rc_7 (by decide) (by simpa using cov_C1_base) (e2 - 1)
  have he2' : 1 + (e2 - 1) = e2 := by omega
  rw [he2'] at h1
  set U2 := 7 ^ (e2 - 1) * 3386
  have hU2_ge : 3386 ≤ U2 := Nat.le_mul_of_pos_left 3386 (pow_pos (by decide) _)
  have h1' : Covers ((3 * 7 ^ e2 * 17) * 13 ^ 1) 37 U2 := by
    convert h1 using 1; ring
  have hrc13 : ResCovers (3 * 7 ^ e2 * 17) 13 32 := by
    apply resCovers_mono_dvd (u := 357) (by positivity)
    · exact ⟨7 ^ (e2 - 1), by
        have : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, pow_succ']
        rw [this]; ring⟩
    · exact rc_13
  have hcop13 : (3 * 7 ^ e2 * 17).Coprime 13 :=
    (((by decide : Nat.Coprime 3 13).mul_left ((by decide : Nat.Coprime 7 13).pow_left e2)).mul_left
      (by decide : Nat.Coprime 17 13))
  have h2 : Covers ((3 * 7 ^ e2 * 17) * 13 ^ (1 + (e3 - 1))) 37 (13 ^ (e3 - 1) * U2) :=
    mul_lift_iter (by positivity) (by decide) hcop13 hrc13 (by omega) h1' (e3 - 1)
  have he3' : 1 + (e3 - 1) = e3 := by omega
  rw [he3'] at h2
  set U3 := 13 ^ (e3 - 1) * U2
  have hU3_ge : 3386 ≤ U3 := le_trans hU2_ge (Nat.le_mul_of_pos_left U2 (pow_pos (by decide) _))
  have h2' : Covers ((3 * 7 ^ e2 * 13 ^ e3) * 17 ^ 1) 37 U3 := by
    convert h2 using 1; ring
  have hrc17 : ResCovers (3 * 7 ^ e2 * 13 ^ e3) 17 53 := by
    apply resCovers_mono_dvd (u := 273) (by positivity)
    · exact ⟨7 ^ (e2 - 1) * 13 ^ (e3 - 1), by
        have h7 : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, pow_succ']
        have h13 : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by conv_lhs => rw [show e3 = (e3 - 1) + 1 by omega, pow_succ']
        rw [h7, h13]; ring⟩
    · exact rc_17
  have hcop17 : (3 * 7 ^ e2 * 13 ^ e3).Coprime 17 :=
    (((by decide : Nat.Coprime 3 17).mul_left ((by decide : Nat.Coprime 7 17).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 17).pow_left e3))
  have h3 : Covers ((3 * 7 ^ e2 * 13 ^ e3) * 17 ^ (1 + (e4 - 1))) 37 (17 ^ (e4 - 1) * U3) :=
    mul_lift_iter (by positivity) (by decide) hcop17 hrc17 (by omega) h2' (e4 - 1)
  have he4' : 1 + (e4 - 1) = e4 := by omega
  rw [he4'] at h3
  set SA4 := 17 ^ (e4 - 1) * U3
  refine ⟨SA4, h3, le_trans hU3_ge (Nat.le_mul_of_pos_left U3 (pow_pos (by decide) _)), ?_⟩
  have h7 : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, pow_succ']
  have h13 : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by conv_lhs => rw [show e3 = (e3 - 1) + 1 by omega, pow_succ']
  have h17 : 17 ^ e4 = 17 * 17 ^ (e4 - 1) := by conv_lhs => rw [show e4 = (e4 - 1) + 1 by omega, pow_succ']
  dsimp [SA4, U3, U2]; rw [h7, h13, h17]; ring

private lemma lift_base_C2 {e2 e3 e4 e5 : ℕ} (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) :
    ∃ SA5, Covers (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5) 20 SA5 ∧
      86773 ≤ SA5 ∧ 106743 * SA5 = 86773 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5) := by
  have hrc7' : ResCovers (3 * 13 * 17 * 23) 7 33 :=
    resCovers_mono_dvd (u := 663) (by decide) (by decide) rc_7
  have h1 : Covers ((3 * 13 * 17 * 23) * 7 ^ (1 + (e2 - 1))) 20 (7 ^ (e2 - 1) * 86773) :=
    mul_lift_iter (u := 3 * 13 * 17 * 23) (p := 7) (k := 1) (L := 20) (U := 86773) (R := 33)
      (by decide) (by decide) (by decide) hrc7' (by decide) (by simpa using cov_C2_base) (e2 - 1)
  have he2' : 1 + (e2 - 1) = e2 := by omega
  rw [he2'] at h1
  set U2 := 7 ^ (e2 - 1) * 86773
  have hU2_ge : 86773 ≤ U2 := Nat.le_mul_of_pos_left 86773 (pow_pos (by decide) _)
  have h1' : Covers ((3 * 7 ^ e2 * 17 * 23) * 13 ^ 1) 20 U2 := by convert h1 using 1; ring
  have hrc13 : ResCovers (3 * 7 ^ e2 * 17 * 23) 13 32 := by
    apply resCovers_mono_dvd (u := 357) (by positivity)
    · exact ⟨7 ^ (e2 - 1) * 23, by
        have h7 : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, pow_succ']
        rw [h7]; ring⟩
    · exact rc_13
  have hcop13 : (3 * 7 ^ e2 * 17 * 23).Coprime 13 :=
    ((((by decide : Nat.Coprime 3 13).mul_left ((by decide : Nat.Coprime 7 13).pow_left e2)).mul_left
      (by decide : Nat.Coprime 17 13)).mul_left (by decide : Nat.Coprime 23 13))
  have h2 : Covers ((3 * 7 ^ e2 * 17 * 23) * 13 ^ (1 + (e3 - 1))) 20 (13 ^ (e3 - 1) * U2) :=
    mul_lift_iter (by positivity) (by decide) hcop13 hrc13 (by omega) h1' (e3 - 1)
  have he3' : 1 + (e3 - 1) = e3 := by omega
  rw [he3'] at h2
  set U3 := 13 ^ (e3 - 1) * U2
  have hU3_ge : 86773 ≤ U3 := le_trans hU2_ge (Nat.le_mul_of_pos_left U2 (pow_pos (by decide) _))
  have h2' : Covers ((3 * 7 ^ e2 * 13 ^ e3 * 23) * 17 ^ 1) 20 U3 := by convert h2 using 1; ring
  have hrc17 : ResCovers (3 * 7 ^ e2 * 13 ^ e3 * 23) 17 53 := by
    apply resCovers_mono_dvd (u := 273) (by positivity)
    · exact ⟨7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 23, by
        have h7 : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, pow_succ']
        have h13 : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by conv_lhs => rw [show e3 = (e3 - 1) + 1 by omega, pow_succ']
        rw [h7, h13]; ring⟩
    · exact rc_17
  have hcop17 : (3 * 7 ^ e2 * 13 ^ e3 * 23).Coprime 17 :=
    ((((by decide : Nat.Coprime 3 17).mul_left ((by decide : Nat.Coprime 7 17).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 17).pow_left e3)).mul_left (by decide : Nat.Coprime 23 17))
  have h3 : Covers ((3 * 7 ^ e2 * 13 ^ e3 * 23) * 17 ^ (1 + (e4 - 1))) 20 (17 ^ (e4 - 1) * U3) :=
    mul_lift_iter (by positivity) (by decide) hcop17 hrc17 (by omega) h2' (e4 - 1)
  have he4' : 1 + (e4 - 1) = e4 := by omega
  rw [he4'] at h3
  set U4 := 17 ^ (e4 - 1) * U3
  have hU4_ge : 86773 ≤ U4 := le_trans hU3_ge (Nat.le_mul_of_pos_left U3 (pow_pos (by decide) _))
  have h3' : Covers ((3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4) * 23 ^ 1) 20 U4 := by convert h3 using 1; ring
  have hrc23 : ResCovers (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4) 23 42 := by
    apply resCovers_mono_dvd (u := 4641) (by positivity)
    · exact ⟨7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1), by
        have h7 : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, pow_succ']
        have h13 : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by conv_lhs => rw [show e3 = (e3 - 1) + 1 by omega, pow_succ']
        have h17 : 17 ^ e4 = 17 * 17 ^ (e4 - 1) := by conv_lhs => rw [show e4 = (e4 - 1) + 1 by omega, pow_succ']
        rw [h7, h13, h17]; ring⟩
    · exact rc_23
  have hcop23 : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4).Coprime 23 :=
    ((((by decide : Nat.Coprime 3 23).mul_left ((by decide : Nat.Coprime 7 23).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 23).pow_left e3)).mul_left ((by decide : Nat.Coprime 17 23).pow_left e4))
  have h4 : Covers ((3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4) * 23 ^ (1 + (e5 - 1))) 20 (23 ^ (e5 - 1) * U4) :=
    mul_lift_iter (by positivity) (by decide) hcop23 hrc23 (by omega) h3' (e5 - 1)
  have he5' : 1 + (e5 - 1) = e5 := by omega
  rw [he5'] at h4
  set SA5 := 23 ^ (e5 - 1) * U4
  refine ⟨SA5, h4, le_trans hU4_ge (Nat.le_mul_of_pos_left U4 (pow_pos (by decide) _)), ?_⟩
  have h7 : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, pow_succ']
  have h13 : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by conv_lhs => rw [show e3 = (e3 - 1) + 1 by omega, pow_succ']
  have h17 : 17 ^ e4 = 17 * 17 ^ (e4 - 1) := by conv_lhs => rw [show e4 = (e4 - 1) + 1 by omega, pow_succ']
  have h23 : 23 ^ e5 = 23 * 23 ^ (e5 - 1) := by conv_lhs => rw [show e5 = (e5 - 1) + 1 by omega, pow_succ']
  dsimp [SA5, U4, U3, U2]; rw [h7, h13, h17, h23]; ring

/- ### Part 3: 10-prime sigma product and exact-3^1 abundancy ratio bounds -/

private lemma sigma_ten_primes
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9) (h910 : p9 < p10) :
    sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) =
      powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 ∧
    sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
      powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
  have cop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ i j, (a ^ i).Coprime (b ^ j) := by
    intro a b ha hb hab i j
    exact ((ha.coprime_iff_not_dvd.mpr (fun h => by
      rcases (hb.eq_one_or_self_of_dvd a h) with rfl | rfl
      · exact ha.ne_one rfl
      · omega)).pow_left i).pow_right j
  have c2 := cop hp1 hp2 h12 e1 e2
  have c3 := (cop hp1 hp3 (by omega) e1 e3).mul_left (cop hp2 hp3 h23 e2 e3)
  have c4 := ((cop hp1 hp4 (by omega) e1 e4).mul_left (cop hp2 hp4 (by omega) e2 e4)).mul_left (cop hp3 hp4 h34 e3 e4)
  have c5 := (((cop hp1 hp5 (by omega) e1 e5).mul_left (cop hp2 hp5 (by omega) e2 e5)).mul_left
    (cop hp3 hp5 (by omega) e3 e5)).mul_left (cop hp4 hp5 h45 e4 e5)
  have c6 := ((((cop hp1 hp6 (by omega) e1 e6).mul_left (cop hp2 hp6 (by omega) e2 e6)).mul_left
    (cop hp3 hp6 (by omega) e3 e6)).mul_left (cop hp4 hp6 (by omega) e4 e6)).mul_left (cop hp5 hp6 h56 e5 e6)
  have c7 := (((((cop hp1 hp7 (by omega) e1 e7).mul_left (cop hp2 hp7 (by omega) e2 e7)).mul_left
    (cop hp3 hp7 (by omega) e3 e7)).mul_left (cop hp4 hp7 (by omega) e4 e7)).mul_left
    (cop hp5 hp7 (by omega) e5 e7)).mul_left (cop hp6 hp7 h67 e6 e7)
  have c8 := ((((((cop hp1 hp8 (by omega) e1 e8).mul_left (cop hp2 hp8 (by omega) e2 e8)).mul_left
    (cop hp3 hp8 (by omega) e3 e8)).mul_left (cop hp4 hp8 (by omega) e4 e8)).mul_left
    (cop hp5 hp8 (by omega) e5 e8)).mul_left (cop hp6 hp8 (by omega) e6 e8)).mul_left (cop hp7 hp8 h78 e7 e8)
  have c9 := (((((((cop hp1 hp9 (by omega) e1 e9).mul_left (cop hp2 hp9 (by omega) e2 e9)).mul_left
    (cop hp3 hp9 (by omega) e3 e9)).mul_left (cop hp4 hp9 (by omega) e4 e9)).mul_left
    (cop hp5 hp9 (by omega) e5 e9)).mul_left (cop hp6 hp9 (by omega) e6 e9)).mul_left
    (cop hp7 hp9 (by omega) e7 e9)).mul_left (cop hp8 hp9 h89 e8 e9)
  have c10 := ((((((((cop hp1 hp10 (by omega) e1 e10).mul_left (cop hp2 hp10 (by omega) e2 e10)).mul_left
    (cop hp3 hp10 (by omega) e3 e10)).mul_left (cop hp4 hp10 (by omega) e4 e10)).mul_left
    (cop hp5 hp10 (by omega) e5 e10)).mul_left (cop hp6 hp10 (by omega) e6 e10)).mul_left
    (cop hp7 hp10 (by omega) e7 e10)).mul_left (cop hp8 hp10 (by omega) e8 e10)).mul_left (cop hp9 hp10 h910 e9 e10)
  have hM : sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) =
      powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime c9,
        isMultiplicative_sigma.map_mul_of_coprime c8,
        isMultiplicative_sigma.map_mul_of_coprime c7,
        isMultiplicative_sigma.map_mul_of_coprime c6,
        isMultiplicative_sigma.map_mul_of_coprime c5,
        isMultiplicative_sigma.map_mul_of_coprime c4,
        isMultiplicative_sigma.map_mul_of_coprime c3,
        isMultiplicative_sigma.map_mul_of_coprime c2,
        sigma_one_apply_prime_pow hp1, sigma_one_apply_prime_pow hp2,
        sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp4,
        sigma_one_apply_prime_pow hp5, sigma_one_apply_prime_pow hp6,
        sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8,
        sigma_one_apply_prime_pow hp9]
  refine ⟨hM, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime c10, hM, sigma_one_apply_prime_pow hp10]

private lemma ten_ratio_e1_1_le
    {p2 p3 p4 p5 p6 p7 p8 p9 p10 e2 e3 e4 e5 e6 e7 e8 e9 e10 q2 q3 q4 q5 q6 q7 q8 q9 q10 : ℕ}
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (h2 : 2 ≤ q2) (hq2 : q2 ≤ p2) (h3 : 2 ≤ q3) (hq3 : q3 ≤ p3)
    (h4 : 2 ≤ q4) (hq4 : q4 ≤ p4) (h5 : 2 ≤ q5) (hq5 : q5 ≤ p5)
    (h6 : 2 ≤ q6) (hq6 : q6 ≤ p6) (h7 : 2 ≤ q7) (hq7 : q7 ≤ p7)
    (h8 : 2 ≤ q8) (hq8 : q8 ≤ p8) (h9 : 2 ≤ q9) (hq9 : q9 ≤ p9)
    (h10 : 2 ≤ q10) (hq10 : q10 ≤ p10) :
    (4 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
      (3 * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1) * (q10 - 1)) ≤
    (3 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) *
      (4 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9 * q10) := by
  have r2 := powSum_ratio_le (e := e2) hp2 h2 hq2
  have r3 := powSum_ratio_le (e := e3) hp3 h3 hq3
  have r4 := powSum_ratio_le (e := e4) hp4 h4 hq4
  have r5 := powSum_ratio_le (e := e5) hp5 h5 hq5
  have r6 := powSum_ratio_le (e := e6) hp6 h6 hq6
  have r7 := powSum_ratio_le (e := e7) hp7 h7 hq7
  have r8 := powSum_ratio_le (e := e8) hp8 h8 hq8
  have r9 := powSum_ratio_le (e := e9) hp9 h9 hq9
  have r10 := powSum_ratio_le (e := e10) hp10 h10 hq10
  have hmul :
      (powSum p2 e2 * (q2 - 1)) * (powSum p3 e3 * (q3 - 1)) * (powSum p4 e4 * (q4 - 1)) *
      (powSum p5 e5 * (q5 - 1)) * (powSum p6 e6 * (q6 - 1)) * (powSum p7 e7 * (q7 - 1)) *
      (powSum p8 e8 * (q8 - 1)) * (powSum p9 e9 * (q9 - 1)) * (powSum p10 e10 * (q10 - 1)) ≤
      (p2 ^ e2 * q2) * (p3 ^ e3 * q3) * (p4 ^ e4 * q4) * (p5 ^ e5 * q5) * (p6 ^ e6 * q6) *
      (p7 ^ e7 * q7) * (p8 ^ e8 * q8) * (p9 ^ e9 * q9) * (p10 ^ e10 * q10) := by
    gcongr
  have h12 : 12 * ((powSum p2 e2 * (q2 - 1)) * (powSum p3 e3 * (q3 - 1)) * (powSum p4 e4 * (q4 - 1)) *
      (powSum p5 e5 * (q5 - 1)) * (powSum p6 e6 * (q6 - 1)) * (powSum p7 e7 * (q7 - 1)) *
      (powSum p8 e8 * (q8 - 1)) * (powSum p9 e9 * (q9 - 1)) * (powSum p10 e10 * (q10 - 1))) ≤
      12 * ((p2 ^ e2 * q2) * (p3 ^ e3 * q3) * (p4 ^ e4 * q4) * (p5 ^ e5 * q5) * (p6 ^ e6 * q6) *
      (p7 ^ e7 * q7) * (p8 ^ e8 * q8) * (p9 ^ e9 * q9) * (p10 ^ e10 * q10)) :=
    Nat.mul_le_mul_left 12 hmul
  linarith

private lemma contra_of_ratio {n s A B : ℕ} (hab : 2 * n < s)
    (hle : s * A ≤ n * B) (hA : 0 < A) (hBA : B ≤ 2 * A) : False := by
  have h1 : 2 * n * A < s * A := Nat.mul_lt_mul_of_pos_right hab hA
  have h2 : n * B ≤ n * (2 * A) := Nat.mul_le_mul_left n hBA
  have h3 : n * (2 * A) = 2 * n * A := by ring
  omega

private lemma bound5_of_ratio {n s A B : ℕ} (hn : 0 < n)
    (hle : s * A ≤ n * B) (hBA : 5 * B < 11 * A) : 5 * s < 11 * n := by
  have hA : 0 < A := by omega
  have h1 : 5 * s * A = 5 * (s * A) := by ring
  have h2 : 5 * (s * A) ≤ 5 * (n * B) := Nat.mul_le_mul_left 5 hle
  have h3 : 5 * (n * B) = n * (5 * B) := by ring
  have h4 : n * (5 * B) < n * (11 * A) := Nat.mul_lt_mul_of_pos_left hBA hn
  have h5 : n * (11 * A) = 11 * n * A := by ring
  exact Nat.lt_of_mul_lt_mul_right (by omega : 5 * s * A < 11 * n * A)

/- ### Part 4: Certified prime list [29..8849] and unified O(1)-p10 checkers -/

private def primesAll : List ℕ := [
  29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
  113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
  349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599,
  601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859,
  863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
  1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
  1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447,
  1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579,
  1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723,
  1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
  1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039,
  2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207,
  2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351,
  2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683,
  2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803,
  2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971,
  2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
  3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329,
  3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499,
  3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637,
  3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803,
  3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967,
  3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133,
  4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289,
  4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483,
  4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651,
  4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817,
  4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999,
  5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171,
  5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381,
  5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519,
  5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689,
  5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851,
  5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047,
  6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217,
  6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361,
  6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569,
  6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737,
  6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911,
  6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079,
  7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283,
  7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489,
  7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639,
  7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823,
  7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011,
  8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209,
  8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377,
  8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581,
  8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737,
  8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849
]

private def hasDivLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivLoop n fuel (d + 2)

private lemma hasDivLoop_sound {n : ℕ} :
    ∀ fuel d, 2 ≤ d → hasDivLoop n fuel d = true → ¬ n.Prime
  | 0, _, _, h => by simp [hasDivLoop] at h
  | fuel + 1, d, hd2, h => by
    rw [hasDivLoop] at h
    by_cases hgt : d * d > n
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdvd : n % d == 0
      · intro hnp
        have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd)
        rcases hnp.eq_one_or_self_of_dvd d hdn with rfl | rfl
        · omega
        · nlinarith
      · simp only [hdvd, Bool.false_eq_true, ↓reduceIte] at h
        exact hasDivLoop_sound fuel (d + 2) (by omega) h

private def isComp (n : ℕ) : Bool :=
  if n < 2 then true
  else if n == 2 then false
  else if n % 2 == 0 then true
  else hasDivLoop n 48 3

private lemma isComp_sound {n : ℕ} (h : isComp n = true) : ¬ n.Prime := by
  unfold isComp at h
  by_cases h2 : n < 2
  · intro hp; have := hp.two_le; omega
  · simp only [h2, ↓reduceIte] at h
    by_cases heq2 : n == 2
    · simp [heq2] at h
    · simp only [heq2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases heven : n % 2 == 0
      · intro hp
        have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp heven)
        rcases hp.eq_one_or_self_of_dvd 2 h2n with h1 | h1
        · omega
        · exact heq2 (beq_iff_eq.mpr h1.symm)
      · simp only [heven, Bool.false_eq_true, ↓reduceIte] at h
        exact hasDivLoop_sound 48 3 (by decide) h

private def checkPrimesFrom : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | fuel + 1, n, ps =>
    match ps with
    | p :: rest =>
      if n == p then checkPrimesFrom fuel (n + 1) rest
      else isComp n && checkPrimesFrom fuel (n + 1) (p :: rest)
    | [] => isComp n && checkPrimesFrom fuel (n + 1) []

private lemma checkPrimesFrom_ok : checkPrimesFrom (8861 - 29) 29 primesAll = true := by
  decide +kernel

private def CoversPrimesFrom (lo : ℕ) (l : List ℕ) : Prop :=
  (∀ p, p.Prime → lo ≤ p → p < 8861 → p ∈ l) ∧
  (∀ x ∈ l, lo ≤ x ∧ x < 8861) ∧
  l.Pairwise (· < ·)

private lemma checkPrimesFrom_sound :
    ∀ fuel n ps, checkPrimesFrom fuel n ps = true →
      (∀ p, p.Prime → n ≤ p → p < n + fuel → p ∈ ps) ∧
      (∀ x ∈ ps, n ≤ x ∧ x < n + fuel) ∧
      ps.Pairwise (· < ·)
  | 0, n, ps, h => by
    dsimp only [checkPrimesFrom] at h
    cases ps with
    | nil => exact ⟨fun _ _ _ _ => by omega, fun _ hx => by simp at hx, List.Pairwise.nil⟩
    | cons _ _ => simp at h
  | fuel + 1, n, ps, h => by
    dsimp only [checkPrimesFrom] at h
    cases ps with
    | nil =>
      simp only [Bool.and_eq_true] at h
      have hnp := isComp_sound h.1
      have ih := checkPrimesFrom_sound fuel (n + 1) [] h.2
      refine ⟨fun p hp hlo hhi => ?_, fun _ hx => by simp at hx, List.Pairwise.nil⟩
      have hne : p ≠ n := fun hpn => hnp (hpn ▸ hp)
      exact ih.1 p hp (by omega) (by omega)
    | cons a rest =>
      by_cases hna : n = a
      · subst hna
        simp only [beq_self_eq_true, ↓reduceIte] at h
        have ih := checkPrimesFrom_sound fuel (n + 1) rest h
        refine ⟨?_, ?_, ?_⟩
        · intro p hp hlo hhi
          rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem n (ih.1 p hp hlt (by omega))
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · omega
          · have := ih.2.1 x hxr; omega
        · rw [List.pairwise_cons]
          exact ⟨fun x hx => (ih.2.1 x hx).1, ih.2.2⟩
      · have hbeq : (n == a) = false := beq_false_of_ne hna
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        have hnp := isComp_sound h.1
        have ih := checkPrimesFrom_sound fuel (n + 1) (a :: rest) h.2
        refine ⟨?_, ?_, ih.2.2⟩
        · intro p hp hlo hhi
          have hne : p ≠ n := fun hpn => hnp (hpn ▸ hp)
          exact ih.1 p hp (by omega) (by omega)
        · intro x hx
          have := ih.2.1 x hx; omega

private lemma primesAll_covers : CoversPrimesFrom 29 primesAll := by
  have h := checkPrimesFrom_sound (8861 - 29) 29 primesAll checkPrimesFrom_ok
  refine ⟨fun p hp hlo hhi => h.1 p hp hlo (by omega),
    fun x hx => by have := h.2.1 x hx; omega, h.2.2⟩

private lemma coversPrimesFrom_step {lo a : ℕ} {rest : List ℕ}
    (h : CoversPrimesFrom lo (a :: rest)) : CoversPrimesFrom (a + 1) rest := by
  have hpw := List.pairwise_cons.mp h.2.2
  refine ⟨?_, ?_, hpw.2⟩
  · intro p hp hlo hhi
    have ha_lo : lo ≤ a := (h.2.1 a List.mem_cons_self).1
    have hmem := h.1 p hp (by omega) hhi
    rcases List.mem_cons.mp hmem with rfl | hxr
    · omega
    · exact hxr
  · intro x hx
    exact ⟨hpw.1 x hx, (h.2.1 x (List.mem_cons_of_mem a hx)).2⟩

private lemma coversPrimesFrom_head_le {lo a p : ℕ} {rest : List ℕ}
    (h : CoversPrimesFrom lo (a :: rest)) (hp : p.Prime) (hlo : lo ≤ p) (hlt : p < a) : False := by
  have ha_hi : a < 8861 := (h.2.1 a List.mem_cons_self).2
  have hmem := h.1 p hp hlo (by omega)
  have hpw := List.pairwise_cons.mp h.2.2
  rcases List.mem_cons.mp hmem with rfl | hxr
  · omega
  · have := hpw.1 p hxr; omega

/- ### O(1) p10 check for any excess E > 0 -/

private def checkE10 (E M sM p10 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ M * pe then true
    else if sM * se == 2 * (M * pe) + E then false
    else checkE10 E M sM p10 k (pe * p10) (se * p10 + 1)

private lemma checkE10_sound {E M sM p10 : ℕ} (hp10_pos : 0 < p10) :
    ∀ k j, checkE10 E M sM p10 k (p10 ^ j) (powSum p10 j) = true →
      ∀ e, j ≤ e → M * p10 ^ e < LIM → sM * powSum p10 e = 2 * (M * p10 ^ e) + E → False
  | 0, _, h => by simp [checkE10] at h
  | k + 1, j, h => by
    intro e hje hlt hsig
    rw [checkE10] at h
    by_cases hlim : LIM ≤ M * p10 ^ j
    · have hpow : p10 ^ j ≤ p10 ^ e := Nat.pow_le_pow_right hp10_pos hje
      have : M * p10 ^ j ≤ M * p10 ^ e := Nat.mul_le_mul_left M hpow
      omega
    · simp only [hlim, ↓reduceIte] at h
      by_cases heq : sM * powSum p10 j == 2 * (M * p10 ^ j) + E
      · simp [heq] at h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        rcases Nat.eq_or_lt_of_le hje with rfl | hgt
        · exact heq (beq_iff_eq.mpr hsig)
        · have h' : checkE10 E M sM p10 k (p10 ^ (j + 1)) (powSum p10 (j + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact checkE10_sound hp10_pos k (j + 1) h' e hgt hlt hsig

private def checkM (E M sM p9 : ℕ) : Bool :=
  if 2 * M ≤ sM then true
  else
    let D := 2 * M - sM
    if sM ≤ D * (p9 + 1) then true
    else
      let ok1 :=
        if sM < E then true
        else if (sM - E) % D != 0 then true
        else
          let p10 := (sM - E) / D
          p10 < p9 + 2 || LIM ≤ M * p10
      if !ok1 then false
      else if LIM ≤ M * (p9 + 2) * (p9 + 2) then true
      else
        let p10 := sM / D + 1
        if p10 < p9 + 2 || LIM ≤ M * p10 * p10 then true
        else checkE10 E M sM p10 10 (p10 * p10) (p10 * p10 + p10 + 1)

private lemma checkM_sound {E M sM p9 p10 e10 : ℕ}
    (hE_pos : 0 < E) (_hM_pos : 0 < M) (hM_def : sM < 2 * M)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hMp10_def : 2 ≤ e10 → sM * (p10 + 1) < 2 * (M * p10))
    (hn_lt : M * p10 ^ e10 < LIM)
    (hsig : sM * powSum p10 e10 = 2 * (M * p10 ^ e10) + E)
    (hchk : checkM E M sM p9 = true) : False := by
  unfold checkM at hchk
  have hnot_ab : ¬ 2 * M ≤ sM := by omega
  rw [if_neg hnot_ab] at hchk
  dsimp only at hchk
  set D := 2 * M - sM
  have hD_pos : 0 < D := by omega
  have hDs : D + sM = 2 * M := by omega
  have hab : 2 * (M * p10 ^ e10) < sM * powSum p10 e10 := by omega
  have hnot_def : ¬ sM ≤ D * (p9 + 1) := by
    intro hle
    have hr := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p9 + 2) h910
    have hmul : 2 * (M * p10 ^ e10) * (p9 + 1) < sM * (p10 ^ e10 * (p9 + 2)) := by
      calc 2 * (M * p10 ^ e10) * (p9 + 1)
          < (sM * powSum p10 e10) * (p9 + 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = sM * (powSum p10 e10 * ((p9 + 2) - 1)) := by simp; ring
        _ ≤ sM * (p10 ^ e10 * (p9 + 2)) := Nat.mul_le_mul_left sM hr
    have hlt2 : 2 * M * (p9 + 1) < sM * (p9 + 2) := by
      have hp10e : 0 < p10 ^ e10 := pow_pos hp10.pos e10
      exact Nat.lt_of_mul_lt_mul_right (by linarith : 2 * M * (p9 + 1) * p10 ^ e10 < sM * (p9 + 2) * p10 ^ e10)
    nlinarith
  rw [if_neg hnot_def] at hchk
  rcases Nat.eq_or_lt_of_le he10 with rfl | he10_ge2
  · simp only [pow_one] at hn_lt hsig
    have hps1 : powSum p10 1 = p10 + 1 := by simp [powSum]
    rw [hps1] at hsig
    have hDp : D * p10 + E = sM := by nlinarith
    have hnot_ltE : ¬ sM < E := by omega
    have hsub_eq : sM - E = D * p10 := by omega
    have hmod0 : (sM - E) % D = 0 := by rw [hsub_eq, Nat.mul_mod_right]
    have hdiv_eq : (sM - E) / D = p10 := by rw [hsub_eq, Nat.mul_div_cancel_left p10 hD_pos]
    have hbne : ((sM - E) % D != 0) = false := by simp [hmod0]
    have hcond : (decide (p10 < p9 + 2) || decide (LIM ≤ M * p10)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by omega, by omega⟩
    simp only [hnot_ltE, ↓reduceIte, hbne, Bool.false_eq_true, hdiv_eq, hcond] at hchk
    simp at hchk
  · have hok1 : (if sM < E then true else if ((sM - E) % D != 0) = true then true
        else decide ((sM - E) / D < p9 + 2) || decide (LIM ≤ M * ((sM - E) / D))) = true := by
      by_contra hne
      have hf : (if sM < E then true else if ((sM - E) % D != 0) = true then true
          else decide ((sM - E) / D < p9 + 2) || decide (LIM ≤ M * ((sM - E) / D))) = false :=
        Bool.eq_false_iff.mpr hne
      rw [hf] at hchk
      simp at hchk
    rw [hok1] at hchk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hsq_le : p10 * p10 ≤ p10 ^ e10 := by
      calc p10 * p10 = p10 ^ 2 := (sq p10).symm
        _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10_ge2
    have hnot_lim9 : ¬ LIM ≤ M * (p9 + 2) * (p9 + 2) := by
      have : (p9 + 2) * (p9 + 2) ≤ p10 * p10 := Nat.mul_le_mul h910 h910
      have : M * (p9 + 2) * (p9 + 2) ≤ M * p10 ^ e10 := by
        calc M * (p9 + 2) * (p9 + 2) = M * ((p9 + 2) * (p9 + 2)) := by ring
          _ ≤ M * (p10 * p10) := Nat.mul_le_mul_left M this
          _ ≤ M * p10 ^ e10 := Nat.mul_le_mul_left M hsq_le
      omega
    rw [if_neg hnot_lim9] at hchk
    have hdef1 := hMp10_def he10_ge2
    have hsM_lt : sM < D * p10 := by nlinarith
    have hDpred_lt : D * (p10 - 1) < sM := by
      have hplt := powSum_mul_pred_lt p10 e10 hp10.two_le
      have hp10_2 : 2 ≤ p10 := hp10.two_le
      have hmul : 2 * (M * p10 ^ e10) * (p10 - 1) < sM * (p10 * p10 ^ e10) := by
        calc 2 * (M * p10 ^ e10) * (p10 - 1)
            < (sM * powSum p10 e10) * (p10 - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
          _ = sM * (powSum p10 e10 * (p10 - 1)) := by ring
          _ ≤ sM * (p10 * p10 ^ e10) := Nat.mul_le_mul_left sM (le_of_lt hplt)
      have hlt2 : 2 * M * (p10 - 1) < sM * p10 := by
        have hp10e : 0 < p10 ^ e10 := pow_pos hp10.pos e10
        exact Nat.lt_of_mul_lt_mul_right (by linarith : 2 * M * (p10 - 1) * p10 ^ e10 < sM * p10 * p10 ^ e10)
      have hp10_sub : (p10 - 1) + 1 = p10 := by omega
      nlinarith
    have hdiv_p10 : sM / D + 1 = p10 := by
      have hdm := Nat.div_add_mod sM D
      have hml := Nat.mod_lt sM hD_pos
      have hp10_sub : (p10 - 1) + 1 = p10 := by omega
      have hq_le : sM / D ≤ p10 - 1 := by
        by_contra! hgt
        have h1 : p10 ≤ sM / D := by omega
        have h2 : D * p10 ≤ D * (sM / D) := Nat.mul_le_mul_left D h1
        omega
      have hq_ge : p10 - 1 ≤ sM / D := by
        by_contra! hlt
        have h1 : sM / D + 1 ≤ p10 - 1 := by omega
        have h2 : D * (sM / D + 1) ≤ D * (p10 - 1) := Nat.mul_le_mul_left D h1
        have h3 : D * (sM / D + 1) = D * (sM / D) + D := by ring
        omega
      omega
    rw [hdiv_p10] at hchk
    have hnot_cond2 : (decide (p10 < p9 + 2) || decide (LIM ≤ M * p10 * p10)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      have : M * p10 * p10 ≤ M * p10 ^ e10 := by
        calc M * p10 * p10 = M * (p10 * p10) := by ring
          _ ≤ M * p10 ^ e10 := Nat.mul_le_mul_left M hsq_le
      exact ⟨by omega, by omega⟩
    rw [hnot_cond2] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hpe2 : p10 * p10 = p10 ^ 2 := (sq p10).symm
    have hse2 : p10 ^ 2 + p10 + 1 = powSum p10 2 := by simp [powSum]; ring
    rw [hpe2, hse2] at hchk
    exact checkE10_sound hp10.pos 10 2 hchk e10 he10_ge2 hn_lt hsig

/- ### Helper lemma for p9 range [lo..hi] at m8 -/

private lemma p9_bounds_at_m8 {m8 s8 p8 p9 e9 p10 e10 : ℕ}
    (hm8_le_s8 : m8 ≤ s8) (hs8_def : s8 < 2 * m8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (_he10 : 1 ≤ e10)
    (hM_def : s8 * powSum p9 e9 < 2 * (m8 * p9 ^ e9))
    (hab : 2 * (m8 * p9 ^ e9 * p10 ^ e10) < s8 * powSum p9 e9 * powSum p10 e10) :
    max (p8 + 2) (s8 / (2 * m8 - s8) + 1) ≤ p9 ∧ p9 ≤ 2 * s8 / (2 * m8 - s8) + 2 := by
  set D := 2 * m8 - s8
  have hD_pos : 0 < D := by omega
  have hDs : D + s8 = 2 * m8 := by omega
  have hlo : s8 / D + 1 ≤ p9 := by
    have hpow_le : p9 ^ e9 * (p9 + 1) ≤ powSum p9 e9 * p9 := by
      have h2 : p9 ^ (e9 - 1) ≤ powSum p9 (e9 - 1) := pow_le_powSum p9 (e9 - 1)
      have he9' : e9 = (e9 - 1) + 1 := by omega
      have hpp : p9 ^ e9 = p9 ^ (e9 - 1) * p9 := by conv_lhs => rw [he9', pow_succ]
      have hadd : powSum p9 e9 = powSum p9 (e9 - 1) + p9 ^ e9 := by
        conv_lhs => rw [he9', powSum_add_pow]
        rw [← he9']
      nlinarith
    have hdef1 : s8 * (p9 + 1) < 2 * m8 * p9 := by
      have hmul : s8 * (p9 ^ e9 * (p9 + 1)) < 2 * (m8 * p9 ^ e9) * p9 := by
        calc s8 * (p9 ^ e9 * (p9 + 1))
            ≤ s8 * (powSum p9 e9 * p9) := Nat.mul_le_mul_left s8 hpow_le
          _ = (s8 * powSum p9 e9) * p9 := by ring
          _ < 2 * (m8 * p9 ^ e9) * p9 := Nat.mul_lt_mul_of_pos_right hM_def hp9.pos
      have hp9e : 0 < p9 ^ e9 := pow_pos hp9.pos e9
      exact Nat.lt_of_mul_lt_mul_right (by linarith : s8 * (p9 + 1) * p9 ^ e9 < 2 * m8 * p9 * p9 ^ e9)
    have hs8_lt : s8 < D * p9 := by nlinarith
    by_contra! hlt
    have hle : p9 ≤ s8 / D := by omega
    have h1 : D * p9 ≤ D * (s8 / D) := Nat.mul_le_mul_left D hle
    have hdm := Nat.div_add_mod s8 D
    omega
  have hhi : p9 ≤ 2 * s8 / D + 2 := by
    have r9 := powSum_ratio_le (e := e9) hp9 hp9.two_le (le_refl p9)
    have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p9 + 2) h910
    have hc := Nat.mul_le_mul r9 r10
    have hmul : 2 * (m8 * p9 ^ e9 * p10 ^ e10) * ((p9 - 1) * (p9 + 1)) <
        s8 * (p9 ^ e9 * p9 * (p10 ^ e10 * (p9 + 2))) := by
      calc 2 * (m8 * p9 ^ e9 * p10 ^ e10) * ((p9 - 1) * (p9 + 1))
          < (s8 * powSum p9 e9 * powSum p10 e10) * ((p9 - 1) * (p9 + 1)) :=
            Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by have := hp9.two_le; omega) (by omega))
        _ = s8 * ((powSum p9 e9 * (p9 - 1)) * (powSum p10 e10 * ((p9 + 2) - 1))) := by simp; ring
        _ ≤ s8 * ((p9 ^ e9 * p9) * (p10 ^ e10 * (p9 + 2))) := Nat.mul_le_mul_left s8 hc
    have hpos : 0 < p9 ^ e9 * p10 ^ e10 := Nat.mul_pos (pow_pos hp9.pos e9) (pow_pos hp10.pos e10)
    have hlt2 : 2 * m8 * ((p9 - 1) * (p9 + 1)) < s8 * (p9 * (p9 + 2)) :=
      Nat.lt_of_mul_lt_mul_right (by linarith :
        2 * m8 * ((p9 - 1) * (p9 + 1)) * (p9 ^ e9 * p10 ^ e10) < s8 * (p9 * (p9 + 2)) * (p9 ^ e9 * p10 ^ e10))
    have hp9_2 : 2 ≤ p9 := hp9.two_le
    have hsq_id : (p9 - 1) * (p9 + 1) + 1 = p9 * p9 := by
      cases p9 with | zero => omega | succ k => simp; ring
    have hDsq : D * (p9 * p9) < 2 * s8 * (p9 + 1) := by nlinarith
    by_contra! hgt
    have hge : 2 * s8 / D + 1 ≤ p9 - 2 := by omega
    have hdm := Nat.div_add_mod (2 * s8) D
    have hml := Nat.mod_lt (2 * s8) hD_pos
    have h1 : 2 * s8 < D * (p9 - 2) := by
      have : D * (2 * s8 / D + 1) ≤ D * (p9 - 2) := Nat.mul_le_mul_left D hge
      have : D * (2 * s8 / D + 1) = D * (2 * s8 / D) + D := by ring
      omega
    have h2 : 2 * s8 * (p9 + 1) < D * (p9 - 2) * (p9 + 1) :=
      Nat.mul_lt_mul_of_pos_right h1 (by omega)
    have h3 : (p9 - 2) * (p9 + 1) ≤ p9 * p9 := by
      have hge3 : 3 ≤ p9 := by have := Nat.zero_le (2 * s8 / D); omega
      clear * - hge3
      have hsub : (p9 - 2) + 2 = p9 := by omega
      nlinarith
    have h4 : D * (p9 - 2) * (p9 + 1) ≤ D * (p9 * p9) := by
      calc D * (p9 - 2) * (p9 + 1) = D * ((p9 - 2) * (p9 + 1)) := by ring
        _ ≤ D * (p9 * p9) := Nat.mul_le_mul_left D h3
    omega
  exact ⟨max_le h89 hlo, hhi⟩

/- ### Part 5: Unified C1 checker (E ∈ {2, 6, 26}) and soundness -/

private def spBad4 (f3 f13 : Bool) (sp : ℕ) : Bool :=
  (f3 && sp % 3 == 0) || sp % 7 == 0 || (f13 && sp % 13 == 0) || sp % 17 == 0

private lemma spBad4_false {f3 f13 : Bool} {sp : ℕ}
    (h3 : f3 = true → ¬ 3 ∣ sp) (h7 : ¬ 7 ∣ sp) (h13 : f13 = true → ¬ 13 ∣ sp) (h17 : ¬ 17 ∣ sp) :
    spBad4 f3 f13 sp = false := by
  unfold spBad4
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨?_, fun h => h7 (Nat.dvd_of_mod_eq_zero h)⟩, ?_⟩, fun h => h17 (Nat.dvd_of_mod_eq_zero h)⟩
  · cases f3 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (fun h => h3 rfl (Nat.dvd_of_mod_eq_zero h))
  · cases f13 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (fun h => h13 rfl (Nat.dvd_of_mod_eq_zero h))

private lemma powSum_ratio_mono (p j e : ℕ) (hje : j ≤ e) :
    powSum p j * p ^ e ≤ powSum p e * p ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hje
  clear hje
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : powSum p (j + d) * p ≤ powSum p (j + d + 1) := by rw [powSum]; omega
    calc powSum p j * p ^ (j + (d + 1))
        = (powSum p j * p ^ (j + d)) * p := by rw [← add_assoc, pow_succ]; ring
      _ ≤ (powSum p (j + d) * p ^ j) * p := Nat.mul_le_mul_right p ih
      _ = (powSum p (j + d) * p) * p ^ j := by ring
      _ ≤ powSum p (j + d + 1) * p ^ j := Nat.mul_le_mul_right _ hstep

private def checkE9_C1 (E : ℕ) (f3 f13 : Bool) (m8 s8 p5 p6 p7 p8 p9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, sp =>
    let A := m8 * pe
    if LIM ≤ A * (p9 + 2) then true
    else
      let B := s8 * sp
      if 2 * A ≤ B then true
      else
        let ok :=
          if spBad4 f3 f13 sp || sp % p5 == 0 || sp % p6 == 0 || sp % p7 == 0 || sp % p8 == 0 then true
          else checkM E A B p9
        if ok then checkE9_C1 E f3 f13 m8 s8 p5 p6 p7 p8 p9 k (pe * p9) (sp * p9 + 1) else false

private lemma checkE9_C1_sound {E : ℕ} {f3 f13 : Bool} {m8 s8 p5 p6 p7 p8 p9 p10 e10 : ℕ}
    (hE_pos : 0 < E) (hm8_pos : 0 < m8) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10) :
    ∀ k j, checkE9_C1 E f3 f13 m8 s8 p5 p6 p7 p8 p9 k (p9 ^ j) (powSum p9 j) = true →
      ∀ e9, j ≤ e9 →
        (s8 * powSum p9 e9 < 2 * (m8 * p9 ^ e9)) →
        (2 ≤ e10 → (s8 * powSum p9 e9) * (p10 + 1) < 2 * ((m8 * p9 ^ e9) * p10)) →
        (f3 = true → ¬ 3 ∣ powSum p9 e9) → ¬ 7 ∣ powSum p9 e9 →
        (f13 = true → ¬ 13 ∣ powSum p9 e9) → ¬ 17 ∣ powSum p9 e9 →
        ¬ p5 ∣ powSum p9 e9 → ¬ p6 ∣ powSum p9 e9 → ¬ p7 ∣ powSum p9 e9 → ¬ p8 ∣ powSum p9 e9 →
        m8 * p9 ^ e9 * p10 ^ e10 < LIM →
        (s8 * powSum p9 e9) * powSum p10 e10 = 2 * (m8 * p9 ^ e9 * p10 ^ e10) + E → False
  | 0, _, h => by simp [checkE9_C1] at h
  | k + 1, j, h => by
    intro e9 hje hM_def hMp10_def h3 h7 h13 h17 h5 h6 h7p h8 hn_lt hsig
    rw [checkE9_C1] at h
    dsimp only at h
    have hp10_ge : p9 + 2 ≤ p10 ^ e10 :=
      le_trans h910 (by calc p10 = p10 ^ 1 := (pow_one p10).symm
        _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10)
    have hpow_le : p9 ^ j ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos hje
    by_cases hlim : LIM ≤ m8 * p9 ^ j * (p9 + 2)
    · have : m8 * p9 ^ j * (p9 + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by gcongr
      omega
    · rw [if_neg hlim] at h
      by_cases habj : 2 * (m8 * p9 ^ j) ≤ s8 * powSum p9 j
      · have hinc : powSum p9 j * p9 ^ e9 ≤ powSum p9 e9 * p9 ^ j := powSum_ratio_mono p9 j e9 hje
        have hcontra : 2 * (m8 * p9 ^ e9) * p9 ^ j ≤ (s8 * powSum p9 e9) * p9 ^ j := by
          calc 2 * (m8 * p9 ^ e9) * p9 ^ j = (2 * (m8 * p9 ^ j)) * p9 ^ e9 := by ring
            _ ≤ (s8 * powSum p9 j) * p9 ^ e9 := Nat.mul_le_mul_right _ habj
            _ = s8 * (powSum p9 j * p9 ^ e9) := by ring
            _ ≤ s8 * (powSum p9 e9 * p9 ^ j) := Nat.mul_le_mul_left s8 hinc
            _ = (s8 * powSum p9 e9) * p9 ^ j := by ring
        have := Nat.le_of_mul_le_mul_right hcontra (pow_pos hp9.pos j)
        omega
      · rw [if_neg habj] at h
        have hok_split : (if (spBad4 f3 f13 (powSum p9 j) || powSum p9 j % p5 == 0 ||
            powSum p9 j % p6 == 0 || powSum p9 j % p7 == 0 || powSum p9 j % p8 == 0) = true then true
            else checkM E (m8 * p9 ^ j) (s8 * powSum p9 j) p9) = true ∧
            checkE9_C1 E f3 f13 m8 s8 p5 p6 p7 p8 p9 k (p9 ^ j * p9) (powSum p9 j * p9 + 1) = true := by
          by_cases hok : (if (spBad4 f3 f13 (powSum p9 j) || powSum p9 j % p5 == 0 ||
              powSum p9 j % p6 == 0 || powSum p9 j % p7 == 0 || powSum p9 j % p8 == 0) = true then true
              else checkM E (m8 * p9 ^ j) (s8 * powSum p9 j) p9) = true
          · rw [if_pos hok] at h; exact ⟨hok, h⟩
          · rw [if_neg hok] at h; simp at h
        rcases Nat.eq_or_lt_of_le hje with rfl | hgt
        · have hbad : (spBad4 f3 f13 (powSum p9 j) || powSum p9 j % p5 == 0 ||
              powSum p9 j % p6 == 0 || powSum p9 j % p7 == 0 || powSum p9 j % p8 == 0) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨⟨⟨spBad4_false h3 h7 h13 h17, fun hm => h5 (Nat.dvd_of_mod_eq_zero hm)⟩,
              fun hm => h6 (Nat.dvd_of_mod_eq_zero hm)⟩,
              fun hm => h7p (Nat.dvd_of_mod_eq_zero hm)⟩,
              fun hm => h8 (Nat.dvd_of_mod_eq_zero hm)⟩
          have hcm := hok_split.1
          rw [hbad] at hcm
          simp only [Bool.false_eq_true, ↓reduceIte] at hcm
          exact checkM_sound hE_pos (Nat.mul_pos hm8_pos (pow_pos hp9.pos j)) hM_def hp10 h910 he10
            hMp10_def hn_lt hsig hcm
        · have hrec : checkE9_C1 E f3 f13 m8 s8 p5 p6 p7 p8 p9 k (p9 ^ (j + 1)) (powSum p9 (j + 1)) = true := by
            simpa [pow_succ, powSum] using hok_split.2
          exact checkE9_C1_sound hE_pos hm8_pos hp9 hp10 h910 he10 k (j + 1) hrec e9 hgt
            hM_def hMp10_def h3 h7 h13 h17 h5 h6 h7p h8 hn_lt hsig

private def checkP9List_C1 (E : ℕ) (f3 f13 : Bool) (m8 s8 p5 p6 p7 p8 lo hi : ℕ) : List ℕ → Bool
  | [] => hi < 8861 || LIM ≤ m8 * 8861 * 8863
  | p9 :: rest =>
    if p9 < lo then checkP9List_C1 E f3 f13 m8 s8 p5 p6 p7 p8 lo hi rest
    else if hi < p9 then true
    else if LIM ≤ m8 * p9 * (p9 + 2) then true
    else
      let sp1 := p9 + 1
      let ok1 :=
        if spBad4 f3 f13 sp1 || sp1 % p5 == 0 || sp1 % p6 == 0 || sp1 % p7 == 0 || sp1 % p8 == 0 then true
        else if s8 % p9 == 0 then true
        else checkM E (m8 * p9) (s8 * sp1) p9
      let ok :=
        if !ok1 then false
        else if LIM ≤ m8 * (p9 * p9) * (p9 + 2) then true
        else if s8 % p9 == 0 then true
        else checkE9_C1 E f3 f13 m8 s8 p5 p6 p7 p8 p9 6 (p9 * p9) (p9 * p9 + p9 + 1)
      if ok then checkP9List_C1 E f3 f13 m8 s8 p5 p6 p7 p8 lo hi rest else false

private lemma checkP9List_C1_sound {E : ℕ} {f3 f13 : Bool} {m8 s8 p5 p6 p7 p8 lo hi p9 e9 p10 e10 : ℕ}
    (hE_pos : 0 < E) (hm8_pos : 0 < m8)
    (hp9 : p9.Prime) (hlo_le : lo ≤ p9) (hhi_le : p9 ≤ hi) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hM_def : s8 * powSum p9 e9 < 2 * (m8 * p9 ^ e9))
    (hMp10_def : 2 ≤ e10 → (s8 * powSum p9 e9) * (p10 + 1) < 2 * ((m8 * p9 ^ e9) * p10))
    (hp9_ndvd_s8 : ¬ p9 ∣ s8)
    (h3 : f3 = true → ¬ 3 ∣ powSum p9 e9) (h7 : ¬ 7 ∣ powSum p9 e9)
    (h13 : f13 = true → ¬ 13 ∣ powSum p9 e9) (h17 : ¬ 17 ∣ powSum p9 e9)
    (h5 : ¬ p5 ∣ powSum p9 e9) (h6 : ¬ p6 ∣ powSum p9 e9) (h7p : ¬ p7 ∣ powSum p9 e9) (h8 : ¬ p8 ∣ powSum p9 e9)
    (hn_lt : m8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hsig : (s8 * powSum p9 e9) * powSum p10 e10 = 2 * (m8 * p9 ^ e9 * p10 ^ e10) + E) :
    ∀ curLo l, CoversPrimesFrom curLo l → curLo ≤ p9 →
      checkP9List_C1 E f3 f13 m8 s8 p5 p6 p7 p8 lo hi l = true → False := by
  have hp9_prod : m8 * p9 * (p9 + 2) < LIM := by
    have h1 : p9 ≤ p9 ^ e9 := by calc p9 = p9 ^ 1 := (pow_one p9).symm
      _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
    have h2 : p9 + 2 ≤ p10 ^ e10 := le_trans h910 (by calc p10 = p10 ^ 1 := (pow_one p10).symm
      _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10)
    have : m8 * p9 * (p9 + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by gcongr
    omega
  intro curLo l
  induction l generalizing curLo with
  | nil =>
    intro hcov hcur hchk
    rw [checkP9List_C1] at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt | hlim
    · have hmem := hcov.1 p9 hp9 hcur (by omega)
      simp at hmem
    · by_cases hlt : p9 < 8861
      · have hmem := hcov.1 p9 hp9 hcur hlt
        simp at hmem
      · have hge : 8861 ≤ p9 := by omega
        have hge2 : 8863 ≤ p9 + 2 := by omega
        have : m8 * 8861 * 8863 ≤ m8 * p9 * (p9 + 2) := by gcongr
        omega
  | cons a rest ih =>
    intro hcov hcur hchk
    rw [checkP9List_C1] at hchk
    by_cases hal : a < lo
    · rw [if_pos hal] at hchk
      exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) hchk
    · rw [if_neg hal] at hchk
      by_cases hah : hi < a
      · exact coversPrimesFrom_head_le hcov hp9 hcur (by omega)
      · rw [if_neg hah] at hchk
        by_cases halim : LIM ≤ m8 * a * (a + 2)
        · have hlt : p9 < a := by
            by_contra! hge
            have : m8 * a * (a + 2) ≤ m8 * p9 * (p9 + 2) := by gcongr
            omega
          exact coversPrimesFrom_head_le hcov hp9 hcur hlt
        · rw [if_neg halim] at hchk
          dsimp only at hchk
          have hsplit : (let sp1 := a + 1
            let ok1 := if (spBad4 f3 f13 sp1 || sp1 % p5 == 0 || sp1 % p6 == 0 || sp1 % p7 == 0 || sp1 % p8 == 0) = true then true
              else if (s8 % a == 0) = true then true else checkM E (m8 * a) (s8 * sp1) a
            (if (!ok1) = true then false
              else if LIM ≤ m8 * (a * a) * (a + 2) then true
              else if (s8 % a == 0) = true then true
              else checkE9_C1 E f3 f13 m8 s8 p5 p6 p7 p8 a 6 (a * a) (a * a + a + 1)) = true) ∧
            checkP9List_C1 E f3 f13 m8 s8 p5 p6 p7 p8 lo hi rest = true := by
            by_cases hok : (let sp1 := a + 1
              let ok1 := if (spBad4 f3 f13 sp1 || sp1 % p5 == 0 || sp1 % p6 == 0 || sp1 % p7 == 0 || sp1 % p8 == 0) = true then true
                else if (s8 % a == 0) = true then true else checkM E (m8 * a) (s8 * sp1) a
              if (!ok1) = true then false
              else if LIM ≤ m8 * (a * a) * (a + 2) then true
              else if (s8 % a == 0) = true then true
              else checkE9_C1 E f3 f13 m8 s8 p5 p6 p7 p8 a 6 (a * a) (a * a + a + 1)) = true
            · rw [if_pos hok] at hchk; exact ⟨hok, hchk⟩
            · rw [if_neg hok] at hchk; simp at hchk
          by_cases hpa : p9 = a
          · subst hpa
            have hok := hsplit.1
            dsimp only at hok
            have hmod_ne : (s8 % p9 == 0) = false :=
              beq_false_of_ne (fun hm => hp9_ndvd_s8 (Nat.dvd_of_mod_eq_zero hm))
            rcases Nat.eq_or_lt_of_le he9 with rfl | he9_ge2
            · have hps1 : powSum p9 1 = p9 + 1 := by simp [powSum]
              rw [hps1] at h3 h7 h13 h17 h5 h6 h7p h8 hM_def hMp10_def hsig
              simp only [pow_one] at hM_def hMp10_def hn_lt hsig
              have hbad : (spBad4 f3 f13 (p9 + 1) || (p9 + 1) % p5 == 0 || (p9 + 1) % p6 == 0 ||
                  (p9 + 1) % p7 == 0 || (p9 + 1) % p8 == 0) = false := by
                simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                exact ⟨⟨⟨⟨spBad4_false h3 h7 h13 h17, fun hm => h5 (Nat.dvd_of_mod_eq_zero hm)⟩,
                  fun hm => h6 (Nat.dvd_of_mod_eq_zero hm)⟩,
                  fun hm => h7p (Nat.dvd_of_mod_eq_zero hm)⟩,
                  fun hm => h8 (Nat.dvd_of_mod_eq_zero hm)⟩
              rw [hbad, hmod_ne] at hok
              simp only [Bool.false_eq_true, ↓reduceIte] at hok
              have hcm : checkM E (m8 * p9) (s8 * (p9 + 1)) p9 = true := by
                by_contra hne
                have hf : checkM E (m8 * p9) (s8 * (p9 + 1)) p9 = false := Bool.eq_false_iff.mpr hne
                rw [hf] at hok; simp at hok
              exact checkM_sound hE_pos (Nat.mul_pos hm8_pos hp9.pos) hM_def hp10 h910 he10
                hMp10_def hn_lt hsig hcm
            · have hok1 : (if (spBad4 f3 f13 (p9 + 1) || (p9 + 1) % p5 == 0 || (p9 + 1) % p6 == 0 ||
                  (p9 + 1) % p7 == 0 || (p9 + 1) % p8 == 0) = true then true
                  else if (s8 % p9 == 0) = true then true else checkM E (m8 * p9) (s8 * (p9 + 1)) p9) = true := by
                by_contra hne
                have hf := Bool.eq_false_iff.mpr hne
                rw [hf] at hok; simp at hok
              rw [hok1] at hok
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
              have hnot_lim2 : ¬ LIM ≤ m8 * (p9 * p9) * (p9 + 2) := by
                have h1 : p9 * p9 ≤ p9 ^ e9 := by
                  calc p9 * p9 = p9 ^ 2 := (sq p9).symm
                    _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9_ge2
                have h2 : p9 + 2 ≤ p10 ^ e10 := le_trans h910 (by calc p10 = p10 ^ 1 := (pow_one p10).symm
                  _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10)
                have : m8 * (p9 * p9) * (p9 + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by gcongr
                omega
              rw [if_neg hnot_lim2, hmod_ne] at hok
              simp only [Bool.false_eq_true, ↓reduceIte] at hok
              have hpe2 : p9 * p9 = p9 ^ 2 := (sq p9).symm
              have hse2 : p9 ^ 2 + p9 + 1 = powSum p9 2 := by simp [powSum]; ring
              rw [hpe2, hse2] at hok
              exact checkE9_C1_sound hE_pos hm8_pos hp9 hp10 h910 he10 6 2 hok e9 he9_ge2
                hM_def hMp10_def h3 h7 h13 h17 h5 h6 h7p h8 hn_lt hsig
          · have hgt : a < p9 := by
              by_contra! hle
              exact coversPrimesFrom_head_le hcov hp9 hcur (by omega)
            exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) hsplit.2

/- Generic prime-power loop helper for p5..p8 and fixed primes -/

private def checkPowStep (p remMin curM curS : ℕ) (bad : ℕ → Bool) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, sp =>
    let nm := curM * pe
    if LIM ≤ nm * remMin then true
    else
      let ns := curS * sp
      let ok := if 2 * nm ≤ ns || bad sp then true else f nm ns
      if ok then checkPowStep p remMin curM curS bad f k (pe * p) (sp * p + 1) else false

private lemma checkPowStep_sound {p remMin curM curS : ℕ} {bad : ℕ → Bool} {f : ℕ → ℕ → Bool}
    (hp : 0 < p) :
    ∀ k j, checkPowStep p remMin curM curS bad f k (p ^ j) (powSum p j) = true →
      ∀ e, j ≤ e →
        curM * p ^ e * remMin < LIM →
        curS * powSum p e < 2 * (curM * p ^ e) →
        bad (powSum p e) = false →
        f (curM * p ^ e) (curS * powSum p e) = true
  | 0, _, h => by simp [checkPowStep] at h
  | k + 1, j, h => by
    intro e hje hlim hdef hbad
    rw [checkPowStep] at h
    dsimp only at h
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp hje
    by_cases hlm : LIM ≤ curM * p ^ j * remMin
    · have : curM * p ^ j * remMin ≤ curM * p ^ e * remMin := by gcongr
      omega
    · rw [if_neg hlm] at h
      have hsplit : (if (decide (2 * (curM * p ^ j) ≤ curS * powSum p j) || bad (powSum p j)) = true
          then true else f (curM * p ^ j) (curS * powSum p j)) = true ∧
          checkPowStep p remMin curM curS bad f k (p ^ j * p) (powSum p j * p + 1) = true := by
        by_cases hok : (if (decide (2 * (curM * p ^ j) ≤ curS * powSum p j) || bad (powSum p j)) = true
          then true else f (curM * p ^ j) (curS * powSum p j)) = true
        · rw [if_pos hok] at h; exact ⟨hok, h⟩
        · rw [if_neg hok] at h; simp at h
      rcases Nat.eq_or_lt_of_le hje with rfl | hgt
      · have hcond : (decide (2 * (curM * p ^ j) ≤ curS * powSum p j) || bad (powSum p j)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨by omega, hbad⟩
        have hok := hsplit.1
        rw [hcond] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        exact hok
      · have hrec : checkPowStep p remMin curM curS bad f k (p ^ (j + 1)) (powSum p (j + 1)) = true := by
          simpa [pow_succ, powSum] using hsplit.2
        exact checkPowStep_sound hp k (j + 1) hrec e hgt hlim hdef hbad

private def checkP8List_C1 (E : ℕ) (f3 f13 : Bool) (m7 s7 p5 p6 p7 : ℕ) : List ℕ → Bool
  | [] => true
  | p8 :: rest =>
    if 193 < p8 then true
    else if LIM ≤ m7 * p8 * (p8 + 2) * (p8 + 4) then true
    else if s7 * p8 * (p8 + 2) * (p8 + 4) ≤ 2 * m7 * (p8 - 1) * (p8 + 1) * (p8 + 3) then true
    else
      let ok := if s7 % p8 == 0 then true else
        checkPowStep p8 ((p8 + 2) * (p8 + 4)) m7 s7
          (fun sp => spBad4 f3 f13 sp || sp % p5 == 0 || sp % p6 == 0 || sp % p7 == 0)
          (fun m8 s8 =>
            let D := 2 * m8 - s8
            let lo := max (p8 + 2) (s8 / D + 1)
            let hi := 2 * s8 / D + 2
            if hi < lo || LIM ≤ m8 * lo * (lo + 2) then true
            else checkP9List_C1 E f3 f13 m8 s8 p5 p6 p7 p8 lo hi rest)
          8 p8 (p8 + 1)
      if ok then checkP8List_C1 E f3 f13 m7 s7 p5 p6 p7 rest else false

private def checkP7List_C1 (E : ℕ) (f3 f13 : Bool) (m6 s6 p5 p6 : ℕ) : List ℕ → Bool
  | [] => true
  | p7 :: rest =>
    if 91 < p7 then true
    else if LIM ≤ m6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) then true
    else if s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≤ 2 * m6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5) then true
    else
      let ok := if s6 % p7 == 0 then true else
        checkPowStep p7 ((p7 + 2) * (p7 + 4) * (p7 + 6)) m6 s6
          (fun sp => spBad4 f3 f13 sp || sp % p5 == 0 || sp % p6 == 0)
          (fun m7 s7 => checkP8List_C1 E f3 f13 m7 s7 p5 p6 p7 rest)
          8 p7 (p7 + 1)
      if ok then checkP7List_C1 E f3 f13 m6 s6 p5 p6 rest else false

private def checkP6List_C1 (E : ℕ) (f3 f13 : Bool) (lo2 hi2 m5 s5 p5 : ℕ) : List ℕ → Bool
  | [] => true
  | p6 :: rest =>
    if p6 < lo2 then checkP6List_C1 E f3 f13 lo2 hi2 m5 s5 p5 rest
    else if hi2 < p6 then true
    else if LIM ≤ m5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) then true
    else if s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤
        2 * m5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7) then true
    else
      let ok := if s5 % p6 == 0 then true else
        checkPowStep p6 ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) m5 s5
          (fun sp => spBad4 f3 f13 sp || sp % p5 == 0)
          (fun m6 s6 => checkP7List_C1 E f3 f13 m6 s6 p5 p6 rest)
          8 p6 (p6 + 1)
      if ok then checkP6List_C1 E f3 f13 lo2 hi2 m5 s5 p5 rest else false

private def checkP5List_C1 (E : ℕ) (f3 f13 : Bool) (lo1 hi1 lo2 hi2 m4 s4 : ℕ) : List ℕ → Bool
  | [] => true
  | p5 :: rest =>
    if p5 < lo1 then checkP5List_C1 E f3 f13 lo1 hi1 lo2 hi2 m4 s4 rest
    else if hi1 < p5 then true
    else if LIM ≤ m4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) then true
    else if s4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) ≤
        2 * m4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) * (p5 + 9) then true
    else
      let ok := if s4 % p5 == 0 then true else
        checkPowStep p5 ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) m4 s4
          (fun sp => spBad4 f3 f13 sp)
          (fun m5 s5 => checkP6List_C1 E f3 f13 lo2 hi2 m5 s5 p5 rest)
          8 p5 (p5 + 1)
      if ok then checkP5List_C1 E f3 f13 lo1 hi1 lo2 hi2 m4 s4 rest else false

private def checkAll_C1 (E : ℕ) (f3 f13 : Bool) (lo1 hi1 lo2 hi2 : ℕ) : Bool :=
  checkPowStep 7 (169 * 17 * 29 * 31 * 37 * 41 * 43 * 47) 3 4 (spBad4 f3 f13) (fun m2 s2 =>
    checkPowStep 13 (17 * 29 * 31 * 37 * 41 * 43 * 47) m2 s2 (spBad4 f3 f13) (fun m3 s3 =>
      checkPowStep 17 (29 * 31 * 37 * 41 * 43 * 47) m3 s3 (spBad4 f3 f13) (fun m4 s4 =>
        checkP5List_C1 E f3 f13 lo1 hi1 lo2 hi2 m4 s4 primesAll) 10 17 18) 10 169 183) 14 7 8

private lemma ok_C1_E2 : checkAll_C1 2 true true 29 49 31 62 = true := by decide +kernel
private lemma ok_C1_E26 : checkAll_C1 26 true false 29 49 31 62 = true := by decide +kernel
private lemma ok_C1_E6_a : checkAll_C1 6 false true 29 29 31 37 = true := by decide +kernel
private lemma ok_C1_E6_b : checkAll_C1 6 false true 29 29 38 62 = true := by decide +kernel
private lemma ok_C1_E6_c : checkAll_C1 6 false true 30 49 31 62 = true := by decide +kernel

/- ### Part 6: Unified C2 checker (E ∈ {2, 6}) -/

private def spBad5 (f3 : Bool) (sp : ℕ) : Bool :=
  (f3 && sp % 3 == 0) || sp % 7 == 0 || sp % 13 == 0 || sp % 17 == 0 || sp % 23 == 0

private lemma spBad5_false {f3 : Bool} {sp : ℕ}
    (h3 : f3 = true → ¬ 3 ∣ sp) (h7 : ¬ 7 ∣ sp) (h13 : ¬ 13 ∣ sp) (h17 : ¬ 17 ∣ sp) (h23 : ¬ 23 ∣ sp) :
    spBad5 f3 sp = false := by
  unfold spBad5
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨?_, fun h => h7 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h13 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h17 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h23 (Nat.dvd_of_mod_eq_zero h)⟩
  cases f3 with
  | false => exact Or.inl rfl
  | true => exact Or.inr (fun h => h3 rfl (Nat.dvd_of_mod_eq_zero h))

private def checkE9_C2 (E : ℕ) (f3 : Bool) (m8 s8 p6 p7 p8 p9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, sp =>
    let A := m8 * pe
    if LIM ≤ A * (p9 + 2) then true
    else
      let B := s8 * sp
      if 2 * A ≤ B then true
      else
        let ok :=
          if spBad5 f3 sp || sp % p6 == 0 || sp % p7 == 0 || sp % p8 == 0 then true
          else checkM E A B p9
        if ok then checkE9_C2 E f3 m8 s8 p6 p7 p8 p9 k (pe * p9) (sp * p9 + 1) else false

private lemma checkE9_C2_sound {E : ℕ} {f3 : Bool} {m8 s8 p6 p7 p8 p9 p10 e10 : ℕ}
    (hE_pos : 0 < E) (hm8_pos : 0 < m8) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10) :
    ∀ k j, checkE9_C2 E f3 m8 s8 p6 p7 p8 p9 k (p9 ^ j) (powSum p9 j) = true →
      ∀ e9, j ≤ e9 →
        (s8 * powSum p9 e9 < 2 * (m8 * p9 ^ e9)) →
        (2 ≤ e10 → (s8 * powSum p9 e9) * (p10 + 1) < 2 * ((m8 * p9 ^ e9) * p10)) →
        (f3 = true → ¬ 3 ∣ powSum p9 e9) → ¬ 7 ∣ powSum p9 e9 →
        ¬ 13 ∣ powSum p9 e9 → ¬ 17 ∣ powSum p9 e9 → ¬ 23 ∣ powSum p9 e9 →
        ¬ p6 ∣ powSum p9 e9 → ¬ p7 ∣ powSum p9 e9 → ¬ p8 ∣ powSum p9 e9 →
        m8 * p9 ^ e9 * p10 ^ e10 < LIM →
        (s8 * powSum p9 e9) * powSum p10 e10 = 2 * (m8 * p9 ^ e9 * p10 ^ e10) + E → False
  | 0, _, h => by simp [checkE9_C2] at h
  | k + 1, j, h => by
    intro e9 hje hM_def hMp10_def h3 h7 h13 h17 h23 h6 h7p h8 hn_lt hsig
    rw [checkE9_C2] at h
    dsimp only at h
    have hp10_ge : p9 + 2 ≤ p10 ^ e10 :=
      le_trans h910 (by calc p10 = p10 ^ 1 := (pow_one p10).symm
        _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10)
    have hpow_le : p9 ^ j ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos hje
    by_cases hlim : LIM ≤ m8 * p9 ^ j * (p9 + 2)
    · have : m8 * p9 ^ j * (p9 + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by gcongr
      omega
    · rw [if_neg hlim] at h
      by_cases habj : 2 * (m8 * p9 ^ j) ≤ s8 * powSum p9 j
      · have hinc : powSum p9 j * p9 ^ e9 ≤ powSum p9 e9 * p9 ^ j := powSum_ratio_mono p9 j e9 hje
        have hcontra : 2 * (m8 * p9 ^ e9) * p9 ^ j ≤ (s8 * powSum p9 e9) * p9 ^ j := by
          calc 2 * (m8 * p9 ^ e9) * p9 ^ j = (2 * (m8 * p9 ^ j)) * p9 ^ e9 := by ring
            _ ≤ (s8 * powSum p9 j) * p9 ^ e9 := Nat.mul_le_mul_right _ habj
            _ = s8 * (powSum p9 j * p9 ^ e9) := by ring
            _ ≤ s8 * (powSum p9 e9 * p9 ^ j) := Nat.mul_le_mul_left s8 hinc
            _ = (s8 * powSum p9 e9) * p9 ^ j := by ring
        have := Nat.le_of_mul_le_mul_right hcontra (pow_pos hp9.pos j)
        omega
      · rw [if_neg habj] at h
        have hok_split : (if (spBad5 f3 (powSum p9 j) || powSum p9 j % p6 == 0 ||
            powSum p9 j % p7 == 0 || powSum p9 j % p8 == 0) = true then true
            else checkM E (m8 * p9 ^ j) (s8 * powSum p9 j) p9) = true ∧
            checkE9_C2 E f3 m8 s8 p6 p7 p8 p9 k (p9 ^ j * p9) (powSum p9 j * p9 + 1) = true := by
          by_cases hok : (if (spBad5 f3 (powSum p9 j) || powSum p9 j % p6 == 0 ||
              powSum p9 j % p7 == 0 || powSum p9 j % p8 == 0) = true then true
              else checkM E (m8 * p9 ^ j) (s8 * powSum p9 j) p9) = true
          · rw [if_pos hok] at h; exact ⟨hok, h⟩
          · rw [if_neg hok] at h; simp at h
        rcases Nat.eq_or_lt_of_le hje with rfl | hgt
        · have hbad : (spBad5 f3 (powSum p9 j) || powSum p9 j % p6 == 0 ||
              powSum p9 j % p7 == 0 || powSum p9 j % p8 == 0) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨⟨spBad5_false h3 h7 h13 h17 h23, fun hm => h6 (Nat.dvd_of_mod_eq_zero hm)⟩,
              fun hm => h7p (Nat.dvd_of_mod_eq_zero hm)⟩,
              fun hm => h8 (Nat.dvd_of_mod_eq_zero hm)⟩
          have hcm := hok_split.1
          rw [hbad] at hcm
          simp only [Bool.false_eq_true, ↓reduceIte] at hcm
          exact checkM_sound hE_pos (Nat.mul_pos hm8_pos (pow_pos hp9.pos j)) hM_def hp10 h910 he10
            hMp10_def hn_lt hsig hcm
        · have hrec : checkE9_C2 E f3 m8 s8 p6 p7 p8 p9 k (p9 ^ (j + 1)) (powSum p9 (j + 1)) = true := by
            simpa [pow_succ, powSum] using hok_split.2
          exact checkE9_C2_sound hE_pos hm8_pos hp9 hp10 h910 he10 k (j + 1) hrec e9 hgt
            hM_def hMp10_def h3 h7 h13 h17 h23 h6 h7p h8 hn_lt hsig

private def checkP9List_C2 (E : ℕ) (f3 : Bool) (m8 s8 p6 p7 p8 lo hi : ℕ) : List ℕ → Bool
  | [] => hi < 8861 || LIM ≤ m8 * 8861 * 8863
  | p9 :: rest =>
    if p9 < lo then checkP9List_C2 E f3 m8 s8 p6 p7 p8 lo hi rest
    else if hi < p9 then true
    else if LIM ≤ m8 * p9 * (p9 + 2) then true
    else
      let sp1 := p9 + 1
      let ok1 :=
        if spBad5 f3 sp1 || sp1 % p6 == 0 || sp1 % p7 == 0 || sp1 % p8 == 0 then true
        else if s8 % p9 == 0 then true
        else checkM E (m8 * p9) (s8 * sp1) p9
      let ok :=
        if !ok1 then false
        else if LIM ≤ m8 * (p9 * p9) * (p9 + 2) then true
        else if s8 % p9 == 0 then true
        else checkE9_C2 E f3 m8 s8 p6 p7 p8 p9 6 (p9 * p9) (p9 * p9 + p9 + 1)
      if ok then checkP9List_C2 E f3 m8 s8 p6 p7 p8 lo hi rest else false

private lemma checkP9List_C2_sound {E : ℕ} {f3 : Bool} {m8 s8 p6 p7 p8 lo hi p9 e9 p10 e10 : ℕ}
    (hE_pos : 0 < E) (hm8_pos : 0 < m8)
    (hp9 : p9.Prime) (hlo_le : lo ≤ p9) (hhi_le : p9 ≤ hi) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hM_def : s8 * powSum p9 e9 < 2 * (m8 * p9 ^ e9))
    (hMp10_def : 2 ≤ e10 → (s8 * powSum p9 e9) * (p10 + 1) < 2 * ((m8 * p9 ^ e9) * p10))
    (hp9_ndvd_s8 : ¬ p9 ∣ s8)
    (h3 : f3 = true → ¬ 3 ∣ powSum p9 e9) (h7 : ¬ 7 ∣ powSum p9 e9)
    (h13 : ¬ 13 ∣ powSum p9 e9) (h17 : ¬ 17 ∣ powSum p9 e9) (h23 : ¬ 23 ∣ powSum p9 e9)
    (h6 : ¬ p6 ∣ powSum p9 e9) (h7p : ¬ p7 ∣ powSum p9 e9) (h8 : ¬ p8 ∣ powSum p9 e9)
    (hn_lt : m8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hsig : (s8 * powSum p9 e9) * powSum p10 e10 = 2 * (m8 * p9 ^ e9 * p10 ^ e10) + E) :
    ∀ curLo l, CoversPrimesFrom curLo l → curLo ≤ p9 →
      checkP9List_C2 E f3 m8 s8 p6 p7 p8 lo hi l = true → False := by
  have hp9_prod : m8 * p9 * (p9 + 2) < LIM := by
    have h1 : p9 ≤ p9 ^ e9 := by calc p9 = p9 ^ 1 := (pow_one p9).symm
      _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
    have h2 : p9 + 2 ≤ p10 ^ e10 := le_trans h910 (by calc p10 = p10 ^ 1 := (pow_one p10).symm
      _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10)
    have : m8 * p9 * (p9 + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by gcongr
    omega
  intro curLo l
  induction l generalizing curLo with
  | nil =>
    intro hcov hcur hchk
    rw [checkP9List_C2] at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hlt | hlim
    · have hmem := hcov.1 p9 hp9 hcur (by omega)
      simp at hmem
    · by_cases hlt : p9 < 8861
      · have hmem := hcov.1 p9 hp9 hcur hlt
        simp at hmem
      · have hge : 8861 ≤ p9 := by omega
        have hge2 : 8863 ≤ p9 + 2 := by omega
        have : m8 * 8861 * 8863 ≤ m8 * p9 * (p9 + 2) := by gcongr
        omega
  | cons a rest ih =>
    intro hcov hcur hchk
    rw [checkP9List_C2] at hchk
    by_cases hal : a < lo
    · rw [if_pos hal] at hchk
      exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) hchk
    · rw [if_neg hal] at hchk
      by_cases hah : hi < a
      · exact coversPrimesFrom_head_le hcov hp9 hcur (by omega)
      · rw [if_neg hah] at hchk
        by_cases halim : LIM ≤ m8 * a * (a + 2)
        · have hlt : p9 < a := by
            by_contra! hge
            have : m8 * a * (a + 2) ≤ m8 * p9 * (p9 + 2) := by gcongr
            omega
          exact coversPrimesFrom_head_le hcov hp9 hcur hlt
        · rw [if_neg halim] at hchk
          dsimp only at hchk
          have hsplit : (let sp1 := a + 1
            let ok1 := if (spBad5 f3 sp1 || sp1 % p6 == 0 || sp1 % p7 == 0 || sp1 % p8 == 0) = true then true
              else if (s8 % a == 0) = true then true else checkM E (m8 * a) (s8 * sp1) a
            (if (!ok1) = true then false
              else if LIM ≤ m8 * (a * a) * (a + 2) then true
              else if (s8 % a == 0) = true then true
              else checkE9_C2 E f3 m8 s8 p6 p7 p8 a 6 (a * a) (a * a + a + 1)) = true) ∧
            checkP9List_C2 E f3 m8 s8 p6 p7 p8 lo hi rest = true := by
            by_cases hok : (let sp1 := a + 1
              let ok1 := if (spBad5 f3 sp1 || sp1 % p6 == 0 || sp1 % p7 == 0 || sp1 % p8 == 0) = true then true
                else if (s8 % a == 0) = true then true else checkM E (m8 * a) (s8 * sp1) a
              if (!ok1) = true then false
              else if LIM ≤ m8 * (a * a) * (a + 2) then true
              else if (s8 % a == 0) = true then true
              else checkE9_C2 E f3 m8 s8 p6 p7 p8 a 6 (a * a) (a * a + a + 1)) = true
            · rw [if_pos hok] at hchk; exact ⟨hok, hchk⟩
            · rw [if_neg hok] at hchk; simp at hchk
          by_cases hpa : p9 = a
          · subst hpa
            have hok := hsplit.1
            dsimp only at hok
            have hmod_ne : (s8 % p9 == 0) = false :=
              beq_false_of_ne (fun hm => hp9_ndvd_s8 (Nat.dvd_of_mod_eq_zero hm))
            rcases Nat.eq_or_lt_of_le he9 with rfl | he9_ge2
            · have hps1 : powSum p9 1 = p9 + 1 := by simp [powSum]
              rw [hps1] at h3 h7 h13 h17 h23 h6 h7p h8 hM_def hMp10_def hsig
              simp only [pow_one] at hM_def hMp10_def hn_lt hsig
              have hbad : (spBad5 f3 (p9 + 1) || (p9 + 1) % p6 == 0 || (p9 + 1) % p7 == 0 ||
                  (p9 + 1) % p8 == 0) = false := by
                simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                exact ⟨⟨⟨spBad5_false h3 h7 h13 h17 h23, fun hm => h6 (Nat.dvd_of_mod_eq_zero hm)⟩,
                  fun hm => h7p (Nat.dvd_of_mod_eq_zero hm)⟩,
                  fun hm => h8 (Nat.dvd_of_mod_eq_zero hm)⟩
              rw [hbad, hmod_ne] at hok
              simp only [Bool.false_eq_true, ↓reduceIte] at hok
              have hcm : checkM E (m8 * p9) (s8 * (p9 + 1)) p9 = true := by
                by_contra hne
                have hf : checkM E (m8 * p9) (s8 * (p9 + 1)) p9 = false := Bool.eq_false_iff.mpr hne
                rw [hf] at hok; simp at hok
              exact checkM_sound hE_pos (Nat.mul_pos hm8_pos hp9.pos) hM_def hp10 h910 he10
                hMp10_def hn_lt hsig hcm
            · have hok1 : (if (spBad5 f3 (p9 + 1) || (p9 + 1) % p6 == 0 || (p9 + 1) % p7 == 0 ||
                  (p9 + 1) % p8 == 0) = true then true
                  else if (s8 % p9 == 0) = true then true else checkM E (m8 * p9) (s8 * (p9 + 1)) p9) = true := by
                by_contra hne
                have hf := Bool.eq_false_iff.mpr hne
                rw [hf] at hok; simp at hok
              rw [hok1] at hok
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
              have hnot_lim2 : ¬ LIM ≤ m8 * (p9 * p9) * (p9 + 2) := by
                have h1 : p9 * p9 ≤ p9 ^ e9 := by
                  calc p9 * p9 = p9 ^ 2 := (sq p9).symm
                    _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9_ge2
                have h2 : p9 + 2 ≤ p10 ^ e10 := le_trans h910 (by calc p10 = p10 ^ 1 := (pow_one p10).symm
                  _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10)
                have : m8 * (p9 * p9) * (p9 + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by gcongr
                omega
              rw [if_neg hnot_lim2, hmod_ne] at hok
              simp only [Bool.false_eq_true, ↓reduceIte] at hok
              have hpe2 : p9 * p9 = p9 ^ 2 := (sq p9).symm
              have hse2 : p9 ^ 2 + p9 + 1 = powSum p9 2 := by simp [powSum]; ring
              rw [hpe2, hse2] at hok
              exact checkE9_C2_sound hE_pos hm8_pos hp9 hp10 h910 he10 6 2 hok e9 he9_ge2
                hM_def hMp10_def h3 h7 h13 h17 h23 h6 h7p h8 hn_lt hsig
          · have hgt : a < p9 := by
              by_contra! hle
              exact coversPrimesFrom_head_le hcov hp9 hcur (by omega)
            exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) hsplit.2

private def checkP8List_C2 (E : ℕ) (f3 : Bool) (m7 s7 p6 p7 : ℕ) : List ℕ → Bool
  | [] => true
  | p8 :: rest =>
    if 497 < p8 then true
    else if LIM ≤ m7 * p8 * (p8 + 2) * (p8 + 4) then true
    else if s7 * p8 * (p8 + 2) * (p8 + 4) ≤ 2 * m7 * (p8 - 1) * (p8 + 1) * (p8 + 3) then true
    else
      let ok := if s7 % p8 == 0 then true else
        checkPowStep p8 ((p8 + 2) * (p8 + 4)) m7 s7
          (fun sp => spBad5 f3 sp || sp % p6 == 0 || sp % p7 == 0)
          (fun m8 s8 =>
            let D := 2 * m8 - s8
            let lo := max (p8 + 2) (s8 / D + 1)
            let hi := 2 * s8 / D + 2
            if hi < lo || LIM ≤ m8 * lo * (lo + 2) then true
            else checkP9List_C2 E f3 m8 s8 p6 p7 p8 lo hi rest)
          8 p8 (p8 + 1)
      if ok then checkP8List_C2 E f3 m7 s7 p6 p7 rest else false

private def checkP7List_C2 (E : ℕ) (f3 : Bool) (lo2 hi2 m6 s6 p6 : ℕ) : List ℕ → Bool
  | [] => true
  | p7 :: rest =>
    if p7 < lo2 then checkP7List_C2 E f3 lo2 hi2 m6 s6 p6 rest
    else if hi2 < p7 then true
    else if LIM ≤ m6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) then true
    else if s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≤ 2 * m6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5) then true
    else
      let ok := if s6 % p7 == 0 then true else
        checkPowStep p7 ((p7 + 2) * (p7 + 4) * (p7 + 6)) m6 s6
          (fun sp => spBad5 f3 sp || sp % p6 == 0)
          (fun m7 s7 => checkP8List_C2 E f3 m7 s7 p6 p7 rest)
          8 p7 (p7 + 1)
      if ok then checkP7List_C2 E f3 lo2 hi2 m6 s6 p6 rest else false

private def checkP6List_C2 (E : ℕ) (f3 : Bool) (lo1 hi1 lo2 hi2 m5 s5 : ℕ) : List ℕ → Bool
  | [] => true
  | p6 :: rest =>
    if p6 < lo1 then checkP6List_C2 E f3 lo1 hi1 lo2 hi2 m5 s5 rest
    else if hi1 < p6 then true
    else if LIM ≤ m5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) then true
    else if s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤
        2 * m5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7) then true
    else
      let ok := if s5 % p6 == 0 then true else
        checkPowStep p6 ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) m5 s5
          (fun sp => spBad5 f3 sp)
          (fun m6 s6 => checkP7List_C2 E f3 lo2 hi2 m6 s6 p6 rest)
          8 p6 (p6 + 1)
      if ok then checkP6List_C2 E f3 lo1 hi1 lo2 hi2 m5 s5 rest else false

private def checkAll_C2 (E : ℕ) (f3 : Bool) (lo1 hi1 lo2 hi2 : ℕ) : Bool :=
  checkPowStep 7 (169 * 17 * 23 * 31 * 37 * 41 * 43 * 47) 3 4 (spBad5 f3) (fun m2 s2 =>
    checkPowStep 13 (17 * 23 * 31 * 37 * 41 * 43 * 47) m2 s2 (spBad5 f3) (fun m3 s3 =>
      checkPowStep 17 (23 * 31 * 37 * 41 * 43 * 47) m3 s3 (spBad5 f3) (fun m4 s4 =>
        checkPowStep 23 (31 * 37 * 41 * 43 * 47) m4 s4 (spBad5 f3) (fun m5 s5 =>
          checkP6List_C2 E f3 lo1 hi1 lo2 hi2 m5 s5 primesAll) 9 23 24) 10 17 18) 10 169 183) 14 7 8

private lemma ok_C2_E2 : checkAll_C2 2 true 31 72 37 117 = true := by decide +kernel
private lemma ok_C2_E6_a : checkAll_C2 6 false 31 31 37 37 = true := by decide +kernel
private lemma ok_C2_E6_b : checkAll_C2 6 false 31 31 38 43 = true := by decide +kernel
private lemma ok_C2_E6_c : checkAll_C2 6 false 31 31 44 53 = true := by decide +kernel
private lemma ok_C2_E6_d : checkAll_C2 6 false 31 31 54 117 = true := by decide +kernel
private lemma ok_C2_E6_e : checkAll_C2 6 false 32 37 37 117 = true := by decide +kernel
private lemma ok_C2_E6_f : checkAll_C2 6 false 38 72 37 117 = true := by decide +kernel

/- ### Part 7: Soundness of checkAll_C1 and checkAll_C2 -/

private lemma checkP8List_C1_sound {E : ℕ} {f3 f13 : Bool}
    {m7 s7 p5 p6 p7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hE_pos : 0 < E) (hm7_pos : 0 < m7) (hm7_le : m7 ≤ s7)
    (hp8 : p8.Prime) (hp8_hi : p8 ≤ 193) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hd8 : s7 * powSum p8 e8 < 2 * (m7 * p8 ^ e8))
    (hd9 : (s7 * powSum p8 e8) * powSum p9 e9 < 2 * (m7 * p8 ^ e8 * p9 ^ e9))
    (hMp10_def : 2 ≤ e10 → ((s7 * powSum p8 e8) * powSum p9 e9) * (p10 + 1) < 2 * ((m7 * p8 ^ e8 * p9 ^ e9) * p10))
    (hnd_s7 : ¬ p8 ∣ s7) (hnd_s8 : ¬ p9 ∣ s7 * powSum p8 e8)
    (h3_8 : f3 = true → ¬ 3 ∣ powSum p8 e8) (h7_8 : ¬ 7 ∣ powSum p8 e8)
    (h13_8 : f13 = true → ¬ 13 ∣ powSum p8 e8) (h17_8 : ¬ 17 ∣ powSum p8 e8)
    (h5_8 : ¬ p5 ∣ powSum p8 e8) (h6_8 : ¬ p6 ∣ powSum p8 e8) (h7p_8 : ¬ p7 ∣ powSum p8 e8)
    (h3_9 : f3 = true → ¬ 3 ∣ powSum p9 e9) (h7_9 : ¬ 7 ∣ powSum p9 e9)
    (h13_9 : f13 = true → ¬ 13 ∣ powSum p9 e9) (h17_9 : ¬ 17 ∣ powSum p9 e9)
    (h5_9 : ¬ p5 ∣ powSum p9 e9) (h6_9 : ¬ p6 ∣ powSum p9 e9) (h7p_9 : ¬ p7 ∣ powSum p9 e9) (h8_9 : ¬ p8 ∣ powSum p9 e9)
    (hn_lt : m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hsig : ((s7 * powSum p8 e8) * powSum p9 e9) * powSum p10 e10 = 2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + E) :
    ∀ curLo l, CoversPrimesFrom curLo l → 2 ≤ curLo → curLo ≤ p8 →
      checkP8List_C1 E f3 f13 m7 s7 p5 p6 p7 l = true → False := by
  have hab : 2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < (s7 * powSum p8 e8 * powSum p9 e9) * powSum p10 e10 := by omega
  have hpow_ge : ∀ (p e q : ℕ), 1 ≤ q → q ≤ p → 1 ≤ e → q ≤ p ^ e := fun p e q hq hqp he =>
    le_trans hqp (by calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he)
  intro curLo l
  induction l generalizing curLo with
  | nil =>
    intro hcov _ hcur _
    have := hcov.1 p8 hp8 hcur (by omega)
    simp at this
  | cons a rest ih =>
    intro hcov hcur2 hcur hchk
    have ha_ge2 : 2 ≤ a := le_trans hcur2 (hcov.2.1 a List.mem_cons_self).1
    rw [checkP8List_C1] at hchk
    by_cases h193 : 193 < a
    · exact coversPrimesFrom_head_le hcov hp8 hcur (by omega)
    · rw [if_neg h193] at hchk
      by_cases hlim : LIM ≤ m7 * a * (a + 2) * (a + 4)
      · have hlt : p8 < a := by
          by_contra! hge
          have h1 := hpow_ge p8 e8 a (by omega : 1 ≤ a) hge he8
          have h2 := hpow_ge p9 e9 (a + 2) (by omega) (by omega) he9
          have h3 := hpow_ge p10 e10 (a + 4) (by omega) (by omega) he10
          have : m7 * a * (a + 2) * (a + 4) ≤ m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          omega
        exact coversPrimesFrom_head_le hcov hp8 hcur hlt
      · rw [if_neg hlim] at hchk
        by_cases hrat : s7 * a * (a + 2) * (a + 4) ≤ 2 * m7 * (a - 1) * (a + 1) * (a + 3)
        · have hlt : p8 < a := by
            by_contra! hge
            have ha2 : 2 ≤ a := ha_ge2
            have r8 := powSum_ratio_le (e := e8) hp8 ha2 hge
            have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ a + 2) (by omega)
            have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 4) (by omega)
            have hc := Nat.mul_le_mul (Nat.mul_le_mul r8 r9) r10
            have hcontra : (s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) * ((a - 1) * (a + 1) * (a + 3)) ≤
                (2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) * ((a - 1) * (a + 1) * (a + 3)) := by
              calc _ = s7 * (((powSum p8 e8 * (a - 1)) * (powSum p9 e9 * ((a + 2) - 1))) * (powSum p10 e10 * ((a + 4) - 1))) := by simp; ring
                _ ≤ s7 * (((p8 ^ e8 * a) * (p9 ^ e9 * (a + 2))) * (p10 ^ e10 * (a + 4))) := Nat.mul_le_mul_left s7 hc
                _ = (s7 * a * (a + 2) * (a + 4)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
                _ ≤ (2 * m7 * (a - 1) * (a + 1) * (a + 3)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
                _ = _ := by ring
            have := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
            omega
          exact coversPrimesFrom_head_le hcov hp8 hcur hlt
        · rw [if_neg hrat] at hchk
          dsimp only at hchk
          have hsplit : (if (s7 % a == 0) = true then true else
              checkPowStep a ((a + 2) * (a + 4)) m7 s7
                (fun sp => spBad4 f3 f13 sp || sp % p5 == 0 || sp % p6 == 0 || sp % p7 == 0)
                (fun m8 s8 =>
                  let D := 2 * m8 - s8
                  let lo := max (a + 2) (s8 / D + 1)
                  let hi := 2 * s8 / D + 2
                  if hi < lo || LIM ≤ m8 * lo * (lo + 2) then true
                  else checkP9List_C1 E f3 f13 m8 s8 p5 p6 p7 a lo hi rest)
                8 a (a + 1)) = true ∧
              checkP8List_C1 E f3 f13 m7 s7 p5 p6 p7 rest = true := by
            by_cases hok : (if (s7 % a == 0) = true then true else
              checkPowStep a ((a + 2) * (a + 4)) m7 s7
                (fun sp => spBad4 f3 f13 sp || sp % p5 == 0 || sp % p6 == 0 || sp % p7 == 0)
                (fun m8 s8 =>
                  let D := 2 * m8 - s8
                  let lo := max (a + 2) (s8 / D + 1)
                  let hi := 2 * s8 / D + 2
                  if hi < lo || LIM ≤ m8 * lo * (lo + 2) then true
                  else checkP9List_C1 E f3 f13 m8 s8 p5 p6 p7 a lo hi rest)
                8 a (a + 1)) = true
            · rw [if_pos hok] at hchk; exact ⟨hok, hchk⟩
            · rw [if_neg hok] at hchk; simp at hchk
          by_cases hpa : p8 = a
          · subst hpa
            have hok := hsplit.1
            have hmod_ne : (s7 % p8 == 0) = false :=
              beq_false_of_ne (fun hm => hnd_s7 (Nat.dvd_of_mod_eq_zero hm))
            rw [hmod_ne] at hok
            simp only [Bool.false_eq_true, ↓reduceIte] at hok
            have hstep : (let m8 := m7 * p8 ^ e8; let s8 := s7 * powSum p8 e8
              let D := 2 * m8 - s8
              let lo := max (p8 + 2) (s8 / D + 1)
              let hi := 2 * s8 / D + 2
              if hi < lo || LIM ≤ m8 * lo * (lo + 2) then true
              else checkP9List_C1 E f3 f13 m8 s8 p5 p6 p7 p8 lo hi rest) = true :=
              checkPowStep_sound hp8.pos 8 1 (by rw [pow_one, show powSum p8 1 = p8 + 1 by simp [powSum]]; exact hok) e8 he8
                (by have h9p := hpow_ge p9 e9 (p8 + 2) (by omega) h89 he9
                    have h10p := hpow_ge p10 e10 (p8 + 4) (by omega) (by omega) he10
                    have : (p8 + 2) * (p8 + 4) ≤ p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul h9p h10p
                    calc m7 * p8 ^ e8 * ((p8 + 2) * (p8 + 4))
                        ≤ m7 * p8 ^ e8 * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
                      _ = m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
                      _ < LIM := hn_lt)
                hd8
                (by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                    exact ⟨⟨⟨spBad4_false h3_8 h7_8 h13_8 h17_8, fun hm => h5_8 (Nat.dvd_of_mod_eq_zero hm)⟩,
                      fun hm => h6_8 (Nat.dvd_of_mod_eq_zero hm)⟩,
                      fun hm => h7p_8 (Nat.dvd_of_mod_eq_zero hm)⟩)
            dsimp only at hstep
            set m8 := m7 * p8 ^ e8
            set s8 := s7 * powSum p8 e8
            have hm8_le_s8 : m8 ≤ s8 := Nat.mul_le_mul hm7_le (pow_le_powSum p8 e8)
            have ⟨hlo_le, hhi_le⟩ := p9_bounds_at_m8 hm8_le_s8 hd8 hp9 h89 he9 hp10 h910 he10 hd9 hab
            set D := 2 * m8 - s8
            set lo := max (p8 + 2) (s8 / D + 1)
            set hi := 2 * s8 / D + 2
            have hnot_skip : (decide (hi < lo) || decide (LIM ≤ m8 * lo * (lo + 2))) = false := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
              refine ⟨by omega, ?_⟩
              have h1 := hpow_ge p9 e9 lo (by omega) hlo_le he9
              have h2 := hpow_ge p10 e10 (lo + 2) (by omega) (by omega) he10
              have : m8 * lo * (lo + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by gcongr
              omega
            rw [hnot_skip] at hstep
            simp only [Bool.false_eq_true, ↓reduceIte] at hstep
            exact checkP9List_C1_sound hE_pos (Nat.mul_pos hm7_pos (pow_pos hp8.pos e8))
              hp9 hlo_le hhi_le he9 hp10 h910 he10 hd9 hMp10_def hnd_s8
              h3_9 h7_9 h13_9 h17_9 h5_9 h6_9 h7p_9 h8_9 hn_lt hsig
              (p8 + 1) rest (coversPrimesFrom_step hcov) (by omega) hstep
          · have hgt : a < p8 := by
              by_contra! hle
              exact coversPrimesFrom_head_le hcov hp8 hcur (by omega)
            exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hsplit.2

set_option maxHeartbeats 800000 in
private lemma checkAll_C1_sound {E : ℕ} {f3 f13 : Bool}
    {lo1 hi1 lo2 hi2 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hE_pos : 0 < E)
    (he2 : 1 ≤ e2) (he3 : 2 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_lo : lo1 ≤ p5) (hp5_hi : p5 ≤ hi1) (he5 : 1 ≤ e5) (hp5_29 : 29 ≤ p5)
    (hp6 : p6.Prime) (hp6_lo : lo2 ≤ p6) (hp6_hi : p6 ≤ hi2) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_hi : p7 ≤ 91) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_hi : p8 ≤ 193) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (h37 : 37 ≤ p7) (h41 : 41 ≤ p8) (h43 : 43 ≤ p9) (h47 : 47 ≤ p10) (h31 : 31 ≤ p6)
    (hn_lt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hsig : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
        2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + E)
    (hdef : ∀ d ∈ (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient)
    (hnd_3 : f3 = true → ¬ 3 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_7 : ¬ 7 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_13 : f13 = true → ¬ 13 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_17 : ¬ 17 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_p5 : ¬ p5 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_p6 : ¬ p6 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_p7 : ¬ p7 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_p8 : ¬ p8 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_p9 : ¬ p9 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hchk : checkAll_C1 E f3 f13 lo1 hi1 lo2 hi2 = true) : False := by
  set n := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  set S := 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10
  have hab : 2 * n < S := by omega
  have hpow_ge : ∀ (p e q : ℕ), 1 ≤ q → q ≤ p → 1 ≤ e → q ≤ p ^ e := fun p e q hq hqp he =>
    le_trans hqp (by calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he)
  have hdef_pref : ∀ {d r : ℕ}, n = d * r → 0 < d → 1 < r → sigma 1 d < 2 * d := by
    intro d r heq hd hr
    have hlt : d < n := by rw [heq]; exact lt_mul_of_one_lt_right hd hr
    exact deficient_sigma (by omega) (hdef d (Nat.mem_properDivisors.mpr ⟨⟨r, heq⟩, hlt⟩))
  have cop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ i j, (a ^ i).Coprime (b ^ j) := by
    intro a b ha hb hab' i j
    exact ((ha.coprime_iff_not_dvd.mpr (fun h => by
      rcases (hb.eq_one_or_self_of_dvd a h) with rfl | rfl
      · exact ha.ne_one rfl
      · omega)).pow_left i).pow_right j
  have hs2 : sigma 1 (3 * 7 ^ e2) = 4 * powSum 7 e2 := by
    have h : 3 * 7 ^ e2 = 3 ^ 1 * 7 ^ e2 := by simp
    rw [h, isMultiplicative_sigma.map_mul_of_coprime (cop (by decide) (by decide) (by decide) 1 e2),
        sigma_one_apply_prime_pow (by decide) 1, sigma_one_apply_prime_pow (by decide) e2]; rfl
  have hs3 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3) = 4 * powSum 7 e2 * powSum 13 e3 := by
    have c : (3 * 7 ^ e2).Coprime (13 ^ e3) :=
      ((by decide : Nat.Coprime 3 13).pow_right e3).mul_left (cop (by decide) (by decide) (by decide) e2 e3)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs2, sigma_one_apply_prime_pow (by decide)]
  have hs4 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4) = 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3).Coprime (17 ^ e4) :=
      (((by decide : Nat.Coprime 3 17).pow_right e4).mul_left (cop (by decide) (by decide) (by decide) e2 e4)).mul_left
        (cop (by decide) (by decide) (by decide) e3 e4)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs3, sigma_one_apply_prime_pow (by decide)]
  have hs5 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4).Coprime (p5 ^ e5) :=
      ((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp5.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right e5).mul_left
        (cop (by decide) hp5 (by omega) e2 e5)).mul_left (cop (by decide) hp5 (by omega) e3 e5) |>.mul_left
        (cop (by decide) hp5 (by omega) e4 e5)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs4, sigma_one_apply_prime_pow hp5]
  have hs6 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5).Coprime (p6 ^ e6) :=
      (((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp6.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right e6).mul_left
        (cop (by decide) hp6 (by omega) e2 e6)).mul_left (cop (by decide) hp6 (by omega) e3 e6) |>.mul_left
        (cop (by decide) hp6 (by omega) e4 e6)).mul_left (cop hp5 hp6 (by omega) e5 e6)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs5, sigma_one_apply_prime_pow hp6]
  have hs7 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6).Coprime (p7 ^ e7) :=
      ((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp7.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right e7).mul_left
        (cop (by decide) hp7 (by omega) e2 e7)).mul_left (cop (by decide) hp7 (by omega) e3 e7) |>.mul_left
        (cop (by decide) hp7 (by omega) e4 e7)).mul_left (cop hp5 hp7 (by omega) e5 e7)).mul_left (cop hp6 hp7 (by omega) e6 e7)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs6, sigma_one_apply_prime_pow hp7]
  have hs8 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
      (((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp8.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right e8).mul_left
        (cop (by decide) hp8 (by omega) e2 e8)).mul_left (cop (by decide) hp8 (by omega) e3 e8) |>.mul_left
        (cop (by decide) hp8 (by omega) e4 e8)).mul_left (cop hp5 hp8 (by omega) e5 e8)).mul_left
        (cop hp6 hp8 (by omega) e6 e8)).mul_left (cop hp7 hp8 (by omega) e7 e8)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs7, sigma_one_apply_prime_pow hp8]
  have hs9 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime (p9 ^ e9) :=
      ((((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp9.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right e9).mul_left
        (cop (by decide) hp9 (by omega) e2 e9)).mul_left (cop (by decide) hp9 (by omega) e3 e9) |>.mul_left
        (cop (by decide) hp9 (by omega) e4 e9)).mul_left (cop hp5 hp9 (by omega) e5 e9)).mul_left
        (cop hp6 hp9 (by omega) e6 e9)).mul_left (cop hp7 hp9 (by omega) e7 e9)).mul_left (cop hp8 hp9 (by omega) e8 e9)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs8, sigma_one_apply_prime_pow hp9]
  have ndvd_of : ∀ {q x : ℕ}, x ∣ S → ¬ q ∣ S → ¬ q ∣ x := fun hx h hqx => h (dvd_trans hqx hx)
  have hd2 : 4 * powSum 7 e2 < 2 * (3 * 7 ^ e2) := by
    rw [← hs2]
    exact hdef_pref (r := 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (by positivity)
      (by have h1 : 13 ≤ 13 ^ e3 := hpow_ge 13 e3 13 (by decide) (le_refl _) (by omega)
          have h2 : 0 < 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
              (pow_pos hp5.pos _)) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _))
              (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : 13 ^ e3 ≤ 13 ^ e3 * (17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : 13 ^ e3 * (17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd3 : 4 * powSum 7 e2 * powSum 13 e3 < 2 * (3 * 7 ^ e2 * 13 ^ e3) := by
    rw [← hs3]
    exact hdef_pref (r := 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (by positivity)
      (by have h1 : 17 ≤ 17 ^ e4 := hpow_ge 17 e4 17 (by decide) (le_refl _) he4
          have h2 : 0 < p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp5.pos _)
              (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _))
              (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : 17 ^ e4 ≤ 17 ^ e4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : 17 ^ e4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd4 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 < 2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4) := by
    rw [← hs4]
    exact hdef_pref (r := p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (by positivity)
      (by have h1 : 29 ≤ p5 ^ e5 := hpow_ge p5 e5 29 (by decide) hp5_29 he5
          have h2 : 0 < p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp6.pos _)
              (pow_pos hp7.pos _)) (pow_pos hp8.pos _)) (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : p5 ^ e5 ≤ p5 ^ e5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : p5 ^ e5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd5 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5) := by
    rw [← hs5]
    exact hdef_pref (r := p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (Nat.mul_pos (by positivity) (pow_pos hp5.pos _))
      (by have h1 : 31 ≤ p6 ^ e6 := hpow_ge p6 e6 31 (by decide) h31 he6
          have h2 : 0 < p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp7.pos _) (pow_pos hp8.pos _))
              (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : p6 ^ e6 ≤ p6 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : p6 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd6 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    rw [← hs6]
    exact hdef_pref (r := p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp5.pos _)) (pow_pos hp6.pos _))
      (by have h1 : 37 ≤ p7 ^ e7 := hpow_ge p7 e7 37 (by decide) h37 he7
          have h2 : 0 < p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (pow_pos hp8.pos _) (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : p7 ^ e7 ≤ p7 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : p7 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd7 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
    rw [← hs7]
    exact hdef_pref (r := p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp5.pos _)) (pow_pos hp6.pos _)) (pow_pos hp7.pos _))
      (by have h1 : 41 ≤ p8 ^ e8 := hpow_ge p8 e8 41 (by decide) h41 he8
          have h2 : 0 < p9 ^ e9 * p10 ^ e10 := Nat.mul_pos (pow_pos hp9.pos _) (pow_pos hp10.pos _)
          have h3 : p8 ^ e8 ≤ p8 ^ e8 * (p9 ^ e9 * p10 ^ e10) := Nat.le_mul_of_pos_right _ h2
          have h4 : p8 ^ e8 * (p9 ^ e9 * p10 ^ e10) = p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd8 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
    rw [← hs8]
    exact hdef_pref (r := p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp5.pos _)) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _))
      (by have h1 : 43 ≤ p9 ^ e9 := hpow_ge p9 e9 43 (by decide) h43 he9
          have h2 : 0 < p10 ^ e10 := pow_pos hp10.pos _
          have h3 : p9 ^ e9 ≤ p9 ^ e9 * p10 ^ e10 := Nat.le_mul_of_pos_right _ h2
          omega)
  have hd9 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
    rw [← hs9]
    exact hdef_pref (r := p10 ^ e10)
      rfl (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp5.pos _)) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _)) (pow_pos hp9.pos _))
      (by have : 47 ≤ p10 ^ e10 := hpow_ge p10 e10 47 (by decide) h47 he10; omega)
  have hMp10_def : 2 ≤ e10 →
      (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * (p10 + 1) <
      2 * ((3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * p10) := by
    intro he10_2
    have hsig_Mp10 : sigma 1 ((3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * p10) =
        (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * (p10 + 1) := by
      have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Coprime p10 := by
        have c0 : Nat.Coprime 3 (p10 ^ 1) :=
          ((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp10.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right 1
        have c1 := (((((((c0.mul_left (cop (a := 7) (by decide) hp10 (by omega) e2 1)).mul_left
          (cop (a := 13) (by decide) hp10 (by omega) e3 1)).mul_left
          (cop (a := 17) (by decide) hp10 (by omega) e4 1)).mul_left
          (cop hp5 hp10 (by omega) e5 1)).mul_left
          (cop hp6 hp10 (by omega) e6 1)).mul_left
          (cop hp7 hp10 (by omega) e7 1)).mul_left
          (cop hp8 hp10 (by omega) e8 1)).mul_left (cop hp9 hp10 (by omega) e9 1)
        simpa using c1
      rw [isMultiplicative_sigma.map_mul_of_coprime c, hs9,
          show p10 = p10 ^ 1 from (pow_one p10).symm, sigma_one_apply_prime_pow hp10 1]
      simp [powSum]
    rw [← hsig_Mp10]
    exact hdef_pref (r := p10 ^ (e10 - 1))
      (by dsimp [n]; have h10 : p10 ^ e10 = p10 * p10 ^ (e10 - 1) := by conv_lhs => rw [show e10 = (e10 - 1) + 1 by omega, pow_succ']
          rw [h10]; ring)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp5.pos _)) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _)) (pow_pos hp9.pos _)) hp10.pos)
      (by have : 47 ≤ p10 ^ (e10 - 1) := hpow_ge p10 (e10 - 1) 47 (by decide) h47 (by omega); omega)
  have hdvd_f2 : powSum 7 e2 ∣ S := ⟨4 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f3 : powSum 13 e3 ∣ S := ⟨4 * powSum 7 e2 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f4 : powSum 17 e4 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f5 : powSum p5 e5 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f6 : powSum p6 e6 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f7 : powSum p7 e7 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f8 : powSum p8 e8 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f9 : powSum p9 e9 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p10 e10, by dsimp [S]; ring⟩
  unfold checkAll_C1 at hchk
  have h13_ge : 169 ≤ 13 ^ e3 := by
    calc 169 = 13 ^ 2 := by decide
      _ ≤ 13 ^ e3 := Nat.pow_le_pow_right (by decide) he3
  have h17_ge := hpow_ge 17 e4 17 (by decide) (le_refl _) he4
  have h29_ge := hpow_ge p5 e5 29 (by decide) hp5_29 he5
  have h31_ge := hpow_ge p6 e6 31 (by decide) h31 he6
  have h37_ge := hpow_ge p7 e7 37 (by decide) h37 he7
  have h41_ge := hpow_ge p8 e8 41 (by decide) h41 he8
  have h43_ge := hpow_ge p9 e9 43 (by decide) h43 he9
  have h47_ge := hpow_ge p10 e10 47 (by decide) h47 he10
  have hstep2 := checkPowStep_sound (by decide : 0 < 7) 14 1 (by rw [pow_one, show powSum 7 1 = 8 by decide]; exact hchk) e2 he2
    (by have : 169 * 17 * 29 * 31 * 37 * 41 * 43 * 47 ≤
          13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 3 * 7 ^ e2 * (169 * 17 * 29 * 31 * 37 * 41 * 43 * 47)
            ≤ 3 * 7 ^ e2 * (13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
          _ = n := by dsimp [n]; ring
          _ < LIM := hn_lt)
    hd2
    (spBad4_false
      (fun hf => ndvd_of hdvd_f2 (hnd_3 hf))
      (ndvd_of hdvd_f2 hnd_7)
      (fun hf => ndvd_of hdvd_f2 (hnd_13 hf))
      (ndvd_of hdvd_f2 hnd_17))
  have hstep3 := checkPowStep_sound (by decide : 0 < 13) 10 2
    (by rw [show (13 : ℕ) ^ 2 = 169 by decide, show powSum 13 2 = 183 by decide]; exact hstep2) e3 he3
    (by have : 17 * 29 * 31 * 37 * 41 * 43 * 47 ≤
          17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 3 * 7 ^ e2 * 13 ^ e3 * (17 * 29 * 31 * 37 * 41 * 43 * 47)
            ≤ 3 * 7 ^ e2 * 13 ^ e3 * (17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
          _ = n := by dsimp [n]; ring
          _ < LIM := hn_lt)
    hd3
    (spBad4_false
      (fun hf => ndvd_of hdvd_f3 (hnd_3 hf))
      (ndvd_of hdvd_f3 hnd_7)
      (fun hf => ndvd_of hdvd_f3 (hnd_13 hf))
      (ndvd_of hdvd_f3 hnd_17))
  have hstep4 : checkP5List_C1 E f3 f13 lo1 hi1 lo2 hi2 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4)
      (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4) primesAll = true :=
    checkPowStep_sound (by decide : 0 < 17) 10 1 (by rw [pow_one, show powSum 17 1 = 18 by decide]; exact hstep3) e4 he4
      (by have : 29 * 31 * 37 * 41 * 43 * 47 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * (29 * 31 * 37 * 41 * 43 * 47)
              ≤ 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = n := by dsimp [n]; ring
            _ < LIM := hn_lt)
      hd4
      (spBad4_false
        (fun hf => ndvd_of hdvd_f4 (hnd_3 hf))
        (ndvd_of hdvd_f4 hnd_7)
        (fun hf => ndvd_of hdvd_f4 (hnd_13 hf))
        (ndvd_of hdvd_f4 hnd_17))
  set m4 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4
  set s4 := 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4
  have hstep5 : ∃ rest5, CoversPrimesFrom (p5 + 1) rest5 ∧
      checkP6List_C1 E f3 f13 lo2 hi2 (m4 * p5 ^ e5) (s4 * powSum p5 e5) p5 rest5 = true := by
    suffices hgen : ∀ curLo l, CoversPrimesFrom curLo l → 2 ≤ curLo → curLo ≤ p5 →
        checkP5List_C1 E f3 f13 lo1 hi1 lo2 hi2 m4 s4 l = true →
        ∃ rest5, CoversPrimesFrom (p5 + 1) rest5 ∧
          checkP6List_C1 E f3 f13 lo2 hi2 (m4 * p5 ^ e5) (s4 * powSum p5 e5) p5 rest5 = true from
      hgen 29 primesAll primesAll_covers (by decide) hp5_29 hstep4
    intro curLo l
    induction l generalizing curLo with
    | nil => intro hcov _ hcur _; exfalso; have := hcov.1 p5 hp5 hcur (by omega); simp at this
    | cons a rest ih =>
      intro hcov hcur2 hcur hchk5
      have ha_ge2 : 2 ≤ a := le_trans hcur2 (hcov.2.1 a List.mem_cons_self).1
      rw [checkP5List_C1] at hchk5
      by_cases hal : a < lo1
      · rw [if_pos hal] at hchk5; exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hchk5
      · rw [if_neg hal] at hchk5
        by_cases hah : hi1 < a
        · exact False.elim (coversPrimesFrom_head_le hcov hp5 hcur (by omega))
        · rw [if_neg hah] at hchk5
          by_cases hlim : LIM ≤ m4 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) * (a + 10)
          · have hlt : p5 < a := by
              by_contra! hge
              have h5p := hpow_ge p5 e5 a (by omega) hge he5
              have h6p := hpow_ge p6 e6 (a + 2) (by omega) (by omega) he6
              have h7p := hpow_ge p7 e7 (a + 4) (by omega) (by omega) he7
              have h8p := hpow_ge p8 e8 (a + 6) (by omega) (by omega) he8
              have h9p := hpow_ge p9 e9 (a + 8) (by omega) (by omega) he9
              have h10p := hpow_ge p10 e10 (a + 10) (by omega) (by omega) he10
              have : m4 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) * (a + 10) ≤ n := by dsimp [n, m4]; gcongr
              omega
            exact False.elim (coversPrimesFrom_head_le hcov hp5 hcur hlt)
          · rw [if_neg hlim] at hchk5
            by_cases hrat : s4 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) * (a + 10) ≤
                2 * m4 * (a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7) * (a + 9)
            · have hlt : p5 < a := by
                by_contra! hge
                have ha2 : 2 ≤ a := by omega
                have r5 := powSum_ratio_le (e := e5) hp5 ha2 hge
                have r6 := powSum_ratio_le (e := e6) hp6 (by omega : 2 ≤ a + 2) (by omega)
                have r7 := powSum_ratio_le (e := e7) hp7 (by omega : 2 ≤ a + 4) (by omega)
                have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ a + 6) (by omega)
                have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ a + 8) (by omega)
                have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 10) (by omega)
                have hc : (powSum p5 e5 * (a - 1)) * (powSum p6 e6 * ((a + 2) - 1)) * (powSum p7 e7 * ((a + 4) - 1)) *
                    (powSum p8 e8 * ((a + 6) - 1)) * (powSum p9 e9 * ((a + 8) - 1)) * (powSum p10 e10 * ((a + 10) - 1)) ≤
                    (p5 ^ e5 * a) * (p6 ^ e6 * (a + 2)) * (p7 ^ e7 * (a + 4)) * (p8 ^ e8 * (a + 6)) *
                    (p9 ^ e9 * (a + 8)) * (p10 ^ e10 * (a + 10)) := by gcongr
                have hcontra : S * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7) * (a + 9)) ≤
                    (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7) * (a + 9)) := by
                  calc S * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7) * (a + 9))
                      = s4 * ((powSum p5 e5 * (a - 1)) * (powSum p6 e6 * ((a + 2) - 1)) * (powSum p7 e7 * ((a + 4) - 1)) *
                          (powSum p8 e8 * ((a + 6) - 1)) * (powSum p9 e9 * ((a + 8) - 1)) * (powSum p10 e10 * ((a + 10) - 1))) := by dsimp [S, s4]; ring
                    _ ≤ s4 * ((p5 ^ e5 * a) * (p6 ^ e6 * (a + 2)) * (p7 ^ e7 * (a + 4)) * (p8 ^ e8 * (a + 6)) *
                          (p9 ^ e9 * (a + 8)) * (p10 ^ e10 * (a + 10))) := Nat.mul_le_mul_left s4 hc
                    _ = (s4 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) * (a + 10)) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
                    _ ≤ (2 * m4 * (a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7) * (a + 9)) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
                    _ = (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7) * (a + 9)) := by dsimp [n, m4]; ring
                have hpos_a : 0 < a - 1 := by omega
                have := Nat.le_of_mul_le_mul_right hcontra (by positivity)
                omega
              exact False.elim (coversPrimesFrom_head_le hcov hp5 hcur hlt)
            · rw [if_neg hrat] at hchk5
              dsimp only at hchk5
              have hsplit : (if (s4 % a == 0) = true then true else
                  checkPowStep a ((a + 2) * (a + 4) * (a + 6) * (a + 8) * (a + 10)) m4 s4
                    (fun sp => spBad4 f3 f13 sp)
                    (fun m5 s5 => checkP6List_C1 E f3 f13 lo2 hi2 m5 s5 a rest)
                    8 a (a + 1)) = true ∧
                  checkP5List_C1 E f3 f13 lo1 hi1 lo2 hi2 m4 s4 rest = true := by
                by_cases hok : (if (s4 % a == 0) = true then true else
                  checkPowStep a ((a + 2) * (a + 4) * (a + 6) * (a + 8) * (a + 10)) m4 s4
                    (fun sp => spBad4 f3 f13 sp)
                    (fun m5 s5 => checkP6List_C1 E f3 f13 lo2 hi2 m5 s5 a rest)
                    8 a (a + 1)) = true
                · rw [if_pos hok] at hchk5; exact ⟨hok, hchk5⟩
                · rw [if_neg hok] at hchk5; simp at hchk5
              by_cases hpa : p5 = a
              · subst hpa
                have hok := hsplit.1
                have hmod_ne : (s4 % p5 == 0) = false :=
                  beq_false_of_ne (fun hm => ndvd_of ⟨powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S, s4]; ring⟩ hnd_p5 (Nat.dvd_of_mod_eq_zero hm))
                rw [hmod_ne] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
                refine ⟨rest, coversPrimesFrom_step hcov, checkPowStep_sound hp5.pos 8 1 (by rw [pow_one, show powSum p5 1 = p5 + 1 by simp [powSum]]; exact hok) e5 he5 ?_ hd5 ?_⟩
                · have h6p := hpow_ge p6 e6 (p5 + 2) (by omega) h56 he6
                  have h7p := hpow_ge p7 e7 (p5 + 4) (by omega) (by omega) he7
                  have h8p := hpow_ge p8 e8 (p5 + 6) (by omega) (by omega) he8
                  have h9p := hpow_ge p9 e9 (p5 + 8) (by omega) (by omega) he9
                  have h10p := hpow_ge p10 e10 (p5 + 10) (by omega) (by omega) he10
                  have : (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
                  calc m4 * p5 ^ e5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10))
                      ≤ m4 * p5 ^ e5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
                    _ = n := by dsimp [n, m4]; ring
                    _ < LIM := hn_lt
                · exact spBad4_false (fun hf => ndvd_of hdvd_f5 (hnd_3 hf))
                    (ndvd_of hdvd_f5 hnd_7) (fun hf => ndvd_of hdvd_f5 (hnd_13 hf))
                    (ndvd_of hdvd_f5 hnd_17)
              · have hgt : a < p5 := by by_contra! hle; exact coversPrimesFrom_head_le hcov hp5 hcur (by omega)
                exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hsplit.2
  rcases hstep5 with ⟨rest5, hcov5, hchk6⟩
  set m5 := m4 * p5 ^ e5
  set s5 := s4 * powSum p5 e5
  have hstep6 : ∃ rest6, CoversPrimesFrom (p6 + 1) rest6 ∧
      checkP7List_C1 E f3 f13 (m5 * p6 ^ e6) (s5 * powSum p6 e6) p5 p6 rest6 = true := by
    suffices hgen : ∀ curLo l, CoversPrimesFrom curLo l → 2 ≤ curLo → curLo ≤ p6 →
        checkP6List_C1 E f3 f13 lo2 hi2 m5 s5 p5 l = true →
        ∃ rest6, CoversPrimesFrom (p6 + 1) rest6 ∧
          checkP7List_C1 E f3 f13 (m5 * p6 ^ e6) (s5 * powSum p6 e6) p5 p6 rest6 = true from
      hgen (p5 + 1) rest5 hcov5 (by omega) (by omega) hchk6
    intro curLo l
    induction l generalizing curLo with
    | nil => intro hcov _ hcur _; exfalso; have := hcov.1 p6 hp6 hcur (by omega); simp at this
    | cons a rest ih =>
      intro hcov hcur2 hcur hchk'
      have ha_ge2 : 2 ≤ a := le_trans hcur2 (hcov.2.1 a List.mem_cons_self).1
      rw [checkP6List_C1] at hchk'
      by_cases hal : a < lo2
      · rw [if_pos hal] at hchk'; exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hchk'
      · rw [if_neg hal] at hchk'
        by_cases hah : hi2 < a
        · exact False.elim (coversPrimesFrom_head_le hcov hp6 hcur (by omega))
        · rw [if_neg hah] at hchk'
          by_cases hlim : LIM ≤ m5 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8)
          · have hlt : p6 < a := by
              by_contra! hge
              have h6p := hpow_ge p6 e6 a (by omega) hge he6
              have h7p := hpow_ge p7 e7 (a + 2) (by omega) (by omega) he7
              have h8p := hpow_ge p8 e8 (a + 4) (by omega) (by omega) he8
              have h9p := hpow_ge p9 e9 (a + 6) (by omega) (by omega) he9
              have h10p := hpow_ge p10 e10 (a + 8) (by omega) (by omega) he10
              have : m5 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) ≤ n := by dsimp [n, m5, m4]; gcongr
              omega
            exact False.elim (coversPrimesFrom_head_le hcov hp6 hcur hlt)
          · rw [if_neg hlim] at hchk'
            by_cases hrat : s5 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) ≤
                2 * m5 * (a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)
            · have hlt : p6 < a := by
                by_contra! hge
                have ha2 : 2 ≤ a := by omega
                have r6 := powSum_ratio_le (e := e6) hp6 ha2 hge
                have r7 := powSum_ratio_le (e := e7) hp7 (by omega : 2 ≤ a + 2) (by omega)
                have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ a + 4) (by omega)
                have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ a + 6) (by omega)
                have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 8) (by omega)
                have hc : (powSum p6 e6 * (a - 1)) * (powSum p7 e7 * ((a + 2) - 1)) *
                    (powSum p8 e8 * ((a + 4) - 1)) * (powSum p9 e9 * ((a + 6) - 1)) * (powSum p10 e10 * ((a + 8) - 1)) ≤
                    (p6 ^ e6 * a) * (p7 ^ e7 * (a + 2)) * (p8 ^ e8 * (a + 4)) * (p9 ^ e9 * (a + 6)) * (p10 ^ e10 * (a + 8)) := by gcongr
                have hcontra : S * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)) ≤
                    (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)) := by
                  calc S * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7))
                      = s5 * ((powSum p6 e6 * (a - 1)) * (powSum p7 e7 * ((a + 2) - 1)) *
                          (powSum p8 e8 * ((a + 4) - 1)) * (powSum p9 e9 * ((a + 6) - 1)) * (powSum p10 e10 * ((a + 8) - 1))) := by dsimp [S, s5, s4]; ring
                    _ ≤ s5 * ((p6 ^ e6 * a) * (p7 ^ e7 * (a + 2)) * (p8 ^ e8 * (a + 4)) * (p9 ^ e9 * (a + 6)) * (p10 ^ e10 * (a + 8))) := Nat.mul_le_mul_left s5 hc
                    _ = (s5 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8)) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
                    _ ≤ (2 * m5 * (a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
                    _ = (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)) := by dsimp [n, m5, m4]; ring
                have hpos_a : 0 < a - 1 := by omega
                have := Nat.le_of_mul_le_mul_right hcontra (by positivity)
                omega
              exact False.elim (coversPrimesFrom_head_le hcov hp6 hcur hlt)
            · rw [if_neg hrat] at hchk'
              dsimp only at hchk'
              have hsplit : (if (s5 % a == 0) = true then true else
                  checkPowStep a ((a + 2) * (a + 4) * (a + 6) * (a + 8)) m5 s5
                    (fun sp => spBad4 f3 f13 sp || sp % p5 == 0)
                    (fun m6 s6 => checkP7List_C1 E f3 f13 m6 s6 p5 a rest)
                    8 a (a + 1)) = true ∧
                  checkP6List_C1 E f3 f13 lo2 hi2 m5 s5 p5 rest = true := by
                by_cases hok : (if (s5 % a == 0) = true then true else
                  checkPowStep a ((a + 2) * (a + 4) * (a + 6) * (a + 8)) m5 s5
                    (fun sp => spBad4 f3 f13 sp || sp % p5 == 0)
                    (fun m6 s6 => checkP7List_C1 E f3 f13 m6 s6 p5 a rest)
                    8 a (a + 1)) = true
                · rw [if_pos hok] at hchk'; exact ⟨hok, hchk'⟩
                · rw [if_neg hok] at hchk'; simp at hchk'
              by_cases hpa : p6 = a
              · subst hpa
                have hok := hsplit.1
                have hmod_ne : (s5 % p6 == 0) = false :=
                  beq_false_of_ne (fun hm => ndvd_of ⟨powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S, s5, s4]; ring⟩ hnd_p6 (Nat.dvd_of_mod_eq_zero hm))
                rw [hmod_ne] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
                refine ⟨rest, coversPrimesFrom_step hcov, checkPowStep_sound hp6.pos 8 1 (by rw [pow_one, show powSum p6 1 = p6 + 1 by simp [powSum]]; exact hok) e6 he6 ?_ hd6 ?_⟩
                · have h7p := hpow_ge p7 e7 (p6 + 2) (by omega) h67 he7
                  have h8p := hpow_ge p8 e8 (p6 + 4) (by omega) (by omega) he8
                  have h9p := hpow_ge p9 e9 (p6 + 6) (by omega) (by omega) he9
                  have h10p := hpow_ge p10 e10 (p6 + 8) (by omega) (by omega) he10
                  have : (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
                  calc m5 * p6 ^ e6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8))
                      ≤ m5 * p6 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
                    _ = n := by dsimp [n, m5, m4]; ring
                    _ < LIM := hn_lt
                · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                  exact ⟨spBad4_false (fun hf => ndvd_of hdvd_f6 (hnd_3 hf))
                    (ndvd_of hdvd_f6 hnd_7) (fun hf => ndvd_of hdvd_f6 (hnd_13 hf))
                    (ndvd_of hdvd_f6 hnd_17),
                    fun hm => ndvd_of hdvd_f6 hnd_p5 (Nat.dvd_of_mod_eq_zero hm)⟩
              · have hgt : a < p6 := by by_contra! hle; exact coversPrimesFrom_head_le hcov hp6 hcur (by omega)
                exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hsplit.2
  rcases hstep6 with ⟨rest6, hcov6, hchk7⟩
  set m6 := m5 * p6 ^ e6
  set s6 := s5 * powSum p6 e6
  have hstep7 : ∃ rest7, CoversPrimesFrom (p7 + 1) rest7 ∧
      checkP8List_C1 E f3 f13 (m6 * p7 ^ e7) (s6 * powSum p7 e7) p5 p6 p7 rest7 = true := by
    suffices hgen : ∀ curLo l, CoversPrimesFrom curLo l → 2 ≤ curLo → curLo ≤ p7 →
        checkP7List_C1 E f3 f13 m6 s6 p5 p6 l = true →
        ∃ rest7, CoversPrimesFrom (p7 + 1) rest7 ∧
          checkP8List_C1 E f3 f13 (m6 * p7 ^ e7) (s6 * powSum p7 e7) p5 p6 p7 rest7 = true from
      hgen (p6 + 1) rest6 hcov6 (by omega) (by omega) hchk7
    intro curLo l
    induction l generalizing curLo with
    | nil => intro hcov _ hcur _; exfalso; have := hcov.1 p7 hp7 hcur (by omega); simp at this
    | cons a rest ih =>
      intro hcov hcur2 hcur hchk'
      have ha_ge2 : 2 ≤ a := le_trans hcur2 (hcov.2.1 a List.mem_cons_self).1
      rw [checkP7List_C1] at hchk'
      by_cases h91 : 91 < a
      · exact False.elim (coversPrimesFrom_head_le hcov hp7 hcur (by omega))
      · rw [if_neg h91] at hchk'
        by_cases hlim : LIM ≤ m6 * a * (a + 2) * (a + 4) * (a + 6)
        · have hlt : p7 < a := by
            by_contra! hge
            have h7p := hpow_ge p7 e7 a (by omega) hge he7
            have h8p := hpow_ge p8 e8 (a + 2) (by omega) (by omega) he8
            have h9p := hpow_ge p9 e9 (a + 4) (by omega) (by omega) he9
            have h10p := hpow_ge p10 e10 (a + 6) (by omega) (by omega) he10
            have : m6 * a * (a + 2) * (a + 4) * (a + 6) ≤ n := by dsimp [n, m6, m5, m4]; gcongr
            omega
          exact False.elim (coversPrimesFrom_head_le hcov hp7 hcur hlt)
        · rw [if_neg hlim] at hchk'
          by_cases hrat : s6 * a * (a + 2) * (a + 4) * (a + 6) ≤ 2 * m6 * (a - 1) * (a + 1) * (a + 3) * (a + 5)
          · have hlt : p7 < a := by
              by_contra! hge
              have ha2 : 2 ≤ a := by omega
              have r7 := powSum_ratio_le (e := e7) hp7 ha2 hge
              have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ a + 2) (by omega)
              have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ a + 4) (by omega)
              have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 6) (by omega)
              have hc : (powSum p7 e7 * (a - 1)) * (powSum p8 e8 * ((a + 2) - 1)) *
                  (powSum p9 e9 * ((a + 4) - 1)) * (powSum p10 e10 * ((a + 6) - 1)) ≤
                  (p7 ^ e7 * a) * (p8 ^ e8 * (a + 2)) * (p9 ^ e9 * (a + 4)) * (p10 ^ e10 * (a + 6)) := by gcongr
              have hcontra : S * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) ≤
                  (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) := by
                calc S * ((a - 1) * (a + 1) * (a + 3) * (a + 5))
                    = s6 * ((powSum p7 e7 * (a - 1)) * (powSum p8 e8 * ((a + 2) - 1)) *
                        (powSum p9 e9 * ((a + 4) - 1)) * (powSum p10 e10 * ((a + 6) - 1))) := by dsimp [S, s6, s5, s4]; ring
                  _ ≤ s6 * ((p7 ^ e7 * a) * (p8 ^ e8 * (a + 2)) * (p9 ^ e9 * (a + 4)) * (p10 ^ e10 * (a + 6))) := Nat.mul_le_mul_left s6 hc
                  _ = (s6 * a * (a + 2) * (a + 4) * (a + 6)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
                  _ ≤ (2 * m6 * (a - 1) * (a + 1) * (a + 3) * (a + 5)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
                  _ = (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) := by dsimp [n, m6, m5, m4]; ring
              have hpos_a : 0 < a - 1 := by omega
              have := Nat.le_of_mul_le_mul_right hcontra (by positivity)
              omega
            exact False.elim (coversPrimesFrom_head_le hcov hp7 hcur hlt)
          · rw [if_neg hrat] at hchk'
            dsimp only at hchk'
            have hsplit : (if (s6 % a == 0) = true then true else
                checkPowStep a ((a + 2) * (a + 4) * (a + 6)) m6 s6
                  (fun sp => spBad4 f3 f13 sp || sp % p5 == 0 || sp % p6 == 0)
                  (fun m7 s7 => checkP8List_C1 E f3 f13 m7 s7 p5 p6 a rest)
                  8 a (a + 1)) = true ∧
                checkP7List_C1 E f3 f13 m6 s6 p5 p6 rest = true := by
              by_cases hok : (if (s6 % a == 0) = true then true else
                checkPowStep a ((a + 2) * (a + 4) * (a + 6)) m6 s6
                  (fun sp => spBad4 f3 f13 sp || sp % p5 == 0 || sp % p6 == 0)
                  (fun m7 s7 => checkP8List_C1 E f3 f13 m7 s7 p5 p6 a rest)
                  8 a (a + 1)) = true
              · rw [if_pos hok] at hchk'; exact ⟨hok, hchk'⟩
              · rw [if_neg hok] at hchk'; simp at hchk'
            by_cases hpa : p7 = a
            · subst hpa
              have hok := hsplit.1
              have hmod_ne : (s6 % p7 == 0) = false :=
                beq_false_of_ne (fun hm => ndvd_of ⟨powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S, s6, s5, s4]; ring⟩ hnd_p7 (Nat.dvd_of_mod_eq_zero hm))
              rw [hmod_ne] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
              refine ⟨rest, coversPrimesFrom_step hcov, checkPowStep_sound hp7.pos 8 1 (by rw [pow_one, show powSum p7 1 = p7 + 1 by simp [powSum]]; exact hok) e7 he7 ?_ hd7 ?_⟩
              · have h8p := hpow_ge p8 e8 (p7 + 2) (by omega) h78 he8
                have h9p := hpow_ge p9 e9 (p7 + 4) (by omega) (by omega) he9
                have h10p := hpow_ge p10 e10 (p7 + 6) (by omega) (by omega) he10
                have : (p7 + 2) * (p7 + 4) * (p7 + 6) ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
                calc m6 * p7 ^ e7 * ((p7 + 2) * (p7 + 4) * (p7 + 6))
                    ≤ m6 * p7 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
                  _ = n := by dsimp [n, m6, m5, m4]; ring
                  _ < LIM := hn_lt
              · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                exact ⟨⟨spBad4_false (fun hf => ndvd_of hdvd_f7 (hnd_3 hf))
                  (ndvd_of hdvd_f7 hnd_7) (fun hf => ndvd_of hdvd_f7 (hnd_13 hf))
                  (ndvd_of hdvd_f7 hnd_17),
                  fun hm => ndvd_of hdvd_f7 hnd_p5 (Nat.dvd_of_mod_eq_zero hm)⟩,
                  fun hm => ndvd_of hdvd_f7 hnd_p6 (Nat.dvd_of_mod_eq_zero hm)⟩
            · have hgt : a < p7 := by by_contra! hle; exact coversPrimesFrom_head_le hcov hp7 hcur (by omega)
              exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hsplit.2
  rcases hstep7 with ⟨rest7, hcov7, hchk8⟩
  set m7 := m6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  have hm7_pos : 0 < m7 := by
    dsimp [m7, m6, m5, m4]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp5.pos _)) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)
  have hm7_le : m7 ≤ s7 := by
    dsimp [m7, m6, m5, m4, s7, s6, s5, s4]
    have h1 : 3 ≤ 4 := by decide
    have h2 := pow_le_powSum 7 e2
    have h3 := pow_le_powSum 13 e3
    have h4 := pow_le_powSum 17 e4
    have h5 := pow_le_powSum p5 e5
    have h6 := pow_le_powSum p6 e6
    have h7 := pow_le_powSum p7 e7
    gcongr
  exact checkP8List_C1_sound hE_pos hm7_pos hm7_le hp8 hp8_hi he8 hp9 h89 he9 hp10 h910 he10
    hd8 hd9 hMp10_def
    (ndvd_of ⟨powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S, s7, s6, s5, s4]; ring⟩ hnd_p8)
    (ndvd_of ⟨powSum p9 e9 * powSum p10 e10, by dsimp [S, s7, s6, s5, s4]; ring⟩ hnd_p9)
    (fun hf => ndvd_of hdvd_f8 (hnd_3 hf))
    (ndvd_of hdvd_f8 hnd_7)
    (fun hf => ndvd_of hdvd_f8 (hnd_13 hf))
    (ndvd_of hdvd_f8 hnd_17)
    (ndvd_of hdvd_f8 hnd_p5)
    (ndvd_of hdvd_f8 hnd_p6)
    (ndvd_of hdvd_f8 hnd_p7)
    (fun hf => ndvd_of hdvd_f9 (hnd_3 hf))
    (ndvd_of hdvd_f9 hnd_7)
    (fun hf => ndvd_of hdvd_f9 (hnd_13 hf))
    (ndvd_of hdvd_f9 hnd_17)
    (ndvd_of hdvd_f9 hnd_p5)
    (ndvd_of hdvd_f9 hnd_p6)
    (ndvd_of hdvd_f9 hnd_p7)
    (ndvd_of hdvd_f9 hnd_p8)
    hn_lt hsig (p7 + 1) rest7 hcov7 (by omega) (by omega) hchk8

private lemma checkP8List_C2_sound {E : ℕ} {f3 : Bool}
    {m7 s7 p6 p7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hE_pos : 0 < E) (hm7_pos : 0 < m7) (hm7_le : m7 ≤ s7)
    (hp8 : p8.Prime) (hp8_hi : p8 ≤ 497) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hd8 : s7 * powSum p8 e8 < 2 * (m7 * p8 ^ e8))
    (hd9 : (s7 * powSum p8 e8) * powSum p9 e9 < 2 * (m7 * p8 ^ e8 * p9 ^ e9))
    (hMp10_def : 2 ≤ e10 → ((s7 * powSum p8 e8) * powSum p9 e9) * (p10 + 1) < 2 * ((m7 * p8 ^ e8 * p9 ^ e9) * p10))
    (hnd_s7 : ¬ p8 ∣ s7) (hnd_s8 : ¬ p9 ∣ s7 * powSum p8 e8)
    (h3_8 : f3 = true → ¬ 3 ∣ powSum p8 e8) (h7_8 : ¬ 7 ∣ powSum p8 e8)
    (h13_8 : ¬ 13 ∣ powSum p8 e8) (h17_8 : ¬ 17 ∣ powSum p8 e8) (h23_8 : ¬ 23 ∣ powSum p8 e8)
    (h6_8 : ¬ p6 ∣ powSum p8 e8) (h7p_8 : ¬ p7 ∣ powSum p8 e8)
    (h3_9 : f3 = true → ¬ 3 ∣ powSum p9 e9) (h7_9 : ¬ 7 ∣ powSum p9 e9)
    (h13_9 : ¬ 13 ∣ powSum p9 e9) (h17_9 : ¬ 17 ∣ powSum p9 e9) (h23_9 : ¬ 23 ∣ powSum p9 e9)
    (h6_9 : ¬ p6 ∣ powSum p9 e9) (h7p_9 : ¬ p7 ∣ powSum p9 e9) (h8_9 : ¬ p8 ∣ powSum p9 e9)
    (hn_lt : m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hsig : ((s7 * powSum p8 e8) * powSum p9 e9) * powSum p10 e10 = 2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + E) :
    ∀ curLo l, CoversPrimesFrom curLo l → 2 ≤ curLo → curLo ≤ p8 →
      checkP8List_C2 E f3 m7 s7 p6 p7 l = true → False := by
  have hab : 2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < (s7 * powSum p8 e8 * powSum p9 e9) * powSum p10 e10 := by omega
  have hpow_ge : ∀ (p e q : ℕ), 1 ≤ q → q ≤ p → 1 ≤ e → q ≤ p ^ e := fun p e q hq hqp he =>
    le_trans hqp (by calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he)
  intro curLo l
  induction l generalizing curLo with
  | nil =>
    intro hcov _ hcur _
    have := hcov.1 p8 hp8 hcur (by omega)
    simp at this
  | cons a rest ih =>
    intro hcov hcur2 hcur hchk
    have ha_ge2 : 2 ≤ a := le_trans hcur2 (hcov.2.1 a List.mem_cons_self).1
    rw [checkP8List_C2] at hchk
    by_cases h497 : 497 < a
    · exact coversPrimesFrom_head_le hcov hp8 hcur (by omega)
    · rw [if_neg h497] at hchk
      by_cases hlim : LIM ≤ m7 * a * (a + 2) * (a + 4)
      · have hlt : p8 < a := by
          by_contra! hge
          have h1 := hpow_ge p8 e8 a (by omega : 1 ≤ a) hge he8
          have h2 := hpow_ge p9 e9 (a + 2) (by omega) (by omega) he9
          have h3 := hpow_ge p10 e10 (a + 4) (by omega) (by omega) he10
          have : m7 * a * (a + 2) * (a + 4) ≤ m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          omega
        exact coversPrimesFrom_head_le hcov hp8 hcur hlt
      · rw [if_neg hlim] at hchk
        by_cases hrat : s7 * a * (a + 2) * (a + 4) ≤ 2 * m7 * (a - 1) * (a + 1) * (a + 3)
        · have hlt : p8 < a := by
            by_contra! hge
            have ha2 : 2 ≤ a := ha_ge2
            have r8 := powSum_ratio_le (e := e8) hp8 ha2 hge
            have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ a + 2) (by omega)
            have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 4) (by omega)
            have hc := Nat.mul_le_mul (Nat.mul_le_mul r8 r9) r10
            have hcontra : (s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) * ((a - 1) * (a + 1) * (a + 3)) ≤
                (2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) * ((a - 1) * (a + 1) * (a + 3)) := by
              calc _ = s7 * (((powSum p8 e8 * (a - 1)) * (powSum p9 e9 * ((a + 2) - 1))) * (powSum p10 e10 * ((a + 4) - 1))) := by simp; ring
                _ ≤ s7 * (((p8 ^ e8 * a) * (p9 ^ e9 * (a + 2))) * (p10 ^ e10 * (a + 4))) := Nat.mul_le_mul_left s7 hc
                _ = (s7 * a * (a + 2) * (a + 4)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
                _ ≤ (2 * m7 * (a - 1) * (a + 1) * (a + 3)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
                _ = _ := by ring
            have := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
            omega
          exact coversPrimesFrom_head_le hcov hp8 hcur hlt
        · rw [if_neg hrat] at hchk
          dsimp only at hchk
          have hsplit : (if (s7 % a == 0) = true then true else
              checkPowStep a ((a + 2) * (a + 4)) m7 s7
                (fun sp => spBad5 f3 sp || sp % p6 == 0 || sp % p7 == 0)
                (fun m8 s8 =>
                  let D := 2 * m8 - s8
                  let lo := max (a + 2) (s8 / D + 1)
                  let hi := 2 * s8 / D + 2
                  if hi < lo || LIM ≤ m8 * lo * (lo + 2) then true
                  else checkP9List_C2 E f3 m8 s8 p6 p7 a lo hi rest)
                8 a (a + 1)) = true ∧
              checkP8List_C2 E f3 m7 s7 p6 p7 rest = true := by
            by_cases hok : (if (s7 % a == 0) = true then true else
              checkPowStep a ((a + 2) * (a + 4)) m7 s7
                (fun sp => spBad5 f3 sp || sp % p6 == 0 || sp % p7 == 0)
                (fun m8 s8 =>
                  let D := 2 * m8 - s8
                  let lo := max (a + 2) (s8 / D + 1)
                  let hi := 2 * s8 / D + 2
                  if hi < lo || LIM ≤ m8 * lo * (lo + 2) then true
                  else checkP9List_C2 E f3 m8 s8 p6 p7 a lo hi rest)
                8 a (a + 1)) = true
            · rw [if_pos hok] at hchk; exact ⟨hok, hchk⟩
            · rw [if_neg hok] at hchk; simp at hchk
          by_cases hpa : p8 = a
          · subst hpa
            have hok := hsplit.1
            have hmod_ne : (s7 % p8 == 0) = false :=
              beq_false_of_ne (fun hm => hnd_s7 (Nat.dvd_of_mod_eq_zero hm))
            rw [hmod_ne] at hok
            simp only [Bool.false_eq_true, ↓reduceIte] at hok
            have hstep : (let m8 := m7 * p8 ^ e8; let s8 := s7 * powSum p8 e8
              let D := 2 * m8 - s8
              let lo := max (p8 + 2) (s8 / D + 1)
              let hi := 2 * s8 / D + 2
              if hi < lo || LIM ≤ m8 * lo * (lo + 2) then true
              else checkP9List_C2 E f3 m8 s8 p6 p7 p8 lo hi rest) = true :=
              checkPowStep_sound hp8.pos 8 1 (by rw [pow_one, show powSum p8 1 = p8 + 1 by simp [powSum]]; exact hok) e8 he8
                (by have h9p := hpow_ge p9 e9 (p8 + 2) (by omega) h89 he9
                    have h10p := hpow_ge p10 e10 (p8 + 4) (by omega) (by omega) he10
                    have : (p8 + 2) * (p8 + 4) ≤ p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul h9p h10p
                    calc m7 * p8 ^ e8 * ((p8 + 2) * (p8 + 4))
                        ≤ m7 * p8 ^ e8 * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
                      _ = m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
                      _ < LIM := hn_lt)
                hd8
                (by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                    exact ⟨⟨spBad5_false h3_8 h7_8 h13_8 h17_8 h23_8, fun hm => h6_8 (Nat.dvd_of_mod_eq_zero hm)⟩,
                      fun hm => h7p_8 (Nat.dvd_of_mod_eq_zero hm)⟩)
            dsimp only at hstep
            set m8 := m7 * p8 ^ e8
            set s8 := s7 * powSum p8 e8
            have hm8_le_s8 : m8 ≤ s8 := Nat.mul_le_mul hm7_le (pow_le_powSum p8 e8)
            have ⟨hlo_le, hhi_le⟩ := p9_bounds_at_m8 hm8_le_s8 hd8 hp9 h89 he9 hp10 h910 he10 hd9 hab
            set D := 2 * m8 - s8
            set lo := max (p8 + 2) (s8 / D + 1)
            set hi := 2 * s8 / D + 2
            have hnot_skip : (decide (hi < lo) || decide (LIM ≤ m8 * lo * (lo + 2))) = false := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
              refine ⟨by omega, ?_⟩
              have h1 := hpow_ge p9 e9 lo (by omega) hlo_le he9
              have h2 := hpow_ge p10 e10 (lo + 2) (by omega) (by omega) he10
              have : m8 * lo * (lo + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by gcongr
              omega
            rw [hnot_skip] at hstep
            simp only [Bool.false_eq_true, ↓reduceIte] at hstep
            exact checkP9List_C2_sound hE_pos (Nat.mul_pos hm7_pos (pow_pos hp8.pos e8))
              hp9 hlo_le hhi_le he9 hp10 h910 he10 hd9 hMp10_def hnd_s8
              h3_9 h7_9 h13_9 h17_9 h23_9 h6_9 h7p_9 h8_9 hn_lt hsig
              (p8 + 1) rest (coversPrimesFrom_step hcov) (by omega) hstep
          · have hgt : a < p8 := by
              by_contra! hle
              exact coversPrimesFrom_head_le hcov hp8 hcur (by omega)
            exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hsplit.2

set_option maxHeartbeats 800000 in
private lemma checkAll_C2_sound {E : ℕ} {f3 : Bool}
    {lo1 hi1 lo2 hi2 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hE_pos : 0 < E)
    (he2 : 1 ≤ e2) (he3 : 2 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_lo : lo1 ≤ p6) (hp6_hi : p6 ≤ hi1) (he6 : 1 ≤ e6) (hp6_31 : 31 ≤ p6)
    (hp7 : p7.Prime) (hp7_lo : lo2 ≤ p7) (hp7_hi : p7 ≤ hi2) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_hi : p8 ≤ 497) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (h37 : 37 ≤ p7) (h41 : 41 ≤ p8) (h43 : 43 ≤ p9) (h47 : 47 ≤ p10)
    (hn_lt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hsig : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
        2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + E)
    (hdef : ∀ d ∈ (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient)
    (hnd_3 : f3 = true → ¬ 3 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_7 : ¬ 7 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_13 : ¬ 13 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_17 : ¬ 17 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_23 : ¬ 23 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_p6 : ¬ p6 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_p7 : ¬ p7 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_p8 : ¬ p8 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hnd_p9 : ¬ p9 ∣ (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10))
    (hchk : checkAll_C2 E f3 lo1 hi1 lo2 hi2 = true) : False := by
  set n := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  set S := 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10
  have hab : 2 * n < S := by omega
  have hpow_ge : ∀ (p e q : ℕ), 1 ≤ q → q ≤ p → 1 ≤ e → q ≤ p ^ e := fun p e q hq hqp he =>
    le_trans hqp (by calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he)
  have hdef_pref : ∀ {d r : ℕ}, n = d * r → 0 < d → 1 < r → sigma 1 d < 2 * d := by
    intro d r heq hd hr
    have hlt : d < n := by rw [heq]; exact lt_mul_of_one_lt_right hd hr
    exact deficient_sigma (by omega) (hdef d (Nat.mem_properDivisors.mpr ⟨⟨r, heq⟩, hlt⟩))
  have cop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ i j, (a ^ i).Coprime (b ^ j) := by
    intro a b ha hb hab' i j
    exact ((ha.coprime_iff_not_dvd.mpr (fun h => by
      rcases (hb.eq_one_or_self_of_dvd a h) with rfl | rfl
      · exact ha.ne_one rfl
      · omega)).pow_left i).pow_right j
  have hs2 : sigma 1 (3 * 7 ^ e2) = 4 * powSum 7 e2 := by
    have h : 3 * 7 ^ e2 = 3 ^ 1 * 7 ^ e2 := by simp
    rw [h, isMultiplicative_sigma.map_mul_of_coprime (cop (by decide) (by decide) (by decide) 1 e2),
        sigma_one_apply_prime_pow (by decide) 1, sigma_one_apply_prime_pow (by decide) e2]; rfl
  have hs3 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3) = 4 * powSum 7 e2 * powSum 13 e3 := by
    have c : (3 * 7 ^ e2).Coprime (13 ^ e3) :=
      ((by decide : Nat.Coprime 3 13).pow_right e3).mul_left (cop (by decide) (by decide) (by decide) e2 e3)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs2, sigma_one_apply_prime_pow (by decide)]
  have hs4 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4) = 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3).Coprime (17 ^ e4) :=
      (((by decide : Nat.Coprime 3 17).pow_right e4).mul_left (cop (by decide) (by decide) (by decide) e2 e4)).mul_left
        (cop (by decide) (by decide) (by decide) e3 e4)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs3, sigma_one_apply_prime_pow (by decide)]
  have hs5 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4).Coprime (23 ^ e5) :=
      ((((by decide : Nat.Coprime 3 23).pow_right e5).mul_left (cop (by decide) (by decide) (by decide) e2 e5)).mul_left
        (cop (by decide) (by decide) (by decide) e3 e5)).mul_left (cop (by decide) (by decide) (by decide) e4 e5)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs4, sigma_one_apply_prime_pow (by decide)]
  have hs6 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5).Coprime (p6 ^ e6) :=
      (((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp6.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right e6).mul_left
        (cop (by decide) hp6 (by omega) e2 e6)).mul_left (cop (by decide) hp6 (by omega) e3 e6) |>.mul_left
        (cop (by decide) hp6 (by omega) e4 e6)).mul_left (cop (by decide) hp6 (by omega) e5 e6)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs5, sigma_one_apply_prime_pow hp6]
  have hs7 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6).Coprime (p7 ^ e7) :=
      ((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp7.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right e7).mul_left
        (cop (by decide) hp7 (by omega) e2 e7)).mul_left (cop (by decide) hp7 (by omega) e3 e7) |>.mul_left
        (cop (by decide) hp7 (by omega) e4 e7)).mul_left (cop (by decide) hp7 (by omega) e5 e7)).mul_left (cop hp6 hp7 (by omega) e6 e7)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs6, sigma_one_apply_prime_pow hp7]
  have hs8 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
      (((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp8.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right e8).mul_left
        (cop (by decide) hp8 (by omega) e2 e8)).mul_left (cop (by decide) hp8 (by omega) e3 e8) |>.mul_left
        (cop (by decide) hp8 (by omega) e4 e8)).mul_left (cop (by decide) hp8 (by omega) e5 e8)).mul_left
        (cop hp6 hp8 (by omega) e6 e8)).mul_left (cop hp7 hp8 (by omega) e7 e8)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs7, sigma_one_apply_prime_pow hp8]
  have hs9 : sigma 1 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) =
      4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime (p9 ^ e9) :=
      ((((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp9.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right e9).mul_left
        (cop (by decide) hp9 (by omega) e2 e9)).mul_left (cop (by decide) hp9 (by omega) e3 e9) |>.mul_left
        (cop (by decide) hp9 (by omega) e4 e9)).mul_left (cop (by decide) hp9 (by omega) e5 e9)).mul_left
        (cop hp6 hp9 (by omega) e6 e9)).mul_left (cop hp7 hp9 (by omega) e7 e9)).mul_left (cop hp8 hp9 (by omega) e8 e9)
    rw [isMultiplicative_sigma.map_mul_of_coprime c, hs8, sigma_one_apply_prime_pow hp9]
  have ndvd_of : ∀ {q x : ℕ}, x ∣ S → ¬ q ∣ S → ¬ q ∣ x := fun hx h hqx => h (dvd_trans hqx hx)
  have hd2 : 4 * powSum 7 e2 < 2 * (3 * 7 ^ e2) := by
    rw [← hs2]
    exact hdef_pref (r := 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (by positivity)
      (by have h1 : 13 ≤ 13 ^ e3 := hpow_ge 13 e3 13 (by decide) (le_refl _) (by omega)
          have h2 : 0 < 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
              (pow_pos (by decide) _)) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _))
              (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : 13 ^ e3 ≤ 13 ^ e3 * (17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : 13 ^ e3 * (17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd3 : 4 * powSum 7 e2 * powSum 13 e3 < 2 * (3 * 7 ^ e2 * 13 ^ e3) := by
    rw [← hs3]
    exact hdef_pref (r := 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (by positivity)
      (by have h1 : 17 ≤ 17 ^ e4 := hpow_ge 17 e4 17 (by decide) (le_refl _) he4
          have h2 : 0 < 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
              (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _))
              (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : 17 ^ e4 ≤ 17 ^ e4 * (23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : 17 ^ e4 * (23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd4 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 < 2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4) := by
    rw [← hs4]
    exact hdef_pref (r := 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (by positivity)
      (by have h1 : 23 ≤ 23 ^ e5 := hpow_ge 23 e5 23 (by decide) (le_refl _) he5
          have h2 : 0 < p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp6.pos _)
              (pow_pos hp7.pos _)) (pow_pos hp8.pos _)) (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : 23 ^ e5 ≤ 23 ^ e5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : 23 ^ e5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd5 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5) := by
    rw [← hs5]
    exact hdef_pref (r := p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (by positivity)
      (by have h1 : 31 ≤ p6 ^ e6 := hpow_ge p6 e6 31 (by decide) hp6_31 he6
          have h2 : 0 < p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp7.pos _) (pow_pos hp8.pos _))
              (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : p6 ^ e6 ≤ p6 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : p6 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd6 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6) := by
    rw [← hs6]
    exact hdef_pref (r := p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (Nat.mul_pos (by positivity) (pow_pos hp6.pos _))
      (by have h1 : 37 ≤ p7 ^ e7 := hpow_ge p7 e7 37 (by decide) h37 he7
          have h2 : 0 < p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_pos (Nat.mul_pos (pow_pos hp8.pos _) (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
          have h3 : p7 ^ e7 ≤ p7 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.le_mul_of_pos_right _ h2
          have h4 : p7 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
              p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd7 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
    rw [← hs7]
    exact hdef_pref (r := p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp6.pos _)) (pow_pos hp7.pos _))
      (by have h1 : 41 ≤ p8 ^ e8 := hpow_ge p8 e8 41 (by decide) h41 he8
          have h2 : 0 < p9 ^ e9 * p10 ^ e10 := Nat.mul_pos (pow_pos hp9.pos _) (pow_pos hp10.pos _)
          have h3 : p8 ^ e8 ≤ p8 ^ e8 * (p9 ^ e9 * p10 ^ e10) := Nat.le_mul_of_pos_right _ h2
          have h4 : p8 ^ e8 * (p9 ^ e9 * p10 ^ e10) = p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
          omega)
  have hd8 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
    rw [← hs8]
    exact hdef_pref (r := p9 ^ e9 * p10 ^ e10)
      (by dsimp [n]; ring) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _))
      (by have h1 : 43 ≤ p9 ^ e9 := hpow_ge p9 e9 43 (by decide) h43 he9
          have h2 : 0 < p10 ^ e10 := pow_pos hp10.pos _
          have h3 : p9 ^ e9 ≤ p9 ^ e9 * p10 ^ e10 := Nat.le_mul_of_pos_right _ h2
          omega)
  have hd9 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
    rw [← hs9]
    exact hdef_pref (r := p10 ^ e10)
      rfl (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _)) (pow_pos hp9.pos _))
      (by have : 47 ≤ p10 ^ e10 := hpow_ge p10 e10 47 (by decide) h47 he10; omega)
  have hMp10_def : 2 ≤ e10 →
      (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * (p10 + 1) <
      2 * ((3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * p10) := by
    intro he10_2
    have hsig_Mp10 : sigma 1 ((3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * p10) =
        (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * (p10 + 1) := by
      have c : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Coprime p10 := by
        have c0 : Nat.Coprime 3 (p10 ^ 1) :=
          ((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp10.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).pow_right 1
        have c1 := (((((((c0.mul_left (cop (a := 7) (by decide) hp10 (by omega) e2 1)).mul_left
          (cop (a := 13) (by decide) hp10 (by omega) e3 1)).mul_left
          (cop (a := 17) (by decide) hp10 (by omega) e4 1)).mul_left
          (cop (a := 23) (by decide) hp10 (by omega) e5 1)).mul_left
          (cop hp6 hp10 (by omega) e6 1)).mul_left
          (cop hp7 hp10 (by omega) e7 1)).mul_left
          (cop hp8 hp10 (by omega) e8 1)).mul_left (cop hp9 hp10 (by omega) e9 1)
        simpa using c1
      rw [isMultiplicative_sigma.map_mul_of_coprime c, hs9,
          show p10 = p10 ^ 1 from (pow_one p10).symm, sigma_one_apply_prime_pow hp10 1]
      simp [powSum]
    rw [← hsig_Mp10]
    exact hdef_pref (r := p10 ^ (e10 - 1))
      (by dsimp [n]; have h10 : p10 ^ e10 = p10 * p10 ^ (e10 - 1) := by conv_lhs => rw [show e10 = (e10 - 1) + 1 by omega, pow_succ']
          rw [h10]; ring)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)) (pow_pos hp8.pos _)) (pow_pos hp9.pos _)) hp10.pos)
      (by have : 47 ≤ p10 ^ (e10 - 1) := hpow_ge p10 (e10 - 1) 47 (by decide) h47 (by omega); omega)
  have hdvd_f2 : powSum 7 e2 ∣ S := ⟨4 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f3 : powSum 13 e3 ∣ S := ⟨4 * powSum 7 e2 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f4 : powSum 17 e4 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f5 : powSum 23 e5 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f6 : powSum p6 e6 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f7 : powSum p7 e7 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f8 : powSum p8 e8 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p9 e9 * powSum p10 e10, by dsimp [S]; ring⟩
  have hdvd_f9 : powSum p9 e9 ∣ S := ⟨4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p10 e10, by dsimp [S]; ring⟩
  unfold checkAll_C2 at hchk
  have h13_ge : 169 ≤ 13 ^ e3 := by calc 169 = 13 ^ 2 := by decide
    _ ≤ 13 ^ e3 := Nat.pow_le_pow_right (by decide) he3
  have h17_ge := hpow_ge 17 e4 17 (by decide) (le_refl _) he4
  have h23_ge := hpow_ge 23 e5 23 (by decide) (le_refl _) he5
  have h31_ge := hpow_ge p6 e6 31 (by decide) hp6_31 he6
  have h37_ge := hpow_ge p7 e7 37 (by decide) h37 he7
  have h41_ge := hpow_ge p8 e8 41 (by decide) h41 he8
  have h43_ge := hpow_ge p9 e9 43 (by decide) h43 he9
  have h47_ge := hpow_ge p10 e10 47 (by decide) h47 he10
  have hstep2 := checkPowStep_sound (by decide : 0 < 7) 14 1 (by rw [pow_one, show powSum 7 1 = 8 by decide]; exact hchk) e2 he2
    (by have : 169 * 17 * 23 * 31 * 37 * 41 * 43 * 47 ≤
          13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 3 * 7 ^ e2 * (169 * 17 * 23 * 31 * 37 * 41 * 43 * 47)
            ≤ 3 * 7 ^ e2 * (13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
          _ = n := by dsimp [n]; ring
          _ < LIM := hn_lt)
    hd2
    (spBad5_false (fun hf => ndvd_of hdvd_f2 (hnd_3 hf))
      (ndvd_of hdvd_f2 hnd_7) (ndvd_of hdvd_f2 hnd_13)
      (ndvd_of hdvd_f2 hnd_17) (ndvd_of hdvd_f2 hnd_23))
  have hstep3 := checkPowStep_sound (by decide : 0 < 13) 10 2
    (by rw [show (13 : ℕ) ^ 2 = 169 by decide, show powSum 13 2 = 183 by decide]; exact hstep2) e3 he3
    (by have : 17 * 23 * 31 * 37 * 41 * 43 * 47 ≤
          17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 3 * 7 ^ e2 * 13 ^ e3 * (17 * 23 * 31 * 37 * 41 * 43 * 47)
            ≤ 3 * 7 ^ e2 * 13 ^ e3 * (17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
          _ = n := by dsimp [n]; ring
          _ < LIM := hn_lt)
    hd3
    (spBad5_false (fun hf => ndvd_of hdvd_f3 (hnd_3 hf))
      (ndvd_of hdvd_f3 hnd_7) (ndvd_of hdvd_f3 hnd_13)
      (ndvd_of hdvd_f3 hnd_17) (ndvd_of hdvd_f3 hnd_23))
  have hstep4 := checkPowStep_sound (by decide : 0 < 17) 10 1 (by rw [pow_one, show powSum 17 1 = 18 by decide]; exact hstep3) e4 he4
    (by have : 23 * 31 * 37 * 41 * 43 * 47 ≤
          23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * (23 * 31 * 37 * 41 * 43 * 47)
            ≤ 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * (23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
          _ = n := by dsimp [n]; ring
          _ < LIM := hn_lt)
    hd4
    (spBad5_false (fun hf => ndvd_of hdvd_f4 (hnd_3 hf))
      (ndvd_of hdvd_f4 hnd_7) (ndvd_of hdvd_f4 hnd_13)
      (ndvd_of hdvd_f4 hnd_17) (ndvd_of hdvd_f4 hnd_23))
  have hstep5 : checkP6List_C2 E f3 lo1 hi1 lo2 hi2 (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5)
      (4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5) primesAll = true :=
    checkPowStep_sound (by decide : 0 < 23) 9 1 (by rw [pow_one, show powSum 23 1 = 24 by decide]; exact hstep4) e5 he5
      (by have : 31 * 37 * 41 * 43 * 47 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * (31 * 37 * 41 * 43 * 47)
              ≤ 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = n := by dsimp [n]; ring
            _ < LIM := hn_lt)
      hd5
      (spBad5_false (fun hf => ndvd_of hdvd_f5 (hnd_3 hf))
        (ndvd_of hdvd_f5 hnd_7) (ndvd_of hdvd_f5 hnd_13)
        (ndvd_of hdvd_f5 hnd_17) (ndvd_of hdvd_f5 hnd_23))
  set m5 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5
  set s5 := 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5
  have hstep6 : ∃ rest6, CoversPrimesFrom (p6 + 1) rest6 ∧
      checkP7List_C2 E f3 lo2 hi2 (m5 * p6 ^ e6) (s5 * powSum p6 e6) p6 rest6 = true := by
    suffices hgen : ∀ curLo l, CoversPrimesFrom curLo l → 2 ≤ curLo → curLo ≤ p6 →
        checkP6List_C2 E f3 lo1 hi1 lo2 hi2 m5 s5 l = true →
        ∃ rest6, CoversPrimesFrom (p6 + 1) rest6 ∧
          checkP7List_C2 E f3 lo2 hi2 (m5 * p6 ^ e6) (s5 * powSum p6 e6) p6 rest6 = true from
      hgen 29 primesAll primesAll_covers (by decide) (by omega) hstep5
    intro curLo l
    induction l generalizing curLo with
    | nil => intro hcov _ hcur _; exfalso; have := hcov.1 p6 hp6 hcur (by omega); simp at this
    | cons a rest ih =>
      intro hcov hcur2 hcur hchk'
      have ha_ge2 : 2 ≤ a := le_trans hcur2 (hcov.2.1 a List.mem_cons_self).1
      rw [checkP6List_C2] at hchk'
      by_cases hal : a < lo1
      · rw [if_pos hal] at hchk'; exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hchk'
      · rw [if_neg hal] at hchk'
        by_cases hah : hi1 < a
        · exact False.elim (coversPrimesFrom_head_le hcov hp6 hcur (by omega))
        · rw [if_neg hah] at hchk'
          by_cases hlim : LIM ≤ m5 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8)
          · have hlt : p6 < a := by
              by_contra! hge
              have h6p := hpow_ge p6 e6 a (by omega) hge he6
              have h7p := hpow_ge p7 e7 (a + 2) (by omega) (by omega) he7
              have h8p := hpow_ge p8 e8 (a + 4) (by omega) (by omega) he8
              have h9p := hpow_ge p9 e9 (a + 6) (by omega) (by omega) he9
              have h10p := hpow_ge p10 e10 (a + 8) (by omega) (by omega) he10
              have : m5 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) ≤ n := by dsimp [n, m5]; gcongr
              omega
            exact False.elim (coversPrimesFrom_head_le hcov hp6 hcur hlt)
          · rw [if_neg hlim] at hchk'
            by_cases hrat : s5 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) ≤
                2 * m5 * (a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)
            · have hlt : p6 < a := by
                by_contra! hge
                have ha2 : 2 ≤ a := by omega
                have r6 := powSum_ratio_le (e := e6) hp6 ha2 hge
                have r7 := powSum_ratio_le (e := e7) hp7 (by omega : 2 ≤ a + 2) (by omega)
                have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ a + 4) (by omega)
                have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ a + 6) (by omega)
                have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 8) (by omega)
                have hc : (powSum p6 e6 * (a - 1)) * (powSum p7 e7 * ((a + 2) - 1)) *
                    (powSum p8 e8 * ((a + 4) - 1)) * (powSum p9 e9 * ((a + 6) - 1)) * (powSum p10 e10 * ((a + 8) - 1)) ≤
                    (p6 ^ e6 * a) * (p7 ^ e7 * (a + 2)) * (p8 ^ e8 * (a + 4)) * (p9 ^ e9 * (a + 6)) * (p10 ^ e10 * (a + 8)) := by gcongr
                have hcontra : S * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)) ≤
                    (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)) := by
                  calc S * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7))
                      = s5 * ((powSum p6 e6 * (a - 1)) * (powSum p7 e7 * ((a + 2) - 1)) *
                          (powSum p8 e8 * ((a + 4) - 1)) * (powSum p9 e9 * ((a + 6) - 1)) * (powSum p10 e10 * ((a + 8) - 1))) := by dsimp [S, s5]; ring
                    _ ≤ s5 * ((p6 ^ e6 * a) * (p7 ^ e7 * (a + 2)) * (p8 ^ e8 * (a + 4)) * (p9 ^ e9 * (a + 6)) * (p10 ^ e10 * (a + 8))) := Nat.mul_le_mul_left s5 hc
                    _ = (s5 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8)) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
                    _ ≤ (2 * m5 * (a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
                    _ = (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5) * (a + 7)) := by dsimp [n, m5]; ring
                have hpos_a : 0 < a - 1 := by omega
                have := Nat.le_of_mul_le_mul_right hcontra (by positivity)
                omega
              exact False.elim (coversPrimesFrom_head_le hcov hp6 hcur hlt)
            · rw [if_neg hrat] at hchk'
              dsimp only at hchk'
              have hsplit : (if (s5 % a == 0) = true then true else
                  checkPowStep a ((a + 2) * (a + 4) * (a + 6) * (a + 8)) m5 s5
                    (fun sp => spBad5 f3 sp)
                    (fun m6 s6 => checkP7List_C2 E f3 lo2 hi2 m6 s6 a rest)
                    8 a (a + 1)) = true ∧
                  checkP6List_C2 E f3 lo1 hi1 lo2 hi2 m5 s5 rest = true := by
                by_cases hok : (if (s5 % a == 0) = true then true else
                  checkPowStep a ((a + 2) * (a + 4) * (a + 6) * (a + 8)) m5 s5
                    (fun sp => spBad5 f3 sp)
                    (fun m6 s6 => checkP7List_C2 E f3 lo2 hi2 m6 s6 a rest)
                    8 a (a + 1)) = true
                · rw [if_pos hok] at hchk'; exact ⟨hok, hchk'⟩
                · rw [if_neg hok] at hchk'; simp at hchk'
              by_cases hpa : p6 = a
              · subst hpa
                have hok := hsplit.1
                have hmod_ne : (s5 % p6 == 0) = false :=
                  beq_false_of_ne (fun hm => ndvd_of ⟨powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S, s5]; ring⟩ hnd_p6 (Nat.dvd_of_mod_eq_zero hm))
                rw [hmod_ne] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
                refine ⟨rest, coversPrimesFrom_step hcov, checkPowStep_sound hp6.pos 8 1 (by rw [pow_one, show powSum p6 1 = p6 + 1 by simp [powSum]]; exact hok) e6 he6 ?_ hd6 ?_⟩
                · have h7p := hpow_ge p7 e7 (p6 + 2) (by omega) h67 he7
                  have h8p := hpow_ge p8 e8 (p6 + 4) (by omega) (by omega) he8
                  have h9p := hpow_ge p9 e9 (p6 + 6) (by omega) (by omega) he9
                  have h10p := hpow_ge p10 e10 (p6 + 8) (by omega) (by omega) he10
                  have : (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
                  calc m5 * p6 ^ e6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8))
                      ≤ m5 * p6 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
                    _ = n := by dsimp [n, m5]; ring
                    _ < LIM := hn_lt
                · exact spBad5_false (fun hf => ndvd_of hdvd_f6 (hnd_3 hf))
                    (ndvd_of hdvd_f6 hnd_7) (ndvd_of hdvd_f6 hnd_13)
                    (ndvd_of hdvd_f6 hnd_17) (ndvd_of hdvd_f6 hnd_23)
              · have hgt : a < p6 := by by_contra! hle; exact coversPrimesFrom_head_le hcov hp6 hcur (by omega)
                exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hsplit.2
  rcases hstep6 with ⟨rest6, hcov6, hchk7⟩
  set m6 := m5 * p6 ^ e6
  set s6 := s5 * powSum p6 e6
  have hstep7 : ∃ rest7, CoversPrimesFrom (p7 + 1) rest7 ∧
      checkP8List_C2 E f3 (m6 * p7 ^ e7) (s6 * powSum p7 e7) p6 p7 rest7 = true := by
    suffices hgen : ∀ curLo l, CoversPrimesFrom curLo l → 2 ≤ curLo → curLo ≤ p7 →
        checkP7List_C2 E f3 lo2 hi2 m6 s6 p6 l = true →
        ∃ rest7, CoversPrimesFrom (p7 + 1) rest7 ∧
          checkP8List_C2 E f3 (m6 * p7 ^ e7) (s6 * powSum p7 e7) p6 p7 rest7 = true from
      hgen (p6 + 1) rest6 hcov6 (by omega) (by omega) hchk7
    intro curLo l
    induction l generalizing curLo with
    | nil => intro hcov _ hcur _; exfalso; have := hcov.1 p7 hp7 hcur (by omega); simp at this
    | cons a rest ih =>
      intro hcov hcur2 hcur hchk'
      have ha_ge2 : 2 ≤ a := le_trans hcur2 (hcov.2.1 a List.mem_cons_self).1
      rw [checkP7List_C2] at hchk'
      by_cases hal : a < lo2
      · rw [if_pos hal] at hchk'; exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hchk'
      · rw [if_neg hal] at hchk'
        by_cases hah : hi2 < a
        · exact False.elim (coversPrimesFrom_head_le hcov hp7 hcur (by omega))
        · rw [if_neg hah] at hchk'
          by_cases hlim : LIM ≤ m6 * a * (a + 2) * (a + 4) * (a + 6)
          · have hlt : p7 < a := by
              by_contra! hge
              have h7p := hpow_ge p7 e7 a (by omega) hge he7
              have h8p := hpow_ge p8 e8 (a + 2) (by omega) (by omega) he8
              have h9p := hpow_ge p9 e9 (a + 4) (by omega) (by omega) he9
              have h10p := hpow_ge p10 e10 (a + 6) (by omega) (by omega) he10
              have : m6 * a * (a + 2) * (a + 4) * (a + 6) ≤ n := by dsimp [n, m6, m5]; gcongr
              omega
            exact False.elim (coversPrimesFrom_head_le hcov hp7 hcur hlt)
          · rw [if_neg hlim] at hchk'
            by_cases hrat : s6 * a * (a + 2) * (a + 4) * (a + 6) ≤ 2 * m6 * (a - 1) * (a + 1) * (a + 3) * (a + 5)
            · have hlt : p7 < a := by
                by_contra! hge
                have ha2 : 2 ≤ a := by omega
                have r7 := powSum_ratio_le (e := e7) hp7 ha2 hge
                have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ a + 2) (by omega)
                have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ a + 4) (by omega)
                have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 6) (by omega)
                have hc : (powSum p7 e7 * (a - 1)) * (powSum p8 e8 * ((a + 2) - 1)) *
                    (powSum p9 e9 * ((a + 4) - 1)) * (powSum p10 e10 * ((a + 6) - 1)) ≤
                    (p7 ^ e7 * a) * (p8 ^ e8 * (a + 2)) * (p9 ^ e9 * (a + 4)) * (p10 ^ e10 * (a + 6)) := by gcongr
                have hcontra : S * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) ≤
                    (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) := by
                  calc S * ((a - 1) * (a + 1) * (a + 3) * (a + 5))
                      = s6 * ((powSum p7 e7 * (a - 1)) * (powSum p8 e8 * ((a + 2) - 1)) *
                          (powSum p9 e9 * ((a + 4) - 1)) * (powSum p10 e10 * ((a + 6) - 1))) := by dsimp [S, s6, s5]; ring
                    _ ≤ s6 * ((p7 ^ e7 * a) * (p8 ^ e8 * (a + 2)) * (p9 ^ e9 * (a + 4)) * (p10 ^ e10 * (a + 6))) := Nat.mul_le_mul_left s6 hc
                    _ = (s6 * a * (a + 2) * (a + 4) * (a + 6)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
                    _ ≤ (2 * m6 * (a - 1) * (a + 1) * (a + 3) * (a + 5)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
                    _ = (2 * n) * ((a - 1) * (a + 1) * (a + 3) * (a + 5)) := by dsimp [n, m6, m5]; ring
                have hpos_a : 0 < a - 1 := by omega
                have := Nat.le_of_mul_le_mul_right hcontra (by positivity)
                omega
              exact False.elim (coversPrimesFrom_head_le hcov hp7 hcur hlt)
            · rw [if_neg hrat] at hchk'
              dsimp only at hchk'
              have hsplit : (if (s6 % a == 0) = true then true else
                  checkPowStep a ((a + 2) * (a + 4) * (a + 6)) m6 s6
                    (fun sp => spBad5 f3 sp || sp % p6 == 0)
                    (fun m7 s7 => checkP8List_C2 E f3 m7 s7 p6 a rest)
                    8 a (a + 1)) = true ∧
                  checkP7List_C2 E f3 lo2 hi2 m6 s6 p6 rest = true := by
                by_cases hok : (if (s6 % a == 0) = true then true else
                  checkPowStep a ((a + 2) * (a + 4) * (a + 6)) m6 s6
                    (fun sp => spBad5 f3 sp || sp % p6 == 0)
                    (fun m7 s7 => checkP8List_C2 E f3 m7 s7 p6 a rest)
                    8 a (a + 1)) = true
                · rw [if_pos hok] at hchk'; exact ⟨hok, hchk'⟩
                · rw [if_neg hok] at hchk'; simp at hchk'
              by_cases hpa : p7 = a
              · subst hpa
                have hok := hsplit.1
                have hmod_ne : (s6 % p7 == 0) = false :=
                  beq_false_of_ne (fun hm => ndvd_of ⟨powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S, s6, s5]; ring⟩ hnd_p7 (Nat.dvd_of_mod_eq_zero hm))
                rw [hmod_ne] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
                refine ⟨rest, coversPrimesFrom_step hcov, checkPowStep_sound hp7.pos 8 1 (by rw [pow_one, show powSum p7 1 = p7 + 1 by simp [powSum]]; exact hok) e7 he7 ?_ hd7 ?_⟩
                · have h8p := hpow_ge p8 e8 (p7 + 2) (by omega) h78 he8
                  have h9p := hpow_ge p9 e9 (p7 + 4) (by omega) (by omega) he9
                  have h10p := hpow_ge p10 e10 (p7 + 6) (by omega) (by omega) he10
                  have : (p7 + 2) * (p7 + 4) * (p7 + 6) ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
                  calc m6 * p7 ^ e7 * ((p7 + 2) * (p7 + 4) * (p7 + 6))
                      ≤ m6 * p7 ^ e7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
                    _ = n := by dsimp [n, m6, m5]; ring
                    _ < LIM := hn_lt
                · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                  exact ⟨spBad5_false (fun hf => ndvd_of hdvd_f7 (hnd_3 hf))
                    (ndvd_of hdvd_f7 hnd_7) (ndvd_of hdvd_f7 hnd_13)
                    (ndvd_of hdvd_f7 hnd_17) (ndvd_of hdvd_f7 hnd_23),
                    fun hm => ndvd_of hdvd_f7 hnd_p6 (Nat.dvd_of_mod_eq_zero hm)⟩
              · have hgt : a < p7 := by by_contra! hle; exact coversPrimesFrom_head_le hcov hp7 hcur (by omega)
                exact ih (a + 1) (coversPrimesFrom_step hcov) (by omega) (by omega) hsplit.2
  rcases hstep7 with ⟨rest7, hcov7, hchk8⟩
  set m7 := m6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  have hm7_pos : 0 < m7 := by
    dsimp [m7, m6, m5]
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp6.pos _)) (pow_pos hp7.pos _)
  have hm7_le : m7 ≤ s7 := by
    dsimp [m7, m6, m5, s7, s6, s5]
    have h1 : 3 ≤ 4 := by decide
    have h2 := pow_le_powSum 7 e2
    have h3 := pow_le_powSum 13 e3
    have h4 := pow_le_powSum 17 e4
    have h5 := pow_le_powSum 23 e5
    have h6 := pow_le_powSum p6 e6
    have h7 := pow_le_powSum p7 e7
    gcongr
  exact checkP8List_C2_sound hE_pos hm7_pos hm7_le hp8 hp8_hi he8 hp9 h89 he9 hp10 h910 he10
    hd8 hd9 hMp10_def
    (ndvd_of ⟨powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by dsimp [S, s7, s6, s5]; ring⟩ hnd_p8)
    (ndvd_of ⟨powSum p9 e9 * powSum p10 e10, by dsimp [S, s7, s6, s5]; ring⟩ hnd_p9)
    (fun hf => ndvd_of hdvd_f8 (hnd_3 hf))
    (ndvd_of hdvd_f8 hnd_7)
    (ndvd_of hdvd_f8 hnd_13)
    (ndvd_of hdvd_f8 hnd_17)
    (ndvd_of hdvd_f8 hnd_23)
    (ndvd_of hdvd_f8 hnd_p6)
    (ndvd_of hdvd_f8 hnd_p7)
    (fun hf => ndvd_of hdvd_f9 (hnd_3 hf))
    (ndvd_of hdvd_f9 hnd_7)
    (ndvd_of hdvd_f9 hnd_13)
    (ndvd_of hdvd_f9 hnd_17)
    (ndvd_of hdvd_f9 hnd_23)
    (ndvd_of hdvd_f9 hnd_p6)
    (ndvd_of hdvd_f9 hnd_p7)
    (ndvd_of hdvd_f9 hnd_p8)
    hn_lt hsig (p7 + 1) rest7 hcov7 (by omega) (by omega) hchk8

/- ### Part 8: Closing Conjunct 1 and Conjunct 2 -/

set_option maxHeartbeats 800000 in
private lemma solve_C1 {e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (he5 : 1 ≤ e5) (hp5_25 : 25 ≤ p5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (he6 : 1 ≤ e6) (h56 : p5 + 2 ≤ p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (he7 : 1 ≤ e7) (h67 : p6 + 2 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (he8 : 1 ≤ e8) (h78 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (he9 : 1 ≤ e9) (h89 : p8 + 2 ≤ p9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (he10 : 1 ≤ e10) (h910 : p9 + 2 ≤ p10)
    (hn_lt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hdef : ∀ d ∈ (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient) :
    False := by
  have hp5_lo : 29 ≤ p5 := by
    have h25 : p5 ≠ 25 := fun h => by subst h; norm_num at hp5
    have h27 : p5 ≠ 27 := fun h => by subst h; norm_num at hp5
    rcases hp5_odd with ⟨k, hk⟩; omega
  have hp6_lo : 31 ≤ p6 := by omega
  have hp7_lo : 37 ≤ p7 := by
    have h33 : p7 ≠ 33 := fun h => by subst h; norm_num at hp7
    have h35 : p7 ≠ 35 := fun h => by subst h; norm_num at hp7
    rcases hp7_odd with ⟨k, hk⟩; omega
  have hp8_lo : 41 ≤ p8 := by
    have h39 : p8 ≠ 39 := fun h => by subst h; norm_num at hp8
    rcases hp8_odd with ⟨k, hk⟩; omega
  have hp9_lo : 43 ≤ p9 := by omega
  have hp10_lo : 47 ≤ p10 := by
    have h45 : p10 ≠ 45 := fun h => by subst h; norm_num at hp10
    rcases hp10_odd with ⟨k, hk⟩; omega
  set n := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have ⟨_, hsig_n⟩ := sigma_ten_primes (p1 := 3) (p2 := 7) (p3 := 13) (p4 := 17)
    (e1 := 1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6) (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
    (by decide) (by decide) (by decide) (by decide) hp5 hp6 hp7 hp8 hp9 hp10
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [pow_one, show powSum 3 1 = 4 by decide] at hsig_n
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  rw [hsig_n] at hab_s
  have hp5_hi : p5 ≤ 49 := by
    by_contra! hgt
    have hle := ten_ratio_e1_1_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 7) (by decide) (le_refl 13) (by decide) (le_refl 17)
      (by decide) (by omega : 50 ≤ p5) (by decide) (by omega : 52 ≤ p6) (by decide) (by omega : 54 ≤ p7)
      (by decide) (by omega : 56 ≤ p8) (by decide) (by omega : 58 ≤ p9) (by decide) (by omega : 60 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp6_hi : p6 ≤ 62 := by
    by_contra! hgt
    have hle := ten_ratio_e1_1_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 7) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp5_lo
      (by decide) (by omega : 63 ≤ p6) (by decide) (by omega : 65 ≤ p7) (by decide) (by omega : 67 ≤ p8)
      (by decide) (by omega : 69 ≤ p9) (by decide) (by omega : 71 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp7_hi : p7 ≤ 91 := by
    by_contra! hgt
    have hle := ten_ratio_e1_1_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 7) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp5_lo
      (by decide) hp6_lo (by decide) (by omega : 92 ≤ p7) (by decide) (by omega : 94 ≤ p8)
      (by decide) (by omega : 96 ≤ p9) (by decide) (by omega : 98 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp8_hi : p8 ≤ 193 := by
    by_contra! hgt
    have hle := ten_ratio_e1_1_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 7) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp5_lo
      (by decide) hp6_lo (by decide) hp7_lo (by decide) (by omega : 194 ≤ p8)
      (by decide) (by omega : 196 ≤ p9) (by decide) (by omega : 198 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hn_pos : 0 < n := by
    dsimp [n]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by positivity) (pow_pos hp5.pos _)) (pow_pos hp6.pos _)) (pow_pos hp7.pos _))
      (pow_pos hp8.pos _)) (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
  have h5 : 5 * sigma 1 n < 11 * n := by
    rw [hsig_n]
    have hle := ten_ratio_e1_1_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 7) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp5_lo
      (by decide) hp6_lo (by decide) hp7_lo (by decide) hp8_lo (by decide) hp9_lo (by decide) hp10_lo
    exact bound5_of_ratio hn_pos hle (by decide)
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  have hE_5 : 5 * E < n := by dsimp [E]; omega
  have h4_dvd_sig : 4 ∣ sigma 1 n := by
    rw [hsig_n]; exact ⟨powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by ring⟩
  have hn_odd : Odd n := by
    dsimp [n]
    exact (((((((((by decide : Odd 3).mul ((by decide : Odd 7).pow)).mul
      ((by decide : Odd 13).pow)).mul ((by decide : Odd 17).pow)).mul
      hp5_odd.pow).mul hp6_odd.pow).mul hp7_odd.pow).mul hp8_odd.pow).mul hp9_odd.pow).mul hp10_odd.pow
  have hE_mod4 : E % 4 = 2 := by
    have hab_n' : 2 * n < sigma 1 n := abundant_sigma hab_n
    rcases h4_dvd_sig with ⟨k, hk⟩
    rcases hn_odd with ⟨m, hm⟩
    dsimp [E]; omega
  by_cases hE_big : 37 ≤ E
  · apply hnot_pp
    rcases lift_base_C1 he2 he3 he4 with ⟨SA4, hcov4, hSA4_ge, hrat4⟩
    set a4 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4
    have ha4_ne : a4 ≠ 0 := by dsimp [a4]; positivity
    have cop_lt : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ e, (a ^ e).Coprime b := by
      intro a b ha hb hab' e
      exact (ha.coprime_iff_not_dvd.mpr (fun h => by
        rcases hb.eq_one_or_self_of_dvd a h with rfl | rfl
        · exact ha.ne_one rfl
        · omega)).pow_left e
    have hcop5 : a4.Coprime p5 := by
      dsimp [a4]
      exact ((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp5.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp5 (by omega) e2)).mul_left (cop_lt (by decide) hp5 (by omega) e3)).mul_left (cop_lt (by decide) hp5 (by omega) e4)
    have hcov5 := lift_prime_pow ha4_ne hp5 hcop5 (by decide) (by omega) (by omega) hcov4 e5
    set a5 := a4 * p5 ^ e5; set SA5 := SA4 * powSum p5 e5
    have hSA5_ge : 3386 * 30 ≤ SA5 := by
      have : 30 ≤ powSum p5 e5 := by
        have h1 : p5 + 1 ≤ powSum p5 e5 := by
          have hps : powSum p5 1 ≤ powSum p5 e5 := by
            have hstep : ∀ d, powSum p5 1 ≤ powSum p5 (1 + d) := fun d => by
              induction d with
              | zero => exact le_refl _
              | succ d ih =>
                conv_rhs => rw [show 1 + (d + 1) = (1 + d) + 1 by omega, powSum_add_pow]
                exact le_trans ih (Nat.le_add_right _ _)
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he5
            rw [hd]; exact hstep d
          simp [powSum] at hps; omega
        omega
      dsimp [SA5]; exact Nat.mul_le_mul hSA4_ge this
    have hrat5 : 3386 * a5 ≤ 4641 * SA5 := by
      have hp5e := pow_le_powSum p5 e5
      dsimp [a5, SA5]
      calc 3386 * (a4 * p5 ^ e5) = (3386 * a4) * p5 ^ e5 := by ring
        _ = (4641 * SA4) * p5 ^ e5 := by rw [hrat4]
        _ ≤ (4641 * SA4) * powSum p5 e5 := Nat.mul_le_mul_left _ hp5e
        _ = 4641 * (SA4 * powSum p5 e5) := by ring
    have ha5_ne : a5 ≠ 0 := Nat.mul_ne_zero ha4_ne (pow_ne_zero _ hp5.ne_zero)
    have hcop6 : a5.Coprime p6 := by
      dsimp [a5, a4]
      exact (((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp6.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp6 (by omega) e2)).mul_left (cop_lt (by decide) hp6 (by omega) e3)).mul_left
        (cop_lt (by decide) hp6 (by omega) e4)).mul_left (cop_lt hp5 hp6 (by omega) e5)
    have hcov6 := lift_prime_pow ha5_ne hp6 hcop6 (by decide) (by omega) (by omega) hcov5 e6
    set a6 := a5 * p6 ^ e6; set SA6 := SA5 * powSum p6 e6
    have hSA6_ge : 3386 * 30 ≤ SA6 := le_trans hSA5_ge (Nat.le_mul_of_pos_right SA5 (powSum_pos p6 e6))
    have hrat6 : 3386 * a6 ≤ 4641 * SA6 := by
      calc 3386 * (a5 * p6 ^ e6) = (3386 * a5) * p6 ^ e6 := by ring
        _ ≤ (4641 * SA5) * p6 ^ e6 := Nat.mul_le_mul_right _ hrat5
        _ ≤ (4641 * SA5) * powSum p6 e6 := Nat.mul_le_mul_left _ (pow_le_powSum p6 e6)
        _ = 4641 * (SA5 * powSum p6 e6) := by ring
    have ha6_ne : a6 ≠ 0 := Nat.mul_ne_zero ha5_ne (pow_ne_zero _ hp6.ne_zero)
    have hcop7 : a6.Coprime p7 := by
      dsimp [a6, a5, a4]
      exact ((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp7.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp7 (by omega) e2)).mul_left (cop_lt (by decide) hp7 (by omega) e3)).mul_left
        (cop_lt (by decide) hp7 (by omega) e4)).mul_left (cop_lt hp5 hp7 (by omega) e5)).mul_left (cop_lt hp6 hp7 (by omega) e6)
    have hcov7 := lift_prime_pow ha6_ne hp7 hcop7 (by decide) (by omega) (by omega) hcov6 e7
    set a7 := a6 * p7 ^ e7; set SA7 := SA6 * powSum p7 e7
    have hSA7_ge : 3386 * 30 ≤ SA7 := le_trans hSA6_ge (Nat.le_mul_of_pos_right SA6 (powSum_pos p7 e7))
    have hrat7 : 3386 * a7 ≤ 4641 * SA7 := by
      calc 3386 * (a6 * p7 ^ e7) = (3386 * a6) * p7 ^ e7 := by ring
        _ ≤ (4641 * SA6) * p7 ^ e7 := Nat.mul_le_mul_right _ hrat6
        _ ≤ (4641 * SA6) * powSum p7 e7 := Nat.mul_le_mul_left _ (pow_le_powSum p7 e7)
        _ = 4641 * (SA6 * powSum p7 e7) := by ring
    have ha7_ne : a7 ≠ 0 := Nat.mul_ne_zero ha6_ne (pow_ne_zero _ hp7.ne_zero)
    have hcop8 : a7.Coprime p8 := by
      dsimp [a7, a6, a5, a4]
      exact (((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp8.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp8 (by omega) e2)).mul_left (cop_lt (by decide) hp8 (by omega) e3)).mul_left
        (cop_lt (by decide) hp8 (by omega) e4)).mul_left (cop_lt hp5 hp8 (by omega) e5)).mul_left
        (cop_lt hp6 hp8 (by omega) e6)).mul_left (cop_lt hp7 hp8 (by omega) e7)
    have hcov8 := lift_prime_pow ha7_ne hp8 hcop8 (by decide) (by omega) (by omega) hcov7 e8
    set a8 := a7 * p8 ^ e8; set SA8 := SA7 * powSum p8 e8
    have hSA8_ge : 3386 * 30 ≤ SA8 := le_trans hSA7_ge (Nat.le_mul_of_pos_right SA7 (powSum_pos p8 e8))
    have hrat8 : 3386 * a8 ≤ 4641 * SA8 := by
      calc 3386 * (a7 * p8 ^ e8) = (3386 * a7) * p8 ^ e8 := by ring
        _ ≤ (4641 * SA7) * p8 ^ e8 := Nat.mul_le_mul_right _ hrat7
        _ ≤ (4641 * SA7) * powSum p8 e8 := Nat.mul_le_mul_left _ (pow_le_powSum p8 e8)
        _ = 4641 * (SA7 * powSum p8 e8) := by ring
    have hpow_ge : ∀ (p e q : ℕ), 1 ≤ q → q ≤ p → 1 ≤ e → q ≤ p ^ e := fun p e q hq hqp he =>
      le_trans hqp (by calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he)
    have ha8_ge : 4641 * 29 * 31 * 37 * 41 ≤ a8 := by
      have h7 := hpow_ge 7 e2 7 (by decide) (le_refl _) he2
      have h13 := hpow_ge 13 e3 13 (by decide) (le_refl _) he3
      have h17 := hpow_ge 17 e4 17 (by decide) (le_refl _) he4
      have h5' := hpow_ge p5 e5 29 (by decide) hp5_lo he5
      have h6' := hpow_ge p6 e6 31 (by decide) hp6_lo he6
      have h7' := hpow_ge p7 e7 37 (by decide) hp7_lo he7
      have h8' := hpow_ge p8 e8 41 (by decide) hp8_lo he8
      have : 3 * 7 * 13 * 17 * 29 * 31 * 37 * 41 ≤ a8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h7) h13) h17) h5') h6') h7') h8'
      omega
    have hcond9 : 37 * (p9 + 1) ≤ SA8 + 1 := by
      have h9p : p9 ≤ p9 ^ e9 := hpow_ge p9 e9 p9 (by omega) (le_refl _) he9
      have h10p : p9 + 2 ≤ p10 ^ e10 := hpow_ge p10 e10 (p9 + 2) (by omega) h910 he10
      have hmul : a8 * (p9 * (p9 + 2)) < LIM := by
        have : a8 * (p9 * (p9 + 2)) ≤ n := by
          have : p9 * (p9 + 2) ≤ p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul h9p h10p
          calc a8 * (p9 * (p9 + 2)) ≤ a8 * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = n := by dsimp [n, a8, a7, a6, a5, a4]; ring
        omega
      have hsq : (p9 + 1) * (p9 + 1) ≤ 2 * (p9 * (p9 + 2)) := by clear * - hp9_lo; nlinarith
      have ha8_sq : a8 * ((p9 + 1) * (p9 + 1)) ≤ 2 * LIM := by
        have h1 := Nat.mul_le_mul_left a8 hsq
        have h2 : a8 * (2 * (p9 * (p9 + 2))) = 2 * (a8 * (p9 * (p9 + 2))) := by ring
        clear * - h1 h2 hmul; omega
      have h1 : (4641 * 37 * (p9 + 1)) * (4641 * 37 * (p9 + 1)) ≤ (3386 * a8) * (3386 * a8) := by
        have h2 : 4641 * 4641 * 37 * 37 * (2 * LIM) ≤ 3386 * 3386 * a8 * a8 * a8 := by
          have hlo8 : (6328747671 : ℕ) ≤ a8 := by omega
          have hcube : (6328747671 : ℕ) * 6328747671 * 6328747671 ≤ a8 * a8 * a8 := by gcongr
          clear * - hcube; nlinarith
        have hstep : 4641 * 4641 * 37 * 37 * (a8 * ((p9 + 1) * (p9 + 1))) ≤ 3386 * 3386 * a8 * a8 * a8 := by
          have := Nat.mul_le_mul_left (4641 * 4641 * 37 * 37) ha8_sq; omega
        have ha8_pos : 0 < a8 := by omega
        exact Nat.le_of_mul_le_mul_right (by clear * - hstep; linarith :
          (4641 * 37 * (p9 + 1)) * (4641 * 37 * (p9 + 1)) * a8 ≤ (3386 * a8) * (3386 * a8) * a8) ha8_pos
      have h2 : 4641 * 37 * (p9 + 1) ≤ 3386 * a8 := by clear * - h1; nlinarith
      omega
    have ha8_ne : a8 ≠ 0 := by omega
    have hcop9 : a8.Coprime p9 := by
      dsimp [a8, a7, a6, a5, a4]
      exact ((((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp9.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp9 (by omega) e2)).mul_left (cop_lt (by decide) hp9 (by omega) e3)).mul_left
        (cop_lt (by decide) hp9 (by omega) e4)).mul_left (cop_lt hp5 hp9 (by omega) e5)).mul_left
        (cop_lt hp6 hp9 (by omega) e6)).mul_left (cop_lt hp7 hp9 (by omega) e7)).mul_left (cop_lt hp8 hp9 (by omega) e8)
    have hcov9 := lift_prime_pow ha8_ne hp9 hcop9 (by decide) (by omega) hcond9 hcov8 e9
    set a9 := a8 * p9 ^ e9; set SA9 := SA8 * powSum p9 e9
    have hSA9_ge : 3386 * 30 ≤ SA9 := le_trans hSA8_ge (Nat.le_mul_of_pos_right SA8 (powSum_pos p9 e9))
    have hrat9 : 3386 * a9 ≤ 4641 * SA9 := by
      calc 3386 * (a8 * p9 ^ e9) = (3386 * a8) * p9 ^ e9 := by ring
        _ ≤ (4641 * SA8) * p9 ^ e9 := Nat.mul_le_mul_right _ hrat8
        _ ≤ (4641 * SA8) * powSum p9 e9 := Nat.mul_le_mul_left _ (pow_le_powSum p9 e9)
        _ = 4641 * (SA8 * powSum p9 e9) := by ring
    have ha9_ge : 272160626829 ≤ a9 := by
      have h9' : 43 ≤ p9 ^ e9 := hpow_ge p9 e9 43 (by decide) hp9_lo he9
      have : (4641 * 29 * 31 * 37 * 41) * 43 ≤ a8 * p9 ^ e9 := Nat.mul_le_mul ha8_ge h9'
      dsimp [a9]; omega
    have hcond10 : 37 * (p10 + 1) ≤ SA9 + 1 := by
      have h10p : p10 ≤ p10 ^ e10 := hpow_ge p10 e10 p10 (by omega) (le_refl _) he10
      have hmul : a9 * p10 < LIM := by
        have : a9 * p10 ≤ n := by
          calc a9 * p10 ≤ a9 * p10 ^ e10 := Nat.mul_le_mul_left _ h10p
            _ = n := rfl
        omega
      have h1 : 4641 * 37 * (p10 + 1) * a9 ≤ 3386 * a9 * a9 := by
        have hstep : 4641 * 37 * (LIM + a9) ≤ 3386 * a9 * a9 := by clear * - ha9_ge; nlinarith
        clear * - hstep hmul; nlinarith
      have h2 : 4641 * 37 * (p10 + 1) ≤ 3386 * a9 :=
        Nat.le_of_mul_le_mul_right h1 (by omega : 0 < a9)
      omega
    have ha9_ne : a9 ≠ 0 := by omega
    have hcop10 : a9.Coprime p10 := by
      dsimp [a9, a8, a7, a6, a5, a4]
      exact (((((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp10.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp10 (by omega) e2)).mul_left (cop_lt (by decide) hp10 (by omega) e3)).mul_left
        (cop_lt (by decide) hp10 (by omega) e4)).mul_left (cop_lt hp5 hp10 (by omega) e5)).mul_left
        (cop_lt hp6 hp10 (by omega) e6)).mul_left (cop_lt hp7 hp10 (by omega) e7)).mul_left
        (cop_lt hp8 hp10 (by omega) e8)).mul_left (cop_lt hp9 hp10 (by omega) e9)
    have hcov10 := lift_prime_pow ha9_ne hp10 hcop10 (by decide) (by omega) hcond10 hcov9 e10
    set SA10 := SA9 * powSum p10 e10
    have hrat10 : 3386 * n ≤ 4641 * SA10 := by
      have hn_eq : n = a9 * p10 ^ e10 := rfl
      rw [hn_eq]
      calc 3386 * (a9 * p10 ^ e10) = (3386 * a9) * p10 ^ e10 := by ring
        _ ≤ (4641 * SA9) * p10 ^ e10 := Nat.mul_le_mul_right _ hrat9
        _ ≤ (4641 * SA9) * powSum p10 e10 := Nat.mul_le_mul_left _ (pow_le_powSum p10 e10)
        _ = 4641 * (SA9 * powSum p10 e10) := by ring
    have hE_le : E ≤ SA10 := by omega
    have hcov_n : Covers n 37 SA10 := hcov10
    rcases hcov_n E hE_big hE_le with ⟨T, hTsub, hTsum⟩
    exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hTsub hTsum
  · push Not at hE_big
    by_cases hE_gap : E = 2 ∨ E = 6 ∨ E = 26
    · have hsig_E : sigma 1 n = 2 * n + E := by dsimp [E]; omega
      have dvd_pow_of : ∀ {q e : ℕ}, 1 ≤ e → q ^ e ∣ n → q ∣ n := fun heq hdvd =>
        dvd_trans (dvd_pow_self _ (by omega)) hdvd
      have h3_dvd_n : 3 ∣ n := ⟨7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have h7_dvd_n : 7 ∣ n := dvd_pow_of he2 ⟨3 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have h13_dvd_n : 13 ∣ n := dvd_pow_of he3 ⟨3 * 7 ^ e2 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have h17_dvd_n : 17 ∣ n := dvd_pow_of he4 ⟨3 * 7 ^ e2 * 13 ^ e3 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have hp5_dvd_n : p5 ∣ n := dvd_pow_of he5 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have hp6_dvd_n : p6 ∣ n := dvd_pow_of he6 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have hp7_dvd_n : p7 ∣ n := dvd_pow_of he7 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have hp8_dvd_n : p8 ∣ n := dvd_pow_of he8 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have hp9_dvd_n : p9 ∣ n := dvd_pow_of he9 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p10 ^ e10, by dsimp [n]; ring⟩
      have hE_rng : 0 < E ∧ E ≤ 26 := by rcases hE_gap with h | h | h <;> rw [h] <;> decide
      have hnd_7_sig : ¬ 7 ∣ sigma 1 n := not_dvd_sigma_of_E h7_dvd_n (by rcases hE_gap with h | h | h <;> rw [h] <;> decide) hsig_E
      have he3_ge2 : 2 ≤ e3 := by
        by_contra! hlt
        have he3_1 : e3 = 1 := by clear * - he3 hlt; omega
        apply hnd_7_sig
        rw [hsig_n, he3_1]
        have h7_13 : 7 ∣ powSum 13 1 := powSum_13_dvd_7_of_odd (by decide)
        rcases h7_13 with ⟨k, hk⟩
        rw [hk]
        exact ⟨k * (4 * powSum 7 e2 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10), by ring⟩
      have hnd_17_sig : ¬ 17 ∣ sigma 1 n := not_dvd_sigma_of_E h17_dvd_n (by rcases hE_gap with h | h | h <;> rw [h] <;> decide) hsig_E
      have hnd_p5_sig : ¬ p5 ∣ sigma 1 n := not_dvd_sigma_of_E hp5_dvd_n (fun h => by have := Nat.le_of_dvd hE_rng.1 h; clear * - this hE_rng hp5_lo; omega) hsig_E
      have hnd_p6_sig : ¬ p6 ∣ sigma 1 n := not_dvd_sigma_of_E hp6_dvd_n (fun h => by have := Nat.le_of_dvd hE_rng.1 h; clear * - this hE_rng hp6_lo; omega) hsig_E
      have hnd_p7_sig : ¬ p7 ∣ sigma 1 n := not_dvd_sigma_of_E hp7_dvd_n (fun h => by have := Nat.le_of_dvd hE_rng.1 h; clear * - this hE_rng hp7_lo; omega) hsig_E
      have hnd_p8_sig : ¬ p8 ∣ sigma 1 n := not_dvd_sigma_of_E hp8_dvd_n (fun h => by have := Nat.le_of_dvd hE_rng.1 h; clear * - this hE_rng hp8_lo; omega) hsig_E
      have hnd_p9_sig : ¬ p9 ∣ sigma 1 n := not_dvd_sigma_of_E hp9_dvd_n (fun h => by have := Nat.le_of_dvd hE_rng.1 h; clear * - this hE_rng hp9_lo; omega) hsig_E
      rw [hsig_n] at hsig_E hnd_7_sig hnd_17_sig hnd_p5_sig hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig
      rcases hE_gap with hE2 | hE6 | hE26
      · rw [hE2] at hsig_E
        have hnd_3_sig : ¬ 3 ∣ sigma 1 n := not_dvd_sigma_of_E (E := 2) h3_dvd_n (by decide) (by rw [hsig_n]; exact hsig_E)
        have hnd_13_sig : ¬ 13 ∣ sigma 1 n := not_dvd_sigma_of_E (E := 2) h13_dvd_n (by decide) (by rw [hsig_n]; exact hsig_E)
        rw [hsig_n] at hnd_3_sig hnd_13_sig
        exact checkAll_C1_sound (E := 2) (f3 := true) (f13 := true) (lo1 := 29) (hi1 := 49) (lo2 := 31) (hi2 := 62)
          (by decide) he2 he3_ge2 he4 hp5 hp5_lo hp5_hi he5 hp5_lo hp6 hp6_lo hp6_hi h56 he6
          hp7 hp7_hi h67 he7 hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10
          hp7_lo hp8_lo hp9_lo hp10_lo hp6_lo hn_lt hsig_E hdef
          (fun _ => hnd_3_sig) hnd_7_sig (fun _ => hnd_13_sig) hnd_17_sig
          hnd_p5_sig hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C1_E2
      · rw [hE6] at hsig_E
        have hnd_13_sig : ¬ 13 ∣ sigma 1 n := not_dvd_sigma_of_E (E := 6) h13_dvd_n (by decide) (by rw [hsig_n]; exact hsig_E)
        rw [hsig_n] at hnd_13_sig
        by_cases hp5_29 : p5 = 29
        · by_cases hp6_37 : p6 ≤ 37
          · exact checkAll_C1_sound (E := 6) (f3 := false) (f13 := true) (lo1 := 29) (hi1 := 29) (lo2 := 31) (hi2 := 37)
              (by decide) he2 he3_ge2 he4 hp5 (le_of_eq hp5_29.symm) (le_of_eq hp5_29) he5 hp5_lo hp6 hp6_lo hp6_37 h56 he6
              hp7 hp7_hi h67 he7 hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10
              hp7_lo hp8_lo hp9_lo hp10_lo hp6_lo hn_lt hsig_E hdef
              (fun h => by simp at h) hnd_7_sig (fun _ => hnd_13_sig) hnd_17_sig
              hnd_p5_sig hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C1_E6_a
          · exact checkAll_C1_sound (E := 6) (f3 := false) (f13 := true) (lo1 := 29) (hi1 := 29) (lo2 := 38) (hi2 := 62)
              (by decide) he2 he3_ge2 he4 hp5 (le_of_eq hp5_29.symm) (le_of_eq hp5_29) he5 hp5_lo hp6 (by clear * - hp6_37; omega) hp6_hi h56 he6
              hp7 hp7_hi h67 he7 hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10
              hp7_lo hp8_lo hp9_lo hp10_lo hp6_lo hn_lt hsig_E hdef
              (fun h => by simp at h) hnd_7_sig (fun _ => hnd_13_sig) hnd_17_sig
              hnd_p5_sig hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C1_E6_b
        · exact checkAll_C1_sound (E := 6) (f3 := false) (f13 := true) (lo1 := 30) (hi1 := 49) (lo2 := 31) (hi2 := 62)
            (by decide) he2 he3_ge2 he4 hp5 (by clear * - hp5_lo hp5_29; omega) hp5_hi he5 hp5_lo hp6 hp6_lo hp6_hi h56 he6
            hp7 hp7_hi h67 he7 hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10
            hp7_lo hp8_lo hp9_lo hp10_lo hp6_lo hn_lt hsig_E hdef
            (fun h => by simp at h) hnd_7_sig (fun _ => hnd_13_sig) hnd_17_sig
            hnd_p5_sig hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C1_E6_c
      · rw [hE26] at hsig_E
        have hnd_3_sig : ¬ 3 ∣ sigma 1 n := not_dvd_sigma_of_E (E := 26) h3_dvd_n (by decide) (by rw [hsig_n]; exact hsig_E)
        rw [hsig_n] at hnd_3_sig
        exact checkAll_C1_sound (E := 26) (f3 := true) (f13 := false) (lo1 := 29) (hi1 := 49) (lo2 := 31) (hi2 := 62)
          (by decide) he2 he3_ge2 he4 hp5 hp5_lo hp5_hi he5 hp5_lo hp6 hp6_lo hp6_hi h56 he6
          hp7 hp7_hi h67 he7 hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10
          hp7_lo hp8_lo hp9_lo hp10_lo hp6_lo hn_lt hsig_E hdef
          (fun _ => hnd_3_sig) hnd_7_sig (fun h => by simp at h) hnd_17_sig
          hnd_p5_sig hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C1_E26
    · apply hnot_pp
      push Not at hE_gap
      rcases small_C1 hE_big hE_mod4 hE_gap.1 hE_gap.2.1 hE_gap.2.2 with ⟨T, hTsub, hTsum⟩
      have hdvd_4641 : 4641 ∣ n := by
        have h7 : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, pow_succ']
        have h13 : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by conv_lhs => rw [show e3 = (e3 - 1) + 1 by omega, pow_succ']
        have h17 : 17 ^ e4 = 17 * 17 ^ (e4 - 1) := by conv_lhs => rw [show e4 = (e4 - 1) + 1 by omega, pow_succ']
        refine ⟨7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1) * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, ?_⟩
        dsimp [n]; rw [h7, h13, h17]; ring
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T
        (hTsub.trans (Nat.divisors_subset_of_dvd (by omega) hdvd_4641)) hTsum

set_option maxHeartbeats 800000 in
private lemma solve_C2 {e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (he6 : 1 ≤ e6) (hp6_31 : 31 ≤ p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (he7 : 1 ≤ e7) (h67 : p6 + 2 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (he8 : 1 ≤ e8) (h78 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (he9 : 1 ≤ e9) (h89 : p8 + 2 ≤ p9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (he10 : 1 ≤ e10) (h910 : p9 + 2 ≤ p10)
    (hn_lt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hdef : ∀ d ∈ (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient) :
    False := by
  have hp7_lo : 37 ≤ p7 := by
    have h33 : p7 ≠ 33 := fun h => by subst h; norm_num at hp7
    have h35 : p7 ≠ 35 := fun h => by subst h; norm_num at hp7
    rcases hp7_odd with ⟨k, hk⟩; omega
  have hp8_lo : 41 ≤ p8 := by
    have h39 : p8 ≠ 39 := fun h => by subst h; norm_num at hp8
    rcases hp8_odd with ⟨k, hk⟩; omega
  have hp9_lo : 43 ≤ p9 := by omega
  have hp10_lo : 47 ≤ p10 := by
    have h45 : p10 ≠ 45 := fun h => by subst h; norm_num at hp10
    rcases hp10_odd with ⟨k, hk⟩; omega
  set n := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have ⟨_, hsig_n⟩ := sigma_ten_primes (p1 := 3) (p2 := 7) (p3 := 13) (p4 := 17) (p5 := 23)
    (e1 := 1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6) (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [pow_one, show powSum 3 1 = 4 by decide] at hsig_n
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  rw [hsig_n] at hab_s
  have hp6_hi : p6 ≤ 72 := by
    by_contra! hgt
    have hle := ten_ratio_e1_1_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 7) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) (le_refl 23)
      (by decide) (by omega : 73 ≤ p6) (by decide) (by omega : 75 ≤ p7) (by decide) (by omega : 77 ≤ p8)
      (by decide) (by omega : 79 ≤ p9) (by decide) (by omega : 81 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp7_hi : p7 ≤ 117 := by
    by_contra! hgt
    have hle := ten_ratio_e1_1_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 7) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) (le_refl 23)
      (by decide) hp6_31 (by decide) (by omega : 118 ≤ p7) (by decide) (by omega : 120 ≤ p8)
      (by decide) (by omega : 122 ≤ p9) (by decide) (by omega : 124 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp8_hi : p8 ≤ 497 := by
    by_contra! hgt
    have hle := ten_ratio_e1_1_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 7) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) (le_refl 23)
      (by decide) hp6_31 (by decide) hp7_lo (by decide) (by omega : 498 ≤ p8)
      (by decide) (by omega : 500 ≤ p9) (by decide) (by omega : 502 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hn_pos : 0 < n := by
    dsimp [n]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by positivity) (pow_pos hp6.pos _)) (pow_pos hp7.pos _))
      (pow_pos hp8.pos _)) (pow_pos hp9.pos _)) (pow_pos hp10.pos _)
  have h5 : 5 * sigma 1 n < 11 * n := by
    rw [hsig_n]
    have hle := ten_ratio_e1_1_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 7) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) (le_refl 23)
      (by decide) hp6_31 (by decide) hp7_lo (by decide) hp8_lo (by decide) hp9_lo (by decide) hp10_lo
    exact bound5_of_ratio hn_pos hle (by decide)
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  have hE_5 : 5 * E < n := by dsimp [E]; omega
  have h4_dvd_sig : 4 ∣ sigma 1 n := by
    rw [hsig_n]; exact ⟨powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by ring⟩
  have hn_odd : Odd n := by
    dsimp [n]
    exact (((((((((by decide : Odd 3).mul ((by decide : Odd 7).pow)).mul
      ((by decide : Odd 13).pow)).mul ((by decide : Odd 17).pow)).mul
      ((by decide : Odd 23).pow)).mul hp6_odd.pow).mul hp7_odd.pow).mul hp8_odd.pow).mul hp9_odd.pow).mul hp10_odd.pow
  have hE_mod4 : E % 4 = 2 := by
    have hab_n' : 2 * n < sigma 1 n := abundant_sigma hab_n
    rcases h4_dvd_sig with ⟨k, hk⟩
    rcases hn_odd with ⟨m, hm⟩
    dsimp [E]; omega
  by_cases hE_big : 20 ≤ E
  · apply hnot_pp
    rcases lift_base_C2 he2 he3 he4 he5 with ⟨SA5, hcov5, hSA5_ge, hrat5⟩
    set a5 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5
    have ha5_ne : a5 ≠ 0 := by dsimp [a5]; positivity
    have cop_lt : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ e, (a ^ e).Coprime b := by
      intro a b ha hb hab' e
      exact (ha.coprime_iff_not_dvd.mpr (fun h => by
        rcases hb.eq_one_or_self_of_dvd a h with rfl | rfl
        · exact ha.ne_one rfl
        · omega)).pow_left e
    have hcop6 : a5.Coprime p6 := by
      dsimp [a5]
      exact (((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp6.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp6 (by omega) e2)).mul_left (cop_lt (by decide) hp6 (by omega) e3)).mul_left
        (cop_lt (by decide) hp6 (by omega) e4)).mul_left (cop_lt (by decide) hp6 (by omega) e5)
    have hcov6 := lift_prime_pow ha5_ne hp6 hcop6 (by decide) (by omega) (by omega) hcov5 e6
    set a6 := a5 * p6 ^ e6; set SA6 := SA5 * powSum p6 e6
    have hSA6_ge : 86773 ≤ SA6 := le_trans hSA5_ge (Nat.le_mul_of_pos_right SA5 (powSum_pos p6 e6))
    have hrat6 : 86773 * a6 ≤ 106743 * SA6 := by
      have := pow_le_powSum p6 e6
      dsimp [a6, SA6]
      calc 86773 * (a5 * p6 ^ e6) = (86773 * a5) * p6 ^ e6 := by ring
        _ = (106743 * SA5) * p6 ^ e6 := by rw [hrat5]
        _ ≤ (106743 * SA5) * powSum p6 e6 := Nat.mul_le_mul_left _ this
        _ = 106743 * (SA5 * powSum p6 e6) := by ring
    have ha6_ne : a6 ≠ 0 := Nat.mul_ne_zero ha5_ne (pow_ne_zero _ hp6.ne_zero)
    have hcop7 : a6.Coprime p7 := by
      dsimp [a6, a5]
      exact ((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp7.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp7 (by omega) e2)).mul_left (cop_lt (by decide) hp7 (by omega) e3)).mul_left
        (cop_lt (by decide) hp7 (by omega) e4)).mul_left (cop_lt (by decide) hp7 (by omega) e5)).mul_left (cop_lt hp6 hp7 (by omega) e6)
    have hcov7 := lift_prime_pow ha6_ne hp7 hcop7 (by decide) (by omega) (by omega) hcov6 e7
    set a7 := a6 * p7 ^ e7; set SA7 := SA6 * powSum p7 e7
    have hSA7_ge : 86773 ≤ SA7 := le_trans hSA6_ge (Nat.le_mul_of_pos_right SA6 (powSum_pos p7 e7))
    have hrat7 : 86773 * a7 ≤ 106743 * SA7 := by
      calc 86773 * (a6 * p7 ^ e7) = (86773 * a6) * p7 ^ e7 := by ring
        _ ≤ (106743 * SA6) * p7 ^ e7 := Nat.mul_le_mul_right _ hrat6
        _ ≤ (106743 * SA6) * powSum p7 e7 := Nat.mul_le_mul_left _ (pow_le_powSum p7 e7)
        _ = 106743 * (SA6 * powSum p7 e7) := by ring
    have ha7_ne : a7 ≠ 0 := Nat.mul_ne_zero ha6_ne (pow_ne_zero _ hp7.ne_zero)
    have hcop8 : a7.Coprime p8 := by
      dsimp [a7, a6, a5]
      exact (((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp8.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp8 (by omega) e2)).mul_left (cop_lt (by decide) hp8 (by omega) e3)).mul_left
        (cop_lt (by decide) hp8 (by omega) e4)).mul_left (cop_lt (by decide) hp8 (by omega) e5)).mul_left
        (cop_lt hp6 hp8 (by omega) e6)).mul_left (cop_lt hp7 hp8 (by omega) e7)
    have hcov8 := lift_prime_pow ha7_ne hp8 hcop8 (by decide) (by omega) (by omega) hcov7 e8
    set a8 := a7 * p8 ^ e8; set SA8 := SA7 * powSum p8 e8
    have hSA8_ge : 86773 ≤ SA8 := le_trans hSA7_ge (Nat.le_mul_of_pos_right SA7 (powSum_pos p8 e8))
    have hrat8 : 86773 * a8 ≤ 106743 * SA8 := by
      calc 86773 * (a7 * p8 ^ e8) = (86773 * a7) * p8 ^ e8 := by ring
        _ ≤ (106743 * SA7) * p8 ^ e8 := Nat.mul_le_mul_right _ hrat7
        _ ≤ (106743 * SA7) * powSum p8 e8 := Nat.mul_le_mul_left _ (pow_le_powSum p8 e8)
        _ = 106743 * (SA7 * powSum p8 e8) := by ring
    have hpow_ge : ∀ (p e q : ℕ), 1 ≤ q → q ≤ p → 1 ≤ e → q ≤ p ^ e := fun p e q hq hqp he =>
      le_trans hqp (by calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he)
    have ha8_ge : 106743 * 31 * 37 * 41 ≤ a8 := by
      have h7 := hpow_ge 7 e2 7 (by decide) (le_refl _) he2
      have h13 := hpow_ge 13 e3 13 (by decide) (le_refl _) he3
      have h17 := hpow_ge 17 e4 17 (by decide) (le_refl _) he4
      have h23 := hpow_ge 23 e5 23 (by decide) (le_refl _) he5
      have h6' := hpow_ge p6 e6 31 (by decide) hp6_31 he6
      have h7' := hpow_ge p7 e7 37 (by decide) hp7_lo he7
      have h8' := hpow_ge p8 e8 41 (by decide) hp8_lo he8
      have : 3 * 7 * 13 * 17 * 23 * 31 * 37 * 41 ≤ a8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h7) h13) h17) h23) h6') h7') h8'
      omega
    have hcond9 : 20 * (p9 + 1) ≤ SA8 + 1 := by
      have h9p : p9 ≤ p9 ^ e9 := hpow_ge p9 e9 p9 (by omega) (le_refl _) he9
      have h10p : p9 + 2 ≤ p10 ^ e10 := hpow_ge p10 e10 (p9 + 2) (by omega) h910 he10
      have hmul : a8 * (p9 * (p9 + 2)) < LIM := by
        have : a8 * (p9 * (p9 + 2)) ≤ n := by
          have : p9 * (p9 + 2) ≤ p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul h9p h10p
          calc a8 * (p9 * (p9 + 2)) ≤ a8 * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = n := by dsimp [n, a8, a7, a6, a5]; ring
        omega
      have hsq : (p9 + 1) * (p9 + 1) ≤ 2 * (p9 * (p9 + 2)) := by clear * - hp9_lo; nlinarith
      have ha8_sq : a8 * ((p9 + 1) * (p9 + 1)) ≤ 2 * LIM := by
        have h1 := Nat.mul_le_mul_left a8 hsq
        have h2 : a8 * (2 * (p9 * (p9 + 2))) = 2 * (a8 * (p9 * (p9 + 2))) := by ring
        clear * - h1 h2 hmul; omega
      have h1 : (106743 * 20 * (p9 + 1)) * (106743 * 20 * (p9 + 1)) ≤ (86773 * a8) * (86773 * a8) := by
        have h2 : 106743 * 106743 * 20 * 20 * (2 * LIM) ≤ 86773 * 86773 * a8 * a8 * a8 := by
          have hlo8 : (5019656118 : ℕ) ≤ a8 := by omega
          have hcube : (5019656118 : ℕ) * 5019656118 * 5019656118 ≤ a8 * a8 * a8 := by gcongr
          clear * - hcube; nlinarith
        have hstep : 106743 * 106743 * 20 * 20 * (a8 * ((p9 + 1) * (p9 + 1))) ≤ 86773 * 86773 * a8 * a8 * a8 := by
          have := Nat.mul_le_mul_left (106743 * 106743 * 20 * 20) ha8_sq; omega
        have ha8_pos : 0 < a8 := by omega
        exact Nat.le_of_mul_le_mul_right (by clear * - hstep; linarith :
          (106743 * 20 * (p9 + 1)) * (106743 * 20 * (p9 + 1)) * a8 ≤ (86773 * a8) * (86773 * a8) * a8) ha8_pos
      have h2 : 106743 * 20 * (p9 + 1) ≤ 86773 * a8 := by clear * - h1; nlinarith
      omega
    have ha8_ne : a8 ≠ 0 := by omega
    have hcop9 : a8.Coprime p9 := by
      dsimp [a8, a7, a6, a5]
      exact ((((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp9.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp9 (by omega) e2)).mul_left (cop_lt (by decide) hp9 (by omega) e3)).mul_left
        (cop_lt (by decide) hp9 (by omega) e4)).mul_left (cop_lt (by decide) hp9 (by omega) e5)).mul_left
        (cop_lt hp6 hp9 (by omega) e6)).mul_left (cop_lt hp7 hp9 (by omega) e7)).mul_left (cop_lt hp8 hp9 (by omega) e8)
    have hcov9 := lift_prime_pow ha8_ne hp9 hcop9 (by decide) (by omega) hcond9 hcov8 e9
    set a9 := a8 * p9 ^ e9; set SA9 := SA8 * powSum p9 e9
    have hSA9_ge : 86773 ≤ SA9 := le_trans hSA8_ge (Nat.le_mul_of_pos_right SA8 (powSum_pos p9 e9))
    have hrat9 : 86773 * a9 ≤ 106743 * SA9 := by
      calc 86773 * (a8 * p9 ^ e9) = (86773 * a8) * p9 ^ e9 := by ring
        _ ≤ (106743 * SA8) * p9 ^ e9 := Nat.mul_le_mul_right _ hrat8
        _ ≤ (106743 * SA8) * powSum p9 e9 := Nat.mul_le_mul_left _ (pow_le_powSum p9 e9)
        _ = 106743 * (SA8 * powSum p9 e9) := by ring
    have ha9_ge : 215851531623 ≤ a9 := by
      have h9' : 43 ≤ p9 ^ e9 := hpow_ge p9 e9 43 (by decide) hp9_lo he9
      have : (106743 * 31 * 37 * 41) * 43 ≤ a8 * p9 ^ e9 := Nat.mul_le_mul ha8_ge h9'
      dsimp [a9]; omega
    have hcond10 : 20 * (p10 + 1) ≤ SA9 + 1 := by
      have h10p : p10 ≤ p10 ^ e10 := hpow_ge p10 e10 p10 (by omega) (le_refl _) he10
      have hmul : a9 * p10 < LIM := by
        have : a9 * p10 ≤ n := by
          calc a9 * p10 ≤ a9 * p10 ^ e10 := Nat.mul_le_mul_left _ h10p
            _ = n := rfl
        omega
      have h1 : 106743 * 20 * (p10 + 1) * a9 ≤ 86773 * a9 * a9 := by
        have hstep : 106743 * 20 * (LIM + a9) ≤ 86773 * a9 * a9 := by clear * - ha9_ge; nlinarith
        clear * - hstep hmul; nlinarith
      have h2 : 106743 * 20 * (p10 + 1) ≤ 86773 * a9 :=
        Nat.le_of_mul_le_mul_right h1 (by omega : 0 < a9)
      omega
    have ha9_ne : a9 ≠ 0 := by omega
    have hcop10 : a9.Coprime p10 := by
      dsimp [a9, a8, a7, a6, a5]
      exact (((((((((by decide : (3 : ℕ).Prime).coprime_iff_not_dvd.mpr (fun h => by rcases hp10.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega)).mul_left
        (cop_lt (by decide) hp10 (by omega) e2)).mul_left (cop_lt (by decide) hp10 (by omega) e3)).mul_left
        (cop_lt (by decide) hp10 (by omega) e4)).mul_left (cop_lt (by decide) hp10 (by omega) e5)).mul_left
        (cop_lt hp6 hp10 (by omega) e6)).mul_left (cop_lt hp7 hp10 (by omega) e7)).mul_left
        (cop_lt hp8 hp10 (by omega) e8)).mul_left (cop_lt hp9 hp10 (by omega) e9)
    have hcov10 := lift_prime_pow ha9_ne hp10 hcop10 (by decide) (by omega) hcond10 hcov9 e10
    set SA10 := SA9 * powSum p10 e10
    have hrat10 : 86773 * n ≤ 106743 * SA10 := by
      have hn_eq : n = a9 * p10 ^ e10 := rfl
      rw [hn_eq]
      calc 86773 * (a9 * p10 ^ e10) = (86773 * a9) * p10 ^ e10 := by ring
        _ ≤ (106743 * SA9) * p10 ^ e10 := Nat.mul_le_mul_right _ hrat9
        _ ≤ (106743 * SA9) * powSum p10 e10 := Nat.mul_le_mul_left _ (pow_le_powSum p10 e10)
        _ = 106743 * (SA9 * powSum p10 e10) := by ring
    have hE_le : E ≤ SA10 := by omega
    have hcov_n : Covers n 20 SA10 := hcov10
    rcases hcov_n E hE_big hE_le with ⟨T, hTsub, hTsum⟩
    exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hTsub hTsum
  · push Not at hE_big
    by_cases hE_gap : E = 2 ∨ E = 6
    · have hsig_E : sigma 1 n = 2 * n + E := by dsimp [E]; omega
      have dvd_pow_of : ∀ {q e : ℕ}, 1 ≤ e → q ^ e ∣ n → q ∣ n := fun heq hdvd =>
        dvd_trans (dvd_pow_self _ (by omega)) hdvd
      have h3_dvd_n : 3 ∣ n := ⟨7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have h7_dvd_n : 7 ∣ n := dvd_pow_of he2 ⟨3 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have h13_dvd_n : 13 ∣ n := dvd_pow_of he3 ⟨3 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have h17_dvd_n : 17 ∣ n := dvd_pow_of he4 ⟨3 * 7 ^ e2 * 13 ^ e3 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have h23_dvd_n : 23 ∣ n := dvd_pow_of he5 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have hp6_dvd_n : p6 ∣ n := dvd_pow_of he6 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have hp7_dvd_n : p7 ∣ n := dvd_pow_of he7 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have hp8_dvd_n : p8 ∣ n := dvd_pow_of he8 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p9 ^ e9 * p10 ^ e10, by dsimp [n]; ring⟩
      have hp9_dvd_n : p9 ∣ n := dvd_pow_of he9 ⟨3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p10 ^ e10, by dsimp [n]; ring⟩
      have hE_rng : 0 < E ∧ E ≤ 6 := by rcases hE_gap with h | h <;> rw [h] <;> decide
      have hnd_7_sig : ¬ 7 ∣ sigma 1 n := not_dvd_sigma_of_E h7_dvd_n (by rcases hE_gap with h | h <;> rw [h] <;> decide) hsig_E
      have he3_ge2 : 2 ≤ e3 := by
        by_contra! hlt
        have he3_1 : e3 = 1 := by clear * - he3 hlt; omega
        apply hnd_7_sig
        rw [hsig_n, he3_1]
        have h7_13 : 7 ∣ powSum 13 1 := powSum_13_dvd_7_of_odd (by decide)
        rcases h7_13 with ⟨k, hk⟩
        rw [hk]
        exact ⟨k * (4 * powSum 7 e2 * powSum 17 e4 * powSum 23 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10), by ring⟩
      have hnd_13_sig : ¬ 13 ∣ sigma 1 n := not_dvd_sigma_of_E h13_dvd_n (by rcases hE_gap with h | h <;> rw [h] <;> decide) hsig_E
      have hnd_17_sig : ¬ 17 ∣ sigma 1 n := not_dvd_sigma_of_E h17_dvd_n (by rcases hE_gap with h | h <;> rw [h] <;> decide) hsig_E
      have hnd_23_sig : ¬ 23 ∣ sigma 1 n := not_dvd_sigma_of_E h23_dvd_n (by rcases hE_gap with h | h <;> rw [h] <;> decide) hsig_E
      have hnd_p6_sig : ¬ p6 ∣ sigma 1 n := not_dvd_sigma_of_E hp6_dvd_n (fun h => by have := Nat.le_of_dvd hE_rng.1 h; clear * - this hE_rng hp6_31; omega) hsig_E
      have hnd_p7_sig : ¬ p7 ∣ sigma 1 n := not_dvd_sigma_of_E hp7_dvd_n (fun h => by have := Nat.le_of_dvd hE_rng.1 h; clear * - this hE_rng hp7_lo; omega) hsig_E
      have hnd_p8_sig : ¬ p8 ∣ sigma 1 n := not_dvd_sigma_of_E hp8_dvd_n (fun h => by have := Nat.le_of_dvd hE_rng.1 h; clear * - this hE_rng hp8_lo; omega) hsig_E
      have hnd_p9_sig : ¬ p9 ∣ sigma 1 n := not_dvd_sigma_of_E hp9_dvd_n (fun h => by have := Nat.le_of_dvd hE_rng.1 h; clear * - this hE_rng hp9_lo; omega) hsig_E
      rw [hsig_n] at hsig_E hnd_7_sig hnd_13_sig hnd_17_sig hnd_23_sig hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig
      rcases hE_gap with hE2 | hE6
      · rw [hE2] at hsig_E
        have hnd_3_sig : ¬ 3 ∣ sigma 1 n := not_dvd_sigma_of_E (E := 2) h3_dvd_n (by decide) (by rw [hsig_n]; exact hsig_E)
        rw [hsig_n] at hnd_3_sig
        exact checkAll_C2_sound (E := 2) (f3 := true) (lo1 := 31) (hi1 := 72) (lo2 := 37) (hi2 := 117)
          (by decide) he2 he3_ge2 he4 he5 hp6 hp6_31 hp6_hi he6 hp6_31 hp7 hp7_lo hp7_hi h67 he7
          hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10 hp7_lo hp8_lo hp9_lo hp10_lo hn_lt hsig_E hdef
          (fun _ => hnd_3_sig) hnd_7_sig hnd_13_sig hnd_17_sig hnd_23_sig
          hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C2_E2
      · rw [hE6] at hsig_E
        by_cases hp6_eq31 : p6 = 31
        · by_cases hp7_37 : p7 ≤ 37
          · exact checkAll_C2_sound (E := 6) (f3 := false) (lo1 := 31) (hi1 := 31) (lo2 := 37) (hi2 := 37)
              (by decide) he2 he3_ge2 he4 he5 hp6 (le_of_eq hp6_eq31.symm) (le_of_eq hp6_eq31) he6 hp6_31 hp7 hp7_lo hp7_37 h67 he7
              hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10 hp7_lo hp8_lo hp9_lo hp10_lo hn_lt hsig_E hdef
              (fun h => by simp at h) hnd_7_sig hnd_13_sig hnd_17_sig hnd_23_sig
              hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C2_E6_a
          · by_cases hp7_43 : p7 ≤ 43
            · exact checkAll_C2_sound (E := 6) (f3 := false) (lo1 := 31) (hi1 := 31) (lo2 := 38) (hi2 := 43)
                (by decide) he2 he3_ge2 he4 he5 hp6 (le_of_eq hp6_eq31.symm) (le_of_eq hp6_eq31) he6 hp6_31 hp7 (by clear * - hp7_37; omega) hp7_43 h67 he7
                hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10 hp7_lo hp8_lo hp9_lo hp10_lo hn_lt hsig_E hdef
                (fun h => by simp at h) hnd_7_sig hnd_13_sig hnd_17_sig hnd_23_sig
                hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C2_E6_b
            · by_cases hp7_53 : p7 ≤ 53
              · exact checkAll_C2_sound (E := 6) (f3 := false) (lo1 := 31) (hi1 := 31) (lo2 := 44) (hi2 := 53)
                  (by decide) he2 he3_ge2 he4 he5 hp6 (le_of_eq hp6_eq31.symm) (le_of_eq hp6_eq31) he6 hp6_31 hp7 (by clear * - hp7_43; omega) hp7_53 h67 he7
                  hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10 hp7_lo hp8_lo hp9_lo hp10_lo hn_lt hsig_E hdef
                  (fun h => by simp at h) hnd_7_sig hnd_13_sig hnd_17_sig hnd_23_sig
                  hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C2_E6_c
              · exact checkAll_C2_sound (E := 6) (f3 := false) (lo1 := 31) (hi1 := 31) (lo2 := 54) (hi2 := 117)
                  (by decide) he2 he3_ge2 he4 he5 hp6 (le_of_eq hp6_eq31.symm) (le_of_eq hp6_eq31) he6 hp6_31 hp7 (by clear * - hp7_53; omega) hp7_hi h67 he7
                  hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10 hp7_lo hp8_lo hp9_lo hp10_lo hn_lt hsig_E hdef
                  (fun h => by simp at h) hnd_7_sig hnd_13_sig hnd_17_sig hnd_23_sig
                  hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C2_E6_d
        · by_cases hp6_37 : p6 ≤ 37
          · exact checkAll_C2_sound (E := 6) (f3 := false) (lo1 := 32) (hi1 := 37) (lo2 := 37) (hi2 := 117)
              (by decide) he2 he3_ge2 he4 he5 hp6 (by clear * - hp6_31 hp6_eq31; omega) hp6_37 he6 hp6_31 hp7 hp7_lo hp7_hi h67 he7
              hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10 hp7_lo hp8_lo hp9_lo hp10_lo hn_lt hsig_E hdef
              (fun h => by simp at h) hnd_7_sig hnd_13_sig hnd_17_sig hnd_23_sig
              hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C2_E6_e
          · exact checkAll_C2_sound (E := 6) (f3 := false) (lo1 := 38) (hi1 := 72) (lo2 := 37) (hi2 := 117)
              (by decide) he2 he3_ge2 he4 he5 hp6 (by clear * - hp6_37; omega) hp6_hi he6 hp6_31 hp7 hp7_lo hp7_hi h67 he7
              hp8 hp8_hi h78 he8 hp9 h89 he9 hp10 h910 he10 hp7_lo hp8_lo hp9_lo hp10_lo hn_lt hsig_E hdef
              (fun h => by simp at h) hnd_7_sig hnd_13_sig hnd_17_sig hnd_23_sig
              hnd_p6_sig hnd_p7_sig hnd_p8_sig hnd_p9_sig ok_C2_E6_f
    · apply hnot_pp
      push Not at hE_gap
      rcases small_C2 hE_big hE_mod4 hE_gap.1 hE_gap.2 with ⟨T, hTsub, hTsum⟩
      have hdvd_106743 : 106743 ∣ n := by
        have h7 : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by conv_lhs => rw [show e2 = (e2 - 1) + 1 by omega, pow_succ']
        have h13 : 13 ^ e3 = 13 * 13 ^ (e3 - 1) := by conv_lhs => rw [show e3 = (e3 - 1) + 1 by omega, pow_succ']
        have h17 : 17 ^ e4 = 17 * 17 ^ (e4 - 1) := by conv_lhs => rw [show e4 = (e4 - 1) + 1 by omega, pow_succ']
        have h23 : 23 ^ e5 = 23 * 23 ^ (e5 - 1) := by conv_lhs => rw [show e5 = (e5 - 1) + 1 by omega, pow_succ']
        refine ⟨7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1) * 23 ^ (e5 - 1) * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, ?_⟩
        dsimp [n]; rw [h7, h13, h17, h23]; ring
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T
        (hTsub.trans (Nat.divisors_subset_of_dvd (by omega) hdvd_106743)) hTsum

end OMA.Erdos470_3_1_7_13_17_H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  constructor
  · intro xs ys ⟨hfor, hfold, hlen⟩ _ hn_lt hweird hdef
    rcases xs with _ | ⟨⟨p1, e1⟩, xs1⟩; · simp at hfor
    rcases xs1 with _ | ⟨⟨p2, e2⟩, xs2⟩; · simp at hfor
    rcases xs2 with _ | ⟨⟨p3, e3⟩, xs3⟩; · simp at hfor
    rcases xs3 with _ | ⟨⟨p4, e4⟩, xs4⟩; · simp at hfor
    rcases xs4 with _ | ⟨_, _⟩; swap; · simp at hfor
    rcases ys with _ | ⟨⟨p5, e5⟩, ys1⟩; · simp at hlen
    rcases ys1 with _ | ⟨⟨p6, e6⟩, ys2⟩; · simp at hlen
    rcases ys2 with _ | ⟨⟨p7, e7⟩, ys3⟩; · simp at hlen
    rcases ys3 with _ | ⟨⟨p8, e8⟩, ys4⟩; · simp at hlen
    rcases ys4 with _ | ⟨⟨p9, e9⟩, ys5⟩; · simp at hlen
    rcases ys5 with _ | ⟨⟨p10, e10⟩, ys6⟩; · simp at hlen
    rcases ys6 with _ | ⟨_, _⟩; swap; · simp at hlen
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hfor
    rcases hfor with ⟨⟨_, hp1_eq, _, he1_eq⟩, ⟨_, hp2_eq, he2, _⟩, ⟨_, hp3_eq, he3, _⟩, ⟨_, hp4_eq, he4, _⟩⟩
    have he1_1 : e1 = 1 := (he1_eq trivial).symm
    subst hp1_eq hp2_eq hp3_eq hp4_eq he1_1
    simp only [List.foldr] at hfold
    rcases hfold with ⟨hp5_25, _, hp5, hp5_odd, he5, hp6_lo, _, hp6, hp6_odd, he6,
      hp7_lo, _, hp7, hp7_odd, he7, hp8_lo, _, hp8, hp8_odd, he8,
      hp9_lo, _, hp9, hp9_odd, he9, hp10_lo, _, hp10, hp10_odd, he10, _⟩
    have hprod : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
        ([(3, 1), (7, e2), (13, e3), (17, e4)] ++ [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)])).prod =
        3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
      simp [List.map, List.prod_cons]; ring
    rw [hprod] at hn_lt hweird hdef
    exact OMA.Erdos470_3_1_7_13_17_H2.solve_C1 he2 he3 he4
      hp5 hp5_odd he5 hp5_25 hp6 hp6_odd he6 hp6_lo hp7 hp7_odd he7 hp7_lo
      hp8 hp8_odd he8 hp8_lo hp9 hp9_odd he9 hp9_lo hp10 hp10_odd he10 hp10_lo
      hn_lt hweird hdef
  · intro xs ys ⟨hfor, hfold, hlen⟩ _ hn_lt hweird hdef
    rcases xs with _ | ⟨⟨p1, e1⟩, xs1⟩; · simp at hfor
    rcases xs1 with _ | ⟨⟨p2, e2⟩, xs2⟩; · simp at hfor
    rcases xs2 with _ | ⟨⟨p3, e3⟩, xs3⟩; · simp at hfor
    rcases xs3 with _ | ⟨⟨p4, e4⟩, xs4⟩; · simp at hfor
    rcases xs4 with _ | ⟨⟨p5, e5⟩, xs5⟩; · simp at hfor
    rcases xs5 with _ | ⟨_, _⟩; swap; · simp at hfor
    rcases ys with _ | ⟨⟨p6, e6⟩, ys1⟩; · simp at hlen
    rcases ys1 with _ | ⟨⟨p7, e7⟩, ys2⟩; · simp at hlen
    rcases ys2 with _ | ⟨⟨p8, e8⟩, ys3⟩; · simp at hlen
    rcases ys3 with _ | ⟨⟨p9, e9⟩, ys4⟩; · simp at hlen
    rcases ys4 with _ | ⟨⟨p10, e10⟩, ys5⟩; · simp at hlen
    rcases ys5 with _ | ⟨_, _⟩; swap; · simp at hlen
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hfor
    rcases hfor with ⟨⟨_, hp1_eq, _, he1_eq⟩, ⟨_, hp2_eq, he2, _⟩, ⟨_, hp3_eq, he3, _⟩, ⟨_, hp4_eq, he4, _⟩, ⟨_, hp5_eq, he5, _⟩⟩
    have he1_1 : e1 = 1 := (he1_eq trivial).symm
    subst hp1_eq hp2_eq hp3_eq hp4_eq hp5_eq he1_1
    simp only [List.foldr] at hfold
    rcases hfold with ⟨hp6_31, _, hp6, hp6_odd, he6, hp7_lo, _, hp7, hp7_odd, he7,
      hp8_lo, _, hp8, hp8_odd, he8, hp9_lo, _, hp9, hp9_odd, he9, hp10_lo, _, hp10, hp10_odd, he10, _⟩
    have hprod : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
        ([(3, 1), (7, e2), (13, e3), (17, e4), (23, e5)] ++ [(p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)])).prod =
        3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
      simp [List.map, List.prod_cons]; ring
    rw [hprod] at hn_lt hweird hdef
    exact OMA.Erdos470_3_1_7_13_17_H2.solve_C2 he2 he3 he4 he5
      hp6 hp6_odd he6 hp6_31 hp7 hp7_odd he7 hp7_lo hp8 hp8_odd he8 hp8_lo
      hp9 hp9_odd he9 hp9_lo hp10 hp10_odd he10 hp10_lo
      hn_lt hweird hdef
