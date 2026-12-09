import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1:
Algebraic subset-sum covering proof for the slice 1411 <= p6 < 1461.
-/

open Finset Nat ArithmeticFunction

namespace OMA_Erdos470_1321_1411_1461

-- ============================================================
-- 1. Basic sigma and subset-sum helpers
-- ============================================================

private def IsSubsetSum (m s : ℕ) : Prop :=
  ∃ t ⊆ m.divisors, t.sum id = s

private lemma isSubsetSum_zero (m : ℕ) : IsSubsetSum m 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma isSubsetSum_mono {a b s : ℕ} (hab : a ∣ b) (hb : b ≠ 0) (hs : IsSubsetSum a s) :
    IsSubsetSum b s := by
  rcases hs with ⟨t, ht, hsum⟩
  exact ⟨t, ht.trans (Nat.divisors_subset_of_dvd hb hab), hsum⟩

private lemma isSubsetSum_step_prime_pow {A p e u v : ℕ}
    (hcop : Nat.Coprime A p) (hA : A ≠ 0) (hp : 2 ≤ p)
    (hu : IsSubsetSum A u) (hv : IsSubsetSum (A * p ^ e) v) :
    IsSubsetSum (A * p ^ (e + 1)) (u + p * v) := by
  rcases hu with ⟨t1, ht1, hs1⟩
  rcases hv with ⟨t2, ht2, hs2⟩
  have hp0 : p ≠ 0 := by omega
  have hdisj : Disjoint t1 (t2.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, _, rfl⟩
    have hxdvd : y * p ∣ A := (Nat.mem_divisors.mp (ht1 hx1)).1
    have hpdvd : p ∣ A := dvd_trans (dvd_mul_left p y) hxdvd
    have hp1 : p ∣ 1 := by
      have hgcd : Nat.gcd A p = 1 := hcop
      rw [← hgcd]
      exact Nat.dvd_gcd hpdvd dvd_rfl
    have := Nat.le_of_dvd Nat.one_pos hp1
    omega
  refine ⟨t1 ∪ t2.image (· * p), ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_union] at hx
    have hne : A * p ^ (e + 1) ≠ 0 := mul_ne_zero hA (pow_ne_zero _ hp0)
    rw [Nat.mem_divisors]
    rcases hx with hx1 | hx2
    · exact ⟨dvd_trans (Nat.mem_divisors.mp (ht1 hx1)).1 (dvd_mul_right A _), hne⟩
    · rw [Finset.mem_image] at hx2
      rcases hx2 with ⟨y, hy, rfl⟩
      have hydvd : y ∣ A * p ^ e := (Nat.mem_divisors.mp (ht2 hy)).1
      refine ⟨?_, hne⟩
      rw [pow_succ, ← mul_assoc]
      exact mul_dvd_mul_right hydvd p
  · rw [Finset.sum_union hdisj, hs1, Finset.sum_image]
    · have himg : t2.sum (fun x => id (x * p)) = p * t2.sum id := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [mul_comm]
      rw [himg, hs2]
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_right (by omega) hxy

private lemma isSubsetSum_coprime_step {A p u v : ℕ}
    (hcop : Nat.Coprime A p) (hA : A ≠ 0) (hp : 2 ≤ p)
    (hu : IsSubsetSum A u) (hv : IsSubsetSum A v) :
    IsSubsetSum (A * p) (u + p * v) := by
  have h := isSubsetSum_step_prime_pow (e := 0) hcop hA hp hu (by simpa using hv)
  simpa using h

private lemma lift_coprime_pow {A p e L R : ℕ}
    (hcop : Nat.Coprime A p) (hA : A ≠ 0) (hp : 2 ≤ p)
    (hL : 1 ≤ L) (hgap : p * L + L ≤ R + 1)
    (hcov : ∀ x, L ≤ x → x ≤ R → IsSubsetSum A x) :
    ∀ x, L ≤ x → x ≤ R * p ^ e → IsSubsetSum (A * p ^ e) x := by
  induction e with
  | zero =>
    intro x hx1 hx2
    simpa using hcov x hx1 (by simpa using hx2)
  | succ e ih =>
    intro x hx1 hx2
    have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
    have hRe_ge_R : R ≤ R * p ^ e := Nat.le_mul_of_pos_right R hpe_pos
    by_cases hxR : x ≤ R
    · have h0 := isSubsetSum_step_prime_pow hcop hA hp (hcov x hx1 hxR) (isSubsetSum_zero (A * p ^ e))
      simpa using h0
    · set Re := R * p ^ e
      set q := (x - L) / p
      by_cases hq : q ≤ Re
      · have hqL : L ≤ q := by
          have : p * L ≤ x - L := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact this)
        set u := x - p * q
        have hmul : p * q ≤ x - L := by
          have := Nat.div_mul_le_self (x - L) p
          rw [mul_comm] at this
          exact this
        have hu1 : L ≤ u := by omega
        have hu2 : u ≤ R := by
          have hmod : x - L < p * q + p := by
            have := Nat.lt_div_mul_add (a := x - L) (b := p) (by omega)
            rw [mul_comm] at this
            exact this
          have hp_le : L + p ≤ R + 1 := by
            have : p ≤ p * L := Nat.le_mul_of_pos_right p hL
            omega
          omega
        have hsum : u + p * q = x := by omega
        have hstep := isSubsetSum_step_prime_pow hcop hA hp (hcov u hu1 hu2) (ih q hqL hq)
        rwa [hsum] at hstep
      · have hqgt : Re + 1 ≤ q := by omega
        have hmul_le : p * (Re + 1) ≤ x - L := by
          have h1 := (Nat.le_div_iff_mul_le (by omega)).mp hqgt
          rw [mul_comm] at h1
          exact h1
        have hx2' : x ≤ p * Re := by
          have : R * p ^ (e + 1) = p * Re := by rw [pow_succ]; ring
          omega
        have : p * Re + p ≤ x - L := by linarith
        omega

private lemma sigma_prime_pow_mul_sub_one_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : 1 ≤ p := hp.pos
  have hsum : (∑ k ∈ range (e + 1), p ^ k) * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ e ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc]
      have hterm : p ^ (e + 1) * (p - 1) + p ^ (e + 1) = p ^ (e + 1 + 1) := by
        have hmul : p ^ (e + 1) * (p - 1) + p ^ (e + 1) * 1 = p ^ (e + 1) * p := by
          rw [← mul_add, Nat.sub_add_cancel hp1]
        rw [mul_one] at hmul
        rw [hmul, ← pow_succ]
      omega
  rw [_root_.pow_succ'] at hsum
  omega

private lemma sigma_eq_properSum_add_self (n : ℕ) :
    sigma 1 n = n.properDivisors.sum id + n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    rfl

private lemma pseudoperfect_of_isSubsetSum_excess {n : ℕ}
    (hab : 2 * n < sigma 1 n) (hElt : sigma 1 n - 2 * n < n)
    (hss : IsSubsetSum n (sigma 1 n - 2 * n)) : n.Pseudoperfect := by
  rcases hss with ⟨t, ht_div, ht_sum⟩
  have hnot_mem : n ∉ t := by
    intro hmem
    have hle : n ≤ t.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    omega
  have ht_prop : t ⊆ n.properDivisors := by
    intro x hx
    have hxd := Nat.mem_divisors.mp (ht_div hx)
    rw [Nat.mem_properDivisors]
    refine ⟨hxd.1, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hxd.2) hxd.1) ?_⟩
    intro hxn
    subst hxn
    exact hnot_mem hx
  refine ⟨by omega, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff (f := id) ht_prop
  have hsig := sigma_eq_properSum_add_self n
  simp only [id_eq] at hadd ht_sum hsig
  omega

-- ============================================================
-- 2. Bitmask subset-sum table for 1155 = 3 * 5 * 7 * 11
-- ============================================================

private def divs1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def maskFrom : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := maskFrom ds
    m ||| (m <<< d)

private def mask1155 : ℕ := maskFrom divs1155

private def checkMaskLoop (m : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let cond := k ≤ 1 || (3 ≤ k && k ≤ 1146) || (1158 ≤ k && k ≤ 2301) || k % 12 == 6
    (!cond || m.testBit k) && checkMaskLoop m k

private lemma checkMaskLoop_true : checkMaskLoop mask1155 2305 = true := by
  decide +kernel

private lemma checkMaskLoop_sound (m : ℕ) :
    ∀ n, checkMaskLoop m n = true →
      ∀ k < n, (k ≤ 1 ∨ (3 ≤ k ∧ k ≤ 1146) ∨ (1158 ≤ k ∧ k ≤ 2301) ∨ k % 12 = 6) →
        m.testBit k = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk hcond
    unfold checkMaskLoop at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt hcond
    · have h1 := h.1
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hfalse | hbit
      · exfalso
        rcases hcond with c1 | ⟨c2, c3⟩ | ⟨c4, c5⟩ | c6
        · simp [c1] at hfalse
        · simp [c2, c3] at hfalse
        · simp [c4, c5] at hfalse
        · simp [c6] at hfalse
      · exact hbit

private lemma maskFrom_sound (ds : List ℕ) (hnd : ds.Nodup) :
    ∀ x, (maskFrom ds).testBit x = true →
      ∃ t : Finset ℕ, (∀ y ∈ t, y ∈ ds) ∧ t.sum id = x := by
  induction ds with
  | nil =>
    intro x hx
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k =>
        exfalso
        have hfalse : (maskFrom []).testBit (k + 1) = false := by
          simp [maskFrom, Nat.testBit_succ]
        rw [hfalse] at hx
        exact Bool.false_ne_true hx
    subst hx0
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    intro x hx
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_not, hnd_ds⟩
    simp only [maskFrom, Nat.testBit_or, Bool.or_eq_true] at hx
    rcases hx with hleft | hright
    · rcases ih hnd_ds x hleft with ⟨t, ht, hs⟩
      exact ⟨t, fun y hy => List.mem_cons_of_mem d (ht y hy), hs⟩
    · rw [Nat.testBit_shiftLeft] at hright
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hright
      rcases hright with ⟨hge, hsub⟩
      rcases ih hnd_ds (x - d) hsub with ⟨t, ht, hs⟩
      have hd_not_t : d ∉ t := fun hmem => hd_not (ht d hmem)
      refine ⟨insert d t, ?_, ?_⟩
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hyt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem d (ht y hyt)
      · rw [Finset.sum_insert hd_not_t, hs]
        simp only [id_eq]
        omega

private lemma divs1155_nodup : divs1155.Nodup := by decide

private lemma divs1155_dvd : ∀ y ∈ divs1155, y ∣ 1155 := by decide

private lemma divs1155_sub : ∀ y ∈ divs1155, y ∈ (1155 : ℕ).divisors :=
  fun y hy => Nat.mem_divisors.mpr ⟨divs1155_dvd y hy, by decide⟩

private lemma isSubsetSum_1155 {x : ℕ} (hx : x ≤ 2304)
    (hcond : x ≤ 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301) ∨ x % 12 = 6) :
    IsSubsetSum 1155 x := by
  have hbit : mask1155.testBit x = true :=
    checkMaskLoop_sound mask1155 2305 checkMaskLoop_true x (by omega) hcond
  rcases maskFrom_sound divs1155 divs1155_nodup x hbit with ⟨t, ht, hsum⟩
  exact ⟨t, fun y hy => divs1155_sub y (ht y hy), hsum⟩

-- ============================================================
-- 3. Algebraic covering for 1155 * 1321 * p6 (1411 ≤ p6 ≤ 1460)
-- ============================================================

private def HasABC (p6 x : ℕ) : Prop :=
  ∃ a b c, IsSubsetSum 1155 a ∧ IsSubsetSum 1155 b ∧ IsSubsetSum 1155 c ∧
    a + 1321 * b + p6 * c = x

private lemma isSubsetSum_1155_1321_p6_comb {p6 a b c d : ℕ}
    (hp6 : p6.Prime) (hp6_lo : 1411 ≤ p6)
    (ha : IsSubsetSum 1155 a) (hb : IsSubsetSum 1155 b)
    (hc : IsSubsetSum 1155 c) (hd : IsSubsetSum 1155 d) :
    IsSubsetSum (1155 * 1321 * p6) (a + 1321 * b + p6 * c + 1321 * p6 * d) := by
  have hcop1 : Nat.Coprime 1155 1321 := by decide
  have hcop2 : Nat.Coprime (1155 * 1321) p6 := by
    rw [Nat.coprime_comm]
    refine hp6.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hle : p6 ≤ 1155 ∨ p6 ≤ 1321 := by
      rcases hp6.dvd_mul.mp hdvd with h1 | h2
      · exact Or.inl (Nat.le_of_dvd (by decide) h1)
      · exact Or.inr (Nat.le_of_dvd (by decide) h2)
    omega
  have hu := isSubsetSum_coprime_step hcop1 (by decide) (by decide) ha hb
  have hv := isSubsetSum_coprime_step hcop1 (by decide) (by decide) hc hd
  have hstep := isSubsetSum_coprime_step hcop2 (by decide) (by omega) hu hv
  have heq : a + 1321 * b + p6 * (c + 1321 * d) = a + 1321 * b + p6 * c + 1321 * p6 * d := by ring
  rwa [heq] at hstep

private lemma hasABC_region {p6 c0 lo hi x : ℕ}
    (hp6_lo : 1411 ≤ p6) (hp6_hi : p6 ≤ 1460)
    (hc0 : IsSubsetSum 1155 c0) (hc1 : IsSubsetSum 1155 (c0 + 1))
    (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hsub : (c0 + 1) * p6 ≤ lo)
    (hb_ok : ∀ b, (lo - (c0 + 1) * p6) / 1321 ≤ b → b ≤ (hi - c0 * p6) / 1321 →
      IsSubsetSum 1155 b) :
    HasABC p6 x := by
  set rem0 := x - c0 * p6
  set b0 := rem0 / 1321
  set a0 := rem0 % 1321
  have hrem0_le : rem0 ≤ hi - c0 * p6 := by omega
  have hrem0_ge : lo - (c0 + 1) * p6 ≤ rem0 := by
    have : (c0 + 1) * p6 = c0 * p6 + p6 := by ring
    omega
  by_cases ha0_ok : a0 ≠ 2 ∧ ¬ (1147 ≤ a0 ∧ a0 ≤ 1157)
  · have ha0_S : IsSubsetSum 1155 a0 := isSubsetSum_1155 (by omega) (by omega)
    have hb0_S : IsSubsetSum 1155 b0 :=
      hb_ok b0 (Nat.div_le_div_right hrem0_ge) (Nat.div_le_div_right hrem0_le)
    have hsum : a0 + 1321 * b0 + p6 * c0 = x := by
      have hdiv : a0 + 1321 * b0 = rem0 := by
        have := Nat.div_add_mod rem0 1321
        omega
      have hc0_le : c0 * p6 ≤ x := by nlinarith
      have hcomm : p6 * c0 = c0 * p6 := mul_comm p6 c0
      dsimp only [rem0] at hdiv
      omega
    exact ⟨a0, b0, c0, ha0_S, hb0_S, hc0, hsum⟩
  · set rem1 := x - (c0 + 1) * p6
    set b1 := rem1 / 1321
    set a1 := rem1 % 1321
    have hrem1_ge : lo - (c0 + 1) * p6 ≤ rem1 := by omega
    have hrem1_le : rem1 ≤ hi - c0 * p6 := by
      have : (c0 + 1) * p6 = c0 * p6 + p6 := by ring
      omega
    have hrel : rem0 = rem1 + p6 := by
      have : (c0 + 1) * p6 = c0 * p6 + p6 := by ring
      omega
    have ha1_ok : a1 ≠ 2 ∧ ¬ (1147 ≤ a1 ∧ a1 ≤ 1157) := by
      have hmod0 : rem0 = 1321 * b0 + a0 := by
        have := Nat.div_add_mod rem0 1321; omega
      have hmod1 : rem1 = 1321 * b1 + a1 := by
        have := Nat.div_add_mod rem1 1321; omega
      have ha0_lt : a0 < 1321 := Nat.mod_lt _ (by decide)
      have ha1_lt : a1 < 1321 := Nat.mod_lt _ (by decide)
      omega
    have ha1_S : IsSubsetSum 1155 a1 := isSubsetSum_1155 (by omega) (by omega)
    have hb1_S : IsSubsetSum 1155 b1 :=
      hb_ok b1 (Nat.div_le_div_right hrem1_ge) (Nat.div_le_div_right hrem1_le)
    have hsum : a1 + 1321 * b1 + p6 * (c0 + 1) = x := by
      have hdiv : a1 + 1321 * b1 = rem1 := by
        have := Nat.div_add_mod rem1 1321
        omega
      have hc1_le : (c0 + 1) * p6 ≤ x := by omega
      have hcomm : p6 * (c0 + 1) = (c0 + 1) * p6 := mul_comm p6 (c0 + 1)
      dsimp only [rem1] at hdiv
      omega
    exact ⟨a1, b1, c0 + 1, ha1_S, hb1_S, hc1, hsum⟩

private lemma hasABC_base {p6 x : ℕ}
    (hp6_lo : 1411 ≤ p6) (hp6_hi : p6 ≤ 1460)
    (hx1 : 4000 ≤ x) (hx2 : x ≤ 5800000) :
    HasABC p6 x := by
  by_cases h1 : x ≤ 6500
  · set b0 := x / 1321
    set a0 := x % 1321
    have ha0_lt : a0 < 1321 := Nat.mod_lt _ (by decide)
    have hdiv0 : 1321 * b0 + a0 = x := Nat.div_add_mod x 1321
    by_cases ha0_ok : a0 ≠ 2 ∧ ¬ (1147 ≤ a0 ∧ a0 ≤ 1157)
    · exact ⟨a0, b0, 0,
        isSubsetSum_1155 (by omega) (by omega),
        isSubsetSum_1155 (by omega) (by omega),
        isSubsetSum_zero 1155, by omega⟩
    · by_cases h5423 : 5423 ≤ x
      · set rem1 := x - p6
        set b1 := rem1 / 1321
        set a1 := rem1 % 1321
        have ha1_lt : a1 < 1321 := Nat.mod_lt _ (by decide)
        have hdiv1 : 1321 * b1 + a1 = rem1 := Nat.div_add_mod rem1 1321
        exact ⟨a1, b1, 1,
          isSubsetSum_1155 (by omega) (by omega),
          isSubsetSum_1155 (by omega) (by omega),
          isSubsetSum_1155 (by omega) (by omega), by omega⟩
      · have hx_lo : 5110 ≤ x := by omega
        exact ⟨x - 3 * p6, 0, 3,
          isSubsetSum_1155 (by omega) (by omega),
          isSubsetSum_zero 1155,
          isSubsetSum_1155 (by omega) (by omega), by omega⟩
  · by_cases h2 : x ≤ 1510000
    · exact hasABC_region (c0 := 0) (lo := 6500) (hi := 1510000)
        hp6_lo hp6_hi
        (isSubsetSum_1155 (by omega) (by omega))
        (isSubsetSum_1155 (by omega) (by omega))
        (by omega) h2 (by omega)
        (fun b hb1 hb2 => isSubsetSum_1155 (by omega) (by omega))
    · by_cases h3 : x ≤ 2800000
      · exact hasABC_region (c0 := 1000) (lo := 1510001) (hi := 2800000)
          hp6_lo hp6_hi
          (isSubsetSum_1155 (by omega) (by omega))
          (isSubsetSum_1155 (by omega) (by omega))
          (by omega) h3 (by omega)
          (fun b hb1 hb2 => isSubsetSum_1155 (by omega) (by omega))
      · by_cases h4 : x ≤ 4150000
        · exact hasABC_region (c0 := 1900) (lo := 2800001) (hi := 4150000)
            hp6_lo hp6_hi
            (isSubsetSum_1155 (by omega) (by omega))
            (isSubsetSum_1155 (by omega) (by omega))
            (by omega) h4 (by omega)
            (fun b hb1 hb2 => isSubsetSum_1155 (by omega) (by omega))
        · by_cases h5 : x ≤ 4700000
          · exact hasABC_region (c0 := 2299) (lo := 4150001) (hi := 4700000)
              hp6_lo hp6_hi
              (isSubsetSum_1155 (by omega) (by omega))
              (isSubsetSum_1155 (by omega) (by omega))
              (by omega) h5 (by omega)
              (fun b hb1 hb2 => isSubsetSum_1155 (by omega) (by omega))
          · exact hasABC_region (c0 := 2000) (lo := 4700001) (hi := 5800000)
              hp6_lo hp6_hi
              (isSubsetSum_1155 (by omega) (by omega))
              (isSubsetSum_1155 (by omega) (by omega))
              (by omega) hx2 (by omega)
              (fun b hb1 hb2 => isSubsetSum_1155 (by omega) (by omega))

private lemma isSubsetSum_1155_1321_p6_full {p6 x : ℕ}
    (hp6 : p6.Prime) (hp6_lo : 1411 ≤ p6) (hp6_hi : p6 ≤ 1460)
    (hx1 : 4000 ≤ x) (hx2 : x ≤ 1146 * (1321 * p6)) :
    IsSubsetSum (1155 * 1321 * p6) x := by
  by_cases hbase : x ≤ 5800000
  · rcases hasABC_base hp6_lo hp6_hi hx1 hbase with ⟨a, b, c, ha, hb, hc, hsum⟩
    have h := isSubsetSum_1155_1321_p6_comb hp6 hp6_lo ha hb hc (isSubsetSum_zero 1155)
    simpa [hsum] using h
  · set Q := 1321 * p6
    have hQ_lo : 1863931 ≤ Q := by dsimp only [Q]; omega
    have hQ_hi : Q ≤ 1928660 := by dsimp only [Q]; omega
    set d := (x - 4000) / Q
    have hd_lo : 3 ≤ d := by
      have : 3 * Q ≤ x - 4000 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    have hd_hi : d ≤ 1146 := by
      have hlt : x - 4000 < 1147 * Q := by dsimp only [Q] at hx2 ⊢; omega
      have hdiv := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      omega
    set rem := x - Q * d
    have hQd_le : Q * d ≤ x - 4000 := by
      have := Nat.div_mul_le_self (x - 4000) Q
      rw [mul_comm] at this
      exact this
    have hrem_lo : 4000 ≤ rem := by omega
    have hrem_hi : rem ≤ 5800000 := by
      have hlt : x - 4000 < Q * d + Q := by
        have := Nat.lt_div_mul_add (a := x - 4000) (b := Q) (by omega)
        rw [mul_comm] at this
        exact this
      omega
    rcases hasABC_base hp6_lo hp6_hi hrem_lo hrem_hi with ⟨a, b, c, ha, hb, hc, hsum⟩
    have hd_S : IsSubsetSum 1155 d := isSubsetSum_1155 (by omega) (by omega)
    have hcomb := isSubsetSum_1155_1321_p6_comb hp6 hp6_lo ha hb hc hd_S
    have htot : a + 1321 * b + p6 * c + 1321 * p6 * d = x := by
      dsimp only [rem, Q] at hsum hQd_le ⊢
      omega
    rwa [htot] at hcomb

-- ============================================================
-- 4. Small excess covering: E ≤ 4000 with E % 12 = 6
-- ============================================================

private lemma isSubsetSum_small_E {p6 p7 x : ℕ}
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_lo : 1411 ≤ p6) (hp6_hi : p6 ≤ 1460)
    (hp7_lo : p6 < p7) (hp7_hi : p7 ≤ 1763)
    (hx_hi : x ≤ 4000) (hx_mod : x % 12 = 6) :
    IsSubsetSum (1155 * 1321 * p6 * p7) x := by
  have hcop7 : Nat.Coprime (1155 * 1321 * p6) p7 := by
    rw [Nat.coprime_comm]
    refine hp7.coprime_iff_not_dvd.mpr fun hdvd => ?_
    rcases hp7.dvd_mul.mp hdvd with h1 | h2
    · rcases hp7.dvd_mul.mp h1 with h11 | h12
      · have := Nat.le_of_dvd (by decide) h11; omega
      · have := Nat.le_of_dvd (by decide) h12; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  have h1155_dvd : 1155 ∣ 1155 * 1321 * p6 * p7 := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 1155 1321) p6) p7
  have hp6_pos : 0 < p6 := by omega
  have hp7_pos : 0 < p7 := by omega
  have hne : 1155 * 1321 * p6 * p7 ≠ 0 := by positivity
  have hcop12 : 1155 * 1321 * p6 ≠ 0 := by positivity
  have h1_S : IsSubsetSum 1155 1 := isSubsetSum_1155 (by omega) (by omega)
  by_cases h2304 : x ≤ 2304
  · exact isSubsetSum_mono h1155_dvd hne (isSubsetSum_1155 h2304 (Or.inr (Or.inr (Or.inr hx_mod))))
  · by_cases h3622 : x ≤ 3622
    · by_cases hgap : 2468 ≤ x ∧ x ≤ 2478
      · have ha : IsSubsetSum 1155 (x - p6) := isSubsetSum_1155 (by omega) (by omega)
        have hcomb := isSubsetSum_1155_1321_p6_comb hp6 hp6_lo ha (isSubsetSum_zero 1155) h1_S (isSubsetSum_zero 1155)
        have hsum : x - p6 + 1321 * 0 + p6 * 1 + 1321 * p6 * 0 = x := by omega
        rw [hsum] at hcomb
        exact isSubsetSum_mono (dvd_mul_right _ p7) hne hcomb
      · have ha : IsSubsetSum 1155 (x - 1321) := isSubsetSum_1155 (by omega) (by omega)
        have hcomb := isSubsetSum_1155_1321_p6_comb hp6 hp6_lo ha h1_S (isSubsetSum_zero 1155) (isSubsetSum_zero 1155)
        have hsum : x - 1321 + 1321 * 1 + p6 * 0 + 1321 * p6 * 0 = x := by omega
        rw [hsum] at hcomb
        exact isSubsetSum_mono (dvd_mul_right _ p7) hne hcomb
    · by_cases h2301 : x - p7 ≤ 2301
      · have hu : IsSubsetSum (1155 * 1321 * p6) (x - p7) :=
          isSubsetSum_mono (dvd_mul_of_dvd_left (dvd_mul_right 1155 1321) p6) hcop12
            (isSubsetSum_1155 (by omega) (by omega))
        have hv : IsSubsetSum (1155 * 1321 * p6) 1 :=
          isSubsetSum_mono (dvd_mul_of_dvd_left (dvd_mul_right 1155 1321) p6) hcop12 h1_S
        have hstep := isSubsetSum_coprime_step hcop7 hcop12 (by omega) hu hv
        have hsum : x - p7 + p7 * 1 = x := by omega
        rwa [hsum] at hstep
      · by_cases hgap2 : 1147 ≤ x - p7 - 1321 ∧ x - p7 - 1321 ≤ 1157
        · have ha : IsSubsetSum 1155 (x - p7 - p6) := isSubsetSum_1155 (by omega) (by omega)
          have hu := isSubsetSum_1155_1321_p6_comb hp6 hp6_lo ha (isSubsetSum_zero 1155) h1_S (isSubsetSum_zero 1155)
          have hsum1 : x - p7 - p6 + 1321 * 0 + p6 * 1 + 1321 * p6 * 0 = x - p7 := by omega
          rw [hsum1] at hu
          have hv : IsSubsetSum (1155 * 1321 * p6) 1 :=
            isSubsetSum_mono (dvd_mul_of_dvd_left (dvd_mul_right 1155 1321) p6) hcop12 h1_S
          have hstep := isSubsetSum_coprime_step hcop7 hcop12 (by omega) hu hv
          have hsum2 : x - p7 + p7 * 1 = x := by omega
          rwa [hsum2] at hstep
        · have ha : IsSubsetSum 1155 (x - p7 - 1321) := isSubsetSum_1155 (by omega) (by omega)
          have hu := isSubsetSum_1155_1321_p6_comb hp6 hp6_lo ha h1_S (isSubsetSum_zero 1155) (isSubsetSum_zero 1155)
          have hsum1 : x - p7 - 1321 + 1321 * 1 + p6 * 0 + 1321 * p6 * 0 = x - p7 := by omega
          rw [hsum1] at hu
          have hv : IsSubsetSum (1155 * 1321 * p6) 1 :=
            isSubsetSum_mono (dvd_mul_of_dvd_left (dvd_mul_right 1155 1321) p6) hcop12 h1_S
          have hstep := isSubsetSum_coprime_step hcop7 hcop12 (by omega) hu hv
          have hsum2 : x - p7 + p7 * 1 = x := by omega
          rwa [hsum2] at hstep

end OMA_Erdos470_1321_1411_1461

open OMA_Erdos470_1321_1411_1461

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1461 xs ys ⟨hslots, hys_fold, hys_len⟩ hpair
  dsimp only
  intro hn_lt hweird hdef
  -- Unpack xs from List.Forall₂
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨x1, xs1, h1, hslots1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots1 with ⟨x2, xs2, h2, hslots2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots2 with ⟨x3, xs3, h3, hslots3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots3 with ⟨x4, xs4, h4, hslots4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots4 with ⟨x5, xs5, h5, hslots5, rfl⟩
  have hxs5 : xs5 = [] := List.forall₂_nil_left_iff.mp hslots5
  subst hxs5
  -- Unpack ys of length 3
  rcases ys with _ | ⟨y6, ys1⟩
  · simp at hys_len
  rcases ys1 with _ | ⟨y7, ys2⟩
  · simp at hys_len
  rcases ys2 with _ | ⟨y8, ys3⟩
  · simp at hys_len
  rcases ys3 with _ | ⟨_, _⟩
  swap
  · simp at hys_len
  rcases x1 with ⟨p1, e1⟩
  rcases x2 with ⟨p2, e2⟩
  rcases x3 with ⟨p3, e3⟩
  rcases x4 with ⟨p4, e4⟩
  rcases x5 with ⟨p5, e5⟩
  rcases y6 with ⟨p6, e6⟩
  rcases y7 with ⟨p7, e7⟩
  rcases y8 with ⟨p8, e8⟩
  dsimp only at h1 h2 h3 h4 h5 hys_fold
  have hp1 : p1 = 3 := h1.2.1.symm
  have he1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have hp2 : p2 = 5 := h2.2.1.symm
  have he2 : e2 = 1 := (h2.2.2.2 rfl).symm
  have hp3 : p3 = 7 := h3.2.1.symm
  have he3 : e3 = 1 := (h3.2.2.2 rfl).symm
  have hp4 : p4 = 11 := h4.2.1.symm
  have he4 : e4 = 1 := (h4.2.2.2 rfl).symm
  have hp5 : p5 = 1321 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst hp1; subst he1; subst hp2; subst he2; subst hp3; subst he3; subst hp4; subst he4; subst hp5
  -- Extract ys properties
  rcases hys_fold with ⟨hp6_lo, _, hp6_pr, hp6_odd, he6, hp7_lo, _, hp7_pr, hp7_odd, he7,
    hp8_lo, _, hp8_pr, hp8_odd, he8, _⟩
  -- If 1461 ≤ p6, immediately apply h1461!
  by_cases hge1461 : 1461 ≤ p6
  · exact h1461 [(3, 1), (5, 1), (7, 1), (11, 1), (1321, e5)] [(p6, e6), (p7, e7), (p8, e8)]
      ⟨hslots, ⟨hge1461, by omega, hp6_pr, hp6_odd, he6, hp7_lo, by omega, hp7_pr, hp7_odd, he7,
        hp8_lo, by omega, hp8_pr, hp8_odd, he8, trivial⟩, rfl⟩
      hpair hn_lt hweird hdef
  have hp6_hi : p6 ≤ 1460 := by omega
  -- Simplify n
  set n := (([(3, 1), (5, 1), (7, 1), (11, 1), (1321, e5)] ++ [(p6, e6), (p7, e7), (p8, e8)]).map
    fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
  have hn_eq : n = 1155 * 1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hp5_pr : Nat.Prime 1321 := by norm_num
  -- Pairwise coprimality
  have hcop_1155_5 : Nat.Coprime 1155 1321 := by decide
  have hcop_1155_6 : Nat.Coprime 1155 p6 := by
    rw [Nat.coprime_comm]
    exact hp6_pr.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hcop_1155_7 : Nat.Coprime 1155 p7 := by
    rw [Nat.coprime_comm]
    exact hp7_pr.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hcop_1155_8 : Nat.Coprime 1155 p8 := by
    rw [Nat.coprime_comm]
    exact hp8_pr.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hcop_5_6 : Nat.Coprime 1321 p6 :=
    (Nat.coprime_primes hp5_pr hp6_pr).mpr (by omega)
  have hcop_5_7 : Nat.Coprime 1321 p7 :=
    (Nat.coprime_primes hp5_pr hp7_pr).mpr (by omega)
  have hcop_5_8 : Nat.Coprime 1321 p8 :=
    (Nat.coprime_primes hp5_pr hp8_pr).mpr (by omega)
  have hcop_6_7 : Nat.Coprime p6 p7 :=
    (Nat.coprime_primes hp6_pr hp7_pr).mpr (by omega)
  have hcop_6_8 : Nat.Coprime p6 p8 :=
    (Nat.coprime_primes hp6_pr hp8_pr).mpr (by omega)
  have hcop_7_8 : Nat.Coprime p7 p8 :=
    (Nat.coprime_primes hp7_pr hp8_pr).mpr (by omega)
  -- Multiplicativity of sigma 1 on n
  have hsig_1155 : sigma 1 1155 = 2304 := by decide +kernel
  have hsig_n : sigma 1 n =
      2304 * sigma 1 (1321 ^ e5) * sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) := by
    rw [hn_eq]
    have hc1 : Nat.Coprime (1155 * 1321 ^ e5 * p6 ^ e6 * p7 ^ e7) (p8 ^ e8) :=
      (((hcop_1155_8.pow_right e8).mul_left (hcop_5_8.pow e5 e8)).mul_left
        (hcop_6_8.pow e6 e8)).mul_left (hcop_7_8.pow e7 e8)
    have hc2 : Nat.Coprime (1155 * 1321 ^ e5 * p6 ^ e6) (p7 ^ e7) :=
      ((hcop_1155_7.pow_right e7).mul_left (hcop_5_7.pow e5 e7)).mul_left (hcop_6_7.pow e6 e7)
    have hc3 : Nat.Coprime (1155 * 1321 ^ e5) (p6 ^ e6) :=
      (hcop_1155_6.pow_right e6).mul_left (hcop_5_6.pow e5 e6)
    have hc4 : Nat.Coprime 1155 (1321 ^ e5) := hcop_1155_5.pow_right e5
    rw [isMultiplicative_sigma.map_mul_of_coprime hc1,
        isMultiplicative_sigma.map_mul_of_coprime hc2,
        isMultiplicative_sigma.map_mul_of_coprime hc3,
        isMultiplicative_sigma.map_mul_of_coprime hc4, hsig_1155]
  -- Extract abundancy and non-pseudoperfectness from hweird
  have hab_n : 2 * n < sigma 1 n := by
    have hab : n.Abundant := hweird.1
    rw [Nat.Abundant] at hab
    have hsig := sigma_eq_properSum_add_self n
    simp only [id_eq] at hsig
    omega
  have hnot_pp : ¬ n.Pseudoperfect := hweird.2
  -- Prime-power sigma upper bounds
  have hs5 : sigma 1 (1321 ^ e5) * 1320 < 1321 * 1321 ^ e5 :=
    sigma_prime_pow_mul_sub_one_lt hp5_pr e5
  have hs6 : sigma 1 (p6 ^ e6) * (p6 - 1) < p6 * p6 ^ e6 :=
    sigma_prime_pow_mul_sub_one_lt hp6_pr e6
  have hs7 : sigma 1 (p7 ^ e7) * (p7 - 1) < p7 * p7 ^ e7 :=
    sigma_prime_pow_mul_sub_one_lt hp7_pr e7
  have hs8 : sigma 1 (p8 ^ e8) * (p8 - 1) < p8 * p8 ^ e8 :=
    sigma_prime_pow_mul_sub_one_lt hp8_pr e8
  -- Combined sigma product inequality
  have hprod_lt :
      sigma 1 n * (1320 * (p6 - 1) * (p7 - 1) * (p8 - 1)) <
      2304 * (1321 * p6 * p7 * p8) * (1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
    have h1 : sigma 1 (1321 ^ e5) * sigma 1 (p6 ^ e6) * (1320 * (p6 - 1)) <
        1321 * p6 * (1321 ^ e5 * p6 ^ e6) := by
      have := Nat.mul_lt_mul_of_lt_of_lt hs5 hs6
      linarith
    have h2 : sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) * ((p7 - 1) * (p8 - 1)) <
        p7 * p8 * (p7 ^ e7 * p8 ^ e8) := by
      have := Nat.mul_lt_mul_of_lt_of_lt hs7 hs8
      linarith
    have h3 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    have h4 := Nat.mul_lt_mul_of_pos_left h3 (by decide : 0 < 2304)
    rw [hsig_n]
    linarith
  have hcore_pos : 0 < 1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
    have : 0 < p6 := by omega
    have : 0 < p7 := by omega
    have : 0 < p8 := by omega
    positivity
  have hratio_raw :
      2310 * 1320 * (p6 - 1) * (p7 - 1) * (p8 - 1) < 2304 * 1321 * p6 * p7 * p8 := by
    have hmul : 2 * n * (1320 * (p6 - 1) * (p7 - 1) * (p8 - 1)) <
        2304 * (1321 * p6 * p7 * p8) * (1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :=
      lt_trans (Nat.mul_lt_mul_of_pos_right hab_n
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega))) hprod_lt
    have hlhs : 2 * n * (1320 * (p6 - 1) * (p7 - 1) * (p8 - 1)) =
        (2310 * 1320 * (p6 - 1) * (p7 - 1) * (p8 - 1)) * (1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by
      rw [hn_eq]; ring
    have hrhs : 2304 * (1321 * p6 * p7 * p8) * (1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
        (2304 * 1321 * p6 * p7 * p8) * (1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by ring
    rw [hlhs, hrhs] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Deduce p7 ≤ 1763
  have hp7_hi : p7 ≤ 1763 := by
    have h6 : 1410 * p6 ≤ 1411 * (p6 - 1) := by omega
    have h78 : (p7 - 1) * p8 ≤ p7 * (p8 - 1) := by
      have : p7 < p8 := by omega
      have h1 : (p7 - 1) * p8 + p8 = p7 * p8 := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have h2 : p7 * (p8 - 1) + p7 = p7 * p8 := by
        rw [← _root_.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hmul1 : 2310 * 1320 * 1410 * (p7 - 1) * (p7 - 1) * (p6 * p8) ≤
        2310 * 1320 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (1411 * p7) := by
      have hA : (1410 * p6) * ((p7 - 1) * p8) ≤ (1411 * (p6 - 1)) * (p7 * (p8 - 1)) :=
        Nat.mul_le_mul h6 h78
      have hB := Nat.mul_le_mul_left (2310 * 1320 * (p7 - 1)) hA
      linarith
    have hmul2 : 2310 * 1320 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (1411 * p7) <
        2304 * 1321 * p6 * p7 * p8 * (1411 * p7) :=
      Nat.mul_lt_mul_of_pos_right hratio_raw (by omega)
    have hlt3 : (2310 * 1320 * 1410 * (p7 - 1) ^ 2) * (p6 * p8) <
        (2304 * 1321 * 1411 * p7 ^ 2) * (p6 * p8) := by
      have hl : (2310 * 1320 * 1410 * (p7 - 1) ^ 2) * (p6 * p8) =
          2310 * 1320 * 1410 * (p7 - 1) * (p7 - 1) * (p6 * p8) := by ring
      have hr : (2304 * 1321 * 1411 * p7 ^ 2) * (p6 * p8) =
          2304 * 1321 * p6 * p7 * p8 * (1411 * p7) := by ring
      rw [hl, hr]
      exact lt_of_le_of_lt hmul1 hmul2
    have hsq : 2310 * 1320 * 1410 * (p7 - 1) ^ 2 < 2304 * 1321 * 1411 * p7 ^ 2 :=
      Nat.lt_of_mul_lt_mul_right hlt3
    by_contra hgt
    push Not at hgt
    have : 1764 ≤ p7 := hgt
    have hmono : 1763 * p7 ≤ 1764 * (p7 - 1) := by omega
    have hsq2 : (1763 * p7) ^ 2 ≤ (1764 * (p7 - 1)) ^ 2 := Nat.pow_le_pow_left hmono 2
    have hconst : 2304 * 1321 * 1411 * 1764 ^ 2 ≤ 2310 * 1320 * 1410 * 1763 ^ 2 := by decide
    have h1 := Nat.mul_le_mul_right (p7 ^ 2) hconst
    have h2 := Nat.mul_le_mul_left (2310 * 1320 * 1410) hsq2
    have h3 : (2304 * 1321 * 1411 * p7 ^ 2) * 1764 ^ 2 ≤
        (2310 * 1320 * 1410 * (p7 - 1) ^ 2) * 1764 ^ 2 := by
      calc (2304 * 1321 * 1411 * p7 ^ 2) * 1764 ^ 2
          = 2304 * 1321 * 1411 * 1764 ^ 2 * p7 ^ 2 := by ring
        _ ≤ 2310 * 1320 * 1410 * 1763 ^ 2 * p7 ^ 2 := h1
        _ = 2310 * 1320 * 1410 * (1763 * p7) ^ 2 := by ring
        _ ≤ 2310 * 1320 * 1410 * (1764 * (p7 - 1)) ^ 2 := h2
        _ = (2310 * 1320 * 1410 * (p7 - 1) ^ 2) * 1764 ^ 2 := by ring
    have h4 := Nat.le_of_mul_le_mul_right h3 (by decide : 0 < 1764 ^ 2)
    omega
  -- Deduce p8 ≤ 2344
  have hp8_hi : p8 ≤ 2344 := by
    have h6 : 1410 * p6 ≤ 1411 * (p6 - 1) := by omega
    have h7 : 1412 * p7 ≤ 1413 * (p7 - 1) := by omega
    have hmul1 : 2310 * 1320 * 1410 * 1412 * (p8 - 1) * (p6 * p7) ≤
        2310 * 1320 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (1411 * 1413) := by
      have hA := Nat.mul_le_mul h6 h7
      have hB := Nat.mul_le_mul_left (2310 * 1320 * (p8 - 1)) hA
      linarith
    have hmul2 : 2310 * 1320 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (1411 * 1413) <
        2304 * 1321 * p6 * p7 * p8 * (1411 * 1413) :=
      Nat.mul_lt_mul_of_pos_right hratio_raw (by decide)
    have hlt3 : (2310 * 1320 * 1410 * 1412 * (p8 - 1)) * (p6 * p7) <
        (2304 * 1321 * 1411 * 1413 * p8) * (p6 * p7) := by
      have hl : (2310 * 1320 * 1410 * 1412 * (p8 - 1)) * (p6 * p7) =
          2310 * 1320 * 1410 * 1412 * (p8 - 1) * (p6 * p7) := by ring
      have hr : (2304 * 1321 * 1411 * 1413 * p8) * (p6 * p7) =
          2304 * 1321 * p6 * p7 * p8 * (1411 * 1413) := by ring
      rw [hl, hr]
      exact lt_of_le_of_lt hmul1 hmul2
    have hlin : 2310 * 1320 * 1410 * 1412 * (p8 - 1) < 2304 * 1321 * 1411 * 1413 * p8 :=
      Nat.lt_of_mul_lt_mul_right hlt3
    clear * - hlin hp8_lo hp7_lo hp6_lo; omega
  -- Upper bound on E = sigma 1 n - 2 * n
  set E := sigma 1 n - 2 * n
  have hE_mod12 : E % 12 = 6 := by
    have hsig_div12 : sigma 1 n % 12 = 0 := by
      rw [hsig_n]
      have : 2304 * sigma 1 (1321 ^ e5) * sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8) =
          12 * (192 * sigma 1 (1321 ^ e5) * sigma 1 (p6 ^ e6) * sigma 1 (p7 ^ e7) * sigma 1 (p8 ^ e8)) := by ring
      rw [this, Nat.mul_mod_right]
    have hn_odd : n % 2 = 1 := by
      rw [hn_eq]
      have h1 : 1155 % 2 = 1 := by decide
      have h2 : 1321 ^ e5 % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      have h3 : p6 ^ e6 % 2 = 1 := by
        rw [Nat.pow_mod, Nat.odd_iff.mp hp6_odd, one_pow]; rfl
      have h4 : p7 ^ e7 % 2 = 1 := by
        rw [Nat.pow_mod, Nat.odd_iff.mp hp7_odd, one_pow]; rfl
      have h5 : p8 ^ e8 % 2 = 1 := by
        rw [Nat.pow_mod, Nat.odd_iff.mp hp8_odd, one_pow]; rfl
      simp [Nat.mul_mod, h1, h2, h3, h4, h5]
    have hn_div3 : n % 3 = 0 := by
      rw [hn_eq]
      have : 1155 * 1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 =
          3 * (385 * 1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by ring
      rw [this, Nat.mul_mod_right]
    dsimp only [E]
    clear * - hsig_div12 hn_odd hn_div3 hab_n; omega
  -- Prove n / b ≤ 1460 where b = 1155 * 1321 * p6 * p7^e7 * p8^e8
  set b := 1155 * 1321 * p6 * p7 ^ e7 * p8 ^ e8
  have hn_eq_b : n = b * (1321 ^ (e5 - 1) * p6 ^ (e6 - 1)) := by
    rw [hn_eq]
    have h5e : 1321 ^ e5 = 1321 * 1321 ^ (e5 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he5, _root_.pow_succ']
    have h6e : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
      have he6_ge1 : 1 ≤ e6 := by omega
      conv_lhs => rw [← Nat.sub_add_cancel he6_ge1, _root_.pow_succ']
    dsimp only [b]
    rw [h5e, h6e]
    ring
  have hb_ge : 4302690715921425 ≤ b := by
    have hp7_ge : 1413 ≤ p7 ^ e7 :=
      le_trans (by omega) (Nat.le_self_pow (by omega) p7)
    have hp8_ge : 1415 ≤ p8 ^ e8 :=
      le_trans (by omega) (Nat.le_self_pow (by omega) p8)
    have h1 : 1155 * 1321 * 1411 ≤ 1155 * 1321 * p6 := by omega
    have h2 : 1155 * 1321 * 1411 * 1413 ≤ 1155 * 1321 * p6 * p7 ^ e7 := Nat.mul_le_mul h1 hp7_ge
    have h3 : 1155 * 1321 * 1411 * 1413 * 1415 ≤ b := Nat.mul_le_mul h2 hp8_ge
    exact le_trans (by decide) h3
  have hextra_le : 1321 ^ (e5 - 1) * p6 ^ (e6 - 1) ≤ 1460 := by
    have hprod_lt_21 : b * (1321 ^ (e5 - 1) * p6 ^ (e6 - 1)) < 10 ^ 21 := by
      rw [← hn_eq_b]; exact hn_lt
    have hextra_lt : 1321 ^ (e5 - 1) * p6 ^ (e6 - 1) < 233000 := by
      by_contra hge
      push Not at hge
      have hmul : 4302690715921425 * 233000 ≤ b * (1321 ^ (e5 - 1) * p6 ^ (e6 - 1)) :=
        Nat.mul_le_mul hb_ge hge
      have hbig : 10 ^ 21 ≤ 4302690715921425 * 233000 := by decide
      clear * - hmul hbig hprod_lt_21; omega
    have he5_le : e5 - 1 ≤ 1 := by
      by_contra hge
      push Not at hge
      have h1 : 1321 ^ 2 ≤ 1321 ^ (e5 - 1) := Nat.pow_le_pow_right (by decide) hge
      have h2 : 1 ≤ p6 ^ (e6 - 1) := Nat.one_le_pow _ _ (by omega)
      have h3 : 1321 ^ 2 * 1 ≤ 1321 ^ (e5 - 1) * p6 ^ (e6 - 1) := Nat.mul_le_mul h1 h2
      clear * - h3 hextra_lt; omega
    have he6_le : e6 - 1 ≤ 1 := by
      by_contra hge
      push Not at hge
      have h1 : p6 ^ 2 ≤ p6 ^ (e6 - 1) := Nat.pow_le_pow_right (by omega) hge
      have h1' : 1411 ^ 2 ≤ p6 ^ 2 := Nat.pow_le_pow_left hp6_lo 2
      have h2 : 1 ≤ 1321 ^ (e5 - 1) := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 * 1411 ^ 2 ≤ 1321 ^ (e5 - 1) * p6 ^ (e6 - 1) := Nat.mul_le_mul h2 (h1'.trans h1)
      clear * - h3 hextra_lt; omega
    have hnot_both : ¬ (e5 - 1 = 1 ∧ e6 - 1 = 1) := by
      rintro ⟨h51, h61⟩
      rw [h51, h61, pow_one, pow_one] at hextra_lt
      clear * - hextra_lt hp6_lo; omega
    have hcases : (e5 - 1 = 0 ∧ e6 - 1 = 0) ∨ (e5 - 1 = 1 ∧ e6 - 1 = 0) ∨ (e5 - 1 = 0 ∧ e6 - 1 = 1) := by
      clear * - he5_le he6_le hnot_both; omega
    rcases hcases with ⟨h50, h60⟩ | ⟨h51, h60⟩ | ⟨h50, h61⟩
    · rw [h50, h60]; norm_num
    · rw [h51, h60]; norm_num
    · rw [h50, h61]; simp [hp6_hi]
  have hn_le_b : n ≤ 1460 * b := by
    rw [hn_eq_b, mul_comm]
    exact Nat.mul_le_mul_right b hextra_le
  -- Bound sigma 1 n * DEN < n * NUM
  have hsig_ub :
      sigma 1 n * (1155 * 1320 * 1410 * 1412 * 1414) <
      n * (2304 * 1321 * 1411 * 1413 * 1415) := by
    have h6 : 1410 * p6 ≤ 1411 * (p6 - 1) := by omega
    have h7 : 1412 * p7 ≤ 1413 * (p7 - 1) := by omega
    have h8 : 1414 * p8 ≤ 1415 * (p8 - 1) := by omega
    have h678 : (1410 * 1412 * 1414) * (p6 * p7 * p8) ≤
        (1411 * 1413 * 1415) * ((p6 - 1) * (p7 - 1) * (p8 - 1)) := by
      have hA := Nat.mul_le_mul h6 h7
      have hB := Nat.mul_le_mul hA h8
      linarith
    have hmul1 : sigma 1 n * (1155 * 1320 * 1410 * 1412 * 1414) * (p6 * p7 * p8) ≤
        sigma 1 n * (1320 * (p6 - 1) * (p7 - 1) * (p8 - 1)) * (1155 * 1411 * 1413 * 1415) := by
      have hC := Nat.mul_le_mul_left (sigma 1 n * (1155 * 1320)) h678
      linarith
    have hmul2 : sigma 1 n * (1320 * (p6 - 1) * (p7 - 1) * (p8 - 1)) * (1155 * 1411 * 1413 * 1415) <
        2304 * (1321 * p6 * p7 * p8) * (1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * (1155 * 1411 * 1413 * 1415) :=
      Nat.mul_lt_mul_of_pos_right hprod_lt (by decide)
    have hrhs : 2304 * (1321 * p6 * p7 * p8) * (1321 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * (1155 * 1411 * 1413 * 1415) =
        n * (2304 * 1321 * 1411 * 1413 * 1415) * (p6 * p7 * p8) := by
      rw [hn_eq]; ring
    rw [hrhs] at hmul2
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul1 hmul2)
  have hE_lt_n : E < n := by
    dsimp only [E]
    clear * - hsig_ub hab_n; omega
  have hE_le_R : E ≤ 1146 * (1321 * p6 * p7 ^ e7 * p8 ^ e8) := by
    have hb_def : b = 1155 * (1321 * p6 * p7 ^ e7 * p8 ^ e8) := by dsimp only [b]; ring
    dsimp only [E]
    clear * - hsig_ub hab_n hn_le_b hb_def; omega
  -- Now prove IsSubsetSum n E in both cases (E ≤ 4000 vs E > 4000)!
  have hE_ss : IsSubsetSum n E := by
    have hn_ne : n ≠ 0 := by rw [hn_eq]; positivity
    by_cases hE4000 : E ≤ 4000
    · have hss_sm := isSubsetSum_small_E hp6_pr hp7_pr hp6_lo hp6_hi (by omega) hp7_hi hE4000 hE_mod12
      have hdvd_sm : 1155 * 1321 * p6 * p7 ∣ n := by
        rw [hn_eq]
        have d5 : 1321 ∣ 1321 ^ e5 := dvd_pow_self 1321 (by omega)
        have d6 : p6 ∣ p6 ^ e6 := dvd_pow_self p6 (by omega)
        have d7 : p7 ∣ p7 ^ e7 := dvd_pow_self p7 (by omega)
        exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul_left 1155 d5) d6) d7) _
      exact isSubsetSum_mono hdvd_sm hn_ne hss_sm
    · -- Lift [4000, 1146 * 1321 * p6] by p7^e7 and p8^e8!
      have hcov0 : ∀ x, 4000 ≤ x → x ≤ 1146 * (1321 * p6) → IsSubsetSum (1155 * 1321 * p6) x :=
        fun x hx1 hx2 => isSubsetSum_1155_1321_p6_full hp6_pr hp6_lo hp6_hi hx1 hx2
      have hcop_A_7 : Nat.Coprime (1155 * 1321 * p6) p7 :=
        (hcop_1155_7.mul_left hcop_5_7).mul_left hcop_6_7
      have hgap7 : p7 * 4000 + 4000 ≤ 1146 * (1321 * p6) + 1 := by
        clear * - hp6_lo hp7_hi; omega
      have hcov7 : ∀ x, 4000 ≤ x → x ≤ 1146 * (1321 * p6) * p7 ^ e7 →
          IsSubsetSum (1155 * 1321 * p6 * p7 ^ e7) x :=
        lift_coprime_pow hcop_A_7 (by positivity) (by omega) (by decide) hgap7 hcov0
      have hcop_A7_8 : Nat.Coprime (1155 * 1321 * p6 * p7 ^ e7) p8 :=
        ((hcop_1155_8.mul_left hcop_5_8).mul_left hcop_6_8).mul_left (hcop_7_8.pow_left e7)
      have hp7e_ge1 : 1 ≤ p7 ^ e7 := Nat.one_le_pow _ _ (by omega)
      have hR7_ge : 1146 * (1321 * p6) ≤ 1146 * (1321 * p6) * p7 ^ e7 :=
        Nat.le_mul_of_pos_right _ hp7e_ge1
      have hgap8 : p8 * 4000 + 4000 ≤ 1146 * (1321 * p6) * p7 ^ e7 + 1 := by
        have h1 : p8 * 4000 + 4000 ≤ 1146 * (1321 * p6) + 1 := by
          clear * - hp6_lo hp8_hi; omega
        clear * - h1 hR7_ge; omega
      have hcov8 : ∀ x, 4000 ≤ x → x ≤ 1146 * (1321 * p6) * p7 ^ e7 * p8 ^ e8 →
          IsSubsetSum (1155 * 1321 * p6 * p7 ^ e7 * p8 ^ e8) x :=
        lift_coprime_pow hcop_A7_8 (by positivity) (by omega) (by decide) hgap8 hcov7
      have hE_le_R' : E ≤ 1146 * (1321 * p6) * p7 ^ e7 * p8 ^ e8 := by
        have : 1146 * (1321 * p6 * p7 ^ e7 * p8 ^ e8) = 1146 * (1321 * p6) * p7 ^ e7 * p8 ^ e8 := by ring
        omega
      have hss_b : IsSubsetSum b E := hcov8 E (by omega) hE_le_R'
      have hb_dvd : b ∣ n := ⟨1321 ^ (e5 - 1) * p6 ^ (e6 - 1), hn_eq_b⟩
      exact isSubsetSum_mono hb_dvd hn_ne hss_b
  exact hnot_pp (pseudoperfect_of_isSubsetSum_excess hab_n hE_lt_n hE_ss)
