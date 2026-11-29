import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-!
Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.
Applies a covering-congruence sieve to the Cunningham chain of the second kind
(2 * q - 1)^[j] r = 2^j * (r - 1) + 1:
- Bootstraps 5 | r - 1 -> 30 | r - 1 -> {11, 13, 19, 29} | r - 1 -> 2363790 | r - 1;
- Using ZMod multiplicative order orderOf 2 = q - 1, forces all 21 primitive-root primes q < 200
  to divide r - 1 (otherwise an iterate within j <= 196 is a proper multiple of q and exits P);
- Eliminates covered residues mod 7, 17, 23 and splits on 7 | r - 1 (H1) vs (r - 1) % 7 in {1, 2, 4} (H2).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

open Finset

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel b (e / 2) m
      if e % 2 = 0 then (h * h) % m
      else (((h * h) % m) * (b % m)) % m

private lemma powModFuel_eq (fuel b e m : ℕ) (h : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0; simp [powModFuel]
  | succ f ih =>
    unfold powModFuel
    split_ifs with he0 hev
    · subst he0; simp
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      rw [ih (e / 2) hhalf]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
      exact (Nat.mul_mod _ _ _).symm
    · have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      rw [ih (e / 2) hhalf]
      have heq : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_add, pow_one]
      rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)) b, Nat.mul_mod (b ^ (e / 2))]

private def isPrimRoot2 (q : ℕ) : Bool :=
  (List.range q).all fun d =>
    if 1 < d && (q - 1) % d == 0 then powModFuel 10 2 ((q - 1) / d) q != 1 else true

private def findHitAux (q x cur j : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
    if (cur * x + 1) % q = 0 then some j
    else findHitAux q x ((2 * cur) % q) (j + 1) fuel

private lemma findHitAux_sound (q x cur j fuel k : ℕ) (hcur : cur = 2 ^ j % q)
    (h : findHitAux q x cur j fuel = some k) :
    k < j + fuel ∧ (2 ^ k * x + 1) % q = 0 := by
  induction fuel generalizing cur j with
  | zero => simp [findHitAux] at h
  | succ f ih =>
    unfold findHitAux at h
    split_ifs at h with h0
    · injection h with hjk
      subst hjk
      refine ⟨by omega, ?_⟩
      have hmod : (2 ^ j * x + 1) % q = (cur * x + 1) % q := by
        rw [hcur, Nat.add_mod, Nat.mul_mod (2 ^ j) x, Nat.add_mod (2 ^ j % q * x),
            Nat.mul_mod (2 ^ j % q) x, Nat.mod_mod]
      rw [hmod, h0]
    · have hcur' : (2 * cur) % q = 2 ^ (j + 1) % q := by
        rw [hcur, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      obtain ⟨hlt, hdiv⟩ := ih ((2 * cur) % q) (j + 1) hcur' h
      exact ⟨by omega, hdiv⟩

private def allHit (q : ℕ) (skip : List ℕ) : Bool :=
  (List.range q).all fun x => skip.contains x || (findHitAux q x (1 % q) 0 q).isSome

private lemma iter_cunningham (r : ℕ) (hr : 1 ≤ r) (j : ℕ) :
    (fun q : ℕ => 2 * q - 1)^[j] r = 2 ^ j * (r - 1) + 1 := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    omega

private lemma exit_of_proper_dvd {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    {r j q : ℕ} (hr1 : 1 ≤ r) (hq : q.Prime) (hqlt : q < r) (hdvd : q ∣ 2 ^ j * (r - 1) + 1) :
    (fun t : ℕ => 2 * t - 1)^[j] r ∉ P := by
  rw [iter_cunningham r hr1 j]
  intro hmem
  have hp := hP_prime _ hmem
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hge : r ≤ 2 ^ j * (r - 1) + 1 := by
    have : r - 1 ≤ 2 ^ j * (r - 1) := Nat.le_mul_of_pos_left (r - 1) h1
    omega
  have heq : q = 2 ^ j * (r - 1) + 1 := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
  omega

private lemma orderOf_two_eq_pred {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 1024)
    (hpr : isPrimRoot2 q = true) :
    haveI : Fact q.Prime := ⟨hq⟩
    let h2ne : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
      exact hq2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hq.two_le)
    orderOf (Units.mk0 (2 : ZMod q) h2ne) = q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    exact hq2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hq.two_le)
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hpow : u ^ (q - 1) = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  have hpos : 0 < q - 1 := by have := hq.two_le; omega
  apply orderOf_eq_of_pow_and_pow_div_prime hpos hpow
  intro p hp hpdvd hpeq
  have hp_lt : p < q := by
    have := Nat.le_of_dvd hpos hpdvd
    omega
  have hmem : p ∈ List.range q := List.mem_range.mpr hp_lt
  have hall := List.all_eq_true.mp hpr p hmem
  have hp1 : 1 < p := hp.one_lt
  have hmod0 : (q - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hpdvd
  simp only [hp1, decide_true, hmod0, beq_self_eq_true, Bool.and_self, ite_true, bne_iff_ne, ne_eq] at hall
  have hlt10 : (q - 1) / p < 2 ^ 10 := by
    have : (q - 1) / p ≤ q - 1 := Nat.div_le_self _ _
    omega
  rw [powModFuel_eq 10 2 ((q - 1) / p) q hlt10] at hall
  have hval : ((u ^ ((q - 1) / p) : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [hpeq]; rfl
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, u] at hval
  have hcast : ((2 ^ ((q - 1) / p) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using hval
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
  rw [Nat.mod_eq_of_lt hq.one_lt] at hmod
  exact hall hmod

private lemma prim_root_dvd_or_exit {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    (r : ℕ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 1024) (hpr : isPrimRoot2 q = true)
    (hr : q < r) :
    q ∣ r - 1 ∨ ∃ j < q - 1, (fun t : ℕ => 2 * t - 1)^[j] r ∉ P := by
  by_cases hdvd : q ∣ r - 1
  · exact Or.inl hdvd
  · right
    have : Fact q.Prime := ⟨hq⟩
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
      exact hq2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hq.two_le)
    let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne
    have hord : orderOf u = q - 1 := orderOf_two_eq_pred hq hq2 hqlt hpr
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    let f : Fin (q - 1) → (ZMod q)ˣ := fun j => u ^ j.val
    have hfinj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      rcases le_total a.val b.val with hle | hle
      · have hmul : u ^ a.val * u ^ (b.val - a.val) = u ^ a.val * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hab]
        have h1 : u ^ (b.val - a.val) = 1 := mul_left_cancel hmul
        have hd : q - 1 ∣ b.val - a.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one h1
          rwa [hord] at hd0
        have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        exact Fin.ext (by omega)
      · have hmul : u ^ b.val * u ^ (a.val - b.val) = u ^ b.val * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, ← hab]
        have h1 : u ^ (a.val - b.val) = 1 := mul_left_cancel hmul
        have hd : q - 1 ∣ a.val - b.val := by
          have hd0 := orderOf_dvd_of_pow_eq_one h1
          rwa [hord] at hd0
        have hzero : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        exact Fin.ext (by omega)
    have hfsurj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hfinj, by rw [Fintype.card_fin, hcard]⟩ |>.2
    have hxne : ((r - 1 : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      exact hdvd ((ZMod.natCast_eq_zero_iff (r - 1) q).mp h0)
    have hneg_ne : -(((r - 1 : ℕ) : ZMod q))⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hxne)
    obtain ⟨j, hj⟩ := hfsurj (Units.mk0 (-(((r - 1 : ℕ) : ZMod q))⁻¹) hneg_ne)
    refine ⟨j.val, j.isLt, exit_of_proper_dvd hP_prime (by omega) hq hr ?_⟩
    apply (ZMod.natCast_eq_zero_iff (2 ^ j.val * (r - 1) + 1) q).mp
    have hval : ((u ^ j.val : (ZMod q)ˣ) : ZMod q) = -(((r - 1 : ℕ) : ZMod q))⁻¹ := by
      simpa [f] using congrArg Units.val hj
    have h2pow : (2 : ZMod q) ^ j.val = -(((r - 1 : ℕ) : ZMod q))⁻¹ := by
      simpa [u] using hval
    push_cast
    rw [h2pow, neg_mul, inv_mul_cancel₀ hxne, neg_add_cancel]

private lemma allHit_or_exit {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    (r : ℕ) {q : ℕ} (hq : q.Prime) (skip : List ℕ) (hall : allHit q skip = true) (hr : q < r) :
    (r - 1) % q ∈ skip ∨ ∃ j < q, (fun t : ℕ => 2 * t - 1)^[j] r ∉ P := by
  by_cases hmem : (r - 1) % q ∈ skip
  · exact Or.inl hmem
  · right
    have hxlt : (r - 1) % q < q := Nat.mod_lt (r - 1) hq.pos
    have h1 := List.all_eq_true.mp hall ((r - 1) % q) (List.mem_range.mpr hxlt)
    have hnc : skip.contains ((r - 1) % q) = false := by
      simp [hmem]
    rw [hnc, Bool.false_or] at h1
    cases hopt : findHitAux q ((r - 1) % q) (1 % q) 0 q with
    | none => rw [hopt] at h1; simp at h1
    | some k =>
      obtain ⟨hklt, hmod⟩ := findHitAux_sound q ((r - 1) % q) (1 % q) 0 q k rfl hopt
      have hdvd : q ∣ 2 ^ k * (r - 1) + 1 := by
        apply Nat.dvd_of_mod_eq_zero
        have heq : (2 ^ k * (r - 1) + 1) % q = (2 ^ k * ((r - 1) % q) + 1) % q := by
          rw [Nat.add_mod, Nat.mul_mod (2 ^ k) (r - 1), Nat.add_mod (2 ^ k * ((r - 1) % q)),
              Nat.mul_mod (2 ^ k) ((r - 1) % q), Nat.mod_mod]
        rw [heq, hmod]
      exact ⟨k, by omega, exit_of_proper_dvd hP_prime (by omega) hq hr hdvd⟩

private lemma coprime_mul_dvd {a b m : ℕ} (hc : Nat.Coprime a b) (ha : a ∣ m) (hb : b ∣ m) :
    a * b ∣ m := hc.mul_dvd_of_dvd_of_dvd ha hb

private lemma pr_5 : isPrimRoot2 5 = true := by decide
private lemma pr_11 : isPrimRoot2 11 = true := by decide
private lemma pr_13 : isPrimRoot2 13 = true := by decide
private lemma pr_19 : isPrimRoot2 19 = true := by decide
private lemma pr_29 : isPrimRoot2 29 = true := by decide
private lemma pr_37 : isPrimRoot2 37 = true := by decide
private lemma pr_53 : isPrimRoot2 53 = true := by decide
private lemma pr_59 : isPrimRoot2 59 = true := by decide
private lemma pr_61 : isPrimRoot2 61 = true := by decide
private lemma pr_67 : isPrimRoot2 67 = true := by decide
private lemma pr_83 : isPrimRoot2 83 = true := by decide
private lemma pr_101 : isPrimRoot2 101 = true := by decide
private lemma pr_107 : isPrimRoot2 107 = true := by decide
private lemma pr_131 : isPrimRoot2 131 = true := by decide
private lemma pr_139 : isPrimRoot2 139 = true := by decide
private lemma pr_149 : isPrimRoot2 149 = true := by decide
private lemma pr_163 : isPrimRoot2 163 = true := by decide
private lemma pr_173 : isPrimRoot2 173 = true := by decide
private lemma pr_179 : isPrimRoot2 179 = true := by decide
private lemma pr_181 : isPrimRoot2 181 = true := by decide
private lemma pr_197 : isPrimRoot2 197 = true := by decide
private lemma hit_7 : allHit 7 [0, 1, 2, 4] = true := by decide
private lemma hit_17 : allHit 17 [0, 3, 5, 6, 7, 10, 11, 12, 14] = true := by decide
private lemma hit_23 : allHit 23 [0, 1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] = true := by decide

private lemma sieve_one {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    {r q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 1024) (hpr : isPrimRoot2 q = true)
    (hr : q < r) (hbound : q - 1 ≤ 196)
    (hnoexit : ¬ ∃ i ≤ 196, (fun t : ℕ => 2 * t - 1)^[i] r ∉ P) :
    q ∣ r - 1 := by
  rcases prim_root_dvd_or_exit hP_prime r hq hq2 hqlt hpr hr with hd | ⟨j, hj, hex⟩
  · exact hd
  · exact False.elim (hnoexit ⟨j, le_trans hj.le hbound, hex⟩)

private lemma sieve_hit {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    {r q : ℕ} (hq : q.Prime) (skip : List ℕ) (hall : allHit q skip = true)
    (hr : q < r) (hbound : q ≤ 196)
    (hnoexit : ¬ ∃ i ≤ 196, (fun t : ℕ => 2 * t - 1)^[i] r ∉ P) :
    (r - 1) % q ∈ skip := by
  rcases allHit_or_exit hP_prime r hq skip hall hr with hm | ⟨j, hj, hex⟩
  · exact hm
  · exact False.elim (hnoexit ⟨j, le_trans hj.le hbound, hex⟩)

private lemma sieve_prim_200 {P : Finset ℕ} (hP_prime : ∀ p ∈ P, p.Prime)
    {r : ℕ} (hr200 : 200 ≤ r)
    (hnoexit : ¬ ∃ i ≤ 196, (fun t : ℕ => 2 * t - 1)^[i] r ∉ P) :
    ∀ q ∈ ({5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83, 101, 107, 131, 139, 149, 163, 173, 179, 181, 197} : Finset ℕ),
      q ∣ r - 1 := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_5 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_11 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_13 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_19 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_29 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_37 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_53 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_59 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_61 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_67 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_83 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_101 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_107 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_131 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_139 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_149 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_163 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_173 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_179 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_181 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit
  · exact sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_197 (lt_of_lt_of_le (by decide) hr200) (by decide) hnoexit

/-- Cunningham chain length bound for starts with 7 | r - 1 and all 21 primitive-root primes < 200 dividing r - 1. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4 →
    let P := n.primeFactors.filter (fun p => p % 3 = 1)
    ∀ r ∈ P,
      7 ∣ r - 1 →
      (∀ q ∈ ({5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83, 101, 107, 131, 139, 149, 163, 173, 179, 181, 197} : Finset ℕ),
        q ∣ r - 1) →
      (r - 1) % 17 ∈ ({0, 3, 5, 6, 7, 10, 11, 12, 14} : Finset ℕ) →
      (r - 1) % 23 ∈ ({0, 1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ) →
      ∃ i ≤ L, (fun q : ℕ => 2 * q - 1)^[i] r ∉ P

/-- Cunningham chain length bound for starts with (r - 1) % 7 in {1, 2, 4} and all 21 primitive-root primes < 200 dividing r - 1. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n → padicValNat 2 n % 2 = 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4 →
    let P := n.primeFactors.filter (fun p => p % 3 = 1)
    ∀ r ∈ P,
      ((r - 1) % 7 = 1 ∨ (r - 1) % 7 = 2 ∨ (r - 1) % 7 = 4) →
      (∀ q ∈ ({5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83, 101, 107, 131, 139, 149, 163, 173, 179, 181, 197} : Finset ℕ),
        q ∣ r - 1) →
      (r - 1) % 17 ∈ ({0, 3, 5, 6, 7, 10, 11, 12, 14} : Finset ℕ) →
      (r - 1) % 23 ∈ ({0, 1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ) →
      ∃ i ≤ L, (fun q : ℕ => 2 * q - 1)^[i] r ∉ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨L1, hL1⟩ ⟨L2, hL2⟩
  refine ⟨max (max L1 L2) 196, ?_⟩
  intro n hn hrep he hlow hodd hs hcount P r hrP
  by_cases hexit : ∃ i ≤ 196, (fun q : ℕ => 2 * q - 1)^[i] r ∉ P
  · obtain ⟨i, hi, hex⟩ := hexit
    exact ⟨i, hi.trans (le_max_right _ _), hex⟩
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  obtain ⟨hrpf, hrmod3⟩ := Finset.mem_filter.mp hrP
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrpf
  have hrge7 : 7 ≤ r := by
    have h2 := hrp.two_le
    have h4 : r ≠ 4 := fun h => by subst h; exact absurd hrp (by decide)
    omega
  have hd5 : 5 ∣ r - 1 :=
    sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_5 (lt_of_lt_of_le (by decide) hrge7) (by decide) hexit
  have hr_odd : 2 ∣ r - 1 := by
    obtain ⟨k, hk⟩ := hrp.odd_of_ne_two (by omega)
    exact ⟨k, by omega⟩
  have h3dvd : 3 ∣ r - 1 := by omega
  have h30dvd : 30 ∣ r - 1 := coprime_mul_dvd (by norm_num : Nat.Coprime 6 5)
    (coprime_mul_dvd (by norm_num : Nat.Coprime 2 3) hr_odd h3dvd) hd5
  have hrge31 : 31 ≤ r := by
    have := Nat.le_of_dvd (by omega : 0 < r - 1) h30dvd
    omega
  have hd11 : 11 ∣ r - 1 :=
    sieve_one hP_prime (by norm_num) (by decide) (by decide) pr_11 (lt_of_lt_of_le (by decide) hrge31) (by decide) hexit
  have h330dvd : 330 ∣ r - 1 := coprime_mul_dvd (by norm_num : Nat.Coprime 30 11) h30dvd hd11
  have hrge200 : 200 ≤ r := by
    have := Nat.le_of_dvd (by omega : 0 < r - 1) h330dvd
    omega
  have hall21 := sieve_prim_200 hP_prime hrge200 hexit
  have hm7 := sieve_hit hP_prime (by norm_num) [0, 1, 2, 4] hit_7 (lt_of_lt_of_le (by decide) hrge200) (by decide) hexit
  have hm17 := sieve_hit hP_prime (by norm_num) [0, 3, 5, 6, 7, 10, 11, 12, 14] hit_17 (lt_of_lt_of_le (by decide) hrge200) (by decide) hexit
  have hm23 := sieve_hit hP_prime (by norm_num) [0, 1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18] hit_23 (lt_of_lt_of_le (by decide) hrge200) (by decide) hexit
  have h17 : (r - 1) % 17 ∈ ({0, 3, 5, 6, 7, 10, 11, 12, 14} : Finset ℕ) := by
    simpa [List.mem_cons, Finset.mem_insert, Finset.mem_singleton] using hm17
  have h23 : (r - 1) % 23 ∈ ({0, 1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ) := by
    simpa [List.mem_cons, Finset.mem_insert, Finset.mem_singleton] using hm23
  simp at hm7
  rcases hm7 with h0 | h1 | h2 | h4
  · obtain ⟨i, hi, hex⟩ := hL1 n hn hrep he hlow hodd hs hcount r hrP (Nat.dvd_of_mod_eq_zero h0) hall21 h17 h23
    exact ⟨i, hi.trans ((le_max_left L1 L2).trans (le_max_left _ _)), hex⟩
  · obtain ⟨i, hi, hex⟩ := hL2 n hn hrep he hlow hodd hs hcount r hrP (Or.inl h1) hall21 h17 h23
    exact ⟨i, hi.trans ((le_max_right L1 L2).trans (le_max_left _ _)), hex⟩
  · obtain ⟨i, hi, hex⟩ := hL2 n hn hrep he hlow hodd hs hcount r hrP (Or.inr (Or.inl h2)) hall21 h17 h23
    exact ⟨i, hi.trans ((le_max_right L1 L2).trans (le_max_left _ _)), hex⟩
  · obtain ⟨i, hi, hex⟩ := hL2 n hn hrep he hlow hodd hs hcount r hrP (Or.inr (Or.inr h4)) hall21 h17 h23
    exact ⟨i, hi.trans ((le_max_right L1 L2).trans (le_max_left _ _)), hex⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1
