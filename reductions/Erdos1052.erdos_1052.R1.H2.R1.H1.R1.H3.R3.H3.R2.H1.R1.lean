import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2

/-!
For a unitary perfect number with 2-adic valuation at least eight, four or
fewer simple odd primes force precisely 3, 5, 7, 13. The Euler-product
bound uses all odd primes below 384 and a telescoping odd-integer tail.
The competing set 3, 5, 7, 11 supplies the simple factor 3 twice.

For the exceptional set the balance modulo 3 makes every repeated prime
power equal to 1 modulo 3 and forces an even number of repeated primes.
At valuation sixteen or more, six candidates for exponent two compete for
the simple factor 5. An exact rational bound forces exponent two at 11,
and the shifted square forces 61 into the repeated support.

The unitary product and elementary product comparisons follow the argument
of DPS0340 in the 3-free branch. The general source count is from the
sibling reduction R1.H2.R1.H1.R1.H3.R2. The open parts are uniform bounds
for the exceptional set and for sets with at least five simple primes.
-/

namespace OMA.SmallOddSupportClassification

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)

theorem weight_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ∏ q ∈ n.primeFactors.erase 2, (1 + 1 / (q : ℚ) ^ n.factorization q) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have hpos : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (hpos p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE, hN, mul_div_assoc, div_self hn', mul_one]
  rwa [← Finset.mul_prod_erase _ _ h2pf] at key

theorem factor_le_pow {q e k : ℕ} (hq : 1 ≤ q) (he : k ≤ e) :
    1 + 1 / (q : ℚ) ^ e ≤ 1 + 1 / (q : ℚ) ^ k := by
  have h1 : (q : ℚ) ^ k ≤ (q : ℚ) ^ e := by
    have : q ^ k ≤ q ^ e := Nat.pow_le_pow_right hq he
    exact_mod_cast this
  have h0 : (0 : ℚ) < (q : ℚ) ^ k := pow_pos (by exact_mod_cast hq) k
  have := one_div_le_one_div_of_le h0 h1
  linarith

theorem one_le_prod_rat (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem prod_le_of_subset_rat {s t : Finset ℕ} (f : ℕ → ℚ) (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h0 : 0 ≤ ∏ i ∈ s, f i :=
    le_trans zero_le_one (one_le_prod_rat s f fun i hi => hf i (hst hi))
  have h1 := one_le_prod_rat (t \ s) f fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  nlinarith

private theorem product_bound {S F : Finset ℕ} {r : ℕ} (f : ℕ → ℚ) (b : ℚ)
    (hf : F ⊆ S) (hc : (S \ F).card ≤ r) (hb : 1 ≤ b)
    (h0 : ∀ p ∈ S, 0 ≤ f p) (h1 : ∀ p ∈ S, p ∉ F → f p ≤ b) :
    (∏ p ∈ S, f p) ≤ b^r * ∏ p ∈ F, f p := by
  have le : (∏ p ∈ S \ F, f p) ≤ ∏ _p ∈ S \ F, b :=
    Finset.prod_le_prod (fun p hp => h0 p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => h1 p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
  rw [Finset.prod_const] at le
  rw [← Finset.prod_sdiff (f := f) hf]
  exact mul_le_mul_of_nonneg_right (le.trans (pow_le_pow_right₀ hb hc))
    (Finset.prod_nonneg (fun p hp => h0 p (hf hp)))

private theorem source_count_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (U : Finset ℕ) (hU : U ⊆ n.primeFactors) :
    (U.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ n.factorization p := by
  have h := congrArg (fun t : ℕ => t.factorization p)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization p =
    (2 * n).factorization p at h
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply] at h
  have htwo : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le))
  rw [htwo, zero_add] at h
  let V := U.filter (fun q => p ∣ 1 + q ^ n.factorization q)
  calc
    V.card = ∑ _q ∈ V, 1 := by simp
    _ ≤ ∑ q ∈ V, (1 + q ^ n.factorization q).factorization p := by
      apply Finset.sum_le_sum
      intro q hq
      exact (hp.dvd_iff_one_le_factorization (by positivity)).mp (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p :=
      Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans hU)
    _ = _ := h


private theorem tail_step {x : ℚ} (hx : 3 ≤ x) :
    (1 + 1 / x^2) * (1 + 1 / (2*x)) ≤ 1 + 1 / (2*(x-2)) := by
  have h0 : 0 < x := by linarith
  have h2 : 0 < x-2 := by linarith
  have e : 1 + 1 / (2*(x-2)) - (1 + 1 / x^2) * (1 + 1 / (2*x)) =
      (3*x+2) / (2*x^3*(x-2)) := by field_simp <;> ring
  have : 0 ≤ (3*x+2) / (2*x^3*(x-2)) := by positivity
  linarith

private theorem odd_tail (T : Finset ℕ) : ∀ B : ℕ, 3 ≤ B →
    (∀ p ∈ T, p % 2 = 1 ∧ B ≤ p) →
    (∏ p ∈ T, (1 + 1 / (p:ℚ)^2)) ≤ 1 + 1 / (2*((B:ℚ)-2)) := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro B hB _
    have h : (2:ℚ) < B := by exact_mod_cast (by omega : 2 < B)
    simp only [Finset.prod_empty]
    linarith [show (0:ℚ) ≤ 1/(2*((B:ℚ)-2)) by positivity]
  | insert a T hmin ih =>
    intro B hB hT
    have ha := hT a (Finset.mem_insert_self a T)
    have hrest : ∀ p ∈ T, p % 2 = 1 ∧ a+2 ≤ p := by
      intro p hp
      have h := hT p (Finset.mem_insert_of_mem hp)
      have := hmin p hp
      omega
    have h := ih (a+2) (by omega) hrest
    have hcast : ((a+2:ℕ):ℚ)-2 = a := by push_cast <;> ring
    rw [hcast] at h
    rw [Finset.prod_insert (fun hin => lt_irrefl a (hmin a hin))]
    have hab : (B:ℚ) ≤ a := by exact_mod_cast ha.2
    have hb : (3:ℚ) ≤ B := by exact_mod_cast hB
    have inv := one_div_le_one_div_of_le (show (0:ℚ) < 2*((B:ℚ)-2) by linarith)
      (show 2*((B:ℚ)-2) ≤ 2*((a:ℚ)-2) by linarith)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      ((tail_step (show (3:ℚ) ≤ a by linarith)).trans (by linarith))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem square_weight (U : Finset ℕ) (hp : ∀ p ∈ U, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ U, (1 + 1 / (p:ℚ)^2)) ≤ 12171/10000 := by
  let Q := (Finset.range 384).filter (fun p => p.Prime ∧ p ≠ 2)
  have low : U.filter (fun p => p < 384) ⊆ Q := by
    intro p h
    obtain ⟨hu,hl⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hp p hu⟩
  have loose := prod_le_of_subset_rat (fun p : ℕ => 1+1/(p:ℚ)^2) low
    (fun p _ => le_add_of_nonneg_right (by positivity))
  have finite : (∏ p ∈ Q, (1+1/(p:ℚ)^2)) * (1+1/(2*(384-2):ℚ)) ≤ 12171/10000 := by
    decide +kernel
  have tail := odd_tail (U.filter (fun p => ¬p<384)) 384 (by decide) (by
    intro p h
    obtain ⟨hu,hl⟩ := Finset.mem_filter.mp h
    exact ⟨(hp p hu).1.eq_two_or_odd.resolve_left (hp p hu).2,by omega⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not U (fun p => p < 384)]
  exact (mul_le_mul loose tail (Finset.prod_nonneg (fun p _ => by positivity))
    (Finset.prod_nonneg (fun p _ => by positivity))).trans finite

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem small_support (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hc : P.card ≤ 4)
    (h : (2:ℚ) ≤ (257/256)*(12171/10000)*
      ∏ p ∈ P, ((p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1))) :
    P = {3,5,7,11} ∨ P = {3,5,7,13} := by
  let F := P.filter (fun p => p < 17)
  have hf : F ⊆ P := Finset.filter_subset _ _
  have hall : F ⊆ ({3,5,7,11,13}:Finset ℕ) := by
    intro p hmem
    obtain ⟨hP,hl⟩ := Finset.mem_filter.mp hmem
    have test : ∀ i : Fin 17, i.val.Prime → i.val ≠ 2 → i.val ∈ ({3,5,7,11,13}:Finset ℕ) := by decide
    exact test ⟨p,hl⟩ (hp p hP).1 (hp p hP).2
  have cards := Finset.card_sdiff_add_card_eq_card hf
  have hcF : F.card ≤ 4 := (Finset.card_le_card hf).trans hc
  have up := product_bound (fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)) (306/290)
    hf (show (P \ F).card ≤ 4-F.card by omega) (by norm_num) (fun p _ => by positivity) (by
      intro p hin hout
      have hb : 17 ≤ p := by
        by_contra! he
        exact hout (Finset.mem_filter.mpr ⟨hin,he⟩)
      have hb' : (17:ℚ) ≤ p := by exact_mod_cast hb
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg (show (0:ℚ) ≤ (p:ℚ)-17 by linarith) (show (0:ℚ) ≤ 16*(p:ℚ)-18 by linarith)])
  have table : ∀ X ∈ ({3,5,7,11,13}:Finset ℕ).powerset, X.card ≤ 4 →
      (2:ℚ) ≤ (257/256)*(12171/10000)*((306/290)^(4-X.card) *
        ∏ p ∈ X, ((p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1))) → X = {3,5,7,11} ∨ X = {3,5,7,13} := by
    decide +kernel
  have hX := table F (Finset.mem_powerset.mpr hall) hcF
    (h.trans (mul_le_mul_of_nonneg_left up (by norm_num)))
  rcases hX with e | e
  · left
    have four : F.card=4 := by rw [e] <;> decide
    exact (Finset.eq_of_subset_of_card_le hf (by omega)).symm.trans e
  · right
    have four : F.card=4 := by rw [e] <;> decide
    exact (Finset.eq_of_subset_of_card_le hf (by omega)).symm.trans e

private theorem simple_exponent {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) {p : ℕ}
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hs : p ∉ S) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have a := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have b : ¬ 2 ≤ n.factorization p := fun h =>
    hs ((hS p).2 ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').2 h⟩)
  omega

theorem classify {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (ha : 8 ≤ padicValNat 2 n)
    (hc : ((n.primeFactors.erase 2).filter (fun p => p ∉ S)).card ≤ 4) :
    (n.primeFactors.erase 2).filter (fun p => p ∉ S) = {3,5,7,13} := by
  let U := n.primeFactors.erase 2
  let P := U.filter (fun p => p ∉ S)
  let r := fun p : ℕ => (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)
  have hp : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h),Finset.ne_of_mem_erase h⟩
  have split : (∏ p ∈ U, (1+1/(p:ℚ)^n.factorization p)) ≤
      (∏ p ∈ U, (1+1/(p:ℚ)^2)) * ∏ p ∈ P, r p := by
    have h : ∀ p ∈ U, 1+1/(p:ℚ)^n.factorization p ≤
        (1+1/(p:ℚ)^2)*(if p ∉ S then r p else 1) := by
      intro p hu
      have pp := (hp p hu).1
      have pv : 0 < (p:ℚ) := by exact_mod_cast pp.pos
      by_cases hs : p ∈ S
      · rw [if_neg (not_not_intro hs),mul_one]
        exact factor_le_pow pp.one_lt.le ((pp.pow_dvd_iff_le_factorization hn.2.ne').1 ((hS p).1 hs).2.2)
      · rw [if_pos hs, simple_exponent hn hS (Finset.mem_of_mem_erase hu) (hp p hu).2 hs, pow_one]
        apply le_of_eq
        dsimp [r]
        field_simp
        <;> ring
    have := Finset.prod_le_prod (fun p (_ : p ∈ U) => by positivity : ∀ p ∈ U, (0:ℚ) ≤ 1+1/(p:ℚ)^n.factorization p) h
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter] at this
    exact this
  have h2a : 8 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have two : 1+1/(2:ℚ)^n.factorization 2 ≤ 257/256 :=
    (factor_le_pow (q := 2) (by decide) h2a).trans (by norm_num)
  have w := weight_eq hn
  change (1+1/(2:ℚ)^n.factorization 2)*(∏ p ∈ U, (1+1/(p:ℚ)^n.factorization p)) = 2 at w
  have pr0 : (0:ℚ) ≤ ∏ p ∈ P, r p := Finset.prod_nonneg (fun p _ => by dsimp [r]; positivity)
  have sq := square_weight U hp
  have upper : (2:ℚ) ≤ (257/256)*(12171/10000)*(∏ p ∈ P, r p) := by
    rw [← w, mul_assoc]
    exact mul_le_mul two (split.trans (mul_le_mul_of_nonneg_right sq pr0))
      (Finset.prod_nonneg (fun p _ => by positivity)) (by norm_num)
  rcases small_support P (fun p h => hp p (Finset.mem_filter.mp h).1) hc upper with bad | good
  · have memP {p : ℕ} (h : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
      obtain ⟨hu,hs⟩ := Finset.mem_filter.mp h
      exact ⟨Finset.mem_of_mem_erase hu,Finset.ne_of_mem_erase hu,hs⟩
    have t := memP (p:=3) (by rw [bad] <;> decide)
    have f := memP (p:=5) (by rw [bad] <;> decide)
    have e := memP (p:=11) (by rw [bad] <;> decide)
    have sep := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2.simple_facts hn hS (two_dvd_of_isUnitaryPerfect hn)
    have clash := sep.2.2.1 3 (by decide) (by decide) t.2.2 5 f.1 f.2.1 f.2.2
      11 e.1 e.2.1 e.2.2 (by decide) (by decide)
    omega
  · exact good

private theorem four_residues {a : ℕ} {S : Finset ℕ} {e : ℕ → ℕ} (ha : 4 ∣ a)
    (hp : ∀ z ∈ S, z.Prime ∧ z ≠ 3)
    (h : (2^a+1)*(∏ z ∈ S, (1+z^e z))*896 = 2^(a+1)*(∏ z ∈ S, z^e z)*455) :
    (∀ z ∈ S, (z:ZMod 3)^e z=1) ∧ S.card % 2 = 0 := by
  have zz := congrArg (Nat.cast : ℕ → ZMod 3) h
  push_cast at zz
  have h2 : (2:ZMod 3)^a=1 := by
    obtain ⟨k,hk⟩ := ha
    rw [hk,pow_mul,show (2:ZMod 3)^4=1 by decide,one_pow]
  rw [pow_succ,h2] at zz
  have cancel : ∀ u v : ZMod 3, (1+1)*u*896 = (1*2)*v*455 → u=v := by decide
  have eq := cancel _ _ zz
  have nz : ∀ z ∈ S, (z:ZMod 3)^e z ≠ 0 := by
    intro z hz
    apply pow_ne_zero
    intro hh
    exact (hp z hz).2 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hp z hz).1).1
      ((ZMod.natCast_eq_zero_iff z 3).1 hh)).symm)
  have nprod : (∏ z ∈ S, (z:ZMod 3)^e z) ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  have plus : ∀ z ∈ S, (1+(z:ZMod 3)^e z) ≠ 0 := Finset.prod_ne_zero_iff.mp (by simpa only [eq] using nprod)
  have single : ∀ x : ZMod 3, x ≠ 0 → 1+x ≠ 0 → x=1 := by decide
  have ones : ∀ z ∈ S, (z:ZMod 3)^e z=1 := fun z hz => single _ (nz z hz) (plus z hz)
  have lhs : (∏ z ∈ S, (1+(z:ZMod 3)^e z)) = ∏ _z ∈ S, (2:ZMod 3) :=
    Finset.prod_congr rfl fun z hz => by rw [ones z hz] <;> decide
  have rhs : (∏ z ∈ S, (z:ZMod 3)^e z) = ∏ _z ∈ S, (1:ZMod 3) := Finset.prod_congr rfl ones
  rw [lhs,rhs,Finset.prod_const,Finset.prod_const,one_pow] at eq
  refine ⟨ones,?_⟩
  by_contra hodd
  have hk : S.card=2*(S.card/2)+1 := by omega
  conv_lhs at eq => rw [hk,pow_succ,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow,one_mul]
  exact (by decide : (2:ZMod 3) ≠ 1) eq

theorem four_structure {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hx : ∃ z ∈ S, z < S.card+3) (ha : 4 ∣ padicValNat 2 n)
    (core : (n.primeFactors.erase 2).filter (fun p => p ∉ S) = {3,5,7,13}) :
    (∀ z ∈ S, (z:ZMod 3)^n.factorization z=1) ∧ S.card % 2=0 ∧ 10 ≤ S.card ∧
      (S.card ≤ 14 → 11 ∈ S) := by
  have dis {p : ℕ} (hp : p ∈ ({3,5,7,13}:Finset ℕ)) : p ∉ S := by
    rw [← core] at hp
    exact (Finset.mem_filter.mp hp).2
  have inU : S ⊆ n.primeFactors.erase 2 := by
    intro z hz
    obtain ⟨pp,p2,hd⟩ := (hS z).1 hz
    exact Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr
      ⟨pp,(dvd_pow_self z (by decide : 2 ≠ 0)).trans hd,hn.2.ne'⟩⟩
  have same : (n.primeFactors.erase 2).filter (fun z => z ∈ S) = S := by
    ext z
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hz => inU hz))
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn
    (two_dvd_of_isUnitaryPerfect hn) (fun _ hp p2 hs => simple_exponent hn hS hp p2 hs)
  rw [same,core,show (∏ p ∈ ({3,5,7,13}:Finset ℕ), (p+1)) = 2688 by decide,
    show (∏ p ∈ ({3,5,7,13}:Finset ℕ), p) = 1365 by decide] at balance
  have cut : (2^n.factorization 2+1)*(∏ z ∈ S,(1+z^n.factorization z))*896 =
      2^(n.factorization 2+1)*(∏ z ∈ S,z^n.factorization z)*455 := by omega
  have ha' : 4 ∣ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  obtain ⟨ones,even⟩ := four_residues ha' (fun z hz => ⟨((hS z).1 hz).1,fun eq =>
    dis (p:=3) (by decide) (eq ▸ hz)⟩) cut
  obtain ⟨z,hz,ht⟩ := hx
  have zp := ((hS z).1 hz).1
  have z2 := ((hS z).1 hz).2.1
  have zc : z ∉ ({3,5,7,13}:Finset ℕ) := fun h => dis h hz
  have test : ∀ i : Fin 17, i.val.Prime → i.val ≠ 2 → i.val ∉ ({3,5,7,13}:Finset ℕ) → i.val=11 := by decide
  have small : z<17 → z=11 := fun h => test ⟨z,h⟩ zp z2 zc
  have lb : 11 ≤ z := by by_contra! h; have := small (by omega); omega
  refine ⟨ones,even,by omega,?_⟩
  intro h
  rwa [← small (by omega)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem eleven_exact {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (ha : 16 ≤ padicValNat 2 n)
    (core : (n.primeFactors.erase 2).filter (fun p => p ∉ S) = {3,5,7,13}) :
    n.factorization 11=2 := by
  by_contra h11
  let U := n.primeFactors.erase 2
  let C : Finset ℕ := {17,23,37,43,47,53}
  let F : Finset ℕ := {3,5,7,13}
  let X := C.filter (fun p => n.factorization p=2)
  let Q := (Finset.range 384).filter (fun p => p.Prime ∧ p ≠ 2)
  let k := fun (Y : Finset ℕ) (p : ℕ) => if p ∈ F then 1 else
    if p = 11 ∨ (p ∈ C ∧ p ∉ Y) then 3 else 2
  let w := fun (Y : Finset ℕ) (p : ℕ) => 1+1/(p:ℚ)^(k Y p)
  have CX : X ⊆ C := Finset.filter_subset _ _
  have test : ∀ q ∈ C, Nat.Prime q ∧ 5 ∣ 1+q^2 := by decide
  have five : 5 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ S) := by rw [core] <;> decide
  obtain ⟨fiveU,fiveS⟩ := Finset.mem_filter.mp five
  have e5 := simple_exponent hn hS (Finset.mem_of_mem_erase fiveU) (Finset.ne_of_mem_erase fiveU) fiveS
  have XU : X ⊆ n.primeFactors := by
    intro p h
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp h
    have pp := (test p hc).1
    have dvd : p^2 ∣ n := (pp.pow_dvd_iff_le_factorization hn.2.ne').2 he.ge
    exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans dvd,hn.2.ne'⟩
  have xcard : X.card ≤ 1 := by
    have eq : X.filter (fun q => 5 ∣ 1+q^n.factorization q) = X := by
      apply Finset.filter_true_of_mem
      intro p hx
      obtain ⟨hc,he⟩ := Finset.mem_filter.mp hx
      rw [he]
      exact (test p hc).2
    have b := source_count_le hn (by decide : Nat.Prime 5) (by decide) X XU
    rwa [eq,e5] at b
  have hp : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h),Finset.ne_of_mem_erase h⟩
  have loc : ∀ p ∈ U, k X p ≤ n.factorization p := by
    intro p hu
    have pp := (hp p hu).1
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hu))
    by_cases hf : p ∈ F
    · simpa [k,hf] using pos
    · have ps : p ∈ S := by
        by_contra h
        have hmem : p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ S) := Finset.mem_filter.mpr ⟨hu,h⟩
        rw [core] at hmem
        exact hf hmem
      have e2 := (pp.pow_dvd_iff_le_factorization hn.2.ne').1 ((hS p).1 ps).2.2
      by_cases hbad : p=11 ∨ (p ∈ C ∧ p ∉ X)
      · have de : n.factorization p ≠ 2 := by
          rcases hbad with eq | ⟨hc,hx⟩
          · simpa only [eq] using h11
          · exact fun he => hx (Finset.mem_filter.mpr ⟨hc,he⟩)
        simp only [k,if_neg hf,if_pos hbad]
        omega
      · simpa [k,hf,hbad] using e2
  let A := U.filter (fun p => p < 384)
  let B := U.filter (fun p => ¬p < 384)
  have sub : A ⊆ Q := by
    intro p h
    obtain ⟨hu,hl⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hp p hu⟩
  have lo : (∏ p ∈ A,(1+1/(p:ℚ)^n.factorization p)) ≤ ∏ p ∈ Q, w X p := by
    refine le_trans (Finset.prod_le_prod (g:=w X) (fun p _ => by positivity) (fun p h =>
      factor_le_pow (hp p (Finset.mem_filter.mp h).1).1.one_lt.le (loc p (Finset.mem_filter.mp h).1))) ?_
    exact prod_le_of_subset_rat _ sub (fun p _ => by dsimp [w]; exact le_add_of_nonneg_right (by positivity))
  have tail := odd_tail B 384 (by decide) (by
    intro p h
    obtain ⟨hu,hl⟩ := Finset.mem_filter.mp h
    exact ⟨(hp p hu).1.eq_two_or_odd.resolve_left (hp p hu).2,by omega⟩)
  have high : (∏ p ∈ B,(1+1/(p:ℚ)^n.factorization p)) ≤ 1+1/(2*(384-2):ℚ) := by
    refine le_trans (Finset.prod_le_prod (g:=fun p : ℕ => 1+1/(p:ℚ)^2) (fun p _ => by positivity) (fun p h => ?_)) tail
    obtain ⟨hu,hl⟩ := Finset.mem_filter.mp h
    have nf : p ∉ F := by
      intro hf
      have less : ∀ q ∈ F, q<384 := by decide
      exact hl (less p hf)
    have lower := loc p hu
    have hmin : 2 ≤ k X p := by simp only [k,if_neg nf]; split <;> decide
    exact factor_le_pow (hp p hu).1.one_lt.le (hmin.trans lower)
  have two : 1+1/(2:ℚ)^n.factorization 2 ≤ 65537/65536 := by
    have hh : 16 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    exact (factor_le_pow (q:=2) (by decide) hh).trans (by norm_num)
  have numeric : ∀ Y ∈ C.powerset, Y.card ≤ 1 →
      (65537/65536:ℚ)*((∏ p ∈ Q,w Y p)*(1+1/(2*(384-2):ℚ))) < 2 := by decide +kernel
  have hnumb := numeric X (Finset.mem_powerset.mpr CX) xcard
  have exactBal := weight_eq hn
  change (1+1/(2:ℚ)^n.factorization 2)*(∏ p ∈ U,(1+1/(p:ℚ)^n.factorization p)) = 2 at exactBal
  rw [← Finset.prod_filter_mul_prod_filter_not U (fun p => p<384)] at exactBal
  have comb := mul_le_mul lo high (Finset.prod_nonneg (fun p _ => by positivity))
    (Finset.prod_nonneg (fun p _ => by dsimp [w]; positivity))
  have both := mul_le_mul two comb (mul_nonneg (Finset.prod_nonneg (fun p _ => by positivity))
    (Finset.prod_nonneg (fun p _ => by positivity))) (by norm_num)
  exact (not_lt_of_ge (exactBal.ge.trans both)) hnumb

theorem sixty_one {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : (n.primeFactors.erase 2).filter (fun p => p ∉ S) = {3,5,7,13})
    (he : n.factorization 11=2) : 61 ∈ S := by
  have pp : Nat.Prime 11 := by decide
  have d11 : 11^2 ∣ n := (pp.pow_dvd_iff_le_factorization hn.2.ne').2 he.ge
  have mem : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,
    (dvd_pow_self 11 (by decide : 2 ≠ 0)).trans d11,hn.2.ne'⟩
  have src := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) mem
  rw [prod_eq_two_mul hn,he] at src
  have h := (show 61 ∣ 1+11^2 by decide).trans src
  have p61 : Nat.Prime 61 := by decide
  have d61 := (p61.dvd_mul.mp h).resolve_left (by decide)
  by_contra no
  have m : 61 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ S) := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨p61,d61,hn.2.ne'⟩⟩,no⟩
  rw [core] at m
  exact (by decide : 61 ∉ ({3,5,7,13}:Finset ℕ)) m

end OMA.SmallOddSupportClassification

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H1_R1

open OMA.SmallOddSupportClassification

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    16 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (n.primeFactors.erase 2).filter (fun p => p ∉ S) = {3,5,7,13} →
    (∀ z ∈ S, (z:ZMod 3)^n.factorization z = 1) → S.card % 2 = 0 → 10 ≤ S.card →
    n.factorization 11 = 2 → 61 ∈ S →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    16 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    5 ≤ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 15 (max A B),?_⟩
  intro n hn S hS hs hx _ h4 count n3 n5 mod8
  by_cases ha : 16 ≤ padicValNat 2 n
  · by_cases h : 5 ≤ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)).card
    · exact (hB n hn S hS hs hx ha h4 count n3 n5 mod8 h).trans
        ((le_max_right A B).trans (le_max_right _ _))
    · have core := classify hn hS (by omega) (by omega)
      obtain ⟨res,even,ten,_⟩ := four_structure hn hS hx h4 core
      have eleven := eleven_exact hn hS ha core
      have sixty := sixty_one hn core eleven
      exact (hA n hn S hS hs hx ha h4 count n3 n5 mod8 core res even ten eleven sixty).trans
        ((le_max_left A B).trans (le_max_right _ _))
  · exact (show padicValNat 2 n ≤ 15 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H1_R1
