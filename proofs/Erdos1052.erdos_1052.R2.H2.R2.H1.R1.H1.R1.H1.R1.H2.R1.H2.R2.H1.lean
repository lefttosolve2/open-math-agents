import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib

/-! Distinct squarefree divisors of 2^s−1 supply distinct primes of exact order at −2.
Credit: @travelingkitty for the reduction's cyclotomic argument, @VestigeClub
for the squarefree-piece implementation in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H3,
and the S44Odd.mod8_of_dvd proof from the merged E1052 proof library.
This version removes the squarefreeness hypothesis on the target number: the
index and prime are coprime because the order of 2 cannot be both odd and even.
Credit: @AndrewG179 for adaptation and assembly.
-/
open Polynomial
open scoped BigOperators Polynomial

namespace Layer1052

noncomputable def piece (d : ℕ) : ℕ := ((cyclotomic d ℤ).eval (-2)).natAbs

private lemma expand_eval {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    {R : Type*} [CommRing R] (x : R) :
    (cyclotomic (d * p) R).eval x * (cyclotomic d R).eval x =
      (cyclotomic d R).eval (x ^ p) := by
  have h := congrArg (Polynomial.eval x)
    (cyclotomic_expand_eq_cyclotomic_mul hp hpd R)
  simpa only [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, eval_mul] using h.symm

private lemma neg_two_pow_eight {p : ℕ} (hp : 3 ≤ p) : (-2 : ZMod 8) ^ p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add, show (-2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]

private lemma prime_residues {q : ℕ} (hq : q.Prime) (hqodd : 3 ≤ q) (hq3 : q ≠ 3) :
    (cyclotomic q (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic q (ZMod 3)).eval (-2) ≠ 0 := by
  constructor
  · have h := expand_eval hq (show ¬ q ∣ 1 from hq.not_dvd_one) (-2 : ZMod 8)
    rw [one_mul, neg_two_pow_eight hqodd, cyclotomic_one, eval_sub, eval_X, eval_one,
      eval_sub, eval_X, eval_one] at h
    have h' : (cyclotomic q (ZMod 8)).eval (-2) * (-3) = -1 := by
      simpa only [show (-2 : ZMod 8) - 1 = -3 by decide, zero_sub] using h
    calc (cyclotomic q (ZMod 8)).eval (-2) =
        (cyclotomic q (ZMod 8)).eval (-2) * ((-3) * (-3)) := by
          rw [show (-3 : ZMod 8) * (-3) = 1 by decide, mul_one]
      _ = 3 := by rw [← mul_assoc, h']; decide
  · have : Fact q.Prime := ⟨hq⟩
    rw [show (-2 : ZMod 3) = 1 by decide, eval_one_cyclotomic_prime]
    intro h
    have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).mp h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm

private lemma lift_residues {d p : ℕ} (hd : 1 < d) (hp : p.Prime)
    (hpodd : 3 ≤ p) (hpd : ¬p ∣ d)
    (hd8 : (cyclotomic d (ZMod 8)).eval (-2) = 3)
    (hd3 : (cyclotomic d (ZMod 3)).eval (-2) ≠ 0) :
    (cyclotomic (d * p) (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic (d * p) (ZMod 3)).eval (-2) ≠ 0 := by
  constructor
  · have h := expand_eval hp hpd (-2 : ZMod 8)
    rw [neg_two_pow_eight hpodd, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ hd, hd8] at h
    calc (cyclotomic (d * p) (ZMod 8)).eval (-2) =
        (cyclotomic (d * p) (ZMod 8)).eval (-2) * (3 * 3) := by
          rw [show (3 : ZMod 8) * 3 = 1 by decide, mul_one]
      _ = 3 := by rw [← mul_assoc, h, one_mul]
  · have h := expand_eval hp hpd (-2 : ZMod 3)
    have hz : (-2 : ZMod 3) ^ p = -2 := by rw [show (-2 : ZMod 3) = 1 by decide, one_pow]
    rw [hz] at h
    intro hh
    rw [hh, zero_mul] at h
    exact hd3 h.symm

private lemma piece_cast {d k : ℕ} (hd : 2 < d) :
    (piece d : ZMod k) = (cyclotomic d (ZMod k)).eval (-2) := by
  have hp := (cyclotomic_pos hd (-2 : ℤ)).le
  have hc : ((piece d : ℕ) : ℤ) = (cyclotomic d ℤ).eval (-2) := by
    change (((cyclotomic d ℤ).eval (-2)).natAbs : ℤ) = _
    rw [Int.natCast_natAbs, abs_of_nonneg hp]
  have h := eval_intCast_map (Int.castRingHom (ZMod k)) (cyclotomic d ℤ) (-2)
  simpa only [map_cyclotomic, Int.cast_neg, Int.cast_ofNat, Int.coe_castRingHom,
    ← hc, Int.cast_natCast] using h.symm

private lemma prime_dvd_product_iff {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert q S hq ih =>
    have hq' := hS q (by simp)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (by simp [hr])
    rw [Finset.prod_insert hq, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp hq',
      ih hS', Finset.mem_insert]

private lemma grow_residues {q : ℕ} (hq : q.Prime) (hqodd : 3 ≤ q) (hq3 : q ≠ 3)
    (T : Finset ℕ) (hqT : q ∉ T) (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) :
    let d := (∏ t ∈ T, t) * q
    2 < d ∧ (cyclotomic d (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic d (ZMod 3)).eval (-2) ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using And.intro (show 2 < q by omega) (prime_residues hq hqodd hq3)
  | @insert p T hpT ih =>
    simp only [Finset.mem_insert, not_or] at hqT
    have hT' : ∀ t ∈ T, t.Prime ∧ 3 ≤ t := fun t ht => hT t (by simp [ht])
    obtain ⟨hd, hd8, hd3⟩ := ih hqT.2 hT'
    obtain ⟨hp, hpodd⟩ := hT p (by simp)
    have hpd : ¬p ∣ (∏ t ∈ T, t) * q := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · exact hpT ((prime_dvd_product_iff hp T (fun t ht => (hT' t ht).1)).mp h)
      · exact hqT.1 ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
    dsimp only
    rw [Finset.prod_insert hpT, show p * (∏ t ∈ T, t) * q = ((∏ t ∈ T, t) * q) * p by ring]
    exact ⟨hd.trans_le (Nat.le_mul_of_pos_right _ hp.pos),
      lift_residues (by omega) hp hpodd hpd hd8 hd3⟩

private lemma product_residues (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hqS : ∃ q ∈ S, q ≠ 3) :
    let d := ∏ p ∈ S, p
    2 < d ∧ (cyclotomic d (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic d (ZMod 3)).eval (-2) ≠ 0 := by
  classical
  obtain ⟨q,hq,hq3⟩ := hqS
  obtain ⟨hp,ho⟩ := hS q hq
  have h := grow_residues hp ho hq3 (S.erase q) (Finset.notMem_erase q S)
    (fun p hh => hS p (Finset.mem_of_mem_erase hh))
  rwa [Finset.prod_erase_mul S (fun p : ℕ => p) hq] at h

private lemma abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏ p ∈ S, (f p).natAbs) = (∏ p ∈ S, f p).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih => rw [Finset.prod_insert hp, Finset.prod_insert hp, Int.natAbs_mul, ih]

private lemma product_pieces {a : ℕ} (ha : Odd a) :
    (∏ d ∈ a.divisors, piece d) = 2 ^ a + 1 := by
  have hpoly := prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ
  have hv := congrArg (Polynomial.eval (-2 : ℤ)) hpoly
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at hv
  calc
    (∏ d ∈ a.divisors, piece d) =
        (∏ d ∈ a.divisors, (cyclotomic d ℤ).eval (-2)).natAbs := abs_prod _ _
    _ = ((-2 : ℤ) ^ a - 1).natAbs := congrArg Int.natAbs hv
    _ = 2 ^ a + 1 := by
      rw [ha.neg_pow]
      have hneg : -(2 : ℤ)^a - 1 = -((2 ^ a + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]

private lemma product_index_injective {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (he : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  ext p
  constructor
  · intro hp
    have hprime := hS p hp
    exact (prime_dvd_product_iff hprime T hT).mp
      (he ▸ (prime_dvd_product_iff hprime S hS).mpr hp)
  · intro hp
    have hprime := hT p hp
    exact (prime_dvd_product_iff hprime S hS).mp
      (he.symm ▸ (prime_dvd_product_iff hprime T hT).mpr hp)

def marks (a : ℕ) : Finset ℕ := (2 ^ a + 1).primeFactors.filter (fun p => p ≠ 3 ∧ p % 8 = 3)

private lemma list_prod_one_mod (L : List ℕ) (hL : ∀ p ∈ L, p % 8 = 1) :
    L.prod % 8 = 1 := by
  induction L with
  | nil => decide
  | cons p L ih =>
    have hp := hL p (by simp)
    have ht := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, Nat.mul_mod, hp, ht]

private lemma has_mark {a d : ℕ} (ha : Odd a) (hd : d ∈ a.divisors) (hd2 : 2 < d)
    (hd8 : (cyclotomic d (ZMod 8)).eval (-2) = 3)
    (hd3 : (cyclotomic d (ZMod 3)).eval (-2) ≠ 0)
    (hmod : ∀ p, p.Prime → p ∣ 2 ^ a + 1 → p % 8 = 1 ∨ p % 8 = 3) :
    ∃ p ∈ marks a, p ∣ piece d := by
  classical
  have h8 : ((piece d : ℕ) : ZMod 8) = 3 := (piece_cast hd2).trans hd8
  have h8' : piece d % 8 = 3 := by
    simpa only [ZMod.val_natCast, show (3 : ZMod 8).val = 3 by decide] using congrArg ZMod.val h8
  have h3 : ¬3 ∣ piece d := by
    intro h
    have hz : (piece d : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact hd3 ((piece_cast hd2).symm.trans hz)
  have hpdiv : piece d ∣ 2 ^ a + 1 := by
    rw [← product_pieces ha]; exact Finset.dvd_prod_of_mem piece hd
  by_contra! hn
  have hlist : ∀ p ∈ (piece d).primeFactorsList, p % 8 = 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hdiv := Nat.dvd_of_mem_primeFactorsList hp
    have hall := hdiv.trans hpdiv
    rcases hmod p hprime hall with hh | hh
    · exact hh
    · have hne : p ≠ 3 := by rintro rfl; exact h3 hdiv
      have hmem : p ∈ marks a := by
        exact Finset.mem_filter.mpr ⟨(Nat.mem_primeFactors.mpr ⟨hprime,hall,by positivity⟩), hne, hh⟩
      exact False.elim (hn p hmem hdiv)
  have h1 := list_prod_one_mod _ hlist
  rw [Nat.prod_primeFactorsList (show piece d ≠ 0 by intro h; rw [h] at h8'; contradiction)] at h1
  omega


theorem mod8_of_dvd {p q : ℕ} (hp : Odd p) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 ^ p + 1) :
    q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have h0 := (ZMod.natCast_eq_zero_iff (2 ^ p + 1) q).mpr hd
  push_cast at h0
  obtain ⟨k, rfl⟩ := hp
  have hsq : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
    have h1 : (2 : ZMod q) ^ (2 * k + 1) = -1 := eq_neg_of_add_eq_zero_left h0
    calc (-2 : ZMod q) = 2 * (-1) := by ring
      _ = 2 * 2 ^ (2 * k + 1) := by rw [h1]
      _ = 2 ^ (k + 1) * 2 ^ (k + 1) := by ring
  exact (ZMod.exists_sq_eq_neg_two_iff hq2).mp hsq

private lemma nontrivial_subset {S : Finset ℕ} (hS0 : S ≠ ∅) (hS3 : S ≠ {3}) :
    ∃ q ∈ S, q ≠ 3 := by
  by_contra! h
  apply hS3
  obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
  have h3 : 3 ∈ S := (h r hr) ▸ hr
  ext p
  constructor
  · intro hp
    simpa only [Finset.mem_singleton] using h p hp
  · intro hp
    have he : p = 3 := Finset.mem_singleton.mp hp
    simpa [he] using h3

theorem subset_marks {a : ℕ} (ha : Odd a)
    (hmod : ∀ p, p.Prime → p ∣ 2^a+1 → p%8=1 ∨ p%8=3)
    (hc : ∀ p, p.Prime → p ∣ 2^a+1 → ¬ p ∣ a)
    (F : Finset ℕ) (hF : F ⊆ a.primeFactors) :
    ((F.powerset.erase ∅).erase {3}).card ≤ (marks a).card := by
  classical
  let G := (F.powerset.erase ∅).erase {3}
  have hgood : ∀ S ∈ G, S ⊆ a.primeFactors ∧ S ≠ ∅ ∧ S ≠ {3} := by
    intro S hS
    obtain ⟨h3,hS'⟩ := Finset.mem_erase.mp hS
    obtain ⟨h0, hp⟩ := Finset.mem_erase.mp hS'
    exact ⟨(Finset.mem_powerset.mp hp).trans hF, h0, h3⟩
  have hcan : ∀ p ∈ a.primeFactors, p.Prime ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have hne : p ≠ 2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := ha
      omega
    exact ⟨hpp,by have := hpp.two_le; omega⟩
  have hdivs : ∀ S ∈ G, (∏ p ∈ S, p) ∈ a.divisors := by
    intro S hS
    have hprod := Finset.prod_dvd_prod_of_subset S a.primeFactors id (hgood S hS).1
    exact Nat.mem_divisors.mpr ⟨hprod.trans (Nat.prod_primeFactors_dvd a),ha.pos.ne'⟩
  have hmark : ∀ S ∈ G, ∃ p ∈ marks a, p ∣ piece (∏ q ∈ S, q) := by
    intro S hS
    obtain ⟨hs,h0,h3⟩ := hgood S hS
    obtain ⟨hd, hd8, hd3⟩ := product_residues S (fun p hp => hcan p (hs hp))
      (nontrivial_subset h0 h3)
    exact has_mark ha (hdivs S hS) hd hd8 hd3 hmod
  let f : (S : G) → ↥(marks a) := fun S =>
    ⟨(hmark S S.property).choose, (hmark S S.property).choose_spec.1⟩
  have finj : Function.Injective f := by
    intro S T heq
    have heq' := congrArg Subtype.val heq
    let p := (hmark S S.property).choose
    have hp : p ∈ marks a := (hmark S S.property).choose_spec.1
    obtain ⟨hpP,hpn,_⟩ := Finset.mem_filter.mp hp
    have hpS : p ∣ piece (∏ q ∈ S.val, q) := (hmark S S.property).choose_spec.2
    have hpT : p ∣ piece (∏ q ∈ T.val, q) := by
      change (hmark S S.property).choose = (hmark T T.property).choose at heq'
      rw [show p = (hmark T T.property).choose from heq']
      exact (hmark T T.property).choose_spec.2
    have hprime := Nat.prime_of_mem_primeFactors hpP
    have hpa := hc p hprime (Nat.dvd_of_mem_primeFactors hpP)
    have order {d : ℕ} (hd : d ∈ a.divisors) (hd' : 2 < d) (hdp : p ∣ piece d) :
        d = orderOf (-2 : ZMod p) := by
      haveI : Fact p.Prime := ⟨hprime⟩
      haveI : NeZero (d : ZMod p) := NeZero.of_not_dvd (ZMod p)
        (fun h => hpa (h.trans (Nat.mem_divisors.mp hd).1))
      have hr : IsRoot (cyclotomic d (ZMod p)) (-2) :=
        (piece_cast hd').symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 hdp)
      exact (isRoot_cyclotomic_iff.mp hr).eq_orderOf
    have big (T : G) : 2 < ∏ q ∈ T.val, q := (product_residues T.val
      (fun p hp => hcan p ((hgood T.val T.property).1 hp))
      (nontrivial_subset (hgood T.val T.property).2.1 (hgood T.val T.property).2.2)).1
    have hindexes := (order (hdivs S S.property) (big S) hpS).trans
      (order (hdivs T T.property) (big T) hpT).symm
    exact Subtype.ext (product_index_injective
      (fun p hp => (hcan p ((hgood S S.property).1 hp)).1)
      (fun p hp => (hcan p ((hgood T T.property).1 hp)).1) hindexes)
  simpa [G] using Fintype.card_le_of_injective f finj


end Layer1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  classical
  intro s hs ho
  let a : ℕ := 2^s - 1
  have ha : a + 1 = 2^s := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have s0 : s ≠ 0 := by omega
  have haodd : Odd a := by
    have htwo : 2 ∣ (2 : ℕ)^s := dvd_pow_self _ s0
    exact Nat.odd_iff.mpr (by omega)
  have no2 (p : ℕ) (hp : p ∣ 2^a + 1) : p ≠ 2 := by
    rintro rfl
    have a0 := haodd.pos.ne'
    have : (2^a+1)%2 = 1 := by rw [Nat.add_mod, Nat.pow_mod]; simp [a0]
    omega
  have n3 : 3 ∉ a.primeFactors := by
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff a 3).2 (Nat.dvd_of_mem_primeFactors h)
    have hx := congrArg (fun x : ℕ => (x : ZMod 3)) ha
    push_cast at hx
    rw [h0, zero_add, show (2:ZMod 3) = -1 by decide, ho.neg_pow, one_pow] at hx
    exact (by decide : (1:ZMod 3) ≠ -1) hx
  have cop (p : ℕ) (prime : p.Prime) (hp : p ∣ 2^a + 1) : ¬ p ∣ a := by
    intro hpa
    haveI : Fact p.Prime := ⟨prime⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hp
    push_cast at hz
    have hm : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hz
    have h1 := congrArg (fun x : ℕ => (x : ZMod p)) ha
    push_cast at h1
    rw [(ZMod.natCast_eq_zero_iff _ _).2 hpa, zero_add] at h1
    have eq : (1:ZMod p) = -1 := calc
      1 = ((2:ZMod p)^s)^a := by rw [←h1, one_pow]
      _ = ((2:ZMod p)^a)^s := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
      _ = -1 := by rw [hm,ho.neg_pow,one_pow]
    have hz2 : (2:ZMod p) = 0 := by linear_combination eq
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 hz2
    exact no2 p hp ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).1 hd)
  have n3' : ({3}:Finset ℕ) ∉ a.primeFactors.powerset.erase ∅ := by simp [n3]
  have count := Layer1052.subset_marks haodd
    (fun p pp hp => Layer1052.mod8_of_dvd haodd pp (no2 p hp) hp)
    cop a.primeFactors (by rfl)
  rw [Finset.erase_eq_of_notMem n3', Finset.card_erase_of_mem (by simp), Finset.card_powerset] at count
  refine ⟨Layer1052.marks a, count, ?_⟩
  intro p hp
  obtain ⟨hp,hn,h8⟩ := Finset.mem_filter.mp hp
  refine ⟨Nat.prime_of_mem_primeFactors hp,hn,h8,?_⟩
  have dvd := Nat.dvd_of_mem_primeFactors hp
  have E : 1 + (2^(2^s) + 1) = 2 * (2^a + 1) := by rw [←ha, pow_succ]; ring
  rw [E]
  exact dvd_mul_of_dvd_right dvd _
