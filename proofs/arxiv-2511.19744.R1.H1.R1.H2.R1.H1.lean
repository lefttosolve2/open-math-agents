import OMAReductions.R_arxiv_2511_19744_R1_H1_R1_H2_R1

/-! Step arxiv-2511.19744.R1.H1.R1.H2.R1.H1: every positive multiple `n ≤ 10^60` of `55` has two
distinct Toda primes.

Divisibility tree certificate. A node `m` comes with a list `C` of distinct odd primes `p` with
`p - 1 ∣ 4 * m` and `p ∤ m`. If `m ∣ n` and `p ∤ n`, then `p` is a Toda prime of `n`. So if `n`
has at most one Toda prime, all candidates but at most one, say `c`, divide `n`, and then `n` is a
multiple of the child `m * ∏ (C.erase c)`. Each child is again a node of the table or exceeds
`10^60`. The table has 27 nodes and is rooted at `55`; it is checked by the kernel.

The primality test `test` (coprimality with `514!`, valid up to `264628`) is copied unchanged from
the merged certificate `proofs/OeisA262403.conjecture_2.R1.H1.lean`, apart from the namespace. -/

namespace TodaTreeCert
open OMA.S_arxiv_2511_19744


private def factorialBound : ℕ := 91689872723279164740120011363026014166754063738139320893704444853319173667447997136810291975722063324544222780736743356492476638805239937555518421210870638253347861735038853583892986477120019255949333468262022584244140856003583321199240164306469890288696416227026819586929050020407715300718983717120486510447706440976708416806529957661003211458490463358033409242740240165304961394069677598888222390194323316943864821195033595029076934426671394386924031339652499568137566499150062077800373072357030544869298683552560122141912442884871317723472040737580776748552925461908999154972068902826059548512208747716103206188604986153751920092047929770292233550742562802191686218770891478850713050125578646920397101533855306777545020150943551614687330435663308263742699530408500553242014048467649157575305138522114979501196893489612955001986272145678813316437961229020348090966984730532722281294438938323008198816051521516544068058717743445240344357329797679113116014192888934454173281218992722391787543746833743281793585239866353886389514459130101307015168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem factorialBound_eq : factorialBound = Nat.factorial 514 := by decide +kernel

private def smallPrime (n : ℕ) : Bool := Nat.testBit 1703806605896072823853452820875856471690324421502329734630516674131882609769400962334582631898191304282096542762193211716358712101421767999181276463114412 n

private def test (n : ℕ) : Bool :=
  if n ≤ 514 then smallPrime n else decide (n.Coprime factorialBound)

private theorem test_eq (n : ℕ) (hn : n ≤ 264628) : test n = true ↔ n.Prime := by
  unfold test
  split
  next h =>
    have small : ∀ i : Fin 515, smallPrime i.val = true ↔ i.val.Prime := by decide +kernel
    exact small ⟨n, by omega⟩
  next h =>
    rw [decide_eq_true_eq, factorialBound_eq]
    constructor
    · intro hc
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hb : n.minFac ≤ 514 := by nlinarith
      have hd := Nat.dvd_factorial (Nat.minFac_pos n) hb
      exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one
        (hc ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hd)
    · exact fun hp => hp.coprime_iff_not_dvd.mpr (fun hd => h ((hp.dvd_factorial).mp hd))

/-- Two distinct Toda primes. -/
private def Good (n : ℕ) : Prop := ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

private theorem toda_of_cand {m n p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hdvd : (p - 1) ∣ 4 * m) (hmn : m ∣ n) (hpn : ¬ p ∣ n) : IsTodaPrime n p := by
  have h4 : (p - 1) ∣ 4 * n := hdvd.trans (Nat.mul_dvd_mul_left 4 hmn)
  refine ⟨hp, Nat.odd_iff.mpr hodd, h4, ?_⟩
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have h4n : p ∣ 4 * n := h.trans (Nat.div_dvd_of_dvd h4)
  rcases (Nat.Prime.dvd_mul hp).mp h4n with h' | h'
  · have h2 := hp.two_le
    have h3 : p ≤ 4 := Nat.le_of_dvd (by norm_num) h'
    interval_cases p <;> omega
  · exact hpn h'

private def bound : ℕ := 10 ^ 60

/-- The kernel-checked conditions at one node of the table. -/
private def nodeOK (nodes : List (ℕ × List ℕ)) (e : ℕ × List ℕ) : Bool :=
  decide (0 < e.1) && decide (2 ≤ e.2.length) && decide e.2.Nodup &&
  e.2.all (fun p => test p && decide (p ≤ 264628) && decide (p % 2 = 1) &&
    decide ((4 * e.1) % (p - 1) = 0) && decide (e.1 % p ≠ 0)) &&
  e.2.all (fun c => decide (bound < e.1 * (e.2.erase c).prod) ||
    nodes.any (fun f => decide (f.1 = e.1 * (e.2.erase c).prod)))

private theorem coprime_prod_right (a : ℕ) (L : List ℕ) (h : ∀ q ∈ L, Nat.Coprime a q) :
    Nat.Coprime a L.prod := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h b (by simp)) (ih (fun q hq => h q (by simp [hq])))

private theorem prod_dvd_of_primes (L : List ℕ) (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime)
    (n : ℕ) (hd : ∀ p ∈ L, p ∣ n) : L.prod ∣ n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons]
    have hnd' := List.nodup_cons.mp hnd
    have hcop : Nat.Coprime a L.prod := by
      apply coprime_prod_right
      intro q hq
      exact (Nat.coprime_primes (hpr a (by simp)) (hpr q (by simp [hq]))).mpr
        (fun h => hnd'.1 (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (by simp))
      (ih hnd'.2 (fun p hp => hpr p (by simp [hp])) (fun p hp => hd p (by simp [hp])))

private theorem coprime_prod (L : List ℕ) (m : ℕ) (hpr : ∀ p ∈ L, p.Prime)
    (hm : ∀ p ∈ L, ¬ p ∣ m) : Nat.Coprime L.prod m := by
  apply Nat.Coprime.symm
  apply coprime_prod_right
  intro p hp
  exact ((Nat.Prime.coprime_iff_not_dvd (hpr p hp)).mpr (hm p hp)).symm

private theorem one_lt_prod (L : List ℕ) (hne : L ≠ []) (hpr : ∀ p ∈ L, p.Prime) :
    1 < L.prod := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a L ih =>
    rw [List.prod_cons]
    have ha := (hpr a (by simp)).one_lt
    have hL : 0 < L.prod := List.prod_pos (fun q hq => (hpr q (by simp [hq])).pos)
    nlinarith

private theorem sound (nodes : List (ℕ × List ℕ)) (hall : nodes.all (nodeOK nodes) = true) :
    ∀ e ∈ nodes, ∀ n, 0 < n → e.1 ∣ n → n ≤ bound → Good n := by
  intro e he
  induction hk : bound + 1 - e.1 using Nat.strong_induction_on generalizing e with
  | _ k ih =>
    intro n hn hmn hnB
    have hok := List.all_eq_true.mp hall e he
    simp only [nodeOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at hok
    obtain ⟨⟨⟨⟨hm0, hlen⟩, hnd⟩, hcand⟩, hch⟩ := hok
    have hpr : ∀ p ∈ e.2, p.Prime := fun p hp => (test_eq p (hcand p hp).1.1.1.2).mp (hcand p hp).1.1.1.1
    have htoda : ∀ p ∈ e.2, ¬ p ∣ n → IsTodaPrime n p := fun p hp hpn =>
      toda_of_cand (hpr p hp) (hcand p hp).1.1.2 (Nat.dvd_of_mod_eq_zero (hcand p hp).1.2) hmn hpn
    -- choose the exceptional candidate
    obtain ⟨c, hc, hdiv⟩ : ∃ c ∈ e.2, ∀ p ∈ e.2.erase c, p ∣ n ∨ Good n := by
      by_cases hex : ∃ d ∈ e.2, ¬ d ∣ n
      · obtain ⟨d, hd, hdn⟩ := hex
        refine ⟨d, hd, fun p hp => ?_⟩
        rw [hnd.mem_erase_iff] at hp
        by_cases hpn : p ∣ n
        · exact Or.inl hpn
        · exact Or.inr ⟨p, d, hp.1, htoda p hp.2 hpn, htoda d hd hdn⟩
      · push Not at hex
        obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos (by omega : 0 < e.2.length)
        exact ⟨c, hc, fun p hp => Or.inl (hex p (List.mem_of_mem_erase hp))⟩
    by_cases hg : Good n
    · exact hg
    have hdiv' : ∀ p ∈ e.2.erase c, p ∣ n := fun p hp => (hdiv p hp).resolve_right hg
    have hprE : ∀ p ∈ e.2.erase c, p.Prime := fun p hp => hpr p (List.mem_of_mem_erase hp)
    have hPd : (e.2.erase c).prod ∣ n := prod_dvd_of_primes _ (hnd.erase c) hprE n hdiv'
    have hcop : Nat.Coprime (e.2.erase c).prod e.1 := coprime_prod _ _ hprE
      (fun p hp hpm => (hcand p (List.mem_of_mem_erase hp)).2 (Nat.mod_eq_zero_of_dvd hpm))
    have hchd : e.1 * (e.2.erase c).prod ∣ n := hcop.symm.mul_dvd_of_dvd_of_dvd hmn hPd
    have hne : e.2.erase c ≠ [] := by
      intro h
      have := List.length_erase_of_mem hc
      rw [h] at this
      simp at this
      omega
    have hgt : 1 < (e.2.erase c).prod := one_lt_prod _ hne hprE
    have hle : e.1 * (e.2.erase c).prod ≤ n := Nat.le_of_dvd hn hchd
    rcases hch c hc with hbig | ⟨f, hf, hfeq⟩
    · exact absurd (hle.trans hnB) (not_le.mpr hbig)
    · have hlt : e.1 < f.1 := by rw [hfeq]; nlinarith
      have hfle : f.1 ≤ bound := hfeq ▸ (hle.trans hnB)
      have hmeas : bound + 1 - f.1 < k := by omega
      exact ih (bound + 1 - f.1) hmeas f hf rfl n hn (hfeq ▸ hchd) hnB

/-- The 27 nodes of the divisibility tree, rooted at `55`. -/
private def nodes : List (ℕ × List ℕ) := [
  (55, [3, 23]),
  (165, [7, 13, 23, 31, 61, 67, 331, 661]),
  (1265, [3, 47, 461, 1013, 2531]),
  (83295206445, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 941, 1381, 2027, 2069, 2531, 2767, 3037, 5171, 6079, 7591, 9221, 12157, 12973, 13831, 15511, 20261, 30391, 30427, 71347]),
  (208114676715, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 941, 1013, 1381, 2069, 2767, 3037, 5171, 7591, 9221, 12973, 13831, 15187, 15511, 30427, 71347, 75931, 106031, 130003, 167047]),
  (457310558595, [7, 13, 31, 61, 67, 139, 277, 283, 331, 461, 661, 691, 941, 1381, 2027, 2069, 3037, 5171, 6079, 7591, 12157, 12973, 15187, 15511, 20261, 30391, 71347, 75931, 111431, 133717]),
  (4485535478985, [7, 13, 31, 47, 61, 67, 139, 277, 331, 661, 691, 1381, 2027, 2767, 3037, 6079, 7591, 9221, 12157, 13831, 15187, 20261, 30391, 30427, 75931, 106031, 111431, 133717, 167047, 232853]),
  (14482632078915, [29, 43, 47, 53, 71, 79, 131, 139, 157, 211, 269, 277, 311, 367, 373, 421, 461, 463, 547, 599, 661, 683, 691, 733, 859, 911, 967, 1013, 1093, 1303]),
  (28921509982365, [29, 43, 47, 53, 71, 79, 131, 139, 157, 211, 269, 277, 311, 331, 367, 373, 421, 461, 463, 547, 599, 683, 691, 733, 859, 911, 967, 1013, 1093, 1303]),
  (70273389170765, [3, 941, 2027, 2069, 5171, 9221, 20261, 106031, 111431, 232853, 233267, 237821]),
  (142880892599445, [29, 43, 47, 53, 67, 71, 79, 131, 139, 157, 211, 277, 311, 367, 373, 421, 461, 463, 547, 599, 683, 691, 733, 859, 911, 967, 1013, 1093, 1303, 1381]),
  (156934750887915, [29, 43, 47, 53, 61, 71, 79, 131, 139, 157, 211, 269, 277, 311, 373, 421, 461, 463, 547, 599, 683, 691, 859, 911, 967, 1013, 1093, 1303, 1381, 1427]),
  (308807090456865, [29, 31, 43, 47, 53, 71, 79, 131, 139, 157, 211, 269, 277, 367, 421, 461, 463, 547, 599, 691, 733, 859, 911, 967, 1013, 1093, 1381, 1709, 1831, 1877]),
  (416218252354905, [23, 29, 43, 53, 71, 79, 131, 157, 211, 269, 311, 367, 373, 421, 463, 547, 683, 733, 859, 911, 1093, 1303, 1613, 1709, 1831, 1861, 1877, 1987, 2003, 2011]),
  (736386138781755, [13, 29, 43, 47, 71, 139, 211, 269, 277, 311, 367, 373, 421, 461, 463, 683, 691, 733, 967, 1013, 1303, 1381, 1427, 1709, 1831, 1861, 1877, 1933, 1987, 2011]),
  (1367574257737545, [7, 47, 53, 79, 131, 139, 157, 269, 277, 311, 367, 373, 461, 599, 683, 691, 733, 859, 1013, 1381, 1427, 1613, 1831, 1861, 1987, 2011, 2531, 2861, 3037, 3083]),
  (515826298551195788815488492785414604899511396856931604585, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037, 4139, 5647, 6079, 7591, 10343, 12157, 12163, 12973, 13831, 15187, 15511, 18443, 30391, 30427, 41381, 60811]),
  (525896616957151820411323885687731598347844744056863298855, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037, 4139, 5647, 6079, 7591, 10343, 12157, 12163, 12973, 13831, 15187, 15511, 18443, 30391, 30427, 41381, 60811]),
  (526831632608314832498994167318952672938749768789374975345, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037, 4139, 5647, 6079, 7591, 10343, 12157, 12163, 12973, 13831, 15187, 15511, 18443, 30391, 30427, 41381, 60811]),
  (1100899445825164753900515016850966847213133687321412633235, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037, 4139, 5647, 6079, 7591, 10343, 12157, 12163, 12973, 13831, 15187, 15511, 18443, 30391, 30427, 41381, 60811]),
  (1156966605499749447726497805761712015842599804886423132235, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037, 4139, 5647, 6079, 7591, 10343, 12157, 12163, 12973, 13831, 15187, 15511, 18443, 30391, 30427, 41381, 60811]),
  (6054702440538173520156373764509159802171990519318510001185, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037, 4139, 5647, 6079, 7591, 10343, 12157, 12163, 12973, 13831, 15187, 15511, 18443, 20261, 30391, 30427, 41381]),
  (13303798519438665404173982089005540261555872455472544315585, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037, 4139, 5647, 6079, 7591, 9221, 10343, 12157, 12163, 12973, 13831, 15187, 15511, 30391, 30427, 41381, 60811]),
  (23723520817587301042716745086582882759970353879696834487335, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2767, 3037, 4139, 5171, 5647, 6079, 7591, 12157, 12163, 12973, 13831, 15187, 15511, 18443, 30391, 30427, 41381, 60811]),
  (59291602778029934118844025540222371557180618613780730369265, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2069, 2767, 3037, 5647, 6079, 7591, 10343, 12157, 12163, 12973, 13831, 15187, 15511, 18443, 30391, 30427, 60811, 62053]),
  (60520141168102581989091410381213658979677700992556650781455, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 1381, 2027, 2767, 3037, 4139, 5647, 6079, 7591, 10343, 12157, 12973, 13831, 15187, 15511, 18443, 30391, 30427, 41381, 62053]),
  (130365915141066879587553973265377350426999681096612466667385, [7, 13, 31, 61, 67, 139, 277, 283, 331, 661, 691, 941, 1381, 2767, 3037, 4139, 6079, 7591, 10343, 12157, 12163, 12973, 13831, 15187, 15511, 18443, 30391, 30427, 41381, 60811])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem nodes_ok : nodes.all (nodeOK nodes) = true := by decide +kernel

end TodaTreeCert

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1.H1 := by
  intro n hn h55 hB
  exact TodaTreeCert.sound _ TodaTreeCert.nodes_ok (55, [3, 23]) (by simp [TodaTreeCert.nodes]) n hn h55 hB
