import OMAReductions.R_oeis_a230668_R1_H1_R1
import Mathlib

/-!
# Five consecutive base-two Fermat tests starting at 3 modulo 20

Credit: @ordinarybob (Solver B). Sources: https://oeis.org/A230668
and https://oeis.org/A001220.

For odd n > 1, if n = q^(a+1) h with q prime, the Fermat test modulo this
prime power reduces to the exponent gcd(q−1,h−1). The collection of these
tests is exactly equivalent to the original predicate, including nonsquarefree
inputs. In a five-term run no term is divisible by 9 or 25. Up to 4095 only
1093 and 3511 may occur as repeated prime factors.

For every run in the assigned class, whenever a term is divisible by 3 or 5,
the complementary factor to *every* prime divisor of that term must exceed
255. To check this without bounding the start, a prime complement to h has to
divide 2^(h−1)−1. All 42 eligible cofactors are factored, all the factors are
certified recursively with Lucas's primality criterion, and the five-term
conditions are tested using modular exponentiation. This settles H1. H2
restricts the remaining question to sixteen classes modulo 900 and asks for
one explicit failing prime-power test.
-/


namespace SolverBFermatRun
open OMA.S_oeis_a230668

theorem good_fermat {n : ℕ} (good : Good n) (oddn : n%2=1) :
    2^(n-1) ≡ 1 [MOD n] := by
  rcases good with prime|⟨large,pow⟩
  · have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ n)
    simpa only [Nat.totient_prime prime] using Nat.ModEq.pow_totient cop
  · change 2^(n-1)%n=1%n
    rwa [Nat.mod_eq_of_lt large]

/-- Reduce the Fermat exponent modulo every odd prime factor, keeping the
cofactor in the exponent. In particular a prime complement to h divides
the finite integer 2^(h-1)-1. -/
theorem prime_complement {h q : ℕ} (positive : 0 < h) (prime : q.Prime)
    (oddn : (h*q)%2=1) (good : Good (h*q)) : q ∣ 2^(h-1)-1 := by
  have cope := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣q by
    intro div
    have bad := div.trans (dvd_mul_left q h)
    omega)
  have fermat : 2^(q-1) ≡ 1 [MOD q] := by
    simpa only [Nat.totient_prime prime] using Nat.ModEq.pow_totient cope
  have total := (good_fermat good oddn).of_dvd (dvd_mul_left q h)
  have idx : h*q-1=(q-1)*h+(h-1) := by
    have eq : q=(q-1)+1 := by have := prime.pos; omega
    have exp : h*q=(q-1)*h+h := calc
      h*q = h*((q-1)+1) := congrArg (fun v => h*v) eq
      _ = _ := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm h (q-1)]
    omega
  rw [idx,pow_add,pow_mul] at total
  have cancel := (fermat.pow h).mul_right (2^(h-1))
  simp only [one_pow,one_mul] at cancel
  have co := cancel.symm.trans total
  exact co.symm.dvd'

theorem multiple_excludes {n d t : ℕ} (_one : 1 < d) (oddn : n%2=1)
    (divides : d ∣ n) (period : 2^t ≡ 1 [MOD d])
    (bad : ¬ 2^((n-1)%t) ≡ 1 [MOD d]) : ¬ Good n := by
  intro good
  have total := (good_fermat good oddn).of_dvd divides
  have split := Nat.mod_add_div (n-1) t
  have lifted := (period.pow ((n-1)/t)).mul_left (2^((n-1)%t))
  rw [one_pow,mul_one,← pow_mul,← pow_add,split] at lifted
  exact bad (lifted.symm.trans total)

theorem nine_free {n : ℕ} (oddn : n%2=1) (good : Good n) : ¬9 ∣ n := by
  intro nine
  have nonzero : 0 < n := by omega
  apply multiple_excludes (d:=9) (t:=6) (by decide) oddn nine (by decide) _ good
  have cases : (n-1)%6=2 := by omega
  rw [cases]
  decide

theorem twentyfive_free {n : ℕ} (oddn : n%2=1) (good : Good n) : ¬25 ∣ n := by
  intro div
  apply multiple_excludes (d:=25) (t:=20) (by decide) oddn div (by decide) _ good
  have cases : (n-1)%20=4 ∨ (n-1)%20=14 := by omega
  rcases cases with h|h <;> rw [h] <;> decide

theorem left_class_pair {m : ℕ} (start : m%20=3) :
    ∃ i : ℕ, (i=0 ∨ i=2 ∨ i=4) ∧ 3 ∣ m+2*i := by
  rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with h|h|h
  · exact ⟨0,Or.inl rfl,by omega⟩
  · exact ⟨4,Or.inr (Or.inr rfl),by omega⟩
  · exact ⟨2,Or.inr (Or.inl rfl),by omega⟩
end SolverBFermatRun

namespace SolverBFermatRun
open OMA.S_oeis_a230668 Nat

-- Base-sixteen modular exponent certificates, adapted from Solver B's
-- prime-gap certificate for Oppermann's conjecture.
theorem digit_sound (m g : ℕ) (L : List ℕ) (v e : ℕ) (hv : v ≡ g^e [MOD m]) :
    L.foldl (fun a d => (a^16*g^d)%m) v ≡ g^(L.foldl (fun a d => a*16+d) e) [MOD m] := by
  induction L generalizing v e with
  | nil => exact hv
  | cons d L ih =>
    apply ih
    rw [pow_add,pow_mul]
    exact (Nat.mod_modEq _ _).trans ((hv.pow 16).mul_right _)

theorem certPow (m g E r : ℕ) (L : List ℕ)
    (digits : L.foldl (fun a d => a*16+d) 0=E)
    (calcR : L.foldl (fun a d => (a^16*g^d)%m) 1=r) : (g:ZMod m)^E=(r:ℕ) := by
  have h := digit_sound m g L 1 0 (by rw [pow_zero])
  rw [digits,calcR] at h
  simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h.symm

theorem lucas_of_list (n g : ℕ) (T : List ℕ) (fac : T.prod=n-1) (pr : ∀ q∈T,Nat.Prime q)
    (full : (g : ZMod n)^(n-1)=1) (parts : ∀ q∈T, (g : ZMod n)^((n-1)/q)≠1) : n.Prime := by
  apply lucas_primality _ g full
  intro q qp dv
  apply parts q
  exact mem_list_primes_of_dvd_prod qp.prime (fun z hz => (pr z hz).prime) (fac.symm ▸ dv)

theorem hex_value (e : ℕ) :
    (Nat.digits 16 e).reverse.foldl (fun a d : ℕ => a*16+d) 0=e := by
  rw [List.foldl_reverse]
  simpa only [Nat.ofDigits_eq_foldr,flip,Nat.mul_comm,Nat.add_comm,Nat.cast_id] using Nat.ofDigits_digits 16 e

theorem hex_good {m : ℕ} (large : 1 < m) (oddm : m%2=1) (g : Good m) :
    (Nat.digits 16 (m-1)).reverse.foldl (fun a d => (a^16*2^d)%m) 1=1 := by
  let L := (Nat.digits 16 (m-1)).reverse
  have computed := digit_sound m 2 L 1 0 (by rw [pow_zero])
  have digits : L.foldl (fun a d => a*16+d) 0=m-1 := hex_value _
  rw [digits] at computed
  have congr := computed.trans (good_fermat g oddm)
  have bound (D : List ℕ) (v : ℕ) (small : v < m) :
      D.foldl (fun a d => (a^16*2^d)%m) v < m := by
    induction D generalizing v with
    | nil => exact small
    | cons d ds ih => exact ih _ (Nat.mod_lt _ (by omega))
  change L.foldl (fun a d => (a^16*2^d)%m) 1%m=1%m at congr
  rwa [Nat.mod_eq_of_lt (bound L 1 large),Nat.mod_eq_of_lt large] at congr

theorem tested_complement (T : ℕ → ℕ → Bool)
    (spec : T=fun h q : ℕ => (List.range 5).all (fun j =>
      let m := h*q-2*j
      decide (m < 17 ∨ m%20≠3) || (List.range 5).any (fun i =>
        let z := m+2*i
        decide (((Nat.digits 16 (z-1)).reverse.foldl (fun a d => (a^16*2^d)%z) 1 : ℕ)≠1))))
    (h q m j : ℕ) (start : 17 ≤ m) (classm : m%20=3) (slot : j < 5)
    (fac : m+2*j=h*q) (ok : T h q=true) : ¬∀ i : ℕ,i < 5 → Good (m+2*i) := by
  intro allGood
  rw [spec] at ok
  have test := List.all_eq_true.mp ok j (List.mem_range.mpr slot)
  have er : h*q-2*j=m := by omega
  dsimp only at test
  rw [er] at test
  simp only [Bool.or_eq_true] at test
  rcases test with early | bad
  · have := of_decide_eq_true early
    omega
  · obtain ⟨i,listed,v⟩ := List.any_eq_true.mp bad
    have small := List.mem_range.mp listed
    exact (of_decide_eq_true v) (hex_good (by omega) (by omega) (allGood i small))

theorem prime_factor_row (T : ℕ → ℕ → Bool) (spec : T=fun h q : ℕ => (List.range 5).all (fun j =>
      let m := h*q-2*j
      decide (m < 17 ∨ m%20≠3) || (List.range 5).any (fun i =>
        let z := m+2*i
        decide (((Nat.digits 16 (z-1)).reverse.foldl (fun a d => (a^16*2^d)%z) 1 : ℕ)≠1))))
    (h : ℕ) (pos : 0 < h) (F : List ℕ) (weight : F.prod=2^(h-1)-1)
    (primes : ∀ q∈F,q.Prime) (checked : F.all (T h)=true) :
    ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=h*q →
      ¬∀ i : ℕ,i < 5 → Good (m+2*i) := by
  intro m q j start classm slot prime eq allGood
  have good : Good (h*q) := eq ▸ allGood j slot
  have parity : (h*q)%2=1 := by rw [← eq]; omega
  have div := prime_complement pos prime parity good
  have member := mem_list_primes_of_dvd_prod prime.prime (fun z hz => (primes z hz).prime) (weight.symm ▸ div)
  exact tested_complement T spec h q m j start classm slot eq (List.all_eq_true.mp checked q member) allGood
end SolverBFermatRun

namespace SolverBFermatRun
open Nat

theorem list_checked_nil {P : ℕ → Prop} : ∀ q∈([] : List ℕ),P q := by simp
theorem list_checked_cons {P : ℕ → Prop} {a : ℕ} {t : List ℕ}
    (ha : P a) (ht : ∀ q∈t,P q) : ∀ q∈a::t,P q := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl|tail
  · exact ha
  · exact ht q tail

theorem lucas_digits (n g : ℕ) (F : List ℕ) (fac : F.prod=n-1)
    (pr : ∀ q∈F,q.Prime)
    (check :
      let S := fun e : ℕ => (Nat.digits 16 e).reverse.foldl (fun a d => (a^16*g^d)%n) 1
      (decide ((S (n-1) : ZMod n)=1) && F.all (fun q => decide ((S ((n-1)/q) : ZMod n)≠1)))=true) :
    n.Prime := by
  let S := fun e : ℕ => (Nat.digits 16 e).reverse.foldl (fun a d => (a^16*g^d)%n) 1
  have powEq (e : ℕ) : (g : ZMod n)^e=(S e : ZMod n) :=
    certPow n g e (S e) (Nat.digits 16 e).reverse (hex_value e) rfl
  change (decide ((S (n-1) : ZMod n)=1) && F.all (fun q => decide ((S ((n-1)/q) : ZMod n)≠1)))=true at check
  obtain ⟨full,parts⟩ := Bool.and_eq_true_iff.mp check
  apply lucas_of_list n g F fac pr
  · rw [powEq]
    exact of_decide_eq_true full
  · intro q mem
    rw [powEq]
    exact of_decide_eq_true (List.all_eq_true.mp parts q mem)
end SolverBFermatRun

namespace SolverBFermatRun

theorem candidate_prime_2 : (2 : ℕ).Prime := by norm_num1

theorem candidate_prime_3 : (3 : ℕ).Prime := by norm_num1

theorem candidate_prime_5 : (5 : ℕ).Prime := by norm_num1

theorem candidate_prime_7 : (7 : ℕ).Prime := by norm_num1

theorem candidate_prime_11 : (11 : ℕ).Prime := by norm_num1

theorem candidate_prime_13 : (13 : ℕ).Prime := by norm_num1

theorem candidate_prime_17 : (17 : ℕ).Prime := by norm_num1

theorem candidate_prime_19 : (19 : ℕ).Prime := by norm_num1

theorem candidate_prime_23 : (23 : ℕ).Prime := by norm_num1

theorem candidate_prime_29 : (29 : ℕ).Prime := by norm_num1

theorem candidate_prime_31 : (31 : ℕ).Prime := by norm_num1

theorem candidate_prime_37 : (37 : ℕ).Prime := by norm_num1

theorem candidate_prime_41 : (41 : ℕ).Prime := by norm_num1

theorem candidate_prime_43 : (43 : ℕ).Prime := by norm_num1

theorem candidate_prime_47 : (47 : ℕ).Prime := by norm_num1

theorem candidate_prime_53 : (53 : ℕ).Prime := by norm_num1

theorem candidate_prime_59 : (59 : ℕ).Prime := by norm_num1

theorem candidate_prime_61 : (61 : ℕ).Prime := by norm_num1

theorem candidate_prime_67 : (67 : ℕ).Prime := by norm_num1

theorem candidate_prime_71 : (71 : ℕ).Prime := by norm_num1

theorem candidate_prime_73 : (73 : ℕ).Prime := by norm_num1

theorem candidate_prime_79 : (79 : ℕ).Prime := by norm_num1

theorem candidate_prime_83 : (83 : ℕ).Prime := by norm_num1

theorem candidate_prime_89 : (89 : ℕ).Prime := by norm_num1

theorem candidate_prime_97 : (97 : ℕ).Prime := by norm_num1

theorem candidate_prime_101 : (101 : ℕ).Prime := by norm_num1

theorem candidate_prime_103 : (103 : ℕ).Prime := by norm_num1

theorem candidate_prime_107 : (107 : ℕ).Prime := by norm_num1

theorem candidate_prime_109 : (109 : ℕ).Prime := by norm_num1

theorem candidate_prime_113 : (113 : ℕ).Prime := by norm_num1

theorem candidate_prime_127 : (127 : ℕ).Prime := by norm_num1

theorem candidate_prime_131 : (131 : ℕ).Prime := by norm_num1

theorem candidate_prime_137 : (137 : ℕ).Prime := by norm_num1

theorem candidate_prime_139 : (139 : ℕ).Prime := by norm_num1

theorem candidate_prime_151 : (151 : ℕ).Prime := by norm_num1

theorem candidate_prime_157 : (157 : ℕ).Prime := by norm_num1

theorem candidate_prime_163 : (163 : ℕ).Prime := by norm_num1

theorem candidate_prime_167 : (167 : ℕ).Prime := by norm_num1

theorem candidate_prime_173 : (173 : ℕ).Prime := by norm_num1

theorem candidate_prime_179 : (179 : ℕ).Prime := by norm_num1

theorem candidate_prime_181 : (181 : ℕ).Prime := by norm_num1

theorem candidate_prime_197 : (197 : ℕ).Prime := by norm_num1

theorem candidate_prime_211 : (211 : ℕ).Prime := by norm_num1

theorem candidate_prime_223 : (223 : ℕ).Prime := by norm_num1

theorem candidate_prime_227 : (227 : ℕ).Prime := by norm_num1

theorem candidate_prime_229 : (229 : ℕ).Prime := by norm_num1

theorem candidate_prime_233 : (233 : ℕ).Prime := by norm_num1

theorem candidate_prime_239 : (239 : ℕ).Prime := by norm_num1

theorem candidate_prime_241 : (241 : ℕ).Prime := by norm_num1

theorem candidate_prime_251 : (251 : ℕ).Prime := by norm_num1

theorem candidate_prime_257 : (257 : ℕ).Prime := by norm_num1

theorem candidate_prime_263 : (263 : ℕ).Prime := by norm_num1

theorem candidate_prime_269 : (269 : ℕ).Prime := by norm_num1

theorem candidate_prime_277 : (277 : ℕ).Prime := by norm_num1

theorem candidate_prime_281 : (281 : ℕ).Prime := by norm_num1

theorem candidate_prime_283 : (283 : ℕ).Prime := by norm_num1

theorem candidate_prime_293 : (293 : ℕ).Prime := by norm_num1

theorem candidate_prime_307 : (307 : ℕ).Prime := by norm_num1

theorem candidate_prime_311 : (311 : ℕ).Prime := by norm_num1

theorem candidate_prime_331 : (331 : ℕ).Prime := by norm_num1

theorem candidate_prime_337 : (337 : ℕ).Prime := by norm_num1

theorem candidate_prime_347 : (347 : ℕ).Prime := by norm_num1

theorem candidate_prime_353 : (353 : ℕ).Prime := by norm_num1

theorem candidate_prime_359 : (359 : ℕ).Prime := by norm_num1

theorem candidate_prime_373 : (373 : ℕ).Prime := by norm_num1

theorem candidate_prime_389 : (389 : ℕ).Prime := by norm_num1

theorem candidate_prime_397 : (397 : ℕ).Prime := by norm_num1

theorem candidate_prime_401 : (401 : ℕ).Prime := by norm_num1

theorem candidate_prime_409 : (409 : ℕ).Prime := by norm_num1

theorem candidate_prime_421 : (421 : ℕ).Prime := by norm_num1

theorem candidate_prime_431 : (431 : ℕ).Prime := by norm_num1

theorem candidate_prime_433 : (433 : ℕ).Prime := by norm_num1

theorem candidate_prime_439 : (439 : ℕ).Prime := by norm_num1

theorem candidate_prime_457 : (457 : ℕ).Prime := by norm_num1

theorem candidate_prime_503 : (503 : ℕ).Prime := by norm_num1

theorem candidate_prime_509 : (509 : ℕ).Prime := by norm_num1

theorem candidate_prime_569 : (569 : ℕ).Prime := by norm_num1

theorem candidate_prime_571 : (571 : ℕ).Prime := by norm_num1

theorem candidate_prime_577 : (577 : ℕ).Prime := by norm_num1

theorem candidate_prime_593 : (593 : ℕ).Prime := by norm_num1

theorem candidate_prime_601 : (601 : ℕ).Prime := by norm_num1

theorem candidate_prime_617 : (617 : ℕ).Prime := by norm_num1

theorem candidate_prime_641 : (641 : ℕ).Prime := by norm_num1

theorem candidate_prime_643 : (643 : ℕ).Prime := by norm_num1

theorem candidate_prime_653 : (653 : ℕ).Prime := by norm_num1

theorem candidate_prime_673 : (673 : ℕ).Prime := by norm_num1

theorem candidate_prime_683 : (683 : ℕ).Prime := by norm_num1

theorem candidate_prime_691 : (691 : ℕ).Prime := by norm_num1

theorem candidate_prime_709 : (709 : ℕ).Prime := by norm_num1

theorem candidate_prime_727 : (727 : ℕ).Prime := by norm_num1

theorem candidate_prime_733 : (733 : ℕ).Prime := by norm_num1

theorem candidate_prime_739 : (739 : ℕ).Prime := by norm_num1

theorem candidate_prime_751 : (751 : ℕ).Prime := by norm_num1

theorem candidate_prime_787 : (787 : ℕ).Prime := by norm_num1

theorem candidate_prime_811 : (811 : ℕ).Prime := by norm_num1

theorem candidate_prime_821 : (821 : ℕ).Prime := by norm_num1

theorem candidate_prime_881 : (881 : ℕ).Prime := by norm_num1

theorem candidate_prime_911 : (911 : ℕ).Prime := by norm_num1

theorem candidate_prime_937 : (937 : ℕ).Prime := by norm_num1

theorem candidate_prime_953 : (953 : ℕ).Prime := by norm_num1

theorem candidate_prime_971 : (971 : ℕ).Prime := by norm_num1

theorem candidate_prime_1013 : (1013 : ℕ).Prime := by norm_num1

theorem candidate_prime_1049 : (1049 : ℕ).Prime := by norm_num1

theorem candidate_prime_1091 : (1091 : ℕ).Prime := by norm_num1

theorem candidate_prime_1093 : (1093 : ℕ).Prime := by norm_num1

theorem candidate_prime_1097 : (1097 : ℕ).Prime := by norm_num1

theorem candidate_prime_1123 : (1123 : ℕ).Prime := by norm_num1

theorem candidate_prime_1181 : (1181 : ℕ).Prime := by norm_num1

theorem candidate_prime_1217 : (1217 : ℕ).Prime := by norm_num1

theorem candidate_prime_1231 : (1231 : ℕ).Prime := by norm_num1

theorem candidate_prime_1237 : (1237 : ℕ).Prime := by norm_num1

theorem candidate_prime_1277 : (1277 : ℕ).Prime := by norm_num1

theorem candidate_prime_1289 : (1289 : ℕ).Prime := by norm_num1

theorem candidate_prime_1297 : (1297 : ℕ).Prime := by norm_num1

theorem candidate_prime_1321 : (1321 : ℕ).Prime := by norm_num1

theorem candidate_prime_1367 : (1367 : ℕ).Prime := by norm_num1

theorem candidate_prime_1429 : (1429 : ℕ).Prime := by norm_num1

theorem candidate_prime_1451 : (1451 : ℕ).Prime := by norm_num1

theorem candidate_prime_1499 : (1499 : ℕ).Prime := by norm_num1

theorem candidate_prime_1553 : (1553 : ℕ).Prime := by norm_num1

theorem candidate_prime_1613 : (1613 : ℕ).Prime := by norm_num1

theorem candidate_prime_1657 : (1657 : ℕ).Prime := by norm_num1

theorem candidate_prime_1709 : (1709 : ℕ).Prime := by norm_num1

theorem candidate_prime_1753 : (1753 : ℕ).Prime := by norm_num1

theorem candidate_prime_1787 : (1787 : ℕ).Prime := by norm_num1

theorem candidate_prime_1801 : (1801 : ℕ).Prime := by norm_num1

theorem candidate_prime_1861 : (1861 : ℕ).Prime := by norm_num1

theorem candidate_prime_1913 : (1913 : ℕ).Prime := by norm_num1

theorem candidate_prime_2113 : (2113 : ℕ).Prime := by norm_num1

theorem candidate_prime_2137 : (2137 : ℕ).Prime := by norm_num1

theorem candidate_prime_2143 : (2143 : ℕ).Prime := by norm_num1

theorem candidate_prime_2351 : (2351 : ℕ).Prime := by norm_num1

theorem candidate_prime_2647 : (2647 : ℕ).Prime := by norm_num1

theorem candidate_prime_2687 : (2687 : ℕ).Prime := by norm_num1

theorem candidate_prime_2713 : (2713 : ℕ).Prime := by norm_num1

theorem candidate_prime_2731 : (2731 : ℕ).Prime := by norm_num1

theorem candidate_prime_2833 : (2833 : ℕ).Prime := by norm_num1

theorem candidate_prime_2857 : (2857 : ℕ).Prime := by norm_num1

theorem candidate_prime_2887 : (2887 : ℕ).Prime := by norm_num1

theorem candidate_prime_2909 : (2909 : ℕ).Prime := by norm_num1

theorem candidate_prime_2971 : (2971 : ℕ).Prime := by norm_num1

theorem candidate_prime_3061 : (3061 : ℕ).Prime := by norm_num1

theorem candidate_prime_3191 : (3191 : ℕ).Prime := by norm_num1

theorem candidate_prime_3461 : (3461 : ℕ).Prime := by norm_num1

theorem candidate_prime_3517 : (3517 : ℕ).Prime := by norm_num1

theorem candidate_prime_3541 : (3541 : ℕ).Prime := by norm_num1

theorem candidate_prime_3557 : (3557 : ℕ).Prime := by norm_num1

theorem candidate_prime_3821 : (3821 : ℕ).Prime := by norm_num1

theorem candidate_prime_3853 : (3853 : ℕ).Prime := by norm_num1

theorem candidate_prime_4051 : (4051 : ℕ).Prime := by norm_num1

set_option maxRecDepth 8192 in
theorem candidate_prime_4513 : (4513 : ℕ).Prime :=
  lucas_digits 4513 7 [2, 2, 2, 2, 2, 3, 47] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_47 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_4637 : (4637 : ℕ).Prime :=
  lucas_digits 4637 2 [2, 2, 19, 61] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_61 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_4951 : (4951 : ℕ).Prime :=
  lucas_digits 4951 6 [2, 3, 3, 5, 5, 11] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_11 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_5419 : (5419 : ℕ).Prime :=
  lucas_digits 5419 3 [2, 3, 3, 7, 43] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_43 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_5581 : (5581 : ℕ).Prime :=
  lucas_digits 5581 6 [2, 2, 3, 3, 5, 31] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_31 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_6037 : (6037 : ℕ).Prime :=
  lucas_digits 6037 5 [2, 2, 3, 503] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_503 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_6043 : (6043 : ℕ).Prime :=
  lucas_digits 6043 5 [2, 3, 19, 53] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_53 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_6247 : (6247 : ℕ).Prime :=
  lucas_digits 6247 5 [2, 3, 3, 347] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_347 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_6361 : (6361 : ℕ).Prime :=
  lucas_digits 6361 19 [2, 2, 2, 3, 5, 53] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_53 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_6529 : (6529 : ℕ).Prime :=
  lucas_digits 6529 7 [2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_17 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_6553 : (6553 : ℕ).Prime :=
  lucas_digits 6553 10 [2, 2, 2, 3, 3, 7, 13] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_6947 : (6947 : ℕ).Prime :=
  lucas_digits 6947 2 [2, 23, 151] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_151 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_7331 : (7331 : ℕ).Prime :=
  lucas_digits 7331 2 [2, 5, 733] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_733 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_8101 : (8101 : ℕ).Prime :=
  lucas_digits 8101 6 [2, 2, 3, 3, 3, 3, 5, 5] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_8191 : (8191 : ℕ).Prime :=
  lucas_digits 8191 17 [2, 3, 3, 5, 7, 13] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_8501 : (8501 : ℕ).Prime :=
  lucas_digits 8501 7 [2, 2, 5, 5, 5, 17] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_8681 : (8681 : ℕ).Prime :=
  lucas_digits 8681 15 [2, 2, 2, 5, 7, 31] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_31 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_8707 : (8707 : ℕ).Prime :=
  lucas_digits 8707 5 [2, 3, 1451] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_1451 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_9719 : (9719 : ℕ).Prime :=
  lucas_digits 9719 17 [2, 43, 113] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_113 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_10169 : (10169 : ℕ).Prime :=
  lucas_digits 10169 3 [2, 2, 2, 31, 41] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_41 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_10639 : (10639 : ℕ).Prime :=
  lucas_digits 10639 6 [2, 3, 3, 3, 197] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_197 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_10937 : (10937 : ℕ).Prime :=
  lucas_digits 10937 3 [2, 2, 2, 1367] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_1367 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_11119 : (11119 : ℕ).Prime :=
  lucas_digits 11119 3 [2, 3, 17, 109] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_109 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_11177 : (11177 : ℕ).Prime :=
  lucas_digits 11177 3 [2, 2, 2, 11, 127] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_127 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_11447 : (11447 : ℕ).Prime :=
  lucas_digits 11447 5 [2, 59, 97] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_59 (list_checked_cons candidate_prime_97 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_12377 : (12377 : ℕ).Prime :=
  lucas_digits 12377 6 [2, 2, 2, 7, 13, 17] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_17 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_12823 : (12823 : ℕ).Prime :=
  lucas_digits 12823 3 [2, 3, 2137] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_2137 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_12959 : (12959 : ℕ).Prime :=
  lucas_digits 12959 7 [2, 11, 19, 31] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_31 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_12973 : (12973 : ℕ).Prime :=
  lucas_digits 12973 14 [2, 2, 3, 23, 47] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_47 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_13049 : (13049 : ℕ).Prime :=
  lucas_digits 13049 3 [2, 2, 2, 7, 233] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_233 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_13367 : (13367 : ℕ).Prime :=
  lucas_digits 13367 5 [2, 41, 163] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_163 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_13669 : (13669 : ℕ).Prime :=
  lucas_digits 13669 6 [2, 2, 3, 17, 67] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_67 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_14449 : (14449 : ℕ).Prime :=
  lucas_digits 14449 22 [2, 2, 2, 2, 3, 7, 43] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_43 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_14951 : (14951 : ℕ).Prime :=
  lucas_digits 14951 19 [2, 5, 5, 13, 23] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_23 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_15271 : (15271 : ℕ).Prime :=
  lucas_digits 15271 11 [2, 3, 5, 509] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_509 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_16657 : (16657 : ℕ).Prime :=
  lucas_digits 16657 5 [2, 2, 2, 2, 3, 347] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_347 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_17449 : (17449 : ℕ).Prime :=
  lucas_digits 17449 14 [2, 2, 2, 3, 727] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_727 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_18199 : (18199 : ℕ).Prime :=
  lucas_digits 18199 11 [2, 3, 3, 3, 337] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_337 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_19333 : (19333 : ℕ).Prime :=
  lucas_digits 19333 2 [2, 2, 3, 3, 3, 179] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_179 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_20897 : (20897 : ℕ).Prime :=
  lucas_digits 20897 3 [2, 2, 2, 2, 2, 653] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_653 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_26099 : (26099 : ℕ).Prime :=
  lucas_digits 26099 2 [2, 13049] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_13049 list_checked_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_26317 : (26317 : ℕ).Prime :=
  lucas_digits 26317 6 [2, 2, 3, 3, 17, 43] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_43 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_28751 : (28751 : ℕ).Prime :=
  lucas_digits 28751 14 [2, 5, 5, 5, 5, 23] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_23 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_30269 : (30269 : ℕ).Prime :=
  lucas_digits 30269 3 [2, 2, 7, 23, 47] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_47 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_31817 : (31817 : ℕ).Prime :=
  lucas_digits 31817 3 [2, 2, 2, 41, 97] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_97 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_31981 : (31981 : ℕ).Prime :=
  lucas_digits 31981 6 [2, 2, 3, 5, 13, 41] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_41 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_32377 : (32377 : ℕ).Prime :=
  lucas_digits 32377 5 [2, 2, 2, 3, 19, 71] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_71 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_36457 : (36457 : ℕ).Prime :=
  lucas_digits 36457 5 [2, 2, 2, 3, 7, 7, 31] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_31 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_37171 : (37171 : ℕ).Prime :=
  lucas_digits 37171 3 [2, 3, 3, 5, 7, 59] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_59 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_38737 : (38737 : ℕ).Prime :=
  lucas_digits 38737 5 [2, 2, 2, 2, 3, 3, 269] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_269 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_38767 : (38767 : ℕ).Prime :=
  lucas_digits 38767 5 [2, 3, 7, 13, 71] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_71 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_43691 : (43691 : ℕ).Prime :=
  lucas_digits 43691 6 [2, 5, 17, 257] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_257 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_43987 : (43987 : ℕ).Prime :=
  lucas_digits 43987 2 [2, 3, 7331] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7331 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_48787 : (48787 : ℕ).Prime :=
  lucas_digits 48787 2 [2, 3, 47, 173] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_47 (list_checked_cons candidate_prime_173 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_49477 : (49477 : ℕ).Prime :=
  lucas_digits 49477 11 [2, 2, 3, 7, 19, 31] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_31 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_49481 : (49481 : ℕ).Prime :=
  lucas_digits 49481 3 [2, 2, 2, 5, 1237] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_1237 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_60889 : (60889 : ℕ).Prime :=
  lucas_digits 60889 21 [2, 2, 2, 3, 43, 59] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_59 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_61681 : (61681 : ℕ).Prime :=
  lucas_digits 61681 29 [2, 2, 2, 2, 3, 5, 257] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_257 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_65537 : (65537 : ℕ).Prime :=
  lucas_digits 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 list_checked_nil)))))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_69431 : (69431 : ℕ).Prime :=
  lucas_digits 69431 13 [2, 5, 53, 131] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_53 (list_checked_cons candidate_prime_131 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_76511 : (76511 : ℕ).Prime :=
  lucas_digits 76511 7 [2, 5, 7, 1093] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_1093 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_78233 : (78233 : ℕ).Prime :=
  lucas_digits 78233 3 [2, 2, 2, 7, 11, 127] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_127 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_86113 : (86113 : ℕ).Prime :=
  lucas_digits 86113 5 [2, 2, 2, 2, 2, 3, 3, 13, 23] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_23 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_86171 : (86171 : ℕ).Prime :=
  lucas_digits 86171 7 [2, 5, 7, 1231] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_1231 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_87211 : (87211 : ℕ).Prime :=
  lucas_digits 87211 13 [2, 3, 3, 3, 5, 17, 19] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_19 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_92737 : (92737 : ℕ).Prime :=
  lucas_digits 92737 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_23 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_108643 : (108643 : ℕ).Prime :=
  lucas_digits 108643 5 [2, 3, 19, 953] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_953 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_121369 : (121369 : ℕ).Prime :=
  lucas_digits 121369 7 [2, 2, 2, 3, 13, 389] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_389 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_122921 : (122921 : ℕ).Prime :=
  lucas_digits 122921 3 [2, 2, 2, 5, 7, 439] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_439 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_131071 : (131071 : ℕ).Prime :=
  lucas_digits 131071 3 [2, 3, 5, 17, 257] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_257 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_157649 : (157649 : ℕ).Prime :=
  lucas_digits 157649 3 [2, 2, 2, 2, 59, 167] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_59 (list_checked_cons candidate_prime_167 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_166571 : (166571 : ℕ).Prime :=
  lucas_digits 166571 2 [2, 5, 16657] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_16657 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_174763 : (174763 : ℕ).Prime :=
  lucas_digits 174763 17 [2, 3, 3, 7, 19, 73] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_73 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_174877 : (174877 : ℕ).Prime :=
  lucas_digits 174877 5 [2, 2, 3, 13, 19, 59] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_59 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_175949 : (175949 : ℕ).Prime :=
  lucas_digits 175949 2 [2, 2, 43987] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_43987 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_178481 : (178481 : ℕ).Prime :=
  lucas_digits 178481 3 [2, 2, 2, 2, 5, 23, 97] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_97 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_179951 : (179951 : ℕ).Prime :=
  lucas_digits 179951 7 [2, 5, 5, 59, 61] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_59 (list_checked_cons candidate_prime_61 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_181549 : (181549 : ℕ).Prime :=
  lucas_digits 181549 6 [2, 2, 3, 3, 3, 41, 41] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_41 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_201961 : (201961 : ℕ).Prime :=
  lucas_digits 201961 13 [2, 2, 2, 3, 3, 3, 5, 11, 17] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_17 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_224771 : (224771 : ℕ).Prime :=
  lucas_digits 224771 6 [2, 5, 7, 13, 13, 19] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_19 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_229153 : (229153 : ℕ).Prime :=
  lucas_digits 229153 15 [2, 2, 2, 2, 2, 3, 7, 11, 31] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_31 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_262657 : (262657 : ℕ).Prime :=
  lucas_digits 262657 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_19 list_checked_nil))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_268501 : (268501 : ℕ).Prime :=
  lucas_digits 268501 6 [2, 2, 3, 5, 5, 5, 179] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_179 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_274177 : (274177 : ℕ).Prime :=
  lucas_digits 274177 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_17 list_checked_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_290657 : (290657 : ℕ).Prime :=
  lucas_digits 290657 3 [2, 2, 2, 2, 2, 31, 293] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_293 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_340801 : (340801 : ℕ).Prime :=
  lucas_digits 340801 11 [2, 2, 2, 2, 2, 2, 3, 5, 5, 71] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_71 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_370451 : (370451 : ℕ).Prime :=
  lucas_digits 370451 7 [2, 5, 5, 31, 239] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_239 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_384773 : (384773 : ℕ).Prime :=
  lucas_digits 384773 3 [2, 2, 29, 31, 107] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_29 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_107 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_390347 : (390347 : ℕ).Prime :=
  lucas_digits 390347 2 [2, 11, 11, 1613] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_1613 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_521981 : (521981 : ℕ).Prime :=
  lucas_digits 521981 2 [2, 2, 5, 26099] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_26099 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_524287 : (524287 : ℕ).Prime :=
  lucas_digits 524287 3 [2, 3, 3, 3, 7, 19, 73] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_73 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_616387 : (616387 : ℕ).Prime :=
  lucas_digits 616387 2 [2, 3, 17, 6043] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_6043 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_649657 : (649657 : ℕ).Prime :=
  lucas_digits 649657 5 [2, 2, 2, 3, 3, 7, 1289] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_1289 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_672127 : (672127 : ℕ).Prime :=
  lucas_digits 672127 5 [2, 3, 7, 13, 1231] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_1231 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_699053 : (699053 : ℕ).Prime :=
  lucas_digits 699053 2 [2, 2, 174763] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_174763 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_747619 : (747619 : ℕ).Prime :=
  lucas_digits 747619 17 [2, 3, 53, 2351] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_53 (list_checked_cons candidate_prime_2351 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_858001 : (858001 : ℕ).Prime :=
  lucas_digits 858001 17 [2, 2, 2, 2, 3, 5, 5, 5, 11, 13] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_13 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1020797 : (1020797 : ℕ).Prime :=
  lucas_digits 1020797 2 [2, 2, 7, 36457] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_36457 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1210483 : (1210483 : ℕ).Prime :=
  lucas_digits 1210483 5 [2, 3, 3, 7, 13, 739] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_739 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1212847 : (1212847 : ℕ).Prime :=
  lucas_digits 1212847 5 [2, 3, 19, 10639] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_10639 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1310329 : (1310329 : ℕ).Prime :=
  lucas_digits 1310329 7 [2, 2, 2, 3, 3, 18199] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_18199 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2099863 : (2099863 : ℕ).Prime :=
  lucas_digits 2099863 3 [2, 3, 3, 43, 2713] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_2713 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2298041 : (2298041 : ℕ).Prime :=
  lucas_digits 2298041 13 [2, 2, 2, 5, 73, 787] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_787 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2473813 : (2473813 : ℕ).Prime :=
  lucas_digits 2473813 2 [2, 2, 3, 3, 11, 6247] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_6247 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2787601 : (2787601 : ℕ).Prime :=
  lucas_digits 2787601 7 [2, 2, 2, 2, 3, 5, 5, 23, 101] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_101 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2796203 : (2796203 : ℕ).Prime :=
  lucas_digits 2796203 5 [2, 23, 89, 683] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_89 (list_checked_cons candidate_prime_683 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2991673 : (2991673 : ℕ).Prime :=
  lucas_digits 2991673 7 [2, 2, 2, 3, 3, 37, 1123] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_37 (list_checked_cons candidate_prime_1123 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2998279 : (2998279 : ℕ).Prime :=
  lucas_digits 2998279 3 [2, 3, 3, 166571] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_166571 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_3415403 : (3415403 : ℕ).Prime :=
  lucas_digits 3415403 2 [2, 17, 17, 19, 311] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_311 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_3456749 : (3456749 : ℕ).Prime :=
  lucas_digits 3456749 3 [2, 2, 31, 61, 457] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_61 (list_checked_cons candidate_prime_457 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_4036961 : (4036961 : ℕ).Prime :=
  lucas_digits 4036961 3 [2, 2, 2, 2, 2, 5, 23, 1097] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_1097 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_5521693 : (5521693 : ℕ).Prime :=
  lucas_digits 5521693 5 [2, 2, 3, 11, 59, 709] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_59 (list_checked_cons candidate_prime_709 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_6700417 : (6700417 : ℕ).Prime :=
  lucas_digits 6700417 5 [2, 2, 2, 2, 2, 2, 2, 3, 17449] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_17449 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_7416361 : (7416361 : ℕ).Prime :=
  lucas_digits 7416361 11 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 109] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_109 list_checked_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_8060489 : (8060489 : ℕ).Prime :=
  lucas_digits 8060489 3 [2, 2, 2, 23, 71, 617] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_71 (list_checked_cons candidate_prime_617 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_8583937 : (8583937 : ℕ).Prime :=
  lucas_digits 8583937 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11177] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_11177 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_12112549 : (12112549 : ℕ).Prime :=
  lucas_digits 12112549 6 [2, 2, 3, 7, 41, 3517] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_3517 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_13264529 : (13264529 : ℕ).Prime :=
  lucas_digits 13264529 3 [2, 2, 2, 2, 31, 47, 569] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_47 (list_checked_cons candidate_prime_569 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_15358129 : (15358129 : ℕ).Prime :=
  lucas_digits 15358129 7 [2, 2, 2, 2, 3, 53, 6037] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_53 (list_checked_cons candidate_prime_6037 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_15790321 : (15790321 : ℕ).Prime :=
  lucas_digits 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_241 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_20394401 : (20394401 : ℕ).Prime :=
  lucas_digits 20394401 3 [2, 2, 2, 2, 2, 5, 5, 13, 37, 53] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_37 (list_checked_cons candidate_prime_53 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_21427369 : (21427369 : ℕ).Prime :=
  lucas_digits 21427369 7 [2, 2, 2, 3, 251, 3557] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_251 (list_checked_cons candidate_prime_3557 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_22366891 : (22366891 : ℕ).Prime :=
  lucas_digits 22366891 3 [2, 3, 3, 5, 7, 13, 2731] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_2731 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_29491321 : (29491321 : ℕ).Prime :=
  lucas_digits 29491321 17 [2, 2, 2, 3, 5, 53, 4637] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_53 (list_checked_cons candidate_prime_4637 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_33268033 : (33268033 : ℕ).Prime :=
  lucas_digits 33268033 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 37, 223] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_37 (list_checked_cons candidate_prime_223 list_checked_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_43249589 : (43249589 : ℕ).Prime :=
  lucas_digits 43249589 3 [2, 2, 31, 41, 47, 181] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_47 (list_checked_cons candidate_prime_181 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_47392381 : (47392381 : ℕ).Prime :=
  lucas_digits 47392381 6 [2, 2, 3, 3, 5, 7, 29, 1297] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_29 (list_checked_cons candidate_prime_1297 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_48912491 : (48912491 : ℕ).Prime :=
  lucas_digits 48912491 10 [2, 5, 11, 23, 19333] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_19333 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_67254877 : (67254877 : ℕ).Prime :=
  lucas_digits 67254877 2 [2, 2, 3, 3, 13, 131, 1097] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_131 (list_checked_cons candidate_prime_1097 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_88736771 : (88736771 : ℕ).Prime :=
  lucas_digits 88736771 2 [2, 5, 17, 521981] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_521981 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_104124649 : (104124649 : ℕ).Prime :=
  lucas_digits 104124649 7 [2, 2, 2, 3, 53, 109, 751] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_53 (list_checked_cons candidate_prime_109 (list_checked_cons candidate_prime_751 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_105465631 : (105465631 : ℕ).Prime :=
  lucas_digits 105465631 3 [2, 3, 5, 263, 13367] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_263 (list_checked_cons candidate_prime_13367 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_112901153 : (112901153 : ℕ).Prime :=
  lucas_digits 112901153 3 [2, 2, 2, 2, 2, 7, 13, 137, 283] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_137 (list_checked_cons candidate_prime_283 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_119782433 : (119782433 : ℕ).Prime :=
  lucas_digits 119782433 3 [2, 2, 2, 2, 2, 7, 11, 173, 281] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_173 (list_checked_cons candidate_prime_281 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_138103711 : (138103711 : ℕ).Prime :=
  lucas_digits 138103711 3 [2, 3, 5, 359, 12823] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_359 (list_checked_cons candidate_prime_12823 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_160465489 : (160465489 : ℕ).Prime :=
  lucas_digits 160465489 17 [2, 2, 2, 2, 3, 19, 175949] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_175949 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_164511353 : (164511353 : ℕ).Prime :=
  lucas_digits 164511353 3 [2, 2, 2, 41, 59, 8501] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_59 (list_checked_cons candidate_prime_8501 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_202029703 : (202029703 : ℕ).Prime :=
  lucas_digits 202029703 3 [2, 3, 7, 79, 60889] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_79 (list_checked_cons candidate_prime_60889 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_224968241 : (224968241 : ℕ).Prime :=
  lucas_digits 224968241 6 [2, 2, 2, 2, 5, 7, 31, 12959] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_12959 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_308761441 : (308761441 : ℕ).Prime :=
  lucas_digits 308761441 17 [2, 2, 2, 2, 2, 3, 5, 13, 49481] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_49481 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_408485041 : (408485041 : ℕ).Prime :=
  lucas_digits 408485041 14 [2, 2, 2, 2, 3, 5, 643, 2647] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_643 (list_checked_cons candidate_prime_2647 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_586477649 : (586477649 : ℕ).Prime :=
  lucas_digits 586477649 3 [2, 2, 2, 2, 53, 181, 3821] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_53 (list_checked_cons candidate_prime_181 (list_checked_cons candidate_prime_3821 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_715827883 : (715827883 : ℕ).Prime :=
  lucas_digits 715827883 5 [2, 3, 7, 11, 31, 151, 331] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_151 (list_checked_cons candidate_prime_331 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_745988807 : (745988807 : ℕ).Prime :=
  lucas_digits 745988807 5 [2, 107, 109, 31981] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_107 (list_checked_cons candidate_prime_109 (list_checked_cons candidate_prime_31981 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1098372973 : (1098372973 : ℕ).Prime :=
  lucas_digits 1098372973 5 [2, 2, 3, 37, 2473813] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_37 (list_checked_cons candidate_prime_2473813 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1326700741 : (1326700741 : ℕ).Prime :=
  lucas_digits 1326700741 13 [2, 2, 3, 5, 17, 17, 76511] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_76511 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1824726041 : (1824726041 : ℕ).Prime :=
  lucas_digits 1824726041 3 [2, 2, 2, 5, 37, 59, 20897] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_37 (list_checked_cons candidate_prime_59 (list_checked_cons candidate_prime_20897 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1884103651 : (1884103651 : ℕ).Prime :=
  lucas_digits 1884103651 15 [2, 3, 3, 5, 5, 11, 13, 19, 23, 67] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_67 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2015036747 : (2015036747 : ℕ).Prime :=
  lucas_digits 2015036747 2 [2, 1499, 672127] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_1499 (list_checked_cons candidate_prime_672127 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2147483647 : (2147483647 : ℕ).Prime :=
  lucas_digits 2147483647 7 [2, 3, 3, 7, 11, 31, 151, 331] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_151 (list_checked_cons candidate_prime_331 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2931542417 : (2931542417 : ℕ).Prime :=
  lucas_digits 2931542417 3 [2, 2, 2, 2, 11, 1913, 8707] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_1913 (list_checked_cons candidate_prime_8707 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_3173389601 : (3173389601 : ℕ).Prime :=
  lucas_digits 3173389601 6 [2, 2, 2, 2, 2, 5, 5, 571, 6947] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_571 (list_checked_cons candidate_prime_6947 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_3770202641 : (3770202641 : ℕ).Prime :=
  lucas_digits 3770202641 11 [2, 2, 2, 2, 5, 31, 139, 10937] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_139 (list_checked_cons candidate_prime_10937 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_6113571371 : (6113571371 : ℕ).Prime :=
  lucas_digits 6113571371 2 [2, 5, 179, 3415403] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_179 (list_checked_cons candidate_prime_3415403 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_7830118297 : (7830118297 : ℕ).Prime :=
  lucas_digits 7830118297 5 [2, 2, 2, 3, 3, 7, 11, 13, 108643] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_108643 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_8831418697 : (8831418697 : ℕ).Prime :=
  lucas_digits 8831418697 15 [2, 2, 2, 3, 3, 41, 2991673] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_2991673 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_23140471537 : (23140471537 : ℕ).Prime :=
  lucas_digits 23140471537 43 [2, 2, 2, 2, 3, 3, 7, 13, 17, 109, 953] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_109 (list_checked_cons candidate_prime_953 list_checked_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_25829691707 : (25829691707 : ℕ).Prime :=
  lucas_digits 25829691707 5 [2, 7, 13, 2909, 48787] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_2909 (list_checked_cons candidate_prime_48787 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_27050332021 : (27050332021 : ℕ).Prime :=
  lucas_digits 27050332021 2 [2, 2, 3, 5, 1217, 370451] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_1217 (list_checked_cons candidate_prime_370451 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_35532364099 : (35532364099 : ℕ).Prime :=
  lucas_digits 35532364099 10 [2, 3, 7, 11, 229, 263, 1277] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_229 (list_checked_cons candidate_prime_263 (list_checked_cons candidate_prime_1277 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_36650387593 : (36650387593 : ℕ).Prime :=
  lucas_digits 36650387593 5 [2, 2, 2, 3, 3, 7, 13, 19, 37, 73, 109] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_37 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_109 list_checked_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_43872038849 : (43872038849 : ℕ).Prime :=
  lucas_digits 43872038849 3 [2, 2, 2, 2, 2, 2, 11, 41, 307, 4951] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_307 (list_checked_cons candidate_prime_4951 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_77158673929 : (77158673929 : ℕ).Prime :=
  lucas_digits 77158673929 11 [2, 2, 2, 3, 3, 3, 7, 73, 699053] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_699053 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_104399276341 : (104399276341 : ℕ).Prime :=
  lucas_digits 104399276341 6 [2, 2, 3, 5, 59, 29491321] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_59 (list_checked_cons candidate_prime_29491321 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_165768537521 : (165768537521 : ℕ).Prime :=
  lucas_digits 165768537521 3 [2, 2, 2, 2, 5, 47, 2887, 15271] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_47 (list_checked_cons candidate_prime_2887 (list_checked_cons candidate_prime_15271 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_368140581013 : (368140581013 : ℕ).Prime :=
  lucas_digits 368140581013 6 [2, 2, 3, 61, 12973, 38767] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_61 (list_checked_cons candidate_prime_12973 (list_checked_cons candidate_prime_38767 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_487824887233 : (487824887233 : ℕ).Prime :=
  lucas_digits 487824887233 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 1091, 28751] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_1091 (list_checked_cons candidate_prime_28751 list_checked_nil))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_667055378149 : (667055378149 : ℕ).Prime :=
  lucas_digits 667055378149 6 [2, 2, 3, 61, 251, 1049, 3461] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_61 (list_checked_cons candidate_prime_251 (list_checked_cons candidate_prime_1049 (list_checked_cons candidate_prime_3461 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1113491139767 : (1113491139767 : ℕ).Prime :=
  lucas_digits 1113491139767 5 [2, 79, 821, 8583937] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_79 (list_checked_cons candidate_prime_821 (list_checked_cons candidate_prime_8583937 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2932031007403 : (2932031007403 : ℕ).Prime :=
  lucas_digits 2932031007403 3 [2, 3, 7, 7, 43, 127, 337, 5419] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_127 (list_checked_cons candidate_prime_337 (list_checked_cons candidate_prime_5419 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_3203431780337 : (3203431780337 : ℕ).Prime :=
  lucas_digits 3203431780337 3 [2, 2, 2, 2, 59, 421, 8060489] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_59 (list_checked_cons candidate_prime_421 (list_checked_cons candidate_prime_8060489 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_5112697847507 : (5112697847507 : ℕ).Prime :=
  lucas_digits 5112697847507 2 [2, 43, 1787, 33268033] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_1787 (list_checked_cons candidate_prime_33268033 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_5895671065241 : (5895671065241 : ℕ).Prime :=
  lucas_digits 5895671065241 6 [2, 2, 2, 5, 11, 151, 88736771] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_151 (list_checked_cons candidate_prime_88736771 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_9361973132609 : (9361973132609 : ℕ).Prime :=
  lucas_digits 9361973132609 3 [2, 2, 2, 2, 2, 2, 19, 73, 105465631] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_105465631 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_11791342130483 : (11791342130483 : ℕ).Prime :=
  lucas_digits 11791342130483 2 [2, 5895671065241] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5895671065241 list_checked_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_13528921548413 : (13528921548413 : ℕ).Prime :=
  lucas_digits 13528921548413 2 [2, 2, 19, 73, 1861, 1310329] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_1861 (list_checked_cons candidate_prime_1310329 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_28059810762433 : (28059810762433 : ℕ).Prime :=
  lucas_digits 28059810762433 5 [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_53 (list_checked_cons candidate_prime_67254877 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_67280421310721 : (67280421310721 : ℕ).Prime :=
  lucas_digits 67280421310721 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 47, 373, 2998279] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_47 (list_checked_cons candidate_prime_373 (list_checked_cons candidate_prime_2998279 list_checked_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_345767385170491 : (345767385170491 : ℕ).Prime :=
  lucas_digits 345767385170491 7 [2, 3, 5, 23, 211, 3853, 616387] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_211 (list_checked_cons candidate_prime_3853 (list_checked_cons candidate_prime_616387 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1801439824104653 : (1801439824104653 : ℕ).Prime :=
  lucas_digits 1801439824104653 3 [2, 2, 31, 53, 157, 601, 1613, 1801] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_53 (list_checked_cons candidate_prime_157 (list_checked_cons candidate_prime_601 (list_checked_cons candidate_prime_1613 (list_checked_cons candidate_prime_1801 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2646507710984041 : (2646507710984041 : ℕ).Prime :=
  lucas_digits 2646507710984041 13 [2, 2, 2, 3, 3, 3, 5, 23, 97, 1098372973] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_97 (list_checked_cons candidate_prime_1098372973 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_581283643249112959 : (581283643249112959 : ℕ).Prime :=
  lucas_digits 581283643249112959 6 [2, 3, 3, 7, 11, 31, 13528921548413] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_13528921548413 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_768614336404564651 : (768614336404564651 : ℕ).Prime :=
  lucas_digits 768614336404564651 3 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_61 (list_checked_cons candidate_prime_151 (list_checked_cons candidate_prime_331 (list_checked_cons candidate_prime_1321 list_checked_nil))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1100876018364883721 : (1100876018364883721 : ℕ).Prime :=
  lucas_digits 1100876018364883721 3 [2, 2, 2, 5, 17, 97, 617, 27050332021] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_97 (list_checked_cons candidate_prime_617 (list_checked_cons candidate_prime_27050332021 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1795918038741070627 : (1795918038741070627 : ℕ).Prime :=
  lucas_digits 1795918038741070627 3 [2, 3, 73, 811, 12377, 408485041] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_811 (list_checked_cons candidate_prime_12377 (list_checked_cons candidate_prime_408485041 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2305843009213693951 : (2305843009213693951 : ℕ).Prime :=
  lucas_digits 2305843009213693951 37 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_61 (list_checked_cons candidate_prime_151 (list_checked_cons candidate_prime_331 (list_checked_cons candidate_prime_1321 list_checked_nil)))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_13753593975618284111 : (13753593975618284111 : ℕ).Prime :=
  lucas_digits 13753593975618284111 11 [2, 5, 224968241, 6113571371] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_224968241 (list_checked_cons candidate_prime_6113571371 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_16910977804748891839 : (16910977804748891839 : ℕ).Prime :=
  lucas_digits 16910977804748891839 3 [2, 3, 3, 3, 3, 3, 13, 227, 11791342130483] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_227 (list_checked_cons candidate_prime_11791342130483 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_1141629180401976895873 : (1141629180401976895873 : ℕ).Prime :=
  lucas_digits 1141629180401976895873 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 31, 593, 390347, 138103711] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_593 (list_checked_cons candidate_prime_390347 (list_checked_cons candidate_prime_138103711 list_checked_nil))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_5302306226370307681801 : (5302306226370307681801 : ℕ).Prime :=
  lucas_digits 5302306226370307681801 11 [2, 2, 2, 3, 3, 3, 5, 5, 7, 13, 37, 73, 109, 36650387593] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_37 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_109 (list_checked_cons candidate_prime_36650387593 list_checked_nil)))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_201487636602438195784363 : (201487636602438195784363 : ℕ).Prime :=
  lucas_digits 201487636602438195784363 3 [2, 3, 7, 79, 2731, 8191, 121369, 22366891] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_79 (list_checked_cons candidate_prime_2731 (list_checked_cons candidate_prime_8191 (list_checked_cons candidate_prime_121369 (list_checked_cons candidate_prime_22366891 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_870035986098720987332873 : (870035986098720987332873 : ℕ).Prime :=
  lucas_digits 870035986098720987332873 3 [2, 2, 2, 59, 109, 16910977804748891839] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_59 (list_checked_cons candidate_prime_109 (list_checked_cons candidate_prime_16910977804748891839 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_2077756847362348863128179 : (2077756847362348863128179 : ℕ).Prime :=
  lucas_digits 2077756847362348863128179 3 [2, 3, 29, 109, 21427369, 5112697847507] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_29 (list_checked_cons candidate_prime_109 (list_checked_cons candidate_prime_21427369 (list_checked_cons candidate_prime_5112697847507 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_3930642404161115957412877 : (3930642404161115957412877 : ℕ).Prime :=
  lucas_digits 3930642404161115957412877 5 [2, 2, 3, 3, 71, 747619, 1020797, 2015036747] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_71 (list_checked_cons candidate_prime_747619 (list_checked_cons candidate_prime_1020797 (list_checked_cons candidate_prime_2015036747 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_13842607235828485645766393 : (13842607235828485645766393 : ℕ).Prime :=
  lucas_digits 13842607235828485645766393 3 [2, 2, 2, 97, 1297, 13753593975618284111] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_97 (list_checked_cons candidate_prime_1297 (list_checked_cons candidate_prime_13753593975618284111 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_291280009243618888211558641 : (291280009243618888211558641 : ℕ).Prime :=
  lucas_digits 291280009243618888211558641 17 [2, 2, 2, 2, 3, 5, 23, 89, 353, 397, 683, 2113, 2931542417] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_89 (list_checked_cons candidate_prime_353 (list_checked_cons candidate_prime_397 (list_checked_cons candidate_prime_683 (list_checked_cons candidate_prime_2113 (list_checked_cons candidate_prime_2931542417 list_checked_nil))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_84115747449047881488635567801 : (84115747449047881488635567801 : ℕ).Prime :=
  lucas_digits 84115747449047881488635567801 3 [2, 2, 2, 5, 5, 107, 3930642404161115957412877] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_107 (list_checked_cons candidate_prime_3930642404161115957412877 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_162259276829213363391578010288127 : (162259276829213363391578010288127 : ℕ).Prime :=
  lucas_digits 162259276829213363391578010288127 3 [2, 3, 107, 6361, 69431, 20394401, 28059810762433] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_107 (list_checked_cons candidate_prime_6361 (list_checked_cons candidate_prime_69431 (list_checked_cons candidate_prime_20394401 (list_checked_cons candidate_prime_28059810762433 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_56713727820156410577229101238628035243 : (56713727820156410577229101238628035243 : ℕ).Prime :=
  lucas_digits 56713727820156410577229101238628035243 3 [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_127 (list_checked_cons candidate_prime_337 (list_checked_cons candidate_prime_5419 (list_checked_cons candidate_prime_92737 (list_checked_cons candidate_prime_649657 (list_checked_cons candidate_prime_77158673929 list_checked_nil)))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem candidate_prime_170141183460469231731687303715884105727 : (170141183460469231731687303715884105727 : ℕ).Prime :=
  lucas_digits 170141183460469231731687303715884105727 43 [2, 3, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] (by decide +kernel)
    (list_checked_cons candidate_prime_2 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_127 (list_checked_cons candidate_prime_337 (list_checked_cons candidate_prime_5419 (list_checked_cons candidate_prime_92737 (list_checked_cons candidate_prime_649657 (list_checked_cons candidate_prime_77158673929 list_checked_nil))))))))))))))) (by decide +kernel)

end SolverBFermatRun

namespace SolverBFermatRun

open OMA.S_oeis_a230668

set_option maxRecDepth 8192 in
theorem excludes_cofactor_3 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=3*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 3 (by decide) [3] (by decide +kernel)
    (list_checked_cons candidate_prime_3 list_checked_nil) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_5 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=5*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 5 (by decide) [3, 5] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 list_checked_nil)) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_15 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=15*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 15 (by decide) [3, 43, 127] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_127 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_21 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=21*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 21 (by decide) [3, 5, 5, 11, 31, 41] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_41 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_33 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=33*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 33 (by decide) [3, 5, 17, 257, 65537] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_257 (list_checked_cons candidate_prime_65537 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_35 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=35*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 35 (by decide) [3, 43691, 131071] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_43691 (list_checked_cons candidate_prime_131071 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_39 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=39*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 39 (by decide) [3, 174763, 524287] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_174763 (list_checked_cons candidate_prime_524287 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_51 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=51*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 51 (by decide) [3, 11, 31, 251, 601, 1801, 4051] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_251 (list_checked_cons candidate_prime_601 (list_checked_cons candidate_prime_1801 (list_checked_cons candidate_prime_4051 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_55 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=55*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 55 (by decide) [3, 3, 3, 3, 7, 19, 73, 87211, 262657] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_87211 (list_checked_cons candidate_prime_262657 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_57 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=57*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 57 (by decide) [3, 5, 17, 29, 43, 113, 127, 15790321] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_29 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_113 (list_checked_cons candidate_prime_127 (list_checked_cons candidate_prime_15790321 list_checked_nil)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_65 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=65*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 65 (by decide) [3, 5, 17, 257, 641, 65537, 6700417] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_257 (list_checked_cons candidate_prime_641 (list_checked_cons candidate_prime_65537 (list_checked_cons candidate_prime_6700417 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_69 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=69*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 69 (by decide) [3, 5, 137, 953, 26317, 43691, 131071] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_137 (list_checked_cons candidate_prime_953 (list_checked_cons candidate_prime_26317 (list_checked_cons candidate_prime_43691 (list_checked_cons candidate_prime_131071 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_85 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=85*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 85 (by decide) [3, 3, 5, 7, 7, 13, 29, 43, 113, 127, 337, 1429, 5419, 14449] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_29 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_113 (list_checked_cons candidate_prime_127 (list_checked_cons candidate_prime_337 (list_checked_cons candidate_prime_1429 (list_checked_cons candidate_prime_5419 (list_checked_cons candidate_prime_14449 list_checked_nil)))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_87 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=87*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 87 (by decide) [3, 431, 9719, 2099863, 2932031007403] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_431 (list_checked_cons candidate_prime_9719 (list_checked_cons candidate_prime_2099863 (list_checked_cons candidate_prime_2932031007403 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_93 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=93*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 93 (by decide) [3, 5, 47, 277, 1013, 1657, 30269, 178481, 2796203] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_47 (list_checked_cons candidate_prime_277 (list_checked_cons candidate_prime_1013 (list_checked_cons candidate_prime_1657 (list_checked_cons candidate_prime_30269 (list_checked_cons candidate_prime_178481 (list_checked_cons candidate_prime_2796203 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_95 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=95*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 95 (by decide) [3, 283, 2351, 4513, 13264529, 165768537521] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_283 (list_checked_cons candidate_prime_2351 (list_checked_cons candidate_prime_4513 (list_checked_cons candidate_prime_13264529 (list_checked_cons candidate_prime_165768537521 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_105 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=105*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 105 (by decide) [3, 5, 17, 53, 157, 1613, 2731, 8191, 858001, 308761441] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_53 (list_checked_cons candidate_prime_157 (list_checked_cons candidate_prime_1613 (list_checked_cons candidate_prime_2731 (list_checked_cons candidate_prime_8191 (list_checked_cons candidate_prime_858001 (list_checked_cons candidate_prime_308761441 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_111 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=111*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 111 (by decide) [3, 11, 11, 23, 31, 89, 683, 881, 2971, 3191, 201961, 48912491] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_89 (list_checked_cons candidate_prime_683 (list_checked_cons candidate_prime_881 (list_checked_cons candidate_prime_2971 (list_checked_cons candidate_prime_3191 (list_checked_cons candidate_prime_201961 (list_checked_cons candidate_prime_48912491 list_checked_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_115 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=115*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 115 (by decide) [3, 3, 7, 571, 32377, 174763, 524287, 1212847, 160465489] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_571 (list_checked_cons candidate_prime_32377 (list_checked_cons candidate_prime_174763 (list_checked_cons candidate_prime_524287 (list_checked_cons candidate_prime_1212847 (list_checked_cons candidate_prime_160465489 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_123 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=123*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 123 (by decide) [3, 768614336404564651, 2305843009213693951] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_768614336404564651 (list_checked_cons candidate_prime_2305843009213693951 list_checked_nil))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_129 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=129*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 129 (by decide) [3, 5, 17, 257, 641, 65537, 274177, 6700417, 67280421310721] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_257 (list_checked_cons candidate_prime_641 (list_checked_cons candidate_prime_65537 (list_checked_cons candidate_prime_274177 (list_checked_cons candidate_prime_6700417 (list_checked_cons candidate_prime_67280421310721 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_141 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=141*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 141 (by decide) [3, 5, 5, 11, 29, 31, 41, 43, 71, 113, 127, 281, 86171, 122921, 7416361, 47392381] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_29 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_71 (list_checked_cons candidate_prime_113 (list_checked_cons candidate_prime_127 (list_checked_cons candidate_prime_281 (list_checked_cons candidate_prime_86171 (list_checked_cons candidate_prime_122921 (list_checked_cons candidate_prime_7416361 (list_checked_cons candidate_prime_47392381 list_checked_nil)))))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_145 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=145*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 145 (by decide) [3, 3, 3, 5, 7, 13, 17, 19, 37, 73, 97, 109, 241, 257, 433, 577, 673, 38737, 487824887233] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_37 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_97 (list_checked_cons candidate_prime_109 (list_checked_cons candidate_prime_241 (list_checked_cons candidate_prime_257 (list_checked_cons candidate_prime_433 (list_checked_cons candidate_prime_577 (list_checked_cons candidate_prime_673 (list_checked_cons candidate_prime_38737 (list_checked_cons candidate_prime_487824887233 list_checked_nil))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_147 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=147*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 147 (by decide) [3, 439, 1753, 2298041, 9361973132609, 1795918038741070627] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_439 (list_checked_cons candidate_prime_1753 (list_checked_cons candidate_prime_2298041 (list_checked_cons candidate_prime_9361973132609 (list_checked_cons candidate_prime_1795918038741070627 list_checked_nil)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_155 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=155*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 155 (by decide) [3, 23, 43, 89, 127, 617, 683, 78233, 35532364099, 581283643249112959] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_89 (list_checked_cons candidate_prime_127 (list_checked_cons candidate_prime_617 (list_checked_cons candidate_prime_683 (list_checked_cons candidate_prime_78233 (list_checked_cons candidate_prime_35532364099 (list_checked_cons candidate_prime_581283643249112959 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_159 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=159*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 159 (by decide) [3, 2687, 202029703, 1113491139767, 201487636602438195784363] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_2687 (list_checked_cons candidate_prime_202029703 (list_checked_cons candidate_prime_1113491139767 (list_checked_cons candidate_prime_201487636602438195784363 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_165 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=165*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 165 (by decide) [3, 5, 83, 10169, 13367, 181549, 12112549, 43249589, 164511353, 8831418697] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_83 (list_checked_cons candidate_prime_10169 (list_checked_cons candidate_prime_13367 (list_checked_cons candidate_prime_181549 (list_checked_cons candidate_prime_12112549 (list_checked_cons candidate_prime_43249589 (list_checked_cons candidate_prime_164511353 (list_checked_cons candidate_prime_8831418697 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_177 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=177*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 177 (by decide) [3, 5, 17, 23, 89, 257, 353, 397, 683, 2113, 229153, 119782433, 2931542417, 43872038849] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_23 (list_checked_cons candidate_prime_89 (list_checked_cons candidate_prime_257 (list_checked_cons candidate_prime_353 (list_checked_cons candidate_prime_397 (list_checked_cons candidate_prime_683 (list_checked_cons candidate_prime_2113 (list_checked_cons candidate_prime_229153 (list_checked_cons candidate_prime_119782433 (list_checked_cons candidate_prime_2931542417 (list_checked_cons candidate_prime_43872038849 list_checked_nil)))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_183 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=183*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 183 (by decide) [3, 43, 127, 911, 2731, 8191, 224771, 1210483, 112901153, 23140471537, 25829691707] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_43 (list_checked_cons candidate_prime_127 (list_checked_cons candidate_prime_911 (list_checked_cons candidate_prime_2731 (list_checked_cons candidate_prime_8191 (list_checked_cons candidate_prime_224771 (list_checked_cons candidate_prime_1210483 (list_checked_cons candidate_prime_112901153 (list_checked_cons candidate_prime_23140471537 (list_checked_cons candidate_prime_25829691707 list_checked_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_185 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=185*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 185 (by decide) [3, 5, 17, 47, 277, 1013, 1657, 30269, 178481, 2796203, 291280009243618888211558641] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_47 (list_checked_cons candidate_prime_277 (list_checked_cons candidate_prime_1013 (list_checked_cons candidate_prime_1657 (list_checked_cons candidate_prime_30269 (list_checked_cons candidate_prime_178481 (list_checked_cons candidate_prime_2796203 (list_checked_cons candidate_prime_291280009243618888211558641 list_checked_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_195 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=195*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 195 (by decide) [3, 971, 1553, 11447, 31817, 1100876018364883721, 13842607235828485645766393] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_971 (list_checked_cons candidate_prime_1553 (list_checked_cons candidate_prime_11447 (list_checked_cons candidate_prime_31817 (list_checked_cons candidate_prime_1100876018364883721 (list_checked_cons candidate_prime_13842607235828485645766393 list_checked_nil))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_201 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=201*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 201 (by decide) [3, 5, 5, 5, 11, 17, 31, 41, 101, 251, 401, 601, 1801, 4051, 8101, 61681, 268501, 340801, 2787601, 3173389601] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_41 (list_checked_cons candidate_prime_101 (list_checked_cons candidate_prime_251 (list_checked_cons candidate_prime_401 (list_checked_cons candidate_prime_601 (list_checked_cons candidate_prime_1801 (list_checked_cons candidate_prime_4051 (list_checked_cons candidate_prime_8101 (list_checked_cons candidate_prime_61681 (list_checked_cons candidate_prime_268501 (list_checked_cons candidate_prime_340801 (list_checked_cons candidate_prime_2787601 (list_checked_cons candidate_prime_3173389601 list_checked_nil)))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_205 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=205*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 205 (by decide) [3, 3, 5, 7, 13, 103, 137, 307, 409, 953, 2143, 2857, 3061, 6529, 11119, 13669, 26317, 43691, 131071, 1326700741] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_13 (list_checked_cons candidate_prime_103 (list_checked_cons candidate_prime_137 (list_checked_cons candidate_prime_307 (list_checked_cons candidate_prime_409 (list_checked_cons candidate_prime_953 (list_checked_cons candidate_prime_2143 (list_checked_cons candidate_prime_2857 (list_checked_cons candidate_prime_3061 (list_checked_cons candidate_prime_6529 (list_checked_cons candidate_prime_11119 (list_checked_cons candidate_prime_13669 (list_checked_cons candidate_prime_26317 (list_checked_cons candidate_prime_43691 (list_checked_cons candidate_prime_131071 (list_checked_cons candidate_prime_1326700741 list_checked_nil)))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_213 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=213*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 213 (by decide) [3, 5, 107, 6361, 69431, 15358129, 20394401, 586477649, 28059810762433, 1801439824104653] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_107 (list_checked_cons candidate_prime_6361 (list_checked_cons candidate_prime_69431 (list_checked_cons candidate_prime_15358129 (list_checked_cons candidate_prime_20394401 (list_checked_cons candidate_prime_586477649 (list_checked_cons candidate_prime_28059810762433 (list_checked_cons candidate_prime_1801439824104653 list_checked_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_215 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=215*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 215 (by decide) [3, 643, 84115747449047881488635567801, 162259276829213363391578010288127] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_643 (list_checked_cons candidate_prime_84115747449047881488635567801 (list_checked_cons candidate_prime_162259276829213363391578010288127 list_checked_nil)))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_219 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=219*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 219 (by decide) [3, 104124649, 745988807, 870035986098720987332873, 2077756847362348863128179] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_104124649 (list_checked_cons candidate_prime_745988807 (list_checked_cons candidate_prime_870035986098720987332873 (list_checked_cons candidate_prime_2077756847362348863128179 list_checked_nil))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_231 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=231*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 231 (by decide) [3, 11, 31, 47, 691, 14951, 178481, 2796203, 4036961, 1884103651, 345767385170491, 2646507710984041] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_11 (list_checked_cons candidate_prime_31 (list_checked_cons candidate_prime_47 (list_checked_cons candidate_prime_691 (list_checked_cons candidate_prime_14951 (list_checked_cons candidate_prime_178481 (list_checked_cons candidate_prime_2796203 (list_checked_cons candidate_prime_4036961 (list_checked_cons candidate_prime_1884103651 (list_checked_cons candidate_prime_345767385170491 (list_checked_cons candidate_prime_2646507710984041 list_checked_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_235 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=235*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 235 (by decide) [3, 3, 3, 7, 19, 73, 79, 937, 2731, 6553, 8191, 86113, 121369, 22366891, 7830118297, 5302306226370307681801] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_7 (list_checked_cons candidate_prime_19 (list_checked_cons candidate_prime_73 (list_checked_cons candidate_prime_79 (list_checked_cons candidate_prime_937 (list_checked_cons candidate_prime_2731 (list_checked_cons candidate_prime_6553 (list_checked_cons candidate_prime_8191 (list_checked_cons candidate_prime_86113 (list_checked_cons candidate_prime_121369 (list_checked_cons candidate_prime_22366891 (list_checked_cons candidate_prime_7830118297 (list_checked_cons candidate_prime_5302306226370307681801 list_checked_nil)))))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_237 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=237*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 237 (by decide) [3, 5, 1181, 2833, 3541, 37171, 157649, 174877, 179951, 5521693, 1824726041, 104399276341, 3203431780337] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_1181 (list_checked_cons candidate_prime_2833 (list_checked_cons candidate_prime_3541 (list_checked_cons candidate_prime_37171 (list_checked_cons candidate_prime_157649 (list_checked_cons candidate_prime_174877 (list_checked_cons candidate_prime_179951 (list_checked_cons candidate_prime_5521693 (list_checked_cons candidate_prime_1824726041 (list_checked_cons candidate_prime_104399276341 (list_checked_cons candidate_prime_3203431780337 list_checked_nil))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_245 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=245*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 245 (by decide) [3, 5, 733, 1709, 3456749, 368140581013, 667055378149, 768614336404564651, 2305843009213693951] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_733 (list_checked_cons candidate_prime_1709 (list_checked_cons candidate_prime_3456749 (list_checked_cons candidate_prime_368140581013 (list_checked_cons candidate_prime_667055378149 (list_checked_cons candidate_prime_768614336404564651 (list_checked_cons candidate_prime_2305843009213693951 list_checked_nil))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_249 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=249*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 249 (by decide) [3, 5, 17, 5581, 8681, 49477, 290657, 384773, 715827883, 2147483647, 3770202641, 1141629180401976895873] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_5 (list_checked_cons candidate_prime_17 (list_checked_cons candidate_prime_5581 (list_checked_cons candidate_prime_8681 (list_checked_cons candidate_prime_49477 (list_checked_cons candidate_prime_290657 (list_checked_cons candidate_prime_384773 (list_checked_cons candidate_prime_715827883 (list_checked_cons candidate_prime_2147483647 (list_checked_cons candidate_prime_3770202641 (list_checked_cons candidate_prime_1141629180401976895873 list_checked_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem excludes_cofactor_255 : ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=255*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  prime_factor_row _ rfl 255 (by decide) [3, 56713727820156410577229101238628035243, 170141183460469231731687303715884105727] (by decide +kernel)
    (list_checked_cons candidate_prime_3 (list_checked_cons candidate_prime_56713727820156410577229101238628035243 (list_checked_cons candidate_prime_170141183460469231731687303715884105727 list_checked_nil))) (by decide +kernel)

theorem every_row : ∀ h ∈ ([3, 5, 15, 21, 33, 35, 39, 51, 55, 57, 65, 69, 85, 87, 93, 95, 105, 111, 115, 123, 129, 141, 145, 147, 155, 159, 165, 177, 183, 185, 195, 201, 205, 213, 215, 219, 231, 235, 237, 245, 249, 255] : List ℕ), ∀ m q j : ℕ, 17 ≤ m → m%20=3 → j < 5 → q.Prime → m+2*j=h*q → ¬∀ i : ℕ,i < 5 → Good (m+2*i) :=
  (list_checked_cons excludes_cofactor_3 (list_checked_cons excludes_cofactor_5 (list_checked_cons excludes_cofactor_15 (list_checked_cons excludes_cofactor_21 (list_checked_cons excludes_cofactor_33 (list_checked_cons excludes_cofactor_35 (list_checked_cons excludes_cofactor_39 (list_checked_cons excludes_cofactor_51 (list_checked_cons excludes_cofactor_55 (list_checked_cons excludes_cofactor_57 (list_checked_cons excludes_cofactor_65 (list_checked_cons excludes_cofactor_69 (list_checked_cons excludes_cofactor_85 (list_checked_cons excludes_cofactor_87 (list_checked_cons excludes_cofactor_93 (list_checked_cons excludes_cofactor_95 (list_checked_cons excludes_cofactor_105 (list_checked_cons excludes_cofactor_111 (list_checked_cons excludes_cofactor_115 (list_checked_cons excludes_cofactor_123 (list_checked_cons excludes_cofactor_129 (list_checked_cons excludes_cofactor_141 (list_checked_cons excludes_cofactor_145 (list_checked_cons excludes_cofactor_147 (list_checked_cons excludes_cofactor_155 (list_checked_cons excludes_cofactor_159 (list_checked_cons excludes_cofactor_165 (list_checked_cons excludes_cofactor_177 (list_checked_cons excludes_cofactor_183 (list_checked_cons excludes_cofactor_185 (list_checked_cons excludes_cofactor_195 (list_checked_cons excludes_cofactor_201 (list_checked_cons excludes_cofactor_205 (list_checked_cons excludes_cofactor_213 (list_checked_cons excludes_cofactor_215 (list_checked_cons excludes_cofactor_219 (list_checked_cons excludes_cofactor_231 (list_checked_cons excludes_cofactor_235 (list_checked_cons excludes_cofactor_237 (list_checked_cons excludes_cofactor_245 (list_checked_cons excludes_cofactor_249 (list_checked_cons excludes_cofactor_255 list_checked_nil))))))))))))))))))))))))))))))))))))))))))

theorem eligible_small (h : ℕ) (lim : h ≤ 255) (oddh : h%2=1) (small : 3∣h ∨ 5∣h) (sq3 : ¬9∣h) (sq5 : ¬25∣h) : h∈([3, 5, 15, 21, 33, 35, 39, 51, 55, 57, 65, 69, 85, 87, 93, 95, 105, 111, 115, 123, 129, 141, 145, 147, 155, 159, 165, 177, 183, 185, 195, 201, 205, 213, 215, 219, 231, 235, 237, 245, 249, 255] : List ℕ) := by
  have test : ∀ t : Fin 256,t.val%2=1 → (3∣t.val ∨ 5∣t.val) → ¬9∣t.val → ¬25∣t.val → t.val∈([3, 5, 15, 21, 33, 35, 39, 51, 55, 57, 65, 69, 85, 87, 93, 95, 105, 111, 115, 123, 129, 141, 145, 147, 155, 159, 165, 177, 183, 185, 195, 201, 205, 213, 215, 219, 231, 235, 237, 245, 249, 255] : List ℕ) := by decide +kernel
  exact test ⟨h,by omega⟩ oddh small sq3 sq5

end SolverBFermatRun

namespace SolverBFermatRun
open OMA.S_oeis_a230668

theorem first_blocks (m : ℕ) (start : 17 ≤ m) (classm : m%20=3) (bound : m ≤ 1275) :
    ¬∀ i : ℕ,i < 5 → Good (m+2*i) := by
  have checked : ∀ k : Fin 64,(List.range 5).any (fun i =>
      let n := 20*k.val+3+2*i
      decide (((Nat.digits 16 (n-1)).reverse.foldl (fun a d => (a^16*2^d)%n) 1 : ℕ)≠1))=true := by
    decide +kernel
  intro allGood
  obtain ⟨i,mem,bad⟩ := List.any_eq_true.mp (checked ⟨m/20,by omega⟩)
  have matchN : 20*(m/20)+3=m := by omega
  dsimp only at bad
  rw [matchN] at bad
  exact of_decide_eq_true bad (hex_good (by omega) (by omega) (allGood i (List.mem_range.mp mem)))

/-- In any exceptional run, the complement to every prime factor of every
term divisible by three or five exceeds 255. -/
theorem large_complement (m j q h : ℕ) (start : 17 ≤ m) (classm : m%20=3) (slot : j < 5)
    (forced : 3 ∣ m+2*j ∨ 5 ∣ m+2*j) (prime : q.Prime) (eq : m+2*j=h*q)
    (allGood : ∀ i : ℕ,i < 5 → Good (m+2*i)) : 255 < h := by
  by_contra! lim
  by_cases tiny : q ≤ 5
  · have hp := Nat.mul_le_mul lim tiny
    exact first_blocks m start classm (by omega) allGood
  · have oddn : (h*q)%2=1 := by rw [← eq]; omega
    have oddh : h%2=1 := by
      by_contra ne
      have evenh : 2 ∣ h := by omega
      have evenn := evenh.trans (dvd_mul_right h q)
      omega
    have good : Good (h*q) := eq ▸ allGood j slot
    have sq3 : ¬9 ∣ h := fun bad => nine_free oddn good (bad.trans (dvd_mul_right h q))
    have sq5 : ¬25 ∣ h := fun bad => twentyfive_free oddn good (bad.trans (dvd_mul_right h q))
    rw [eq] at forced
    have small : 3 ∣ h ∨ 5 ∣ h := by
      rcases forced with d|d
      · apply Or.inl
        apply (Nat.prime_three.dvd_mul.mp d).resolve_right
        intro q3
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp q3
        omega
      · apply Or.inr
        apply ((by decide : (5:ℕ).Prime).dvd_mul.mp d).resolve_right
        intro q5
        have := (Nat.prime_dvd_prime_iff_eq (by decide : (5:ℕ).Prime) prime).mp q5
        omega
    exact every_row h (eligible_small h lim oddh small sq3 sq5) m q j start classm slot prime eq allGood
end SolverBFermatRun

namespace SolverBFermatRun
open OMA.S_oeis_a230668

theorem prime_factor_bound (m j : ℕ) (start : 17 ≤ m) (classm : m%20=3)
    (slot : j < 5) (forced : 3 ∣ m+2*j ∨ 5 ∣ m+2*j)
    (allGood : ∀ i : ℕ,i < 5 → Good (m+2*i)) :
    ∀ q ∈ (m+2*j).primeFactors,256*q ≤ m+2*j := by
  intro q mem
  have prime := Nat.prime_of_mem_primeFactors mem
  obtain ⟨h,eq⟩ := Nat.dvd_of_mem_primeFactors mem
  have form : m+2*j=h*q := eq.trans (Nat.mul_comm _ _)
  have big := large_complement m j q h start classm slot forced prime form allGood
  rw [form]
  exact Nat.mul_le_mul_right q big

/-- Two distinct terms must simultaneously lack a prime factor larger than one
two-hundred-and-fifty-sixth of the term: the multiple of five and a multiple of three. -/
theorem forced_pair (m : ℕ) (start : 17 ≤ m) (classm : m%20=3)
    (allGood : ∀ i : ℕ,i < 5 → Good (m+2*i)) :
    (∀ q ∈ (m+2).primeFactors,256*q ≤ m+2) ∧
    ∃ j : ℕ, j < 5 ∧ j≠1 ∧ 3 ∣ m+2*j ∧ ∀ q∈(m+2*j).primeFactors,256*q ≤ m+2*j := by
  constructor
  · exact prime_factor_bound m 1 start classm (by decide) (Or.inr (by omega)) allGood
  · obtain ⟨j,pos,div⟩ := left_class_pair classm
    have slot : j < 5 := by rcases pos with h|h|h <;> omega
    have diff : j≠1 := by rcases pos with h|h|h <;> omega
    exact ⟨j,slot,diff,div,prime_factor_bound m j start classm slot (Or.inl div) allGood⟩
end SolverBFermatRun

namespace SolverBFermatRun
open OMA.S_oeis_a230668

theorem hex_good_iff (n : ℕ) (large : 1 < n) (oddn : n%2=1) :
    Good n ↔ (Nat.digits 16 (n-1)).reverse.foldl (fun a d => (a^16*2^d)%n) 1=1 := by
  refine ⟨hex_good large oddn,?_⟩
  intro eq
  have val := digit_sound n 2 (Nat.digits 16 (n-1)).reverse 1 0 (by rw [pow_zero])
  rw [eq,hex_value] at val
  change 1%n=2^(n-1)%n at val
  rw [Nat.mod_eq_of_lt large] at val
  exact Or.inr ⟨large,val.symm⟩

/-- The middle term alone fails at start 33,018,983. The multiple of five and
the other three positions pass. -/
theorem four_of_five (i : ℕ) (hi : i < 5) : Good (33018983+2*i) ↔ i≠2 := by
  have checked : ∀ j : Fin 5,
      let n := 33018983+2*j.val
      ((Nat.digits 16 (n-1)).reverse.foldl (fun a d => (a^16*2^d)%n) 1=1 ↔ j.val≠2) := by decide +kernel
  exact (hex_good_iff _ (by omega) (by omega)).trans (checked ⟨i,hi⟩)
end SolverBFermatRun

namespace SolverBFermatRun
open OMA.S_oeis_a230668 Nat

theorem order_test (d e : ℕ) : orderOf (2 : ZMod d) ∣ e ↔ 2^e ≡ 1 [MOD d] := by
  rw [orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_natCast_iff]
  simp

theorem exponent_relation {n q h d a : ℕ} (pos : 0 < n) (hq : 0 < q) (hh : 0 < h)
    (eq : n=q^a*h) (dq : d∣q-1) : d∣n-1 ↔ d∣h-1 := by
  have oneQ := (Nat.modEq_iff_dvd' (show 1 ≤ q by omega)).mpr dq
  have joins := (oneQ.pow a).mul_right h
  simp only [one_pow,one_mul,← eq] at joins
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ n by omega),← Nat.modEq_iff_dvd' (show 1 ≤ h by omega)]
  exact ⟨fun x => x.trans joins.symm,fun x => x.trans joins⟩

/-- A local Korselt-type criterion for base two. For every prime power dividing
n the allowed exponent is the gcd of the prime minus one and its complementary
factor minus one. This includes repeated prime factors without assuming that n
is squarefree. -/
theorem prime_power_criterion (n : ℕ) (large : 1 < n) (oddn : n%2=1) :
    Good n ↔ ∀ q a h : ℕ, q.Prime → n=q^(a+1)*h →
      2^((q-1).gcd (h-1)) ≡ 1 [MOD q^(a+1)] := by
  constructor
  · intro good q a h prime eq
    let Q := q^(a+1)
    let o := orderOf (2 : ZMod Q)
    have divQ : Q∣n := ⟨h,eq⟩
    have qQ : q∣Q := by change q∣q^(a+1); rw [pow_succ']; exact dvd_mul_right _ _
    have qn := qQ.trans divQ
    have hh : 0 < h := by by_contra! zero; rw [show h=0 by omega,mul_zero] at eq; omega
    have cop2 := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣Q by intro twice; have := twice.trans divQ; omega)
    have ot : o∣n-1 := (order_test Q _).mpr ((good_fermat good oddn).of_dvd divQ)
    have op : o∣q^a*(q-1) := by
      have bound := (order_test Q _).mpr (Nat.ModEq.pow_totient cop2)
      simpa only [Q,Nat.totient_prime_pow_succ prime] using bound
    have cq : q.Coprime o := prime.coprime_iff_not_dvd.mpr (by
      intro hits
      have gap := Nat.dvd_gcd qn (hits.trans ot)
      have c : n.Coprime (n-1) := (Nat.coprime_self_sub_right (by omega : 1 ≤ n)).mpr (by simp)
      rw [show n.gcd (n-1)=1 from c] at gap
      exact prime.not_dvd_one gap)
    have dividesQ : o∣q-1 := (cq.symm.pow_right a).dvd_of_dvd_mul_left op
    have dividesH := (exponent_relation (n:=n) (by omega) prime.pos hh eq dividesQ).mp ot
    exact (order_test Q _).mp (Nat.dvd_gcd dividesQ dividesH)
  · intro localTests
    right
    refine ⟨large,?_⟩
    have div : n ∣ 2^(n-1)-1 := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      intro q k prime powDvd
      cases k with
      | zero => simp
      | succ a =>
        obtain ⟨h,eq⟩ := powDvd
        have hh : 0 < h := by by_contra! zero; rw [show h=0 by omega,mul_zero] at eq; omega
        let d := (q-1).gcd (h-1)
        have dn : d∣n-1 := (exponent_relation (n:=n) (by omega) prime.pos hh eq (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)
        have oz := (order_test (q^(a+1)) _).mpr (localTests q a h prime eq)
        exact ((order_test (q^(a+1)) _).mp (oz.trans dn)).symm.dvd'
    have h := (Nat.modEq_iff_dvd' (show 1 ≤ 2^(n-1) from Nat.pow_pos (by decide))).mpr div
    change 1%n=2^(n-1)%n at h
    rw [Nat.mod_eq_of_lt large] at h
    exact h.symm
end SolverBFermatRun

namespace SolverBFermatRun
open OMA.S_oeis_a230668

theorem necessary_residues (m : ℕ) (classm : m%20=3) (allGood : ∀ i : ℕ,i < 5 → Good (m+2*i)) :
    m%900∈([83,103,143,263,283,303,443,463,483,503,643,663,683,803,843,863] : List ℕ) := by
  have tab : ∀ r : Fin 900,r.val%20=3 → (∀ i : Fin 5,¬9 ∣ r.val+2*i.val ∧ ¬25 ∣ r.val+2*i.val) →
    r.val∈([83,103,143,263,283,303,443,463,483,503,643,663,683,803,843,863] : List ℕ) := by decide +kernel
  apply tab ⟨m%900,Nat.mod_lt _ (by decide)⟩ (by change (m%900)%20=3; omega)
  intro i
  have oddm : (m+2*i.val)%2=1 := by omega
  have ok := allGood i.val i.isLt
  have a := nine_free oddm ok
  have b := twentyfive_free oddm ok
  change ¬9 ∣ m%900+2*i.val ∧ ¬25 ∣ m%900+2*i.val
  omega

theorem prime_square_forces_lift (n q : ℕ) (large : 1 < n) (oddn : n%2=1) (good : Good n)
    (prime : q.Prime) (square : q^2 ∣ n) : 2^(q-1) ≡ 1 [MOD q^2] := by
  obtain ⟨h,eq⟩ := square
  have test := (prime_power_criterion n large oddn).mp good q 1 h prime eq
  exact (order_test (q^2) _).mp (((order_test (q^2) _).mpr test).trans (Nat.gcd_dvd_left _ _))

set_option maxRecDepth 16384 in
/-- Up to 4095 only the two Wieferich primes can occur twice in an odd Good number. -/
theorem small_square_sieve (n q : ℕ) (large : 1 < n) (oddn : n%2=1) (good : Good n)
    (prime : q.Prime) (square : q^2 ∣ n) (cut : q < 4096) : q=1093 ∨ q=3511 := by
  have checked : (List.range 4094).all (fun i =>
      decide (2^(i+1)%((i+2)^2)≠1 ∨ i+2=1093 ∨ i+2=3511))=true := by decide +kernel
  have low := prime.two_le
  have data := of_decide_eq_true (List.all_eq_true.mp checked (q-2) (List.mem_range.mpr (by omega)))
  have hit := prime_square_forces_lift n q large oddn good prime square
  change 2^(q-1)%(q^2)=1%(q^2) at hit
  rw [Nat.mod_eq_of_lt (by nlinarith : 1 < q^2)] at hit
  rw [show q-2+1=q-1 by omega,show q-2+2=q by omega] at data
  exact data.resolve_left (fun ne => ne hit)
end SolverBFermatRun

namespace OMA.R_oeis_a230668_R1_H1_R1_H1_R1
open SolverBFermatRun OMA.S_oeis_a230668

/-- A prime complement to any forced composite must leave a cofactor above 255. -/
def H1 : Prop := ∀ m j q h : ℕ, 17 ≤ m → m%20=3 → j < 5 →
    (3 ∣ m+2*j ∨ 5 ∣ m+2*j) → q.Prime → m+2*j=h*q →
    (∀ i : ℕ,i < 5 → Good (m+2*i)) → 255 < h

/-- The remaining starts lie in sixteen classes modulo 900. Each forced composite
must survive the cofactor cutoff, and the small repeated prime factors are restricted.
For such a start find a single failing prime-power exponent test in one of its five terms. -/
def H2 : Prop := ∀ m : ℕ, 17 ≤ m → m%20=3 → m%900∈([83,103,143,263,283,303,443,463,483,503,643,663,683,803,843,863] : List ℕ) →
    (∀ q a h : ℕ, q.Prime → m+2=q^(a+1)*h → 2^((q-1).gcd (h-1)) ≡ 1 [MOD q^(a+1)]) →
    (∀ j q h : ℕ, j < 5 → (3 ∣ m+2*j ∨ 5 ∣ m+2*j) → q.Prime → m+2*j=h*q → 255 < h) →
    (∀ j q : ℕ, j < 5 → q.Prime → q < 4096 → q^2 ∣ m+2*j → q=1093 ∨ q=3511) →
    ∃ i q a h : ℕ, i < 5 ∧ q.Prime ∧ m+2*i=q^(a+1)*h ∧
      ¬ 2^((q-1).gcd (h-1)) ≡ 1 [MOD q^(a+1)]

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1_H1_R1.H1 := by
  intro cofactor remaining m start classm center allGood
  have res := necessary_residues m classm allGood
  have midd := (prime_power_criterion (m+2) (by omega) (by omega)).mp center
  have sizes : ∀ j q h : ℕ, j < 5 → (3 ∣ m+2*j ∨ 5 ∣ m+2*j) → q.Prime → m+2*j=h*q → 255 < h :=
    fun j q h jb force prime eq => cofactor m j q h start classm jb force prime eq allGood
  have sq : ∀ j q : ℕ, j < 5 → q.Prime → q < 4096 → q^2 ∣ m+2*j → q=1093 ∨ q=3511 :=
    fun j q jb prime cut div => small_square_sieve (m+2*j) q (by omega) (by omega) (allGood j jb) prime div cut
  obtain ⟨i,q,a,h,ib,prime,eq,bad⟩ := remaining m start classm res midd sizes sq
  exact bad ((prime_power_criterion (m+2*i) (by omega) (by omega)).mp (allGood i ib) q a h prime eq)

theorem original_gives_local_obstruction (original : OMA.R_oeis_a230668_R1_H1_R1.H1) : H2 := by
  intro m start classm _ midd _ _
  have center := (prime_power_criterion (m+2) (by omega) (by omega)).mpr midd
  by_contra! allTests
  apply original m start classm center
  intro i ib
  apply (prime_power_criterion (m+2*i) (by omega) (by omega)).mpr
  intro q a h prime eq
  exact allTests i q a h ib prime eq
end OMA.R_oeis_a230668_R1_H1_R1_H1_R1

namespace OMA.R_oeis_a230668_R1_H1_R1_H1_R1
theorem cofactor_cutoff : H1 := SolverBFermatRun.large_complement
theorem exact_remaining_question : OMA.R_oeis_a230668_R1_H1_R1.H1 ↔ H2 :=
  ⟨original_gives_local_obstruction, main cofactor_cutoff⟩
end OMA.R_oeis_a230668_R1_H1_R1_H1_R1
