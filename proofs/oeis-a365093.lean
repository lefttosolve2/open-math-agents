import OMAStatements.S_oeis_a365093
import Mathlib

/-! Disproof at `m = n = 14`: `a(14) ≤ 47` and `a(28) ≥ 2210 > 47²`.

`A365092` is additive over coprime factors, and `A365092 (p^e) = c(p) + A365092 e` with
`c(2) = 2` and `c(p) = 1 + A365092 (p - 1)`. So `A365092 n` equals the structurally recursive
`Fc` built on a trial-division factorization `cert n`. The kernel checks that `cert n` is a valid
factorization into distinct primes for every `1 ≤ n ≤ 2447`. Then `decide` evaluates
`Fc 47 = 14`, `Fc 2447 = 28`, and `Fc k ≠ 28` for every `1 ≤ k ≤ 2209`. -/

namespace OMA.P_a365093
open OMA.S_oeis_a365093

/-! ### Additivity of `A365092` -/

/-- Contribution of the prime power `p ^ e`. -/
noncomputable def h (p e : ℕ) : ℕ := (if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 e

lemma A_eq (n : ℕ) (hn : 1 ≤ n) : A365092 n = ∑ p ∈ n.primeFactors, h p (n.factorization p) := by
  rcases n with _ | _ | n
  · omega
  · simp [A365092]
  · rw [A365092]
    exact Finset.sum_attach (n + 2).primeFactors (fun p => h p ((n + 2).factorization p))

lemma A_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    A365092 (a * b) = A365092 a + A365092 b := by
  rw [A_eq _ (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero ha hb)), A_eq a (Nat.one_le_iff_ne_zero.mpr ha),
    A_eq b (Nat.one_le_iff_ne_zero.mpr hb), Nat.Coprime.primeFactors_mul hab,
    Finset.sum_union hab.disjoint_primeFactors]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hpb : ¬ p ∣ b := fun hpb =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
        (Nat.eq_one_of_dvd_coprimes hab (Nat.dvd_of_mem_primeFactors hp) hpb)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hpa : ¬ p ∣ a := fun hpa =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
        (Nat.eq_one_of_dvd_coprimes hab hpa (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]

lemma A_pow (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) : A365092 (p ^ e) = h p e := by
  rw [A_eq _ (Nat.one_le_pow _ _ hp.pos), Nat.primeFactors_prime_pow (by omega) hp,
    Finset.sum_singleton, hp.factorization_pow, Finsupp.single_eq_same]

lemma A_list : ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Nodup → (∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2) →
    A365092 (L.map (fun x => x.1 ^ x.2)).prod = (L.map (fun x => h x.1 x.2)).sum
  | [], _, _ => by simp [A365092]
  | (p, e) :: L, hnd, hpr => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hp := hpr (p, e) (List.mem_cons_self ..)
    have hL : ∀ x ∈ L, x.1.Prime ∧ 1 ≤ x.2 := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : (L.map (fun x => x.1 ^ x.2)).prod ≠ 0 := by
      rw [Ne, List.prod_eq_zero_iff, List.mem_map]
      rintro ⟨x, hx, h0⟩
      exact (hL x hx).1.ne_zero (pow_eq_zero_iff (by have := (hL x hx).2; omega) |>.mp h0)
    have hcop : Nat.Coprime (p ^ e) (L.map (fun x => x.1 ^ x.2)).prod := by
      refine Nat.Coprime.pow_left _ (Nat.coprime_list_prod_right_iff.mpr fun y hy => ?_)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      refine Nat.Coprime.pow_right _ ((Nat.coprime_primes hp.1 (hL x hx).1).mpr ?_)
      rintro rfl
      exact hnd.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [A_mul _ _ (pow_ne_zero _ hp.1.ne_zero) hne hcop, A_pow p e hp.1 hp.2, A_list L hnd.2 hL]

/-! ### A structurally recursive model -/

/-- Strip the factor `d` from `n` (fuel `f`): the multiplicity and the cofactor. -/
def strip : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, n => (0, n)
  | f + 1, d, n => if n % d = 0 then ((strip f d (n / d)).1 + 1, (strip f d (n / d)).2) else (0, n)

/-- Trial division from `d` upward (fuel `f`). -/
def tdiv : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | f + 1, d, n =>
    if n ≤ 1 then []
    else if n < d * d then [(n, 1)]
    else if n % d = 0 then (d, (strip n d n).1) :: tdiv f (d + 1) (strip n d n).2
    else tdiv f (d + 1) n

def cert (n : ℕ) : List (ℕ × ℕ) := tdiv n 2 n

def primeLoop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, p => if p < d * d then true else if p % d = 0 then false else primeLoop f (d + 1) p

def isPrimeB (p : ℕ) : Bool := 2 ≤ p && primeLoop p 2 p

lemma primeLoop_spec : ∀ f d p, 2 ≤ d → primeLoop f d p = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p
  | 0, _, _, _, h => by simp [primeLoop] at h
  | f + 1, d, p, hd, h => by
    intro m hm hmp hdvd
    rw [primeLoop] at h
    by_cases h1 : p < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact primeLoop_spec f (d + 1) p (by omega) h m hlt hmp hdvd

lemma isPrimeB_spec (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms hdvd => ?_⟩
  exact primeLoop_spec p 2 p le_rfl h.2 m hm (Nat.le_sqrt.mp hms) hdvd

def certOK (n : ℕ) : Bool :=
  ((cert n).map (fun x => x.1 ^ x.2)).prod == n && ((cert n).map Prod.fst).Nodup &&
    (cert n).all (fun x => isPrimeB x.1 && 1 ≤ x.2)

lemma certOK_spec (n : ℕ) (h : certOK n = true) :
    ((cert n).map (fun x => x.1 ^ x.2)).prod = n ∧ ((cert n).map Prod.fst).Nodup ∧
      ∀ x ∈ cert n, x.1.Prime ∧ 1 ≤ x.2 := by
  simp only [certOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, fun x hx => ?_⟩
  have := h.2 x hx
  exact ⟨isPrimeB_spec _ this.1, this.2⟩

def Fc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => ((cert n).map (fun x => (if x.1 = 2 then 2 else 1 + Fc f (x.1 - 1)) + Fc f x.2)).sum

set_option maxRecDepth 100000 in
lemma all_certOK : (List.range 2448).all (fun n => n == 0 || certOK n) = true := by decide +kernel

lemma certOK_of (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2447) : certOK n = true := by
  have := List.all_eq_true.mp all_certOK n (List.mem_range.mpr (by omega))
  simpa [show n ≠ 0 by omega] using this

lemma Fc_eq : ∀ f n, 1 ≤ n → n ≤ 2447 → n < f → Fc f n = A365092 n
  | 0, _, _, _, h => by omega
  | f + 1, n, h1, h2, h3 => by
    obtain ⟨hprod, hnd, hpr⟩ := certOK_spec n (certOK_of n h1 h2)
    have hbound : ∀ x ∈ cert n, x.1 ≤ n ∧ x.2 < n := by
      intro x hx
      have hdvd : x.1 ^ x.2 ∣ n := by
        rw [← hprod]; exact List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hp := (hpr x hx).1
      have h1' : x.1 ≤ x.1 ^ x.2 := Nat.le_self_pow (by have := (hpr x hx).2; omega) _
      have h2' : x.2 < 2 ^ x.2 := Nat.lt_two_pow_self
      have h3' : 2 ^ x.2 ≤ x.1 ^ x.2 := Nat.pow_le_pow_left hp.two_le _
      omega
    rw [Fc]
    conv_rhs => rw [← hprod, A_list _ hnd hpr]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨hb1, hb2⟩ := hbound x hx
    have hp := (hpr x hx).1
    unfold h
    rw [Fc_eq f x.2 (hpr x hx).2 (by omega) (by omega)]
    congr 1
    split_ifs with h2'
    · rfl
    · rw [Fc_eq f (x.1 - 1) (by have := hp.two_le; omega) (by omega) (by omega)]

lemma val47 : Fc 2448 47 = 14 := by decide +kernel
lemma val2447 : Fc 2448 2447 = 28 := by decide +kernel

set_option maxRecDepth 100000 in
lemma none28 : (List.range 2210).all (fun k => k == 0 || Fc 2448 k != 28) = true := by decide +kernel

theorem not_main : ¬ (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → a (m + n) ≤ a m * a n) := by
  intro H
  have h1 : a 28 ≤ a 14 * a 14 := H 14 14 (by norm_num) (by norm_num)
  have ha14 : a 14 ≤ 47 := by
    refine Nat.sInf_le ⟨by norm_num, ?_⟩
    rw [← Fc_eq 2448 47 (by norm_num) (by norm_num) (by norm_num)]
    exact val47
  have ha28 : 2210 ≤ a 28 := by
    refine le_csInf ⟨2447, by norm_num, ?_⟩ ?_
    · rw [← Fc_eq 2448 2447 (by norm_num) (by norm_num) (by norm_num)]
      exact val2447
    · rintro k ⟨hk1, hk⟩
      rcases Nat.lt_or_ge k 2210 with hlt | hge
      · have := List.all_eq_true.mp none28 k (List.mem_range.mpr hlt)
        rw [Fc_eq 2448 k hk1 (by omega) (by omega), hk] at this
        simp [show k ≠ 0 by omega] at this
      · exact hge
  have : a 14 * a 14 ≤ 47 * 47 := Nat.mul_le_mul ha14 ha14
  omega

end OMA.P_a365093

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365093.main) := OMA.P_a365093.not_main
