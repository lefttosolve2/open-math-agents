"""Assemble CascadeSound.lean: ThmA sigmaStar chain (stripped) + cascade
soundness for an abstract witness.  Usage: build_cascade_sound.py <outfile>
"""
import re
import sys
from pathlib import Path

BASE = Path("/Users/stevenkearney/dev/lefttosolve-work/erdos1052-research/.cache_hargrave")
ARCH = BASE / "v6/lean"
out = Path(sys.argv[1])

parts = ["import Mathlib\n"]
for name in ["ThmAStatement", "ThmAGrahamStatement", "UPNBasic", "ThmAChecker", "ClassifyChecker", "ThmAGraham"]:
    src = (ARCH / f"{name}.lean").read_text()
    src = re.sub(r"^import .*$", "", src, flags=re.M)
    if name == "ThmAGraham":
        idx = src.index("theorem sigmaStar_prod")
        end = src.index("\ntheorem ", idx + 10)
        src = src[:end] + "\nend ThmA\n"
    parts.append(f"\n-- ===== {name} =====\n{src}\n")

parts.append(r'''
namespace Cascade

/-- `sigmaStar (p^a) = p^a + 1` for prime `p`, `a ≥ 1`, in `ThmA.sigmaStar`. -/
theorem sigmaStar_prime_pow_self {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ThmA.sigmaStar (p ^ a) = p ^ a + 1 := by
  rw [ThmA.sigmaStar]
  have hfilter : (Nat.divisors (p ^ a)).filter
        (fun d => Nat.Coprime d (p ^ a / d)) = {1, p ^ a} := by
    ext d
    constructor
    · intro hd
      rw [Finset.mem_filter, Nat.divisors_prime_pow hp, Finset.mem_map] at hd
      obtain ⟨⟨i, hi, rfl⟩, hcop⟩ := hd
      have hi' : i < a + 1 := Finset.mem_range.1 hi
      rw [Finset.mem_insert, Finset.mem_singleton]
      simp only [Function.Embedding.coeFn_mk]
      have hcop' : Nat.Coprime (p ^ i) (p ^ a / p ^ i) := hcop
      have hdiv : p ^ a / p ^ i = p ^ (a - i) := Nat.pow_div (by omega) hp.pos
      rw [hdiv] at hcop'
      by_cases hi0 : i = 0
      · subst hi0; exact Or.inl (pow_zero p)
      · by_cases hia : i = a
        · subst hia; exact Or.inr rfl
        · exfalso
          have hdvd : p ∣ Nat.gcd (p ^ i) (p ^ (a - i)) :=
            Nat.dvd_gcd (dvd_pow_self p (by omega)) (dvd_pow_self p (by omega))
          rw [Nat.Coprime] at hcop'
          have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos i)) hdvd
          have h2le := hp.two_le
          omega
    · intro hd
      rw [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Finset.mem_filter, Nat.divisors_prime_pow hp, Finset.mem_map]
      rcases hd with rfl | rfl
      · exact ⟨⟨0, Finset.mem_range.2 (Nat.succ_pos a), by simp⟩, by simp⟩
      · refine ⟨⟨a, Finset.mem_range.2 (Nat.lt_succ_self a), rfl⟩, ?_⟩
        rw [Nat.pow_div (le_refl a) hp.pos]
        simp
  rw [hfilter]
  have h1lt : 1 < p ^ a := by
    have hle : p ^ 1 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    rw [pow_one] at hle
    have h2 := hp.one_lt
    omega
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ p ^ a)]
  exact add_comm 1 _

/-- Product formula for `sigmaStar` over prime powers. -/
theorem sigmaStar_prod_pow (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ)
    (hf : ∀ p ∈ s, 1 ≤ f p) :
    ThmA.sigmaStar (∏ p ∈ s, p ^ f p) = ∏ p ∈ s, (p ^ f p + 1) := by
  induction s using Finset.induction_on with
  | empty => simp [ThmA.sigmaStar_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hap : a.Prime := hs a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro p hp
      have hpp : p.Prime := hs p (Finset.mem_insert_of_mem hp)
      exact ((Nat.coprime_primes hap hpp).2 (fun he => ha (he ▸ hp))).pow_right _
    have hpos : 0 < ∏ p ∈ s, p ^ f p :=
      Finset.prod_pos (fun p hp => pow_pos (hs p (Finset.mem_insert_of_mem hp)).pos _)
    rw [ThmA.sigmaStar_mul hcop (pow_pos hap.pos _) hpos,
      sigmaStar_prime_pow_self hap (hf a (Finset.mem_insert_self a s)),
      ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
        (fun p hp => hf p (Finset.mem_insert_of_mem hp))]

/-- `sigmaStar n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)`. -/
theorem sigmaStar_eq_prod {n : ℕ} (hn0 : n ≠ 0) :
    ThmA.sigmaStar n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  have hdecomp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)).symm.trans
      (Nat.prod_factorization_pow_eq_self hn0)
  conv_lhs => rw [← hdecomp]
  exact sigmaStar_prod_pow _ (fun p hp => Nat.prime_of_mem_primeFactors hp) _
    (fun p hp => by
      have hdvd : p ∣ n := (Nat.mem_primeFactors.1 hp).2.1
      exact Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hp) hn0 hdvd)

/-- Exponent of a prime `s` in a list-factorisation product. -/
theorem factorization_list_prod {F : List (ℕ × ℕ)}
    (hF : ∀ pe : ℕ × ℕ, pe ∈ F → pe.1.Prime)
    (hFnodup : (F.map Prod.fst).Nodup)
    {s : ℕ} (hs : s.Prime) :
    ((F.map (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).prod).factorization s =
      (F.lookup s).getD 0 := by
  induction F with
  | nil => simp
  | cons pe F ih =>
    obtain ⟨pp, ee⟩ := pe
    have hpe : pp.Prime := hF (pp, ee) List.mem_cons_self
    have hnodup := List.nodup_cons.1 hFnodup
    have ih' := ih (fun q hq => hF q (List.mem_cons_of_mem (pp, ee) hq)) hnodup.2
    simp only [List.map_cons, List.prod_cons]
    rw [Nat.factorization_mul (pow_ne_zero _ hpe.ne_zero)
      ((List.prod_pos (fun t ht => by
        obtain ⟨⟨p, e⟩, hpe2, rfl⟩ := List.mem_map.1 ht
        exact pow_pos (hF (p, e) (by simp [hpe2])).pos _)).ne'),
      hpe.factorization_pow, Finsupp.add_apply]
    rw [ih']
    have hppnotmem : pp ∉ F.map Prod.fst := by
      simpa using hnodup.1
    by_cases hseq : pp = s
    · subst hseq
      have hnone : List.lookup pp F = none := by
        rw [List.lookup_eq_none_iff]
        intro pe' hpe'
        simp only [bne_iff_ne, ne_eq]
        intro hcontra
        exact hppnotmem (by rw [hcontra]; exact List.mem_map_of_mem hpe')
      simp [hpe.factorization, List.lookup_cons, hnone]
    · have hne : s ≠ pp := fun h => hseq h.symm
      have hlk : List.lookup s ((pp, ee) :: F) = List.lookup s F := by
        rw [List.lookup_cons]
        split
        · next h => exact absurd (beq_iff_eq.1 h) hne
        · rfl
      simp [hpe.factorization, Finsupp.single_eq_of_ne hne, hlk]

/-- `s` (odd prime) cannot divide `2` times a number prime to it... helper:
if an odd prime `r` divides `2 * n` then `r ∣ n`. -/
theorem dvd_of_prime_dvd_two_mul {r n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (h : r ∣ 2 * n) : r ∣ n :=
  Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hr (by norm_num)).2 hr2) h

/-- Support membership for cascade witnesses: every forced prime
divides `n` with multiplicity 1. -/
theorem cascade_support {z n : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hfact : n.factorization z = 2)
    (L : List ℕ)
    (hLprime : ∀ r ∈ L, r.Prime ∧ r ≠ 2 ∧ r ≠ z)
    (hparent : ∀ r ∈ L, r ∣ z ^ 2 + 1 ∨ ∃ q ∈ L, r < q ∧ r ∣ q + 1) :
    ∀ r ∈ L, r ∣ n ∧ n.factorization r = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsig : ThmA.sigmaStar n = 2 * n := ThmA.sigmaStar_of_perfect hn
  have hprod : ThmA.sigmaStar n =
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
    sigmaStar_eq_prod hn0
  have hzmem : z ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hz, ?_, hn0⟩
    exact dvd_trans (dvd_pow_self z (show (2 : ℕ) ≠ 0 by norm_num))
      ((hz.pow_dvd_iff_le_factorization hn0).2 (by omega))
  have hfact1 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → n.factorization p = 1 := by
    intro p hp hp2 hpz hpdvd
    have hge : 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn0).1 (by simpa using hpdvd)
    have hlt : n.factorization p < 2 := by
      by_contra hcon
      push Not at hcon
      have h2 : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).2 hcon
      exact hpz ((honly p).1 ⟨hp, hp2, h2⟩)
    omega
  have hmem_of_dvd : ∀ {t : ℕ}, t.Prime → t ≠ 2 → t ≠ z → t ∣ n →
      t ∣ n ∧ n.factorization t = 1 :=
    fun ht ht2 htne hdvd => ⟨hdvd, hfact1 _ ht ht2 htne hdvd⟩
  -- a divisor of `sigmaStar n` term-wise: (z^2+1) and (q+1) for q in support
  have hzdiv : z ^ 2 + 1 ∣ 2 * n := by
    rw [← hsig, hprod]
    have hterm : (z ^ n.factorization z + 1) ∣
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.dvd_prod_of_mem _ hzmem
    rwa [hfact] at hterm
  -- support membership by descending induction on B - r, B = max of L (0 if empty)
  have hsupp : ∀ r ∈ L, r ∣ n ∧ n.factorization r = 1 := by
    obtain ⟨B, hBle⟩ : ∃ B, ∀ q ∈ L, q ≤ B :=
      ⟨L.sum, fun q hq => List.le_sum_of_mem hq⟩
    have key : ∀ d r, r ∈ L → B - r ≤ d → r ∣ n ∧ n.factorization r = 1 := by
      intro d
      induction d with
      | zero =>
        intro r hr hd
        have hrB : r ≤ B := hBle r hr
        have hr_eq : r = B := by omega
        have hbase : r ∣ z ^ 2 + 1 := by
          rcases hparent r hr with h | ⟨q, hqmem, hqr, _⟩
          · exact h
          · have := hBle q hqmem
            omega
        have hrdvd : r ∣ n :=
          dvd_of_prime_dvd_two_mul (hLprime r hr).1 (hLprime r hr).2.1
            (dvd_trans hbase hzdiv)
        exact hmem_of_dvd (hLprime r hr).1 (hLprime r hr).2.1 (hLprime r hr).2.2 hrdvd
      | succ d ih =>
        intro r hr hd
        by_cases hd' : B - r ≤ d
        · exact ih r hr hd'
        · have hrB : r ≤ B := hBle r hr
          have hr_eq : B - r = d + 1 := by omega
          rcases hparent r hr with hbase | ⟨q, hqmem, hqr, hqdvd⟩
          · have hrdvd : r ∣ n :=
              dvd_of_prime_dvd_two_mul (hLprime r hr).1 (hLprime r hr).2.1
                (dvd_trans hbase hzdiv)
            exact hmem_of_dvd (hLprime r hr).1 (hLprime r hr).2.1 (hLprime r hr).2.2 hrdvd
          · have hqB : q ≤ B := hBle q hqmem
            have hqd : B - q ≤ d := by omega
            obtain ⟨hqdvd_n, hqfact⟩ := ih q hqmem hqd
            have hqmem' : q ∈ n.primeFactors := by
              rw [Nat.mem_primeFactors]
              exact ⟨(hLprime q hqmem).1, hqdvd_n, hn0⟩
            have hterm : (q ^ n.factorization q + 1) ∣ 2 * n := by
              rw [← hsig, hprod]
              exact Finset.dvd_prod_of_mem _ hqmem'
            rw [hqfact] at hterm
            simp only [pow_one] at hterm
            have hrdvd : r ∣ n :=
              dvd_of_prime_dvd_two_mul (hLprime r hr).1 (hLprime r hr).2.1
                (dvd_trans hqdvd hterm)
            exact hmem_of_dvd (hLprime r hr).1 (hLprime r hr).2.1 (hLprime r hr).2.2 hrdvd
    intro r hr
    exact key (B - r) r hr le_rfl
  exact hsupp

/-- Cascade soundness: a verified witness (forced-prime list `L` with
explicit factorisations `F r` of `r + 1` and `Fz` of `z^2 + 1`) whose
demand at the odd prime `s` exceeds the capacity (`2` if `s = z`, else `1`)
cannot occur for a unitary perfect `n` with unique repeated prime `z`
of exponent `2`. -/
theorem cascade_sound {z n s : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hfact : n.factorization z = 2)
    (L : List ℕ) (hLnodup : L.Nodup)
    (F : ℕ → List (ℕ × ℕ)) (Fz : List (ℕ × ℕ))
    (hLprime : ∀ r ∈ L, r.Prime ∧ r ≠ 2 ∧ r ≠ z)
    (hF : ∀ r ∈ L, ((F r).map (fun pe => pe.1 ^ pe.2)).prod = r + 1 ∧
      ∀ pe ∈ F r, pe.1.Prime)
    (hFz : ((Fz.map (fun pe => pe.1 ^ pe.2)).prod = z ^ 2 + 1) ∧
      ∀ pe ∈ Fz, pe.1.Prime)
    (hFnodup : ∀ r ∈ L, ((F r).map Prod.fst).Nodup)
    (hFznodup : (Fz.map Prod.fst).Nodup)
    (hparent : ∀ r ∈ L, r ∣ z ^ 2 + 1 ∨ ∃ q ∈ L, r < q ∧ r ∣ q + 1)
    (hsprime : s.Prime) (hs2 : s ≠ 2)
    (hover : (if s = z then 2 else 1) <
      (Fz.lookup s).getD 0 + (L.map (fun r => ((F r).lookup s).getD 0)).sum) :
    False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsig : ThmA.sigmaStar n = 2 * n := ThmA.sigmaStar_of_perfect hn
  have hprod : ThmA.sigmaStar n =
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
    sigmaStar_eq_prod hn0
  have hzmem : z ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hz, ?_, hn0⟩
    exact dvd_trans (dvd_pow_self z (show (2 : ℕ) ≠ 0 by norm_num))
      ((hz.pow_dvd_iff_le_factorization hn0).2 (by omega))
  have hfact1 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → n.factorization p = 1 := by
    intro p hp hp2 hpz hpdvd
    have hge : 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn0).1 (by simpa using hpdvd)
    have hlt : n.factorization p < 2 := by
      by_contra hcon
      push Not at hcon
      have h2 : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).2 hcon
      exact hpz ((honly p).1 ⟨hp, hp2, h2⟩)
    omega
  have hmem_of_dvd : ∀ {t : ℕ}, t.Prime → t ≠ 2 → t ≠ z → t ∣ n →
      t ∣ n ∧ n.factorization t = 1 :=
    fun ht ht2 htne hdvd => ⟨hdvd, hfact1 _ ht ht2 htne hdvd⟩
  -- a divisor of `sigmaStar n` term-wise: (z^2+1) and (q+1) for q in support
  have hzdiv : z ^ 2 + 1 ∣ 2 * n := by
    rw [← hsig, hprod]
    have hterm : (z ^ n.factorization z + 1) ∣
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.dvd_prod_of_mem _ hzmem
    rwa [hfact] at hterm
  have hsupp : ∀ r ∈ L, r ∣ n ∧ n.factorization r = 1 :=
    cascade_support hz hz2 hn honly hfact L hLprime hparent
  -- demand bound: D(s) ≤ n.factorization s
  have hfact_s : n.factorization s =
      ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization s := by
    have h1 : (ThmA.sigmaStar n).factorization s = n.factorization s := by
      rw [hsig, Nat.factorization_mul (by norm_num) hn0]
      simp [(by norm_num : Nat.Prime 2).factorization, hs2]
    rw [hprod, Nat.factorization_prod (fun p hp => by positivity),
      Finsupp.finset_sum_apply] at h1
    exact h1.symm
  have hsub : insert z L.toFinset ⊆ n.primeFactors := by
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hzmem
    · rw [List.mem_toFinset] at hp
      rw [Nat.mem_primeFactors]
      exact ⟨(hLprime p hp).1, (hsupp p hp).1, hn0⟩
  have hznotmem : z ∉ L.toFinset := by
    rw [List.mem_toFinset]
    intro h
    exact (hLprime z h).2.2 rfl
  have hsum_le : (∑ p ∈ insert z L.toFinset, (p ^ n.factorization p + 1).factorization s)
      ≤ n.factorization s := by
    rw [hfact_s]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert hznotmem] at hsum_le
  -- z term equals Fz demand
  have hzterm : (z ^ n.factorization z + 1).factorization s = (Fz.lookup s).getD 0 := by
    rw [hfact, ← hFz.1]
    exact factorization_list_prod hFz.2 hFznodup hsprime
  -- L terms: list sum equals finset sum
  have hLsum : (L.map (fun r => ((F r).lookup s).getD 0)).sum =
      ∑ r ∈ L.toFinset, (r ^ n.factorization r + 1).factorization s := by
    have hterm : ∀ r ∈ L, (r ^ n.factorization r + 1).factorization s =
        ((F r).lookup s).getD 0 := by
      intro r hr
      rw [(hsupp r hr).2, pow_one, ← (hF r hr).1]
      exact factorization_list_prod (hF r hr).2 (hFnodup r hr) hsprime
    rw [← List.sum_toFinset _ hLnodup]
    exact congrArg List.sum (List.map_congr_left (fun r hr => (hterm r (List.mem_dedup.1 hr)).symm))
  rw [hzterm, ← hLsum] at hsum_le
  have hcap : n.factorization s ≤ if s = z then 2 else 1 := by
    split_ifs with hsz
    · subst hsz; omega
    · by_contra hcon
      push Not at hcon
      have h2 : s ^ 2 ∣ n := (hsprime.pow_dvd_iff_le_factorization hn0).2 hcon
      exact hsz ((honly s).1 ⟨hsprime, hs2, h2⟩)
  omega

/-- Abundance exclusion: if the forced-closure abundance
`K_z = (z^2+1)/z^2 * ∏_{r∈L} (1 + 1/r) > 2`, no UPN with unique
repeated prime `z` (exponent 2) exists.  The full σ-equation gives
`∏_{p∈P}(1+1/p) = 2^{a+1} z^2 / (σ*(2^a) (z^2+1)) ≤ 2 z^2/(z^2+1)`,
while `L ⊆ P` (cascade support) gives `∏_P ≥ ∏_L`, forcing
`K_z ≤ 2^{a+1}/σ*(2^a) ≤ 2`, contradiction. -/
theorem abundance_excludes {z n : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hn : ThmA.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hfact : n.factorization z = 2)
    (L : List ℕ)
    (hLprime : ∀ r ∈ L, r.Prime ∧ r ≠ 2 ∧ r ≠ z)
    (hparent : ∀ r ∈ L, r ∣ z ^ 2 + 1 ∨ ∃ q ∈ L, r < q ∧ r ∣ q + 1)
    (hK : (2 : ℚ) < ((z : ℚ) ^ 2 + 1) / (z : ℚ) ^ 2 *
      ∏ r ∈ L.toFinset, (1 + 1 / (r : ℚ))) :
    False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hn0' : 0 < n := hn.2
  set a := n.factorization 2 with hadef
  have h2dvd : 2 ^ a ∣ n :=
    (by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization hn0 |>.2 le_rfl
  have hzpdvd : z ^ 2 ∣ n := (hz.pow_dvd_iff_le_factorization hn0).2 hfact.ge
  have hcop : Nat.Coprime (2 ^ a) (z ^ 2) := by
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes (by norm_num) hz).2 hz2.symm
  have hprod_dvd : 2 ^ a * z ^ 2 ∣ n := hcop.mul_dvd_of_dvd_of_dvd h2dvd hzpdvd
  set m := n / (2 ^ a * z ^ 2) with hmdef
  have hmpos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd hn0' hprod_dvd) (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hz.pos 2))
  have hmeq : n = 2 ^ a * z ^ 2 * m := (Nat.mul_div_cancel' hprod_dvd).symm
  -- m is odd squarefree, coprime to z (same argument as finite_h1_fixed)
  have hfactm : ∀ p : ℕ, m.factorization p =
      n.factorization p - (2 ^ a * z ^ 2).factorization p := by
    intro p
    have hfm : m.factorization =
        n.factorization - (2 ^ a * z ^ 2).factorization :=
      Nat.factorization_div hprod_dvd
    rw [hfm]
    rfl
  have hodd : Odd m := by
    have h0 : m.factorization 2 = 0 := by
      rw [hfactm 2]
      have hz2f : (z ^ 2).factorization 2 = 0 := by
        rw [Nat.factorization_pow]
        simp [hz.factorization, hz2]
      have h2a : (2 ^ a).factorization 2 = a := by
        rw [Nat.factorization_pow]
        simp [(by norm_num : Nat.Prime 2).factorization]
      rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ hz.ne_zero), Finsupp.add_apply, h2a, hz2f, add_zero,
        Nat.sub_self]
    by_contra hodd
    have hEven : Even m := Nat.not_odd_iff_even.1 hodd
    have h2dvd1 : 2 ^ 1 ∣ m := by
      rw [pow_one]
      exact even_iff_two_dvd.1 hEven
    have hge := ((by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization
      hmpos.ne').1 h2dvd1
    omega
  have hsq : Squarefree m := by
    apply (Nat.squarefree_iff_factorization_le_one hmpos.ne').2
    intro p
    rw [hfactm p]
    have hple : n.factorization p ≤ (2 ^ a * z ^ 2).factorization p + 1 := by
      by_cases hp2 : p = 2
      · subst hp2
        have hz2f : (z ^ 2).factorization 2 = 0 := by
          rw [Nat.factorization_pow]
          simp [hz.factorization, hz2]
        have h2a : (2 ^ a).factorization 2 = a := by
          rw [Nat.factorization_pow]
          simp [(by norm_num : Nat.Prime 2).factorization]
        rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num))
          (pow_ne_zero _ hz.ne_zero), Finsupp.add_apply, h2a, hz2f, add_zero]
        omega
      · by_cases hpz : p = z
        · rw [hpz]
          have hza : (2 ^ a).factorization z = 0 := by
            rw [Nat.factorization_pow]
            simp [(by norm_num : Nat.Prime 2).factorization, hz2]
          have hzz : (z ^ 2).factorization z = 2 := by
            rw [Nat.factorization_pow]
            simp [hz.factorization]
          rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num))
            (pow_ne_zero _ hz.ne_zero), Finsupp.add_apply, hza, hzz, hfact]
          simp
        · have hle1 : n.factorization p ≤ 1 := by
            by_contra hcon
            push Not at hcon
            have hpprime : p.Prime := by
              by_contra hnot
              have h0 : n.factorization p = 0 := by
                rw [Nat.factorization_eq_zero_iff]
                exact Or.inl hnot
              omega
            have hpdvd : p ^ 2 ∣ n :=
              (hpprime.pow_dvd_iff_le_factorization hn0).2 hcon
            exact hpz ((honly p).1 ⟨hpprime, hp2, hpdvd⟩)
          omega
    omega
  have hzm : ¬ z ∣ m := by
    intro hzdvd
    have h1 : z ^ 1 ∣ m := by rwa [pow_one]
    have hge := (hz.pow_dvd_iff_le_factorization hmpos.ne').1 h1
    rw [hfactm z] at hge
    have hza : (2 ^ a).factorization z = 0 := by
      rw [Nat.factorization_pow]
      simp [(by norm_num : Nat.Prime 2).factorization, hz2]
    have hzz : (z ^ 2).factorization z = 2 := by
      rw [Nat.factorization_pow]
      simp [hz.factorization]
    rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hz.ne_zero),
      Finsupp.add_apply, hza, hzz, hfact] at hge
    simp at hge
  -- σ-equation
  have hm : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hQ : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    intro h2
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [h2] at hd
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hd)
  have hsm : ThmA.sigmaStar m = ∏ p ∈ m.primeFactors, (p + 1) := by
    have := ThmA.sigmaStar_prod m.primeFactors (fun p hp => (hQ p hp).1)
    rw [hm] at this
    exact this
  have hsz : ThmA.sigmaStar (z ^ 2) = z ^ 2 + 1 :=
    sigmaStar_prime_pow_self hz (by norm_num)
  have hs2 : ThmA.sigmaStar (2 ^ a) = if a = 0 then 1 else 2 ^ a + 1 := by
    split_ifs with ha
    · rw [ha, pow_zero]
      exact ThmA.sigmaStar_one
    · exact ThmA.sigmaStar_two_pow (by omega)
  have hzpos : 0 < z ^ 2 := pow_pos hz.pos 2
  have hzm' : Nat.Coprime (z ^ 2) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hz).2 hzm)
  have hoddzm : Odd (z ^ 2 * m) := ((hz.odd_of_ne_two hz2).pow).mul hodd
  have h2c : Nat.Coprime (2 ^ a) (z ^ 2 * m) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hoddzm)
  have hn' : n = 2 ^ a * (z ^ 2 * m) := by rw [hmeq]; ring
  have hsig := ThmA.sigmaStar_of_perfect hn
  rw [hn', ThmA.sigmaStar_mul h2c (by positivity) (Nat.mul_pos hzpos hmpos),
    ThmA.sigmaStar_mul hzm' hzpos hmpos, hs2, hsz, hsm] at hsig
  have hE : (if a = 0 then 1 else 2 ^ a + 1) * ((z ^ 2 + 1) *
        ∏ p ∈ m.primeFactors, (p + 1)) =
      2 ^ (a + 1) * (z ^ 2 * ∏ p ∈ m.primeFactors, p) := by
    rw [hm, hsig, pow_succ]
    ring
  -- cast to ℚ and derive the product formula
  have hprod_pos : 0 < ∏ p ∈ m.primeFactors, (p : ℚ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (hQ p hp).1.pos)
  have hEq : ((if a = 0 then (1 : ℕ) else 2 ^ a + 1 : ℕ) : ℚ) * ((z : ℚ) ^ 2 + 1) *
        ∏ p ∈ m.primeFactors, ((p : ℚ) + 1) =
      2 ^ (a + 1) * (z : ℚ) ^ 2 * ∏ p ∈ m.primeFactors, (p : ℚ) := by
    have h2 := congrArg (Nat.cast (R := ℚ)) hE
    push_cast at h2
    push_cast
    convert h2 using 1 <;> ring
  have hprod_eq : ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℚ)) =
      (2 : ℚ) ^ (a + 1) * (z : ℚ) ^ 2 /
        (((if a = 0 then (1 : ℕ) else 2 ^ a + 1 : ℕ) : ℚ) * ((z : ℚ) ^ 2 + 1)) := by
    have hne : ∀ p ∈ m.primeFactors, (p : ℚ) ≠ 0 :=
      fun p hp => by exact_mod_cast (hQ p hp).1.ne_zero
    have hterm : ∀ p ∈ m.primeFactors, (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / (p : ℚ) := by
      intro p hp
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hQ p hp).1.ne_zero
      field_simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    field_simp
    linarith [hEq]
  -- L's primes lie in m.primeFactors (cascade support)
  have hsupp := cascade_support hz hz2 hn honly hfact L hLprime hparent
  have hsub : L.toFinset ⊆ m.primeFactors := by
    intro r hr
    rw [List.mem_toFinset] at hr
    obtain ⟨hrdvd, -⟩ := hsupp r hr
    rw [Nat.mem_primeFactors]
    refine ⟨(hLprime r hr).1, ?_, hmpos.ne'⟩
    have hcop : Nat.Coprime r (2 ^ a * z ^ 2) := by
      apply Nat.Coprime.mul_right
      · exact ((Nat.coprime_primes (hLprime r hr).1 (by norm_num)).2
          (hLprime r hr).2.1).pow_right _
      · exact ((Nat.coprime_primes (hLprime r hr).1 hz).2
          (hLprime r hr).2.2).pow_right _
    apply hcop.dvd_of_dvd_mul_left
    rw [hmeq] at hrdvd
    exact hrdvd
  have hprod_le : ∏ r ∈ L.toFinset, (1 + 1 / (r : ℚ)) ≤
      ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℚ)) := by
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro r _
      have : (0 : ℚ) ≤ 1 / (r : ℚ) := by positivity
      linarith
    · intro p _ _
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
  -- conclude K_z ≤ 2^{a+1} / σ*(2^a) ≤ 2
  have hσpos : (0 : ℚ) < ((if a = 0 then (1 : ℕ) else 2 ^ a + 1 : ℕ) : ℚ) := by
    split_ifs <;> positivity
  have hratio : ((z : ℚ) ^ 2 + 1) / (z : ℚ) ^ 2 *
        ∏ r ∈ L.toFinset, (1 + 1 / (r : ℚ)) ≤
      (2 : ℚ) ^ (a + 1) / ((if a = 0 then (1 : ℕ) else 2 ^ a + 1 : ℕ) : ℚ) := by
    have hfactor : (0 : ℚ) ≤ ((z : ℚ) ^ 2 + 1) / (z : ℚ) ^ 2 := by positivity
    have hz0 : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne_zero
    calc ((z : ℚ) ^ 2 + 1) / (z : ℚ) ^ 2 * ∏ r ∈ L.toFinset, (1 + 1 / (r : ℚ))
        ≤ ((z : ℚ) ^ 2 + 1) / (z : ℚ) ^ 2 *
            ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℚ)) := by
          nlinarith [mul_nonneg hfactor (sub_nonneg.2 hprod_le)]
      _ = (2 : ℚ) ^ (a + 1) / ((if a = 0 then (1 : ℕ) else 2 ^ a + 1 : ℕ) : ℚ) := by
          rw [hprod_eq]
          field_simp
  have hratio2 : (2 : ℚ) ^ (a + 1) /
        ((if a = 0 then (1 : ℕ) else 2 ^ a + 1 : ℕ) : ℚ) ≤ 2 := by
    split_ifs with ha
    · rw [ha]
      simp
    · have hpos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < ((2 ^ a + 1 : ℕ) : ℚ))]
      push_cast
      have h2a : (2 : ℚ) ^ (a + 1) = 2 * (2 : ℚ) ^ a := by rw [pow_succ]; ring
      linarith [hpos, h2a]
  linarith [hK, hratio, hratio2]



def ABoundLocal (z e A : ℕ) : Prop :=
  ∀ n a m : ℕ, ThmA.IsUnitaryPerfect n → n = 2 ^ a * z ^ e * m → Odd m →
    Squarefree m → ¬ z ∣ m → a ≤ A

/-- Finiteness from an `ABound`: UPNs of the form `2^a * z^e * m` with
`m` odd squarefree, `z ∤ m`, are finite in number (given `a ≤ A`).
Every prime divisor `p` of `m` is `≤ cA a * (z^e + 1)`: otherwise the
largest prime divisor `M` of `m` (which exceeds `p`) divides
`cA a * (z^e + 1) * ∏ (q+1)`, hence `cA a * (z^e + 1)` or some `q + 1`
with `q < M` — the latter forces `M = q + 1`, impossible by parity. -/
theorem finite_of_abound {z e A : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (he : 1 ≤ e)
    (hAB : ABoundLocal z e A) :
    {n : ℕ | ThmA.IsUnitaryPerfect n ∧ ∃ a m : ℕ,
      n = 2 ^ a * z ^ e * m ∧ Odd m ∧ Squarefree m ∧ ¬ z ∣ m}.Finite := by
  set C1max := (2 ^ A + 1) * (z ^ e + 1) with hC1max
  set PB := ∏ q ∈ (Finset.range (C1max + 1)).filter (fun q => q.Prime ∧ q ≠ 2), q with hPB
  apply Set.Finite.subset (s := ↑(Finset.range (2 ^ A * z ^ e * PB + 1)))
    (Finset.finite_toSet _)
  rintro n ⟨hperf, a, m, hn, hodd, hsq, hzm⟩
  have haA : a ≤ A := hAB n a m hperf hn hodd hsq hzm
  have hm : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hQ : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    intro h2
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [h2] at hd
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hd)
  have hmpos : 0 < m := hodd.pos
  have hsm : ThmA.sigmaStar m = ∏ p ∈ m.primeFactors, (p + 1) := by
    have := ThmA.sigmaStar_prod m.primeFactors (fun p hp => (hQ p hp).1)
    rw [hm] at this
    exact this
  have hsz : ThmA.sigmaStar (z ^ e) = z ^ e + 1 := UPN.sigmaStar_prime_pow hz he
  have hs2 : ThmA.sigmaStar (2 ^ a) = Classify.cA a := by
    unfold Classify.cA
    split_ifs with ha
    · rw [ha, pow_zero]
      exact ThmA.sigmaStar_one
    · exact ThmA.sigmaStar_two_pow (by omega)
  have hzpos : 0 < z ^ e := pow_pos hz.pos e
  have hzm' : Nat.Coprime (z ^ e) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hz).2 hzm)
  have hoddzm : Odd (z ^ e * m) := ((hz.odd_of_ne_two hz2).pow).mul hodd
  have h2c : Nat.Coprime (2 ^ a) (z ^ e * m) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hoddzm)
  have hn' : n = 2 ^ a * (z ^ e * m) := by rw [hn, mul_assoc]
  have hsig := ThmA.sigmaStar_of_perfect hperf
  rw [hn', ThmA.sigmaStar_mul h2c (by positivity) (Nat.mul_pos hzpos hmpos),
    ThmA.sigmaStar_mul hzm' hzpos hmpos, hs2, hsz, hsm] at hsig
  have hE : Classify.cA a * ((z ^ e + 1) * ∏ p ∈ m.primeFactors, (p + 1))
      = 2 ^ (a + 1) * (z ^ e * ∏ p ∈ m.primeFactors, p) := by
    rw [hm, hsig, pow_succ]
    ring
  have hcA_le : Classify.cA a ≤ 2 ^ A + 1 := by
    unfold Classify.cA
    split_ifs with ha
    · exact Nat.le_add_left 1 _
    · have : 2 ^ a ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) haA
      omega
  set C1 := Classify.cA a * (z ^ e + 1) with hC1
  have hC1le : C1 ≤ C1max := Nat.mul_le_mul hcA_le le_rfl
  have hC1pos : 0 < C1 := by
    rw [hC1]
    have : 0 < Classify.cA a := by
      unfold Classify.cA
      split_ifs <;> positivity
    positivity
  -- every prime factor of m is ≤ C1
  have hprime_bound : ∀ p ∈ m.primeFactors, p ≤ C1 := by
    intro p hp
    by_contra hgt
    push_neg at hgt
    set M := m.primeFactors.max' ⟨p, hp⟩ with hMdef
    have hMmem : M ∈ m.primeFactors := Finset.max'_mem _ _
    have hMmax : ∀ q ∈ m.primeFactors, q ≤ M := fun q hq => Finset.le_max' _ _ hq
    have hMprime : M.Prime := (hQ M hMmem).1
    have hMne2 : M ≠ 2 := (hQ M hMmem).2
    have hMge : p ≤ M := hMmax p hp
    have hMdvd : M ∣ C1 * ∏ q ∈ m.primeFactors, (q + 1) := by
      have h1 : M ∣ 2 ^ (a + 1) * (z ^ e * ∏ q ∈ m.primeFactors, q) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hMmem) _) _
      have h2 : C1 * ∏ q ∈ m.primeFactors, (q + 1)
          = Classify.cA a * ((z ^ e + 1) * ∏ q ∈ m.primeFactors, (q + 1)) := by
        rw [hC1]; ring
      rw [h2, hE]
      exact h1
    rcases (Nat.Prime.dvd_mul hMprime).1 hMdvd with hM1 | hM2
    · have : M ≤ C1 := Nat.le_of_dvd hC1pos hM1
      omega
    · -- M prime divides a finite product, so divides some factor q+1
      obtain ⟨q, hqmem, hqdvd⟩ := (Prime.dvd_finsetProd_iff hMprime.prime (fun q => q + 1)).1 hM2
      have hqM : q ≤ M := hMmax q hqmem
      have hqne : q ≠ M := by
        rintro rfl
        obtain ⟨t, ht⟩ := hqdvd
        have h2le := hMprime.two_le
        have ht1 : t = 1 := by
          by_contra hne
          have htpos : 0 < t := by
            by_contra h0
            push_neg at h0
            interval_cases t
            simp at ht
          have ht2 : 2 ≤ t := by omega
          have hge : M * 2 ≤ M * t := Nat.mul_le_mul_left M ht2
          omega
        rw [ht1, mul_one] at ht
        omega
      have hqlt : q < M := lt_of_le_of_ne hqM hqne
      have hle : M ≤ q + 1 := Nat.le_of_dvd (by omega) hqdvd
      have hqodd : Odd q := (hQ q hqmem).1.odd_of_ne_two (hQ q hqmem).2
      have hMeq : M = q + 1 := by omega
      have hModd : Odd M := hMprime.odd_of_ne_two hMne2
      obtain ⟨k1, hk1⟩ := hModd
      obtain ⟨k2, hk2⟩ := hqodd
      omega
  -- hence m ≤ PB
  have hm_le : m ≤ PB := by
    rw [← hm, hPB]
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro q hq
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.2 ?_, (hQ q hq).1, (hQ q hq).2⟩
      have h1 := hprime_bound q hq
      omega
    · intro q hq _
      exact (Finset.mem_filter.1 hq).2.1.pos
  have hnle : n ≤ 2 ^ A * z ^ e * PB := by
    rw [hn]
    have h1 : 2 ^ a * z ^ e ≤ 2 ^ A * z ^ e :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) haA)
    exact Nat.mul_le_mul h1 hm_le
  rw [Finset.mem_coe, Finset.mem_range]
  omega


/-- Conversion: the H1-style set for a fixed prime `z` (unique repeated
odd prime `z` with factorization exactly 2) is finite, given an
`ABoundLocal z 2 A`. -/
theorem finite_h1_fixed {z A : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hAB : ABoundLocal z 2 A) :
    {n : ℕ | ThmA.IsUnitaryPerfect n ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
        n.factorization z = 2}.Finite := by
  apply Set.Finite.subset (finite_of_abound hz hz2 (by norm_num) hAB)
  rintro n ⟨hperf, honly, hfact⟩
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hn0' : 0 < n := hperf.2
  have h2dvd : 2 ^ (n.factorization 2) ∣ n :=
    (by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization hn0 |>.2 le_rfl
  have hzpdvd : z ^ 2 ∣ n :=
    (hz.pow_dvd_iff_le_factorization hn0).2 hfact.ge
  have hcop : Nat.Coprime (2 ^ (n.factorization 2)) (z ^ 2) := by
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes (by norm_num) hz).2 hz2.symm
  have hprod : 2 ^ (n.factorization 2) * z ^ 2 ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd h2dvd hzpdvd
  set m := n / (2 ^ (n.factorization 2) * z ^ 2) with hmdef
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn0' hprod) (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hz.pos 2))
  have hfm : m.factorization =
      n.factorization - (2 ^ (n.factorization 2) * z ^ 2).factorization :=
    Nat.factorization_div hprod
  have hfactm : ∀ p : ℕ, m.factorization p =
      n.factorization p - (2 ^ (n.factorization 2) * z ^ 2).factorization p := by
    intro p
    rw [hfm]
    rfl
  have hfact2pow : ∀ p : ℕ, (2 ^ (n.factorization 2) * z ^ 2).factorization p =
      (2 ^ (n.factorization 2)).factorization p + (z ^ 2).factorization p := by
    intro p
    rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hz.ne_zero), Finsupp.add_apply]
  have hzfact2 : (z ^ 2).factorization 2 = 0 := by
    rw [Nat.factorization_pow]
    simp [hz.factorization, hz2]
  have h2fact2 : (2 ^ (n.factorization 2)).factorization 2 = n.factorization 2 := by
    rw [Nat.factorization_pow]
    simp [(by norm_num : Nat.Prime 2).factorization]
  refine ⟨hperf, n.factorization 2, m, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_div_cancel' hprod).symm
  · -- Odd m
    have h0 : m.factorization 2 = 0 := by
      rw [hfactm 2, hfact2pow 2, h2fact2, hzfact2, add_zero, Nat.sub_self]
    by_contra hodd
    have hEven : Even m := Nat.not_odd_iff_even.1 hodd
    have h2dvd1 : 2 ^ 1 ∣ m := by
      rw [pow_one]
      exact even_iff_two_dvd.1 hEven
    have hge := ((by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization
      hmpos.ne').1 h2dvd1
    omega
  · -- Squarefree m
    apply (Nat.squarefree_iff_factorization_le_one hmpos.ne').2
    intro p
    rw [hfactm p, hfact2pow p]
    by_cases hp2 : p = 2
    · subst hp2
      rw [h2fact2, hzfact2, add_zero, Nat.sub_self]
      exact Nat.zero_le 1
    · by_cases hpz : p = z
      · rw [hpz]
        have hza : (2 ^ (n.factorization 2)).factorization z = 0 := by
          rw [Nat.factorization_pow]
          simp [(by norm_num : Nat.Prime 2).factorization, hz2]
        have hzz : (z ^ 2).factorization z = 2 := by
          rw [Nat.factorization_pow]
          simp [hz.factorization]
        rw [hza, hzz, hfact]
        simp
      · have hple : n.factorization p ≤ 1 := by
          by_contra hcon
          push_neg at hcon
          have hpprime : p.Prime := by
            by_contra hnot
            have h0 : n.factorization p = 0 := by
              rw [Nat.factorization_eq_zero_iff]
              exact Or.inl hnot
            omega
          have hpdvd : p ^ 2 ∣ n :=
            (hpprime.pow_dvd_iff_le_factorization hn0).2 hcon
          have hcontra := (honly p).1 ⟨hpprime, hp2, hpdvd⟩
          exact hpz hcontra
        omega
  · -- ¬ z ∣ m
    intro hzdvd
    have h1 : z ^ 1 ∣ m := by rwa [pow_one]
    have hge := (hz.pow_dvd_iff_le_factorization hmpos.ne').1 h1
    rw [hfactm z, hfact2pow z] at hge
    have hza : (2 ^ (n.factorization 2)).factorization z = 0 := by
      rw [Nat.factorization_pow]
      simp [(by norm_num : Nat.Prime 2).factorization, hz2]
    have hzz : (z ^ 2).factorization z = 2 := by
      rw [Nat.factorization_pow]
      simp [hz.factorization]
    rw [hza, hzz, hfact] at hge
    simp at hge

end Cascade
''')
out.write_text("".join(parts))
print(f"wrote {out} ({out.stat().st_size} bytes)")
