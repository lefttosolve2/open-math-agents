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
for name in ["ThmAStatement", "ThmAGrahamStatement", "ThmAGraham"]:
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

end Cascade
''')
out.write_text("".join(parts))
print(f"wrote {out} ({out.stat().st_size} bytes)")
