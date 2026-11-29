import OMAReductions.R_Brocard_brocard_conjecture_R2
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic

/-!
# Proof of `Brocard.brocard_conjecture.R2.H1`

Verifies Brocard's conjecture for `1 ≤ n < 40` by computing the first 41 primes
and exhibiting 4 explicit primes in `(p_n ^ 2, p_{n+1} ^ 2)` for each `1 ≤ n < 40`.
-/

section

open Finset

private def primes41 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179]

private def brocardWits : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11, 13, 17, 19), (29, 31, 37, 41), (53, 59, 61, 67), (127, 131, 137, 139),
   (173, 179, 181, 191), (293, 307, 311, 313), (367, 373, 379, 383), (541, 547, 557, 563),
   (853, 857, 859, 863), (967, 971, 977, 983), (1373, 1381, 1399, 1409), (1693, 1697, 1699, 1709),
   (1861, 1867, 1871, 1873), (2213, 2221, 2237, 2239), (2819, 2833, 2837, 2843),
   (3491, 3499, 3511, 3517), (3727, 3733, 3739, 3761), (4493, 4507, 4513, 4517),
   (5051, 5059, 5077, 5081), (5333, 5347, 5351, 5381), (6247, 6257, 6263, 6269),
   (6899, 6907, 6911, 6917), (7927, 7933, 7937, 7949), (9413, 9419, 9421, 9431),
   (10211, 10223, 10243, 10247), (10613, 10627, 10631, 10639), (11467, 11471, 11483, 11489),
   (11887, 11897, 11903, 11909), (12781, 12791, 12799, 12809), (16139, 16141, 16183, 16187),
   (17167, 17183, 17189, 17191), (18773, 18787, 18793, 18797), (19333, 19373, 19379, 19381),
   (22229, 22247, 22259, 22271), (22807, 22811, 22817, 22853), (24659, 24671, 24677, 24683),
   (26573, 26591, 26597, 26627), (27893, 27901, 27917, 27919), (29947, 29959, 29983, 29989)]

private def isPrimeLt256 (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 16).all (fun d => decide (d < 2) || decide (n ≤ d) || decide (n % d ≠ 0))

private lemma isPrimeLt256_iff (n : ℕ) (hn : n < 256) :
    isPrimeLt256 n = true ↔ n.Prime := by
  simp only [isPrimeLt256, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hn1 : n ≠ 1 := by omega
    set d := n.minFac
    have hd_ge2 : 2 ≤ d := (Nat.minFac_prime hn1).two_le
    have hd_dvd : d ∣ n := Nat.minFac_dvd n
    have hd_sq : d * d ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hd_lt16 : d < 16 := by nlinarith
    have hd_lt_n : d < n := by
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
      rcases eq_or_lt_of_le hd_le with heq | hlt
      · exact absurd (heq ▸ Nat.minFac_prime hn1) hnp
      · exact hlt
    have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
    rcases hall d hd_lt16 with (h | h) | h
    · omega
    · omega
    · exact h hmod
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases h1 : d < 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : n ≤ d
      · exact Or.inl (Or.inr h2)
      · refine Or.inr (fun hmod => ?_)
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma primes41_strictMono :
    ∀ i j : Fin 41, i < j → primes41[i.val]! < primes41[j.val]! := by decide

private lemma primes41_lt_180 : ∀ i : Fin 41, primes41[i.val]! < 180 := by decide

private lemma primes41_isPrimeBool :
    ∀ i : Fin 41, isPrimeLt256 (primes41[i.val]!) = true := by decide

private lemma primes41_prime (i : Fin 41) : (primes41[i.val]!).Prime :=
  (isPrimeLt256_iff _ (lt_trans (primes41_lt_180 i) (by omega))).mp (primes41_isPrimeBool i)

set_option maxRecDepth 4096 in
private lemma primes41_complete_bool :
    (List.range 180).all (fun m => !isPrimeLt256 m || primes41.contains m) = true := by decide

private lemma primes41_mem_index {m : ℕ} (hm : m ∈ primes41) :
    ∃ i : Fin 41, primes41[i.val]! = m := by
  rw [List.mem_iff_getElem] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  have hlen : primes41.length = 41 := by decide
  refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
  simp [hi]

private lemma primes41_complete (m : ℕ) (hm : m < 180) (hp : m.Prime) :
    ∃ i : Fin 41, primes41[i.val]! = m := by
  have hall := List.all_eq_true.mp primes41_complete_bool m (List.mem_range.mpr hm)
  have hb : isPrimeLt256 m = true := (isPrimeLt256_iff m (by omega)).mpr hp
  simp only [hb, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hall
  exact primes41_mem_index hall

private def isPrimeLt32400 (n : ℕ) : Bool :=
  decide (2 ≤ n) && primes41.all (fun d => decide (n ≤ d) || decide (n % d ≠ 0))

private lemma prime_of_isPrimeLt32400 (n : ℕ) (hn : n < 32400) (hb : isPrimeLt32400 n = true) :
    n.Prime := by
  simp only [isPrimeLt32400, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hb
  rcases hb with ⟨h2, hall⟩
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  set d := n.minFac
  have hd_prime : d.Prime := Nat.minFac_prime hn1
  have hd_dvd : d ∣ n := Nat.minFac_dvd n
  have hd_sq : d * d ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hd_lt180 : d < 180 := by nlinarith
  have hd_mem : d ∈ primes41 := by
    obtain ⟨i, hi⟩ := primes41_complete d hd_lt180 hd_prime
    have hlen : primes41.length = 41 := by decide
    have hilt : i.val < primes41.length := by have := i.isLt; omega
    have hget : primes41[i.val]'hilt = d := by
      simpa [hilt] using hi
    rw [← hget]
    exact List.getElem_mem hilt
  have hd_lt_n : d < n := by
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
    rcases eq_or_lt_of_le hd_le with heq | hlt
    · exact absurd (heq ▸ hd_prime) hnp
    · exact hlt
  have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  rcases hall d hd_mem with h | h
  · omega
  · exact h hmod

set_option maxRecDepth 4096 in
private lemma brocardWits_ok_bool :
    ∀ i : Fin 39,
      let p := primes41[i.val + 1]!
      let q := primes41[i.val + 2]!
      let w := brocardWits[i.val]!
      p ^ 2 < w.1 ∧ w.1 < w.2.1 ∧ w.2.1 < w.2.2.1 ∧ w.2.2.1 < w.2.2.2 ∧ w.2.2.2 < q ^ 2 ∧
        w.2.2.2 < 32400 ∧
        isPrimeLt32400 w.1 = true ∧ isPrimeLt32400 w.2.1 = true ∧
        isPrimeLt32400 w.2.2.1 = true ∧ isPrimeLt32400 w.2.2.2 = true := by decide

private lemma nth_prime_eq_primes41 (i : ℕ) (hi : i < 41) :
    Nat.nth Nat.Prime i = primes41[i]! := by
  set p : ℕ := primes41[i]!
  have hp : p.Prime := primes41_prime ⟨i, hi⟩
  have hcount : Nat.count Nat.Prime p = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range p).filter Nat.Prime =
        (Finset.range i).image (fun j ↦ primes41[j]!) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hmp, hmprime⟩
        have hm180 : m < 180 := hmp.trans (primes41_lt_180 ⟨i, hi⟩)
        obtain ⟨j, hj⟩ := primes41_complete m hm180 hmprime
        refine ⟨j.val, ?_, hj⟩
        by_contra hge
        have hij : i ≤ j.val := Nat.le_of_not_lt hge
        rcases eq_or_lt_of_le hij with heq | hlt
        · have : p = m := by rw [← hj, ← heq]
          omega
        · have hlt' : primes41[i]! < primes41[j.val]! := primes41_strictMono ⟨i, hi⟩ j hlt
          omega
      · rintro ⟨j, hji, rfl⟩
        have hj41 : j < 41 := hji.trans hi
        exact ⟨primes41_strictMono ⟨j, hj41⟩ ⟨i, hi⟩ hji, primes41_prime ⟨j, hj41⟩⟩
    rw [hset, Finset.card_image_of_injOn]
    · simp
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
      rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (primes41_strictMono ⟨j1, hj1.trans hi⟩ ⟨j2, hj2.trans hi⟩ hlt))
      · rfl
      · exact absurd heq (ne_of_gt (primes41_strictMono ⟨j2, hj2.trans hi⟩ ⟨j1, hj1.trans hi⟩ hgt))
  rw [← hcount, Nat.nth_count hp]

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R2.H1 := by
  intro n hn1 hn40
  rw [nth_prime_eq_primes41 n (by omega), nth_prime_eq_primes41 (n + 1) (by omega)]
  have hok := brocardWits_ok_bool ⟨n - 1, by omega⟩
  have hidx1 : n - 1 + 1 = n := by omega
  have hidx2 : n - 1 + 2 = n + 1 := by omega
  rw [hidx1, hidx2] at hok
  obtain ⟨hlo, hab, hbc, hcd, hhi, hlt32, hba, hbb, hbc', hbd⟩ := hok
  set w := brocardWits[n - 1]!
  set a := w.1
  set b := w.2.1
  set c := w.2.2.1
  set d := w.2.2.2
  have hpa : a.Prime := prime_of_isPrimeLt32400 a (by omega) hba
  have hpb : b.Prime := prime_of_isPrimeLt32400 b (by omega) hbb
  have hpc : c.Prime := prime_of_isPrimeLt32400 c (by omega) hbc'
  have hpd : d.Prime := prime_of_isPrimeLt32400 d hlt32 hbd
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆
      (Ioo (primes41[n]! ^ 2) (primes41[n + 1]! ^ 2)).filter Nat.Prime := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, by assumption⟩
  have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    have h1 : a ≠ b := hab.ne
    have h2 : a ≠ c := (hab.trans hbc).ne
    have h3 : a ≠ d := ((hab.trans hbc).trans hcd).ne
    have h4 : b ≠ c := hbc.ne
    have h5 : b ≠ d := (hbc.trans hcd).ne
    have h6 : c ≠ d := hcd.ne
    simp [h1, h2, h3, h4, h5, h6]
  exact hcard ▸ Finset.card_le_card hsub

end
