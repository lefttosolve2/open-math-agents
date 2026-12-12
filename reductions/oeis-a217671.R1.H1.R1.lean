import OMAReductions.R_oeis_a217671_R1

-- Reduction oeis-a217671.R1.H1.R1 of step oeis-a217671.R1.H1
-- Credit: @para1lel
-- Lucas certificates verify the endpoint and intermediate primes. Divisor
-- certificates rule out any additional primes between successive endpoints.

namespace OMA.R_oeis_a217671_R1_H1_R1

open OMA.S_oeis_a217671

private def powMod (n a e : ℕ) : ℕ :=
  if e = 0 then 1 % n else
    let r := powMod n a (e / 2)
    (r * r * (if e % 2 = 0 then 1 else a)) % n
termination_by e
decreasing_by omega

private theorem powMod_eq (n a e : ℕ) : powMod n a e = a ^ e % n := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split
    · rename_i h
      subst e
      rfl
    · rw [ih (e / 2) (by omega)]
      have hb : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
        rcases (show e % 2 = 0 ∨ e % 2 = 1 by omega) with hz | ho
        · simp [hz]
        · simp [ho]
      rw [hb]
      let u := a ^ (e / 2)
      change (u % n * (u % n) * a ^ (e % 2)) % n = a ^ e % n
      rw [← Nat.mod_mul_mod (u % n * (u % n)), ← Nat.mul_mod, Nat.mod_mul_mod]
      dsimp [u]
      rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega]

private theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) {fs : List ℕ}
    (hfs : ∀ q ∈ fs, Nat.Prime q) (h : p ∣ fs.prod) : p ∈ fs := by
  induction fs with
  | nil => simp [hp.ne_one] at h
  | cons q fs ih =>
    rw [List.prod_cons, hp.dvd_mul] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hfs q (by simp))).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun t ht => hfs t (List.mem_cons_of_mem _ ht)) h)

private theorem cast_power_eq_one {p a e : ℕ} (hp : 1 < p) :
    (a : ZMod p) ^ e = 1 ↔ powMod p a e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow, ← (Nat.cast_one (R := ZMod p))]
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hp]

private abbrev PrimeRow := ℕ × ℕ × List ℕ

private def verifyPrime (known : List ℕ) (row : PrimeRow) : Bool :=
  let (p, a, fs) := row
  if p ≤ 100000 then @decide p.Prime (Nat.decidablePrime' p) else
    decide (fs.prod = p - 1) && fs.all known.contains && (powMod p a (p - 1) == 1) &&
      fs.all (fun q => powMod p a ((p - 1) / q) != 1)

private theorem verifyPrime_spec {known : List ℕ} (hk : ∀ p ∈ known, Nat.Prime p)
    {p a : ℕ} {fs : List ℕ} (h : verifyPrime known (p, a, fs) = true) : p.Prime := by
  unfold verifyPrime at h
  dsimp only at h
  split at h
  · exact @of_decide_eq_true p.Prime (Nat.decidablePrime' p) h
  next hp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hprod, hknown⟩, hone⟩, hne⟩ := h
    refine lucas_primality p (a : ZMod p) ((cast_power_eq_one (by omega)).mpr hone) ?_
    intro q hq hd
    have hmem := prime_mem_of_dvd_prod hq
      (fun t ht => hk t (List.contains_iff_mem.mp (List.all_eq_true.mp hknown t ht)))
      (hprod ▸ hd)
    intro hqone
    have hbad : powMod p a ((p - 1) / q) ≠ 1 := by
      simpa only [bne_iff_ne] using List.all_eq_true.mp hne q hmem
    exact hbad ((cast_power_eq_one (by omega : 1 < p)).mp hqone)

private def verifyPrimes : List ℕ → List PrimeRow → Bool
  | _, [] => true
  | known, row :: rows => verifyPrime known row && verifyPrimes (row.1 :: known) rows

private theorem verifyPrimes_spec {known : List ℕ} (hk : ∀ p ∈ known, Nat.Prime p)
    {rows : List PrimeRow} (hr : verifyPrimes known rows = true) :
    ∀ p ∈ rows.map Prod.fst, Nat.Prime p := by
  induction rows generalizing known with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨p, a, fs⟩ := row
    simp only [verifyPrimes, Bool.and_eq_true] at hr
    have hp := verifyPrime_spec hk hr.1
    have hk' : ∀ q ∈ p :: known, Nat.Prime q := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hk q hq
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact ih hk' hr.2 q hq

private def verifyDivisors : ℕ → List ℕ → Bool
  | _, [] => true
  | p, d :: ds => decide (2 ≤ d ∧ d < p ∧ d ∣ p) && verifyDivisors (p + 2) ds

private theorem verifyDivisors_spec {p i : ℕ} {ds : List ℕ}
    (h : verifyDivisors p ds = true) (hi : i < ds.length) : ¬ (p + 2 * i).Prime := by
  induction ds generalizing p i with
  | nil => simp at hi
  | cons d ds ih =>
    simp only [verifyDivisors, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using Nat.not_prime_of_dvd_of_lt h.1.2.2 h.1.1 h.1.2.1
    | succ i =>
      rw [show p + 2 * (i + 1) = (p + 2) + 2 * i by omega]
      exact ih h.2 (by simpa using hi)

private theorem next_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hgap : ∀ n : ℕ, p < n → n < q → ¬ n.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  let i := Nat.count Nat.Prime p
  have hm := Nat.nth_monotone Nat.infinite_setOfPred_prime
    (show i + 1 ≤ Nat.count Nat.Prime q from Nat.count_strict_mono hp hlt)
  rw [Nat.nth_count hq] at hm
  have hl := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i < i + 1 by omega)
  rw [Nat.nth_count hp] at hl
  apply le_antisymm hm
  exact le_of_not_gt (fun h => hgap _ hl h (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _))

private abbrev Link := ℕ × ℕ × List ℕ

private def verifyLinks (known : List ℕ) : ℕ → List Link → Bool
  | _, [] => true
  | p, (q, r, ds) :: links =>
    known.contains q && known.contains r &&
      decide (p < 2 * r ∧ 2 * r < q ∧ p % 2 = 1 ∧ q = p + 2 * (ds.length + 1)) &&
      verifyDivisors (p + 2) ds && verifyLinks known q links

private theorem verifyLinks_spec {known : List ℕ} (hk : ∀ p ∈ known, Nat.Prime p)
    {p : ℕ} {links : List Link} (hp : p.Prime) (h : verifyLinks known p links = true) :
    Good (links.length + 1) p := by
  induction links generalizing p with
  | nil =>
    refine ⟨hp, fun i hi => ?_⟩
    simp at hi
  | cons row links ih =>
    obtain ⟨q, r, ds⟩ := row
    simp only [verifyLinks, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hq, hr⟩, ⟨hlo, hhi, hodd, hsize⟩⟩, hds⟩, hrest⟩ := h
    have hqp := hk q (List.contains_iff_mem.mp hq)
    have hrp := hk r (List.contains_iff_mem.mp hr)
    have hnext := next_prime hp hqp (by omega) (fun n hn hnb => by
      by_cases hnodd : n % 2 = 1
      · obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < ds.length ∧ n = p + 2 + 2 * i :=
          ⟨(n - p - 2) / 2, by omega, by omega⟩
        exact verifyDivisors_spec hds hi
      · exact Nat.not_prime_of_dvd_of_lt (by omega : 2 ∣ n) (by decide) (by have := hp.two_le; omega))
    refine ⟨hp, fun i hi => ?_⟩
    cases i with
    | zero =>
      refine ⟨r, hrp, ?_, ?_⟩
      · simpa only [Nat.add_zero, Nat.nth_count hp] using hlo
      · simpa only [Nat.add_zero, hnext] using hhi
    | succ i =>
      have hcount : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
        rw [← hnext, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
      obtain ⟨t, ht, h₁, h₂⟩ := (ih hqp hrest).2 i (by simp only [List.length_cons] at hi; omega)
      have hidx : Nat.count Nat.Prime q + i = Nat.count Nat.Prime p + (i + 1) := by omega
      rw [hidx] at h₁ h₂
      exact ⟨t, ht, h₁, h₂⟩

-- Each row records a prime, a Lucas witness, and the full factorization of prime minus one.
private def primeRows : List PrimeRow := [
  (2, 0, []),
  (3, 0, []),
  (5, 0, []),
  (7, 0, []),
  (11, 0, []),
  (13, 0, []),
  (17, 0, []),
  (19, 0, []),
  (23, 0, []),
  (29, 0, []),
  (31, 0, []),
  (37, 0, []),
  (41, 0, []),
  (43, 0, []),
  (47, 0, []),
  (59, 0, []),
  (61, 0, []),
  (67, 0, []),
  (79, 0, []),
  (83, 0, []),
  (97, 0, []),
  (109, 0, []),
  (131, 0, []),
  (139, 0, []),
  (149, 0, []),
  (151, 0, []),
  (163, 0, []),
  (167, 0, []),
  (173, 0, []),
  (179, 0, []),
  (191, 0, []),
  (193, 0, []),
  (197, 0, []),
  (199, 0, []),
  (223, 0, []),
  (257, 0, []),
  (277, 0, []),
  (281, 0, []),
  (331, 0, []),
  (337, 0, []),
  (347, 0, []),
  (367, 0, []),
  (421, 0, []),
  (547, 0, []),
  (601, 0, []),
  (643, 0, []),
  (659, 0, []),
  (683, 0, []),
  (823, 0, []),
  (863, 0, []),
  (937, 0, []),
  (997, 0, []),
  (1399, 0, []),
  (1427, 0, []),
  (1531, 0, []),
  (1549, 0, []),
  (1553, 0, []),
  (1747, 0, []),
  (1877, 0, []),
  (2441, 0, []),
  (2689, 0, []),
  (2927, 0, []),
  (3203, 0, []),
  (3259, 0, []),
  (3571, 0, []),
  (4007, 0, []),
  (5449, 0, []),
  (5737, 0, []),
  (6661, 0, []),
  (7057, 0, []),
  (7927, 0, []),
  (8623, 0, []),
  (8893, 0, []),
  (9277, 0, []),
  (9283, 0, []),
  (12343, 0, []),
  (13681, 0, []),
  (15083, 0, []),
  (15527, 0, []),
  (20107, 0, []),
  (21863, 0, []),
  (22307, 0, []),
  (22943, 0, []),
  (23099, 0, []),
  (23687, 0, []),
  (27733, 0, []),
  (29437, 0, []),
  (29803, 0, []),
  (33353, 0, []),
  (37693, 0, []),
  (43607, 0, []),
  (51229, 0, []),
  (52027, 0, []),
  (73547, 0, []),
  (76781, 0, []),
  (77587, 0, []),
  (81967, 0, []),
  (104123, 2, [2, 79, 659]),
  (113143, 3, [2, 3, 109, 173]),
  (153563, 2, [2, 76781]),
  (200351, 7, [2, 5, 5, 4007]),
  (217421, 2, [2, 2, 5, 7, 1553]),
  (231269, 2, [2, 2, 17, 19, 179]),
  (321203, 2, [2, 7, 22943]),
  (426743, 5, [2, 23, 9277]),
  (442973, 2, [2, 2, 59, 1877]),
  (450479, 7, [2, 7, 23, 1399]),
  (461603, 2, [2, 149, 1549]),
  (678859, 3, [2, 3, 113143]),
  (699733, 2, [2, 2, 3, 3, 3, 11, 19, 31]),
  (1007023, 3, [2, 3, 47, 3571]),
  (1663789, 6, [2, 2, 3, 7, 29, 683]),
  (1743941, 3, [2, 2, 5, 11, 7927]),
  (2187671, 13, [2, 5, 31, 7057]),
  (2482531, 2, [2, 3, 5, 83, 997]),
  (2769619, 2, [2, 3, 461603]),
  (3430727, 5, [2, 13, 23, 5737]),
  (4671479, 7, [2, 7, 191, 1747]),
  (6042139, 3, [2, 3, 1007023]),
  (6274529, 3, [2, 2, 2, 2, 2, 13, 15083]),
  (7477147, 3, [2, 3, 3, 19, 21863]),
  (11641897, 5, [2, 2, 2, 3, 3, 7, 23099]),
  (17894027, 2, [2, 139, 191, 337]),
  (48688399, 3, [2, 3, 3, 3, 11, 81967]),
  (119634353, 3, [2, 2, 2, 2, 7477147]),
  (380654753, 3, [2, 2, 2, 2, 2, 17, 699733]),
  (433158863, 5, [2, 23, 47, 200351]),
  (897257633, 3, [2, 2, 2, 2, 2, 643, 43607]),
  (1196343523, 2, [2, 3, 3, 11, 6042139]),
  (6280803509, 2, [2, 2, 7, 191, 823, 1427]),
  (12561606949, 2, [2, 2, 3, 11, 223, 426743]),
  (12561606989, 2, [2, 2, 7, 8623, 52027]),
  (12561607073, 3, [2, 2, 2, 2, 2, 7, 7, 863, 9283]),
  (25123213699, 2, [2, 3, 11, 380654753]),
  (25123213721, 3, [2, 2, 2, 5, 11, 23, 2482531]),
  (25123213727, 5, [2, 13, 83, 11641897]),
  (25123213747, 2, [2, 3, 3, 3, 12343, 37693]),
  (25123213769, 3, [2, 2, 2, 17, 6661, 27733]),
  (25123213799, 13, [2, 43, 131, 163, 13681]),
  (25123213831, 3, [2, 3, 5, 11, 13, 13, 450479]),
  (25123213849, 13, [2, 2, 2, 3, 3259, 321203]),
  (25123213873, 5, [2, 2, 2, 2, 3, 3, 257, 678859]),
  (25123213891, 2, [2, 3, 3, 5, 5449, 51229]),
  (25123213901, 3, [2, 2, 5, 5, 151, 1663789]),
  (25123213919, 13, [2, 11, 15527, 73547]),
  (25123213933, 2, [2, 2, 3, 20107, 104123]),
  (25123213957, 2, [2, 2, 3, 41, 1531, 33353]),
  (25123213979, 2, [2, 12561606989]),
  (25123214009, 3, [2, 2, 2, 37, 367, 231269]),
  (25123214047, 3, [2, 3, 7, 7, 7, 7, 1743941]),
  (25123214063, 5, [2, 2689, 4671479]),
  (25123214117, 2, [2, 2, 7, 11, 13, 6274529]),
  (25123214131, 3, [2, 3, 5, 7, 119634353]),
  (25123214147, 2, [2, 12561607073]),
  (50246427391, 15, [2, 3, 5, 19, 199, 442973]),
  (50246427419, 2, [2, 11, 77587, 29437]),
  (50246427449, 6, [2, 2, 2, 7, 897257633]),
  (50246427457, 5, [2, 2, 2, 2, 2, 2, 3, 3, 2927, 29803]),
  (50246427529, 17, [2, 2, 2, 3, 3, 11, 29, 2187671]),
  (50246427577, 5, [2, 2, 2, 3, 97, 197, 331, 331]),
  (50246427643, 2, [2, 3, 2441, 3430727]),
  (50246427697, 10, [2, 2, 2, 2, 3, 3259, 321203]),
  (50246427743, 5, [2, 7, 277, 547, 23687]),
  (50246427769, 7, [2, 2, 2, 3, 43, 48688399]),
  (50246427797, 2, [2, 2, 12561606949]),
  (50246427817, 7, [2, 2, 2, 3, 3, 3, 13, 17894027]),
  (50246427853, 2, [2, 2, 3, 3, 61, 149, 153563]),
  (50246427899, 2, [2, 47, 193, 2769619]),
  (50246427943, 5, [2, 3, 3, 37, 347, 217421]),
  (50246427967, 5, [2, 3, 7, 1196343523]),
  (50246428073, 3, [2, 2, 2, 6280803509]),
  (50246428109, 2, [2, 2, 29, 433158863]),
  (50246428231, 23, [2, 3, 3, 5, 67, 937, 8893]),
  (50246428261, 11, [2, 2, 3, 5, 7, 119634353]),
  (50246428273, 10, [2, 2, 2, 2, 3, 167, 281, 22307]),
  (50246428307, 2, [2, 31, 421, 601, 3203])
]

-- Each link records the next endpoint, the intermediate prime, and odd-gap divisors.
private def chainLinks : List Link := [
  (50246427419, 25123213699, [3, 5, 211, 3, 127807, 1487, 3, 11, 19, 3, 7, 5, 3]),
  (50246427449, 25123213721, [173, 3, 5, 7, 3, 71, 79, 3, 167, 13, 3, 76441, 5, 3]),
  (50246427457, 25123213727, [11, 3, 5]),
  (50246427529, 25123213747, [3, 37, 23, 3, 43, 7, 3, 11, 5, 3, 97, 101, 3, 5, 257, 3, 13, 67, 3, 7, 29, 3, 2543, 5, 3, 23, 7, 3, 5, 11, 3, 179, 19, 3, 227]),
  (50246427577, 25123213769, [3, 373, 5, 3, 7, 443, 3, 5, 61, 3, 15287, 7, 3, 29, 53, 3, 113, 5, 3, 13, 73, 3, 5]),
  (50246427643, 25123213799, [3, 7, 11, 3, 17, 199, 3, 31, 5, 3, 19, 23, 3, 5, 2467, 3, 383, 1163, 3, 4493, 3019, 3, 7, 5, 3, 6203, 195131, 3, 5, 7, 3, 241]),
  (50246427697, 25123213831, [3, 13, 11, 3, 59, 5, 3, 1051, 239, 3, 5, 89, 3, 11, 13, 3, 317, 7, 3, 37, 5, 3, 17, 50671, 3, 5]),
  (50246427743, 25123213849, [3, 83, 149, 3, 7, 109, 3, 19, 5, 3, 44207, 7, 3, 5, 131, 3, 29, 88771, 3, 11, 23, 3]),
  (50246427769, 25123213873, [5, 3, 7, 13, 3, 5, 17, 3, 67, 7, 3, 173]),
  (50246427797, 25123213891, [3, 197, 5, 3, 31, 11, 3, 5, 13679, 3, 7, 1289, 3]),
  (50246427817, 25123213901, [33113, 3, 11, 5, 3, 431, 43, 3, 5]),
  (50246427853, 25123213919, [3, 3529, 191123, 3, 19, 13, 3, 7, 5, 3, 137, 31, 3, 5, 7, 3, 47]),
  (50246427899, 25123213933, [3, 71, 17, 3, 73, 5, 3, 11, 41, 3, 5, 23, 3, 13, 271, 3, 1223, 7, 3, 17, 5, 3]),
  (50246427943, 25123213957, [17443, 3, 5, 13, 3, 9829, 11, 3, 7, 2113, 3, 23, 5, 3, 28183, 7, 3, 5, 192949, 3, 19]),
  (50246427967, 25123213979, [3, 311, 3631, 3, 41, 5, 3, 7, 17, 3, 5]),
  (50246428073, 25123214009, [3, 28433, 7, 3, 349, 11, 3, 43, 5, 3, 131, 263, 3, 5, 709, 3, 7, 1181, 3, 59, 73, 3, 401, 5, 3, 277, 29, 3, 5, 31, 3, 5791, 83, 3, 13, 47, 3, 7, 5, 3, 34603, 157, 3, 5, 7, 3, 23, 13, 3, 11, 43, 3]),
  (50246428109, 25123214047, [5, 3, 29, 461, 3, 5, 101, 3, 193, 19, 3, 17, 7, 3, 75659, 5, 3]),
  (50246428231, 25123214063, [11, 3, 5, 41, 3, 182111, 241, 3, 7, 307, 3, 11, 5, 3, 239, 7, 3, 5, 117797, 3, 31, 23, 3, 61, 4391, 3, 67, 5, 3, 7, 10859, 3, 5, 11, 3, 1699, 7, 3, 14537, 463, 3, 13, 5, 3, 11, 37, 3, 5, 19, 3, 7, 31, 3, 96557, 13, 3, 79, 5, 3, 3559]),
  (50246428261, 25123214117, [3, 5, 179, 3, 43, 11, 3, 144439, 113093, 3, 7, 5, 3, 7481]),
  (50246428273, 25123214131, [3, 5, 7, 3, 13]),
  (50246428307, 25123214147, [3, 1361, 61, 3, 19, 5, 3, 101, 23, 3, 5, 13, 3, 17, 103, 3])
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem primeRows_checked : verifyPrimes [] primeRows = true := by decide +kernel

private theorem chainLinks_checked :
    verifyLinks (primeRows.map Prod.fst) 50246427391 chainLinks = true := by decide +kernel

/-- The published twenty-two consecutive primes give a valid chain. -/
theorem good_twenty_two : Good 22 50246427391 := by
  have hp : ∀ p ∈ primeRows.map Prod.fst, Nat.Prime p :=
    verifyPrimes_spec (by simp) primeRows_checked
  have hstart : 50246427391 ∈ primeRows.map Prod.fst := by decide +kernel
  exact verifyLinks_spec hp (hp _ hstart) chainLinks_checked

/-- From the certified length, improve chains whose length is below fifty. -/
def H1 : Prop := ∀ n : ℕ, 22 ≤ n → n < 50 →
  (∃ p : ℕ, Good n p) → ∃ p : ℕ, Good (n + 1) p

/-- Once a chain of at least fifty exists, improve its length up to one hundred. -/
def H2 : Prop := ∀ n : ℕ, 50 ≤ n → n < 100 →
  (∃ p : ℕ, Good n p) → ∃ p : ℕ, Good (n + 1) p

theorem main : H1 → H2 → OMA.R_oeis_a217671_R1.H1 := by
  intro first second n hnb _
  by_cases hs : n ≤ 22
  · exact ⟨50246427391, good_twenty_two.1, fun i hi => good_twenty_two.2 i (by omega)⟩
  have extend : ∀ k : ℕ, 22 ≤ k → k ≤ 100 → ∃ p : ℕ, Good k p := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => ⟨50246427391, good_twenty_two⟩
    | succ k hk ih =>
      intro hkb
      have prev := ih (by omega)
      by_cases h : k < 50
      · exact first k hk h prev
      · exact second k (by omega) (by omega) prev
  exact extend n (by omega) hnb

end OMA.R_oeis_a217671_R1_H1_R1
