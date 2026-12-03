import OMAReductions.R_oeis_a103794_R1
import Mathlib.Tactic
-- Step oeis-a103794.R1.H1: hypothesis H1 of reduction oeis-a103794.R1
-- Credit: @ehsanmok
-- Witness b for each of the first 15 primes p (b = 2 for Mersenne primes, else 6, 6, 3, 40, 7, 5, 13);
-- primality of b ^ p - (b - 1) ^ p by Pratt certificates checked with decide +kernel, and
-- nthPrime n computed through Nat.nth_count and a trial-division prime-counting bridge.

namespace OMA.Aoeis_a103794Tab
open OMA.S_oeis_a103794

/-- Square-and-multiply modular exponentiation with explicit fuel. -/
def pmAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else pmAux m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

theorem pmAux_lt (m : ℕ) (hm : 0 < m) :
    ∀ fuel b e acc, acc < m → pmAux m fuel b e acc < m := by
  intro fuel
  induction fuel with
  | zero => intro b e acc h; simpa [pmAux] using h
  | succ k ih =>
    intro b e acc h
    simp only [pmAux]
    split_ifs
    · exact h
    · exact ih _ _ _ (Nat.mod_lt _ hm)
    · exact ih _ _ _ h

theorem pmAux_cast (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    ((pmAux m fuel b e acc : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc h
    have he : e = 0 := by simpa using h
    subst he; simp [pmAux]
  | succ k ih =>
    intro b e acc h
    simp only [pmAux]
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he]
      have h2 : e / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      rw [ih _ _ _ h2]
      have hd := Nat.div_add_mod e 2
      split_ifs with ho
      · rw [ZMod.natCast_mod, ZMod.natCast_mod]
        push_cast
        conv_rhs => rw [← hd, ho]
        ring
      · have ho' : e % 2 = 0 := by omega
        rw [ZMod.natCast_mod]
        push_cast
        conv_rhs => rw [← hd, ho']
        ring

def powMod (a e m : ℕ) : ℕ := pmAux m 256 (a % m) e (1 % m)

theorem powMod_cast (a e m : ℕ) (h : e < 2 ^ 256) :
    ((powMod a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod
  rw [pmAux_cast _ _ _ _ _ h, ZMod.natCast_mod, ZMod.natCast_mod]
  simp

def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | f :: fs => f.1 ^ f.2 * prodF fs

def memB (q : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => Nat.beq q x || memB q xs

theorem memB_sound (q : ℕ) : ∀ l, memB q l = true → q ∈ l
  | [], h => by simp [memB] at h
  | x :: xs, h => by
    simp only [memB, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Nat.eq_of_beq_eq_true h]
    · exact List.mem_cons_of_mem _ (memB_sound q xs h)

theorem dvd_prodF (q : ℕ) (hq : q.Prime) :
    ∀ fs : List (ℕ × ℕ), (∀ f ∈ fs, f.1.Prime) → q ∣ prodF fs → ∃ f ∈ fs, q = f.1
  | [], _, h => by
    simp only [prodF, Nat.dvd_one] at h
    exact absurd h hq.one_lt.ne'
  | f :: fs, hf, h => by
    simp only [prodF] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact ⟨f, by simp,
        (Nat.prime_dvd_prime_iff_eq hq (hf f (by simp))).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨g, hg, e⟩ := dvd_prodF q hq fs (fun g hg => hf g (by simp [hg])) h1
      exact ⟨g, by simp [hg], e⟩

def entryOk (known : List ℕ) (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 p && Nat.blt p (2 ^ 256) && Nat.beq (powMod a (p - 1) p) 1 &&
    Nat.beq (prodF fs) (p - 1) &&
    fs.all (fun f => memB f.1 known && !Nat.beq (powMod a ((p - 1) / f.1) p) 1)

theorem entry_sound (known : List ℕ) (hk : ∀ q ∈ known, q.Prime) (p a : ℕ)
    (fs : List (ℕ × ℕ)) (h : entryOk known p a fs = true) : p.Prime := by
  simp only [entryOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true h1)
  have hp2 : p < 2 ^ 256 := Nat.le_of_ble_eq_true h2
  have h3' : powMod a (p - 1) p = 1 := Nat.eq_of_beq_eq_true h3
  have h4' : prodF fs = p - 1 := Nat.eq_of_beq_eq_true h4
  have hpm : 0 < p := by omega
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← powMod_cast a (p - 1) p (by omega), h3']
    simp
  · intro q hq hd
    rw [← h4'] at hd
    obtain ⟨f, hf, rfl⟩ :=
      dvd_prodF q hq fs (fun f hf => hk _ (memB_sound _ _ (h5 f hf).1)) hd
    have h6 := h5 f hf
    simp only [Bool.not_eq_true'] at h6
    have hne : powMod a ((p - 1) / f.1) p ≠ 1 := Nat.ne_of_beq_eq_false h6.2
    have hle : (p - 1) / f.1 < 2 ^ 256 := by
      have := Nat.div_le_self (p - 1) f.1
      omega
    rw [← powMod_cast a _ p hle]
    intro heq
    apply hne
    have hlt : powMod a ((p - 1) / f.1) p < p := pmAux_lt p hpm 256 _ _ _ (Nat.mod_lt 1 hpm)
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (heq.trans Nat.cast_one.symm)
    rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp1] at this

def checkCert : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | known, e :: es => entryOk known e.1 e.2.1 e.2.2 && checkCert (e.1 :: known) es

theorem checkCert_sound : ∀ (cert : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ),
    (∀ q ∈ known, q.Prime) → checkCert known cert = true → ∀ e ∈ cert, e.1.Prime
  | [], _, _, _ => by simp
  | e :: es, known, hk, h => by
    simp only [checkCert, Bool.and_eq_true] at h
    have he : e.1.Prime := entry_sound known hk _ _ _ h.1
    have hk' : ∀ q ∈ e.1 :: known, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact he
      · exact hk q hq
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact checkCert_sound es _ hk' h.2 x hx

def certifies (N : ℕ) (cert : List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  checkCert [] cert && memB N (cert.map Prod.fst)

theorem certifies_sound (N : ℕ) (cert : List (ℕ × ℕ × List (ℕ × ℕ)))
    (h : certifies N cert = true) : N.Prime := by
  simp only [certifies, Bool.and_eq_true] at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (memB_sound _ _ h.2)
  exact checkCert_sound cert [] (by simp) h.1 e he

/-- Primes below 11, enough for trial division below 121. -/
def PL : List ℕ := [2, 3, 5, 7]

/-- Trial-division primality test, valid below 121. -/
def isPrimeB (k : ℕ) : Bool :=
  Nat.blt k 121 && Nat.ble 2 k && PL.all (fun p => k == p || k % p != 0)

theorem PL_complete (q : ℕ) (hq : q < 11) (hp : q.Prime) : q ∈ PL := by
  interval_cases q <;> first | (simp [PL]; done) | (exfalso; norm_num at hp)

theorem PL_prime (p : ℕ) (h : p ∈ PL) : p.Prime := by
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

theorem isPrimeB_sound (k : ℕ) (h : isPrimeB k = true) : k.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hk, h2⟩, h⟩ := h
  by_contra hp
  have hmp := Nat.minFac_prime (show k ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < k by omega) hp
  have hlt : k.minFac < 11 := by nlinarith
  rcases h _ (PL_complete _ hlt hmp) with he | hne
  · exact hp (he ▸ hmp)
  · exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k))

theorem isPrimeB_iff (k : ℕ) (hk : k < 121) : isPrimeB k = true ↔ k.Prime := by
  refine ⟨isPrimeB_sound k, fun hp => ?_⟩
  simp only [isPrimeB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨hk, hp.two_le⟩, fun p hpL => ?_⟩
  by_cases hd : k % p = 0
  · left
    exact ((Nat.prime_dvd_prime_iff_eq (PL_prime p hpL) hp).mp (Nat.dvd_of_mod_eq_zero hd)).symm
  · right; exact hd

theorem count_eq (n : ℕ) (hn : n ≤ 121) :
    Nat.count Nat.Prime n = (List.range n).countP isPrimeB := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, ih (by omega), List.range_succ, List.countP_append]
    have := isPrimeB_iff n (by omega)
    by_cases h : n.Prime
    · have h' : isPrimeB n = true := this.mpr h
      simp [h, h']
    · have h' : isPrimeB n = false := by
        cases hb : isPrimeB n
        · rfl
        · exact absurd (this.mp hb) h
      simp [h, h']

theorem nthPrime_eq (n p : ℕ) (hp : isPrimeB p = true)
    (hc : (List.range p).countP isPrimeB = n - 1) : nthPrime n = p := by
  have hlt : p < 121 := by
    simp only [isPrimeB, Bool.and_eq_true, Nat.blt_eq] at hp; exact hp.1.1
  unfold nthPrime
  rw [← hc, ← count_eq p (by omega)]
  exact Nat.nth_count (isPrimeB_sound p hp)

def c_2 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)])]

theorem pr_2 : (2 ^ 2 - (2 - 1) ^ 2).Prime :=
  certifies_sound _ c_2 (by decide +kernel)

def c_3 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (7, 3, [(2, 1), (3, 1)])]

theorem pr_3 : (2 ^ 3 - (2 - 1) ^ 3).Prime :=
  certifies_sound _ c_3 (by decide +kernel)

def c_5 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (31, 3, [(2, 1), (3, 1), (5, 1)])]

theorem pr_5 : (2 ^ 5 - (2 - 1) ^ 5).Prime :=
  certifies_sound _ c_5 (by decide +kernel)

def c_7 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (7, 3, [(2, 1), (3, 1)]),
  (127, 3, [(2, 1), (3, 2), (7, 1)])]

theorem pr_7 : (2 ^ 7 - (2 - 1) ^ 7).Prime :=
  certifies_sound _ c_7 (by decide +kernel)

def c_11 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (11, 2, [(2, 1), (5, 1)]),
  (31, 3, [(2, 1), (3, 1), (5, 1)]),
  (23, 5, [(2, 1), (11, 1)]),
  (47, 5, [(2, 1), (23, 1)]),
  (163, 2, [(2, 1), (3, 4)]),
  (653, 2, [(2, 2), (163, 1)]),
  (313968931, 2, [(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (47, 1), (653, 1)])]

theorem pr_11 : (6 ^ 11 - (6 - 1) ^ 11).Prime :=
  certifies_sound _ c_11 (by decide +kernel)

def c_13 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (7, 3, [(2, 1), (3, 1)]),
  (13, 2, [(2, 2), (3, 1)]),
  (8191, 17, [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)])]

theorem pr_13 : (2 ^ 13 - (2 - 1) ^ 13).Prime :=
  certifies_sound _ c_13 (by decide +kernel)

def c_17 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (17, 3, [(2, 4)]),
  (257, 3, [(2, 8)]),
  (131071, 3, [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)])]

theorem pr_17 : (2 ^ 17 - (2 - 1) ^ 17).Prime :=
  certifies_sound _ c_17 (by decide +kernel)

def c_19 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (7, 3, [(2, 1), (3, 1)]),
  (19, 2, [(2, 1), (3, 2)]),
  (73, 5, [(2, 3), (3, 2)]),
  (524287, 3, [(2, 1), (3, 3), (7, 1), (19, 1), (73, 1)])]

theorem pr_19 : (2 ^ 19 - (2 - 1) ^ 19).Prime :=
  certifies_sound _ c_19 (by decide +kernel)

def c_23 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (11, 2, [(2, 1), (5, 1)]),
  (23, 5, [(2, 1), (11, 1)]),
  (31, 3, [(2, 1), (3, 1), (5, 1)]),
  (13, 2, [(2, 2), (3, 1)]),
  (53, 2, [(2, 2), (13, 1)]),
  (7, 3, [(2, 1), (3, 1)]),
  (43, 3, [(2, 1), (3, 1), (7, 1)]),
  (173, 2, [(2, 2), (43, 1)]),
  (193, 5, [(2, 6), (3, 1)]),
  (773, 2, [(2, 2), (193, 1)]),
  (17, 3, [(2, 4)]),
  (409, 21, [(2, 3), (3, 1), (17, 1)]),
  (320657, 3, [(2, 4), (7, 2), (409, 1)]),
  (2565257, 3, [(2, 3), (320657, 1)]),
  (686098506707, 2, [(2, 1), (173, 1), (773, 1), (2565257, 1)]),
  (777809294098524691, 10, [(2, 1), (3, 1), (5, 1), (23, 1), (31, 1), (53, 1), (686098506707, 1)])]

theorem pr_23 : (6 ^ 23 - (6 - 1) ^ 23).Prime :=
  certifies_sound _ c_23 (by decide +kernel)

def c_29 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (7, 3, [(2, 1), (3, 1)]),
  (29, 2, [(2, 2), (7, 1)]),
  (11, 2, [(2, 1), (5, 1)]),
  (23, 5, [(2, 1), (11, 1)]),
  (71, 7, [(2, 1), (5, 1), (7, 1)]),
  (163, 2, [(2, 1), (3, 4)]),
  (653, 2, [(2, 2), (163, 1)]),
  (1307, 2, [(2, 1), (653, 1)]),
  (234776411, 11, [(2, 1), (5, 1), (11, 1), (23, 1), (71, 1), (1307, 1)]),
  (2817316933, 2, [(2, 2), (3, 1), (234776411, 1)]),
  (11269267733, 2, [(2, 2), (2817316933, 1)]),
  (68629840493971, 7, [(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (11269267733, 1)])]

theorem pr_29 : (3 ^ 29 - (3 - 1) ^ 29).Prime :=
  certifies_sound _ c_29 (by decide +kernel)

def c_31 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (7, 3, [(2, 1), (3, 1)]),
  (5, 2, [(2, 2)]),
  (11, 2, [(2, 1), (5, 1)]),
  (31, 3, [(2, 1), (3, 1), (5, 1)]),
  (151, 6, [(2, 1), (3, 1), (5, 2)]),
  (331, 3, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (2147483647, 7, [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)])]

theorem pr_31 : (2 ^ 31 - (2 - 1) ^ 31).Prime :=
  certifies_sound _ c_31 (by decide +kernel)

def c_37 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (7, 3, [(2, 1), (3, 1)]),
  (13, 2, [(2, 2), (3, 1)]),
  (19, 2, [(2, 1), (3, 2)]),
  (37, 2, [(2, 2), (3, 2)]),
  (53, 2, [(2, 2), (13, 1)]),
  (107, 2, [(2, 1), (53, 1)]),
  (223, 3, [(2, 1), (3, 1), (37, 1)]),
  (11, 2, [(2, 1), (5, 1)]),
  (23, 5, [(2, 1), (11, 1)]),
  (139, 2, [(2, 1), (3, 1), (23, 1)]),
  (2003, 5, [(2, 1), (7, 1), (11, 1), (13, 1)]),
  (4007, 5, [(2, 1), (2003, 1)]),
  (24043, 2, [(2, 1), (3, 1), (4007, 1)]),
  (1002593101, 10, [(2, 2), (3, 1), (5, 2), (139, 1), (24043, 1)]),
  (29, 2, [(2, 2), (7, 1)]),
  (229, 6, [(2, 2), (3, 1), (19, 1)]),
  (9161, 3, [(2, 3), (5, 1), (229, 1)]),
  (897779, 2, [(2, 1), (7, 2), (9161, 1)]),
  (145440199, 3, [(2, 1), (3, 4), (897779, 1)]),
  (3631, 15, [(2, 1), (3, 1), (5, 1), (11, 2)]),
  (2521, 17, [(2, 3), (3, 2), (5, 1), (7, 1)]),
  (105883, 2, [(2, 1), (3, 1), (7, 1), (2521, 1)]),
  (41, 6, [(2, 3), (5, 1)]),
  (101, 2, [(2, 2), (5, 2)]),
  (109, 6, [(2, 2), (3, 3)]),
  (17751259484401, 31, [(2, 4), (3, 1), (5, 2), (13, 1), (41, 1), (101, 1), (109, 1), (2521, 1)]),
  (818960405232022039484761, 11, [(2, 3), (3, 1), (5, 1), (3631, 1), (105883, 1), (17751259484401, 1)]),
  (400685247139061777065746508942224797, 2, [(2, 2), (29, 2), (145440199, 1), (818960405232022039484761, 1)]),
  (114867606414015793728780533209145917205659365404867510184121, 17, [(2, 3), (3, 1), (5, 1), (7, 2), (13, 1), (19, 1), (37, 1), (107, 1), (223, 2), (1002593101, 1), (400685247139061777065746508942224797, 1)])]

theorem pr_37 : (40 ^ 37 - (40 - 1) ^ 37).Prime :=
  certifies_sound _ c_37 (by decide +kernel)

def c_41 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (7, 3, [(2, 1), (3, 1)]),
  (11, 2, [(2, 1), (5, 1)]),
  (41, 6, [(2, 3), (5, 1)]),
  (43, 3, [(2, 1), (3, 1), (7, 1)]),
  (29, 2, [(2, 2), (7, 1)]),
  (59, 2, [(2, 1), (29, 1)]),
  (73, 5, [(2, 3), (3, 2)]),
  (1607, 5, [(2, 1), (11, 1), (73, 1)]),
  (17, 3, [(2, 4)]),
  (1429, 6, [(2, 2), (3, 1), (7, 1), (17, 1)]),
  (34297, 5, [(2, 3), (3, 1), (1429, 1)]),
  (205783, 3, [(2, 1), (3, 1), (34297, 1)]),
  (13, 2, [(2, 2), (3, 1)]),
  (157, 5, [(2, 2), (3, 1), (13, 1)]),
  (94201, 11, [(2, 3), (3, 1), (5, 2), (157, 1)]),
  (1130413, 14, [(2, 2), (3, 1), (94201, 1)]),
  (19, 2, [(2, 1), (3, 2)]),
  (577, 5, [(2, 6), (3, 2)]),
  (2309, 2, [(2, 2), (577, 1)]),
  (193957, 5, [(2, 2), (3, 1), (7, 1), (2309, 1)]),
  (1939571, 2, [(2, 1), (5, 1), (193957, 1)]),
  (8254814177, 3, [(2, 5), (7, 1), (19, 1), (1939571, 1)]),
  (37029774028471231409836573, 2, [(2, 2), (3, 1), (1607, 1), (205783, 1), (1130413, 1), (8254814177, 1)]),
  (44487435359130133495783012898708551, 23, [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (41, 1), (43, 1), (59, 1), (37029774028471231409836573, 1)])]

theorem pr_41 : (7 ^ 41 - (7 - 1) ^ 41).Prime :=
  certifies_sound _ c_41 (by decide +kernel)

def c_43 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (7, 3, [(2, 1), (3, 1)]),
  (29, 2, [(2, 2), (7, 1)]),
  (43, 3, [(2, 1), (3, 1), (7, 1)]),
  (11, 2, [(2, 1), (5, 1)]),
  (67, 2, [(2, 1), (3, 1), (11, 1)]),
  (127, 3, [(2, 1), (3, 2), (7, 1)]),
  (73, 5, [(2, 3), (3, 2)]),
  (293, 2, [(2, 2), (73, 1)]),
  (163, 2, [(2, 1), (3, 4)]),
  (653, 2, [(2, 2), (163, 1)]),
  (3919, 3, [(2, 1), (3, 1), (653, 1)]),
  (94057, 7, [(2, 3), (3, 1), (3919, 1)]),
  (13, 2, [(2, 2), (3, 1)]),
  (79, 3, [(2, 1), (3, 1), (13, 1)]),
  (317, 2, [(2, 2), (79, 1)]),
  (53, 2, [(2, 2), (13, 1)]),
  (107, 2, [(2, 1), (53, 1)]),
  (12413, 2, [(2, 2), (29, 1), (107, 1)]),
  (62966605843, 2, [(2, 1), (3, 2), (7, 1), (127, 1), (317, 1), (12413, 1)]),
  (1136791005963704961126617632861, 6, [(2, 2), (3, 2), (5, 1), (7, 3), (29, 1), (43, 1), (67, 1), (127, 1), (293, 1), (94057, 1), (62966605843, 1)])]

theorem pr_43 : (5 ^ 43 - (5 - 1) ^ 43).Prime :=
  certifies_sound _ c_43 (by decide +kernel)

def c_47 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
  (3, 2, [(2, 1)]),
  (13, 2, [(2, 2), (3, 1)]),
  (5, 2, [(2, 2)]),
  (11, 2, [(2, 1), (5, 1)]),
  (23, 5, [(2, 1), (11, 1)]),
  (47, 5, [(2, 1), (23, 1)]),
  (53, 2, [(2, 2), (13, 1)]),
  (17, 3, [(2, 4)]),
  (103, 5, [(2, 1), (3, 1), (17, 1)]),
  (157, 5, [(2, 2), (3, 1), (13, 1)]),
  (7, 3, [(2, 1), (3, 1)]),
  (43, 3, [(2, 1), (3, 1), (7, 1)]),
  (173, 2, [(2, 2), (43, 1)]),
  (19, 2, [(2, 1), (3, 2)]),
  (2053, 2, [(2, 2), (3, 3), (19, 1)]),
  (29, 2, [(2, 2), (7, 1)]),
  (89, 3, [(2, 3), (11, 1)]),
  (179, 2, [(2, 1), (89, 1)]),
  (359, 7, [(2, 1), (179, 1)]),
  (62467, 3, [(2, 1), (3, 1), (29, 1), (359, 1)]),
  (37, 2, [(2, 2), (3, 2)]),
  (211, 2, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (152517553, 10, [(2, 4), (3, 1), (11, 1), (37, 2), (211, 1)]),
  (17081965937, 3, [(2, 4), (7, 1), (152517553, 1)]),
  (12804709994238949, 2, [(2, 2), (3, 1), (62467, 1), (17081965937, 1)]),
  (61, 2, [(2, 2), (3, 1), (5, 1)]),
  (733, 6, [(2, 2), (3, 1), (61, 1)]),
  (137, 3, [(2, 3), (17, 1)]),
  (341953, 7, [(2, 6), (3, 1), (13, 1), (137, 1)]),
  (2051719, 3, [(2, 1), (3, 1), (341953, 1)]),
  (151, 6, [(2, 1), (3, 1), (5, 2)]),
  (3323, 2, [(2, 1), (11, 1), (151, 1)]),
  (11630501, 10, [(2, 2), (5, 3), (7, 1), (3323, 1)]),
  (774616482151934176723, 3, [(2, 1), (3, 1), (11, 2), (61, 1), (733, 1), (2051719, 1), (11630501, 1)]),
  (22137406298265966315641393147750228275603823278911109, 2, [(2, 2), (3, 1), (13, 1), (47, 1), (53, 1), (103, 1), (157, 1), (173, 1), (2053, 1), (12804709994238949, 1), (774616482151934176723, 1)])]

theorem pr_47 : (13 ^ 47 - (13 - 1) ^ 47).Prime :=
  certifies_sound _ c_47 (by decide +kernel)

end OMA.Aoeis_a103794Tab

theorem OMA.solution : OMA.R_oeis_a103794_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · refine ⟨2, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 1 2 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_2
  · refine ⟨2, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 2 3 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_3
  · refine ⟨2, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 3 5 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_5
  · refine ⟨2, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 4 7 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_7
  · refine ⟨6, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 5 11 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_11
  · refine ⟨2, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 6 13 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_13
  · refine ⟨2, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 7 17 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_17
  · refine ⟨2, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 8 19 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_19
  · refine ⟨6, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 9 23 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_23
  · refine ⟨3, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 10 29 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_29
  · refine ⟨2, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 11 31 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_31
  · refine ⟨40, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 12 37 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_37
  · refine ⟨7, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 13 41 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_41
  · refine ⟨5, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 14 43 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_43
  · refine ⟨13, by norm_num, ?_⟩
    rw [OMA.Aoeis_a103794Tab.nthPrime_eq 15 47 (by decide +kernel) (by decide +kernel)]
    exact OMA.Aoeis_a103794Tab.pr_47
