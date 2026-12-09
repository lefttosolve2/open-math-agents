import OMAStatements.S_oeis_a147642

/-!
Proof of OEIS A147642 (records of the ABC merit for C = 23^x, x from 1 to 5).

Idea. For a coprime pair A + B = 23^x the merit is x log 23 / log rad(A B 23^x), so comparing two merits is
an integer comparison of powers of radicals. The listed records 23, 529, 12167 and 23^5 come from the pairs
(1, 22), (17, 512), (162, 12005) and (2, 6436341), with radicals 322, 782, 4830 and 15042. A kernel
computation over every A below 23^x (x = 1, 2, 3, 4) gives the lower bounds 322, 782, 4830 and 82110 for the
radical of every coprime pair. Since 4830^4 is at most 82110^3, no pair for 23^4 beats (162, 12005), so 23^4
is not a record.

The radical lower bound: with Q the product of the primes below 530 and A < 530^2, the number
gcd(A B C, Q) * cA * cB divides rad(A B C), where cA = A / gcd(A, Q^19) and cB likewise, as soon as cA and
cB are coprime to Q (then each of them is 1 or a prime above 529). The kernel checks this coprimality and
the size of the product for each A.
-/

namespace A147642Proof

open OMA.S_oeis_a147642


def Ls : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523]

def P : ℕ := 8709668761379269784034173446876636639594408083936553641753483991897255703964943107588335040121154680170867105541177741204814011615930342030904704147856733048115934632145172739949220591246493529224396454328521288726490

def M : ℕ := P ^ 19

theorem P_eq : P = Ls.prod := by decide +kernel

theorem Ls_prime : ∀ p ∈ Ls, p.Prime := by
  have h : ∀ p ∈ Ls, 2 ≤ p ∧ ∀ m, m < p → 2 ≤ m → p % m ≠ 0 := by decide +kernel
  intro p hp
  obtain ⟨h2, hm⟩ := h p hp
  exact Nat.prime_def_lt'.mpr ⟨h2, fun m hm2 hmp hd => hm m hmp hm2 (Nat.mod_eq_zero_of_dvd hd)⟩

theorem mem_Ls (p : ℕ) (hp : p.Prime) (h530 : p < 530) : p ∈ Ls := by
  have h : ∀ q, q < 530 → q ∉ Ls → q < 2 ∨ ∃ d, d < q ∧ 2 ≤ d ∧ q % d = 0 := by decide +kernel
  by_contra hn
  rcases h p h530 hn with h2 | ⟨d, hdq, hd2, hdm⟩
  · exact absurd hp.two_le (by omega)
  · exact (Nat.prime_def_lt'.mp hp).2 d hd2 hdq (Nat.dvd_of_mod_eq_zero hdm)

theorem dvd_P (p : ℕ) (hp : p.Prime) (h : p < 530) : p ∣ P := by
  rw [P_eq]
  exact List.dvd_prod (mem_Ls p hp h)

def pwOK : List ℕ → Bool
  | [] => true
  | p :: t => Nat.gcd p t.prod == 1 && pwOK t

theorem sqf_of_pwOK : ∀ L : List ℕ, pwOK L = true → (∀ p ∈ L, p.Prime) → Squarefree L.prod
  | [], _, _ => by simp
  | p :: t, h, hp => by
    simp only [pwOK, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.prod_cons, Nat.squarefree_mul_iff]
    exact ⟨h.1, (hp p (by simp)).prime.squarefree,
      sqf_of_pwOK t h.2 (fun q hq => hp q (by simp [hq]))⟩

theorem P_sqf : Squarefree P := by
  rw [P_eq]
  exact sqf_of_pwOK Ls (by decide +kernel) Ls_prime

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem sqf_dvd_rad {d n : ℕ} (hd : Squarefree d) (hdn : d ∣ n) (hn : n ≠ 0) : d ∣ rad n := by
  unfold rad
  calc d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
    _ ∣ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdn hn)

theorem sqf_of_coprime_P {c : ℕ} (hc0 : 0 < c) (hc : c < 280900) (hg : Nat.gcd c P = 1) :
    Squarefree c := by
  by_cases h1 : c = 1
  · subst h1
    exact squarefree_one
  by_cases hpr : c.Prime
  · exact hpr.prime.squarefree
  exfalso
  have hm := Nat.minFac_prime h1
  have hsq := Nat.minFac_sq_le_self hc0 hpr
  have hlt : c.minFac < 530 := by
    by_contra hge
    push_neg at hge
    have h5 : 530 * 530 ≤ c.minFac * c.minFac := Nat.mul_le_mul hge hge
    have h6 : c.minFac ^ 2 = c.minFac * c.minFac := sq _
    linarith
  have h1' : c.minFac ∣ Nat.gcd c P := Nat.dvd_gcd (Nat.minFac_dvd c) (dvd_P _ hm hlt)
  rw [hg] at h1'
  exact hm.one_lt.ne' (Nat.dvd_one.mp h1')

theorem bound (A B C cA cB : ℕ) (hA : 0 < A) (hB : 0 < B) (hC : C < 280900) (hAC : A < C)
    (hBC : B < C) (hcAd : cA ∣ A) (hcBd : cB ∣ B) (hcop : Nat.Coprime A B)
    (h1 : Nat.gcd cA P = 1) (h2 : Nat.gcd cB P = 1) :
    Nat.gcd (A * B * C) P * cA * cB ≤ rad (A * B * C) := by
  have hC0 : 0 < C := by omega
  have hN : A * B * C ≠ 0 := by positivity
  have hcA0 : 0 < cA := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hA.ne' (Nat.eq_zero_of_zero_dvd hcAd))
  have hcB0 : 0 < cB := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hB.ne' (Nat.eq_zero_of_zero_dvd hcBd))
  have sA : Squarefree cA :=
    sqf_of_coprime_P hcA0 (lt_of_le_of_lt (Nat.le_of_dvd hA hcAd) (by omega)) h1
  have sB : Squarefree cB :=
    sqf_of_coprime_P hcB0 (lt_of_le_of_lt (Nat.le_of_dvd hB hcBd) (by omega)) h2
  have sg : Squarefree (Nat.gcd (A * B * C) P) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right _ _) P_sqf
  have dg := sqf_dvd_rad sg (Nat.gcd_dvd_left _ _) hN
  have dA := sqf_dvd_rad sA (hcAd.trans (Dvd.intro (B * C) (by ring))) hN
  have dB := sqf_dvd_rad sB (hcBd.trans (Dvd.intro (A * C) (by ring))) hN
  have cgA : Nat.Coprime (Nat.gcd (A * B * C) P) cA :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) (Nat.Coprime.symm h1)
  have cgB : Nat.Coprime (Nat.gcd (A * B * C) P) cB :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) (Nat.Coprime.symm h2)
  have cAB : Nat.Coprime cA cB :=
    Nat.Coprime.coprime_dvd_left hcAd (Nat.Coprime.coprime_dvd_right hcBd hcop)
  have hd : Nat.gcd (A * B * C) P * cA * cB ∣ rad (A * B * C) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul cgB cAB)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd cgA dg dA) dB
  exact Nat.le_of_dvd (rad_pos _) hd

def okA (C T A : ℕ) : Bool :=
  let B := C - A
  let cA := A / Nat.gcd A M
  let cB := B / Nat.gcd B M
  !(Nat.gcd A B == 1) || (Nat.gcd cA P == 1 && Nat.gcd cB P == 1 &&
    Nat.ble T (Nat.gcd (A * B * C) P * cA * cB))

def allOk (C T : ℕ) (n : ℕ) : Bool := Nat.rec true (fun k acc => okA C T k && acc) n

theorem allOk_spec (C T : ℕ) : ∀ n, allOk C T n = true → ∀ A, A < n → okA C T A = true := by
  intro n
  induction n with
  | zero => intro _ A hA; exact absurd hA (Nat.not_lt_zero _)
  | succ k ih =>
    intro h A hA
    have h' : (okA C T k && allOk C T k) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hA with hlt | heq
    · exact ih h'.2 A hlt
    · rw [heq]; exact h'.1

theorem lower (C T : ℕ) (hC : C < 280900) (hok : allOk C T C = true) (A B : ℕ)
    (hp : IsPair A B C) : T ≤ rad (A * B * (A + B)) := by
  obtain ⟨hA, hB, hAB, hcop⟩ := hp
  have hAC : A < C := by omega
  have h := allOk_spec C T C hok A hAC
  have hBe : C - A = B := by omega
  simp only [okA] at h
  rw [hBe] at h
  have hg : Nat.gcd A B = 1 := hcop
  simp only [hg, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [hAB]
  exact le_trans h3 (bound A B C _ _ hA hB hC (by omega) (by omega)
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left A M)) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left B M))
    hcop h1 h2)

theorem ok1 : allOk (23 ^ 1) 322 (23 ^ 1) = true := by decide +kernel
theorem ok2 : allOk (23 ^ 2) 782 (23 ^ 2) = true := by decide +kernel
theorem ok3 : allOk (23 ^ 3) 4830 (23 ^ 3) = true := by decide +kernel
theorem ok4 : allOk (23 ^ 4) 82110 (23 ^ 4) = true := by decide +kernel

theorem log_sum (A B x : ℕ) (hx : A + B = 23 ^ x) :
    Real.log (((A + B : ℕ)) : ℝ) = x * Real.log 23 := by
  rw [hx]
  push_cast
  rw [Real.log_pow]

theorem merit_lt_of (A B A' B' x y r T : ℕ) (hx : A + B = 23 ^ x) (hy : A' + B' = 23 ^ y)
    (hr : rad (A * B * (A + B)) = r) (hT : T ≤ rad (A' * B' * (A' + B')))
    (h2r : 2 ≤ r) (h2T : 2 ≤ T) (hrT : r ^ y < T ^ x) : merit A' B' < merit A B := by
  have hR : (T : ℝ) ≤ (rad (A' * B' * (A' + B')) : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hT1 : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
  have hlr : 0 < Real.log r := Real.log_pos hr1
  have hlT : 0 < Real.log T := Real.log_pos hT1
  have hlR : Real.log T ≤ Real.log (rad (A' * B' * (A' + B'))) := Real.log_le_log hTpos hR
  have hl23 : 0 < Real.log 23 := Real.log_pos (by norm_num)
  have hkey : (y : ℝ) * Real.log r < x * Real.log T := by
    have hc : ((r : ℝ) ^ y) < (T : ℝ) ^ x := by exact_mod_cast hrT
    have h := Real.log_lt_log (by positivity) hc
    rwa [Real.log_pow, Real.log_pow] at h
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have h3 : (y : ℝ) * Real.log r < x * Real.log (rad (A' * B' * (A' + B'))) :=
    lt_of_lt_of_le hkey (mul_le_mul_of_nonneg_left hlR hx0)
  have hlR0 : 0 < Real.log (rad (A' * B' * (A' + B'))) := lt_of_lt_of_le hlT hlR
  unfold merit
  rw [hr, log_sum A B x hx, log_sum A' B' y hy, div_lt_div_iff₀ hlR0 hlr]
  calc (y : ℝ) * Real.log 23 * Real.log r = Real.log 23 * (y * Real.log r) := by ring
    _ < Real.log 23 * (x * Real.log (rad (A' * B' * (A' + B')))) :=
        mul_lt_mul_of_pos_left h3 hl23
    _ = x * Real.log 23 * Real.log (rad (A' * B' * (A' + B'))) := by ring

theorem merit_le_of (A B A' B' x y r T : ℕ) (hx : A + B = 23 ^ x) (hy : A' + B' = 23 ^ y)
    (hr : rad (A' * B' * (A' + B')) = r) (hT : T ≤ rad (A * B * (A + B)))
    (h2r : 2 ≤ r) (h2T : 2 ≤ T) (hrT : r ^ x ≤ T ^ y) : merit A B ≤ merit A' B' := by
  have hR : (T : ℝ) ≤ (rad (A * B * (A + B)) : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hT1 : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
  have hlr : 0 < Real.log r := Real.log_pos hr1
  have hlT : 0 < Real.log T := Real.log_pos hT1
  have hlR : Real.log T ≤ Real.log (rad (A * B * (A + B))) := Real.log_le_log hTpos hR
  have hl23 : 0 < Real.log 23 := Real.log_pos (by norm_num)
  have hkey : (x : ℝ) * Real.log r ≤ y * Real.log T := by
    have hc : ((r : ℝ) ^ x) ≤ (T : ℝ) ^ y := by exact_mod_cast hrT
    have h := Real.log_le_log (by positivity) hc
    rwa [Real.log_pow, Real.log_pow] at h
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have h3 : (x : ℝ) * Real.log r ≤ y * Real.log (rad (A * B * (A + B))) :=
    le_trans hkey (mul_le_mul_of_nonneg_left hlR hy0)
  have hlR0 : 0 < Real.log (rad (A * B * (A + B))) := lt_of_lt_of_le hlT hlR
  unfold merit
  rw [hr, log_sum A B x hx, log_sum A' B' y hy, div_le_div_iff₀ hlR0 hlr]
  calc (x : ℝ) * Real.log 23 * Real.log r = Real.log 23 * (x * Real.log r) := by ring
    _ ≤ Real.log 23 * (y * Real.log (rad (A * B * (A + B)))) :=
        mul_le_mul_of_nonneg_left h3 hl23.le
    _ = y * Real.log 23 * Real.log (rad (A * B * (A + B))) := by ring

theorem rad2 : rad (17 * 512 * (17 + 512)) = 782 := by
  rw [show 17 * 512 * (17 + 512) = 4604416 by norm_num]
  simp only [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
  decide

theorem rad3 : rad (162 * 12005 * (162 + 12005)) = 4830 := by
  rw [show 162 * 12005 * (162 + 12005) = 23662503270 by norm_num]
  simp only [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
  decide

theorem rad5 : rad (2 * 6436341 * (2 + 6436341)) = 15042 := by
  rw [show 2 * 6436341 * (2 + 6436341) = 82852996681926 by norm_num]
  simp only [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
  decide

theorem rec1 : IsRecord 1 :=
  ⟨le_refl 1, 1, 22, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    fun y h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl 1)⟩

theorem rec2 : IsRecord 2 := by
  refine ⟨by norm_num, 17, 512, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro y hy1 hy2 A' B' hp
  have hy : y = 1 := by omega
  subst hy
  exact merit_lt_of 17 512 A' B' 2 1 782 322 (by norm_num) hp.2.2.1 rad2
    (lower (23 ^ 1) 322 (by norm_num) ok1 A' B' hp) (by norm_num) (by norm_num) (by norm_num)

theorem rec3 : IsRecord 3 := by
  refine ⟨by norm_num, 162, 12005, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro y hy1 hy2 A' B' hp
  interval_cases y
  · exact merit_lt_of 162 12005 A' B' 3 1 4830 322 (by norm_num) hp.2.2.1 rad3
      (lower (23 ^ 1) 322 (by norm_num) ok1 A' B' hp) (by norm_num) (by norm_num) (by norm_num)
  · exact merit_lt_of 162 12005 A' B' 3 2 4830 782 (by norm_num) hp.2.2.1 rad3
      (lower (23 ^ 2) 782 (by norm_num) ok2 A' B' hp) (by norm_num) (by norm_num) (by norm_num)

theorem rec5 : IsRecord 5 := by
  refine ⟨by norm_num, 2, 6436341, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro y hy1 hy2 A' B' hp
  interval_cases y
  · exact merit_lt_of 2 6436341 A' B' 5 1 15042 322 (by norm_num) hp.2.2.1 rad5
      (lower (23 ^ 1) 322 (by norm_num) ok1 A' B' hp) (by norm_num) (by norm_num) (by norm_num)
  · exact merit_lt_of 2 6436341 A' B' 5 2 15042 782 (by norm_num) hp.2.2.1 rad5
      (lower (23 ^ 2) 782 (by norm_num) ok2 A' B' hp) (by norm_num) (by norm_num) (by norm_num)
  · exact merit_lt_of 2 6436341 A' B' 5 3 15042 4830 (by norm_num) hp.2.2.1 rad5
      (lower (23 ^ 3) 4830 (by norm_num) ok3 A' B' hp) (by norm_num) (by norm_num) (by norm_num)
  · exact merit_lt_of 2 6436341 A' B' 5 4 15042 82110 (by norm_num) hp.2.2.1 rad5
      (lower (23 ^ 4) 82110 (by norm_num) ok4 A' B' hp) (by norm_num) (by norm_num) (by norm_num)

theorem not_rec4 : ¬ IsRecord 4 := by
  rintro ⟨-, A, B, hp, h⟩
  have hlt := h 3 (by norm_num) (by norm_num) 162 12005
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hle := merit_le_of A B 162 12005 4 3 4830 82110 hp.2.2.1 (by norm_num) rad3
    (lower (23 ^ 4) 82110 (by norm_num) ok4 A B hp) (by norm_num) (by norm_num) (by norm_num)
  exact absurd hlt (not_lt.mpr hle)

end A147642Proof

open OMA.S_oeis_a147642 A147642Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a147642.main := by
  ext C
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hle⟩
    have hx1 := hx.1
    have hx5 : x ≤ 5 := by
      by_contra h
      push_neg at h
      have h6 : 23 ^ 6 ≤ 23 ^ x := Nat.pow_le_pow_right (by norm_num) h
      exact absurd (le_trans h6 hle) (by norm_num)
    interval_cases x
    · norm_num
    · norm_num
    · norm_num
    · exact absurd hx not_rec4
    · norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨1, rec1, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨2, rec2, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨3, rec3, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, rec5, by norm_num⟩, by norm_num⟩
