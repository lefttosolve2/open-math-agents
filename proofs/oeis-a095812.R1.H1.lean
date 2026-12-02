import OMAReductions.R_oeis_a095812_R1

/-!
# Proof of H1 for OEIS A095812 R1

Verifies that each of the 34 listed terms in `vals` is not divisible by 4 and has
exactly `i + 1` partitions into three positive squares `1 ≤ x ≤ y ≤ z`.
-/

namespace OeisA095812H1

open OMA.S_oeis_a095812

private def badPrimes : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163,
   167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359,
   367, 379, 383, 419, 431, 439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563,
   571, 587, 599, 607, 619, 631]

private def noDivLoop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivLoop fuel n (d + 1)

private lemma noDivLoop_sound : ∀ fuel n d, noDivLoop fuel n d = true →
    ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d h
    simp [noDivLoop] at h
  | succ fuel ih =>
    intro n d h k hdk hk2 hdvd
    unfold noDivLoop at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · simp [hmod] at h
      · have hmod' : (n % d == 0) = false := beq_false_of_ne hmod
        rw [hmod'] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases heq : k = d
        · subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih n (d + 1) h k (by omega) hk2 hdvd

private lemma prime_of_noDivLoop {n : ℕ} (hn : 2 ≤ n) (h : noDivLoop 30 n 2 = true) :
    Nat.Prime n := by
  rw [Nat.prime_def_lt']
  refine ⟨hn, fun d hd1 hdlt hdvd => ?_⟩
  have hnodiv := noDivLoop_sound 30 n 2 h
  by_cases hle : d * d ≤ n
  · exact hnodiv d hd1 hle hdvd
  · rcases hdvd with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      by_contra hq1
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have hqq : q * q ≤ n := by nlinarith
    exact hnodiv q hq2 hqq ⟨d, by linarith⟩

private def checkBadPrimes : Bool :=
  badPrimes.all (fun p => decide (2 ≤ p) && decide (p % 4 = 3) && noDivLoop 30 p 2)

private lemma checkBadPrimes_eq : checkBadPrimes = true := by rfl

private lemma badPrimes_spec : ∀ p ∈ badPrimes, Nat.Prime p ∧ p % 4 = 3 := by
  have h := List.all_eq_true.mp checkBadPrimes_eq
  intro p hp
  have hp' := h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
  exact ⟨prime_of_noDivLoop hp'.1.1 hp'.2, hp'.1.2⟩

private lemma prime_mod4_eq3_dvd_of_dvd_sq_add_sq {p y z : ℕ}
    (hp : Nat.Prime p) (hp4 : p % 4 = 3) (hdvd : p ∣ y * y + z * z) :
    p ∣ y ∧ p ∣ z := by
  have : Fact p.Prime := ⟨hp⟩
  have hnot : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    intro hne
    exact hne hp4
  have hzmod : ((y : ZMod p) ^ 2 + (z : ZMod p) ^ 2) = 0 := by
    have h0 : ((y * y + z * z : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    simpa [sq] using h0
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hyne
    apply hnot
    refine ⟨(z : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
    have h1 : (z : ZMod p) ^ 2 = -((y : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right hzmod
    calc (-1 : ZMod p)
        = -((y : ZMod p) ^ 2) * ((y : ZMod p)⁻¹) ^ 2 := by
          rw [neg_mul, ← mul_pow, mul_inv_cancel₀ hyne, one_pow]
      _ = (z : ZMod p) ^ 2 * ((y : ZMod p)⁻¹) ^ 2 := by rw [h1]
      _ = ((z : ZMod p) * (y : ZMod p)⁻¹) * ((z : ZMod p) * (y : ZMod p)⁻¹) := by ring
  have hpy : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp hy0
  have hpz2 : p ∣ z * z := by
    have hpy2 : p ∣ y * y := dvd_mul_of_dvd_left hpy y
    exact (Nat.dvd_add_right hpy2).mp hdvd
  exact ⟨hpy, ((Nat.Prime.dvd_mul hp).mp hpz2).elim id id⟩

private def hasOddVal : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p, N =>
    if N == 0 then false
    else if N % p == 0 then
      if (N / p) % p == 0 then hasOddVal fuel p (N / p / p)
      else true
    else false

private lemma not_sum_two_sq_of_hasOddVal : ∀ fuel p N,
    Nat.Prime p → p % 4 = 3 → hasOddVal fuel p N = true →
    ¬ ∃ y z : ℕ, y * y + z * z = N := by
  intro fuel
  induction fuel with
  | zero =>
    intro p N _ _ h
    simp [hasOddVal] at h
  | succ fuel ih =>
    intro p N hp hp4 h ⟨y, z, hyz⟩
    unfold hasOddVal at h
    by_cases hN0 : N = 0
    · simp [hN0] at h
    · have hN0' : (N == 0) = false := beq_false_of_ne hN0
      rw [hN0'] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmod1 : N % p = 0
      · have hmod1' : (N % p == 0) = true := beq_iff_eq.mpr hmod1
        rw [hmod1'] at h
        simp only [↓reduceIte] at h
        have hdvd : p ∣ y * y + z * z := by
          rw [hyz]
          exact Nat.dvd_of_mod_eq_zero hmod1
        obtain ⟨⟨y', rfl⟩, ⟨z', rfl⟩⟩ := prime_mod4_eq3_dvd_of_dvd_sq_add_sq hp hp4 hdvd
        have hN_eq : N = p * (p * (y' * y' + z' * z')) := by linarith
        have hppos : 0 < p := hp.pos
        have hdiv1 : N / p = p * (y' * y' + z' * z') := by
          rw [hN_eq, Nat.mul_div_right _ hppos]
        have hmod2 : (N / p) % p = 0 := by
          rw [hdiv1, Nat.mul_mod_right]
        have hmod2' : ((N / p) % p == 0) = true := beq_iff_eq.mpr hmod2
        rw [hmod2'] at h
        simp only [↓reduceIte] at h
        have hdiv2 : N / p / p = y' * y' + z' * z' := by
          rw [hdiv1, Nat.mul_div_right _ hppos]
        exact ih p (N / p / p) hp hp4 h ⟨y', z', hdiv2.symm⟩
      · have hmod1' : (N % p == 0) = false := beq_false_of_ne hmod1
        rw [hmod1'] at h
        simp at h

private def isObstructed (N : ℕ) : Bool :=
  badPrimes.any (fun p => hasOddVal 14 p N)

private lemma not_sum_two_sq_of_isObstructed {N : ℕ} (h : isObstructed N = true) :
    ¬ ∃ y z : ℕ, y * y + z * z = N := by
  rw [isObstructed, List.any_eq_true] at h
  rcases h with ⟨p, hp_mem, hodd⟩
  obtain ⟨hp, hp4⟩ := badPrimes_spec p hp_mem
  exact not_sum_two_sq_of_hasOddVal 14 p N hp hp4 hodd

private def isqrtSearch : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, n, lo, hi =>
    if lo + 1 >= hi then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid <= n then isqrtSearch fuel n mid hi
      else isqrtSearch fuel n lo mid

private def isqrtFast (n : ℕ) : ℕ :=
  isqrtSearch 11 n 0 1024

private lemma isqrtSearch_lt : ∀ fuel n lo hi,
    n < hi * hi → hi - lo ≤ 2 ^ fuel →
    n < (isqrtSearch fuel n lo hi + 1) * (isqrtSearch fuel n lo hi + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n lo hi hhi hdiff
    unfold isqrtSearch
    have : hi ≤ lo + 1 := by omega
    have : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul this this
    omega
  | succ fuel ih =>
    intro n lo hi hhi hdiff
    unfold isqrtSearch
    by_cases hdone : lo + 1 ≥ hi
    · simp only [ge_iff_le, hdone, ↓reduceIte]
      have : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul hdone hdone
      omega
    · simp only [ge_iff_le, hdone, ↓reduceIte]
      set mid := (lo + hi) / 2
      by_cases hmid : mid * mid ≤ n
      · simp only [hmid, ↓reduceIte]
        exact ih n mid hi hhi (by omega)
      · simp only [hmid, ↓reduceIte]
        exact ih n lo mid (by omega) (by omega)

private lemma isqrtSearch_le : ∀ fuel n lo hi,
    lo * lo ≤ n → isqrtSearch fuel n lo hi * isqrtSearch fuel n lo hi ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n lo hi hlo
    exact hlo
  | succ fuel ih =>
    intro n lo hi hlo
    unfold isqrtSearch
    by_cases hdone : lo + 1 ≥ hi
    · simp only [ge_iff_le, hdone, ↓reduceIte]
      exact hlo
    · simp only [ge_iff_le, hdone, ↓reduceIte]
      set mid := (lo + hi) / 2
      by_cases hmid : mid * mid ≤ n
      · simp only [hmid, ↓reduceIte]
        exact ih n mid hi hmid
      · simp only [hmid, ↓reduceIte]
        exact ih n lo mid hlo

private lemma lt_isqrtFast_succ_sq {n : ℕ} (hn : n < 1024 * 1024) :
    n < (isqrtFast n + 1) * (isqrtFast n + 1) :=
  isqrtSearch_lt 11 n 0 1024 hn (by norm_num)

private lemma isqrtFast_sq_le (n : ℕ) : isqrtFast n * isqrtFast n ≤ n :=
  isqrtSearch_le 11 n 0 1024 (by omega)


private lemma step_le_of_mod {a y step : ℕ} (hstep : 0 < step) (hlt : y < a)
    (hmod : a % step = y % step) : y + step ≤ a := by
  have hdvd : step ∣ a - y := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  have : step * 1 ≤ step * k := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hk0)
  omega

private def twoPtr : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _, _ => []
  | fuel + 1, N, step, y, z =>
    if y ≤ z then
      if y * y + z * z = N then
        (y, z) :: (if step ≤ z then twoPtr fuel N step (y + step) (z - step) else [])
      else if y * y + z * z < N then
        twoPtr fuel N step (y + step) z
      else if step ≤ z then
        twoPtr fuel N step y (z - step)
      else []
    else []

private lemma twoPtr_sound : ∀ fuel N step y z a b,
    (a, b) ∈ twoPtr fuel N step y z →
    y ≤ a ∧ a ≤ b ∧ b ≤ z ∧ a * a + b * b = N := by
  intro fuel
  induction fuel with
  | zero =>
    intro N step y z a b h
    simp [twoPtr] at h
  | succ fuel ih =>
    intro N step y z a b h
    unfold twoPtr at h
    by_cases hyz : y ≤ z
    swap
    · rw [if_neg hyz] at h
      simp at h
    rw [if_pos hyz] at h
    by_cases hs : y * y + z * z = N
    · rw [if_pos hs] at h
      rcases List.mem_cons.mp h with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨le_rfl, hyz, le_rfl, hs⟩
      · by_cases hsz : step ≤ z
        · rw [if_pos hsz] at hmem
          have := ih _ _ _ _ _ _ hmem
          omega
        · rw [if_neg hsz] at hmem
          simp at hmem
    · rw [if_neg hs] at h
      by_cases hlt : y * y + z * z < N
      · rw [if_pos hlt] at h
        have := ih _ _ _ _ _ _ h
        omega
      · rw [if_neg hlt] at h
        by_cases hsz : step ≤ z
        · rw [if_pos hsz] at h
          have := ih _ _ _ _ _ _ h
          omega
        · rw [if_neg hsz] at h
          simp at h

private lemma twoPtr_pairwise : ∀ fuel N step y z, 0 < step →
    (twoPtr fuel N step y z).Pairwise (fun p q => p.1 < q.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro N step y z _
    simp [twoPtr]
  | succ fuel ih =>
    intro N step y z hstep
    unfold twoPtr
    by_cases hyz : y ≤ z
    swap
    · rw [if_neg hyz]
      exact List.Pairwise.nil
    rw [if_pos hyz]
    by_cases hs : y * y + z * z = N
    · rw [if_pos hs]
      by_cases hsz : step ≤ z
      · rw [if_pos hsz]
        refine List.pairwise_cons.mpr ⟨?_, ih N step (y + step) (z - step) hstep⟩
        intro q hq
        have := twoPtr_sound fuel N step (y + step) (z - step) q.1 q.2 hq
        omega
      · rw [if_neg hsz]
        exact List.pairwise_singleton _ _
    · rw [if_neg hs]
      by_cases hlt : y * y + z * z < N
      · rw [if_pos hlt]
        exact ih N step (y + step) z hstep
      · rw [if_neg hlt]
        by_cases hsz : step ≤ z
        · rw [if_pos hsz]
          exact ih N step y (z - step) hstep
        · rw [if_neg hsz]
          exact List.Pairwise.nil

private lemma twoPtr_complete : ∀ fuel N step y z a b,
    0 < step → z + 1 - y ≤ fuel →
    y ≤ a → a ≤ b → b ≤ z → a * a + b * b = N →
    a % step = y % step → b % step = z % step →
    (a, b) ∈ twoPtr fuel N step y z := by
  intro fuel
  induction fuel with
  | zero =>
    intro N step y z a b _ hfuel hya hab hbz _ _ _
    omega
  | succ fuel ih =>
    intro N step y z a b hstep hfuel hya hab hbz habN hamod hbmod
    unfold twoPtr
    have hyz : y ≤ z := by omega
    rw [if_pos hyz]
    have hyy : y * y ≤ a * a := Nat.mul_le_mul hya hya
    have hbb : b * b ≤ z * z := Nat.mul_le_mul hbz hbz
    by_cases hs : y * y + z * z = N
    · rw [if_pos hs]
      by_cases hay : a = y
      · subst hay
        have hbz_eq : b * b = z * z := by omega
        have hbz_eq' : b = z := by
          by_contra hne
          have hlt : b < z := lt_of_le_of_ne hbz hne
          have : b * b < z * z := Nat.mul_self_lt_mul_self hlt
          omega
        subst hbz_eq'
        exact List.mem_cons_self
      · have hlt : y < a := by omega
        have hya' : y + step ≤ a := step_le_of_mod hstep hlt hamod
        have hya2 : y * y < a * a := Nat.mul_self_lt_mul_self hlt
        have hblt : b < z := by
          by_contra hge
          have : b = z := by omega
          subst this
          omega
        have hbz' : b + step ≤ z := step_le_of_mod hstep hblt hbmod.symm
        have hsz : step ≤ z := by omega
        rw [if_pos hsz]
        refine List.mem_cons_of_mem _ ?_
        refine ih N step (y + step) (z - step) a b hstep (by omega) hya' hab (by omega) habN ?_ ?_
        · rw [hamod, Nat.add_mod_right]
        · have : (z - step + step) % step = z % step := by rw [Nat.sub_add_cancel hsz]
          rw [hbmod, ← this, Nat.add_mod_right]
    · rw [if_neg hs]
      by_cases hlt : y * y + z * z < N
      · rw [if_pos hlt]
        have hay : y < a := by
          by_contra hge
          have : a = y := by omega
          subst this
          omega
        have hya' : y + step ≤ a := step_le_of_mod hstep hay hamod
        refine ih N step (y + step) z a b hstep (by omega) hya' hab hbz habN ?_ hbmod
        rw [hamod, Nat.add_mod_right]
      · rw [if_neg hlt]
        have hblt : b < z := by
          by_contra hge
          have : b = z := by omega
          subst this
          omega
        have hbz' : b + step ≤ z := step_le_of_mod hstep hblt hbmod.symm
        have hsz : step ≤ z := by omega
        rw [if_pos hsz]
        refine ih N step y (z - step) a b hstep (by omega) hya hab (by omega) habN hamod ?_
        have : (z - step + step) % step = z % step := by rw [Nat.sub_add_cancel hsz]
        rw [hbmod, ← this, Nat.add_mod_right]

private def zStart (m step x : ℕ) : ℕ :=
  if step = 2 ∧ isqrtFast (m - x * x - x * x) % 2 = 0 then isqrtFast (m - x * x - x * x) - 1
  else isqrtFast (m - x * x - x * x)

private def solsForX (m step x : ℕ) : List (ℕ × ℕ × ℕ) :=
  if isObstructed (m - x * x) = true then []
  else (twoPtr (zStart m step x + 1 - x) (m - x * x) step x (zStart m step x)).map
    (fun p => (x, p.1, p.2))

private def allSolsLoop : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _, _, _ => []
  | fuel + 1, m, step, x, xmax =>
    if x ≤ xmax then
      solsForX m step x ++ allSolsLoop fuel m step (x + step) xmax
    else []

private def stepOf (m : ℕ) : ℕ := if m % 8 = 3 then 2 else 1

private def allSols (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  allSolsLoop (isqrtFast (m / 3)) m (stepOf m) 1 (isqrtFast (m / 3))

private lemma solsForX_sound {m step x a b c : ℕ} (hx : 1 ≤ x) (hx2 : x * x ≤ m)
    (hmem : (a, b, c) ∈ solsForX m step x) :
    a = x ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m := by
  unfold solsForX at hmem
  by_cases hobs : isObstructed (m - x * x) = true
  · rw [if_pos hobs] at hmem
    simp at hmem
  · rw [if_neg hobs, List.mem_map] at hmem
    rcases hmem with ⟨⟨b', c'⟩, htp, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have h := twoPtr_sound _ _ _ _ _ _ _ htp
    refine ⟨rfl, hx, h.1, h.2.1, ?_⟩
    have hsq : x * x + (b' * b' + c' * c') = m := by omega
    simp only [sq]
    omega

private lemma solsForX_nodup {m step x : ℕ} (hstep : 0 < step) :
    (solsForX m step x).Nodup := by
  unfold solsForX
  by_cases hobs : isObstructed (m - x * x) = true
  · rw [if_pos hobs]
    exact List.nodup_nil
  · rw [if_neg hobs]
    refine List.Nodup.map ?_ (twoPtr_pairwise _ _ _ _ _ hstep).nodup
    intro p q hpq
    have h1 : p.1 = q.1 := congrArg (fun t => t.2.1) hpq
    have h2 : p.2 = q.2 := congrArg (fun t => t.2.2) hpq
    exact Prod.ext h1 h2

private lemma allSolsLoop_sound : ∀ fuel m step x xmax a b c,
    1 ≤ x → xmax * xmax ≤ m →
    (a, b, c) ∈ allSolsLoop fuel m step x xmax →
    x ≤ a ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m := by
  intro fuel
  induction fuel with
  | zero =>
    intro m step x xmax a b c _ _ h
    simp [allSolsLoop] at h
  | succ fuel ih =>
    intro m step x xmax a b c hx hxmax h
    unfold allSolsLoop at h
    by_cases hle : x ≤ xmax
    · rw [if_pos hle, List.mem_append] at h
      rcases h with h1 | h2
      · have hx2 : x * x ≤ m := le_trans (Nat.mul_le_mul hle hle) hxmax
        have hs := solsForX_sound hx hx2 h1
        exact ⟨by omega, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
      · have hs := ih m step (x + step) xmax a b c (by omega) hxmax h2
        exact ⟨by omega, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
    · rw [if_neg hle] at h
      simp at h

private lemma allSolsLoop_nodup : ∀ fuel m step x xmax,
    0 < step → 1 ≤ x → xmax * xmax ≤ m →
    (allSolsLoop fuel m step x xmax).Nodup := by
  intro fuel
  induction fuel with
  | zero =>
    intro m step x xmax _ _ _
    simp [allSolsLoop]
  | succ fuel ih =>
    intro m step x xmax hstep hx hxmax
    unfold allSolsLoop
    by_cases hle : x ≤ xmax
    · rw [if_pos hle, List.nodup_append]
      refine ⟨solsForX_nodup hstep, ih m step (x + step) xmax hstep (by omega) hxmax, ?_⟩
      intro t ht1 t' ht2 htt
      subst htt
      have hx2 : x * x ≤ m := le_trans (Nat.mul_le_mul hle hle) hxmax
      have h1 := solsForX_sound (a := t.1) (b := t.2.1) (c := t.2.2) hx hx2 ht1
      have h2 := allSolsLoop_sound fuel m step (x + step) xmax t.1 t.2.1 t.2.2 (by omega)
        hxmax ht2
      omega
    · rw [if_neg hle]
      exact List.nodup_nil

private lemma sq_mod8 (n : ℕ) :
    (n % 2 = 1 ∧ n ^ 2 % 8 = 1) ∨ (n % 2 = 0 ∧ (n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 4)) := by
  have h2 : n % 2 = n % 8 % 2 := (Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 8)).symm
  rw [Nat.pow_mod, h2]
  have h : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases n % 8 <;> norm_num

private lemma mod8_eq3_odd {m x y z : ℕ} (hm : m % 8 = 3)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = m) :
    x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  have hx := sq_mod8 x
  have hy := sq_mod8 y
  have hz := sq_mod8 z
  generalize x ^ 2 = X at *
  generalize y ^ 2 = Y at *
  generalize z ^ 2 = Z at *
  omega

private lemma solsForX_complete {m step x y z : ℕ}
    (hm : m < 1024 * 1024) (hstep : step = 1 ∨ step = 2)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hsum : x ^ 2 + y ^ 2 + z ^ 2 = m)
    (hpar : step = 2 → x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1) :
    (x, y, z) ∈ solsForX m step x := by
  unfold solsForX
  have hsum' : x * x + y * y + z * z = m := by simpa only [sq] using hsum
  have hN_eq : y * y + z * z = m - x * x := by omega
  have hnotobs : ¬ isObstructed (m - x * x) = true := by
    intro hobs
    exact not_sum_two_sq_of_isObstructed hobs ⟨y, z, hN_eq⟩
  rw [if_neg hnotobs, List.mem_map]
  refine ⟨(y, z), ?_, rfl⟩
  have hxx : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
  have hz_le_z0 : z ≤ isqrtFast (m - x * x - x * x) := by
    have hlt := lt_isqrtFast_succ_sq (show m - x * x - x * x < 1024 * 1024 by omega)
    have hz2 : z * z ≤ m - x * x - x * x := by omega
    by_contra hgt
    have h1 : isqrtFast (m - x * x - x * x) + 1 ≤ z := by omega
    have := Nat.mul_le_mul h1 h1
    omega
  have hstep_pos : 0 < step := by omega
  have hzs : z ≤ zStart m step x ∧ z % step = zStart m step x % step := by
    unfold zStart
    rcases hstep with rfl | rfl
    · have hne : ¬ (1 = 2 ∧ isqrtFast (m - x * x - x * x) % 2 = 0) := by omega
      rw [if_neg hne]
      exact ⟨hz_le_z0, by omega⟩
    · obtain ⟨hx1, hy1, hz1⟩ := hpar rfl
      by_cases hz0even : isqrtFast (m - x * x - x * x) % 2 = 0
      · rw [if_pos ⟨rfl, hz0even⟩]
        have : z ≠ isqrtFast (m - x * x - x * x) := by omega
        omega
      · rw [if_neg (fun h => hz0even h.2)]
        omega
  have hyx : y % step = x % step := by
    rcases hstep with rfl | rfl
    · omega
    · obtain ⟨hx1, hy1, _⟩ := hpar rfl
      omega
  exact twoPtr_complete _ _ step x _ y z hstep_pos le_rfl hxy hyz hzs.1 hN_eq hyx hzs.2

private lemma allSolsLoop_complete : ∀ fuel m step x xmax a b c,
    0 < step → xmax + 1 - x ≤ fuel →
    x ≤ a → a ≤ xmax → a % step = x % step →
    (a, b, c) ∈ solsForX m step a →
    (a, b, c) ∈ allSolsLoop fuel m step x xmax := by
  intro fuel
  induction fuel with
  | zero =>
    intro m step x xmax a b c _ hfuel hxa haxmax _ _
    omega
  | succ fuel ih =>
    intro m step x xmax a b c hstep hfuel hxa haxmax hamod hmem
    unfold allSolsLoop
    have hle : x ≤ xmax := by omega
    rw [if_pos hle, List.mem_append]
    by_cases hax : a = x
    · subst hax
      exact Or.inl hmem
    · right
      have hxa' : x + step ≤ a := step_le_of_mod hstep (by omega) hamod
      refine ih m step (x + step) xmax a b c hstep (by omega) hxa' haxmax ?_ hmem
      rw [hamod, Nat.add_mod_right]

private lemma r_eq_allSols_length {m : ℕ} (hm : m < 1024 * 1024) :
    r m = (allSols m).length := by
  have hstep_cases : stepOf m = 1 ∨ stepOf m = 2 := by
    unfold stepOf
    split_ifs <;> simp
  have hstep_pos : 0 < stepOf m := by omega
  have h1 : isqrtFast (m / 3) * isqrtFast (m / 3) ≤ m / 3 := isqrtFast_sq_le _
  have hxmax2 : isqrtFast (m / 3) * isqrtFast (m / 3) ≤ m := by omega
  have hnodup : (allSols m).Nodup :=
    allSolsLoop_nodup _ m _ 1 _ hstep_pos le_rfl hxmax2
  rw [r, ← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext ⟨a, b, c⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, List.mem_toFinset]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hab, hbc, hsum⟩
    have hsum' : a * a + b * b + c * c = m := by simpa only [sq] using hsum
    have hab2 : a * a ≤ b * b := Nat.mul_le_mul hab hab
    have hbc2 : b * b ≤ c * c := Nat.mul_le_mul hbc hbc
    have ha_le_xmax : a ≤ isqrtFast (m / 3) := by
      have hlt := lt_isqrtFast_succ_sq (show m / 3 < 1024 * 1024 by omega)
      have ha2 : a * a ≤ m / 3 := by omega
      by_contra hgt
      have h2 : isqrtFast (m / 3) + 1 ≤ a := by omega
      have := Nat.mul_le_mul h2 h2
      omega
    have hpar : stepOf m = 2 → a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
      intro hs2
      have hm8 : m % 8 = 3 := by
        unfold stepOf at hs2
        split_ifs at hs2 with h8
        · exact h8
        · omega
      exact mod8_eq3_odd hm8 hsum
    have hmemX : (a, b, c) ∈ solsForX m (stepOf m) a :=
      solsForX_complete hm hstep_cases ha1 hab hbc hsum hpar
    have hamod : a % stepOf m = 1 % stepOf m := by
      rcases hstep_cases with hs1 | hs2
      · rw [hs1]
        omega
      · rw [hs2]
        have := (hpar hs2).1
        omega
    exact allSolsLoop_complete _ m _ 1 _ a b c hstep_pos (by omega) ha1 ha_le_xmax hamod hmemX
  · intro hmem
    have hs := allSolsLoop_sound _ m _ 1 _ a b c le_rfl hxmax2 hmem
    have hsum' : a * a + b * b + c * c = m := by simpa only [sq] using hs.2.2.2.2
    have ha : a ≤ a * a := Nat.le_mul_self a
    have hb : b ≤ b * b := Nat.le_mul_self b
    have hc : c ≤ c * c := Nat.le_mul_self c
    exact ⟨⟨⟨hs.2.1, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

private lemma check_case (m k : ℕ) (hm : m < 1024 * 1024) (h4 : m % 4 ≠ 0)
    (hlen : (allSols m).length = k) :
    ¬ 4 ∣ m ∧ r m = k := by
  refine ⟨fun hdvd => h4 (Nat.mod_eq_zero_of_dvd hdvd), ?_⟩
  rw [r_eq_allSols_length hm, hlen]

end OeisA095812H1

open OMA.S_oeis_a095812 OeisA095812H1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a095812_R1.H1 := by
  intro i hi
  simp only [vals, List.length_cons, List.length_nil] at hi
  interval_cases i <;>
    exact check_case _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
