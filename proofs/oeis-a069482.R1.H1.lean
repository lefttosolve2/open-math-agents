import OMAReductions.R_oeis_a069482_R1
import Mathlib

-- Step oeis-a069482.R1.H1: hypothesis H1 of reduction oeis-a069482.R1
-- Credit: @YevhenDiachenko0
-- H1 := ∀ m, 2 ≤ m → m ≤ 45 → m ∉ excluded → ∃ n, 1 ≤ n ∧ sopfr (a n) = m
--
-- Proof: `PT` packs p_1, …, p_205 (13-bit fields); a scan of 0, …, 1259 (= p_205) with exact trial division
-- (primes below 1000) checks that these are the primes in order, so `prime i = fP i`
-- (`Nat.nth_count`). For each of the 36 values m a witness n ≤ 204 is tabulated with the prime
-- factorization of a n = p_{n+1}^2 - p_n^2; the kernel checks product, primality of the factors and
-- their sum, and `Nat.primeFactorsList_unique` turns the factorization into `sopfr (a n) = m`.

namespace OMA.A069482R1H1

open OMA.S_oeis_a069482

/-! ### Exact primality by trial division (for small numbers) -/

/-- `noDiv n d f`: no `m ≥ d` with `m * m ≤ n` divides `n` (at most `f + 1` candidates tried). -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | d, 0 => Nat.blt n (d * d)
  | d, f + 1 => Nat.blt n (d * d) || (!Nat.beq (n % d) 0 && noDiv n (d + 1) f)

def primeB (n : ℕ) : Bool := Nat.ble 2 n && noDiv n 2 n

lemma noDiv_sound (n : ℕ) : ∀ f d, noDiv n d f = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d h m hm hmn
    simp only [noDiv, Nat.blt_eq] at h
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d h m hm hmn
    simp only [noDiv, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · rcases Nat.eq_or_lt_of_le hm with e | e
      · subst e
        intro hd
        have h0 := Nat.mod_eq_zero_of_dvd hd
        rw [h0] at h1
        exact absurd h1 (by decide)
      · exact ih (d + 1) h2 m e hmn

lemma noDiv_complete (n : ℕ) : ∀ f d, n < (d + f) * (d + f) →
    (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) → noDiv n d f = true := by
  intro f
  induction f with
  | zero =>
    intro d h _
    simp only [noDiv, Nat.blt_eq]
    simpa using h
  | succ f ih =>
    intro d h hm
    simp only [noDiv, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true']
    by_cases hd : n < d * d
    · exact Or.inl hd
    · right
      have h0 : n % d ≠ 0 := fun h0 => hm d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0)
      refine ⟨?_, ?_⟩
      · cases h : Nat.beq (n % d) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) h0
      exact ih (d + 1) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact h)
        (fun m hm1 hm2 => hm m (by omega) hm2)

lemma primeB_iff (n : ℕ) : primeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeB, Bool.and_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm1 hm2 => noDiv_sound n n 2 h m hm1 (Nat.le_sqrt.mp hm2)⟩
  · rintro ⟨h2, h⟩
    refine ⟨h2, noDiv_complete n n 2 ?_ (fun m hm1 hm2 => h m hm1 (Nat.le_sqrt.mpr hm2))⟩
    nlinarith

lemma small (n : ℕ) (h : primeB n = true) : n.Prime := (primeB_iff n).mp h

/-- Membership test. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | w :: ws => Nat.beq v w || memB v ws

lemma memB_sound (v : ℕ) : ∀ l, memB v l = true → v ∈ l := by
  intro l
  induction l with
  | nil => simp [memB]
  | cons w ws ih =>
    intro h
    simp only [memB, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)


/-- Strictly increasing list. -/
def sortedB : List ℕ → Bool
  | a :: b :: rest => Nat.blt a b && sortedB (b :: rest)
  | _ => true

lemma sortedB_cons {a : ℕ} {l : List ℕ} (h : sortedB (a :: l) = true) :
    sortedB l = true ∧ ∀ v ∈ l, a < v := by
  induction l generalizing a with
  | nil => simp [sortedB]
  | cons b rest ih =>
    simp only [sortedB, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hab, hrest⟩ := h
    refine ⟨hrest, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with e | e
    · omega
    · have := (ih hrest).2 v e
      omega

/-- The primes below `1000` (`1000² = 10^6`). -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

/-- Some `d` of the (increasing) list with `d * d ≤ n` divides `n`. -/
def divL (n : ℕ) (L : List ℕ) : Bool :=
  List.rec false (fun d _ ih => if Nat.blt n (d * d) then false else (Nat.beq (n % d) 0 || ih)) L

lemma divL_nil (n : ℕ) : divL n [] = false := rfl

lemma divL_cons (n d : ℕ) (ds : List ℕ) :
    divL n (d :: ds) = if Nat.blt n (d * d) then false else (Nat.beq (n % d) 0 || divL n ds) := rfl

lemma divL_false (n : ℕ) : ∀ L : List ℕ, sortedB L = true → divL n L = false →
    ∀ d ∈ L, d * d ≤ n → ¬ d ∣ n := by
  intro L
  induction L with
  | nil => intro _ _ d hd; simp at hd
  | cons e es ih =>
    intro hs h d hd hdn hdiv
    have hs' := sortedB_cons hs
    rw [divL_cons] at h
    split_ifs at h with h1
    · rw [Nat.blt_eq] at h1
      rcases List.mem_cons.mp hd with rfl | hd'
      · omega
      · have := hs'.2 d hd'
        have : e * e ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
        omega
    · simp only [Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp hd with rfl | hd'
      · have h0 := Nat.mod_eq_zero_of_dvd hdiv
        rw [h0] at h
        exact absurd h.1 (by decide)
      · exact ih hs'.1 h.2 d hd' hdn hdiv

lemma divL_true (n : ℕ) : ∀ L : List ℕ, divL n L = true → ∃ d ∈ L, d * d ≤ n ∧ d ∣ n := by
  intro L
  induction L with
  | nil => intro h; rw [divL_nil] at h; exact absurd h (by decide)
  | cons e es ih =>
    intro h
    rw [divL_cons] at h
    split_ifs at h with h1
    rw [Nat.blt_eq] at h1
    simp only [Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact ⟨e, List.mem_cons_self, by omega, Nat.dvd_of_mod_eq_zero h⟩
    · obtain ⟨d, hd, h2⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ hd, h2⟩

lemma smallPrimes_sorted : sortedB smallPrimes = true := by decide +kernel
lemma smallPrimes_prime : smallPrimes.all primeB = true := by decide +kernel
lemma smallPrimes_complete : (List.range 1000).all (fun q => !primeB q || memB q smallPrimes) = true := by
  decide +kernel

def primeS (n : ℕ) : Bool := Nat.ble 2 n && !divL n smallPrimes

lemma primeS_iff (n : ℕ) (hn : n < 1000000) : primeS n = true ↔ n.Prime := by
  simp only [primeS, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h2, hd⟩
    by_contra hnp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hq283 : n.minFac < 1000 := by
      by_contra hc
      have : 1000 * 1000 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
      rw [sq] at hsq
      omega
    have hmem : n.minFac ∈ smallPrimes := by
      have := List.all_eq_true.mp smallPrimes_complete n.minFac (List.mem_range.mpr hq283)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with h | h
      · exact absurd ((primeB_iff _).mpr hq) (by simp [h])
      · exact memB_sound _ _ h
    exact divL_false n smallPrimes smallPrimes_sorted hd n.minFac hmem (by rw [sq] at hsq; exact hsq)
      (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    cases h : divL n smallPrimes
    · rfl
    · obtain ⟨d, hd, hdn, hdiv⟩ := divL_true n smallPrimes h
      have hdp := (primeB_iff d).mp (List.all_eq_true.mp smallPrimes_prime d hd)
      rcases (Nat.dvd_prime hp).mp hdiv with e | e
      · exact absurd e hdp.one_lt.ne'
      · subst e
        have := hdp.two_le
        have : d * 2 ≤ d * d := Nat.mul_le_mul le_rfl this
        omega


/-! ### The primes p_1, …, p_205 -/

def PT : ℕ :=
  22131801744416555171261985674936634352250615079999179698030445546734987779298808301824970602130890675917060509733713319847069541542577503888546830560248572325208386258202431310953470661650565115163565366764402123167414368737023733175064705069540580569604075933635526127464826964091047887867242357476293896827733189050371782241266906392489693371091194099222883613534130418584772545178285861559291005659754091310471255349424651791161969936109061726956870657288306469166328076656371009484319441523311618882026641251339385264030051978364827446220368247356845689021680576770845723661412770172063249567889272211918254464838863788574668291770101137895547912153534179741513415988522848152033507503992557099194114486017537141014165689559841061422986051341469912980561907823629159414954958331836883863700403258408960

/-- `fP i`: field `i` (13 bits) of `PT`. -/
def fP (i : ℕ) : ℕ := (PT >>> (13 * i)) % 8192

/-- Scan from `m` with `c` primes below `m`: each prime met must be the next entry of `PT`. -/
def scanP (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ c => Nat.ble 205 c)
    (fun _ ih m c => if primeS m then Nat.beq (fP (c + 1)) m && ih (m + 1) (c + 1)
      else ih (m + 1) c) f

lemma scanP_zero (m c : ℕ) : scanP 0 m c = Nat.ble 205 c := rfl

lemma scanP_succ (f m c : ℕ) : scanP (f + 1) m c =
    if primeS m then (Nat.beq (fP (c + 1)) m && scanP f (m + 1) (c + 1)) else scanP f (m + 1) c :=
  rfl

lemma scanP_spec : ∀ f m c, m + f ≤ 1000000 → scanP f m c = true → Nat.count Nat.Prime m = c →
    ∀ i, c < i → i ≤ 205 → (fP i).Prime ∧ Nat.count Nat.Prime (fP i) = i - 1 := by
  intro f
  induction f with
  | zero =>
    intro m c _ h _ i hi1 hi2
    rw [scanP_zero, Nat.ble_eq] at h
    omega
  | succ f ih =>
    intro m c hm h hc i hi1 hi2
    rw [scanP_succ] at h
    by_cases hp : primeS m = true
    · rw [if_pos hp, Bool.and_eq_true, Nat.beq_eq] at h
      have hpr : m.Prime := (primeS_iff m (by omega)).mp hp
      by_cases e : i = c + 1
      · subst e
        rw [h.1]
        exact ⟨hpr, by rw [hc]; omega⟩
      · exact ih (m + 1) (c + 1) (by omega) h.2 (by rw [Nat.count_succ, if_pos hpr, hc]) i
          (by omega) hi2
    · rw [if_neg hp] at h
      have hnp : ¬ m.Prime := fun hh => hp ((primeS_iff m (by omega)).mpr hh)
      exact ih (m + 1) c (by omega) h (by rw [Nat.count_succ, if_neg hnp, hc, Nat.add_zero]) i
        hi1 hi2

lemma sc : scanP 1260 0 0 = true := by decide +kernel

lemma prime_eq (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 205) : prime i = fP i := by
  obtain ⟨hpr, hc⟩ := scanP_spec 1260 0 0 (by norm_num) sc (Nat.count_zero _) i (by omega) h2
  unfold prime
  rw [← hc]
  exact Nat.nth_count hpr

/-! ### The witnesses -/

/-- `(m, n, prime factors of a n)`. -/
def W : List (ℕ × ℕ × List ℕ) :=
  [(5, 1, [5]),
   (8, 2, [2, 2, 2, 2]),
   (9, 3, [2, 2, 2, 3]),
   (11, 5, [2, 2, 2, 2, 3]),
   (12, 4, [2, 2, 2, 3, 3]),
   (14, 6, [2, 2, 2, 3, 5]),
   (16, 8, [2, 2, 2, 3, 7]),
   (17, 14, [2, 2, 2, 3, 3, 5]),
   (18, 22, [2, 2, 2, 3, 3, 3, 3]),
   (19, 15, [2, 2, 2, 3, 5, 5]),
   (20, 16, [2, 2, 2, 2, 2, 3, 7]),
   (21, 27, [2, 2, 2, 3, 5, 7]),
   (22, 9, [2, 2, 2, 3, 13]),
   (23, 25, [2, 2, 2, 3, 3, 11]),
   (24, 65, [2, 2, 2, 3, 3, 5, 7]),
   (25, 30, [2, 2, 2, 2, 2, 3, 5, 7]),
   (26, 11, [2, 2, 2, 3, 17]),
   (27, 36, [2, 2, 2, 3, 7, 11]),
   (28, 62, [2, 2, 2, 2, 3, 5, 5, 7]),
   (29, 55, [2, 2, 2, 2, 3, 5, 13]),
   (30, 21, [2, 2, 2, 2, 3, 19]),
   (31, 39, [2, 2, 2, 3, 5, 17]),
   (32, 19, [2, 2, 2, 3, 23]),
   (33, 72, [2, 2, 2, 2, 3, 11, 11]),
   (34, 100, [2, 2, 2, 2, 2, 2, 2, 3, 17]),
   (35, 56, [2, 2, 2, 3, 7, 19]),
   (36, 68, [2, 2, 2, 3, 3, 5, 19]),
   (37, 141, [2, 2, 2, 2, 2, 2, 3, 5, 17]),
   (38, 127, [2, 2, 2, 3, 5, 7, 17]),
   (39, 172, [2, 2, 2, 3, 3, 3, 5, 19]),
   (40, 69, [2, 2, 2, 2, 3, 29]),
   (41, 92, [2, 2, 2, 2, 3, 7, 23]),
   (42, 24, [2, 2, 2, 2, 3, 31]),
   (43, 59, [2, 2, 2, 3, 3, 31]),
   (44, 204, [2, 2, 2, 3, 5, 11, 19]),
   (45, 42, [2, 2, 2, 3, 5, 31])]

def entryOK (e : ℕ × ℕ × List ℕ) : Bool :=
  Nat.ble 1 e.2.1 && Nat.ble e.2.1 204 &&
    Nat.beq e.2.2.prod (fP (e.2.1 + 1) ^ 2 - fP e.2.1 ^ 2) &&
    e.2.2.all (fun q => Nat.blt q 1000000 && primeS q) && Nat.beq e.2.2.sum e.1

lemma W_ok : W.all entryOK = true := by decide +kernel

lemma cover : (List.range 46).all (fun m => Nat.blt m 2 || decide (m ∈ excluded) ||
    W.any (fun e => Nat.beq e.1 m)) = true := by decide +kernel

lemma entry_sound (e : ℕ × ℕ × List ℕ) (he : entryOK e = true) :
    1 ≤ e.2.1 ∧ sopfr (a e.2.1) = e.1 := by
  simp only [entryOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true, Nat.blt_eq] at he
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := he
  refine ⟨h1, ?_⟩
  have hp : ∀ q ∈ e.2.2, q.Prime := fun q hq => (primeS_iff q (h4 q hq).1).mp (h4 q hq).2
  have ha : a e.2.1 = e.2.2.prod := by
    unfold a
    rw [prime_eq (e.2.1 + 1) (by omega) (by omega), prime_eq e.2.1 h1 (by omega)]
    exact h3.symm
  unfold sopfr
  rw [ha, ← h5]
  exact ((Nat.primeFactorsList_unique rfl hp).sum_eq).symm

end OMA.A069482R1H1

open OMA.S_oeis_a069482 OMA.A069482R1H1 in
theorem OMA.solution : OMA.R_oeis_a069482_R1.H1 := by
  intro m h1 h2 hex
  have hc := List.all_eq_true.mp cover m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Nat.blt_eq, decide_eq_true_eq, List.any_eq_true, Nat.beq_eq] at hc
  rcases hc with (h | h) | ⟨e, he, hem⟩
  · omega
  · exact absurd h hex
  · obtain ⟨hn, hs⟩ := entry_sound e (List.all_eq_true.mp W_ok e he)
    exact ⟨e.2.1, hn, hs.trans hem⟩
