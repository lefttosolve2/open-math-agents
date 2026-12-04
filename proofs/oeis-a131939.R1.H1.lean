import OMAReductions.R_oeis_a131939_R1
import Mathlib

-- Step oeis-a131939.R1.H1: hypothesis H1 of reduction oeis-a131939.R1
-- Credit: @YevhenDiachenko0
-- H1 := ∀ n, 1 ≤ n → n ≤ 20 → ∃ m, m and m + n are 3-almost primes and no j strictly between is
--
-- Proof: for each n the first such m (27, 18, 63, 8, 45, 12, 20, 130, 138, 154, 52, 30, 561, 78,
-- 1194, 1930, 4277, 292, 5343, 26353) with a prime factorization of every number m, …, m + n.
-- A list of primes with product x is a permutation of `Nat.primeFactorsList x`
-- (`Nat.primeFactorsList_unique`), so its length is the number of prime factors of x. The kernel
-- checks every product, every factor (trial division by the primes below 168, a list verified
-- complete) and the lengths: 3 at both ends, not 3 in between.

namespace OMA.A131939R1H1

open OMA.S_oeis_a131939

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

/-- The primes below `168` (`168² = 28224`). -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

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
lemma smallPrimes_complete : (List.range 168).all (fun q => !primeB q || memB q smallPrimes) = true := by
  decide +kernel

def primeS (n : ℕ) : Bool := Nat.ble 2 n && !divL n smallPrimes

lemma primeS_iff (n : ℕ) (hn : n < 28224) : primeS n = true ↔ n.Prime := by
  simp only [primeS, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h2, hd⟩
    by_contra hnp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hq283 : n.minFac < 168 := by
      by_contra hc
      have : 168 * 168 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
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


/-! ### Factorization certificates -/

/-- `l` is a list of primes below `28224` with product `x`. -/
def certOK (x : ℕ) (l : List ℕ) : Bool :=
  Nat.beq l.prod x && l.all (fun p => Nat.blt p 28224 && primeS p)

lemma certOK_len (x : ℕ) (l : List ℕ) (h : certOK x l = true) :
    (Nat.primeFactorsList x).length = l.length := by
  simp only [certOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := h
  exact (Nat.primeFactorsList_unique h1
    (fun p hp => (primeS_iff p (h2 p hp).1).mp (h2 p hp).2)).length_eq.symm

/-- Row check: entry `i` of the list certifies `m + i`, with 3 factors exactly at `i = 0` and
`i = n`; the list has `n + 1` entries. -/
def rowC (m n : ℕ) : ℕ → List (List ℕ) → Bool
  | i, [] => Nat.beq i (n + 1)
  | i, l :: ls => certOK (m + i) l &&
      (if i = 0 ∨ i = n then Nat.beq l.length 3 else !Nat.beq l.length 3) && rowC m n (i + 1) ls

lemma rowC_spec (m n : ℕ) : ∀ (F : List (List ℕ)) (i : ℕ), rowC m n i F = true →
    ∀ j, i ≤ j → j ≤ n → ((j = 0 ∨ j = n) → (Nat.primeFactorsList (m + j)).length = 3) ∧
      (¬ (j = 0 ∨ j = n) → (Nat.primeFactorsList (m + j)).length ≠ 3) := by
  intro F
  induction F with
  | nil =>
    intro i h j h1 h2
    simp only [rowC, Nat.beq_eq] at h
    omega
  | cons l ls ih =>
    intro i h j h1 h2
    simp only [rowC, Bool.and_eq_true] at h
    obtain ⟨⟨hc, hl⟩, hr⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      rw [certOK_len _ _ hc]
      by_cases hj : (i = 0 ∨ i = n)
      · rw [if_pos hj, Nat.beq_eq] at hl
        exact ⟨fun _ => hl, fun h => absurd hj h⟩
      · rw [if_neg hj, Bool.not_eq_true'] at hl
        refine ⟨fun h => absurd h hj, fun _ h3 => ?_⟩
        rw [h3] at hl
        exact absurd hl (by decide)
    · exact ih (i + 1) hr j e h2

/-- For each `n`: `(n, m, factorizations of m, m + 1, …, m + n)`. -/
def W : List (ℕ × ℕ × List (List ℕ)) :=
  [
  (1, 27, [[3, 3, 3], [2, 2, 7]]),
  (2, 18, [[2, 3, 3], [19], [2, 2, 5]]),
  (3, 63, [[3, 3, 7], [2, 2, 2, 2, 2, 2], [5, 13], [2, 3, 11]]),
  (4, 8, [[2, 2, 2], [3, 3], [2, 5], [11], [2, 2, 3]]),
  (5, 45, [[3, 3, 5], [2, 23], [47], [2, 2, 2, 2, 3], [7, 7], [2, 5, 5]]),
  (6, 12, [[2, 2, 3], [13], [2, 7], [3, 5], [2, 2, 2, 2], [17], [2, 3, 3]]),
  (7, 20, [[2, 2, 5], [3, 7], [2, 11], [23], [2, 2, 2, 3], [5, 5], [2, 13], [3, 3, 3]]),
  (8, 130, [[2, 5, 13], [131], [2, 2, 3, 11], [7, 19], [2, 67], [3, 3, 3, 5], [2, 2, 2, 17],
    [137], [2, 3, 23]]),
  (9, 138, [[2, 3, 23], [139], [2, 2, 5, 7], [3, 47], [2, 71], [11, 13], [2, 2, 2, 2, 3, 3],
    [5, 29], [2, 73], [3, 7, 7]]),
  (10, 154, [[2, 7, 11], [5, 31], [2, 2, 3, 13], [157], [2, 79], [3, 53], [2, 2, 2, 2, 2, 5],
    [7, 23], [2, 3, 3, 3, 3], [163], [2, 2, 41]]),
  (11, 52, [[2, 2, 13], [53], [2, 3, 3, 3], [5, 11], [2, 2, 2, 7], [3, 19], [2, 29], [59],
    [2, 2, 3, 5], [61], [2, 31], [3, 3, 7]]),
  (12, 30, [[2, 3, 5], [31], [2, 2, 2, 2, 2], [3, 11], [2, 17], [5, 7], [2, 2, 3, 3], [37],
    [2, 19], [3, 13], [2, 2, 2, 5], [41], [2, 3, 7]]),
  (13, 561, [[3, 11, 17], [2, 281], [563], [2, 2, 3, 47], [5, 113], [2, 283], [3, 3, 3, 3, 7],
    [2, 2, 2, 71], [569], [2, 3, 5, 19], [571], [2, 2, 11, 13], [3, 191], [2, 7, 41]]),
  (14, 78, [[2, 3, 13], [79], [2, 2, 2, 2, 5], [3, 3, 3, 3], [2, 41], [83], [2, 2, 3, 7],
    [5, 17], [2, 43], [3, 29], [2, 2, 2, 11], [89], [2, 3, 3, 5], [7, 13], [2, 2, 23]]),
  (15, 1194, [[2, 3, 199], [5, 239], [2, 2, 13, 23], [3, 3, 7, 19], [2, 599], [11, 109],
    [2, 2, 2, 2, 3, 5, 5], [1201], [2, 601], [3, 401], [2, 2, 7, 43], [5, 241], [2, 3, 3, 67],
    [17, 71], [2, 2, 2, 151], [3, 13, 31]]),
  (16, 1930, [[2, 5, 193], [1931], [2, 2, 3, 7, 23], [1933], [2, 967], [3, 3, 5, 43],
    [2, 2, 2, 2, 11, 11], [13, 149], [2, 3, 17, 19], [7, 277], [2, 2, 5, 97], [3, 647], [2, 971],
    [29, 67], [2, 2, 2, 3, 3, 3, 3, 3], [5, 389], [2, 7, 139]]),
  (17, 4277, [[7, 13, 47], [2, 3, 23, 31], [11, 389], [2, 2, 2, 5, 107], [3, 1427], [2, 2141],
    [4283], [2, 2, 3, 3, 7, 17], [5, 857], [2, 2143], [3, 1429], [2, 2, 2, 2, 2, 2, 67], [4289],
    [2, 3, 5, 11, 13], [7, 613], [2, 2, 29, 37], [3, 3, 3, 3, 53], [2, 19, 113]]),
  (18, 292, [[2, 2, 73], [293], [2, 3, 7, 7], [5, 59], [2, 2, 2, 37], [3, 3, 3, 11], [2, 149],
    [13, 23], [2, 2, 3, 5, 5], [7, 43], [2, 151], [3, 101], [2, 2, 2, 2, 19], [5, 61],
    [2, 3, 3, 17], [307], [2, 2, 7, 11], [3, 103], [2, 5, 31]]),
  (19, 5343, [[3, 13, 137], [2, 2, 2, 2, 2, 167], [5, 1069], [2, 3, 3, 3, 3, 3, 11], [5347],
    [2, 2, 7, 191], [3, 1783], [2, 5, 5, 107], [5351], [2, 2, 2, 3, 223], [53, 101], [2, 2677],
    [3, 3, 5, 7, 17], [2, 2, 13, 103], [11, 487], [2, 3, 19, 47], [23, 233], [2, 2, 2, 2, 5, 67],
    [3, 1787], [2, 7, 383]]),
  (20, 26353, [[19, 19, 73], [2, 13177], [3, 5, 7, 251], [2, 2, 11, 599], [26357],
    [2, 3, 23, 191], [43, 613], [2, 2, 2, 5, 659], [3, 3, 29, 101], [2, 7, 7, 269], [41, 643],
    [2, 2, 3, 13, 13, 13], [5, 5273], [2, 13183], [3, 11, 17, 47], [2, 2, 2, 2, 2, 2, 2, 2, 103],
    [7, 3767], [2, 3, 3, 5, 293], [26371], [2, 2, 19, 347], [3, 59, 149]])]

lemma allW : W.all (fun e => rowC e.2.1 e.1 0 e.2.2) = true := by decide +kernel

lemma coverW : (List.range 21).all (fun n => Nat.beq n 0 || W.any (fun e => Nat.beq e.1 n)) = true := by
  decide +kernel

end OMA.A131939R1H1

open OMA.S_oeis_a131939 OMA.A131939R1H1 in
theorem OMA.solution : OMA.R_oeis_a131939_R1.H1 := by
  intro n h1 h2
  have hc := List.all_eq_true.mp coverW n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at hc
  rcases hc with h0 | ⟨e, he, hen⟩
  · omega
  have hr := List.all_eq_true.mp allW e he
  obtain ⟨n', m, F⟩ := e
  simp only at hen hr
  subst hen
  have spec := rowC_spec m n' F 0 hr
  refine ⟨m, ?_, ?_, ?_⟩
  · have h0 := (spec 0 le_rfl (by omega)).1 (Or.inl rfl)
    rw [Nat.add_zero] at h0
    exact h0
  · exact (spec n' (by omega) le_rfl).1 (Or.inr rfl)
  · intro j hj1 hj2 hj
    have h3 := (spec (j - m) (by omega) (by omega)).2 (by omega)
    rw [show m + (j - m) = j by omega] at h3
    exact h3 hj
