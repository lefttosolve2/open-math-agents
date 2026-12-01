import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R3

/-! Excluding the normalized Fermat-level-20 balance with 11 absent.

Restoring the removed core gives the exponent-five balance. Erasing a large
Fermat prime then leaves a finite prime-support search.
-/

/- Removing the large Fermat prime preserves the support constraints. -/

namespace OMA.FermatSupport

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

def z50 (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))

structure z40 (Q : Finset ℕ) : Prop where
  prime : ∀ p ∈ Q, p.Prime ∧ p ≠ 2
  closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q
  unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  square : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ¬ c * c ∣ p + 1
  no61 : ∀ p ∈ Q, ¬ 61 ∣ p + 1
  budget : ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1)
  upper : (244 / 243) * z50 Q < 2
  lower : 2 ≤ (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * z50 Q

private lemma z7 {P : Finset ℕ} {m : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * z50 P = 2 := by
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hE := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hE
  have hf : z50 P = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    unfold z50
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    field_simp
  rw [hf]
  field_simp
  rw [pow_succ] at hE
  linarith

lemma z23 {m r : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hr : r.Prime) (hroot : r ∣ 2 ^ m + 1) (hr3 : 3 ∣ r + 1)
    (hrbig : 2 ^ 21 + 1 ≤ r) (hm : 21 ≤ m) : z40 (P.erase r) := by
  classical
  have hr2 : r ≠ 2 := by omega
  have hrnot3 : r ≠ 3 := by omega
  have outside3 {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) := by simpa
  obtain ⟨step, seed, un, root_unique, _, sq, _, core_unique⟩ :=
    facts (m := m) (K := 3 ^ 5) (K' := 1 + 3 ^ 5) (N := {3})
      hP (prime_dvd_prime_pow (e := 5) Nat.prime_three) E
  have hrP := seed r hr hr2 (outside3 hrnot3) hroot
  have hnot : ∀ p ∈ P, ¬ r ∣ p + 1 := root_unique r hr hr2 (outside3 hrnot3) hroot
  have hQp : ∀ p ∈ P.erase r, p.Prime ∧ p ≠ 2 := fun p hp => hP p (mem_of_mem_erase hp)
  have hclosed (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
      (p : ℕ) (hp : p ∈ P.erase r) (hd : c ∣ p + 1) : c ∈ P.erase r := by
    have hpP := mem_of_mem_erase hp
    exact mem_erase.mpr ⟨fun e => hnot p hpP (e ▸ hd), step c hc hc2 (outside3 hc3) p hpP hd⟩
  have hled : ¬ 3 ^ 5 ∣ ∏ p ∈ P.erase r, (p + 1) := by
    intro hd
    have hfull : 3 ^ (5 + 1) ∣ ∏ p ∈ P, (p + 1) := by
      rw [← mul_prod_erase P (fun p => p + 1) hrP, show 3 ^ (5 + 1) = 3 * 3 ^ 5 by decide]
      exact mul_dvd_mul hr3 hd
    exact budget_kernel3 (m := m) (e := 5) (S := P) hP h3 E (Subset.rfl) (hfull.mul_left _)
  have hab := z7 (m := m) hP E
  have hsplit : z50 P = (1 + 1 / (r : ℚ)) * z50 (P.erase r) := by
    unfold z50
    exact (mul_prod_erase _ _ hrP).symm
  rw [hsplit] at hab
  let correction := (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (r : ℚ))
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr.pos
  have heq : correction * ((244 / 243) * z50 (P.erase r)) = 2 := by
    calc
      _ = (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ((1 + 1 / (r : ℚ)) * z50 (P.erase r)) := by
        dsimp [correction]
        ring
      _ = 2 := hab
  have hcor : (1 : ℚ) < correction := by
    have hpow : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
    have hrecip : (0 : ℚ) < 1 / (r : ℚ) := by positivity
    exact one_lt_mul_of_lt_of_le (by linarith) (by linarith)
  have hs : (0 : ℚ) < (244 / 243) * z50 (P.erase r) := by
    apply mul_pos (by norm_num)
    exact prod_pos fun p _ => by positivity
  have hu : (244 / 243) * z50 (P.erase r) < 2 := by
    rw [← heq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hcor hs
  have hrQ : (2 : ℚ) ^ 21 + 1 ≤ r := by exact_mod_cast hrbig
  have hmQ : (2 : ℚ) ^ 21 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hcor' : correction ≤ 1 + 1 / (2 : ℚ) ^ 20 := calc
    _ ≤ (1 + 1 / (2 : ℚ) ^ 21) * (1 + 1 / ((2 : ℚ) ^ 21 + 1)) := by
      dsimp [correction]
      have h1 := one_div_le_one_div_of_le (by positivity) hmQ
      have h2 := one_div_le_one_div_of_le (by positivity) hrQ
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by norm_num
  refine ⟨hQp, hclosed,
    fun c hc hc2 hc3 p hp p' hp' => un c hc hc2 (outside3 hc3) p (mem_of_mem_erase hp) p' (mem_of_mem_erase hp'),
    fun c hc hc2 hc3 p hp => sq c hc hc2 (outside3 hc3) p (mem_of_mem_erase hp),
    fun p hp => core_unique 61 (by decide) (by decide) (by decide) (by decide) p (mem_of_mem_erase hp),
    hled, hu, ?_⟩
  calc
    2 = correction * ((244 / 243) * z50 (P.erase r)) := heq.symm
    _ ≤ (1 + 1 / (2 : ℚ) ^ 20) * ((244 / 243) * z50 (P.erase r)) :=
      mul_le_mul_of_nonneg_right hcor' hs.le
    _ = _ := (mul_assoc _ _ _).symm


end OMA.FermatSupport

/- The prime-support search for the normalized level-20 branch without 11.

The frontier soundness argument is from @aroth01 (PR #42246), using the arithmetic
and Graham path bounds of @adammcarter. This branch uses a new finite certificate.
The verifier uses early modular reduction and tests the lower bound at the next
live candidate as in @stubbi's optimization. Every certificate is kernel checked.
-/

namespace OMA.FermatSupport.Support

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def z20 (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
    let products := z20 N t
    products ++ (products.map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 4 ^ f` (two bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def z42 (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e =>
    if e = 0 then 1 % v else (z42 v f b (e / 4)) ^ 4 * b ^ (e % 4) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def z8 (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (z42 v 32 2 (v - 1) != 1 % v || (Nat.blt 3 v && z42 v 32 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def z49 (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def z31 (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def z35 (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def z38 (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
    (z20 (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def z47 (X : List ℕ) (N : ℕ) : List ℕ := z38 (z49 X) (z35 X) N

/-- The weight of `X` alone is already too large. -/
def z46 (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def z51 (X : List ℕ) : Bool := z46 X.prod (z35 X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def z13 (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def z18 (X : List ℕ) : ℕ := z13 (z35 X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def z39 (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 20 + 1) * 244 * S * (N + 1) ^ (O.length + z13 S + 1))
      (2 * 2 ^ 20 * 243 * Pi * (N - 1) ^ (O.length + z13 S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def z45 (X : List ℕ) (N : ℕ) : Bool := z39 (z49 X) (z35 X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure z56 (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  upper : (244 / 243 : ℚ) * (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 2
  lower : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^20) * (244 / 243) * (∏ p ∈ P, (1 + 1 / (p : ℚ)))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def z57 (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem z55 {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : z57 P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    z57 P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem z3 (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ z20 N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold z20
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', z3 N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (z3 N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem z26 (v : ℕ) : ∀ (f b e : ℕ), e < 4 ^ f → z42 v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 4 < 4 ^ f := by
      rw [pow_succ] at h
      omega
    by_cases he : e = 0
    · subst e
      simp [z42]
    · rw [z42, if_neg he, z26 v f b (e / 4) hlt]
      conv_rhs => rw [← Nat.div_add_mod e 4, pow_add, pow_mul']
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem z1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : z8 p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold z8
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 4 ^ 32 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, z26 p 32 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [z26 p 32 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb


inductive Rejections where
  | nil
  | node (v : ℕ) (l r : Rejections)

def Rejections.valid : Rejections → Bool
  | .nil => true
  | .node v l r => z8 v && l.valid && r.valid

def Rejections.rejects (v : ℕ) : Rejections → Bool
  | .nil => false
  | .node q l r => if v == q then true else if Nat.blt v q then rejects v l else rejects v r

lemma Rejections.z48 (v : ℕ) : ∀ t : Rejections,
    t.valid = true → t.rejects v = true → z8 v = true
  | .nil, _, h => by simp [Rejections.rejects] at h
  | .node q l r, hvalid, hreject => by
    simp only [Rejections.valid, Bool.and_eq_true] at hvalid
    simp only [Rejections.rejects] at hreject
    split at hreject
    · rename_i heq
      have : v = q := beq_iff_eq.mp heq
      subst q
      exact hvalid.1.1
    · split at hreject
      · exact z48 v l hvalid.1.2 hreject
      · exact z48 v r hvalid.2 hreject

def z27 : Rejections := Rejections.node 8 (Rejections.nil) (Rejections.nil)

def z28 := z27

set_option maxHeartbeats 0 in
lemma z2 : z28.valid = true := by decide +kernel

def z54 (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    z28.rejects v

lemma z34 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : z54 p = false := by
  have h := z1 hp hp2
  have hsmall := h
  unfold z8 at hsmall
  refine Bool.or_eq_false_iff.mpr ⟨(Bool.or_eq_false_iff.mp hsmall).1, ?_⟩
  by_contra hn
  rw [Bool.not_eq_false] at hn
  have ht := Rejections.z48 p z28 z2 hn
  simp [h] at ht

/-- Membership in a list, as a computation on numerals. -/
def z53 (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || z53 v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def z52 (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || z54 v || z53 v X || z53 v Y

/-- The least member of a list, if any. -/
def z41 : List ℕ → Option ℕ
  | [] => none
  | v :: t => match z41 t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def z25 (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match z41 l with
    | none => none
    | some v => if z52 X Y v then z25 X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

theorem z15 : ∀ l : List ℕ, z41 l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold z41 at h
    split at h <;> exact absurd h (by simp)

theorem z17 : ∀ (l : List ℕ) (y : ℕ), z41 l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [z41] at h
  | v :: t, y, h => by
    unfold z41 at h
    split at h
    · rename_i hn
      have ht := z15 t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := z17 t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem z32 (v : ℕ) : ∀ l : List ℕ, z53 v l = true ↔ v ∈ l
  | [] => by simp [z53]
  | x :: t => by
    unfold z53
    rw [Bool.or_eq_true, z32 v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem z4 (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    z25 X Y f l = some (y, r) →
    y ∈ l ∧ z52 X Y y = false ∧ (∀ v ∈ l, z52 X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, z52 X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [z25] at h
  | f + 1, l, y, r, h => by
    unfold z25 at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := z17 l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := z4 X Y f _ y r h
        have hne : ∀ w ∈ l, z52 X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem z5 (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → z25 X Y f l = none →
    ∀ v ∈ l, z52 X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold z25 at h
    split at h
    · rename_i hn
      rw [z15 l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := z17 l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := z5 X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem z6 {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem z29 {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ z49 X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem z19 (y : ℕ) (X : List ℕ) : z49 (y :: X) = z31 y X (z49 X) := by
  unfold z49 z31
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem z12 {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = z35 X :=
  List.prod_toFinset _ hn

theorem z9 {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * z35 X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← z12 hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem z14 {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem z21 {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem z36 {m : ℕ} {P : Finset ℕ} (C : z56 P m) {X Y : List ℕ} {N : ℕ} (h : z57 P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ z47 X N ∧ z52 X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ z49 X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine z29 hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (z49 X).prod := z6
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ z20 (N / 3 ^ j) (z49 X) := z3 _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * z35 X := fun h2 => by
    have h3 : 3 ^ j * z35 X ∣ (p + 1) * z35 X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := z9 hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [z21 hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold z47 z38
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold z52
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, z34 hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, z32] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, z32] at hc
      exact hY p hc hp

theorem z43 {m : ℕ} {P : Finset ℕ} (C : z56 P m) {X Y : List ℕ} {N N' : ℕ}
    (h : z57 P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ z47 X N, z52 X Y v = false → N' ≤ v) :
    z57 P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := z36 C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem z11 : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (z35 X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [z35]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := z11 t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold z35 at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem z37 {m : ℕ} {P : Finset ℕ} (C : z56 P m) {X Y : List ℕ} {N : ℕ}
    (h : z57 P X Y N) (hchk : z51 X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [z51, z46, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun p hp => hXP p (List.mem_toFinset.mp hp)
  have hpos (p : ℕ) (hp : p ∈ X) : 0 < p := (C.hP p (hXP p hp)).1.pos
  have hPi : (0 : ℚ) < X.prod := by exact_mod_cast List.prod_pos hpos
  have hweight : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = (z35 X : ℚ) / X.prod := by
    rw [List.prod_toFinset _ hXn, z11 X hpos]
  have hnum : (2 : ℚ) ≤ (244 / 243) * ((z35 X : ℚ) / X.prod) := by
    have hq : (2 * 243 : ℚ) * (X.prod : ℚ) ≤ 244 * (z35 X : ℚ) := by exact_mod_cast hchk
    rw [← mul_div_assoc, le_div_iff₀ hPi]
    linarith only [hq]
  have hmono : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hF (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  rw [hweight] at hmono
  exact (not_lt_of_ge (hnum.trans (mul_le_mul_of_nonneg_left hmono (by norm_num)))) C.upper

theorem z22 {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 20 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 20 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 20 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 20 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem z33 {m : ℕ} {P : Finset ℕ} (C : z56 P m) {X Y : List ℕ} {N : ℕ}
    (h : z57 P X Y N) (hchk : z45 X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [z45, z39, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 20 + 1) * 244 * z35 X * (N + 1) ^ ((z49 X).length + z18 X + 1) <
    2 * 2 ^ 20 * 243 * X.prod * (N - 1) ^ ((z49 X).length + z18 X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ z49 X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine z29 hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (z49 X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (z49 X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * z35 X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := z9 hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ z18 X := by
    unfold z18 z13
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4
    · exact z14 (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact z14 (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact z14 (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact z14 (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact z14 (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((z49 X).length + z18 X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((z49 X).length + z18 X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, z11 X hXpos] at hsplitP
  have hbal := C.lower
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := z22 hN5 hPipos hnum
  have hSq : (0 : ℚ) ≤ (z35 X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have h2 := mul_le_mul_of_nonneg_left hQle hSq
  apply (not_lt_of_ge hbal)
  calc
    _ ≤ (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((z35 X : ℚ) / (X.prod : ℚ) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((z49 X).length + z18 X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)))) := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((z35 X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((z49 X).length + z18 X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by ring
    _ < 2 := hfin

lemma z10 {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (h : z57 P X Y N)
    (hN : N ∈ P → N ∈ X) : z57 P X Y (N + 1) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro p hp hlt
  by_cases he : p = N
  · subst p
    exact hN hp
  · exact h.2.2.2 p hp (by omega)

/-- Any additional prime below this floor would push the known product above the target. -/
def z30 (S Pi : ℕ) : ℕ := 244 * S / (486 * Pi - 244 * S) + 1

lemma z24 {m : ℕ} {P : Finset ℕ} (C : z56 P m) {X Y : List ℕ} {N : ℕ}
    (hs : z57 P X Y N) : z57 P X Y (z30 (z35 X) X.prod) := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro p hp hpJ
  by_contra hx
  by_cases hu : z51 X = true
  · exact z37 C hs hu
  have hb : 244 * z35 X < 486 * X.prod := by
    simp only [z51, z46, Nat.ble_eq] at hu
    omega
  have hp' : p ≤ 244 * z35 X / (486 * X.prod - 244 * z35 X) := by
    unfold z30 at hpJ
    omega
  have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 486 * X.prod - 244 * z35 X)).mp hp'
  apply z37 C (z55 hs hp hx)
  simp only [z51, z46, Nat.ble_eq, List.prod_cons, z35, List.map_cons]
  calc
    2 * 243 * (p * X.prod) = p * (486 * X.prod) := by ring
    _ = p * (486 * X.prod - 244 * z35 X) + p * (244 * z35 X) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hb.le]
    _ ≤ 244 * z35 X + p * (244 * z35 X) := Nat.add_le_add_right hm _
    _ = 244 * ((p + 1) * z35 X) := by ring

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
def z44 (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    z46 Pi S || z39 O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      if Nat.blt N (z30 S Pi) then
        z44 holes f X Y (z30 S Pi) O S Pi (z38 O S (z30 S Pi))
      else
        match z25 X Y (l.length + 1) l with
        | none => z44 holes f X Y (2 * N - 1) O S Pi (z38 O S (2 * N - 1))
        | some (y, _) =>
          z39 O S Pi y || (z44 holes f (y :: X) Y (y + 1) (z31 y X O) ((y + 1) * S) (y * Pi)
              (z38 (z31 y X O) ((y + 1) * S) (y + 1)) &&
            z44 holes f X Y (y + 1) O S Pi (z38 O S (y + 1)))

theorem z48 {m : ℕ} {P : Finset ℕ} (C : z56 P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → z57 P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = z49 X → S = z35 X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ z47 X N, z52 X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ z47 X N) →
      z44 holes f X Y N O S Pi l = true → z57 P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [z44] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold z44 at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact z37 C hs h
    · exact z33 C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hjump
        have hlt : N < z30 (z35 X) X.prod := Nat.blt_eq.mp hjump
        exact z48 C holes hh f X Y _ _ _ _ _ rfl rfl rfl (by omega)
          (fun v hv _ => hv) (fun v hv => hv) h (z24 C hs)
      · split at h
        · rename_i hnone
          have hall := z5 X Y _ _ (Nat.lt_succ_self _) hnone
          refine z48 C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
            (fun v hv => hv) h (z43 C hs (by omega) fun v hv hd => ?_)
          rw [hall v (hI v hv hd)] at hd
          exact absurd hd (by simp)
        · rename_i y r hsome
          obtain ⟨hymem, hyd, hymin, _, _⟩ := z4 X Y _ _ y r hsome
          have hylt : y + 1 < 2 * N := by
            have hyc := hII y hymem
            unfold z47 z38 at hyc
            have := (List.mem_filter.mp hyc).2
            rwa [Nat.blt_eq] at this
          have hyd' := hyd
          unfold z52 at hyd'
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
          have hyX : y ∉ X := fun hm => by
            rw [(z32 y X).mpr hm] at hyd'
            exact absurd hyd'.1.2 (by simp)
          have hs' : z57 P X Y y := z43 C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · exact z33 C hs' h
          rw [Bool.and_eq_true] at h
          by_cases hy : y ∈ P
          · have hl : z38 (z31 y X (z49 X)) ((y + 1) * z35 X) (y + 1) = z47 (y :: X) (y + 1) := by
              unfold z47
              rw [z19]
              rfl
            exact z48 C holes hh f (y :: X) Y (y + 1) _ _ _ _ (z19 y X).symm rfl rfl (by omega)
              (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1
              (z10 (z55 hs' hy hyX) (fun _ => by simp))
          · exact z48 C holes hh f X Y (y + 1) _ _ _ _ rfl rfl rfl (by omega)
              (fun v hv _ => hv) (fun v hv => hv) h.2
              (z10 hs' (fun ht => (hy ht).elim))

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem z16 {m : ℕ} {P : Finset ℕ} (C : z56 P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → z57 P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : z44 holes f X Y N (z49 X) (z35 X) X.prod (z47 X N) = true) : z57 P X Y N → False :=
  z48 C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

def z60 : List ℕ := [5, 7, 31, 61]
def z59 : List ℕ := [3, 11]

set_option maxHeartbeats 0 in
theorem z61 : z44 []
    20 z60 z59 3 (z49 z60) (z35 z60) z60.prod (z47 z60 3) = true := by
  decide +kernel

theorem z58 {m : ℕ} {P : Finset ℕ} (C : z56 P m) : z57 P z60 z59 3 → False :=
  z16 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) z61


theorem z0 {m : ℕ} {P : Finset ℕ} (C : z56 P m)
    (hX : ∀ p ∈ z60, p ∈ P) (hY : ∀ p ∈ z59, p ∉ P) : False := by
  refine z58 C ⟨hX, by decide +kernel, hY, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.FermatSupport.Support

open Finset
open OMA.FermatSupport.Support

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R3.H1 := by
  classical
  refine ⟨0, ?_⟩
  intro a ha S hS hS3 hS5 hS7 hS11 hS31 hS61 hSeed hBalance
  change a % 2097152 = 1048576 at ha
  have ham : 21 ≤ a := by omega
  obtain ⟨r, hrS, hr, hrSeed, hrmod, hrBound, _, _⟩ := hSeed
  have hr3 : 3 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hrLarge : 2 ^ 21 + 1 ≤ r := hrBound
  let K : Finset ℕ := {5, 7, 31, 61}
  have hK : ∀ p ∈ K, p.Prime ∧ p ≠ 2 := by decide +kernel
  have hDisjoint : Disjoint S K := by
    refine disjoint_left.mpr fun p hpS hpK => ?_
    simp only [K, mem_insert, mem_singleton] at hpK
    rcases hpK with rfl | rfl | rfl | rfl <;> contradiction
  let P := S ∪ K
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    (mem_union.mp hp).elim (hS p) (hK p)
  have hP3 : 3 ∉ P := fun hp => (mem_union.mp hp).elim hS3 (by decide)
  have hP11 : 11 ∉ P := fun hp => (mem_union.mp hp).elim hS11 (by decide)
  have hPower : 2 ^ (a + 1) = 4096 * 2 ^ (a - 11) := by
    rw [show a + 1 = 12 + (a - 11) by omega, pow_add] <;> rfl
  have hKsucc : ∏ p ∈ K, (p + 1) = 95232 := by decide +kernel
  have hKprod : ∏ p ∈ K, p = 66185 := by decide +kernel
  have hSucc : ∏ p ∈ P, (p + 1) =
      (∏ p ∈ S, (p + 1)) * (∏ p ∈ K, (p + 1)) :=
    prod_union hDisjoint
  have hProd : ∏ p ∈ P, p = (∏ p ∈ S, p) * (∏ p ∈ K, p) :=
    prod_union hDisjoint
  have E : (2 ^ a + 1) * (1 + 3 ^ 5) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 5 * ∏ p ∈ P, p := by
    rw [hSucc, hProd, hKsucc, hKprod, hPower]
    calc
      _ = ((2 ^ a + 1) * ∏ p ∈ S, (p + 1)) * ((1 + 3 ^ 5) * 95232) := by ring
      _ = _ := by rw [hBalance]; ring
  let Q := P.erase r
  have B := OMA.FermatSupport.z23 (m := a) (r := r) hP hP3 E hr hrSeed hr3 hrLarge ham
  let C : z56 Q a := ⟨B.prime, B.upper, B.lower, B.closed, B.unique, B.square, B.no61, B.budget⟩
  have hSmall : ∀ p ∈ z60, p ∈ K ∧ p ≤ 61 := by decide +kernel
  have hX : ∀ p ∈ z60, p ∈ Q := fun p hp =>
    mem_erase.mpr ⟨by have := (hSmall p hp).2; omega, mem_union_right S (hSmall p hp).1⟩
  have hY : ∀ p ∈ z59, p ∉ Q := by
    intro p hp hpQ
    simp only [z59, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hP3 (mem_of_mem_erase hpQ)
    · exact hP11 (mem_of_mem_erase hpQ)
  exact (z0 C hX hY).elim
