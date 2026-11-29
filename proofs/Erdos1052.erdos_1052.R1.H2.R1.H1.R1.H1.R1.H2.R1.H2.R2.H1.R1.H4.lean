import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H4: hypothesis H4 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1

/-!
# The exponent-thirteen residue with 11 and 47 and without 23, 31, 43 is empty

Step H4 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1`. The step is the normalized
balance of a unitary perfect number `n = 2 ^ a * 3 ^ 13 * (simple odd primes)` after the forced simple primes
`5, 7, 13, 17, 19, 103, 617, 398581` and the two further simple primes `11` and `47` have been removed:
`(2 ^ a + 1) * 2 ^ 21 * ∏ (p + 1) = 2 ^ (a + 1) * (3 ^ 7 * 11 * 47) * ∏ p` over a set `U` of odd primes that
contains none of `3, 5, 7, 11, 13, 17, 19, 23, 31, 43, 47, 103, 617, 398581`, with `16 ≤ a`. We prove that no
such `a`, `U` exist (so the bound `M = 0` works). The hypotheses on the residues of `a`, on `11 ∣ 2 ^ a + 1` and
on the supplier of `11` are not used.

Proof. Put the ten removed primes back: `P = U ∪ {5, 7, 11, 13, 17, 19, 47, 103, 617, 398581}` satisfies
`(2 ^ a + 1) * (1 + 3 ^ 13) * ∏ (p + 1) = 2 ^ (a + 1) * 3 ^ 13 * ∏ p`. Hence every odd prime `c ≠ 3` that
divides some `p + 1` is in `P`, divides only this `p + 1`, and divides it once (`facts` of the reduction
`...R1.H2.R1.H1.R1`); `398581 ∣ 1 + 3 ^ 13` divides no `p + 1`; and the 3-adic ledger (`pool_valuation` of the
step's reduction file) gives `∑ v_3 (p + 1) ≤ 13` over `P`, of which the ten known primes use `6`.

Then a certified frontier search. The state `St P X Y N b` says: the members of the list `X` are in `P`, those
of `Y` are not, every member of `P` below `N` is in `X`, and the members of `P` outside `X` have at most `b`
units of the ledger left. A member `p` of `P` in the window `[N, 2 * N - 1)` outside `X` is
`2 ^ i * 3 ^ j * d - 1` with `j ≤ b` and `d` a product of distinct open members of `X` (`cand_mem`). A state
dies when the weight of `X` is already at least `2` (`up_kill`), or when the weight of `X` times the largest
possible weight of everything above `N` is below `2` (`low_kill`: the unknown primes lie on disjoint Graham
paths that start above an open member of `X`, at one of at most `b` primes `2 ^ k * 3 ^ j - 1` with `j ≥ 1`,
or at a Mersenne prime). The kernel runs the search from `X = [5, 7, 13, 17, 19, 103, 617, 398581, 11, 47]`,
`Y = [23, 31, 43, 3]`, `N = 3`, `b = 7` (`decide +kernel`, 4552 steps, the frontier never passes 3001).

Credit. The search and its soundness proof follow the frontier search of @aroth01 (merged proof of the step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2`, where the repeated prime `z ≥ 5` has
exponent at least 32 and `5` is the closed prime). Sections 1 to 6 below are that code adapted to the repeated
prime `3` with the exact exponent `13`: the new ingredient is the ledger `b` (it bounds the exponent `j` of the
candidates and replaces the fiber bounds of the leaves `2 ^ k * z ^ j - 1`, which are not available for
`z = 3`), and the closed prime is a parameter (`398581` here). The base lemmas (`facts`, `path_bound`,
`tail_bound`, `exists_child`, ...) are those of reduction `...R1.H2.R1.H1.R1` by @adammcarter, and
`pool_valuation` is from the step's own reduction file.
-/

namespace S12E1052Ledger

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f`. -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to
the base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not the closed prime `cl`, and dividing no `x + 1` with `x` in `X`. -/
def opens (cl : ℕ) (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != cl && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (cl y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != cl && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A lower bound for the exponent of `3` in `n` (exact when the fuel is large enough). -/
def v3c : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n % 3 == 0 then v3c f (n / 3) + 1 else 0

/-- The candidates of the window `[N, 2 * N - 1)`: for `j ≤ b` with `3 ^ j ≤ N` and `d` a product of distinct
open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsL (O : List ℕ) (N b : ℕ) : List ℕ :=
  (((List.range (b + 1)).filter (fun j => Nat.ble (3 ^ j) N)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (cl : ℕ) (X : List ℕ) (N b : ℕ) : List ℕ := candsL (opens cl X) N b

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it. -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N b : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 16 + 1) * (3 ^ 13 + 1) * S * (N + 1) ^ (O.length + b + 1))
      (2 * 2 ^ 16 * 3 ^ 13 * Pi * (N - 1) ^ (O.length + b) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes (`K = 3 ^ 13`, `K' = 1 + 3 ^ 13`, `16 ≤ m`). -/
structure Ctx (cl : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hKK : K ≤ K'
  hKq : (K' : ℚ) / K ≤ ((3 : ℚ) ^ 13 + 1) / (3 : ℚ) ^ 13
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hcl : ∀ p ∈ P, ¬ cl ∣ p + 1
  hm : 16 ≤ m

/-- The state: the members of `X` are in `P`, those of `Y` are not, every member of `P` below `N` is in `X`,
and the members of `P` outside `X` use at most `b` units of the 3-adic ledger. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N b : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ (∀ p ∈ P, p < N → p ∈ X) ∧
    ∑ p ∈ P.filter (fun p => p ∉ X), (p + 1).factorization 3 ≤ b

theorem v3c_dvd : ∀ (f n : ℕ), 3 ^ v3c f n ∣ n
  | 0, n => by
    unfold v3c
    rw [pow_zero]
    exact one_dvd n
  | f + 1, n => by
    unfold v3c
    split_ifs with h
    · have h3 : n % 3 = 0 := by simpa using h
      have ih := v3c_dvd f (n / 3)
      have hmul := Nat.mul_dvd_mul_right ih 3
      rw [pow_succ]
      have e : n / 3 * 3 = n := by omega
      rwa [e] at hmul
    · rw [pow_zero]
      exact one_dvd n

theorem v3c_le (f : ℕ) {n : ℕ} (hn : n ≠ 0) : v3c f n ≤ n.factorization 3 :=
  (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp (v3c_dvd f n)

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N b y : ℕ} (h : St P X Y N b) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N (b - v3c 14 (y + 1)) := by
  classical
  obtain ⟨hXP, hXn, hY, hcl, hb⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY,
    fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN), ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact hXP x hx
  · have hmem : y ∈ P.filter (fun p => p ∉ X) := Finset.mem_filter.mpr ⟨hy, hyX⟩
    have hset : P.filter (fun p => p ∉ y :: X) = (P.filter (fun p => p ∉ X)).erase y := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
      tauto
    rw [hset]
    have hsum := Finset.add_sum_erase (P.filter (fun p => p ∉ X)) (fun p => (p + 1).factorization 3) hmem
    have hv : v3c 14 (y + 1) ≤ (y + 1).factorization 3 := v3c_le 14 (by omega)
    omega

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N b y : ℕ} (h : St P X Y N b) (hy : y ∉ P) :
    St P X (y :: Y) N b := by
  obtain ⟨hXP, hXn, hY, hcl, hb⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl, hb⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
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
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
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

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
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

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {cl : ℕ} {X : List ℕ} {c : ℕ} (hc : c ∈ X) (hcl : c ≠ cl)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens cl X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨hcl, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (cl y : ℕ) (X : List ℕ) : opens cl (y :: X) = opensCons cl y X (opens cl X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != cl && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != cl && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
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

-- Section 4. The window lemma: a member of `P` in the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {cl m K K' : ℕ} {P : Finset ℕ} (C : Ctx cl P m K K') {X Y : List ℕ} {N b : ℕ}
    (h : St P X Y N b) {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands cl X N b ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl, hb⟩ := h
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
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens cl X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hcl p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens cl X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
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
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : 3 ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjb : j < b + 1 := by
    have h1 : j ≤ (p + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp hjdvd
    have h2 : (p + 1).factorization 3 ≤ ∑ q ∈ P.filter (fun q => q ∉ X), (q + 1).factorization 3 :=
      Finset.single_le_sum (f := fun q => (q + 1).factorization 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hp, hpX⟩)
    omega
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens cl X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsL
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjb, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {cl m K K' : ℕ} {P : Finset ℕ} (C : Ctx cl P m K K') {X Y : List ℕ} {N N' b : ℕ}
    (h : St P X Y N b) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands cl X N b, dead X Y v = false → N' ≤ v) :
    St P X Y N' b := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_, h.2.2.2.2⟩
  by_cases hpN : p < N
  · exact h.2.2.2.1 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {cl m K K' : ℕ} {P : Finset ℕ} (C : Ctx cl P m K K') {X Y : List ℕ} {N b : ℕ}
    (h : St P X Y N b) (hchk : upOkA X.prod (succProd X) = true) : False := by
  obtain ⟨hXP, hXn, -, -, -⟩ := h
  simp only [upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have hK' : 0 < K' := lt_of_lt_of_le C.hK0 C.hKK
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C.hKK (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {cl m K K' : ℕ} {P : Finset ℕ} (C : Ctx cl P m K K') :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 16 + 1) * (3 ^ 13 + 1) * S * (N + 1) ^ (E + 1) <
      2 * 2 ^ 16 * 3 ^ 13 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 16) * (((3 : ℚ) ^ 13 + 1) / (3 : ℚ) ^ 13) * ((S : ℚ) / Pi) *
      ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E * (((N : ℚ) + 1) / ((N : ℚ) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 16) * (((3 : ℚ) ^ 13 + 1) / (3 : ℚ) ^ 13) * ((S : ℚ) / Pi) *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
        ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3))) =
      (((2 : ℚ) ^ 16 + 1) * ((3 : ℚ) ^ 13 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 16 * (3 : ℚ) ^ 13 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ)) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow, pow_succ]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {cl m K K' : ℕ} {P : Finset ℕ} (C : Ctx cl P m K K') {X Y : List ℕ} {N b : ℕ}
    (h : St P X Y N b) (hchk : lowOkA (opens cl X) (succProd X) X.prod N b = true) : False := by
  obtain ⟨hXP, hXn, -, hcl, hb⟩ := h
  simp only [lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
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
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens cl X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hcl q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens cl X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens cl X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with 3 | q + 1: at most b of them, by the ledger
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ b := by
    have hsub : (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1) ⊆ P.filter (fun p => p ∉ X) :=
      fun q hq => hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    calc ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card
        = ∑ _q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1).factorization 3 :=
          Finset.sum_le_sum fun q hq => Nat.one_le_of_lt
            (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2)
      _ ≤ ∑ q ∈ P.filter (fun p => p ∉ X), (q + 1).factorization 3 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ b := hb
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ b := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardB)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens cl X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens cl X).length + b) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, pow_add, mul_assoc]
    exact mul_le_mul hprodA
      (mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (pow_nonneg hB0 _))
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq (E := (opens cl X).length + b) hN5 hPipos hnum
  have hm16 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 16 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 16) * (((3 : ℚ) ^ 13 + 1) / (3 : ℚ) ^ 13) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens cl X).length + b) * (((N : ℚ) + 1) / ((N : ℚ) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 16) * (((3 : ℚ) ^ 13 + 1) / (3 : ℚ) ^ 13) :=
      mul_le_mul (by linarith) C.hKq hKq0 (by positivity)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens cl X).length + b) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 16) * (((3 : ℚ) ^ 13 + 1) / (3 : ℚ) ^ 13) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens cl X).length + b) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`, `b`. `O`, `S`, `Pi` are the open members of `X`,
the product of the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window
`[N, 2 * N - 1)` that are still to be looked at. -/
def search (cl : ℕ) : ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, b, l =>
    upOkA Pi S || lowOkA O S Pi N b ||
      match firstLive X Y (l.length + 1) l with
      | none => search cl f X Y (2 * N - 1) O S Pi b (candsL O (2 * N - 1) b)
      | some (y, r) =>
        search cl f (y :: X) Y y (opensCons cl y X O) ((y + 1) * S) (y * Pi) (b - v3c 14 (y + 1))
            (candsL (opensCons cl y X O) y (b - v3c 14 (y + 1))) &&
          search cl f X (y :: Y) N O S Pi b r

theorem sound {cl m K K' : ℕ} {P : Finset ℕ} (C : Ctx cl P m K K') :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi b : ℕ) (l : List ℕ),
      O = opens cl X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands cl X N b, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands cl X N b) →
      search cl f X Y N O S Pi b l = true → St P X Y N b → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, b, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C f X Y (2 * N - 1) _ _ _ _ _ rfl rfl rfl (by omega) (fun _ hv _ => hv)
          (fun _ hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsL at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y b := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsL (opensCons cl y X (opens cl X)) y (b - v3c 14 (y + 1)) =
              cands cl (y :: X) y (b - v3c 14 (y + 1)) := by
            unfold cands
            rw [opens_cons]
          exact sound C f (y :: X) Y y _ _ _ _ _ (opens_cons cl y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C f X (y :: Y) N _ _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {cl m K K' : ℕ} {P : Finset ℕ} (C : Ctx cl P m K K') (f : ℕ) (X Y : List ℕ) (N b : ℕ)
    (hN : 1 ≤ N)
    (h : search cl f X Y N (opens cl X) (succProd X) X.prod b (cands cl X N b) = true) :
    St P X Y N b → False :=
  sound C f X Y N _ _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h

-- Section 7. The evaluation.

set_option maxHeartbeats 0 in
theorem eval47 : search 398581 1000 [5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] [23, 31, 43, 3] 3
    (opens 398581 [5, 7, 13, 17, 19, 103, 617, 398581, 11, 47])
    (succProd [5, 7, 13, 17, 19, 103, 617, 398581, 11, 47])
    ([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ).prod 7
    (cands 398581 [5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] 3 7) = true := by
  decide +kernel

-- Section 8. From the step to the search.

/-- The ten primes that the step has removed. -/
def F0 : Finset ℕ := {5, 7, 11, 13, 17, 19, 47, 103, 617, 398581}

theorem F0_prime : ∀ p ∈ F0, p.Prime ∧ p ≠ 2 := by
  intro p hp
  simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

theorem X0_sub : ∀ x ∈ ([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ), x ∈ F0 := by
  decide +kernel

theorem Y0_out : ∀ y ∈ ([23, 31, 43, 3] : List ℕ), y ∉ F0 := by
  decide +kernel

theorem F0_succ : ∏ p ∈ F0, (p + 1) = 3569716722000199680 := by
  decide +kernel

theorem F0_prod : ∏ p ∈ F0, p = 1924613125383503555 := by
  decide +kernel

theorem X0_ledger : (([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ).map
    (fun x => v3c 14 (x + 1))).sum = 6 := by
  decide +kernel

theorem step_false {a : ℕ} {U : Finset ℕ} (ha : 16 ≤ a)
    (hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ≠ 47 ∧ p ≠ 43 ∧ p ≠ 31 ∧ p ≠ 23 ∧
      p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ))
    (E : (2 ^ a + 1) * 2 ^ 21 * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * (3 ^ 7 * 11 * 47) * (∏ p ∈ U, p)) :
    False := by
  classical
  have hUF : ∀ p ∈ U, p ∉ F0 := by
    intro p hp hF
    obtain ⟨-, -, h11, h47, -, -, -, hnot⟩ := hU p hp
    simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hF
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    omega
  have hdisj : Disjoint U F0 := Finset.disjoint_left.mpr hUF
  have hP : ∀ p ∈ U ∪ F0, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact ⟨(hU p h).1, (hU p h).2.1⟩
    · exact F0_prime p h
  have EP : (2 ^ a + 1) * (1 + 3 ^ 13) * ∏ p ∈ U ∪ F0, (p + 1) =
      2 ^ (a + 1) * 3 ^ 13 * ∏ p ∈ U ∪ F0, p := by
    rw [Finset.prod_union hdisj, Finset.prod_union hdisj, F0_succ, F0_prod]
    have h1 : (2 ^ a + 1) * (1 + 3 ^ 13) * ((∏ p ∈ U, (p + 1)) * 3569716722000199680) =
        2713816186469195535 * ((2 ^ a + 1) * 2 ^ 21 * (∏ p ∈ U, (p + 1))) := by ring
    have h2 : 2 ^ (a + 1) * 3 ^ 13 * ((∏ p ∈ U, p) * 1924613125383503555) =
        2713816186469195535 * (2 ^ (a + 1) * (3 ^ 7 * 11 * 47) * (∏ p ∈ U, p)) := by ring
    rw [h1, h2, E]
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, -, S8⟩ := facts hP (prime_dvd_prime_pow (e := 13) Nat.prime_three) EP
  have C : Ctx 398581 (U ∪ F0) a (3 ^ 13) (1 + 3 ^ 13) :=
    { hP := hP
      E := EP
      hK0 := by norm_num
      hKK := Nat.le_add_left _ _
      hKq := by
        push_cast
        exact le_of_eq (by ring)
      s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
      s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
      hcl := S8 398581 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
      hm := ha }
  have hXP : ∀ x ∈ ([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ), x ∈ U ∪ F0 :=
    fun x hx => Finset.mem_union_right _ (X0_sub x hx)
  have hYP : ∀ y ∈ ([23, 31, 43, 3] : List ℕ), y ∉ U ∪ F0 := by
    intro y hy hmem
    rcases Finset.mem_union.mp hmem with h | h
    · obtain ⟨-, -, -, -, h43, h31, h23, hnot⟩ := hU y h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      omega
    · exact Y0_out y hy h
  have h3P : 3 ∉ U ∪ F0 := hYP 3 (by decide)
  have hpool := ThirteenEleven.pool_valuation (fun p hp => (hP p hp).1) EP 3
  have hledger : ∑ p ∈ (U ∪ F0).filter (fun p => p ∉ ([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ)),
      (p + 1).factorization 3 ≤ 7 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (U ∪ F0)
      (fun p => p ∈ ([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ)) (fun p => (p + 1).factorization 3)
    have hfil : (U ∪ F0).filter (fun p => p ∈ ([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ)) =
        ([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ).toFinset := by
      ext x
      rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
    rw [hfil, List.sum_toFinset _ (by decide)] at hsplit
    have hlow : (([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ).map (fun x => v3c 14 (x + 1))).sum ≤
        (([5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] : List ℕ).map (fun x => (x + 1).factorization 3)).sum :=
      List.sum_le_sum fun x _ => v3c_le 14 (Nat.succ_ne_zero x)
    rw [X0_ledger] at hlow
    simp only [h3P, if_false, if_true, show ¬ (3 : ℕ) = 2 by decide] at hpool
    omega
  have hSt : St (U ∪ F0) [5, 7, 13, 17, 19, 103, 617, 398581, 11, 47] [23, 31, 43, 3] 3 7 := by
    refine ⟨hXP, by decide, hYP, fun p hp hp3 => ?_, hledger⟩
    have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
  exact chunk_sound C 1000 _ _ 3 7 (by norm_num) eval47 hSt

end S12E1052Ledger

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.H4 := by
  refine ⟨0, fun a U h16 _ hU _ E _ => ?_⟩
  exact (S12E1052Ledger.step_false h16 hU E).elim
