import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! The cyclic prime equations and token allocation below are adapted from
the proof of the 65-factor case (PR #64970). -/

namespace A245211LargeCounts

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

/-- Successor on a finite cycle, defined also for the empty domain. -/
def cycleNext {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (by have hi := i.isLt; omega)⟩

section FiniteProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No nonempty proper subset can be closed under a prime-divisibility map:
its integer product quotient is already too large. -/
private theorem closed_subset_is_all (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (hf : ∀ i, p i ∣ 2 * p (f i) + 1)
    (S : Finset ι) (hS : S.Nonempty) (hclosed : ∀ i ∈ S, f i ∈ S) :
    S = univ := by
  have hdiv : (∏ i ∈ S, p i) ∣ ∏ i ∈ S, (2 * p i + 1) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      apply Nat.coprime_iff_isRelPrime.mp
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hi h))
    · intro i him
      exact (hf i).trans (dvd_prod_of_mem _ (hclosed i him))
  obtain ⟨k, hk⟩ := hdiv
  have hSpos : 0 < ∏ i ∈ S, p i := prod_pos fun i _ => (hp i).pos
  have hkmin : 2 ^ S.card + 1 ≤ k := by
    have hstrict := baseProduct_lt p S hS hp
    rw [hk, mul_comm (∏ i ∈ S, p i) k] at hstrict
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hSpos).mp hstrict)

  let T : Finset ι := univ \ S
  have hdisj : Disjoint T S := disjoint_sdiff_self_left
  have hcover : T ∪ S = univ := sdiff_union_of_subset (subset_univ S)
  have hcard : Fintype.card ι = T.card + S.card := by
    rw [← card_union_of_disjoint hdisj, hcover, card_univ]
  have hremaining : k * (∏ i ∈ T, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i ∈ T, p i := by
    have htotal := hbalance
    rw [← hcover, prod_union hdisj, prod_union hdisj, hk] at htotal
    apply Nat.eq_of_mul_eq_mul_right hSpos
    nlinarith only [htotal]
  by_contra hproper
  have hT : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hempty
    apply hproper
    simpa only [hempty, empty_union] using hcover
  have hTpos : 0 < ∏ i ∈ T, p i := prod_pos fun i _ => (hp i).pos
  have hTbound : 2 ^ T.card * (∏ i ∈ T, p i) ≤
      ∏ i ∈ T, (2 * p i + 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun _ _ => Nat.le_succ _
  have hineq := Nat.mul_le_mul hkmin hTbound
  rw [hremaining, hcard, pow_add, ← mul_assoc] at hineq
  have hcancel : (2 ^ S.card + 1) * 2 ^ T.card ≤
      2 ^ T.card * 2 ^ S.card + 1 := le_of_mul_le_mul_right hineq hTpos
  have htwo : 2 ≤ 2 ^ T.card := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (card_pos.mpr hT)
  rw [add_mul, one_mul, mul_comm (2 ^ S.card)] at hcancel
  omega

/-- A finite function with no nonempty proper closed subset has an enumeration
in which it is exactly cyclic successor. -/
private theorem enumerate_cycle [Nonempty ι] (f : ι → ι)
    (hfull : ∀ S : Finset ι, S.Nonempty →
      (∀ i ∈ S, f i ∈ S) → S = univ) :
    Bijective f ∧ ∃ e : Fin (Fintype.card ι) ≃ ι,
      ∀ i, e (cycleNext i) = f (e i) := by
  have hsurj : Surjective f := by
    have himage : univ.image f = univ := by
      apply hfull _ (univ_nonempty.image f)
      intro i _
      exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    intro y
    have hy : y ∈ univ.image f := by rw [himage]; exact mem_univ y
    obtain ⟨x, _, hxy⟩ := mem_image.mp hy
    exact ⟨x, hxy⟩
  have hinj : Injective f := Finite.injective_iff_surjective.mpr hsurj
  classical
  let x : ι := Classical.choice inferInstance
  let period : ℕ := minimalPeriod f x
  have hperiodpos : 0 < period :=
    minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
  let orbit : Finset ι := (range period).image (fun j => f^[j] x)
  have horbit : orbit = univ := by
    apply hfull
    · exact ⟨x, mem_image.mpr ⟨0, mem_range.mpr hperiodpos, rfl⟩⟩
    · intro y hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨(j + 1) % period,
        mem_range.mpr (Nat.mod_lt _ hperiodpos), ?_⟩
      dsimp only [period]
      rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have horbitcard : orbit.card = period := by
    dsimp only [orbit]
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hi) (mem_range.mp hj)).mp hij
  have hperiod : minimalPeriod f x = Fintype.card ι := by
    rw [horbit, card_univ] at horbitcard
    exact horbitcard.symm
  let enumerate : Fin (Fintype.card ι) → ι := fun i => f^[i.val] x
  have heinj : Injective enumerate := by
    intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hperiod]; exact i.isLt)
      (by rw [hperiod]; exact j.isLt)).mp hij
  have hesurj : Surjective enumerate := by
    intro y
    have hy : y ∈ orbit := by rw [horbit]; exact mem_univ y
    obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
    refine ⟨⟨j, ?_⟩, hjy⟩
    have hjlt : j < minimalPeriod f x := mem_range.mp hj
    rwa [hperiod] at hjlt
  refine ⟨⟨hinj, hsurj⟩, Equiv.ofBijective enumerate ⟨heinj, hesurj⟩, ?_⟩
  intro i
  change f^[((i.val + 1) % Fintype.card ι)] x = f (f^[i.val] x)
  have hindex : (i.val + 1) % Fintype.card ι =
      (i.val + 1) % minimalPeriod f x :=
    congrArg (fun k : ℕ => (i.val + 1) % k) hperiod.symm
  rw [hindex, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

private theorem prime_product_cycle [Nonempty ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hsize : 2 ≤ Fintype.card ι)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i) :
    ∃ P d : Fin (Fintype.card ι) → ℕ,
      (∀ i, (P i).Prime ∧ 2 ^ (Fintype.card ι - 1) < P i) ∧
      (∀ i, 2 * P (cycleNext i) + 1 = d i * P i) ∧
      (∏ i, d i) = 2 ^ Fintype.card ι + 1 := by
  classical
  have hfactor (i : ι) : ∃ j, p i ∣ 2 * p j + 1 := by
    have hdiv : p i ∣ ∏ j, (2 * p j + 1) := by
      rw [hbalance]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ i)) _
    obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff
      (fun j => 2 * p j + 1)).mp hdiv
    exact ⟨j, hj⟩
  choose f hf using hfactor
  obtain ⟨hbij, e, he⟩ := enumerate_cycle f
    (closed_subset_is_all p hp hi hbalance f hf)
  choose coefficient hc using hf
  have hcoeff : (∏ i, coefficient i) = 2 ^ Fintype.card ι + 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, coefficient i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (hc i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ Fintype.card ι + 1) := by rw [hbalance]; ring
  refine ⟨fun i => p (e i), fun i => coefficient (e i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hp _, large_prime p hp hsize hbalance _⟩
  · intro i
    change 2 * p (e (cycleNext i)) + 1 = coefficient (e i) * p (e i)
    rw [he i, hc (e i), mul_comm]
  · calc
      (∏ i, coefficient (e i)) = ∏ i, coefficient i :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = 2 ^ Fintype.card ι + 1 := hcoeff

end FiniteProducts

/-- Every squarefree fixed point with at least three distinct prime factors
produces one complete cycle of large primes with the prescribed multiplier
product.  The recurrence has a unique next residue modulo every odd modulus. -/
theorem squarefree_cycle {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r) (hr3 : 3 ≤ r) :
    ∃ p d : Fin r → ℕ,
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p (cycleNext i) + 1 = d i * p i) ∧
      (∏ i, d i) = 2 ^ r + 1 := by
  classical
  let S := n.primeFactors
  have hcard : Fintype.card S = r := by simpa [S] using hr
  have hnonempty : S.Nonempty := card_pos.mp (by dsimp [S]; omega)
  letI : Nonempty S := hnonempty.to_subtype
  have hbalance : (∏ i : S, (2 * (i : ℕ) + 1)) =
      (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
    calc
      (∏ i : S, (2 * (i : ℕ) + 1)) = ∏ p ∈ S, (2 * p + 1) :=
        prod_coe_sort S (fun p => 2 * p + 1)
      _ = (2 ^ S.card + 1) * ∏ p ∈ S, p := squarefree_fixed_point_product hs ha
      _ = (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
        rw [Fintype.card_coe]
        exact congrArg (fun v : ℕ => (2 ^ S.card + 1) * v)
          (prod_coe_sort S (fun p => p)).symm
  have hcycle := prime_product_cycle (fun i : S => (i : ℕ))
    (fun i => Nat.prime_of_mem_primeFactors i.property) Subtype.val_injective
    (by omega) hbalance
  cases hcard
  exact hcycle

end A245211LargeCounts

/-
# Allocating prime occurrences to the multipliers of a cycle

The indices of a factor list distinguish repeated prime factors.  Thus a list
such as `[3, 3, 11]` has three tokens, even though two tokens have the same
value.  The allocation theorem below uses only primality and equality of the
two products.  It does not make a squarefreeness assumption about that product.
-/

namespace A245211LargeCounts

open Finset

/-- The product of all prime tokens assigned to one position. -/
def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

/-- Every factorization of a finite product of prime occurrences allocates
each occurrence to exactly one factor.  Repeated primes remain distinct
because the allocation is indexed by positions in the list. -/
theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod
  revert d
  revert hL
  induction L with
  | nil =>
      intro hL d hprod
      refine ⟨Fin.elim0, ?_⟩
      intro i
      have hdiv : d i ∣ 1 := by
        simpa only [hprod, List.prod_nil] using
          (dvd_prod_of_mem d (mem_univ i))
      simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
      intro hL d hprod
      have hq : q.Prime := hL q (by simp)
      have htailprime : ∀ t ∈ L, t.Prime := by
        intro t ht
        exact hL t (by simp [ht])
      have hqdiv : q ∣ ∏ i, d i := by
        rw [hprod, List.prod_cons]
        exact dvd_mul_right q L.prod
      obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
      obtain ⟨c, hc⟩ := ha
      let rest : ι → ℕ := fun i => if a = i then c else d i
      have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
        by_cases hai : a = i
        · subst i
          simpa [rest] using hc
        · simp [rest, hai]
      have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
        calc
          (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) :=
            prod_congr rfl fun i _ => hpoint i
          _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i :=
            prod_mul_distrib
          _ = q * ∏ i, rest i := by simp
      have hrest : (∏ i, rest i) = L.prod := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [← hsplit, hprod, List.prod_cons]
      obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
      refine ⟨Fin.cons a pos, ?_⟩
      intro i
      rw [hpoint i, hpos i]
      simp [tokenMultiplier, Fin.prod_univ_succ]

/-- The explicit modular successor agrees with addition in `Fin r`. -/
theorem cycleNext_eq_add_one {r : ℕ} [NeZero r] (i : Fin r) :
    cycleNext i = i + 1 := by
  apply Fin.ext
  simp [cycleNext, Fin.val_add, Nat.add_mod]

/-- Moving the origin of a finite cycle commutes with cyclic successor. -/
theorem cycleNext_add {r : ℕ} [NeZero r] (i s : Fin r) :
    cycleNext i + s = cycleNext (i + s) := by
  simp only [cycleNext_eq_add_one]
  abel

/-- Translate all cycle positions so that a chosen prime token is at zero.
The bound on each prime and the exact integer recurrence are preserved. -/
theorem normalize_token_cycle {r : ℕ} [NeZero r]
    (L : List ℕ) (pos : Fin L.length → Fin r)
    (p : Fin r → ℕ) (j₀ : Fin L.length)
    (hp : ∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i)
    (hcycle : ∀ i, 2 * p (cycleNext i) + 1 =
      tokenMultiplier L pos i * p i) :
    ∃ pos' : Fin L.length → Fin r, ∃ p' : Fin r → ℕ,
      pos' j₀ = 0 ∧
      (∀ i, (p' i).Prime ∧ 2 ^ (r - 1) < p' i) ∧
      (∀ i, 2 * p' (cycleNext i) + 1 =
        tokenMultiplier L pos' i * p' i) := by
  let s := pos j₀
  refine ⟨fun j => pos j - s, fun i => p (i + s), ?_, ?_, ?_⟩
  · simp [s]
  · intro i
    exact hp (i + s)
  · intro i
    change 2 * p (cycleNext i + s) + 1 =
      tokenMultiplier L (fun j => pos j - s) i * p (i + s)
    rw [cycleNext_add, hcycle]
    congr 1
    unfold tokenMultiplier
    apply prod_congr rfl
    intro j _
    simp only [sub_eq_iff_eq_add]

/-- A squarefree fixed point gives a normalized prime-token cycle whenever
the prescribed multiplier product has been factored into a list of primes. -/
theorem squarefree_token_cycle {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r)
    (hr3 : 3 ≤ r) (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (hfactor : L.prod = 2 ^ r + 1) (j₀ : Fin L.length) :
    letI : NeZero r := ⟨by omega⟩
    ∃ pos : Fin L.length → Fin r, ∃ p : Fin r → ℕ,
      pos j₀ = 0 ∧
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p (cycleNext i) + 1 =
        tokenMultiplier L pos i * p i) := by
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨p, d, hp, hcycle, hprod⟩ := squarefree_cycle hs ha hr hr3
  obtain ⟨pos, hpos⟩ := allocate_prime_tokens L hL d (hprod.trans hfactor.symm)
  apply normalize_token_cycle L pos p j₀ hp
  intro i
  rw [← hpos i]
  exact hcycle i

end A245211LargeCounts

namespace A245211LargeCounts
open Finset

private def coefficient (spec : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (spec.map fun entry => if entry.2 = j then entry.1 else 1).prod

@[simp] private theorem coefficient_cons (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) (j : ℕ) :
    coefficient (x :: xs) j = (if x.2 = j then x.1 else 1) * coefficient xs j := rfl

private def seed (q : ℕ) (c : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let s := seed q c k
    ((c k * s.1 + s.2) % q, (2 * s.2) % q)

private def seedLoop (q : ℕ) (c : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc
  | fuel + 1, j, acc, pow =>
    seedLoop q c fuel (j + 1) ((c j * acc + pow) % q) ((2 * pow) % q)

private theorem seedLoop_eq (q : ℕ) (c : ℕ → ℕ) (fuel start : ℕ) :
    seedLoop q c fuel start (seed q c start).1 (seed q c start).2 =
      (seed q c (start + fuel)).1 := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    change seedLoop q c fuel (start + 1) (seed q c (start + 1)).1 (seed q c (start + 1)).2 = _
    rw [ih, show start + 1 + fuel = start + (fuel + 1) by omega]

private theorem seedLoop_start (q : ℕ) (c : ℕ → ℕ) (r : ℕ) :
    seedLoop q c r 0 0 1 = (seed q c r).1 := by
  simpa only [seed, Nat.zero_add] using seedLoop_eq q c r 0

private def nextResidue (q d p : ℕ) : ℕ :=
  ((d * p + (q - 1)) * ((q + 1) / 2)) % q

private def walk (q : ℕ) (c : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, p => p != 0
  | fuel + 1, j, p => p != 0 && walk q c fuel (j + 1) (nextResidue q (c j) p)

private def test (r q : ℕ) (spec : List (ℕ × ℕ)) : Bool :=
  let c := coefficient spec
  walk q c r 0 (seedLoop q c r 0 0 1)

private def projectSpec (q : ℕ) (spec : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  spec.map (fun x => (x.1 % q, x.2)) |>.filter (fun x => x.1 != 1)

private def projectedTest (r q : ℕ) (spec : List (ℕ × ℕ)) : Bool :=
  test r q (projectSpec q spec)

private theorem reduced_test {r q : ℕ} {spec reduced : List (ℕ × ℕ)}
    (h : projectedTest r q spec = true) (heq : projectSpec q spec = reduced) :
    test r q reduced = true := by
  simpa only [projectedTest, heq] using h

private def exactSeed (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => d k * exactSeed d k + 2 ^ k

theorem exactSeed_relation (r : Nat) (p d : Nat → Nat)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j) :
    ∀ k ≤ r, 2 ^ k * p k + exactSeed d k =
      (∏ j ∈ range k, d j) * p 0 := by
  intro k
  induction k with
  | zero => simp [exactSeed]
  | succ k ih =>
      intro hk
      calc
        2 ^ (k + 1) * p (k + 1) + exactSeed d (k + 1) =
            2 ^ k * (2 * p (k + 1) + 1) + d k * exactSeed d k := by
              simp only [exactSeed, pow_succ]
              ring
        _ = d k * (2 ^ k * p k + exactSeed d k) := by
              rw [hrec k (by omega)]
              ring
        _ = (∏ j ∈ range (k + 1), d j) * p 0 := by
              rw [ih (by omega), prod_range_succ]
              ring

theorem exactSeed_closed (r : Nat) (p d : Nat → Nat)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hclose : p r = p 0)
    (hprod : (∏ j ∈ range r, d j) = 2 ^ r + 1) :
    exactSeed d r = p 0 := by
  have h := exactSeed_relation r p d hrec r le_rfl
  rw [hclose, hprod] at h
  nlinarith only [h]

theorem seed_correct (r q : Nat) (hq : 1 < q) (c d : Nat → Nat)
    (hc : ∀ j < r, c j % q = d j % q) :
    ∀ k ≤ r, seed q c k = (exactSeed d k % q, 2 ^ k % q) := by
  intro k
  induction k with
  | zero => simp [seed, exactSeed, Nat.mod_eq_of_lt hq]
  | succ k ih =>
      intro hk
      rw [seed, ih (by omega)]
      apply Prod.ext
      · simp only [exactSeed, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [hc k (by omega)]
      · simp [pow_succ, Nat.mul_mod, Nat.mul_comm]

theorem nextResidue_correct (q d x y : Nat) (hq : 1 < q) (hodd : Odd q)
    (hrec : 2 * y + 1 = d * x) :
    nextResidue q (d % q) (x % q) = y % q := by
  have hinv : 2 * ((q + 1) / 2) = q + 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hsum : d * x + (q - 1) = 2 * y + q := by omega
  calc
    nextResidue q (d % q) (x % q) =
        ((d * x + (q - 1)) * ((q + 1) / 2)) % q := by
          simp [nextResidue, Nat.add_mod, Nat.mul_mod]
    _ = ((2 * y + q) * ((q + 1) / 2)) % q := by rw [hsum]
    _ = ((2 * ((q + 1) / 2)) * y + q * ((q + 1) / 2)) % q := by
          congr 1
          ring
    _ = y % q := by
          rw [hinv]
          simp [Nat.add_mul, Nat.add_mod]

theorem walk_correct (r q : Nat) (hq : 1 < q) (hodd : Odd q)
    (p c d : Nat → Nat)
    (hc : ∀ j < r, c j % q = d j % q)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hnz : ∀ j ≤ r, p j % q ≠ 0) :
    ∀ fuel j, j + fuel ≤ r → walk q c fuel j (p j % q) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro j hj
      simp [walk, hnz j (by omega)]
  | succ fuel ih =>
      intro j hj
      have hlt : j < r := by omega
      have hunit : (p j % q != 0) = true := by simp [hnz j (by omega)]
      have hnext : nextResidue q (c j) (p j % q) = p (j + 1) % q := by
        calc
          nextResidue q (c j) (p j % q) = nextResidue q (d j % q) (p j % q) := by
            simp only [nextResidue, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            rw [hc j hlt]
          _ = p (j + 1) % q := nextResidue_correct q _ _ _ hq hodd (hrec j hlt)
      rw [walk]
      simp only [hunit, Bool.true_and, hnext]
      exact ih (j + 1) (by omega)

private theorem coefficient_projected (q : ℕ) (spec : List (ℕ × ℕ)) (j : ℕ) :
    coefficient (projectSpec q spec) j % q = coefficient spec j % q := by
  unfold projectSpec
  induction spec with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 % q = 1
    · by_cases hj : x.2 = j <;>
        simp [hx, hj, Nat.mul_mod, ih]
    · by_cases hj : x.2 = j <;>
        simp [hx, hj, Nat.mul_mod, ih]

private theorem test_sound (r q : ℕ) (hq : 1 < q) (hodd : Odd q) (spec : List (ℕ × ℕ))
    (p d : ℕ → ℕ) (hc : ∀ j < r, coefficient spec j % q = d j % q)
    (hrec : ∀ j < r, 2 * p (j + 1) + 1 = d j * p j)
    (hclose : p r = p 0) (hprod : (∏ j ∈ range r, d j) = 2 ^ r + 1)
    (hnz : ∀ j ≤ r, p j % q ≠ 0) : test r q spec = true := by
  dsimp only [test]
  rw [seedLoop_start, seed_correct r q hq _ d hc r le_rfl, exactSeed_closed r p d hrec hclose hprod]
  exact walk_correct r q hq hodd p _ d hc hrec hnz r 0 (by omega)

end A245211LargeCounts

namespace A245211LargePrimes

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨401, 3, [2, 2, 2, 2, 5, 5]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩,
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨691, 3, [2, 3, 5, 23]⟩,
  ⟨809, 3, [2, 2, 2, 101]⟩,
  ⟨881, 3, [2, 2, 2, 2, 5, 11]⟩,
  ⟨997, 7, [2, 2, 3, 83]⟩,
  ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨1103, 5, [2, 19, 29]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1123, 2, [2, 3, 11, 17]⟩,
  ⟨1481, 3, [2, 2, 2, 5, 37]⟩,
  ⟨1553, 3, [2, 2, 2, 2, 97]⟩,
  ⟨1619, 2, [2, 809]⟩,
  ⟨1777, 5, [2, 2, 2, 2, 3, 37]⟩,
  ⟨1901, 2, [2, 2, 5, 5, 19]⟩,
  ⟨2083, 2, [2, 3, 347]⟩,
  ⟨2089, 7, [2, 2, 2, 3, 3, 29]⟩,
  ⟨2099, 2, [2, 1049]⟩,
  ⟨2179, 7, [2, 3, 3, 11, 11]⟩,
  ⟨2609, 3, [2, 2, 2, 2, 163]⟩,
  ⟨2833, 5, [2, 2, 2, 2, 3, 59]⟩,
  ⟨3361, 22, [2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨3389, 3, [2, 2, 7, 11, 11]⟩,
  ⟨3853, 2, [2, 2, 3, 3, 107]⟩,
  ⟨4523, 5, [2, 7, 17, 19]⟩,
  ⟨5417, 3, [2, 2, 2, 677]⟩,
  ⟨5431, 3, [2, 3, 5, 181]⟩,
  ⟨6043, 5, [2, 3, 19, 53]⟩,
  ⟨6779, 2, [2, 3389]⟩,
  ⟨11489, 3, [2, 2, 2, 2, 2, 359]⟩,
  ⟨13309, 6, [2, 2, 3, 1109]⟩,
  ⟨18131, 7, [2, 5, 7, 7, 37]⟩,
  ⟨20113, 10, [2, 2, 2, 2, 3, 419]⟩,
  ⟨20897, 3, [2, 2, 2, 2, 2, 653]⟩,
  ⟨26357, 2, [2, 2, 11, 599]⟩,
  ⟨32381, 2, [2, 2, 5, 1619]⟩,
  ⟨34301, 3, [2, 2, 5, 5, 7, 7, 7]⟩,
  ⟨36263, 5, [2, 18131]⟩,
  ⟨37171, 3, [2, 3, 3, 5, 7, 59]⟩,
  ⟨37273, 5, [2, 2, 2, 3, 1553]⟩,
  ⟨37783, 3, [2, 3, 3, 2099]⟩,
  ⟨43691, 6, [2, 5, 17, 257]⟩,
  ⟨51517, 6, [2, 2, 3, 3, 3, 3, 3, 53]⟩,
  ⟨61681, 29, [2, 2, 2, 2, 3, 5, 257]⟩,
  ⟨68821, 14, [2, 2, 3, 5, 31, 37]⟩,
  ⟨74959, 3, [2, 3, 13, 31, 31]⟩,
  ⟨81349, 2, [2, 2, 3, 6779]⟩,
  ⟨116131, 2, [2, 3, 5, 7, 7, 79]⟩,
  ⟨140761, 7, [2, 2, 2, 3, 3, 5, 17, 23]⟩,
  ⟨174763, 17, [2, 3, 3, 7, 19, 73]⟩,
  ⟨270973, 2, [2, 2, 3, 3, 3, 13, 193]⟩,
  ⟨287279, 11, [2, 239, 601]⟩,
  ⟨361223, 5, [2, 179, 1009]⟩,
  ⟨372653, 2, [2, 2, 7, 13309]⟩,
  ⟨377831, 11, [2, 5, 37783]⟩,
  ⟨440753, 3, [2, 2, 2, 2, 13, 13, 163]⟩,
  ⟨482539, 2, [2, 3, 7, 11489]⟩,
  ⟨616387, 2, [2, 3, 17, 6043]⟩,
  ⟨832963, 12, [2, 3, 13, 59, 181]⟩,
  ⟨1303439, 7, [2, 19, 34301]⟩,
  ⟨1574029, 2, [2, 2, 3, 3, 23, 1901]⟩,
  ⟨2796203, 5, [2, 23, 89, 683]⟩,
  ⟨2872003, 2, [2, 3, 7, 19, 59, 61]⟩,
  ⟨2991673, 7, [2, 2, 2, 3, 3, 37, 1123]⟩,
  ⟨3033169, 7, [2, 2, 2, 2, 3, 29, 2179]⟩,
  ⟨3991619, 2, [2, 29, 68821]⟩,
  ⟨4530629, 2, [2, 2, 337, 3361]⟩,
  ⟨10427513, 3, [2, 2, 2, 1303439]⟩,
  ⟨14357579, 2, [2, 19, 377831]⟩,
  ⟨25781083, 5, [2, 3, 37, 116131]⟩,
  ⟨28136651, 6, [2, 5, 5, 37, 67, 227]⟩,
  ⟨28634849, 3, [2, 2, 2, 2, 2, 11, 81349]⟩,
  ⟨53970481, 7, [2, 2, 2, 2, 3, 3, 5, 74959]⟩,
  ⟨68928073, 5, [2, 2, 2, 3, 2872003]⟩,
  ⟨201006107, 2, [2, 7, 14357579]⟩,
  ⟨378440669, 2, [2, 2, 2609, 36263]⟩,
  ⟨1824726041, 3, [2, 2, 2, 5, 37, 59, 20897]⟩,
  ⟨1884103651, 15, [2, 3, 3, 5, 5, 11, 13, 19, 23, 67]⟩,
  ⟨5773096597, 2, [2, 2, 3, 997, 482539]⟩,
  ⟨8831418697, 15, [2, 2, 2, 3, 3, 41, 2991673]⟩,
  ⟨1361173159043, 2, [2, 31, 26357, 832963]⟩,
  ⟨3723184606693, 2, [2, 2, 3, 53, 347, 521, 32381]⟩,
  ⟨320552943358651, 2, [2, 3, 5, 5, 71, 277, 401, 270973]⟩,
  ⟨345767385170491, 7, [2, 3, 5, 23, 211, 3853, 616387]⟩,
  ⟨1578630273237833, 5, [2, 2, 2, 53, 3723184606693]⟩,
  ⟨19449300417334793, 3, [2, 2, 2, 109, 2083, 37273, 287279]⟩,
  ⟨103219834515055549, 10, [2, 2, 3, 137, 269, 51517, 4530629]⟩,
  ⟨8732134251795343577, 3, [2, 2, 2, 11, 19, 167, 5417, 5773096597]⟩,
  ⟨2941122807484708981283, 2, [2, 372653, 10427513, 378440669]⟩,
  ⟨5475405952088925594947, 2, [2, 140761, 19449300417334793]⟩,
  ⟨57456864706946307876211, 2, [2, 3, 5, 7, 201006107, 1361173159043]⟩,
  ⟨5282364980404051013275727, 5, [2, 31, 53970481, 1578630273237833]⟩,
  ⟨31946475934898908954695947, 2, [2, 5431, 2941122807484708981283]⟩,
  ⟨20795850189963808130797677703, 6, [2, 3, 3, 7, 23, 361223, 440753, 1574029, 28634849]⟩,
  ⟨106788290443848295284382097033, 5, [2, 2, 2, 7, 19, 19, 5282364980404051013275727]⟩,
  ⟨138456026701851871409652234299, 2, [2, 11, 197, 31946475934898908954695947]⟩,
  ⟨6571488660028563369332066154149, 2, [2, 2, 79, 20795850189963808130797677703]⟩,
  ⟨778429365397887608540618330873281, 57, [2, 2, 2, 2, 2, 2, 3, 5, 37, 199, 20113, 5475405952088925594947]⟩,
  ⟨8103467492759792327149800361564410265219, 7, [2, 3, 3, 7, 7, 23, 89, 683, 6571488660028563369332066154149]⟩,
  ⟨2125820563389437533390243893834597846757304863651, 7, [2, 3, 5, 5, 17, 29, 31, 41, 131, 61681, 320552943358651, 8732134251795343577]⟩,
  ⟨2191165825376888084750157716424579062015865776131, 10, [2, 3, 5, 11, 11, 17, 31, 257, 467, 68928073, 138456026701851871409652234299]⟩,
  ⟨10038903777149910946126741017108754570611942191560591325431728188591011, 10, [2, 3, 5, 59, 167, 233, 881, 1103, 2089, 3033169, 3991619, 103219834515055549, 57456864706946307876211]⟩]

set_option maxRecDepth 5000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide

theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)

end A245211LargePrimes

namespace A245211LargeCounts

private abbrev factors115 : List ℕ := [3, 11, 691, 2796203, 1884103651, 345767385170491]

private theorem primes115 : ∀ p ∈ factors115, Nat.Prime p :=
  A245211LargePrimes.certified (by decide)

private theorem product115 : factors115.prod = 2 ^ 115 + 1 := by decide

private abbrev factors133 : List ℕ := [3, 43, 4523, 174763, 106788290443848295284382097033]

private theorem primes133 : ∀ p ∈ factors133, Nat.Prime p :=
  A245211LargePrimes.certified (by decide)

private theorem product133 : factors133.prod = 2 ^ 133 + 1 := by decide

private abbrev factors161 : List ℕ := [3, 43, 2796203, 8103467492759792327149800361564410265219]

private theorem primes161 : ∀ p ∈ factors161, Nat.Prime p :=
  A245211LargePrimes.certified (by decide)

private theorem product161 : factors161.prod = 2 ^ 161 + 1 := by decide

private abbrev factors185 : List ℕ := [3, 11, 1481, 1777, 25781083, 28136651, 778429365397887608540618330873281]

private theorem primes185 : ∀ p ∈ factors185, Nat.Prime p :=
  A245211LargePrimes.certified (by decide)

private theorem product185 : factors185.prod = 2 ^ 185 + 1 := by decide

private abbrev factors187 : List ℕ := [3, 683, 43691, 2191165825376888084750157716424579062015865776131]

private theorem primes187 : ∀ p ∈ factors187, Nat.Prime p :=
  A245211LargePrimes.certified (by decide)

private theorem product187 : factors187.prod = 2 ^ 187 + 1 := by decide

private abbrev factors205 : List ℕ := [3, 11, 83, 8831418697, 2125820563389437533390243893834597846757304863651]

private theorem primes205 : ∀ p ∈ factors205, Nat.Prime p :=
  A245211LargePrimes.certified (by decide)

private theorem product205 : factors205.prod = 2 ^ 205 + 1 := by decide

private abbrev factors295 : List ℕ := [3, 11, 2833, 37171, 1824726041, 10038903777149910946126741017108754570611942191560591325431728188591011]

private theorem primes295 : ∀ p ∈ factors295, Nat.Prime p :=
  A245211LargePrimes.certified (by decide)

private theorem product295 : factors295.prod = 2 ^ 295 + 1 := by decide

end A245211LargeCounts

namespace A245211LargeCounts
open Finset

private def tokenSpec {r : ℕ} (L : List ℕ) (pos : Fin L.length → Fin r) : List (ℕ × ℕ) :=
  List.ofFn fun j => (L[j], (pos j).val)

private theorem coefficient_tokenSpec {r : ℕ} (L : List ℕ)
    (pos : Fin L.length → Fin r) (i : Fin r) :
    coefficient (tokenSpec L pos) i.val = tokenMultiplier L pos i := by
  simp [coefficient, tokenSpec, tokenMultiplier, List.map_ofFn, Fin.prod_ofFn, Fin.val_eq_val]

private theorem prod_tokenMultiplier {r : ℕ} (L : List ℕ) (pos : Fin L.length → Fin r) :
    (∏ i, tokenMultiplier L pos i) = L.prod := by
  classical
  unfold tokenMultiplier
  rw [prod_comm]
  simp

private theorem projected_cycle_true {r : ℕ} (hr : 0 < r) (L : List ℕ)
    (hprod : L.prod = 2 ^ r + 1) (pos : Fin L.length → Fin r) (p : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i)
    (hrec : ∀ i, 2 * p (cycleNext i) + 1 = tokenMultiplier L pos i * p i)
    (q : ℕ) (hq : 1 < q) (ho : Odd q) (hsmall : q ≤ 2 ^ (r - 1)) :
    projectedTest r q (tokenSpec L pos) = true := by
  let idx (j : ℕ) : Fin r := ⟨j % r, Nat.mod_lt _ hr⟩
  let pn := fun j => p (idx j)
  let d := fun j => tokenMultiplier L pos (idx j)
  apply test_sound r q hq ho _ pn d
  · intro j hj
    rw [coefficient_projected]
    have h := coefficient_tokenSpec L pos (⟨j, hj⟩ : Fin r)
    simpa [d, idx, Nat.mod_eq_of_lt hj] using congrArg (· % q) h
  · intro j hj
    have hsucc : idx (j + 1) = cycleNext (idx j) := by
      apply Fin.ext
      simp [idx, cycleNext, Nat.mod_eq_of_lt hj]
    simpa only [pn, d, hsucc] using hrec (idx j)
  · simp [pn, idx]
  · calc
      (∏ j ∈ range r, d j) = ∏ j : Fin r, d j.val :=
        (Fin.prod_univ_eq_prod_range d r).symm
      _ = ∏ j : Fin r, tokenMultiplier L pos j := by
        apply prod_congr rfl
        intro j _
        simp [d, idx, Nat.mod_eq_of_lt j.isLt]
      _ = 2 ^ r + 1 := (prod_tokenMultiplier L pos).trans hprod
  · intro j _ hz
    have hlarge := hp (idx j)
    rcases (Nat.dvd_prime hlarge.1).mp (Nat.dvd_of_mod_eq_zero hz) with h | h
    · omega
    · change q = p (idx j) at h
      omega

private theorem count_excluded {n r : ℕ} (hs : Squarefree n) (hr : n.primeFactors.card = r)
    (hr3 : 3 ≤ r) (L : List ℕ) (hl : ∀ q ∈ L, q.Prime) (hprod : L.prod = 2 ^ r + 1)
    (j : Fin L.length)
    (reject : ∀ pos : Fin L.length → Fin r, pos j = ⟨0, by omega⟩ →
      (∀ q, 1 < q → Odd q → q ≤ 2 ^ (r - 1) → projectedTest r q (tokenSpec L pos) = true) →
      False) : OeisA245211.a n ≠ n := by
  intro ha
  letI : NeZero r := ⟨by omega⟩
  obtain ⟨pos, p, hz, hp, hrec⟩ := squarefree_token_cycle hs ha hr hr3 L hl hprod j
  exact reject pos hz (projected_cycle_true (by omega) L hprod pos p hp hrec)

end A245211LargeCounts

namespace A245211LargeCounts

private theorem allRange {n : ℕ} {f : ℕ → Bool}
    (h : (List.range n).all f = true) {i : ℕ} (hi : i < n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

-- The cofactor zero modulo three fixes the next prime's residue to one.
private def fromThree (r : ℕ) (extra : List (ℕ × ℕ)) : Bool :=
  walk 3 (coefficient ((0, 0) :: extra)) (r - 1) 1 1

private theorem fromThree_true {r : ℕ} (hr : 0 < r) (extra : List (ℕ × ℕ))
    (h : test r 3 ((0, 0) :: extra) = true) : fromThree r extra = true := by
  cases r with
  | zero => omega
  | succ r =>
    let c := coefficient ((0, 0) :: extra)
    let p := seedLoop 3 c (r + 1) 0 0 1
    change ((p != 0) && walk 3 c r 1 (nextResidue 3 (c 0) p)) = true at h
    have hzero : c 0 = 0 := by simp [c]
    have hnext : nextResidue 3 (c 0) p = 1 := by
      rw [hzero]
      simp [nextResidue]
    rw [hnext, Bool.and_eq_true] at h
    exact h.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check115Five : (List.range 115).all (fun j =>
    !(test 115 5 [(3, 0), (3, j)]) || decide (j = 1 ∨ j = 114)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check115Rest (j : ℕ) (hj : j = 1 ∨ j = 114) : (List.range 115).all (fun k =>
    !(test 115 23 [(3, 0), (11, k)] && fromThree 115 [(2, k), (2, j)])) = true := by
  rcases hj with rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check161Three : (List.range 161).all (fun j =>
    !(fromThree 161 [(2, j)]) || decide (j = 1)) = true := by decide +kernel

private def test161 (j k : ℕ) : Bool :=
  let spec := [(3, 0), (43, j), (2796203, 1), (8103467492759792327149800361564410265219, k)]
  projectedTest 161 5 spec && projectedTest 161 11 spec

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check161Rest (j : ℕ) (hj : j < 161) :
    (!(test 161 23 [(3, 0), (20, j)] && test 161 89 [(3, 0), (43, j)]) ||
      (List.range 161).all (fun k => !(test161 j k))) = true := by
  interval_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check185 : (List.range 185).all (fun j =>
    !(test 185 37 [(3, 0), (11, j)])) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check187Eleven : (List.range 187).all (fun j =>
    !(test 187 11 [(3, 0), (10, j)]) || decide (j = 5)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check187Three : (List.range 187).all (fun j =>
    !(fromThree 187 [(2, j), (2, 5)])) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check205 (j : ℕ) (hj : j < 205) :
    (!(test 205 41 [(3, 0), (11, j)]) ||
      (List.range 205).all (fun k => !(fromThree 205 [(2, j), (2, k)]))) = true := by
  interval_cases j <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check295FiftyNine : (List.range 295).all (fun j =>
    !(test 295 59 [(3, 0), (11, j)]) || decide (j = 268)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check295Three : (List.range 295).all (fun j =>
    !(fromThree 295 [(2, 268), (2, j)])) = true := by decide +kernel

end A245211LargeCounts

namespace A245211LargeCounts

set_option maxRecDepth 4000 in
private theorem noFixed115 {n : ℕ} (hs : Squarefree n)
    (hr : n.primeFactors.card = 115) : OeisA245211.a n ≠ n := by
  apply count_excluded hs hr (by decide) factors115 primes115 product115 (0 : Fin 6)
  intro pos hz check
  have hspec : tokenSpec factors115 pos =
      [(3, 0), (11, (pos 1).val), (691, (pos 2).val), (2796203, (pos 3).val), (1884103651, (pos 4).val), (345767385170491, (pos 5).val)] := by
    simp [tokenSpec, factors115, List.ofFn_succ, hz]
  have h5 := check 5 (by decide) (by decide) (by decide)
  rw [hspec] at h5
  have h5' : test 115 5 [(3, 0), (3, (pos 3).val)] = true :=
    reduced_test h5 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have h23 := check 23 (by decide) (by decide) (by decide)
  rw [hspec] at h23
  have h23' : test 115 23 [(3, 0), (11, (pos 1).val)] = true :=
    reduced_test h23 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have h3 := check 3 (by decide) (by decide) (by decide)
  rw [hspec] at h3
  have h3' : test 115 3 [(0, 0), (2, (pos 1).val), (2, (pos 3).val)] = true :=
    reduced_test h3 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have hp : (pos 3).val = 1 ∨ (pos 3).val = 114 := by
    have h := allRange check115Five (pos 3).isLt
    simpa only [h5', Bool.not_true, Bool.false_or, decide_eq_true_eq] using h
  have hanchor := fromThree_true (by decide) [(2, (pos 1).val), (2, (pos 3).val)] h3'
  have hf := allRange (check115Rest _ hp) (pos 1).isLt
  simp only [h23', hanchor, Bool.true_and, Bool.not_true, Bool.false_eq_true] at hf

set_option maxRecDepth 4000 in
private theorem noFixed133 {n : ℕ} (hs : Squarefree n)
    (hr : n.primeFactors.card = 133) : OeisA245211.a n ≠ n := by
  apply count_excluded hs hr (by decide) factors133 primes133 product133 (0 : Fin 5)
  intro pos hz check
  have hspec : tokenSpec factors133 pos =
      [(3, 0), (43, (pos 1).val), (4523, (pos 2).val), (174763, (pos 3).val), (106788290443848295284382097033, (pos 4).val)] := by
    simp [tokenSpec, factors133, List.ofFn_succ, hz]
  have h7 := check 7 (by decide) (by decide) (by decide)
  rw [hspec] at h7
  have h7' : test 133 7 [(3, 0)] = true :=
    reduced_test h7 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  revert h7'
  decide +kernel

set_option maxRecDepth 4000 in
private theorem noFixed161 {n : ℕ} (hs : Squarefree n)
    (hr : n.primeFactors.card = 161) : OeisA245211.a n ≠ n := by
  apply count_excluded hs hr (by decide) factors161 primes161 product161 (0 : Fin 4)
  intro pos hz check
  have hspec : tokenSpec factors161 pos =
      [(3, 0), (43, (pos 1).val), (2796203, (pos 2).val), (8103467492759792327149800361564410265219, (pos 3).val)] := by
    simp [tokenSpec, factors161, List.ofFn_succ, hz]
  have h3 := check 3 (by decide) (by decide) (by decide)
  rw [hspec] at h3
  have h3' : test 161 3 [(0, 0), (2, (pos 2).val)] = true :=
    reduced_test h3 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have h23 := check 23 (by decide) (by decide) (by decide)
  rw [hspec] at h23
  have h23' : test 161 23 [(3, 0), (20, (pos 1).val)] = true :=
    reduced_test h23 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have h89 := check 89 (by decide) (by decide) (by decide)
  rw [hspec] at h89
  have h89' : test 161 89 [(3, 0), (43, (pos 1).val)] = true :=
    reduced_test h89 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have hanchor := fromThree_true (by decide) [(2, (pos 2).val)] h3'
  have hfixed : (pos 2).val = 1 := by
    have hp := allRange check161Three (pos 2).isLt
    simpa only [hanchor, Bool.not_true, Bool.false_or, decide_eq_true_eq] using hp
  rw [hfixed] at hspec
  have h5 := check 5 (by decide) (by decide) (by decide)
  have h11 := check 11 (by decide) (by decide) (by decide)
  rw [hspec] at h5 h11
  have htest : test161 (pos 1).val (pos 3).val = true := by
    dsimp only [test161]
    rw [h5, h11]
    rfl
  have hrem : (List.range 161).all (fun k => !(test161 (pos 1).val k)) = true := by
    simpa only [h23', h89', Bool.true_and, Bool.not_true, Bool.false_or] using
      check161Rest (pos 1).val (pos 1).isLt
  have hf := allRange hrem (pos 3).isLt
  simp only [htest, Bool.not_true, Bool.false_eq_true] at hf

set_option maxRecDepth 4000 in
private theorem noFixed185 {n : ℕ} (hs : Squarefree n)
    (hr : n.primeFactors.card = 185) : OeisA245211.a n ≠ n := by
  apply count_excluded hs hr (by decide) factors185 primes185 product185 (0 : Fin 7)
  intro pos hz check
  have hspec : tokenSpec factors185 pos =
      [(3, 0), (11, (pos 1).val), (1481, (pos 2).val), (1777, (pos 3).val), (25781083, (pos 4).val), (28136651, (pos 5).val), (778429365397887608540618330873281, (pos 6).val)] := by
    simp [tokenSpec, factors185, List.ofFn_succ, hz]
  have h37 := check 37 (by decide) (by decide) (by decide)
  rw [hspec] at h37
  have h37' : test 185 37 [(3, 0), (11, (pos 1).val)] = true :=
    reduced_test h37 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have hf := allRange check185 (pos 1).isLt
  simp only [h37', Bool.not_true, Bool.false_eq_true] at hf

set_option maxRecDepth 4000 in
private theorem noFixed187 {n : ℕ} (hs : Squarefree n)
    (hr : n.primeFactors.card = 187) : OeisA245211.a n ≠ n := by
  apply count_excluded hs hr (by decide) factors187 primes187 product187 (0 : Fin 4)
  intro pos hz check
  have hspec : tokenSpec factors187 pos =
      [(3, 0), (683, (pos 1).val), (43691, (pos 2).val), (2191165825376888084750157716424579062015865776131, (pos 3).val)] := by
    simp [tokenSpec, factors187, List.ofFn_succ, hz]
  have h11 := check 11 (by decide) (by decide) (by decide)
  rw [hspec] at h11
  have h11' : test 187 11 [(3, 0), (10, (pos 2).val)] = true :=
    reduced_test h11 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have h3 := check 3 (by decide) (by decide) (by decide)
  rw [hspec] at h3
  have h3' : test 187 3 [(0, 0), (2, (pos 1).val), (2, (pos 2).val)] = true :=
    reduced_test h3 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have hp : (pos 2).val = 5 := by
    have h := allRange check187Eleven (pos 2).isLt
    simpa only [h11', Bool.not_true, Bool.false_or, decide_eq_true_eq] using h
  rw [hp] at h3'
  have hanchor := fromThree_true (by decide) [(2, (pos 1).val), (2, 5)] h3'
  have hf := allRange check187Three (pos 1).isLt
  simp only [hanchor, Bool.not_true, Bool.false_eq_true] at hf

set_option maxRecDepth 4000 in
private theorem noFixed205 {n : ℕ} (hs : Squarefree n)
    (hr : n.primeFactors.card = 205) : OeisA245211.a n ≠ n := by
  apply count_excluded hs hr (by decide) factors205 primes205 product205 (0 : Fin 5)
  intro pos hz check
  have hspec : tokenSpec factors205 pos =
      [(3, 0), (11, (pos 1).val), (83, (pos 2).val), (8831418697, (pos 3).val), (2125820563389437533390243893834597846757304863651, (pos 4).val)] := by
    simp [tokenSpec, factors205, List.ofFn_succ, hz]
  have h41 := check 41 (by decide) (by decide) (by decide)
  rw [hspec] at h41
  have h41' : test 205 41 [(3, 0), (11, (pos 1).val)] = true :=
    reduced_test h41 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have h3 := check 3 (by decide) (by decide) (by decide)
  rw [hspec] at h3
  have h3' : test 205 3 [(0, 0), (2, (pos 1).val), (2, (pos 2).val)] = true :=
    reduced_test h3 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have hanchor := fromThree_true (by decide) [(2, (pos 1).val), (2, (pos 2).val)] h3'
  have hrem : (List.range 205).all (fun k => !(fromThree 205 [(2, (pos 1).val), (2, k)])) = true := by
    simpa only [h41', Bool.not_true, Bool.false_or] using check205 (pos 1).val (pos 1).isLt
  have hf := allRange hrem (pos 2).isLt
  simp only [hanchor, Bool.not_true, Bool.false_eq_true] at hf

set_option maxRecDepth 4000 in
private theorem noFixed295 {n : ℕ} (hs : Squarefree n)
    (hr : n.primeFactors.card = 295) : OeisA245211.a n ≠ n := by
  apply count_excluded hs hr (by decide) factors295 primes295 product295 (0 : Fin 6)
  intro pos hz check
  have hspec : tokenSpec factors295 pos =
      [(3, 0), (11, (pos 1).val), (2833, (pos 2).val), (37171, (pos 3).val), (1824726041, (pos 4).val), (10038903777149910946126741017108754570611942191560591325431728188591011, (pos 5).val)] := by
    simp [tokenSpec, factors295, List.ofFn_succ, hz]
  have h59 := check 59 (by decide) (by decide) (by decide)
  rw [hspec] at h59
  have h59' : test 295 59 [(3, 0), (11, (pos 1).val)] = true :=
    reduced_test h59 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have h3 := check 3 (by decide) (by decide) (by decide)
  rw [hspec] at h3
  have h3' : test 295 3 [(0, 0), (2, (pos 1).val), (2, (pos 4).val)] = true :=
    reduced_test h3 (by norm_num [projectSpec, List.filter_cons, List.filter_nil])
  have hp : (pos 1).val = 268 := by
    have h := allRange check295FiftyNine (pos 1).isLt
    simpa only [h59', Bool.not_true, Bool.false_or, decide_eq_true_eq] using h
  rw [hp] at h3'
  have hanchor := fromThree_true (by decide) [(2, 268), (2, (pos 4).val)] h3'
  have hf := allRange check295Three (pos 4).isLt
  simp only [hanchor, Bool.not_true, Bool.false_eq_true] at hf

end A245211LargeCounts

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n hs h
  rcases h with h | h | h | h | h | h | h
  · exact A245211LargeCounts.noFixed115 hs h
  · exact A245211LargeCounts.noFixed133 hs h
  · exact A245211LargeCounts.noFixed161 hs h
  · exact A245211LargeCounts.noFixed185 hs h
  · exact A245211LargeCounts.noFixed187 hs h
  · exact A245211LargeCounts.noFixed205 hs h
  · exact A245211LargeCounts.noFixed295 hs h
