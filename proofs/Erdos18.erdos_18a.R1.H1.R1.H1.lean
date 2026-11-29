import OMAReductions.R_Erdos18_erdos_18a_R1_H1_R1

/-!
# Proof of H1 for Erdős 18(a) dyadic-shift reduction

We construct `xs` as the sum-convolution of a base layer `[1, ..., 2 ^ M₀]`
(with `M₀ = Nat.log 2 (32 * k)`) and dyadically spaced prime-product layers
whose elements are products of distinct primes `≤ 32 * k` below `2 ^ M`.
Chebyshev's lower bound on the prime counting function gives the required
nonconcentration at every dyadic scale `1 ≤ L ≤ k`.
-/

-- Step H1 of reduction Erdos18.erdos_18a.R1.H1.R1 (reductions/Erdos18.erdos_18a.R1.H1.R1.lean)
-- Credit: @julianibarz

namespace Erdos18H1Helper

open Filter Finset

/-- Number of entries in `xs` congruent to `z` modulo `m`. -/
def countMod (xs : List ℕ) (m : ℕ) (z : ZMod m) : ℕ :=
  (xs.filter fun x : ℕ => (x : ZMod m) = z).length

lemma countMod_nil (m : ℕ) (z : ZMod m) : countMod [] m z = 0 := rfl

lemma countMod_cons (a : ℕ) (xs : List ℕ) (m : ℕ) (z : ZMod m) :
    countMod (a :: xs) m z = (if (a : ZMod m) = z then 1 else 0) + countMod xs m z := by
  unfold countMod
  by_cases h : (a : ZMod m) = z <;> simp [h, Nat.add_comm]

lemma filter_cast_eq_countMod (xs : List ℕ) (m : ℕ) (z : ZMod m) :
    (List.filter (fun x : ZMod m => decide (x = z))
      (do let a ← xs; pure (a : ZMod m))).length = countMod xs m z := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have hbind : (do let x ← a :: xs; pure (x : ZMod m)) =
          (a : ZMod m) :: (do let x ← xs; pure (x : ZMod m)) := rfl
      rw [hbind, List.filter_cons, countMod_cons]
      by_cases h : (a : ZMod m) = z
      · simp only [h, decide_true, ite_true, List.length_cons, ih, Nat.add_comm]
      · simp only [h, decide_false, Bool.false_eq_true, ite_false, zero_add, ih]

lemma countMod_append (xs ys : List ℕ) (m : ℕ) (z : ZMod m) :
    countMod (xs ++ ys) m z = countMod xs m z + countMod ys m z := by
  simp [countMod, List.filter_append]

lemma countMod_eq_sum_ite (xs : List ℕ) (m : ℕ) (z : ZMod m) :
    countMod xs m z = (xs.map fun x : ℕ => if (x : ZMod m) = z then 1 else 0).sum := by
  induction xs with
  | nil => simp [countMod]
  | cons a xs ih => simp [countMod_cons, ih]

lemma countMod_map_add (a : ℕ) (xs : List ℕ) (m : ℕ) (z : ZMod m) :
    countMod (xs.map fun s : ℕ => a + s) m z = countMod xs m (z - (a : ZMod m)) := by
  unfold countMod
  rw [List.filter_map, List.length_map]
  congr 2
  ext s
  simp [Nat.cast_add, eq_sub_iff_add_eq']

lemma list_sum_map_add (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]; omega

lemma list_sum_map_le_mul (xs : List ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ x ∈ xs, f x ≤ c) :
    (xs.map f).sum ≤ (xs.length : ℝ) * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha : f a ≤ c := hf a (by simp)
      have hxs : (xs.map f).sum ≤ (xs.length : ℝ) * c :=
        ih fun x hx => hf x (by simp [hx])
      linarith

lemma nat_cast_list_sum_map (xs : List ℕ) (f : ℕ → ℕ) :
    (((xs.map f).sum : ℕ) : ℝ) = (xs.map fun x => (f x : ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

/-- Convolution (all sums) of two lists. -/
def listAdd (A B : List ℕ) : List ℕ :=
  A.flatMap fun a => B.map fun b => a + b

lemma length_listAdd (A B : List ℕ) :
    (listAdd A B).length = A.length * B.length := by
  induction A with
  | nil => simp [listAdd]
  | cons a A _ =>
      simp [listAdd, Nat.succ_mul, Nat.add_comm]

lemma countMod_listAdd_eq_left (A B : List ℕ) (m : ℕ) (z : ZMod m) :
    countMod (listAdd A B) m z = (A.map fun a : ℕ => countMod B m (z - (a : ZMod m))).sum := by
  induction A with
  | nil => simp [listAdd, countMod]
  | cons a A ih =>
      change countMod ((B.map fun b : ℕ => a + b) ++ listAdd A B) m z = _
      rw [countMod_append, countMod_map_add, ih]
      simp

lemma countMod_listAdd_eq_right (A B : List ℕ) (m : ℕ) (z : ZMod m) :
    countMod (listAdd A B) m z = (B.map fun b : ℕ => countMod A m (z - (b : ZMod m))).sum := by
  rw [countMod_listAdd_eq_left]
  induction A with
  | nil =>
      simp [countMod_nil]
  | cons a A ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hpoint : (B.map fun b : ℕ => countMod (a :: A) m (z - (b : ZMod m))) =
          B.map fun b : ℕ =>
            (if (b : ZMod m) = z - (a : ZMod m) then 1 else 0) +
              countMod A m (z - (b : ZMod m)) := by
        apply List.map_congr_left
        intro b _
        rw [countMod_cons]
        have heq : ((a : ZMod m) = z - (b : ZMod m)) ↔ ((b : ZMod m) = z - (a : ZMod m)) := by
          constructor <;> intro h <;> rw [eq_sub_iff_add_eq] at h ⊢ <;>
            simpa [add_comm] using h
        simp [heq]
      rw [hpoint, list_sum_map_add, ← countMod_eq_sum_ite]

lemma countMod_listAdd_le_of_left (A B : List ℕ) (m : ℕ) (c : ℝ)
    (hA : ∀ w : ZMod m, (countMod A m w : ℝ) ≤ c * (A.length : ℝ)) (z : ZMod m) :
    (countMod (listAdd A B) m z : ℝ) ≤ c * ((listAdd A B).length : ℝ) := by
  rw [countMod_listAdd_eq_right, length_listAdd, Nat.cast_mul, nat_cast_list_sum_map]
  have h1 := list_sum_map_le_mul B (fun b : ℕ => (countMod A m (z - (b : ZMod m)) : ℝ))
    (c * (A.length : ℝ)) (fun b _ => hA (z - (b : ZMod m)))
  linarith

lemma countMod_listAdd_le_of_right (A B : List ℕ) (m : ℕ) (c : ℝ)
    (hB : ∀ w : ZMod m, (countMod B m w : ℝ) ≤ c * (B.length : ℝ)) (z : ZMod m) :
    (countMod (listAdd A B) m z : ℝ) ≤ c * ((listAdd A B).length : ℝ) := by
  rw [countMod_listAdd_eq_left, length_listAdd, Nat.cast_mul, nat_cast_list_sum_map]
  have h1 := list_sum_map_le_mul A (fun a : ℕ => (countMod B m (z - (a : ZMod m)) : ℝ))
    (c * (B.length : ℝ)) (fun a _ => hB (z - (a : ZMod m)))
  linarith

/-- Iterated sum-convolution of a list of lists. -/
def listSumProd : List (List ℕ) → List ℕ
  | [] => [0]
  | A :: Ls => listAdd A (listSumProd Ls)

lemma length_listSumProd_pos : ∀ Ls : List (List ℕ),
    (∀ A ∈ Ls, 0 < A.length) → 0 < (listSumProd Ls).length
  | [], _ => by simp [listSumProd]
  | A :: Ls, h => by
      simp only [listSumProd, length_listAdd]
      exact Nat.mul_pos (h A (by simp)) (length_listSumProd_pos Ls fun B hB => h B (by simp [hB]))

lemma mem_listSumProd : ∀ {Ls : List (List ℕ)} {x : ℕ},
    x ∈ listSumProd Ls →
    ∃ S : List ℕ, S.length = Ls.length ∧ List.Forall₂ (· ∈ ·) S Ls ∧ S.sum = x
  | [], x, hx => by
      simp only [listSumProd, List.mem_singleton] at hx
      exact ⟨[], rfl, List.Forall₂.nil, hx.symm⟩
  | A :: Ls, x, hx => by
      simp only [listSumProd, listAdd, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨a, ha, s, hs, rfl⟩ := hx
      obtain ⟨S, hlen, hfor, hsum⟩ := mem_listSumProd hs
      exact ⟨a :: S, by simp [hlen], List.Forall₂.cons ha hfor, by simp [hsum]⟩

lemma countMod_listSumProd_le : ∀ {Ls : List (List ℕ)} {A : List ℕ},
    A ∈ Ls → ∀ {m : ℕ} {c : ℝ},
    (∀ w : ZMod m, (countMod A m w : ℝ) ≤ c * (A.length : ℝ)) →
    ∀ z : ZMod m, (countMod (listSumProd Ls) m z : ℝ) ≤ c * ((listSumProd Ls).length : ℝ)
  | [], _, hA, _, _, _, _ => by simp at hA
  | B :: Ls, A, hA, m, c, hbound, z => by
      simp only [listSumProd]
      rw [List.mem_cons] at hA
      rcases hA with rfl | hmem
      · exact countMod_listAdd_le_of_left A (listSumProd Ls) m c hbound z
      · exact countMod_listAdd_le_of_right B (listSumProd Ls) m c
          (countMod_listSumProd_le hmem hbound) z

/-- If a list has no duplicates and all elements are `< m`, then every residue mod `m` occurs at most once. -/
lemma countMod_le_one_of_nodup_lt {xs : List ℕ} (hnodup : xs.Nodup)
    {m : ℕ} (hm : 0 < m) (hlt : ∀ x ∈ xs, x < m) (z : ZMod m) :
    countMod xs m z ≤ 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  have hsub : (xs.filter fun x : ℕ => (x : ZMod m) = z).Nodup := hnodup.filter _
  by_contra hgt
  push Not at hgt
  cases hf : xs.filter (fun x : ℕ => (x : ZMod m) = z) with
  | nil => simp [countMod, hf] at hgt
  | cons a tail =>
      cases tail with
      | nil => simp [countMod, hf] at hgt
      | cons b rest =>
          have ha_mem : a ∈ xs.filter (fun x : ℕ => (x : ZMod m) = z) := by simp [hf]
          have hb_mem : b ∈ xs.filter (fun x : ℕ => (x : ZMod m) = z) := by simp [hf]
          rw [List.mem_filter] at ha_mem hb_mem
          have hab : a ≠ b := by
            rw [hf, List.nodup_cons] at hsub
            intro heq
            exact hsub.1 (by simp [heq])
          have haz : (a : ZMod m) = z := of_decide_eq_true ha_mem.2
          have hbz : (b : ZMod m) = z := of_decide_eq_true hb_mem.2
          have hval : ((a : ZMod m).val) = ((b : ZMod m).val) := by rw [haz, hbz]
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (hlt a ha_mem.1), Nat.mod_eq_of_lt (hlt b hb_mem.1)] at hval
          exact hab hval

/-- Every residue modulo `m > 0` occurs exactly once in `List.range m`. -/
lemma countMod_range_self {m : ℕ} (hm : 0 < m) (z : ZMod m) :
    countMod (List.range m) m z = 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  have hle : countMod (List.range m) m z ≤ 1 :=
    countMod_le_one_of_nodup_lt List.nodup_range hm (fun x hx => List.mem_range.mp hx) z
  have hge : 1 ≤ countMod (List.range m) m z := by
    unfold countMod
    apply List.length_pos_iff_exists_mem.mpr
    refine ⟨z.val, List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt z), ?_⟩⟩
    simp
  omega

/-- Every residue modulo `m > 0` occurs exactly `q` times in `List.range (q * m)`. -/
lemma countMod_range_mul (q : ℕ) {m : ℕ} (hm : 0 < m) (z : ZMod m) :
    countMod (List.range (q * m)) m z = q := by
  induction q with
  | zero => simp [countMod]
  | succ q ih =>
      rw [Nat.succ_mul, List.range_add, countMod_append, ih, countMod_map_add]
      have hzero : ((q * m : ℕ) : ZMod m) = 0 := by
        simp [Nat.cast_mul]
      rw [hzero, sub_zero, countMod_range_self hm z]

/-- Base layer `A₀ = [1, 2, ..., 2 ^ M₀]`. -/
def baseLayer (M₀ : ℕ) : List ℕ :=
  (List.range (2 ^ M₀)).map (· + 1)

lemma length_baseLayer (M₀ : ℕ) : (baseLayer M₀).length = 2 ^ M₀ := by
  simp [baseLayer]

lemma mem_baseLayer_bounds {M₀ d : ℕ} (hd : d ∈ baseLayer M₀) :
    1 ≤ d ∧ d ≤ 2 ^ M₀ := by
  simp only [baseLayer, List.mem_map, List.mem_range] at hd
  obtain ⟨x, hx, rfl⟩ := hd
  omega

lemma countMod_baseLayer_of_le {M₀ L : ℕ} (hL : L ≤ M₀) (z : ZMod (2 ^ L)) :
    countMod (baseLayer M₀) (2 ^ L) z = 2 ^ (M₀ - L) := by
  unfold baseLayer
  have hmap : (List.range (2 ^ M₀)).map (· + 1) = (List.range (2 ^ M₀)).map (fun s => 1 + s) := by
    congr 1; ext s; omega
  rw [hmap, countMod_map_add]
  have hpow : 2 ^ M₀ = 2 ^ (M₀ - L) * 2 ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hL]
  rw [hpow, countMod_range_mul (2 ^ (M₀ - L)) (by positivity)]

lemma countMod_baseLayer_of_ge {M₀ L : ℕ} (hL : M₀ ≤ L) (z : ZMod (2 ^ L)) :
    countMod (baseLayer M₀) (2 ^ L) z ≤ 1 := by
  unfold baseLayer
  have hmap : (List.range (2 ^ M₀)).map (· + 1) = (List.range (2 ^ M₀)).map (fun s => 1 + s) := by
    congr 1; ext s; omega
  rw [hmap, countMod_map_add]
  refine countMod_le_one_of_nodup_lt List.nodup_range (by positivity) ?_ (z - ((1 : ℕ) : ZMod (2 ^ L)))
  intro x hx
  exact lt_of_lt_of_le (List.mem_range.mp hx) (Nat.pow_le_pow_right (by norm_num) hL)

/-- Product of distinct primes uniquely determines the prime subset. -/
lemma prod_primes_injOn (N : ℕ) :
    Set.InjOn (fun U : Finset ℕ => ∏ p ∈ U, p) {U | U ⊆ Nat.primesLE N} := by
  intro U₁ hU₁ U₂ hU₂ heq
  dsimp only at heq
  ext q
  have hchar : ∀ U : Finset ℕ, U ⊆ Nat.primesLE N →
      (q ∈ U ↔ q.Prime ∧ q ∣ ∏ p ∈ U, p) := by
    intro U hU
    constructor
    · intro hq
      exact ⟨Nat.prime_of_mem_primesLE (hU hq), Finset.dvd_prod_of_mem _ hq⟩
    · rintro ⟨hq, hdvd⟩
      obtain ⟨p, hpU, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
      have hp : p.Prime := Nat.prime_of_mem_primesLE (hU hpU)
      rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]
  rw [hchar U₁ hU₁, hchar U₂ hU₂, heq]

/-- Product of distinct primes dividing `N` divides `N`. -/
lemma prod_primes_dvd {U : Finset ℕ} {N : ℕ}
    (hprime : ∀ p ∈ U, p.Prime) (hdvd : ∀ p ∈ U, p ∣ N) :
    (∏ p ∈ U, p) ∣ N := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
      have ha_dvd : a ∣ N := hdvd a (Finset.mem_insert_self a s)
      have hs_dvd : (∏ p ∈ s, p) ∣ N :=
        ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
          (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_prime : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
        have hap : a ≠ p := fun h => ha (h ▸ hp)
        exact (Nat.coprime_primes ha_prime hp_prime).mpr hap
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Prime-product layer for scale `M` using `t = M / (Nat.log 2 (32 * k) + 1)` distinct primes `≤ 32 * k`. -/
noncomputable def primeLayer (k M : ℕ) : List ℕ :=
  let P := Nat.primesLE (32 * k)
  let b := Nat.log 2 (32 * k) + 1
  let t := M / b
  ((P.powersetCard t).image fun U => ∏ p ∈ U, p).toList

lemma nodup_primeLayer (k M : ℕ) : (primeLayer k M).Nodup :=
  Finset.nodup_toList _

lemma length_primeLayer (k M : ℕ) :
    (primeLayer k M).length = (Nat.primeCounting (32 * k)).choose (M / (Nat.log 2 (32 * k) + 1)) := by
  unfold primeLayer
  rw [Finset.length_toList, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Nat.primesLE_card_eq_primeCounting]
  · intro U₁ hU₁ U₂ hU₂ heq
    exact prod_primes_injOn (32 * k) (Finset.mem_powersetCard.mp hU₁).1
      (Finset.mem_powersetCard.mp hU₂).1 heq

lemma mem_primeLayer_dvd {k M d : ℕ} (hd : d ∈ primeLayer k M) :
    d ∣ (32 * k).factorial := by
  unfold primeLayer at hd
  rw [Finset.mem_toList, Finset.mem_image] at hd
  obtain ⟨U, hU, rfl⟩ := hd
  have hsub : U ⊆ Nat.primesLE (32 * k) := (Finset.mem_powersetCard.mp hU).1
  exact prod_primes_dvd (fun p hp => Nat.prime_of_mem_primesLE (hsub hp))
    (fun p hp => Nat.dvd_factorial (Nat.prime_of_mem_primesLE (hsub hp)).pos
      (Nat.le_of_mem_primesLE (hsub hp)))

lemma mem_primeLayer_lt {k M d : ℕ} (ht : 1 ≤ M / (Nat.log 2 (32 * k) + 1))
    (hd : d ∈ primeLayer k M) : d < 2 ^ M := by
  unfold primeLayer at hd
  rw [Finset.mem_toList, Finset.mem_image] at hd
  obtain ⟨U, hU, rfl⟩ := hd
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
  set b := Nat.log 2 (32 * k) + 1
  set t := M / b
  have hlt_b : 32 * k < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) (32 * k)
  have hprod_le : (∏ p ∈ U, p) ≤ (32 * k) ^ t := by
    calc ∏ p ∈ U, p ≤ ∏ _p ∈ U, (32 * k) :=
          Finset.prod_le_prod' fun p hp => Nat.le_of_mem_primesLE (hsub hp)
      _ = (32 * k) ^ U.card := by simp
      _ = (32 * k) ^ t := by rw [hcard]
  have hpow_lt : (32 * k) ^ t < (2 ^ b) ^ t := Nat.pow_lt_pow_left hlt_b (by omega)
  have hpow_le : (2 ^ b) ^ t ≤ 2 ^ M := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le M b)
  exact lt_of_le_of_lt hprod_le (lt_of_lt_of_le hpow_lt hpow_le)

lemma countMod_primeLayer_le_one {k M L : ℕ}
    (ht : 1 ≤ M / (Nat.log 2 (32 * k) + 1)) (hML : M ≤ L) (z : ZMod (2 ^ L)) :
    countMod (primeLayer k M) (2 ^ L) z ≤ 1 := by
  refine countMod_le_one_of_nodup_lt (nodup_primeLayer k M) (by positivity) ?_ z
  intro x hx
  exact lt_of_lt_of_le (mem_primeLayer_lt ht hx) (Nat.pow_le_pow_right (by norm_num) hML)

/-- Elementary binomial lower bound: `n ^ t ≤ n.choose t * t ^ t` for `t ≤ n`. -/
lemma pow_le_choose_mul_pow {n t : ℕ} (ht : t ≤ n) :
    n ^ t ≤ n.choose t * t ^ t := by
  have hprod : ∏ i ∈ Finset.range t, (n * (t - i)) ≤ ∏ i ∈ Finset.range t, ((n - i) * t) := by
    apply Finset.prod_le_prod'
    intro i hi
    have hi' : i < t := Finset.mem_range.mp hi
    have h1 : n * (t - i) + n * i = n * t := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hi')]
    have h2 : (n - i) * t + i * t = n * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_trans (le_of_lt hi') ht)]
    have h3 : i * t ≤ n * i := by
      calc i * t ≤ i * n := Nat.mul_le_mul_left i ht
        _ = n * i := Nat.mul_comm i n
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range] at hprod
  have hfact : ∏ i ∈ Finset.range t, (t - i) = t.factorial := by
    clear hprod ht n
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
        congr 1
        simpa [Nat.succ_sub_succ] using ih
  have hdesc : ∏ i ∈ Finset.range t, (n - i) = n.descFactorial t := by
    rw [Nat.descFactorial_eq_prod_range]
  rw [hfact, hdesc, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hpos : 0 < t.factorial := Nat.factorial_pos t
  have hmul : n ^ t * t.factorial ≤ (n.choose t * t ^ t) * t.factorial := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hprod
  exact Nat.le_of_mul_le_mul_right hmul hpos

lemma pow_le_choose_of_mul_le {n t c : ℕ} (ht : 0 < t) (h : c * t ≤ n) :
    c ^ t ≤ n.choose t := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_pow ht.ne']
    exact Nat.zero_le _
  · have ht_le : t ≤ n :=
      le_trans (Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero hc)) h
    have h1 : (c * t) ^ t ≤ n ^ t := Nat.pow_le_pow_left h t
    have h2 : n ^ t ≤ n.choose t * t ^ t := pow_le_choose_mul_pow ht_le
    rw [Nat.mul_pow] at h1
    exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (Nat.pow_pos ht)

/-- Sum of `2 ^ M` over a duplicate-free list of exponents `< k` is at most `2 ^ k`. -/
lemma sum_pow_two_le_of_nodup {ms : List ℕ} {k : ℕ}
    (hnodup : ms.Nodup) (hlt : ∀ m ∈ ms, m < k) :
    (ms.map (fun m => 2 ^ m)).sum ≤ 2 ^ k := by
  have h1 : (ms.map (fun m => 2 ^ m)).sum = ∑ m ∈ ms.toFinset, 2 ^ m := by
    rw [List.sum_toFinset _ hnodup]
  have hsub : ms.toFinset ⊆ Finset.range k := by
    intro m hm
    exact Finset.mem_range.mpr (hlt m (List.mem_toFinset.mp hm))
  have h2 : ∑ m ∈ ms.toFinset, 2 ^ m ≤ ∑ m ∈ Finset.range k, 2 ^ m :=
    Finset.sum_le_sum_of_subset hsub
  have h3 : ∑ m ∈ Finset.range k, 2 ^ m < 2 ^ k := by
    clear h1 h2 hsub hnodup hlt ms
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
  omega

/-- Elementary numeric bounds from `Real.exp_one_lt_d9`. -/
lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have hlog : (1 : ℝ) < Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

lemma log_thirtyone_ge : (33 / 10 : ℝ) ≤ Real.log 31 := by
  have hexp1 : Real.exp 1 < (272 / 100 : ℝ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp33 : Real.exp 33 < (31 : ℝ) ^ (10 : ℕ) := by
    have h1 : Real.exp 33 = (Real.exp 1) ^ (33 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have h2 : (Real.exp 1) ^ (33 : ℕ) < (272 / 100 : ℝ) ^ (33 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    have h3 : (272 / 100 : ℝ) ^ (33 : ℕ) < (31 : ℝ) ^ (10 : ℕ) := by norm_num
    exact h2.trans h3
  have hlog : (33 : ℝ) < Real.log ((31 : ℝ) ^ (10 : ℕ)) := by
    rw [← Real.log_exp 33]
    exact Real.log_lt_log (Real.exp_pos 33) hexp33
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

lemma three_halves_le_log_of_ge {k : ℕ} (hk : 8 ≤ k) :
    (3 / 2 : ℝ) ≤ Real.log (k : ℝ) := by
  have hexp1 : Real.exp 1 < (272 / 100 : ℝ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp3 : Real.exp 3 < (k : ℝ) ^ (2 : ℕ) := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have h2 : (Real.exp 1) ^ (3 : ℕ) < (272 / 100 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    have h3 : (272 / 100 : ℝ) ^ (3 : ℕ) < (8 : ℝ) ^ (2 : ℕ) := by norm_num
    have h4 : (8 : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) ^ (2 : ℕ) := by
      have hk' : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    linarith
  have hlog : (3 : ℝ) < Real.log ((k : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) hexp3
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

lemma linear_le_pow_two {k : ℕ} (hk : 10 ≤ k) : 32 * k + 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      rw [pow_succ]
      omega

lemma quad_lt_pow_two {n : ℕ} (hn : 10 ≤ n) : (n + 5) * n + 1 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      rw [pow_succ]
      nlinarith

lemma log2_mul_32 {k : ℕ} (hk : 0 < k) : Nat.log 2 (32 * k) = Nat.log 2 k + 5 := by
  have h1 : 2 ^ (Nat.log 2 k + 5) ≤ 32 * k := by
    rw [pow_add]
    have hle := Nat.pow_log_le_self 2 hk.ne'
    have h32 : 2 ^ 5 = 32 := by norm_num
    rw [h32]
    linarith
  have h2 : 32 * k < 2 ^ (Nat.log 2 k + 5 + 1) := by
    rw [show Nat.log 2 k + 5 + 1 = (Nat.log 2 k + 1) + 5 by omega, pow_add]
    have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    have h32 : 2 ^ 5 = 32 := by norm_num
    rw [h32]
    linarith
  have hle : Nat.log 2 k + 5 ≤ Nat.log 2 (32 * k) :=
    Nat.le_log_of_pow_le (by norm_num) h1
  have hlt : Nat.log 2 (32 * k) < Nat.log 2 k + 5 + 1 :=
    Nat.log_lt_of_lt_pow (by omega) h2
  omega

lemma ten_le_two_pow_400 : 10 ≤ 2 ^ 400 :=
  le_trans (by decide : 10 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide : 4 ≤ 400))

lemma log_64_mul_le {k : ℕ} (hk : 2 ^ 400 ≤ k) :
    Real.log (64 * (k : ℝ)) ≤ (108 / 100 : ℝ) * Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := lt_of_lt_of_le (by positivity) hk
    exact_mod_cast this
  have hnat : 64 ^ 100 ≤ k ^ 8 := by
    have h1 : 64 ^ 100 = 2 ^ 600 := by
      rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul]
    have h2 : 2 ^ 600 ≤ (2 ^ 400) ^ 8 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    exact le_trans (by rw [h1]; exact h2) (Nat.pow_le_pow_left hk 8)
  have hpow : (64 * (k : ℝ)) ^ (100 : ℕ) ≤ (k : ℝ) ^ (108 : ℕ) := by
    rw [mul_pow, show (108 : ℕ) = 8 + 100 by norm_num, pow_add]
    have hnatR : (64 : ℝ) ^ (100 : ℕ) ≤ (k : ℝ) ^ (8 : ℕ) := by exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_right hnatR (by positivity)
  have hlog : Real.log ((64 * (k : ℝ)) ^ (100 : ℕ)) ≤ Real.log ((k : ℝ) ^ (108 : ℕ)) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- Prime counting lower bound `31 * t ≤ Nat.primeCounting (32 * k)` for `t * b ≤ k`. -/
lemma thirtyone_mul_t_le_pi {k t : ℕ} (hk : 10 ≤ k)
    (htb : t * (Nat.log 2 (32 * k) + 1) ≤ k) :
    31 * t ≤ Nat.primeCounting (32 * k) := by
  set b := Nat.log 2 (32 * k) + 1
  have hk_pos : 0 < k := by omega
  have h32k_gt1 : (1 : ℝ) < (32 * k : ℝ) := by
    have : 1 < 32 * k := by omega
    exact_mod_cast this
  have hlog32k_pos : 0 < Real.log (32 * k : ℝ) := Real.log_pos h32k_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi := Chebyshev.pi_ge (32 * k)
  have hpi' : ((32 * k : ℝ) * Real.log 2 - Real.log ((32 * k : ℝ) + 1)) ≤
      (Nat.primeCounting (32 * k) : ℝ) * Real.log (32 * k : ℝ) := by
    have h1 := (div_le_iff₀ hlog32k_pos).mp (by simpa [Nat.cast_mul, Nat.cast_add] using hpi)
    exact h1
  have hlin : ((32 * k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast linear_le_pow_two hk
  have hlog_lin : Real.log ((32 * k : ℝ) + 1) ≤ (k : ℝ) * Real.log 2 := by
    have h1 : Real.log ((32 * k + 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ k) :=
      Real.log_le_log (by positivity) hlin
    rw [Real.log_pow] at h1
    simpa [Nat.cast_add, Nat.cast_mul] using h1
  have h31k : (31 * k : ℝ) * Real.log 2 ≤
      (Nat.primeCounting (32 * k) : ℝ) * Real.log (32 * k : ℝ) := by
    linarith
  have hlt_b : (32 * k : ℝ) < (2 : ℝ) ^ b := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (32 * k)
  have hlog_b : Real.log (32 * k : ℝ) ≤ (b : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by positivity) hlt_b.le
    rw [Real.log_pow] at h1
    exact h1
  have htbR : (t : ℝ) * (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast htb
  have hstep : (31 * t : ℝ) * Real.log (32 * k : ℝ) ≤
      (Nat.primeCounting (32 * k) : ℝ) * Real.log (32 * k : ℝ) := by
    calc (31 * t : ℝ) * Real.log (32 * k : ℝ)
        ≤ (31 * t : ℝ) * ((b : ℝ) * Real.log 2) := by
          exact mul_le_mul_of_nonneg_left hlog_b (by positivity)
      _ = 31 * ((t : ℝ) * (b : ℝ)) * Real.log 2 := by ring
      _ ≤ 31 * (k : ℝ) * Real.log 2 := by
          have : 31 * ((t : ℝ) * (b : ℝ)) ≤ 31 * (k : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right this hlog2_pos.le
      _ = (31 * k : ℝ) * Real.log 2 := by ring
      _ ≤ (Nat.primeCounting (32 * k) : ℝ) * Real.log (32 * k : ℝ) := h31k
  have hR : (31 * t : ℝ) ≤ (Nat.primeCounting (32 * k) : ℝ) :=
    le_of_mul_le_mul_right hstep hlog32k_pos
  exact_mod_cast hR

/-- Key cardinality bound for `primeLayer k M`: `2 ^ (3 * M / log k) ≤ (primeLayer k M).length`. -/
lemma primeLayer_card_ge {k M : ℕ} (hk : 2 ^ 400 ≤ k)
    (hM_lo : 100 * (Nat.log 2 (32 * k) + 1) ≤ M) (hM_hi : M ≤ k) :
    (2 : ℝ) ^ (3 * (M : ℝ) / Real.log (k : ℝ)) ≤ ((primeLayer k M).length : ℝ) := by
  set b := Nat.log 2 (32 * k) + 1
  set t := M / b
  have hb_pos : 0 < b := Nat.succ_pos _
  have ht_pos : 0 < t := Nat.div_pos (by omega) hb_pos
  have htb_le_M : t * b ≤ M := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le M b
  have hk10 : 10 ≤ k := le_trans ten_le_two_pow_400 hk
  have h31t : 31 * t ≤ Nat.primeCounting (32 * k) :=
    thirtyone_mul_t_le_pi hk10 (le_trans htb_le_M hM_hi)
  have hchoose : 31 ^ t ≤ (Nat.primeCounting (32 * k)).choose t :=
    pow_le_choose_of_mul_le ht_pos h31t
  rw [length_primeLayer]
  have hchooseR : (31 : ℝ) ^ t ≤ ((Nat.primeCounting (32 * k)).choose t : ℝ) := by
    exact_mod_cast hchoose
  refine le_trans ?_ hchooseR
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by
    have : 1 < k := lt_of_lt_of_le (by norm_num) hk10
    exact_mod_cast this
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h31eq : (31 : ℝ) ^ t = Real.exp ((t : ℝ) * Real.log 31) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 31), mul_comm]
  rw [h31eq]
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc, div_le_iff₀ hlogk_pos]
  have hmod : M % b < b := Nat.mod_lt M hb_pos
  have hdivmod : b * t + M % b = M := Nat.div_add_mod M b
  have h99M : 99 * M ≤ 100 * (t * b) := by
    have : 100 * (M % b) ≤ 100 * b := Nat.mul_le_mul_left 100 hmod.le
    nlinarith
  have h99MR : (99 : ℝ) * (M : ℝ) ≤ 100 * ((t : ℝ) * (b : ℝ)) := by exact_mod_cast h99M
  have h2b_le : 2 ^ b ≤ 64 * k := by
    have hpow : 2 ^ Nat.log 2 (32 * k) ≤ 32 * k := Nat.pow_log_le_self 2 (by omega)
    change 2 ^ (Nat.log 2 (32 * k) + 1) ≤ 64 * k
    rw [pow_succ]
    omega
  have hb_log2 : (b : ℝ) * Real.log 2 ≤ Real.log (64 * (k : ℝ)) := by
    have h2bR : (2 : ℝ) ^ b ≤ 64 * (k : ℝ) := by exact_mod_cast h2b_le
    have h1 := Real.log_le_log (by positivity) h2bR
    rw [Real.log_pow] at h1
    exact h1
  have h64 := log_64_mul_le hk
  have hb_logk : (b : ℝ) * Real.log 2 ≤ (108 / 100 : ℝ) * Real.log (k : ℝ) :=
    hb_log2.trans h64
  have hM_logk : (99 : ℝ) * (M : ℝ) * Real.log 2 ≤ 108 * (t : ℝ) * Real.log (k : ℝ) := by
    calc (99 : ℝ) * (M : ℝ) * Real.log 2
        ≤ 100 * ((t : ℝ) * (b : ℝ)) * Real.log 2 := by
          exact mul_le_mul_of_nonneg_right h99MR hlog2_pos.le
      _ = 100 * (t : ℝ) * ((b : ℝ) * Real.log 2) := by ring
      _ ≤ 100 * (t : ℝ) * ((108 / 100 : ℝ) * Real.log (k : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hb_logk (by positivity)
      _ = 108 * (t : ℝ) * Real.log (k : ℝ) := by ring
  have hlog31 := log_thirtyone_ge
  have hprod : (33 / 10 : ℝ) * ((t : ℝ) * Real.log (k : ℝ)) ≤
      (t : ℝ) * Real.log 31 * Real.log (k : ℝ) := by
    have hpos : 0 ≤ (t : ℝ) * Real.log (k : ℝ) := by positivity
    nlinarith
  nlinarith

lemma forall₂_mem_dvd {T : List ℕ} {Ls : List (List ℕ)} {N : ℕ}
    (hF : List.Forall₂ (· ∈ ·) T Ls)
    (hdvd : ∀ A ∈ Ls, ∀ d ∈ A, d ∣ N) :
    ∀ d ∈ T, d ∣ N := by
  induction hF with
  | nil => intro d hd; simp at hd
  | cons ha hrest ih =>
      intro d hd
      rw [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hdvd _ (by simp) _ ha
      · exact ih (fun A hA => hdvd A (by simp [hA])) d hd

lemma forall₂_mem_map_le {Ms : List ℕ} {f : ℕ → List ℕ} :
    ∀ {T : List ℕ},
    List.Forall₂ (· ∈ ·) T (Ms.map f) →
    (∀ M ∈ Ms, ∀ d ∈ f M, d ≤ 2 ^ M) →
    T.sum ≤ (Ms.map fun M => 2 ^ M).sum := by
  induction Ms with
  | nil =>
      intro T hF _
      cases hF
      simp
  | cons M Ms ih =>
      intro T hF hbound
      cases hF with
      | cons ha hrest =>
          simp only [List.sum_cons, List.map_cons]
          have h1 : _ ≤ 2 ^ M := hbound M (by simp) _ ha
          have h2 := ih hrest (fun M' hM' => hbound M' (by simp [hM']))
          omega

/-- Full construction for a given `k ≥ 2 ^ 400`. -/
lemma exists_witness_of_ge {k : ℕ} (hk : 2 ^ 400 ≤ k) :
    ∃ xs : List ℕ,
      0 < xs.length ∧
      (∀ x ∈ xs, x ≤ 2 ^ k ∧ ∃ S : List ℕ,
        (∀ d ∈ S, d ∣ (32 * k).factorial) ∧
        S.length ≤ Nat.log 2 k + 1 ∧ S.sum = x) ∧
      (∀ L : ℕ, 1 ≤ L → L ≤ k → ∀ z : ZMod (2 ^ L),
        (((xs.filter fun x => (x : ZMod (2 ^ L)) = z).length : ℝ) / (xs.length : ℝ)) ≤
          (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ))) := by
  have hk10 : 10 ≤ k := le_trans ten_le_two_pow_400 hk
  have hk8 : 8 ≤ k := by omega
  have hk_pos : 0 < k := by omega
  set n := Nat.log 2 k
  have hn400 : 400 ≤ n := Nat.le_log_of_pow_le (by decide) hk
  set M₀ := Nat.log 2 (32 * k)
  have hM₀_eq : M₀ = n + 5 := log2_mul_32 hk_pos
  set b := M₀ + 1
  set M₁ := (M₀ * n) / 3
  have h100b_le_M₁ : 100 * b ≤ M₁ := by
    have hmul : 3 * (100 * b) ≤ M₀ * n := by
      have : b = n + 6 := by omega
      nlinarith
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have hM₀_lt_M₁ : M₀ < M₁ := by omega
  have h4_le_M₁ : 4 ≤ M₁ := by omega
  have h2M₁_lt : 2 * M₁ < k - 1 := by
    have hq := quad_lt_pow_two (le_trans (by norm_num) hn400)
    have h2n_le : 2 ^ n ≤ k := Nat.pow_log_le_self 2 hk_pos.ne'
    have hM₁_le : 2 * M₁ ≤ M₀ * n := by
      have : 3 * M₁ ≤ M₀ * n := Nat.mul_div_le (M₀ * n) 3
      omega
    rw [hM₀_eq] at hM₁_le
    omega
  set q := (k - 2) / M₁
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  set r := Nat.log 2 q
  let midScales : List ℕ := (List.range (r + 1)).map fun j => 2 ^ j * M₁
  let highScales : List ℕ := midScales ++ [k - 1]
  let allScales : List ℕ := M₀ :: highScales
  let layers : List (List ℕ) := baseLayer M₀ :: highScales.map (primeLayer k)
  let xs : List ℕ := listSumProd layers
  have hlayers_len : layers.length ≤ n + 1 := by
    have hlen : layers.length = r + 3 := by
      simp [layers, highScales, midScales]
    rw [hlen]
    have h2r_le_q : 2 ^ r ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hqM₁ : q * M₁ ≤ k - 2 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (k - 2) M₁
    have h2r2 : 2 ^ (r + 2) ≤ k := by
      calc 2 ^ (r + 2) = 2 ^ r * 4 := by rw [pow_add]; norm_num
        _ ≤ 2 ^ r * M₁ := Nat.mul_le_mul_left _ h4_le_M₁
        _ ≤ q * M₁ := Nat.mul_le_mul_right _ h2r_le_q
        _ ≤ k := by omega
    have hr2_le : r + 2 ≤ n := Nat.le_log_of_pow_le (by norm_num) h2r2
    omega
  have hmid_lt : ∀ M ∈ midScales, M₁ ≤ M ∧ M < k - 1 := by
    intro M hM
    simp only [midScales, List.mem_map, List.mem_range] at hM
    obtain ⟨j, hj, rfl⟩ := hM
    have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have hlo : M₁ ≤ 2 ^ j * M₁ := Nat.le_mul_of_pos_left M₁ h2j_pos
    have h2j_le : 2 ^ j ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2r_le_q : 2 ^ r ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hqM₁ : q * M₁ ≤ k - 2 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (k - 2) M₁
    have hhi : 2 ^ j * M₁ ≤ k - 2 := le_trans (Nat.mul_le_mul_right M₁ (le_trans h2j_le h2r_le_q)) hqM₁
    exact ⟨hlo, by omega⟩
  have hhigh_bounds : ∀ M ∈ highScales, M₁ ≤ M ∧ M ≤ k - 1 := by
    intro M hM
    simp only [highScales, List.mem_append, List.mem_singleton] at hM
    rcases hM with hM | rfl
    · have := hmid_lt M hM
      exact ⟨this.1, le_of_lt this.2⟩
    · exact ⟨by omega, le_rfl⟩
  have hmid_nodup : midScales.Nodup := by
    apply List.Nodup.map _ List.nodup_range
    intro i j hij
    have hpow : 2 ^ i = 2 ^ j := Nat.eq_of_mul_eq_mul_right (by omega : 0 < M₁) hij
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow
  have hall_nodup : allScales.Nodup := by
    change (M₀ :: (midScales ++ [k - 1])).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have := hhigh_bounds M₀ hmem
      omega
    · rw [List.nodup_append]
      refine ⟨hmid_nodup, List.nodup_singleton _, ?_⟩
      intro a ha c hc
      rw [List.mem_singleton.mp hc]
      exact (hmid_lt a ha).2.ne
  have hall_lt : ∀ M ∈ allScales, M < k := by
    intro M hM
    simp only [allScales, List.mem_cons] at hM
    rcases hM with rfl | hM
    · omega
    · have := hhigh_bounds M hM
      omega
  have hlayers_nonempty : ∀ A ∈ layers, 0 < A.length := by
    intro A hA
    simp only [layers, List.mem_cons, List.mem_map] at hA
    rcases hA with rfl | ⟨M, hM, rfl⟩
    · rw [length_baseLayer]; positivity
    · have hMb := hhigh_bounds M hM
      have htb : (M / b) * b ≤ k := by
        calc (M / b) * b = b * (M / b) := Nat.mul_comm _ _
          _ ≤ M := Nat.mul_div_le M b
          _ ≤ k := by omega
      have h31t : 31 * (M / b) ≤ Nat.primeCounting (32 * k) :=
        thirtyone_mul_t_le_pi hk10 htb
      rw [length_primeLayer]
      exact Nat.choose_pos (show M / b ≤ Nat.primeCounting (32 * k) by omega)
  have hxs_pos : 0 < xs.length := length_listSumProd_pos layers hlayers_nonempty
  refine ⟨xs, hxs_pos, ?_, ?_⟩
  · -- Representation and upper bound for every x ∈ xs
    intro x hx
    obtain ⟨S, hSlen, hSfor, hSsum⟩ := mem_listSumProd hx
    have hS_dvd : ∀ d ∈ S, d ∣ (32 * k).factorial := by
      refine forall₂_mem_dvd hSfor ?_
      intro A hA d hd
      simp only [layers, List.mem_cons, List.mem_map] at hA
      rcases hA with rfl | ⟨M, _, rfl⟩
      · have hb0 := mem_baseLayer_bounds hd
        have h2M₀ : 2 ^ M₀ ≤ 32 * k := Nat.pow_log_le_self 2 (by omega)
        exact Nat.dvd_factorial (by omega) (le_trans hb0.2 h2M₀)
      · exact mem_primeLayer_dvd hd
    have hS_sum_le : S.sum ≤ 2 ^ k := by
      dsimp only [layers] at hSfor
      cases hSfor with
      | cons h0 htail =>
          have h0_le := (mem_baseLayer_bounds h0).2
          have htail_le := forall₂_mem_map_le htail (fun M hM d hd => by
            have hMb := hhigh_bounds M hM
            have ht_pos : 1 ≤ M / b := Nat.div_pos (by omega) (Nat.succ_pos _)
            exact le_of_lt (mem_primeLayer_lt ht_pos hd))
          have hsum_all : (allScales.map fun M => 2 ^ M).sum ≤ 2 ^ k :=
            sum_pow_two_le_of_nodup hall_nodup hall_lt
          simp only [allScales, List.map_cons, List.sum_cons] at hsum_all
          simp only [List.sum_cons]
          omega
    exact ⟨hSsum ▸ hS_sum_le, S, hS_dvd, hSlen.le.trans hlayers_len, hSsum⟩
  · -- Nonconcentration for every 1 ≤ L ≤ k and z : ZMod (2 ^ L)
    intro L hL1 hLk z
    have hxs_posR : (0 : ℝ) < (xs.length : ℝ) := by exact_mod_cast hxs_pos
    rw [filter_cast_eq_countMod]
    rw [div_le_iff₀ hxs_posR]
    have hlogk_pos : 0 < Real.log (k : ℝ) := by
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      exact Real.log_pos hk1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hL_M₀ : L ≤ M₀
    · -- Case 1: 1 ≤ L ≤ M₀, use baseLayer M₀
      refine countMod_listSumProd_le (A := baseLayer M₀) (by simp [layers]) ?_ z
      intro w
      rw [countMod_baseLayer_of_le hL_M₀ w, length_baseLayer]
      have hcast : ((2 ^ (M₀ - L) : ℕ) : ℝ) = (2 : ℝ) ^ (-(L : ℝ)) * ((2 ^ M₀ : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        rw [← Real.rpow_natCast (2 : ℝ) (M₀ - L), ← Real.rpow_natCast (2 : ℝ) M₀,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        have hsub : ((M₀ - L : ℕ) : ℝ) = (M₀ : ℝ) - (L : ℝ) := Nat.cast_sub hL_M₀
        linarith
      rw [hcast]
      have hexp : -(L : ℝ) ≤ -(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ) := by
        have h32 := three_halves_le_log_of_ge hk8
        have h1 : (3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ) ≤ (L : ℝ) := by
          rw [div_le_iff₀ hlogk_pos]
          have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
          nlinarith
        rw [neg_mul, neg_div]
        linarith
      have hpow : (2 : ℝ) ^ (-(L : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    · by_cases hL_M₁ : L ≤ M₁
      · -- Case 2: M₀ < L ≤ M₁, still use baseLayer M₀
        refine countMod_listSumProd_le (A := baseLayer M₀) (by simp [layers]) ?_ z
        intro w
        have hle1 : (countMod (baseLayer M₀) (2 ^ L) w : ℝ) ≤ 1 := by
          exact_mod_cast countMod_baseLayer_of_ge (by omega : M₀ ≤ L) w
        refine le_trans hle1 ?_
        rw [length_baseLayer, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) M₀]
        have h32 : (3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ) ≤ (M₀ : ℝ) := by
          rw [div_le_iff₀ hlogk_pos]
          have h3M₁ : 3 * M₁ ≤ M₀ * n := Nat.mul_div_le (M₀ * n) 3
          have h3L : 3 * L ≤ M₀ * n := by omega
          have h3LR : (3 : ℝ) * (L : ℝ) ≤ (M₀ : ℝ) * (n : ℝ) := by exact_mod_cast h3L
          have h2n : (2 : ℝ) ^ n ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hk_pos.ne'
          have hnlog2 : (n : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
            have h1 := Real.log_le_log (by positivity) h2n
            rwa [Real.log_pow] at h1
          have hhalf := half_le_log_two
          have hM₀_nn : (0 : ℝ) ≤ (M₀ : ℝ) := by positivity
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
          nlinarith
        have hneg : -(M₀ : ℝ) ≤ -(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ) := by
          rw [neg_mul, neg_div]
          linarith
        calc (1 : ℝ) = (2 : ℝ) ^ (-(M₀ : ℝ)) * (2 : ℝ) ^ (M₀ : ℝ) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              simp
          _ ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ)) * (2 : ℝ) ^ (M₀ : ℝ) := by
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg) (by positivity)
      · -- Case 3: M₁ < L ≤ k, pick M ∈ highScales with M ≤ L ≤ 2 * M
        have hexM : ∃ M ∈ highScales, M ≤ L ∧ L ≤ 2 * M := by
          by_cases hLk1 : k - 1 ≤ L
          · exact ⟨k - 1, by simp [highScales], hLk1, by omega⟩
          · set j := Nat.log 2 (L / M₁)
            have hLM₁_ge1 : 1 ≤ L / M₁ := Nat.div_pos (by omega) (by omega)
            have hLM₁_le_q : L / M₁ ≤ q := Nat.div_le_div_right (by omega : L ≤ k - 2)
            have hj_le_r : j ≤ r := Nat.log_mono_right hLM₁_le_q
            refine ⟨2 ^ j * M₁, ?_, ?_, ?_⟩
            · simp only [highScales, midScales, List.mem_append, List.mem_map, List.mem_range]
              left
              exact ⟨j, by omega, rfl⟩
            · have h2j_le : 2 ^ j ≤ L / M₁ := Nat.pow_log_le_self 2 (by omega)
              calc 2 ^ j * M₁ ≤ (L / M₁) * M₁ := Nat.mul_le_mul_right M₁ h2j_le
                _ = M₁ * (L / M₁) := Nat.mul_comm _ _
                _ ≤ L := Nat.mul_div_le L M₁
            · have hlt : L / M₁ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (L / M₁)
              have hdivmod : M₁ * (L / M₁) + L % M₁ = L := Nat.div_add_mod L M₁
              have hmod : L % M₁ < M₁ := Nat.mod_lt L (by omega)
              have h1 : L < (L / M₁ + 1) * M₁ := by nlinarith
              have h2 : (L / M₁ + 1) * M₁ ≤ 2 ^ (j + 1) * M₁ :=
                Nat.mul_le_mul_right M₁ (by omega)
              have h3 : 2 ^ (j + 1) * M₁ = 2 * (2 ^ j * M₁) := by
                rw [pow_succ]; ring
              omega
        obtain ⟨M, hM_mem, hML, hL2M⟩ := hexM
        have hMb := hhigh_bounds M hM_mem
        have hM_layer_mem : primeLayer k M ∈ layers := by
          simp only [layers, List.mem_cons, List.mem_map]
          right
          exact ⟨M, hM_mem, rfl⟩
        refine countMod_listSumProd_le (A := primeLayer k M) hM_layer_mem ?_ z
        intro w
        have ht_pos : 1 ≤ M / b := Nat.div_pos (by omega) (Nat.succ_pos _)
        have hle1 : (countMod (primeLayer k M) (2 ^ L) w : ℝ) ≤ 1 := by
          exact_mod_cast countMod_primeLayer_le_one ht_pos hML w
        refine le_trans hle1 ?_
        have hcard : (2 : ℝ) ^ (3 * (M : ℝ) / Real.log (k : ℝ)) ≤ ((primeLayer k M).length : ℝ) :=
          primeLayer_card_ge hk (by omega) (by omega)
        have hexp_le : (3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ) ≤ 3 * (M : ℝ) / Real.log (k : ℝ) := by
          have hL2MR : (L : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hL2M
          exact div_le_div_of_nonneg_right (by linarith) hlogk_pos.le
        have hpow_le : (2 : ℝ) ^ ((3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ)) ≤
            ((primeLayer k M).length : ℝ) :=
          le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) hcard
        calc (1 : ℝ) = (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ)) *
              (2 : ℝ) ^ ((3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              have hzero : -(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ) +
                  (3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ) = 0 := by ring
              rw [hzero, Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ) * (L : ℝ) / Real.log (k : ℝ)) *
              ((primeLayer k M).length : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)

end Erdos18H1Helper

theorem OMA.solution : OMA.R_Erdos18_erdos_18a_R1_H1_R1.H1 := by
  exact Filter.eventually_atTop.mpr ⟨2 ^ 400, fun k hk => Erdos18H1Helper.exists_witness_of_ge hk⟩
