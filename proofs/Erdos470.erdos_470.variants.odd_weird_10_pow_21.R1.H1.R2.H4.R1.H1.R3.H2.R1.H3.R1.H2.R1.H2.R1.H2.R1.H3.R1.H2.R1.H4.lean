import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4:
-- hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction PR #232020 by @AndrewRegnier on canonical main a158fdfcf8ef144ef4f1023e978ccc86233e8d9a,
-- blob 04060cb696eda612a36b3b9d9c4b40a52050ca35;
-- reuses the audited pure-ℕ sigmaPE, merged interval-list coverage, and symmetric multiplicative
-- prime-power lifting framework from @bdolan02's checked Erdős #470 siblings.

/-!
# Box Closure for `[(3, 4, true), (5, 1, true), (13, 1, true), (61, 1, false), (127, 1, true)]` + 5 Primes ≥ 195 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4`:
`closes [(3, 4, true), (5, 1, true), (13, 1, true), (61, 1, false), (127, 1, true)] 195 5 (10 ^ 21)`.

## Proof structure (all free exponents forced to 1 / fixed 79-divisor base / 5-step symmetric lift)
1. **Exact all-exponent-one reduction & global bounds:**
   First admissible tail primes satisfy `197 ≤ p₁`, `199 ≤ p₂`, `211 ≤ p₃`, `223 ≤ p₄`, `227 ≤ p₅`,
   with fixed prefix `B = 3⁴ · 5 · 13 · 61 · 127 = 40,787,955` (`σ(B) = 80,661,504`). Since
   `B · 197 · 199 · 211 · 223 · 227 · 61 = 1,041,823,728,358,529,909,715 ≥ 10²¹`, every free
   exponent is forced to `1`: `e₆₁ = a₁ = a₂ = a₃ = a₄ = a₅ = 1`. From `n < 10²¹`, `p₅ < 13,292`.
   Moreover `σ(n)/n ≤ (80,661,504 / 40,787,955) · (198/197)(200/199)(212/211)(224/223)(228/227) < 81/40`,
   giving `40 · Δ < n`, while `12 ∣ 80,661,504 ∣ σ(n)`, `3 ∣ n`, and `Odd n` give `Δ % 12 = 6`.
2. **Certified 79-divisor base `baseDivs` (`B.properDivisors`, `S₀ = 39,873,549`):**
   Exact merged interval-list verification (`base_ok`, max `7` intermediate intervals) certifies
   that the `79` proper divisors of `B = 40,787,955` cover `[12, 39,873,537]` and `{6}`.
3. **Uniform closure of all `Δ`:**
   - If `Δ < 12`, then `Δ % 12 = 6` forces `Δ = 6`, which is covered directly inside `baseDivs`.
   - If `12 ≤ Δ`, since `2 · 12 + pᵢ · 12 ≤ 24 + 13,292 · 12 = 159,528 ≤ 39,873,550 = S₀ + 1`,
     five sequential symmetric lifts (`cover_mul_prime_pow_sym` at `a = 1`) over `p₁, p₂, p₃, p₄, p₅`
     yield `A₅ ⊆ n.properDivisors` covering `[12, S₅ - 12]` with `n ≤ 2 · S₅` (as `B ≤ 2 · S₀`).
     Combined with `40 · Δ < n`, this gives `Δ ≤ S₅ - 12`, contradicting `n.Weird` by complement
     pseudoperfectness.
-/

namespace Erdos470Cutoff195H4

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

/- ### Part 2: Exact minimum tail primes, exponent collapse, and `40 * Δ < n` -/

private lemma prime_ge_197 {p : ℕ} (hp : p.Prime) (h : 195 ≤ p) : 197 ≤ p := by
  by_contra hlt
  have hle : p ≤ 196 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_211 {p : ℕ} (hp : p.Prime) (h : 201 ≤ p) : 211 ≤ p := by
  by_contra hlt
  have hle : p ≤ 210 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_223 {p : ℕ} (hp : p.Prime) (h : 213 ≤ p) : 223 ≤ p := by
  by_contra hlt
  have hle : p ≤ 222 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_227 {p : ℕ} (hp : p.Prime) (h : 225 ≤ p) : 227 ≤ p := by
  by_contra hlt
  have hle : p ≤ 226 := by omega
  interval_cases p <;> norm_num at hp

private lemma pow_prod_ge_61 {p1 p2 p3 p4 p5 k0 k1 k2 k3 k4 k5 : ℕ}
    (hp1 : 61 ≤ p1) (hp2 : 61 ≤ p2) (hp3 : 61 ≤ p3) (hp4 : 61 ≤ p4) (hp5 : 61 ≤ p5) :
    61 ^ (k0 + k1 + k2 + k3 + k4 + k5) ≤
      61 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ k3 * p4 ^ k4 * p5 ^ k5 := by
  rw [pow_add, pow_add, pow_add, pow_add, pow_add]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hp1 k1))
          (Nat.pow_le_pow_left hp2 k2))
        (Nat.pow_le_pow_left hp3 k3))
      (Nat.pow_le_pow_left hp4 k4))
    (Nat.pow_le_pow_left hp5 k5)

private lemma mul_succ_le_of_le {b p : ℕ} (h : b ≤ p) : (p + 1) * b ≤ p * (b + 1) := by
  have h1 : (p + 1) * b = p * b + b := by ring
  have h2 : p * (b + 1) = p * b + p := by ring
  omega

private lemma sigma_mul_40_lt_81n {p1 p2 p3 p4 p5 : ℕ}
    (hp1 : 197 ≤ p1) (hp2 : 199 ≤ p2) (hp3 : 211 ≤ p3) (hp4 : 223 ≤ p4) (hp5 : 227 ≤ p5) :
    40 * (80661504 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) <
      81 * (40787955 * p1 * p2 * p3 * p4 * p5) := by
  have h1 := mul_succ_le_of_le hp1
  have h2 := mul_succ_le_of_le hp2
  have h3 := mul_succ_le_of_le hp3
  have h4 := mul_succ_le_of_le hp4
  have h5 := mul_succ_le_of_le hp5
  have hm := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  have hconst : 40 * (80661504 * 198 * 200 * 212 * 224 * 228) <
      81 * (40787955 * 197 * 199 * 211 * 223 * 227) := by norm_num
  have hpos : 0 < p1 * p2 * p3 * p4 * p5 := by positivity
  set n := 40787955 * p1 * p2 * p3 * p4 * p5
  set s := 80661504 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)
  have hfin : (40 * s) * (197 * 199 * 211 * 223 * 227) <
      (81 * n) * (197 * 199 * 211 * 223 * 227) := by
    calc (40 * s) * (197 * 199 * 211 * 223 * 227)
        = (40 * 80661504) *
            (((((p1 + 1) * 197) * ((p2 + 1) * 199)) * ((p3 + 1) * 211)) * ((p4 + 1) * 223) * ((p5 + 1) * 227)) := by ring
      _ ≤ (40 * 80661504) *
            (((((p1 * 198) * (p2 * 200)) * (p3 * 212)) * (p4 * 224)) * (p5 * 228)) :=
            Nat.mul_le_mul_left _ hm
      _ = (40 * (80661504 * 198 * 200 * 212 * 224 * 228)) * (p1 * p2 * p3 * p4 * p5) := by ring
      _ < (81 * (40787955 * 197 * 199 * 211 * 223 * 227)) * (p1 * p2 * p3 * p4 * p5) :=
            Nat.mul_lt_mul_of_pos_right hconst hpos
      _ = (81 * n) * (197 * 199 * 211 * 223 * 227) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

/- ### Part 3: Verified merged interval-list subset-sum certifier for `baseDivs` -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private def baseDivs : List ℕ :=
  [13595985, 8157591, 4531995, 3137535, 2719197, 1510665, 1045845, 906399,
   668655, 627507, 503555, 348615, 321165, 302133, 222885, 209169,
   133731, 116205, 107055, 100711, 74295, 69723, 64233, 51435,
   44577, 38735, 35685, 24765, 24705, 23241, 21411, 17145,
   14859, 11895, 10287, 8255, 8235, 7747, 7137, 5715,
   5265, 4953, 4941, 3965, 3429, 2745, 2379, 1905,
   1755, 1651, 1647, 1143, 1053, 915, 793, 635,
   585, 549, 405, 381, 351, 305, 195, 183,
   135, 127, 117, 81, 65, 61, 45, 39,
   27, 15, 13, 9, 5, 3, 1]

private def checkBase (L : List ℕ) : Bool :=
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (40787955 % d = 0) && decide (d < 40787955)) &&
  decide (L.sum = 39873549) &&
  ivs.any (fun iv => decide (iv.1 ≤ 12) && decide (39873537 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 6) && decide (6 ≤ iv.2))

private lemma base_ok : checkBase baseDivs = true := by decide +kernel

/- ### Part 4: Symmetric prime-power lifting & complement pseudoperfectness -/

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

/- ### Part 5: Main Theorem `h4_proof` -/

private lemma h4_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 4), (5, 1), (13, 1), (61, e61), (127, 1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p61', e61⟩, xs4, h61, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p127', e127⟩, xs5, h127, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h13 with ⟨_, rfl, _, he13_eq⟩
  rcases h61 with ⟨_, rfl, he61_lo, _⟩
  rcases h127 with ⟨_, rfl, _, he127_eq⟩
  change 1 ≤ e61 at he61_lo
  have he3 : e3 = 4 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he13 : e13 = 1 := (he13_eq rfl).symm
  have he127 : e127 = 1 := (he127_eq rfl).symm
  subst he3; subst he5; subst he13; subst he127
  -- Unpack ys = [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | ⟨⟨p5, a5⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_195, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos,
    hp45, _, hp5_p, hp5_odd, ha5_pos, _⟩
  have hp1_197 : 197 ≤ p1 := prime_ge_197 hp1_p hp1_195
  have hp2_199 : 199 ≤ p2 := by omega
  have hp3_211 : 211 ≤ p3 := prime_ge_211 hp3_p (by omega)
  have hp4_223 : 223 ≤ p4 := prime_ge_223 hp4_p (by omega)
  have hp5_227 : 227 ≤ p5 := prime_ge_227 hp5_p (by omega)
  have hn_raw : n = 668655 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  -- All free exponents are forced to 1 by n < 10^21
  have hexp_zero : (e61 - 1) + (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1) = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (e61 - 1) + (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1) := by omega
    have h61_le : 61 ≤ 61 ^ (e61 - 1) * p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1) :=
      le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 61) hge1)
        (pow_prod_ge_61 (by omega) (by omega) (by omega) (by omega) (by omega))
    have hn_fac : n = (40787955 * p1 * p2 * p3 * p4 * p5) *
        (61 ^ (e61 - 1) * p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1)) := by
      have hq : 61 ^ e61 = 61 * 61 ^ (e61 - 1) := by conv_lhs => rw [show e61 = (e61 - 1) + 1 by omega, pow_succ']
      have h1 : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by conv_lhs => rw [show a1 = (a1 - 1) + 1 by omega, pow_succ']
      have h2 : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by conv_lhs => rw [show a2 = (a2 - 1) + 1 by omega, pow_succ']
      have h3 : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by conv_lhs => rw [show a3 = (a3 - 1) + 1 by omega, pow_succ']
      have h4 : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by conv_lhs => rw [show a4 = (a4 - 1) + 1 by omega, pow_succ']
      have h5 : p5 ^ a5 = p5 * p5 ^ (a5 - 1) := by conv_lhs => rw [show a5 = (a5 - 1) + 1 by omega, pow_succ']
      rw [hn_raw, hq, h1, h2, h3, h4, h5]; ring
    have hbase_le : 40787955 * 197 * 199 * 211 * 223 * 227 ≤ 40787955 * p1 * p2 * p3 * p4 * p5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 40787955 hp1_197) hp2_199) hp3_211) hp4_223) hp5_227
    have hn_ge : (40787955 * 197 * 199 * 211 * 223 * 227) * 61 ≤ n := by
      rw [hn_fac]; exact Nat.mul_le_mul hbase_le h61_le
    have hlim : LIMIT ≤ (40787955 * 197 * 199 * 211 * 223 * 227) * 61 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have he61_eq : e61 = 1 := by omega
  have ha1_eq : a1 = 1 := by omega
  have ha2_eq : a2 = 1 := by omega
  have ha3_eq : a3 = 1 := by omega
  have ha4_eq : a4 = 1 := by omega
  have ha5_eq : a5 = 1 := by omega
  subst he61_eq; subst ha1_eq; subst ha2_eq; subst ha3_eq; subst ha4_eq; subst ha5_eq
  have hn_eq : n = 40787955 * p1 * p2 * p3 * p4 * p5 := by
    rw [hn_raw]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      80661504 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 4 * sigmaPE 5 1 * sigmaPE 13 1 * sigmaPE 61 1 * sigmaPE 127 1 = 80661504 := by
      norm_num [sigmaPE]
    have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
    have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hs4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hs5 : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; ring
    rw [hs1, hs2, hs3, hs4, hs5]
    calc sigmaPE 3 4 * (sigmaPE 5 1 * (sigmaPE 13 1 * (sigmaPE 61 1 * (sigmaPE 127 1 *
          ((p1 + 1) * ((p2 + 1) * ((p3 + 1) * ((p4 + 1) * ((p5 + 1) * 1)))))))))
        = (sigmaPE 3 4 * sigmaPE 5 1 * sigmaPE 13 1 * sigmaPE 61 1 * sigmaPE 127 1) *
          (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by ring
      _ = 80661504 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := hp1_p.pos; have h2 := hp2_p.pos; have h3 := hp3_p.pos
    have h4 := hp4_p.pos; have h5 := hp5_p.pos
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp5_lt : p5 < 13292 := by
    by_contra hge
    have h1 : 40787955 * 197 * 199 * 211 * 223 * 13292 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 40787955 hp1_197) hp2_199) hp3_211) hp4_223) (by omega)
    have hlim : LIMIT ≤ 40787955 * 197 * 199 * 211 * 223 * 13292 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact (((((by decide : Odd 40787955).mul hp1_odd).mul hp2_odd).mul hp3_odd).mul hp4_odd).mul hp5_odd
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 40787955) _) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 80661504) _) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have h40_Del : 40 * Δ < n := by
    have h := sigma_mul_40_lt_81n hp1_197 hp2_199 hp3_211 hp4_223 hp5_227
    rw [← hn_eq, ← hsig_eq] at h
    dsimp only [Δ]; omega
  -- Unpack certified baseDivs properties from base_ok
  have hck := base_ok
  dsimp only [checkBase] at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨hnd_b, hall_div⟩, hsum_b⟩, hmain_iv⟩, hsix_iv⟩
  have hnd : baseDivs.Nodup := nodup_of_nodupBool hnd_b
  set A0 := baseDivs.toFinset
  have hA0_sum : ∑ d ∈ A0, d = 39873549 := by
    dsimp only [A0]
    rw [List.sum_toFinset _ hnd]
    simpa using of_decide_eq_true hsum_b
  have hvalid0 : ValidIvs A0 (subsetSumIvs baseDivs) := validIvs_subsetSumIvs baseDivs hnd
  have hA0_div : ∀ d ∈ A0, d ∣ 40787955 ∧ d < 40787955 := by
    intro d hd
    have hmem : d ∈ baseDivs := List.mem_toFinset.mp hd
    have hpair := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair.1), of_decide_eq_true hpair.2⟩
  have hA0_cov_main : ∀ t, 12 ≤ t → t ≤ (∑ d ∈ A0, d) - 12 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 12 := of_decide_eq_true hcond.1
    have hhi : 39873537 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hA0_cov_6 : ∃ T ⊆ A0, ∑ d ∈ T, d = 6 := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hsix_iv
    rw [Bool.and_eq_true] at hcond
    exact hvalid0 iv hiv 6 (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
  have hndvd_B : ∀ {q : ℕ}, q.Prime → 127 < q → ¬ q ∣ 40787955 := by
    intro q hq hq_gt hd
    have hfac : 40787955 = 3 ^ 4 * 5 * 13 * 61 * 127 := by decide
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with h4 | h127
    · rcases hq.dvd_mul.mp h4 with h3 | h61
      · rcases hq.dvd_mul.mp h3 with h2 | h13
        · rcases hq.dvd_mul.mp h2 with h1 | h5
          · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h1); omega
          · have := Nat.le_of_dvd (by decide) h5; omega
        · have := Nat.le_of_dvd (by decide) h13; omega
      · have := Nat.le_of_dvd (by decide) h61; omega
    · have := Nat.le_of_dvd (by decide) h127; omega
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 12 ≤ Δ
    · -- Lift A0 symmetrically over p1, p2, p3, p4, p5 (each exponent 1)
      have hA0_ndvd : ∀ {q : ℕ}, q.Prime → 127 < q → ∀ d ∈ A0, ¬ q ∣ d :=
        fun hq hq_gt d hd hdiv => hndvd_B hq hq_gt (dvd_trans hdiv (hA0_div d hd).1)
      have hstep1 : 2 * 12 + p1 * 12 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp12 hp23 hp34 hp45 hp5_lt; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp1_197; omega)
          (hA0_ndvd hp1_p (by clear * - hp1_197; omega)) hstep1 hA0_cov_main 1
      have hS1_ge : 39873549 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]; exact Nat.le_mul_of_pos_right _ (sigmaPE_pos p1 1)
      have hA1_ndvd : ∀ {q : ℕ}, q.Prime → p1 < q → ∀ d ∈ A1, ¬ q ∣ d := by
        intro q hq hq_gt d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hq.dvd_mul.mp hdiv with hxd | hp1d
        · exact hA0_ndvd hq (by clear * - hp1_197 hq_gt; omega) x hx hxd
        · have := (Nat.prime_dvd_prime_iff_eq hq hp1_p).mp (hq.dvd_of_dvd_pow hp1d); omega
      have hstep2 : 2 * 12 + p2 * 12 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hS1_ge hp23 hp34 hp45 hp5_lt; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_199; omega)
          (hA1_ndvd hp2_p (by clear * - hp12; omega)) hstep2
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) 1
      have hS2_ge : 39873549 ≤ ∑ d ∈ A2, d := by
        rw [hA2_sum]; exact le_trans hS1_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 1))
      have hA2_ndvd : ∀ {q : ℕ}, q.Prime → p2 < q → ∀ d ∈ A2, ¬ q ∣ d := by
        intro q hq hq_gt d hd hdiv
        obtain ⟨y, hy, j, _, rfl⟩ := hA2_el d hd
        rcases hq.dvd_mul.mp hdiv with hyd | hp2d
        · exact hA1_ndvd hq (by clear * - hp12 hq_gt; omega) y hy hyd
        · have := (Nat.prime_dvd_prime_iff_eq hq hp2_p).mp (hq.dvd_of_dvd_pow hp2d); omega
      have hstep3 : 2 * 12 + p3 * 12 ≤ (∑ d ∈ A2, d) + 1 := by
        clear * - hS2_ge hp34 hp45 hp5_lt; omega
      obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_211; omega)
          (hA2_ndvd hp3_p (by clear * - hp23; omega)) hstep3
          (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) 1
      have hS3_ge : 39873549 ≤ ∑ d ∈ A3, d := by
        rw [hA3_sum]; exact le_trans hS2_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 1))
      have hA3_ndvd : ∀ {q : ℕ}, q.Prime → p3 < q → ∀ d ∈ A3, ¬ q ∣ d := by
        intro q hq hq_gt d hd hdiv
        obtain ⟨z, hz, j, _, rfl⟩ := hA3_el d hd
        rcases hq.dvd_mul.mp hdiv with hzd | hp3d
        · exact hA2_ndvd hq (by clear * - hp23 hq_gt; omega) z hz hzd
        · have := (Nat.prime_dvd_prime_iff_eq hq hp3_p).mp (hq.dvd_of_dvd_pow hp3d); omega
      have hstep4 : 2 * 12 + p4 * 12 ≤ (∑ d ∈ A3, d) + 1 := by
        clear * - hS3_ge hp45 hp5_lt; omega
      obtain ⟨A4, hA4_el, hA4_sum, hA4_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp4_223; omega)
          (hA3_ndvd hp4_p (by clear * - hp34; omega)) hstep4
          (fun t ht1 ht2 => hA3_cov t ht1 (by rw [← hA3_sum]; exact ht2)) 1
      have hS4_ge : 39873549 ≤ ∑ d ∈ A4, d := by
        rw [hA4_sum]; exact le_trans hS3_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p4 1))
      have hA4_ndvd : ∀ {q : ℕ}, q.Prime → p4 < q → ∀ d ∈ A4, ¬ q ∣ d := by
        intro q hq hq_gt d hd hdiv
        obtain ⟨w, hw, j, _, rfl⟩ := hA4_el d hd
        rcases hq.dvd_mul.mp hdiv with hwd | hp4d
        · exact hA3_ndvd hq (by clear * - hp34 hq_gt; omega) w hw hwd
        · have := (Nat.prime_dvd_prime_iff_eq hq hp4_p).mp (hq.dvd_of_dvd_pow hp4d); omega
      have hstep5 : 2 * 12 + p5 * 12 ≤ (∑ d ∈ A4, d) + 1 := by
        clear * - hS4_ge hp5_lt; omega
      obtain ⟨A5, hA5_el, hA5_sum, hA5_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp5_227; omega)
          (hA4_ndvd hp5_p (by clear * - hp45; omega)) hstep5
          (fun t ht1 ht2 => hA4_cov t ht1 (by rw [← hA4_sum]; exact ht2)) 1
      have hA5_sub_n : A5 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨u4, hu4, j5, hj5, rfl⟩ := hA5_el d hd
        obtain ⟨u3, hu3, j4, hj4, rfl⟩ := hA4_el u4 hu4
        obtain ⟨u2, hu2, j3, hj3, rfl⟩ := hA3_el u3 hu3
        obtain ⟨u1, hu1, j2, hj2, rfl⟩ := hA2_el u2 hu2
        obtain ⟨x, hx, j1, hj1, rfl⟩ := hA1_el u1 hu1
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          have hd1 : p1 ^ j1 ∣ p1 := by simpa using Nat.pow_dvd_pow p1 hj1
          have hd2 : p2 ^ j2 ∣ p2 := by simpa using Nat.pow_dvd_pow p2 hj2
          have hd3 : p3 ^ j3 ∣ p3 := by simpa using Nat.pow_dvd_pow p3 hj3
          have hd4 : p4 ^ j4 ∣ p4 := by simpa using Nat.pow_dvd_pow p4 hj4
          have hd5 : p5 ^ j5 ∣ p5 := by simpa using Nat.pow_dvd_pow p5 hj5
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul hx_dvd hd1) hd2) hd3) hd4) hd5
        · rw [hn_eq]
          have h1 : x * p1 ^ j1 < 40787955 * p1 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp1_p.pos j1))
              (Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hp1_p.pos hj1))
          have h2 : x * p1 ^ j1 * p2 ^ j2 < 40787955 * p1 * p2 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp2_p.pos j2))
              (Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hp2_p.pos hj2))
          have h3 : x * p1 ^ j1 * p2 ^ j2 * p3 ^ j3 < 40787955 * p1 * p2 * p3 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp3_p.pos j3))
              (Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hp3_p.pos hj3))
          have h4 : x * p1 ^ j1 * p2 ^ j2 * p3 ^ j3 * p4 ^ j4 < 40787955 * p1 * p2 * p3 * p4 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3 (pow_pos hp4_p.pos j4))
              (Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hp4_p.pos hj4))
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h4 (pow_pos hp5_p.pos j5))
            (Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hp5_p.pos hj5))
      have hS5_eq : ∑ d ∈ A5, d =
          39873549 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1 * sigmaPE p5 1 := by
        rw [hA5_sum, hA4_sum, hA3_sum, hA2_sum, hA1_sum, hA0_sum]
      have hS5_ge : 39873549 ≤ ∑ d ∈ A5, d := by
        rw [hA5_sum]; exact le_trans hS4_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p5 1))
      have hsp : ∀ p : ℕ, p ≤ sigmaPE p 1 := fun p => by simp [sigmaPE]
      have hn_le : n ≤ 2 * (∑ d ∈ A5, d) := by
        rw [hn_eq, hS5_eq]
        calc 40787955 * p1 * p2 * p3 * p4 * p5
            ≤ (2 * 39873549) * p1 * p2 * p3 * p4 * p5 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 40787955 ≤ 2 * 39873549)))))
          _ = 2 * (39873549 * p1 * p2 * p3 * p4 * p5) := by ring
          _ ≤ 2 * (39873549 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1 * sigmaPE p5 1) :=
              Nat.mul_le_mul_left 2
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul_left _ (hsp p1)) (hsp p2)) (hsp p3)) (hsp p4)) (hsp p5))
      have hDel_hi : Δ ≤ (∑ d ∈ A4, d) * sigmaPE p5 1 - 12 := by
        rw [← hA5_sum]; clear * - h40_Del hn_le hS5_ge; omega
      obtain ⟨T, hT, hs⟩ := hA5_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA5_sub_n, hs⟩
    · -- Small Δ < 12 with Δ % 12 = 6 forces Δ = 6
      have hDel6 : Δ = 6 := by clear * - hDel_big hDel_mod12; omega
      obtain ⟨T, hT, hs⟩ := hA0_cov_6
      have hA0_sub_n : A0 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd_dvd _) _) _) _) _
        · rw [hn_eq]
          have htail : 40787955 ≤ 40787955 * p1 * p2 * p3 * p4 * p5 :=
            le_trans (le_trans (le_trans (le_trans
              (Nat.le_mul_of_pos_right _ hp1_p.pos)
              (Nat.le_mul_of_pos_right _ hp2_p.pos))
              (Nat.le_mul_of_pos_right _ hp3_p.pos))
              (Nat.le_mul_of_pos_right _ hp4_p.pos))
              (Nat.le_mul_of_pos_right _ hp5_p.pos)
          exact lt_of_lt_of_le hd_lt htail
      exact ⟨T, Finset.Subset.trans hT hA0_sub_n, by rw [hDel6]; exact hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Cutoff195H4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 :=
  Erdos470Cutoff195H4.h4_proof
