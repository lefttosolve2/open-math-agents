import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,10,true),(7,1,false),(13,1,false)] 17 4 (10^21) →     closes [(3,9,true),(7,1,false),(13,1,false)] 17 4 (10^21) →     closes [(3,8,false),(7,1,false),(13,1,false)] 17 4 (10^21)

/-
The premises cover the exponents 9 and 10. Write each other exponent as 8 + t.
The size cutoff leaves 445 triples of exponents on 3, 7 and 13. For each, check
two finite trees. The first rules out the excess values 2, 5, 6, 15 and 18. The
second verifies that the interval of sums of distinct proper divisors lifts
through four more prime powers. Complementing a sum equal to the excess then
witnesses pseudoperfectness.

The interval argument and search verifiers are adapted from the S105 proof by
@adammcarter in PR #242664. The variable product u now includes 3 ^ t, so we
require gcd(s,u) to divide 90 rather than equal 1. The new lift cutoff uses
12017 = 6561 + 248 * 22.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace Odd8

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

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

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3
private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

/- ### Verified merged interval-list subset-sum certifier -/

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

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2, 5, 6, 15, 18]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (6561 * u) + D ∧ 6561 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (6561 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (6561 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (6561 * (u * T)) + D ∧ 6561 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T ∧
      (∀ x ∈ ys.head?, x.1 ≤ T)
  | [], u, s, lo, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp, ?_, by norm_num, by simp⟩
    intro b _ _; simp
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (6561 * (u * q ^ e * T)) + D := hW
        _ = 2 * (6561 * (u * (q ^ e * T))) + D := by ring
    · calc 6561 * (u * (q ^ e * T)) = 6561 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ ((q, e) :: ys).length = lo * lo ^ ys.length := by
            simp [List.length_cons, pow_succ, Nat.mul_comm]
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ ys.length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ ys.length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
    · exact Nat.mul_pos (pow_pos hq.pos e) hT
    · intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact le_trans hqe (Nat.le_mul_of_pos_right _ hT)

private lemma sol_lo {D u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ((q, e) :: ys)) (hl : lo' ≤ q) : Sol D u s lo' ((q, e) :: ys) :=
  ⟨hl, h.2⟩

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D ∧ D < 27 ∧ D ∣ 90 := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl <;> decide

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (6561 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 6561 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (6561 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (6561 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (6561 * u) * (q - 1) ^ ys.length)
          = 2 * (6561 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 6561 * u * q ^ ys.length ≤ 6561 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 6561 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)} (hD : D ∈ Ds)
    (h : Sol D u s lo ys) : s % 27 ≠ 0 ∧ Nat.gcd s u ∣ 90 := by
  obtain ⟨hD0, hD27, hD90⟩ := Ds_pos hD
  obtain ⟨W, T, hW, -, -, -, -, -⟩ := sol_total D ys u s lo h
  constructor
  · intro h27
    have h1 : 27 ∣ s * W := Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h27) W
    rw [hW] at h1
    have h2 : 27 ∣ 2 * (6561 * (u * T)) := ⟨486 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (6561 * (u * T)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.gcd_dvd_right s u) T) _) _
    have hgD : g ∣ D := (Nat.dvd_add_right hgu).mp hgs
    exact dvd_trans hgD hD90

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  !(Nat.beq (s % 27) 0) && Nat.beq (90 % Nat.gcd s u) 0 && Nat.blt s (2 * (6561 * u))

private def lastE (m s D q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe) NB then
      !(Nat.beq (s * se) (2 * m * pe + D)) && lastE m s D q f (pe * q) (se + pe * q)
    else true

private def lastQ (m s D qhi : ℕ) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q => if Nat.ble q qhi then lastE m s D q 80 q (1 + q) && lastQ m s D qhi f (q + 1) else true

private def lastD (u s lo D : ℕ) : Bool :=
  let m := 6561 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (6561 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (6561 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (6561 * u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private def skipB (sk : List (ℕ × ℕ × ℕ × ℕ)) (k u s lo : ℕ) : Bool :=
  sk.any fun x => Nat.beq x.1 k && Nat.beq x.2.1 u && Nat.beq x.2.2.1 s && Nat.beq x.2.2.2 lo

private def chkN (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB u s lo
  | k + 2, u, s, lo, hi => qLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || chkN sk (k + 1) u' s' lo' NB) 1000000000 lo

/- ### Near-perfect search: soundness -/

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u ∣ 90) (h3 : s < 2 * (6561 * u)) :
    okB u s = true := by
  simp only [okB, beqF h1, Nat.mod_eq_zero_of_dvd h2, Nat.beq_refl, Nat.blt_eq.mpr h3]; rfl

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 13 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  have h13 := hne 13 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11, beqF h13]; rfl

private lemma lastE_sound {m s D q e : ℕ} (hq : 1 ≤ q) (hsz : m * q ^ e < NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → j ≤ e → lastE m s D q f pe se = true →
      s * sigmaPE q e ≠ 2 * m * q ^ e + D
  | 0, _, _, _, _, _, _, h => by simp [lastE] at h
  | f + 1, j, pe, se, hpe, hse, hj, h => by
    simp only [lastE] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · intro heq
        have h1 := h.1
        rw [hpe, hse, heq] at h1
        simp at h1
      · refine lastE_sound hq hsz f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt h.2
        · rw [hpe, pow_succ]
        · rw [hse, hpe]; simp only [sigmaPE]; rw [pow_succ]
    · exfalso
      have h1 : m * q ^ j ≤ m * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hj)
      rw [hpe] at hb
      simp only [Nat.blt_eq] at hb
      omega

private lemma lastQ_sound {m s D qhi : ℕ} : ∀ (f q0 : ℕ), lastQ m s D qhi f q0 = true →
    ∀ q, q0 ≤ q → q ≤ qhi → lastE m s D q 80 q (1 + q) = true
  | 0, q0, h, q, h1, h2 => by simp only [lastQ, Nat.blt_eq] at h; omega
  | f + 1, q0, h, q, h1, h2 => by
    simp only [lastQ] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact lastQ_sound f (q0 + 1) h.2 q hlt h2
    · simp only [Nat.ble_eq] at hb; omega

private lemma leaf_window {m s D q e : ℕ} (hD : 0 < D) (hs : s < 2 * m) (hq : 2 ≤ q) (he : 1 ≤ e)
    (heq : s * sigmaPE q e = 2 * m * q ^ e + D) :
    (s - D + (2 * m - s) - 1) / (2 * m - s) ≤ q ∧ q ≤ (s - 1) / (2 * m - s) + 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hY := sigmaPE_mul_sub_lt (p := r + 1) (by omega) e'
  have hZ := sigmaPE_ge_pow (r + 1) e'
  set Y := sigmaPE (r + 1) e'
  set Z := (r + 1) ^ e'
  have hsig : sigmaPE (r + 1) (e' + 1) = Y + (r + 1) * Z := by
    simp only [sigmaPE, Y, Z]; rw [pow_succ]; ring
  have hX : (r + 1) ^ (e' + 1) = (r + 1) * Z := by rw [pow_succ]; ring
  rw [hsig, hX, hd] at heq
  simp only [Nat.add_sub_cancel] at hY
  have hkey : s * Y = d * ((r + 1) * Z) + D := by nlinarith [heq]
  have hZ0 : 0 < Z := pow_pos (by omega) e'
  constructor
  · have h1 : Z * s ≤ Z * (d * (r + 1) + D) := by
      have : s * Z ≤ s * Y := Nat.mul_le_mul_left s hZ
      nlinarith
    have h2 : s ≤ d * (r + 1) + D := Nat.le_of_mul_le_mul_left h1 hZ0
    have h3 : (s - D + d - 1) / d < r + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      have : d * (r + 1) + d = (r + 1 + 1) * d := by ring
      omega
    omega
  · have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · exact h0
    have h1 : s * Y * r < s * ((r + 1) * Z) := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hY hs0
    have h2 : ((r + 1) * Z) * (d * r) < ((r + 1) * Z) * s := by
      rw [hkey] at h1; nlinarith
    have h3 : d * r < s := Nat.lt_of_mul_lt_mul_left h2
    have h4 : r ≤ (s - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      have : r * d = d * r := Nat.mul_comm r d
      omega
    omega

private lemma leaf_sound {u s lo hi : ℕ} (h : leafB u s lo = true) : Good 1 u s lo hi := by
  intro _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := by
      simp only [leafB, Bool.and_eq_true] at h
      simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl | rfl <;> tauto
    obtain ⟨hD0, -, -⟩ := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (6561 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 6561 * u * q ^ e < NB := by
      calc 6561 * u * q ^ e = 6561 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (6561 * u) - s) - 1) / (2 * (6561 * u) - s)) = true then
        (s - D + (2 * (6561 * u) - s) - 1) / (2 * (6561 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hu : 0 < u)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (6561 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        obtain ⟨hf1, hf2⟩ := sol_filter hD hsol
        have hok := okB_of hf1 hf2 hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 6561 * (u * q ^ j * T) := by
          have hp : 0 < 6561 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 6561 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 6561 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 6561 * u * q ^ j * q ^ k' ≤ 6561 * (u * q ^ e * T) := by
        calc 6561 * u * q ^ j * q ^ k' ≤ 6561 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 6561 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro D hD ys hlen hhd hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    have hhd' : q1 < hi := hhd (q1, e1) (by simp)
    by_cases hb : (Nat.blt q hi && condB (k' + 1) u s q) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h17)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := (Ds_pos hD).1
      obtain ⟨c1, c2⟩ := sol_cond (lo := q) (q := q) hD0 (by omega) le_rfl hsol
      simp only [List.length_cons] at c1 c2
      rw [hlen'] at c1 c2
      have hqh : q < hi := lt_of_le_of_lt hsol.1 hhd'
      simp only [condB, Bool.and_eq_true, Nat.blt_eq]
      exact ⟨hqh, c1, c2⟩

private lemma chkN_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) :
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h17 h D hD ys hlen hhd hsol
    intro q u' s' hq hq17 hn
    rcases Bool.or_eq_true_iff.mp hn with hskp | hc
    · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
      simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
      have := hsk x hx
      rw [h1, h2, h3, h4] at this
      exact this
    · exact chkN_sound sk hsk (k + 1) u' s' (q + 2) NB hc (by omega) (by omega)

private lemma good_split {k u s lo h hi : ℕ} (h1 : Good k u s lo h) (h2 : Good k u s h hi) :
    Good k u s lo hi := by
  intro hu hdef D hD ys hlen hhd hsol
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 hu hdef D hD [] hlen (by simp) hsol
  · by_cases hq : q < h
    · exact h1 hu hdef D hD _ hlen (by simpa using hq) hsol
    · exact h2 hu hdef D hD _ hlen hhd (sol_lo hsol (by omega))

private lemma sk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB := by simp

private lemma sk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) (t : ∀ y ∈ l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB) :
    ∀ y ∈ x :: l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB := List.forall_mem_cons.2 ⟨h, t⟩

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB u s = false) : Good k u s lo hi := by
  intro _ hdef D hD ys _ _ hsol
  obtain ⟨h1, h2⟩ := sol_filter hD hsol
  rw [okB_of h1 h2 hdef] at h
  cases h

/- ### Coverage of proper divisors -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 38 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 19 ≤ t → t + 19 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := by
    intro S hS
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hdis _ hd (dvd_mul_right p y)
  have hsum : ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d := by
    rw [Finset.sum_union hdisj, himg X (Finset.Subset.refl X)]
  refine ⟨hsum, ?_⟩
  have half : ∀ t, 19 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 19 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 19 ≤ x := by
        have h0 : p * 19 = 19 * p := Nat.mul_comm p 19
        have : p * 19 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 19 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 38) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
        have := Nat.le_of_mul_le_mul_left h2 hp
        omega
      obtain ⟨T2, hT2, hs2⟩ := hX x hx1 hx2
      have hsub : T2.image (p * ·) ⊆ X.image (p * ·) := Finset.image_subset_image hT2
      have hdj : Disjoint R (T2.image (p * ·)) := Disjoint.mono hR hsub hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hR hsub, ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]
      omega
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d
  · exact half t ht1 hh
  · obtain ⟨T, hT, hs⟩ := half (∑ d ∈ A, d + p * ∑ d ∈ X, d - t) (by omega) (by omega)
    refine ⟨(A ∪ X.image (p * ·)) \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have : m < m * p ^ (k + 1) := by
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
        nlinarith
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      rw [hpow]
      exact ⟨Nat.mul_dvd_mul_left p hy.1, Nat.mul_lt_mul_of_pos_left hy.2 hp.pos⟩
  have hsig1 := sig_mul_pow hp hnd (k + 1)
  have hsig0 := sig_mul_pow hp hnd k
  have hps1 := propsum hN
  have hps0 := propsum hN'
  rw [sigmaPE_succ_eq] at hsig1
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.mul_sum]
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [← hpow, hps1, hsig1]; ring
    rw [← hsig0, ← hps0] at e1
    have e2 : p * (∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k) =
        p * ∑ d ∈ (m * p ^ k).properDivisors, d + p * (m * p ^ k) := by ring
    omega
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma cov_lift {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 19 ≤ t → t < 19 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 38 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2

private lemma three_le_prop {M : ℕ} (h3 : 3 ∣ M) (hM : 0 < M) : M ≤ 3 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨j, rfl⟩ := h3
  have hj : j ∈ (3 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
  omega

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq17 : 17 ≤ q) (hnd : ¬ q ∣ M) (h3 : 3 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 22 * q + 19 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (3 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 2) (by omega) (by omega)
      refine ⟨T, hT.trans (Nat.properDivisors_subset_divisors), by omega, ?_⟩
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · intro t ht1 ht2
      obtain ⟨T, hT, hs⟩ := hcov t ht1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨q ^ (k + 1), rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')), hs⟩
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3' := three_le_prop h3 hM
      nlinarith

/- ### The base block 3^3 * 7 * 13 -/

private def baseL : List ℕ := [819, 351, 273, 189, 117, 91, 63, 39, 27, 21, 13, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (2457 % d) 0 && Nat.blt d 2457) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 19 && Nat.ble 2004 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ (2457 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (2457 : ℕ).properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp h2 d hd
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero this.1, this.2⟩
  intro t ht1 ht2
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T, hT, hs⟩ := hV iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, hs⟩

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 2457 % d = 0 ∧ d < 2457) {N : ℕ}
    (hN : 2457 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (2457 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 2457 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 19)
    (hD : t ≠ 0 ∧ t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 15 ∧ t ≠ 18) :
    ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 13}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 13}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig27 : ∑ d ∈ Nat.divisors 27, d = 40 := by
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num, sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
  rfl

private lemma sig189 : ∑ d ∈ Nat.divisors 189, d = 320 := by
  rw [show (189 : ℕ) = 27 * 7 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by norm_num), sig27]
  rfl

private lemma base_sum : ∑ d ∈ (2457 : ℕ).properDivisors, d = 2023 := by
  have h1 := propsum (N := 189 * 13 ^ 1) (by norm_num)
  rw [sig_mul_pow (by norm_num) (by norm_num), sig189] at h1
  have h2 : sigmaPE 13 1 = 14 := rfl
  rw [h2] at h1
  have e : 189 * 13 ^ 1 = 2457 := by norm_num
  rw [e] at h1
  generalize ∑ d ∈ (2457 : ℕ).properDivisors, d = S at h1 ⊢
  omega

private lemma base_low {N : ℕ} (h : 2457 ∣ N) (hN : N ≠ 0) :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨T, hT, hs⟩ := base_facts t h1 h2
  exact ⟨T, hT.trans (prop_mono h hN), hs⟩

private lemma sub189 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 189) : R ⊆ Nat.divisors 189 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩

private lemma res13 : ∀ c, c < 13 → ∃ R ⊆ Nat.divisors 189, ∑ d ∈ R, d ≤ 320 ∧ (∑ d ∈ R, d) % 13 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub189 (by decide), by decide⟩
  · exact ⟨{1}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub189 (by decide), by decide⟩
  · exact ⟨{3}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub189 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{21, 63}, sub189 (by decide), by decide⟩
  · exact ⟨{7}, sub189 (by decide), by decide⟩
  · exact ⟨{21}, sub189 (by decide), by decide⟩
  · exact ⟨{9}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub189 (by decide), by decide⟩
  · exact ⟨{63}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub189 (by decide), by decide⟩

private lemma cov_base : Cov 2457 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma cov13 : ∀ k, Cov (189 * 13 ^ (k + 1))
  | 0 => by
    rw [show 189 * 13 ^ (0 + 1) = 2457 by norm_num]
    exact cov_base
  | k + 1 => by
    have hN : 189 * 13 ^ (k + 1 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 1) (by norm_num) (by norm_num) (by norm_num) 320 (cov13 k) res13 ?_ ?_
    · intro t h1 h2
      exact base_low ⟨13 ^ (k + 1), by ring⟩ hN t h1 (by omega)
    · have := propsum_mono (d := 2457) (N := 189 * 13 ^ (k + 1)) ⟨13 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at this
      rw [sig189]
      omega

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (27 * (7 * 13 ^ b)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [show 27 * (7 * 13 ^ (k + 1)) = 189 * 13 ^ (k + 1) by ring]
  exact cov13 k

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (1627128 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 1627128 * x * x ≤ 1627128 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (6561 * (u * q ^ e)) < s * sigmaPE q e ∧ 6561 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 6561 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

private def LG (k u s lo : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = k → CSol u s lo ys → NoFail u s ys

private lemma csol_head {u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys)) :
    lo ≤ q ∧ q.Prime ∧ 1 ≤ e := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    exact ⟨h1, h2, h3⟩

private lemma csol_with {u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)} (h : CSol u s lo ((q, e) :: ys))
    (hl : lo' ≤ q) : CSol u s lo' ((q, e) :: ys) := by
  rcases ys with _ | ⟨y, ys⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩
  · obtain ⟨-, h2⟩ := h
    exact ⟨hl, h2⟩

private lemma csol_total : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), CSol u s lo ys →
    ∃ W T, 2 * (6561 * (u * T)) < s * W ∧ 6561 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T
  | [], _, _, _, h => h.elim
  | [(q, e)], u, s, lo, h => by
    obtain ⟨hlo, hq, he, hab, hsz⟩ := h
    refine ⟨sigmaPE q e, q ^ e, hab, hsz, ?_, ?_, pow_pos hq.pos e⟩
    · show lo ^ 1 ≤ q ^ e
      rw [pow_one]
      exact le_trans hlo (pow_ge_self hq.one_lt.le he)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      simpa using hA.le
  | (q, e) :: y :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total (y :: ys) _ _ _ hrest
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc 2 * (6561 * (u * (q ^ e * T))) = 2 * (6561 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 6561 * (u * (q ^ e * T)) = 6561 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ (y :: ys).length ≤ (q + 2) ^ (y :: ys).length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo (pow_ge_self hq.one_lt.le he)
      calc lo ^ ((q, e) :: y :: ys).length = lo * lo ^ (y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: y :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ (y :: ys).length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ (y :: ys).length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: y :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring

private lemma invBound {u s q e : ℕ} (h : 12017 * u ≤ s) : 12017 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 12017 * (u * q ^ e) = (12017 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 12017 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 1627128 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 248 * u ≤ q := by omega
      have h1 : 1627128 * u * u ≤ 6561 * (u * T) := by
        calc 1627128 * u * u = 6561 * u * (248 * u) := by ring
          _ ≤ 6561 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 6561 * (u * T) := by ring
      exact absurd (lt_of_le_of_lt (hNB.trans h1) hsz) (lt_irrefl _)
    · rcases ys with _ | ⟨y, ys⟩
      · trivial
      · obtain ⟨-, -, -, -, hrest⟩ := hc
        have hu : u ≤ u * q ^ e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos e)
        exact deep (y :: ys) _ _ _ (invBound hinv) (okL_false hu hok) hrest

private lemma condB_of_csol {u s lo t : ℕ} {ys : List (ℕ × ℕ)} (hc : CSol u s lo ys)
    (ht2 : 2 ≤ t) (htlo : t ≤ lo) : condB ys.length u s t = true := by
  obtain ⟨W, T, hab, hsz, hpow, hrat, hT⟩ := csol_total ys u s lo hc
  simp only [condB, Bool.and_eq_true, Nat.blt_eq]
  have htT : t ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left htlo _) hpow
  constructor
  · have hr := hrat t ht2 htlo
    have hpos : 0 < (t - 1) ^ ys.length := pow_pos (by omega) _
    have e1 : 2 * (6561 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (6561 * u) * (t - 1) ^ ys.length * T
          = 2 * (6561 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 6561 * u * t ^ ys.length ≤ 6561 * u * T := Nat.mul_le_mul_left _ htT
      _ = 6561 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 6561 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    6561 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 6561 * u - 19) / 22 < q := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      omega
    omega
  have h2 : 2 ≤ thr u s lo := le_trans hlo2 (le_max_left _ _)
  have hcb := condB_of_csol (csol_with hc le_rfl) h2 hthr
  rw [hlen] at hcb
  simp [nodeOK, hcb] at h

private def leLoop (u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if okL (u * pe) then
      (if Nat.blt (s * se) (2 * (6561 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 12017 * u ≤ s)
    (hnext : ∀ u' s', 12017 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (6561 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 12017 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
    subst hpe hse
    by_cases hb : okL (u * q ^ j) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h1 := h.1
        rw [if_pos (Nat.blt_eq.mpr hdef)] at h1
        exact hnext _ _ hinv' h1 ys hlen hc
      · exact leLoop_sound hq hinv hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ]) h.2 e ys hlt hlen hdef hc
    · have hb' : okL (u * q ^ j) = false := by simpa using hb
      exact deep ys _ _ _ hinv'
        (okL_false (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hj)) hb') hc

private def LGh (k u s lo hi : ℕ) : Prop :=
  12017 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 12017 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 12017 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
      ∀ (q1 e1 : ℕ) (ys : List (ℕ × ℕ)), ys.length = k' → (hi = 0 ∨ q1 < hi) →
        CSol u s q ((q1, e1) :: ys) → NoFail (u * q1 ^ e1) (s * sigmaPE q1 e1) ys
  | 0, _, _, _, h => by simp [lqLoop] at h
  | f + 1, q, hodd, h17, h => by
    intro q1 e1 ys hlen hhi hc
    simp only [lqLoop] at h
    obtain ⟨hlo, hq1, he1⟩ := csol_head hc
    have hh : (Nat.beq hi 0 || Nat.blt q hi) = true := by
      rcases hhi with rfl | hlt
      · rfl
      · simp [Nat.blt_eq.mpr (lt_of_le_of_lt hlo hlt)]
    by_cases hb : ((Nat.beq hi 0 || Nat.blt q hi) && condB (k' + 1) u s q && okL (u * q)) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq1 h17)] at h1
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, hdef, hrest⟩ := hc
          exact leLoop_sound hq1 hinv (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
            (by simp [sigmaPE]) h1 e1 (y :: ys) he1 hlen hdef hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq1.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact lqLoop_sound hinv hnext f (q + 2) (by omega) (by omega) h.2 q1 e1 ys hlen hhi
          (csol_with hc (by omega))
    · by_cases hc1 : condB (k' + 1) u s q = true
      · have hok : okL (u * q) = false := by
          cases h2 : okL (u * q)
          · rfl
          · rw [hh, hc1, h2] at hb
            exact absurd rfl hb
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, -, hrest⟩ := hc
          have hle : u * q ≤ u * q1 ^ e1 :=
            Nat.mul_le_mul_left _ (le_trans hlo (pow_ge_self hq1.one_lt.le he1))
          exact deep _ _ _ _ (invBound hinv) (okL_false hle hok) hrest
      · exfalso
        apply hc1
        have := condB_of_csol hc (by omega) le_rfl
        have hl : ((q1, e1) :: ys).length = k' + 1 := by simp [hlen]
        rwa [hl] at this

private def lchk (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, u, s, lo, _ => nodeOK 1 u s lo
  | k + 2, u, s, lo, hi => nodeOK (k + 2) u s lo &&
      lqLoop (k + 2) u s hi
        (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo

private lemma lchk_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) :
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → LGh k u s lo hi
  | 0, _, _, _, _, _, _, _ => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨y, ys⟩
    · exact False.elim hc
    · simp at hlen
  | 1, u, s, lo, hi, h, _, h17 => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · have h' : nodeOK 1 u s lo = true := h
      refine ⟨nodeOK_sound h' (by omega) hlen hc, ?_⟩
      have : ys = [] := by simpa using hlen
      subst this
      trivial
  | k + 2, u, s, lo, hi, h, hodd, h17 => by
    intro hinv ys hlen hhd hc
    change (nodeOK (k + 2) u s lo && lqLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo) = true at h
    rw [Bool.and_eq_true] at h
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · refine ⟨nodeOK_sound h.1 (by omega) hlen hc, ?_⟩
      have hl : ys.length = k + 1 := by simp at hlen; omega
      refine lqLoop_sound (k' := k + 1) hinv ?_ 1000000 lo hodd h17 h.2 q e ys hl
        (hhd (q, e) (by simp)) hc
      intro q' u' s' hqo hq17 hinv' hn ys' hlen' hc'
      rcases Bool.or_eq_true_iff.mp hn with hskp | hc2
      · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
        simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
        have := hsk x hx
        rw [h1, h2, h3, h4] at this
        exact this hinv' ys' hlen' (fun _ _ => Or.inl rfl) hc'
      · exact lchk_sound sk hsk (k + 1) u' s' (q' + 2) 0 hc2 (by omega) (by omega) hinv' ys' hlen'
          (fun _ _ => Or.inl rfl) hc'

private lemma lsk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0 := by
  simp

/- ### Assembly of the cases -/

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 6561 * u)
    (hs : ∑ d ∈ (6561 * u).divisors, d = s) :
    ∑ d ∈ (6561 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 6561 * (u * q ^ e) = 6561 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 6561 * u) : ¬ q ∣ 6561 * (u * p ^ k) := by
  rw [show 6561 * (u * p ^ k) = 6561 * u * p ^ k by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · exact h h1
  · exact not_dvd_pow hq hp hne h1

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (6561 * u0).divisors, d = S0)
    (hcov0 : Cov (6561 * u0)) (h2457 : 2457 ∣ 6561 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 6561 * u0)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 6561 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 h17) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans h17 g1)
  have hb2 : 91 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have hdvd1 : 6561 * u0 ∣ 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 6561 * u0 ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 6561 * (u0 * q1 ^ e1) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 6561 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 6561 * u0) (by omega)
  have hP1 := propsum (N := 6561 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
    intro T hT hs
    exact hW.2 (pseudoperfect_of_complement (by omega) (by rw [hS4]; exact hAb) hT (by rw [hS4]; exact hs))
  have hq1N : q1 < NB := by
    have : q1 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
      calc q1 ≤ u0 * q1 ^ e1 := le_trans g1 (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hDs : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 6561 * u := fun u => ⟨2187 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (6561 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 6561 * u0 * q1 ^ e1 = 6561 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 6561 * (u0 * q1 ^ e1) * q2 ^ e2 = 6561 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (6561 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Increase the exponents of 7 and 3 without losing the central interval.
   Divisors of 9 represent every residue modulo 7, and divisors of 7
   represent every residue modulo 3. -/

private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

private lemma low_lift {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7)
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 2457 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    exact base_low (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity) t ht (by omega)
  · have h3 := three_le_prop ((by decide : 3 ∣ 2457).trans hb) (by positivity)
    have hsize := Nat.le_of_dvd (by positivity) hb
    have hbound := Nat.mul_le_mul_left m hk
    rw [Nat.mul_comm m 7] at hbound
    refine le_trans ?_ (Nat.mul_le_mul_right _ hp3)
    omega

private lemma subset_of_dvd {n m : ℕ} (hm : 0 < m) (hn : n ∣ m) {R : Finset ℕ}
    (h : ∀ d ∈ R, d ∣ n) : R ⊆ m.divisors :=
  fun d hd => Nat.mem_divisors.mpr ⟨(h d hd).trans hn, hm.ne'⟩

private lemma residues7 {m : ℕ} (hm : 0 < m) (hd : 9 ∣ m) :
    ∀ c, c < 7 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 7 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{3,9}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,3,9}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma residues3 {m : ℕ} (hm : 0 < m) (hd : 7 ∣ m) :
    ∀ c, c < 3 → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % 3 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, Finset.empty_subset _, by decide⟩
  · exact ⟨{1}, subset_of_dvd hm hd (by decide), by decide⟩
  · exact ⟨{1,7}, subset_of_dvd hm hd (by decide), by decide⟩

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2457 ∣ 27 * (7 ^ a * 13 ^ b) := by
  exact Nat.mul_dvd_mul_left 27 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 13 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (27 * 13 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 27 * 13 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 27) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 27 * 13 ^ b * 7 ^ (k + 1) = 27 * (7 ^ (k + 1) * 13 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 13) (by decide) 3 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 27) _)

private lemma cov3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ k, Cov (7 ^ a * 13 ^ b * 3 ^ (3 + k))
  | 0 => by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a-1, by omega⟩
    rw [show 7 ^ (j+1) * 13 ^ b * 3 ^ (3+0) = 27 * 13 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  | k + 1 => by
    have hn : ¬ 3 ∣ 7 ^ a * 13 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h with h | h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (k := 3 + k) (by decide) (by decide) (by decide) hn (by positivity) ?_ ?_
      (sig_pair (by decide) (by decide) (by decide) _ _) (cov3 ha hb k) ?_
    · exact (by decide : 7 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show 7 ^ a * 13 ^ b * 3 ^ (3 + k) = 27 * (7 ^ a * 13 ^ b) * 3 ^ k by ring]
      exact dvd_mul_of_dvd_left (base_dvd ha hb) _
    · exact residues3 (by positivity) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 7 ha) _)


/- A seed records both certificates for a single triple of exponents. -/
private def Seed (t a b : ℕ) : Prop :=
  let u := 3 ^ t * (7 ^ a * 13 ^ b)
  let s := sigmaPE 3 (8 + t) * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {t a b u s : ℕ} (hu : 3 ^ t * (7 ^ a * 13 ^ b) = u)
    (hs : sigmaPE 3 (8 + t) * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 12017 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed t a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private def size (t a b : ℕ) := 6561 * (3 ^ t * (7 ^ a * 13 ^ b)) * 17 ^ 4

private lemma size_mono {t a b k i j : ℕ} (ht : k ≤ t) (ha : i ≤ a) (hb : j ≤ b) :
    size k i j ≤ size t a b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ht) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 2021577831 26512898867472 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 2021577831 26512898867472 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2021577831 26512898867472 1795 2569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2021577831 26512898867472 2569 3317 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2021577831 26512898867472 3317 NB (by decide +kernel) rfl (by decide)))))

private theorem near1 : Good 2 147575181663 1935799899742584 75 NB :=
  (chkN_sound [] sk_nil 2 147575181663 1935799899742584 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 2187734913 28662593370240 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 2187734913 28662593370240 81 1141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2187734913 28662593370240 1141 NB (by decide +kernel) rfl (by decide)))

private theorem near3 : Good 2 190776022983 2498303294633544 85 NB :=
  (chkN_sound [] sk_nil 2 190776022983 2498303294633544 85 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 219355041087 2870200443612408 91 NB :=
  (chkN_sound [] sk_nil 2 219355041087 2870200443612408 91 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 293793413823 3838279534692264 105 NB :=
  (chkN_sound [] sk_nil 2 293793413823 3838279534692264 105 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 3018520323 39411065884080 111 NB :=
  (chkN_sound [] sk_nil 2 3018520323 39411065884080 111 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 3129291711 40844195552592 115 NB :=
  (chkN_sound [] sk_nil 2 3129291711 40844195552592 115 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 3516991569 45860149392384 129 NB :=
  (chkN_sound [] sk_nil 2 3516991569 45860149392384 129 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 446657929263 5824597255249896 129 NB :=
  (chkN_sound [] sk_nil 2 446657929263 5824597255249896 129 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 4181619897 54458927403456 153 NB :=
  (chkN_sound [] sk_nil 2 4181619897 54458927403456 153 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 4347776979 56608621906224 159 NB :=
  (chkN_sound [] sk_nil 2 4347776979 56608621906224 159 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 4513934061 58758316408992 165 NB :=
  (chkN_sound [] sk_nil 2 4513934061 58758316408992 165 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 772325809983 10052329777360296 169 NB :=
  (chkN_sound [] sk_nil 2 772325809983 10052329777360296 169 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 4790862531 62341140580272 175 NB :=
  (chkN_sound [] sk_nil 2 4790862531 62341140580272 175 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 828819217863 10785375602804184 175 NB :=
  (chkN_sound [] sk_nil 2 828819217863 10785375602804184 175 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 907245360567 11802897667447704 183 NB :=
  (chkN_sound [] sk_nil 2 907245360567 11802897667447704 183 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 5289333777 68790224088576 193 NB :=
  (chkN_sound [] sk_nil 2 5289333777 68790224088576 193 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 5344719471 69506788922832 195 NB :=
  (chkN_sound [] sk_nil 2 5344719471 69506788922832 195 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 1074731699223 13975522244911896 199 NB :=
  (chkN_sound [] sk_nil 2 1074731699223 13975522244911896 199 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 3 27692847 358282417128 19 NB :=
  (good_split (chkN_sound [(2, 2021577831, 26512898867472, 75), (2, 147575181663, 1935799899742584, 75), (2, 2187734913, 28662593370240, 81), (2, 190776022983, 2498303294633544, 85), (2, 219355041087, 2870200443612408, 91), (2, 293793413823, 3838279534692264, 105), (2, 3018520323, 39411065884080, 111), (2, 3129291711, 40844195552592, 115), (2, 3516991569, 45860149392384, 129), (2, 446657929263, 5824597255249896, 129)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 27692847 358282417128 19 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4181619897, 54458927403456, 153), (2, 4347776979, 56608621906224, 159), (2, 4513934061, 58758316408992, 165), (2, 772325809983, 10052329777360296, 169), (2, 4790862531, 62341140580272, 175), (2, 828819217863, 10785375602804184, 175), (2, 907245360567, 11802897667447704, 183), (2, 5289333777, 68790224088576, 193), (2, 5344719471, 69506788922832, 195), (2, 1074731699223, 13975522244911896, 199)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil)))))))))) 3 27692847 358282417128 129 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27692847 358282417128 199 NB (by decide +kernel) rfl (by decide))))

private theorem near21 : Good 2 904365304479 11806367288379696 115 NB :=
  (chkN_sound [] sk_nil 2 904365304479 11806367288379696 115 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 1016410563441 13256272043092992 129 NB :=
  (chkN_sound [] sk_nil 2 1016410563441 13256272043092992 129 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 1048423494573 13670530544439648 133 NB :=
  (chkN_sound [] sk_nil 2 1048423494573 13670530544439648 133 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 1096442891271 14291918296459632 139 NB :=
  (chkN_sound [] sk_nil 2 1096442891271 14291918296459632 139 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 1192481684667 15534693800499600 151 NB :=
  (chkN_sound [] sk_nil 2 1192481684667 15534693800499600 151 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 1208488150233 15741823051172928 153 NB :=
  (chkN_sound [] sk_nil 2 1208488150233 15741823051172928 153 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 1256507546931 16363210803192912 159 NB :=
  (chkN_sound [] sk_nil 2 1256507546931 16363210803192912 159 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 1304526943629 16984598555212896 165 NB :=
  (chkN_sound [] sk_nil 2 1304526943629 16984598555212896 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near29 : Good 3 8003232783 103564625336664 19 NB :=
  (good_split (chkN_sound [(2, 904365304479, 11806367288379696, 115), (2, 1016410563441, 13256272043092992, 129), (2, 1048423494573, 13670530544439648, 133), (2, 1096442891271, 14291918296459632, 139), (2, 1192481684667, 15534693800499600, 151), (2, 1208488150233, 15741823051172928, 153), (2, 1256507546931, 16363210803192912, 159), (2, 1304526943629, 16984598555212896, 165)] (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 sk_nil)))))))) 3 8003232783 103564625336664 19 179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8003232783 103564625336664 179 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 2 78287391 1026998459520 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 78287391 1026998459520 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 78287391 1026998459520 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 78287391 1026998459520 3485 4263 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 78287391 1026998459520 4263 5023 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 78287391 1026998459520 5023 5751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 78287391 1026998459520 5751 6495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 78287391 1026998459520 6495 NB (by decide +kernel) rfl (by decide))))))))

private theorem near31 : Good 2 85569939 1120361955840 49 NB :=
  (chkN_sound [] sk_nil 2 85569939 1120361955840 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 2 4021787133 52680352798560 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 4021787133 52680352798560 49 1105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4021787133 52680352798560 1105 NB (by decide +kernel) rfl (by decide)))

private theorem near33 : Good 2 22061315778957 287706172695696480 61 NB :=
  (chkN_sound [] sk_nil 2 22061315778957 287706172695696480 61 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 121982679 1587179437440 69 NB :=
  (chkN_sound [] sk_nil 2 121982679 1587179437440 69 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 547580246031 7126435674105600 69 NB :=
  (chkN_sound [] sk_nil 2 547580246031 7126435674105600 69 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 9177831117 119341889171040 73 NB :=
  (chkN_sound [] sk_nil 2 9177831117 119341889171040 73 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 132906501 1727224681920 75 NB :=
  (chkN_sound [] sk_nil 2 132906501 1727224681920 75 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 9702174573 126110742654240 75 NB :=
  (chkN_sound [] sk_nil 2 9702174573 126110742654240 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 3 1820637 23340874080 21 NB :=
  (good_split (chkN_sound [(2, 78287391, 1026998459520, 45), (2, 85569939, 1120361955840, 49), (2, 4021787133, 52680352798560, 49), (2, 22061315778957, 287706172695696480, 61), (2, 121982679, 1587179437440, 69), (2, 547580246031, 7126435674105600, 69), (2, 9177831117, 119341889171040, 73), (2, 132906501, 1727224681920, 75), (2, 9702174573, 126110742654240, 75)] (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 sk_nil))))))))) 3 1820637 23340874080 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1820637 23340874080 75 NB (by decide +kernel) rfl (by decide)))

private theorem near40 : Good 2 2525223519 32903630190576 75 NB :=
  (chkN_sound [] sk_nil 2 2525223519 32903630190576 75 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 2732776137 35571492097920 81 NB :=
  (chkN_sound [] sk_nil 2 2732776137 35571492097920 81 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 274004047863 3562040289955464 91 NB :=
  (chkN_sound [] sk_nil 2 274004047863 3562040289955464 91 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 352874042703 4581163538560872 103 NB :=
  (chkN_sound [] sk_nil 2 352874042703 4581163538560872 103 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 3770539227 48910801634640 111 NB :=
  (chkN_sound [] sk_nil 2 3770539227 48910801634640 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 3 34592103 444643651224 21 NB :=
  (good_split (chkN_sound [(2, 2525223519, 32903630190576, 75), (2, 2732776137, 35571492097920, 81), (2, 274004047863, 3562040289955464, 91), (2, 352874042703, 4581163538560872, 103), (2, 3770539227, 48910801634640, 111)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 sk_nil))))) 3 34592103 444643651224 21 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34592103 444643651224 115 NB (by decide +kernel) rfl (by decide)))

private theorem near46 : Good 2 47979246861 625255334855040 75 NB :=
  (chkN_sound [] sk_nil 2 47979246861 625255334855040 75 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 3502485020853 45652088840834880 75 NB :=
  (chkN_sound [] sk_nil 2 3502485020853 45652088840834880 75 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 51922746603 675951713356800 81 NB :=
  (chkN_sound [] sk_nil 2 51922746603 675951713356800 81 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 5206076909397 67688114696266560 91 NB :=
  (chkN_sound [] sk_nil 2 5206076909397 67688114696266560 91 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 6184064845413 80328411736038720 99 NB :=
  (chkN_sound [] sk_nil 2 6184064845413 80328411736038720 99 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 66382245657 861838434529920 103 NB :=
  (chkN_sound [] sk_nil 2 66382245657 861838434529920 103 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 6704606811357 87054131283938880 103 NB :=
  (chkN_sound [] sk_nil 2 6704606811357 87054131283938880 103 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 6972764793813 90518383814892480 105 NB :=
  (chkN_sound [] sk_nil 2 6972764793813 90518383814892480 105 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 71640245313 929433605865600 111 NB :=
  (chkN_sound [] sk_nil 2 71640245313 929433605865600 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near55 : Good 3 657249957 8449396416960 21 NB :=
  (good_split (chkN_sound [(2, 47979246861, 625255334855040, 75), (2, 3502485020853, 45652088840834880, 75), (2, 51922746603, 675951713356800, 81), (2, 5206076909397, 67688114696266560, 91), (2, 6184064845413, 80328411736038720, 99), (2, 66382245657, 861838434529920, 103), (2, 6704606811357, 87054131283938880, 103), (2, 6972764793813, 90518383814892480, 105), (2, 71640245313, 929433605865600, 111)] (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 sk_nil))))))))) 3 657249957 8449396416960 21 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 657249957 8449396416960 119 NB (by decide +kernel) rfl (by decide)))

private theorem near56 : Good 2 986532185457 12843175917275520 81 NB :=
  (chkN_sound [] sk_nil 2 986532185457 12843175917275520 81 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 1361164660947 17659366886253840 111 NB :=
  (chkN_sound [] sk_nil 2 1361164660947 17659366886253840 111 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 1585944146241 20549081467640832 129 NB :=
  (chkN_sound [] sk_nil 2 1585944146241 20549081467640832 129 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 1635895142973 21191240263504608 133 NB :=
  (chkN_sound [] sk_nil 2 1635895142973 21191240263504608 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 3 12487749183 160539698965944 21 NB :=
  (good_split (chkN_sound [(2, 986532185457, 12843175917275520, 81), (2, 1361164660947, 17659366886253840, 111), (2, 1585944146241, 20549081467640832, 129), (2, 1635895142973, 21191240263504608, 133)] (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil)))) 3 12487749183 160539698965944 21 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12487749183 160539698965944 137 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 2 68321799 896289564672 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 68321799 896289564672 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 68321799 896289564672 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 68321799 896289564672 3473 4623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 68321799 896289564672 4623 5583 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 68321799 896289564672 5583 6547 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 68321799 896289564672 6547 7475 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 68321799 896289564672 7475 NB (by decide +kernel) rfl (by decide))))))))

private theorem near62 : Good 2 6227776614969 81125549267618880 43 NB :=
  (chkN_sound [] sk_nil 2 6227776614969 81125549267618880 43 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 94768947 1232398151424 45 NB :=
  (chkN_sound [] sk_nil 2 94768947 1232398151424 45 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 175227783003 2279936580134400 45 NB :=
  (chkN_sound [] sk_nil 2 175227783003 2279936580134400 45 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 7534794669129 98037300954828096 45 NB :=
  (chkN_sound [] sk_nil 2 7534794669129 98037300954828096 45 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 4868479161 63216423358272 49 NB :=
  (chkN_sound [] sk_nil 2 4868479161 63216423358272 49 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 10754470466649 139646423632769856 49 NB :=
  (chkN_sound [] sk_nil 2 10754470466649 139646423632769856 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near68 : Good 3 2203929 28009048896 25 NB :=
  (good_split (chkN_sound [(2, 68321799, 896289564672, 33), (2, 6227776614969, 81125549267618880, 43), (2, 94768947, 1232398151424, 45), (2, 175227783003, 2279936580134400, 45), (2, 7534794669129, 98037300954828096, 45), (2, 4868479161, 63216423358272, 49), (2, 10754470466649, 139646423632769856, 49)] (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 sk_nil))))))) 3 2203929 28009048896 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2203929 28009048896 49 NB (by decide +kernel) rfl (by decide)))

private theorem near69 : Good 2 4058422853121 52565422334590080 61 NB :=
  (chkN_sound [] sk_nil 2 4058422853121 52565422334590080 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 3 1165878441 14844795914880 25 NB :=
  (good_split (chkN_sound [(2, 4058422853121, 52565422334590080, 61)] (sk_cons near69 sk_nil) 3 1165878441 14844795914880 25 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1165878441 14844795914880 65 NB (by decide +kernel) rfl (by decide)))

private theorem near71 : Good 3 26815204143 341431473085944 25 NB :=
  (chkN_sound [] sk_nil 3 26815204143 341431473085944 25 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 119491281 1540497689280 45 NB :=
  (chkN_sound [] sk_nil 2 119491281 1540497689280 45 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 220939378569 2849920725168000 45 NB :=
  (chkN_sound [] sk_nil 2 220939378569 2849920725168000 45 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 9500393278467 122546626193535120 45 NB :=
  (chkN_sound [] sk_nil 2 9500393278467 122546626193535120 45 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 6138517203 79020529197840 49 NB :=
  (chkN_sound [] sk_nil 2 6138517203 79020529197840 49 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 21926597265027 281568701526797520 55 NB :=
  (chkN_sound [] sk_nil 2 21926597265027 281568701526797520 55 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 9673236027 123975052675920 61 NB :=
  (chkN_sound [] sk_nil 2 9673236027 123975052675920 61 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 33672534609987 431559259043544720 61 NB :=
  (chkN_sound [] sk_nil 2 33672534609987 431559259043544720 61 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 186184089 2380769156160 69 NB :=
  (chkN_sound [] sk_nil 2 186184089 2380769156160 69 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 835780375521 10689653511158400 69 NB :=
  (chkN_sound [] sk_nil 2 835780375521 10689653511158400 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 2778867 35011311120 31 NB :=
  (good_split (chkN_sound [(2, 119491281, 1540497689280, 45), (2, 220939378569, 2849920725168000, 45), (2, 9500393278467, 122546626193535120, 45), (2, 6138517203, 79020529197840, 49), (2, 21926597265027, 281568701526797520, 55), (2, 9673236027, 123975052675920, 61), (2, 33672534609987, 431559259043544720, 61), (2, 186184089, 2380769156160, 69), (2, 835780375521, 10689653511158400, 69)] (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 sk_nil))))))))) 3 2778867 35011311120 31 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2778867 35011311120 69 NB (by decide +kernel) rfl (by decide)))

private theorem near82 : Good 3 2337027147 29479523963040 31 NB :=
  (chkN_sound [] sk_nil 3 2337027147 29479523963040 31 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 3 67773787263 854907361971864 31 NB :=
  (chkN_sound [] sk_nil 3 67773787263 854907361971864 31 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 10155592814913 130716401273104128 45 NB :=
  (chkN_sound [] sk_nil 2 10155592814913 130716401273104128 45 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 139614111 1792579129344 49 NB :=
  (chkN_sound [] sk_nil 2 139614111 1792579129344 49 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 6561863217 84288564477696 49 NB :=
  (chkN_sound [] sk_nil 2 6561863217 84288564477696 49 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 23438776386753 300339948295250688 55 NB :=
  (chkN_sound [] sk_nil 2 23438776386753 300339948295250688 55 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 175260267 2240723911680 61 NB :=
  (chkN_sound [] sk_nil 2 175260267 2240723911680 61 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 10340355753 132240056187648 61 NB :=
  (chkN_sound [] sk_nil 2 10340355753 132240056187648 61 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 610080989427 7802200660469760 61 NB :=
  (chkN_sound [] sk_nil 2 610080989427 7802200660469760 61 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 35994778376193 460329876313114368 61 NB :=
  (chkN_sound [] sk_nil 2 35994778376193 460329876313114368 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 3 2970513 37345398528 33 NB :=
  (good_split (chkN_sound [(2, 10155592814913, 130716401273104128, 45), (2, 139614111, 1792579129344, 49), (2, 6561863217, 84288564477696, 49), (2, 23438776386753, 300339948295250688, 55), (2, 175260267, 2240723911680, 61), (2, 10340355753, 132240056187648, 61), (2, 610080989427, 7802200660469760, 61), (2, 35994778376193, 460329876313114368, 61)] (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 sk_nil)))))))) 3 2970513 37345398528 33 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2970513 37345398528 65 NB (by decide +kernel) rfl (by decide)))

private theorem near93 : Good 3 92085903 1158874398072 33 NB :=
  (chkN_sound [] sk_nil 3 92085903 1158874398072 33 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 3 3545451 44347660752 39 NB :=
  (chkN_sound [] sk_nil 3 3545451 44347660752 39 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 3 4120389 51349922976 45 NB :=
  (chkN_sound [] sk_nil 3 4120389 51349922976 45 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 3 7618599261 94997357505600 45 NB :=
  (chkN_sound [] sk_nil 3 7618599261 94997357505600 45 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 3 327599768223 4084887539784504 45 NB :=
  (chkN_sound [] sk_nil 3 327599768223 4084887539784504 45 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 3 4503681 56018097792 49 NB :=
  (chkN_sound [] sk_nil 3 4503681 56018097792 49 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 3 211673007 2634017639928 49 NB :=
  (chkN_sound [] sk_nil 3 211673007 2634017639928 49 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 3 467585672463 5818600984698744 49 NB :=
  (chkN_sound [] sk_nil 3 467585672463 5818600984698744 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 4 95823 1167043704 17 NB :=
  (good_split (chkN_sound [(3, 27692847, 358282417128, 19), (3, 8003232783, 103564625336664, 19), (3, 1820637, 23340874080, 21), (3, 34592103, 444643651224, 21), (3, 657249957, 8449396416960, 21), (3, 12487749183, 160539698965944, 21), (3, 2203929, 28009048896, 25), (3, 1165878441, 14844795914880, 25), (3, 26815204143, 341431473085944, 25), (3, 2778867, 35011311120, 31), (3, 2337027147, 29479523963040, 31), (3, 67773787263, 854907361971864, 31)] (sk_cons near20 (sk_cons near29 (sk_cons near39 (sk_cons near45 (sk_cons near55 (sk_cons near60 (sk_cons near68 (sk_cons near70 (sk_cons near71 (sk_cons near81 (sk_cons near82 (sk_cons near83 sk_nil)))))))))))) 4 95823 1167043704 17 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 2970513, 37345398528, 33), (3, 92085903, 1158874398072, 33), (3, 3545451, 44347660752, 39), (3, 4120389, 51349922976, 45), (3, 7618599261, 94997357505600, 45), (3, 327599768223, 4084887539784504, 45), (3, 4503681, 56018097792, 49), (3, 211673007, 2634017639928, 49), (3, 467585672463, 5818600984698744, 49)] (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 sk_nil))))))))) 4 95823 1167043704 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 95823 1167043704 49 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 2 16793268219 220208749496928 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 16793268219 220208749496928 63 1623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 16793268219 220208749496928 1623 2595 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 16793268219 220208749496928 2595 NB (by decide +kernel) rfl (by decide))))

private theorem near103 : Good 2 1896538110831 24766380810356112 85 NB :=
  (chkN_sound [] sk_nil 2 1896538110831 24766380810356112 85 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 2180647173159 28453101487417584 91 NB :=
  (chkN_sound [] sk_nil 2 2180647173159 28453101487417584 91 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 2808329985279 36593721710755632 103 NB :=
  (chkN_sound [] sk_nil 2 2808329985279 36593721710755632 103 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 30007643211 390692942655840 111 NB :=
  (chkN_sound [] sk_nil 2 30007643211 390692942655840 111 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 34963033833 454624515090432 129 NB :=
  (chkN_sound [] sk_nil 2 34963033833 454624515090432 129 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 4724414359119 61420482339522192 133 NB :=
  (chkN_sound [] sk_nil 2 4724414359119 61420482339522192 133 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 41570221329 539866611669888 153 NB :=
  (chkN_sound [] sk_nil 2 41570221329 539866611669888 153 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 43222018203 561177135814752 159 NB :=
  (chkN_sound [] sk_nil 2 43222018203 561177135814752 159 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 44873815077 582487659959616 165 NB :=
  (chkN_sound [] sk_nil 2 44873815077 582487659959616 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 3 275299479 3551754024144 19 NB :=
  (good_split (chkN_sound [(2, 16793268219, 220208749496928, 63), (2, 1896538110831, 24766380810356112, 85), (2, 2180647173159, 28453101487417584, 91), (2, 2808329985279, 36593721710755632, 103), (2, 30007643211, 390692942655840, 111), (2, 34963033833, 454624515090432, 129), (2, 4724414359119, 61420482339522192, 133), (2, 41570221329, 539866611669888, 153), (2, 43222018203, 561177135814752, 159), (2, 44873815077, 582487659959616, 165)] (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 sk_nil)))))))))) 3 275299479 3551754024144 19 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 275299479 3551754024144 165 NB (by decide +kernel) rfl (by decide)))

private theorem near113 : Good 2 416528111727 5451942427061040 91 NB :=
  (chkN_sound [] sk_nil 2 416528111727 5451942427061040 91 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 510129934587 6663485188630160 111 NB :=
  (chkN_sound [] sk_nil 2 510129934587 6663485188630160 111 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 528850299159 6905793740943984 115 NB :=
  (chkN_sound [] sk_nil 2 528850299159 6905793740943984 115 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 734774309451 9571187816396048 159 NB :=
  (chkN_sound [] sk_nil 2 734774309451 9571187816396048 159 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 762854856309 9934650644866784 165 NB :=
  (chkN_sound [] sk_nil 2 762854856309 9934650644866784 165 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 837736314597 10903884854122080 181 NB :=
  (chkN_sound [] sk_nil 2 837736314597 10903884854122080 181 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 893897408313 11630810511063552 193 NB :=
  (chkN_sound [] sk_nil 2 893897408313 11630810511063552 193 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 903257590599 11751964787220464 195 NB :=
  (chkN_sound [] sk_nil 2 903257590599 11751964787220464 195 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 921977955171 11994273339534288 199 NB :=
  (chkN_sound [] sk_nil 2 921977955171 11994273339534288 199 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 931338137457 12115427615691200 201 NB :=
  (chkN_sound [] sk_nil 2 931338137457 12115427615691200 201 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 987499231173 12842353272632672 213 NB :=
  (chkN_sound [] sk_nil 2 987499231173 12842353272632672 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near124 : Good 3 4680091143 60577138078456 19 NB :=
  (good_split (chkN_sound [(2, 416528111727, 5451942427061040, 91), (2, 510129934587, 6663485188630160, 111), (2, 528850299159, 6905793740943984, 115)] (sk_cons near113 (sk_cons near114 (sk_cons near115 sk_nil))) 3 4680091143 60577138078456 19 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 734774309451, 9571187816396048, 159), (2, 762854856309, 9934650644866784, 165), (2, 837736314597, 10903884854122080, 181), (2, 893897408313, 11630810511063552, 193), (2, 903257590599, 11751964787220464, 195), (2, 921977955171, 11994273339534288, 199), (2, 931338137457, 12115427615691200, 201), (2, 987499231173, 12842353272632672, 213)] (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 sk_nil)))))))) 3 4680091143 60577138078456 129 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 2 14461319691 189426881287680 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 14461319691 189426881287680 49 1085 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14461319691 189426881287680 1085 NB (by decide +kernel) rfl (by decide)))

private theorem near126 : Good 2 18768946833 244676388329920 63 NB :=
  (chkN_sound [] sk_nil 2 18768946833 244676388329920 63 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 20615072751 268354748490880 69 NB :=
  (chkN_sound [] sk_nil 2 20615072751 268354748490880 69 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 21845823363 284140321931520 73 NB :=
  (chkN_sound [] sk_nil 2 21845823363 284140321931520 73 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 1551053458773 20177909250498080 73 NB :=
  (chkN_sound [] sk_nil 2 1551053458773 20177909250498080 73 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 22461198669 292033108651840 75 NB :=
  (chkN_sound [] sk_nil 2 22461198669 292033108651840 75 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 1639667502837 21322363324944480 75 NB :=
  (chkN_sound [] sk_nil 2 1639667502837 21322363324944480 75 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 24307324587 315711468812800 81 NB :=
  (chkN_sound [] sk_nil 2 24307324587 315711468812800 81 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 27384201117 355175402414400 91 NB :=
  (chkN_sound [] sk_nil 2 27384201117 355175402414400 91 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 2437193899413 31614557208241760 91 NB :=
  (chkN_sound [] sk_nil 2 2437193899413 31614557208241760 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 3 307687653 3946393360160 21 NB :=
  (good_split (chkN_sound [(2, 14461319691, 189426881287680, 49), (2, 18768946833, 244676388329920, 63), (2, 20615072751, 268354748490880, 69), (2, 21845823363, 284140321931520, 73), (2, 1551053458773, 20177909250498080, 73), (2, 22461198669, 292033108651840, 75), (2, 1639667502837, 21322363324944480, 75), (2, 24307324587, 315711468812800, 81), (2, 27384201117, 355175402414400, 91), (2, 2437193899413, 31614557208241760, 91)] (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 sk_nil)))))))))) 3 307687653 3946393360160 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 307687653 3946393360160 91 NB (by decide +kernel) rfl (by decide)))

private theorem near136 : Good 2 391686382269 5112157958751264 69 NB :=
  (chkN_sound [] sk_nil 2 391686382269 5112157958751264 69 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 426762774711 5563230719817552 75 NB :=
  (chkN_sound [] sk_nil 2 426762774711 5563230719817552 75 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 461839167153 6014303480883840 81 NB :=
  (chkN_sound [] sk_nil 2 461839167153 6014303480883840 81 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 590452606107 7668236938126896 103 NB :=
  (chkN_sound [] sk_nil 2 590452606107 7668236938126896 103 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 637221129363 8269667286215280 111 NB :=
  (chkN_sound [] sk_nil 2 637221129363 8269667286215280 111 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 765834568317 9923600743458336 133 NB :=
  (chkN_sound [] sk_nil 2 765834568317 9923600743458336 133 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 3 5846065407 75178793511048 21 NB :=
  (chkN_sound [(2, 391686382269, 5112157958751264, 69), (2, 426762774711, 5563230719817552, 75), (2, 461839167153, 6014303480883840, 81), (2, 590452606107, 7668236938126896, 103), (2, 637221129363, 8269667286215280, 111), (2, 765834568317, 9923600743458336, 133)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 sk_nil)))))) 3 5846065407 75178793511048 21 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 688685937849 8964627156939456 45 NB :=
  (chkN_sound [] sk_nil 2 688685937849 8964627156939456 45 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 17505808047 227312257545216 49 NB :=
  (chkN_sound [] sk_nil 2 17505808047 227312257545216 49 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 822772978209 10688411776657344 49 NB :=
  (chkN_sound [] sk_nil 2 822772978209 10688411776657344 49 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 21975376059 284140321931520 61 NB :=
  (chkN_sound [] sk_nil 2 21975376059 284140321931520 61 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 1296547187481 16769014665991872 61 NB :=
  (chkN_sound [] sk_nil 2 1296547187481 16769014665991872 61 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 22720304061 293611665995904 63 NB :=
  (chkN_sound [] sk_nil 2 22720304061 293611665995904 63 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 24955088067 322025698189056 69 NB :=
  (chkN_sound [] sk_nil 2 24955088067 322025698189056 69 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 1877591029041 24213491100597696 73 NB :=
  (chkN_sound [] sk_nil 2 1877591029041 24213491100597696 73 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 27189872073 350439730382208 75 NB :=
  (chkN_sound [] sk_nil 2 27189872073 350439730382208 75 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 1984860661329 25586835989933376 75 NB :=
  (chkN_sound [] sk_nil 2 1984860661329 25586835989933376 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 3 372464001 4735672032192 25 NB :=
  (good_split (chkN_sound [(2, 688685937849, 8964627156939456, 45), (2, 17505808047, 227312257545216, 49), (2, 822772978209, 10688411776657344, 49), (2, 21975376059, 284140321931520, 61), (2, 1296547187481, 16769014665991872, 61), (2, 22720304061, 293611665995904, 63), (2, 24955088067, 322025698189056, 69), (2, 1877591029041, 24213491100597696, 73), (2, 27189872073, 350439730382208, 75), (2, 1984860661329, 25586835989933376, 75)] (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 sk_nil)))))))))) 3 372464001 4735672032192 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 372464001 4735672032192 75 NB (by decide +kernel) rfl (by decide)))

private theorem near154 : Good 2 37338754978161 481854629275536000 45 NB :=
  (chkN_sound [] sk_nil 2 37338754978161 481854629275536000 45 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 22072540581 284140321931520 49 NB :=
  (chkN_sound [] sk_nil 2 22072540581 284140321931520 49 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 1037409407307 13360514720821680 49 NB :=
  (chkN_sound [] sk_nil 2 1037409407307 13360514720821680 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 3 469628523 5919590040240 31 NB :=
  (good_split (chkN_sound [(2, 37338754978161, 481854629275536000, 45), (2, 22072540581, 284140321931520, 49), (2, 1037409407307, 13360514720821680, 49)] (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil))) 3 469628523 5919590040240 31 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 469628523 5919590040240 59 NB (by decide +kernel) rfl (by decide)))

private theorem near158 : Good 3 394957587843 4984294813882080 31 NB :=
  (chkN_sound [] sk_nil 3 394957587843 4984294813882080 31 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 3 502016697 6314229376256 33 NB :=
  (chkN_sound [] sk_nil 3 502016697 6314229376256 33 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 3 15562517607 195938430331944 33 NB :=
  (chkN_sound [] sk_nil 3 15562517607 195938430331944 33 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 3 599181219 7498147384304 39 NB :=
  (chkN_sound [] sk_nil 3 599181219 7498147384304 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 4 16194087 197319668008 17 NB :=
  (good_split (chkN_sound [(3, 275299479, 3551754024144, 19), (3, 4680091143, 60577138078456, 19), (3, 307687653, 3946393360160, 21), (3, 5846065407, 75178793511048, 21), (3, 372464001, 4735672032192, 25), (3, 469628523, 5919590040240, 31), (3, 394957587843, 4984294813882080, 31), (3, 502016697, 6314229376256, 33), (3, 15562517607, 195938430331944, 33), (3, 599181219, 7498147384304, 39)] (sk_cons near112 (sk_cons near124 (sk_cons near135 (sk_cons near142 (sk_cons near153 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 sk_nil)))))))))) 4 16194087 197319668008 17 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 16194087 197319668008 39 NB (by decide +kernel) rfl (by decide)))

private theorem near163 : Good 2 4107937855203 53355381080614400 81 NB :=
  (chkN_sound [] sk_nil 2 4107937855203 53355381080614400 81 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 5251920549057 68028110877783360 103 NB :=
  (chkN_sound [] sk_nil 2 5251920549057 68028110877783360 103 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 5667914255913 73363648985844800 111 NB :=
  (chkN_sound [] sk_nil 2 5667914255913 73363648985844800 111 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 3 51999213357 666942263507680 21 NB :=
  (chkN_sound [(2, 4107937855203, 53355381080614400, 81), (2, 5251920549057, 68028110877783360, 103), (2, 5667914255913, 73363648985844800, 111)] (sk_cons near163 (sk_cons near164 (sk_cons near165 sk_nil))) 3 51999213357 666942263507680 21 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 3 62946416169 800330716209216 25 NB :=
  (chkN_sound [] sk_nil 3 62946416169 800330716209216 25 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 3 79367220387 1000413395261520 31 NB :=
  (chkN_sound [] sk_nil 3 79367220387 1000413395261520 31 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 4 2736800703 33347113175384 17 NB :=
  (chkN_sound [(3, 51999213357, 666942263507680, 21), (3, 62946416169, 800330716209216, 25), (3, 79367220387, 1000413395261520, 31)] (sk_cons near166 (sk_cons near167 (sk_cons near168 sk_nil))) 4 2736800703 33347113175384 17 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 4 462519318807 5635662215921928 17 NB :=
  (chkN_sound [] sk_nil 4 462519318807 5635662215921928 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 2 34954026471 458466116854176 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 34954026471 458466116854176 43 1763 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 34954026471 458466116854176 1763 NB (by decide +kernel) rfl (by decide)))

private theorem near172 : Good 2 894124413 11707782438528 45 NB :=
  (chkN_sound [] sk_nil 2 894124413 11707782438528 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 3 20793591 266085964512 33 NB :=
  (good_split (chkN_sound [(2, 34954026471, 458466116854176, 43), (2, 894124413, 11707782438528, 45)] (sk_cons near171 (sk_cons near172 sk_nil)) 3 20793591 266085964512 33 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20793591 266085964512 69 NB (by decide +kernel) rfl (by decide)))

private theorem near174 : Good 3 24818157 315977082858 39 NB :=
  (chkN_sound [] sk_nil 3 24818157 315977082858 39 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 3 1127549241 14327066151693 43 NB :=
  (chkN_sound [] sk_nil 3 1127549241 14327066151693 43 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 3 53330194827 676856172227400 45 NB :=
  (chkN_sound [] sk_nil 3 53330194827 676856172227400 45 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 3 1481711049 18767375684487 49 NB :=
  (chkN_sound [] sk_nil 3 1481711049 18767375684487 49 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 3 2334919041 29444075010531 61 NB :=
  (chkN_sound [] sk_nil 3 2334919041 29444075010531 61 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 4 670761 8315186391 17 NB :=
  (chkN_sound [(3, 20793591, 266085964512, 33), (3, 24818157, 315977082858, 39), (3, 1127549241, 14327066151693, 43), (3, 53330194827, 676856172227400, 45), (3, 1481711049, 18767375684487, 49), (3, 2334919041, 29444075010531, 61)] (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 sk_nil)))))) 4 670761 8315186391 17 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 205972592553 2699333058349440 81 NB :=
  (chkN_sound [] sk_nil 2 205972592553 2699333058349440 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 3 2607248007 33741663229368 25 NB :=
  (good_split (chkN_sound [(2, 205972592553, 2699333058349440, 81)] (sk_cons near180 sk_nil) 3 2607248007 33741663229368 25 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2607248007 33741663229368 133 NB (by decide +kernel) rfl (by decide)))

private theorem near182 : Good 3 3287399661 42177079036710 31 NB :=
  (chkN_sound [] sk_nil 3 3287399661 42177079036710 31 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 151107025797 1979510909456256 45 NB :=
  (chkN_sound [] sk_nil 2 151107025797 1979510909456256 45 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 256530532167 3329177438630976 75 NB :=
  (chkN_sound [] sk_nil 2 256530532167 3329177438630976 75 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 277615233441 3599110744465920 81 NB :=
  (chkN_sound [] sk_nil 2 277615233441 3599110744465920 81 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 354925804779 4588866199194048 103 NB :=
  (chkN_sound [] sk_nil 2 354925804779 4588866199194048 103 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 383038739811 4948777273640640 111 NB :=
  (chkN_sound [] sk_nil 2 383038739811 4948777273640640 111 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 397095207327 5128732810863936 115 NB :=
  (chkN_sound [] sk_nil 2 397095207327 5128732810863936 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 3 3514116879 44988884305824 33 NB :=
  (good_split (chkN_sound [(2, 151107025797, 1979510909456256, 45), (2, 256530532167, 3329177438630976, 75), (2, 277615233441, 3599110744465920, 81), (2, 354925804779, 4588866199194048, 103), (2, 383038739811, 4948777273640640, 111), (2, 397095207327, 5128732810863936, 115)] (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 sk_nil)))))) 3 3514116879 44988884305824 33 121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3514116879 44988884305824 121 NB (by decide +kernel) rfl (by decide)))

private theorem near190 : Good 3 4194268533 53424300113166 39 NB :=
  (chkN_sound [] sk_nil 3 4194268533 53424300113166 39 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 3 4874420187 61859715920508 45 NB :=
  (chkN_sound [] sk_nil 3 4874420187 61859715920508 45 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 3 5327854623 67483326458736 49 NB :=
  (chkN_sound [] sk_nil 3 5327854623 67483326458736 49 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 3 6688157931 84354158073420 61 NB :=
  (chkN_sound [] sk_nil 3 6688157931 84354158073420 61 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 3 394601317929 4978301228966337 61 NB :=
  (chkN_sound [] sk_nil 3 394601317929 4978301228966337 61 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 3 6914875149 87165963342534 63 NB :=
  (chkN_sound [] sk_nil 3 6914875149 87165963342534 63 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 4 113358609 1405902634557 17 NB :=
  (chkN_sound [(3, 2607248007, 33741663229368, 25), (3, 3287399661, 42177079036710, 31), (3, 3514116879, 44988884305824, 33), (3, 4194268533, 53424300113166, 39), (3, 4874420187, 61859715920508, 45), (3, 5327854623, 67483326458736, 49), (3, 6688157931, 84354158073420, 61), (3, 394601317929, 4978301228966337, 61), (3, 6914875149, 87165963342534, 63)] (sk_cons near181 (sk_cons near182 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 sk_nil))))))))) 4 113358609 1405902634557 17 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 4 19157604921 237598181374611 17 NB :=
  (chkN_sound [] sk_nil 4 19157604921 237598181374611 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 2 29528911503 387458509728000 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 29528911503 387458509728000 333 2053 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29528911503 387458509728000 2053 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near199 : Good 2 30956290911 406131208992000 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 30956290911 406131208992000 349 2069 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30956290911 406131208992000 2069 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near200 : Good 2 31491558189 413133471216000 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 31491558189 413133471216000 355 2075 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 31491558189 413133471216000 2075 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near201 : Good 2 32205247893 422469820848000 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 32205247893 422469820848000 363 2083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32205247893 422469820848000 2083 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near202 : Good 2 32740515171 429472083072000 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 32740515171 429472083072000 369 2089 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32740515171 429472083072000 2089 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 2 33275782449 436474345296000 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 33275782449 436474345296000 375 2095 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33275782449 436474345296000 2095 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near204 : Good 2 34167894579 448144782336000 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 34167894579 448144782336000 385 2105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 34167894579 448144782336000 2105 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near205 : Good 2 35416851561 464483394192000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 35416851561 464483394192000 399 1935 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35416851561 464483394192000 1935 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near206 : Good 2 35773696413 469151569008000 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 35773696413 469151569008000 403 1943 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35773696413 469151569008000 1943 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 2 36487386117 478487918640000 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 36487386117 478487918640000 411 1831 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36487386117 478487918640000 1831 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near208 : Good 2 37557920673 492492443088000 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 37557920673 492492443088000 423 1719 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37557920673 492492443088000 1719 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 2 38985300081 511165142352000 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 38985300081 511165142352000 439 1761 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38985300081 511165142352000 1761 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near210 : Good 2 39163722507 513499229760000 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 39163722507 513499229760000 441 1621 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39163722507 513499229760000 1621 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near211 : Good 2 39520567359 518167404576000 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 39520567359 518167404576000 445 1745 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39520567359 518167404576000 1745 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near212 : Good 2 40769524341 534506016432000 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 40769524341 534506016432000 459 1573 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40769524341 534506016432000 1573 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near213 : Good 2 41304791619 541508278656000 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 41304791619 541508278656000 465 1551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41304791619 541508278656000 1551 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near214 : Good 2 42732171027 560180977920000 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 42732171027 560180977920000 481 1661 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42732171027 560180977920000 1661 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 2 43445860731 569517327552000 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 43445860731 569517327552000 489 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 43445860731 569517327552000 1501 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near216 : Good 2 43802705583 574185502368000 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 43802705583 574185502368000 493 1637 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 43802705583 574185502368000 1637 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 2 44516395287 583521852000000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 44516395287 583521852000000 501 1489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 44516395287 583521852000000 1489 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 2 45408507417 595192289040000 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 45408507417 595192289040000 511 1655 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45408507417 595192289040000 1655 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 2 46657464399 611530900896000 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 46657464399 611530900896000 525 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 46657464399 611530900896000 1453 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 2 47014309251 616199075712000 529 NB :=
  (good_split (chkN_sound [] sk_nil 2 47014309251 616199075712000 529 1649 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47014309251 616199075712000 1649 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 2 47192731677 618533163120000 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 47192731677 618533163120000 531 1471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47192731677 618533163120000 1471 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near222 : Good 2 48263266233 632537687568000 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 48263266233 632537687568000 543 1435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 48263266233 632537687568000 1435 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near223 : Good 2 48798533511 639539949792000 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 48798533511 639539949792000 549 1435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 48798533511 639539949792000 1435 NB (by decide +kernel) rfl (by decide)))

private theorem near224 : Good 2 49155378363 644208124608000 553 NB :=
  (chkN_sound [] sk_nil 2 49155378363 644208124608000 553 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 50225912919 658212649056000 565 NB :=
  (chkN_sound [] sk_nil 2 50225912919 658212649056000 565 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near226 : Good 2 51474869901 674551260912000 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 51474869901 674551260912000 579 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 51474869901 674551260912000 1449 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near227 : Good 2 52545404457 688555785360000 591 NB :=
  (good_split (chkN_sound [] sk_nil 2 52545404457 688555785360000 591 1435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 52545404457 688555785360000 1435 NB (by decide +kernel) rfl (by decide)))

private theorem near228 : Good 2 53437516587 700226222400000 601 NB :=
  (chkN_sound [] sk_nil 2 53437516587 700226222400000 601 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near229 : Good 2 54686473569 716564834256000 615 NB :=
  (good_split (chkN_sound [] sk_nil 2 54686473569 716564834256000 615 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54686473569 716564834256000 1389 NB (by decide +kernel) rfl (by decide)))

private theorem near230 : Good 2 55043318421 721233009072000 619 NB :=
  (chkN_sound [] sk_nil 2 55043318421 721233009072000 619 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 55221740847 723567096480000 621 NB :=
  (chkN_sound [] sk_nil 2 55221740847 723567096480000 621 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 56292275403 737571620928000 633 NB :=
  (chkN_sound [] sk_nil 2 56292275403 737571620928000 633 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 57184387533 749242057968000 643 NB :=
  (chkN_sound [] sk_nil 2 57184387533 749242057968000 643 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 58254922089 763246582416000 655 NB :=
  (chkN_sound [] sk_nil 2 58254922089 763246582416000 655 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 58790189367 770248844640000 661 NB :=
  (chkN_sound [] sk_nil 2 58790189367 770248844640000 661 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 58968611793 772582932048000 663 NB :=
  (chkN_sound [] sk_nil 2 58968611793 772582932048000 663 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 59503879071 779585194272000 669 NB :=
  (chkN_sound [] sk_nil 2 59503879071 779585194272000 669 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 60039146349 786587456496000 675 NB :=
  (chkN_sound [] sk_nil 2 60039146349 786587456496000 675 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 60395991201 791255631312000 679 NB :=
  (chkN_sound [] sk_nil 2 60395991201 791255631312000 679 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 61644948183 807594243168000 693 NB :=
  (chkN_sound [] sk_nil 2 61644948183 807594243168000 693 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 62180215461 814596505392000 699 NB :=
  (chkN_sound [] sk_nil 2 62180215461 814596505392000 699 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 62715482739 821598767616000 705 NB :=
  (chkN_sound [] sk_nil 2 62715482739 821598767616000 705 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 63250750017 828601029840000 711 NB :=
  (chkN_sound [] sk_nil 2 63250750017 828601029840000 711 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 65391819129 856610078736000 735 NB :=
  (chkN_sound [] sk_nil 2 65391819129 856610078736000 735 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 65927086407 863612340960000 741 NB :=
  (chkN_sound [] sk_nil 2 65927086407 863612340960000 741 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 66997620963 877616865408000 753 NB :=
  (chkN_sound [] sk_nil 2 66997620963 877616865408000 753 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 67532888241 884619127632000 759 NB :=
  (chkN_sound [] sk_nil 2 67532888241 884619127632000 759 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 71279759187 933634963200000 801 NB :=
  (chkN_sound [] sk_nil 2 71279759187 933634963200000 801 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 72885561021 954641749872000 819 NB :=
  (chkN_sound [] sk_nil 2 72885561021 954641749872000 819 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 73242405873 959309924688000 823 NB :=
  (chkN_sound [] sk_nil 2 73242405873 959309924688000 823 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 73420828299 961644012096000 825 NB :=
  (chkN_sound [] sk_nil 2 73420828299 961644012096000 825 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 73956095577 968646274320000 831 NB :=
  (chkN_sound [] sk_nil 2 73956095577 968646274320000 831 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 75026630133 982650798768000 843 NB :=
  (chkN_sound [] sk_nil 2 75026630133 982650798768000 843 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 75918742263 994321235808000 853 NB :=
  (chkN_sound [] sk_nil 2 75918742263 994321235808000 853 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 76632431967 1003657585440000 861 NB :=
  (chkN_sound [] sk_nil 2 76632431967 1003657585440000 861 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 78238233801 1024664372112000 879 NB :=
  (chkN_sound [] sk_nil 2 78238233801 1024664372112000 879 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 79130345931 1036334809152000 889 NB :=
  (chkN_sound [] sk_nil 2 79130345931 1036334809152000 889 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near258 : Good 3 89211213 1167043704000 21 NB :=
  (good_split (chkN_sound [(2, 29528911503, 387458509728000, 333), (2, 30956290911, 406131208992000, 349), (2, 31491558189, 413133471216000, 355), (2, 32205247893, 422469820848000, 363), (2, 32740515171, 429472083072000, 369), (2, 33275782449, 436474345296000, 375), (2, 34167894579, 448144782336000, 385), (2, 35416851561, 464483394192000, 399), (2, 35773696413, 469151569008000, 403), (2, 36487386117, 478487918640000, 411)] (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 sk_nil)))))))))) 3 89211213 1167043704000 21 411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 37557920673, 492492443088000, 423), (2, 38985300081, 511165142352000, 439), (2, 39163722507, 513499229760000, 441), (2, 39520567359, 518167404576000, 445), (2, 40769524341, 534506016432000, 459), (2, 41304791619, 541508278656000, 465), (2, 42732171027, 560180977920000, 481), (2, 43445860731, 569517327552000, 489), (2, 43802705583, 574185502368000, 493), (2, 44516395287, 583521852000000, 501)] (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 sk_nil)))))))))) 3 89211213 1167043704000 411 501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 45408507417, 595192289040000, 511), (2, 46657464399, 611530900896000, 525), (2, 47014309251, 616199075712000, 529), (2, 47192731677, 618533163120000, 531), (2, 48263266233, 632537687568000, 543), (2, 48798533511, 639539949792000, 549), (2, 49155378363, 644208124608000, 553), (2, 50225912919, 658212649056000, 565), (2, 51474869901, 674551260912000, 579), (2, 52545404457, 688555785360000, 591)] (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 sk_nil)))))))))) 3 89211213 1167043704000 501 591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 53437516587, 700226222400000, 601), (2, 54686473569, 716564834256000, 615), (2, 55043318421, 721233009072000, 619), (2, 55221740847, 723567096480000, 621), (2, 56292275403, 737571620928000, 633), (2, 57184387533, 749242057968000, 643), (2, 58254922089, 763246582416000, 655), (2, 58790189367, 770248844640000, 661), (2, 58968611793, 772582932048000, 663), (2, 59503879071, 779585194272000, 669)] (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 sk_nil)))))))))) 3 89211213 1167043704000 591 669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 60039146349, 786587456496000, 675), (2, 60395991201, 791255631312000, 679), (2, 61644948183, 807594243168000, 693), (2, 62180215461, 814596505392000, 699), (2, 62715482739, 821598767616000, 705), (2, 63250750017, 828601029840000, 711), (2, 65391819129, 856610078736000, 735), (2, 65927086407, 863612340960000, 741), (2, 66997620963, 877616865408000, 753), (2, 67532888241, 884619127632000, 759)] (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 sk_nil)))))))))) 3 89211213 1167043704000 669 759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 71279759187, 933634963200000, 801), (2, 72885561021, 954641749872000, 819), (2, 73242405873, 959309924688000, 823), (2, 73420828299, 961644012096000, 825), (2, 73956095577, 968646274320000, 831), (2, 75026630133, 982650798768000, 843), (2, 75918742263, 994321235808000, 853), (2, 76632431967, 1003657585440000, 861), (2, 78238233801, 1024664372112000, 879), (2, 79130345931, 1036334809152000, 889)] (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 sk_nil)))))))))) 3 89211213 1167043704000 759 889 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 89211213 1167043704000 889 NB (by decide +kernel) rfl (by decide))))))))

private theorem near259 : Good 2 11771184789 154049768928000 111 NB :=
  (chkN_sound [] sk_nil 2 11771184789 154049768928000 111 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 16306870671 212868771609600 153 NB :=
  (chkN_sound [] sk_nil 2 16306870671 212868771609600 153 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 16954825797 221271486278400 159 NB :=
  (chkN_sound [] sk_nil 2 16954825797 221271486278400 159 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 17602780923 229674200947200 165 NB :=
  (chkN_sound [] sk_nil 2 17602780923 229674200947200 165 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 20842556553 271687774291200 195 NB :=
  (chkN_sound [] sk_nil 2 20842556553 271687774291200 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 3 107992521 1400452444800 25 NB :=
  (good_split (chkN_sound [(2, 11771184789, 154049768928000, 111), (2, 16306870671, 212868771609600, 153), (2, 16954825797, 221271486278400, 159), (2, 17602780923, 229674200947200, 165), (2, 20842556553, 271687774291200, 195)] (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil))))) 3 107992521 1400452444800 25 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 107992521 1400452444800 199 NB (by decide +kernel) rfl (by decide)))

private theorem near265 : Good 2 9940007259 129541851144000 75 NB :=
  (chkN_sound [] sk_nil 2 9940007259 129541851144000 75 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 10756994157 140045244480000 81 NB :=
  (chkN_sound [] sk_nil 2 10756994157 140045244480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 938037123387 12206693621988000 85 NB :=
  (chkN_sound [] sk_nil 2 938037123387 12206693621988000 85 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 1078558869843 14023780669116000 91 NB :=
  (chkN_sound [] sk_nil 2 1078558869843 14023780669116000 91 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 1389013891083 18036076923468000 103 NB :=
  (chkN_sound [] sk_nil 2 1389013891083 18036076923468000 103 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 14841928647 192562211160000 111 NB :=
  (chkN_sound [] sk_nil 2 14841928647 192562211160000 111 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 2336718692763 30272530159908000 133 NB :=
  (chkN_sound [] sk_nil 2 2336718692763 30272530159908000 133 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 3 136164483 1750565556000 31 NB :=
  (chkN_sound [(2, 9940007259, 129541851144000, 75), (2, 10756994157, 140045244480000, 81), (2, 938037123387, 12206693621988000, 85), (2, 1078558869843, 14023780669116000, 91), (2, 1389013891083, 18036076923468000, 103), (2, 14841928647, 192562211160000, 111), (2, 2336718692763, 30272530159908000, 133)] (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 sk_nil))))))) 3 136164483 1750565556000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 2 6841091439 89628956467200 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 6841091439 89628956467200 49 1277 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6841091439 89628956467200 1277 NB (by decide +kernel) rfl (by decide)))

private theorem near274 : Good 2 9752194179 126974354995200 69 NB :=
  (chkN_sound [] sk_nil 2 9752194179 126974354995200 69 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 1152942240177 14958699380390400 91 NB :=
  (chkN_sound [] sk_nil 2 1152942240177 14958699380390400 91 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 1369528284033 17752135190284800 99 NB :=
  (chkN_sound [] sk_nil 2 1369528284033 17752135190284800 99 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 14701068837 190461532492800 103 NB :=
  (chkN_sound [] sk_nil 2 14701068837 190461532492800 103 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 1484807952537 19238482051699200 103 NB :=
  (chkN_sound [] sk_nil 2 1484807952537 19238482051699200 103 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 1544194448433 20004062721523200 105 NB :=
  (chkN_sound [] sk_nil 2 1544194448433 20004062721523200 105 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 15865509933 205399691904000 111 NB :=
  (chkN_sound [] sk_nil 2 15865509933 205399691904000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near281 : Good 3 145555137 1867269926400 33 NB :=
  (good_split (chkN_sound [(2, 6841091439, 89628956467200, 49), (2, 9752194179, 126974354995200, 69)] (sk_cons near273 (sk_cons near274 sk_nil)) 3 145555137 1867269926400 33 69 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1152942240177, 14958699380390400, 91), (2, 1369528284033, 17752135190284800, 99), (2, 14701068837, 190461532492800, 103), (2, 1484807952537, 19238482051699200, 103), (2, 1544194448433, 20004062721523200, 105), (2, 15865509933, 205399691904000, 111)] (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 sk_nil)))))) 3 145555137 1867269926400 69 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 145555137 1867269926400 125 NB (by decide +kernel) rfl (by decide))))

private theorem near282 : Good 3 4512209247 57943719903600 33 NB :=
  (chkN_sound [] sk_nil 3 4512209247 57943719903600 33 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 292035253419 3820550973784800 43 NB :=
  (chkN_sound [] sk_nil 2 292035253419 3820550973784800 43 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 8165173653 106434385804800 49 NB :=
  (chkN_sound [] sk_nil 2 8165173653 106434385804800 49 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 604744031619 7851753336141600 61 NB :=
  (chkN_sound [] sk_nil 2 604744031619 7851753336141600 61 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 11639715633 150782046556800 69 NB :=
  (chkN_sound [] sk_nil 2 11639715633 150782046556800 69 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 875758306059 11337479471248800 73 NB :=
  (chkN_sound [] sk_nil 2 875758306059 11337479471248800 73 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 925791710571 11980520552152800 75 NB :=
  (chkN_sound [] sk_nil 2 925791710571 11980520552152800 75 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 13724440821 177390643008000 81 NB :=
  (chkN_sound [] sk_nil 2 13724440821 177390643008000 81 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 1196805985011 15461811921184800 85 NB :=
  (chkN_sound [] sk_nil 2 1196805985011 15461811921184800 85 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 1376092351179 17763455514213600 91 NB :=
  (chkN_sound [] sk_nil 2 1376092351179 17763455514213600 91 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 17546436999 226173069835200 103 NB :=
  (chkN_sound [] sk_nil 2 17546436999 226173069835200 103 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 1772190136899 22845697436392800 103 NB :=
  (chkN_sound [] sk_nil 2 1772190136899 22845697436392800 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 3 173727099 2217383037600 39 NB :=
  (good_split (chkN_sound [(2, 292035253419, 3820550973784800, 43), (2, 8165173653, 106434385804800, 49), (2, 604744031619, 7851753336141600, 61), (2, 11639715633, 150782046556800, 69), (2, 875758306059, 11337479471248800, 73), (2, 925791710571, 11980520552152800, 75), (2, 13724440821, 177390643008000, 81), (2, 1196805985011, 15461811921184800, 85), (2, 1376092351179, 17763455514213600, 91), (2, 17546436999, 226173069835200, 103), (2, 1772190136899, 22845697436392800, 103)] (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 sk_nil))))))))))) 3 173727099 2217383037600 39 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 173727099 2217383037600 103 NB (by decide +kernel) rfl (by decide)))

private theorem near295 : Good 3 7892844687 100540815099600 43 NB :=
  (chkN_sound [] sk_nil 3 7892844687 100540815099600 43 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 3 201899061 2567496148800 45 NB :=
  (chkN_sound [] sk_nil 3 201899061 2567496148800 45 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 3 373311363789 4749867875280000 45 NB :=
  (chkN_sound [] sk_nil 3 373311363789 4749867875280000 45 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 3 220680369 2800904889600 49 NB :=
  (chkN_sound [] sk_nil 3 220680369 2800904889600 49 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 3 10371977343 131700881996400 49 NB :=
  (chkN_sound [] sk_nil 3 10371977343 131700881996400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near300 : Good 4 4695327 58352185200 17 NB :=
  (good_split (chkN_sound [(3, 89211213, 1167043704000, 21), (3, 107992521, 1400452444800, 25), (3, 136164483, 1750565556000, 31), (3, 145555137, 1867269926400, 33), (3, 4512209247, 57943719903600, 33), (3, 173727099, 2217383037600, 39), (3, 7892844687, 100540815099600, 43), (3, 201899061, 2567496148800, 45), (3, 373311363789, 4749867875280000, 45), (3, 220680369, 2800904889600, 49), (3, 10371977343, 131700881996400, 49)] (sk_cons near258 (sk_cons near264 (sk_cons near272 (sk_cons near281 (sk_cons near282 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 sk_nil))))))))))) 4 4695327 58352185200 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4695327 58352185200 49 NB (by decide +kernel) rfl (by decide)))

private theorem near301 : Good 3 18250736049 236783601609600 25 NB :=
  (chkN_sound [] sk_nil 3 18250736049 236783601609600 25 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 1817932012533 23678360160960000 81 NB :=
  (chkN_sound [] sk_nil 2 1817932012533 23678360160960000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near303 : Good 3 23011797627 295979502012000 31 NB :=
  (good_split (chkN_sound [(2, 1817932012533, 23678360160960000, 81)] (sk_cons near302 sk_nil) 3 23011797627 295979502012000 31 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 23011797627 295979502012000 109 NB (by decide +kernel) rfl (by decide)))

private theorem near304 : Good 2 1795713725169 23362648692147200 75 NB :=
  (chkN_sound [] sk_nil 2 1795713725169 23362648692147200 75 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 1943306634087 25256917505024000 81 NB :=
  (chkN_sound [] sk_nil 2 1943306634087 25256917505024000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near306 : Good 3 24598818153 315711468812800 33 NB :=
  (good_split (chkN_sound [(2, 1795713725169, 23362648692147200, 75), (2, 1943306634087, 25256917505024000, 81)] (sk_cons near304 (sk_cons near305 sk_nil)) 3 24598818153 315711468812800 33 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24598818153 315711468812800 99 NB (by decide +kernel) rfl (by decide)))

private theorem near307 : Good 2 1967111941977 25493701106633600 69 NB :=
  (chkN_sound [] sk_nil 2 1967111941977 25493701106633600 69 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 2319430498749 29992589537216000 81 NB :=
  (chkN_sound [] sk_nil 2 2319430498749 29992589537216000 81 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 2613029296059 33741663229368000 91 NB :=
  (chkN_sound [] sk_nil 2 2613029296059 33741663229368000 91 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 2965347852831 38240551659950400 103 NB :=
  (chkN_sound [] sk_nil 2 2965347852831 38240551659950400 103 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 3 29359879731 374907369215200 39 NB :=
  (chkN_sound [(2, 1967111941977, 25493701106633600, 69), (2, 2319430498749, 29992589537216000, 81), (2, 2613029296059, 33741663229368000, 91), (2, 2965347852831, 38240551659950400, 103)] (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 sk_nil)))) 3 29359879731 374907369215200 39 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 3 34120941309 434103269617600 45 NB :=
  (chkN_sound [] sk_nil 3 34120941309 434103269617600 45 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 4 793510263 9865983400400 17 NB :=
  (chkN_sound [(3, 18250736049, 236783601609600, 25), (3, 23011797627, 295979502012000, 31), (3, 24598818153, 315711468812800, 33), (3, 29359879731, 374907369215200, 39), (3, 34120941309, 434103269617600, 45)] (sk_cons near301 (sk_cons near303 (sk_cons near306 (sk_cons near311 (sk_cons near312 sk_nil))))) 4 793510263 9865983400400 17 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 4 134103234447 1667355658769200 17 NB :=
  (chkN_sound [] sk_nil 4 134103234447 1667355658769200 17 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 250415874891 3285233861978520 403 NB :=
  (chkN_sound [] sk_nil 2 250415874891 3285233861978520 403 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 255411702819 3350611650276600 411 NB :=
  (chkN_sound [] sk_nil 2 255411702819 3350611650276600 411 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 262905444711 3448678332723720 423 NB :=
  (chkN_sound [] sk_nil 2 262905444711 3448678332723720 423 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 272897100567 3579433909319880 439 NB :=
  (chkN_sound [] sk_nil 2 272897100567 3579433909319880 439 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 274146057549 3595778356394400 441 NB :=
  (chkN_sound [] sk_nil 2 274146057549 3595778356394400 441 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 276643971513 3628467250543440 445 NB :=
  (chkN_sound [] sk_nil 2 276643971513 3628467250543440 445 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 285386670387 3742878380065080 459 NB :=
  (chkN_sound [] sk_nil 2 285386670387 3742878380065080 459 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 289133541333 3791911721288640 465 NB :=
  (chkN_sound [] sk_nil 2 289133541333 3791911721288640 465 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 299125197189 3922667297884800 481 NB :=
  (chkN_sound [] sk_nil 2 299125197189 3922667297884800 481 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 304121025117 3988045086182880 489 NB :=
  (chkN_sound [] sk_nil 2 304121025117 3988045086182880 489 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 367817831199 4821611886983400 591 NB :=
  (chkN_sound [] sk_nil 2 367817831199 4821611886983400 591 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 374062616109 4903334122356000 601 NB :=
  (chkN_sound [] sk_nil 2 374062616109 4903334122356000 601 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 382805314983 5017745251877640 615 NB :=
  (chkN_sound [] sk_nil 2 382805314983 5017745251877640 615 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 385303228947 5050434146026680 619 NB :=
  (chkN_sound [] sk_nil 2 385303228947 5050434146026680 619 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 386552185929 5066778593101200 621 NB :=
  (chkN_sound [] sk_nil 2 386552185929 5066778593101200 621 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near330 : Good 3 624478491 8172223537260 21 NB :=
  (good_split (chkN_sound [(2, 250415874891, 3285233861978520, 403), (2, 255411702819, 3350611650276600, 411), (2, 262905444711, 3448678332723720, 423), (2, 272897100567, 3579433909319880, 439), (2, 274146057549, 3595778356394400, 441), (2, 276643971513, 3628467250543440, 445), (2, 285386670387, 3742878380065080, 459), (2, 289133541333, 3791911721288640, 465), (2, 299125197189, 3922667297884800, 481), (2, 304121025117, 3988045086182880, 489)] (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 sk_nil)))))))))) 3 624478491 8172223537260 21 489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 367817831199, 4821611886983400, 591), (2, 374062616109, 4903334122356000, 601), (2, 382805314983, 5017745251877640, 615), (2, 385303228947, 5050434146026680, 619), (2, 386552185929, 5066778593101200, 621)] (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 sk_nil))))) 3 624478491 8172223537260 489 621 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 624478491 8172223537260 621 NB (by decide +kernel) rfl (by decide))))

private theorem near331 : Good 2 82398293523 1078733506918320 111 NB :=
  (chkN_sound [] sk_nil 2 82398293523 1078733506918320 111 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 123219466461 1608293592132768 165 NB :=
  (chkN_sound [] sk_nil 2 123219466461 1608293592132768 165 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 145897895871 1902493639474128 195 NB :=
  (chkN_sound [] sk_nil 2 145897895871 1902493639474128 195 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 150433581753 1961333648942400 201 NB :=
  (chkN_sound [] sk_nil 2 150433581753 1961333648942400 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 3 755947647 9806668244712 25 NB :=
  (good_split (chkN_sound [(2, 82398293523, 1078733506918320, 111), (2, 123219466461, 1608293592132768, 165), (2, 145897895871, 1902493639474128, 195), (2, 150433581753, 1961333648942400, 201)] (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 sk_nil)))) 3 755947647 9806668244712 25 207 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 755947647 9806668244712 207 NB (by decide +kernel) rfl (by decide)))

private theorem near336 : Good 2 103893500529 1348416883647900 111 NB :=
  (chkN_sound [] sk_nil 2 103893500529 1348416883647900 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near337 : Good 3 953151381 12258335305890 31 NB :=
  (good_split (chkN_sound [(2, 103893500529, 1348416883647900, 111)] (sk_cons near336 sk_nil) 3 953151381 12258335305890 31 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 953151381 12258335305890 137 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near338 : Good 2 47887640073 627626767661568 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 47887640073 627626767661568 49 1371 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47887640073 627626767661568 1371 NB (by decide +kernel) rfl (by decide)))

private theorem near339 : Good 2 74378675007 967591266811584 75 NB :=
  (chkN_sound [] sk_nil 2 74378675007 967591266811584 75 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 80491990761 1046044612769280 81 NB :=
  (chkN_sound [] sk_nil 2 80491990761 1046044612769280 81 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 7019105371551 91175863560502368 85 NB :=
  (chkN_sound [] sk_nil 2 7019105371551 91175863560502368 85 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 8070595681239 104748292411183776 91 NB :=
  (chkN_sound [] sk_nil 2 8070595681239 104748292411183776 91 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 102907481859 1333706881280832 103 NB :=
  (chkN_sound [] sk_nil 2 102907481859 1333706881280832 103 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 10809361139031 140078449207466208 105 NB :=
  (chkN_sound [] sk_nil 2 10809361139031 140078449207466208 105 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 111058569531 1438311342557760 111 NB :=
  (chkN_sound [] sk_nil 2 111058569531 1438311342557760 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near346 : Good 3 1018885959 13075557659616 33 NB :=
  (good_split (chkN_sound [(2, 47887640073, 627626767661568, 49), (2, 74378675007, 967591266811584, 75), (2, 80491990761, 1046044612769280, 81), (2, 7019105371551, 91175863560502368, 85), (2, 8070595681239, 104748292411183776, 91), (2, 102907481859, 1333706881280832, 103), (2, 10809361139031, 140078449207466208, 105), (2, 111058569531, 1438311342557760, 111)] (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 sk_nil)))))))) 3 1018885959 13075557659616 33 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1018885959 13075557659616 113 NB (by decide +kernel) rfl (by decide)))

private theorem near347 : Good 3 31585464729 405750898624959 33 NB :=
  (chkN_sound [] sk_nil 3 31585464729 405750898624959 33 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 71749291887 931633483247640 61 NB :=
  (chkN_sound [] sk_nil 2 71749291887 931633483247640 61 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 4233208221333 54981902736331554 61 NB :=
  (chkN_sound [] sk_nil 2 4233208221333 54981902736331554 61 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 81478009431 1055851281013992 69 NB :=
  (chkN_sound [] sk_nil 2 81478009431 1055851281013992 69 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 6130308142413 79390699997419722 73 NB :=
  (chkN_sound [] sk_nil 2 6130308142413 79390699997419722 73 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 96071085747 1242177977663520 81 NB :=
  (chkN_sound [] sk_nil 2 96071085747 1242177977663520 81 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 8377641895077 108271337978096562 85 NB :=
  (chkN_sound [] sk_nil 2 8377641895077 108271337978096562 85 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 9632646458253 124388597238280734 91 NB :=
  (chkN_sound [] sk_nil 2 9632646458253 124388597238280734 91 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 11442187921437 147617325420588558 99 NB :=
  (chkN_sound [] sk_nil 2 11442187921437 147617325420588558 99 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 122825058993 1583776921520988 103 NB :=
  (chkN_sound [] sk_nil 2 122825058993 1583776921520988 103 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 12405330958293 159976996298340582 103 NB :=
  (chkN_sound [] sk_nil 2 12405330958293 159976996298340582 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near358 : Good 3 1216089693 15527224720794 39 NB :=
  (good_split (chkN_sound [(2, 71749291887, 931633483247640, 61), (2, 4233208221333, 54981902736331554, 61), (2, 81478009431, 1055851281013992, 69), (2, 6130308142413, 79390699997419722, 73), (2, 96071085747, 1242177977663520, 81), (2, 8377641895077, 108271337978096562, 85), (2, 9632646458253, 124388597238280734, 91), (2, 11442187921437, 147617325420588558, 99), (2, 122825058993, 1583776921520988, 103), (2, 12405330958293, 159976996298340582, 103)] (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 sk_nil)))))))))) 3 1216089693 15527224720794 39 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1216089693 15527224720794 103 NB (by decide +kernel) rfl (by decide)))

private theorem near359 : Good 3 55249912809 704037057734949 43 NB :=
  (chkN_sound [] sk_nil 3 55249912809 704037057734949 43 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 3 1413293427 17978891781972 45 NB :=
  (chkN_sound [] sk_nil 3 1413293427 17978891781972 45 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 3 114411033009 1446892177271883 61 NB :=
  (chkN_sound [] sk_nil 3 114411033009 1446892177271883 61 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 4 32867289 408611176863 17 NB :=
  (chkN_sound [(3, 624478491, 8172223537260, 21), (3, 755947647, 9806668244712, 25), (3, 953151381, 12258335305890, 31), (3, 1018885959, 13075557659616, 33), (3, 31585464729, 405750898624959, 33), (3, 1216089693, 15527224720794, 39), (3, 55249912809, 704037057734949, 43), (3, 1413293427, 17978891781972, 45), (3, 114411033009, 1446892177271883, 61)] (sk_cons near330 (sk_cons near335 (sk_cons near337 (sk_cons near346 (sk_cons near347 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 sk_nil))))))))) 4 32867289 408611176863 17 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 3 238846589163 3039808145497244 45 NB :=
  (chkN_sound [] sk_nil 3 238846589163 3039808145497244 45 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 3 327719738619 4145192925678060 61 NB :=
  (chkN_sound [] sk_nil 3 327719738619 4145192925678060 61 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 3 338828882301 4283366023200662 63 NB :=
  (chkN_sound [] sk_nil 3 338828882301 4283366023200662 63 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 4 5554571841 69086548761301 17 NB :=
  (chkN_sound [(3, 238846589163, 3039808145497244, 45), (3, 327719738619, 4145192925678060, 61), (3, 338828882301, 4283366023200662, 63)] (sk_cons near363 (sk_cons near364 (sk_cons near365 sk_nil))) 4 5554571841 69086548761301 17 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 4 938722641129 11675658000531323 17 NB :=
  (chkN_sound [] sk_nil 4 938722641129 11675658000531323 17 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 3 7132201713 91533571792128 33 NB :=
  (chkN_sound [] sk_nil 3 7132201713 91533571792128 33 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 4 230071023 2860424118504 17 NB :=
  (chkN_sound [(3, 7132201713, 91533571792128, 33)] (sk_cons near368 sk_nil) 4 230071023 2860424118504 17 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 4 38882002887 483630506287608 17 NB :=
  (chkN_sound [] sk_nil 4 38882002887 483630506287608 17 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 3 49925411991 640739670719712 33 NB :=
  (chkN_sound [] sk_nil 3 49925411991 640739670719712 33 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 3 59588394957 760878358979658 39 NB :=
  (chkN_sound [] sk_nil 3 59588394957 760878358979658 39 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 4 1610497161 20023114709991 17 NB :=
  (chkN_sound [(3, 49925411991, 640739670719712, 33), (3, 59588394957, 760878358979658, 39)] (sk_cons near371 (sk_cons near372 sk_nil)) 4 1610497161 20023114709991 17 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 4 272174020209 3385438208971757 17 NB :=
  (chkN_sound [] sk_nil 4 272174020209 3385438208971757 17 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 4 11273480127 140161948850400 17 NB :=
  (chkN_sound [] sk_nil 4 11273480127 140161948850400 17 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 4 552400526223 6867936660713304 17 NB :=
  (chkN_sound [] sk_nil 4 552400526223 6867936660713304 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near377 : Good 2 6064733493 79538729861568 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 6064733493 79538729861568 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6064733493 79538729861568 1795 2569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6064733493 79538729861568 2569 3317 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6064733493 79538729861568 3317 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near378 : Good 2 6563204739 85987816066560 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 6563204739 85987816066560 81 1141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6563204739 85987816066560 1141 NB (by decide +kernel) rfl (by decide)))

private theorem near379 : Good 2 781685992269 10218577091809824 99 NB :=
  (chkN_sound [] sk_nil 2 781685992269 10218577091809824 99 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 847484196741 11074155861672096 103 NB :=
  (chkN_sound [] sk_nil 2 847484196741 11074155861672096 103 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 881380241469 11514843419013216 105 NB :=
  (chkN_sound [] sk_nil 2 881380241469 11514843419013216 105 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 9055560969 118233247091520 111 NB :=
  (chkN_sound [] sk_nil 2 9055560969 118233247091520 111 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 9387875133 122532637894848 115 NB :=
  (chkN_sound [] sk_nil 2 9387875133 122532637894848 115 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 10550974707 137580505706496 129 NB :=
  (chkN_sound [] sk_nil 2 10550974707 137580505706496 129 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 1339973787789 17473799072425824 129 NB :=
  (chkN_sound [] sk_nil 2 1339973787789 17473799072425824 129 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 10883288871 141879896509824 133 NB :=
  (chkN_sound [] sk_nil 2 10883288871 141879896509824 133 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 1425710842101 18587341290487776 133 NB :=
  (chkN_sound [] sk_nil 2 1425710842101 18587341290487776 133 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 13541802183 176275022936448 165 NB :=
  (chkN_sound [] sk_nil 2 13541802183 176275022936448 165 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 14372587593 187023499944768 175 NB :=
  (chkN_sound [] sk_nil 2 14372587593 187023499944768 175 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 2486457653589 32356140338145696 175 NB :=
  (chkN_sound [] sk_nil 2 2486457653589 32356140338145696 175 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 2721736081701 35408707808508576 183 NB :=
  (chkN_sound [] sk_nil 2 2721736081701 35408707808508576 183 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 15868001331 206370758559744 193 NB :=
  (chkN_sound [] sk_nil 2 15868001331 206370758559744 193 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 16034158413 208520453961408 195 NB :=
  (chkN_sound [] sk_nil 2 16034158413 208520453961408 195 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 3224195097669 41926584266353824 199 NB :=
  (chkN_sound [] sk_nil 2 3224195097669 41926584266353824 199 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 16532629659 214969540166400 201 NB :=
  (chkN_sound [] sk_nil 2 16532629659 214969540166400 201 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 3289993302141 42780013340814432 201 NB :=
  (chkN_sound [] sk_nil 2 3289993302141 42780013340814432 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 3 83078541 1074847700832 19 NB :=
  (good_split (chkN_sound [(2, 6064733493, 79538729861568, 75), (2, 6563204739, 85987816066560, 81), (2, 781685992269, 10218577091809824, 99), (2, 847484196741, 11074155861672096, 103), (2, 881380241469, 11514843419013216, 105), (2, 9055560969, 118233247091520, 111), (2, 9387875133, 122532637894848, 115), (2, 10550974707, 137580505706496, 129), (2, 1339973787789, 17473799072425824, 129), (2, 10883288871, 141879896509824, 133), (2, 1425710842101, 18587341290487776, 133)] (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 sk_nil))))))))))) 3 83078541 1074847700832 19 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 13541802183, 176275022936448, 165), (2, 14372587593, 187023499944768, 175), (2, 2486457653589, 32356140338145696, 175), (2, 2721736081701, 35408707808508576, 183), (2, 15868001331, 206370758559744, 193), (2, 16034158413, 208520453961408, 195), (2, 3224195097669, 41926584266353824, 199), (2, 16532629659, 214969540166400, 201), (2, 3289993302141, 42780013340814432, 201)] (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 sk_nil))))))))) 3 83078541 1074847700832 133 NB (by decide +kernel) rfl (by decide)))

private theorem near398 : Good 2 3913580830887 50953816971997824 165 NB :=
  (chkN_sound [] sk_nil 2 3913580830887 50953816971997824 165 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 4153677814377 54060757031265984 175 NB :=
  (chkN_sound [] sk_nil 2 4153677814377 54060757031265984 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 3 24009698349 310694005926816 19 NB :=
  (good_split (chkN_sound [(2, 3913580830887, 50953816971997824, 165), (2, 4153677814377, 54060757031265984, 175)] (sk_cons near398 (sk_cons near399 sk_nil)) 3 24009698349 310694005926816 19 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24009698349 310694005926816 175 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 2 234862173 3080996666880 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 234862173 3080996666880 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 234862173 3080996666880 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 234862173 3080996666880 3485 4269 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 234862173 3080996666880 4269 5029 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 234862173 3080996666880 5029 5765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 234862173 3080996666880 5765 6501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 234862173 3080996666880 6501 NB (by decide +kernel) rfl (by decide))))))))

private theorem near402 : Good 2 256709817 3361087272960 49 NB :=
  (chkN_sound [] sk_nil 2 256709817 3361087272960 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near403 : Good 2 12065361399 158041124480640 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 12065361399 158041124480640 49 1109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 12065361399 158041124480640 1109 NB (by decide +kernel) rfl (by decide)))

private theorem near404 : Good 2 365948037 4761540303360 69 NB :=
  (chkN_sound [] sk_nil 2 365948037 4761540303360 69 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 1642740738093 21379315962086400 69 NB :=
  (chkN_sound [] sk_nil 2 1642740738093 21379315962086400 69 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 27533493351 358025817221760 73 NB :=
  (chkN_sound [] sk_nil 2 27533493351 358025817221760 73 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 398719503 5181676212480 75 NB :=
  (chkN_sound [] sk_nil 2 398719503 5181676212480 75 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 29106523719 378332386162560 75 NB :=
  (chkN_sound [] sk_nil 2 29106523719 378332386162560 75 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 431490969 5601812121600 81 NB :=
  (chkN_sound [] sk_nil 2 431490969 5601812121600 81 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 43263797031 560951461326720 91 NB :=
  (chkN_sound [] sk_nil 2 43263797031 560951461326720 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near411 : Good 3 5461911 70022651520 21 NB :=
  (good_split (chkN_sound [(2, 234862173, 3080996666880, 45), (2, 256709817, 3361087272960, 49), (2, 12065361399, 158041124480640, 49), (2, 365948037, 4761540303360, 69), (2, 1642740738093, 21379315962086400, 69), (2, 27533493351, 358025817221760, 73), (2, 398719503, 5181676212480, 75), (2, 29106523719, 378332386162560, 75), (2, 431490969, 5601812121600, 81), (2, 43263797031, 560951461326720, 91)] (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 sk_nil)))))))))) 3 5461911 70022651520 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5461911 70022651520 91 NB (by decide +kernel) rfl (by decide)))

private theorem near412 : Good 2 7575670557 98710931847744 75 NB :=
  (chkN_sound [] sk_nil 2 7575670557 98710931847744 75 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 8198328411 106714520916480 81 NB :=
  (chkN_sound [] sk_nil 2 8198328411 106714520916480 81 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 822012143589 10686125338274016 91 NB :=
  (chkN_sound [] sk_nil 2 822012143589 10686125338274016 91 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 1058622128109 13743496362531168 103 NB :=
  (chkN_sound [] sk_nil 2 1058622128109 13743496362531168 103 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 11311617681 146732466260160 111 NB :=
  (chkN_sound [] sk_nil 2 11311617681 146732466260160 111 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 3 103776309 1333931511456 21 NB :=
  (chkN_sound [(2, 7575670557, 98710931847744, 75), (2, 8198328411, 106714520916480, 81), (2, 822012143589, 10686125338274016, 91), (2, 1058622128109, 13743496362531168, 103), (2, 11311617681, 146732466260160, 111)] (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 sk_nil))))) 3 103776309 1333931511456 21 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 143937740583 1875766788917760 75 NB :=
  (chkN_sound [] sk_nil 2 143937740583 1875766788917760 75 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 155768239809 2027855988019200 81 NB :=
  (chkN_sound [] sk_nil 2 155768239809 2027855988019200 81 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 214920735939 2788301983526400 111 NB :=
  (chkN_sound [] sk_nil 2 214920735939 2788301983526400 111 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 250412233617 3244569580830720 129 NB :=
  (chkN_sound [] sk_nil 2 250412233617 3244569580830720 129 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 3 1971749871 25348199850240 21 NB :=
  (chkN_sound [(2, 143937740583, 1875766788917760, 75), (2, 155768239809, 2027855988019200, 81), (2, 214920735939, 2788301983526400, 111), (2, 250412233617, 3244569580830720, 129)] (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 sk_nil)))) 3 1971749871 25348199850240 21 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 3 37463247549 481619298287136 21 NB :=
  (chkN_sound [] sk_nil 3 37463247549 481619298287136 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near424 : Good 2 204965397 2688869818368 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 204965397 2688869818368 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 204965397 2688869818368 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 204965397 2688869818368 3473 4623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 204965397 2688869818368 4623 5583 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 204965397 2688869818368 5583 6547 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 204965397 2688869818368 6547 7475 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 204965397 2688869818368 7475 NB (by decide +kernel) rfl (by decide))))))))

private theorem near425 : Good 2 284306841 3697196000256 45 NB :=
  (chkN_sound [] sk_nil 2 284306841 3697196000256 45 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 525683349009 6839812600473600 45 NB :=
  (chkN_sound [] sk_nil 2 525683349009 6839812600473600 45 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 14605437483 189649349376768 49 NB :=
  (chkN_sound [] sk_nil 2 14605437483 189649349376768 49 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 23015630547 297540250838784 61 NB :=
  (chkN_sound [] sk_nil 2 23015630547 297540250838784 61 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 442989729 5713848364032 69 NB :=
  (chkN_sound [] sk_nil 2 442989729 5713848364032 69 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 1988580893481 25655179154503680 69 NB :=
  (chkN_sound [] sk_nil 2 1988580893481 25655179154503680 69 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 33330018267 429630980666112 73 NB :=
  (chkN_sound [] sk_nil 2 33330018267 429630980666112 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near432 : Good 3 6611787 84027181824 25 NB :=
  (good_split (chkN_sound [(2, 204965397, 2688869818368, 33), (2, 284306841, 3697196000256, 45), (2, 525683349009, 6839812600473600, 45), (2, 14605437483, 189649349376768, 49), (2, 23015630547, 297540250838784, 61), (2, 442989729, 5713848364032, 69), (2, 1988580893481, 25655179154503680, 69), (2, 33330018267, 429630980666112, 73)] (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 sk_nil)))))))) 3 6611787 84027181824 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6611787 84027181824 73 NB (by decide +kernel) rfl (by decide)))

private theorem near433 : Good 2 276313190517 3562752509337600 81 NB :=
  (chkN_sound [] sk_nil 2 276313190517 3562752509337600 81 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 3 3497635323 44534406366720 25 NB :=
  (chkN_sound [(2, 276313190517, 3562752509337600, 81)] (sk_cons near433 sk_nil) 3 3497635323 44534406366720 25 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 3 80445612429 1024294847567136 25 NB :=
  (chkN_sound [] sk_nil 3 80445612429 1024294847567136 25 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 40679953504281 523674307597510080 49 NB :=
  (chkN_sound [] sk_nil 2 40679953504281 523674307597510080 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near437 : Good 3 8336601 105033977280 31 NB :=
  (good_split (chkN_sound [(2, 40679953504281, 523674307597510080, 49)] (sk_cons near436 sk_nil) 3 8336601 105033977280 31 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8336601 105033977280 51 NB (by decide +kernel) rfl (by decide)))

private theorem near438 : Good 3 7011081441 88438608869760 31 NB :=
  (chkN_sound [] sk_nil 3 7011081441 88438608869760 31 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 19685589651 252865799169024 49 NB :=
  (chkN_sound [] sk_nil 2 19685589651 252865799169024 49 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 31021067259 396720334451712 61 NB :=
  (chkN_sound [] sk_nil 2 31021067259 396720334451712 61 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 597073113 7618464485376 69 NB :=
  (chkN_sound [] sk_nil 2 597073113 7618464485376 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near442 : Good 3 8911539 112036242432 33 NB :=
  (good_split (chkN_sound [(2, 19685589651, 252865799169024, 49), (2, 31021067259, 396720334451712, 61), (2, 597073113, 7618464485376, 69)] (sk_cons near439 (sk_cons near440 (sk_cons near441 sk_nil))) 3 8911539 112036242432 33 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8911539 112036242432 69 NB (by decide +kernel) rfl (by decide)))

private theorem near443 : Good 3 276257709 3476624647968 33 NB :=
  (chkN_sound [] sk_nil 3 276257709 3476624647968 33 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 3 483235389 6032451428448 43 NB :=
  (chkN_sound [] sk_nil 3 483235389 6032451428448 43 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 3 12361167 154049833344 45 NB :=
  (chkN_sound [] sk_nil 3 12361167 154049833344 45 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 3 531530181 6627643966368 45 NB :=
  (chkN_sound [] sk_nil 3 531530181 6627643966368 45 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 3 22855797783 284992191686400 45 NB :=
  (chkN_sound [] sk_nil 3 22855797783 284992191686400 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near448 : Good 4 287469 3501132576 17 NB :=
  (good_split (chkN_sound [(3, 83078541, 1074847700832, 19), (3, 24009698349, 310694005926816, 19), (3, 5461911, 70022651520, 21), (3, 103776309, 1333931511456, 21), (3, 1971749871, 25348199850240, 21), (3, 37463247549, 481619298287136, 21), (3, 6611787, 84027181824, 25), (3, 3497635323, 44534406366720, 25), (3, 80445612429, 1024294847567136, 25), (3, 8336601, 105033977280, 31), (3, 7011081441, 88438608869760, 31)] (sk_cons near397 (sk_cons near400 (sk_cons near411 (sk_cons near417 (sk_cons near422 (sk_cons near423 (sk_cons near432 (sk_cons near434 (sk_cons near435 (sk_cons near437 (sk_cons near438 sk_nil))))))))))) 4 287469 3501132576 17 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 8911539, 112036242432, 33), (3, 276257709, 3476624647968, 33), (3, 483235389, 6032451428448, 43), (3, 12361167, 154049833344, 45), (3, 531530181, 6627643966368, 45), (3, 22855797783, 284992191686400, 45)] (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 sk_nil)))))) 4 287469 3501132576 31 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 287469 3501132576 53 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near449 : Good 2 50379804657 660626524732032 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 50379804657 660626524732032 63 1623 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 50379804657 660626524732032 1623 NB (by decide +kernel) rfl (by decide)))

private theorem near450 : Good 2 90022929633 1172079318072960 111 NB :=
  (chkN_sound [] sk_nil 2 90022929633 1172079318072960 111 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 104889101499 1363874115575808 129 NB :=
  (chkN_sound [] sk_nil 2 104889101499 1363874115575808 129 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 124710663987 1619600512246272 153 NB :=
  (chkN_sound [] sk_nil 2 124710663987 1619600512246272 153 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 129666054609 1683532111413888 159 NB :=
  (chkN_sound [] sk_nil 2 129666054609 1683532111413888 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near454 : Good 3 825898437 10655266527936 19 NB :=
  (good_split (chkN_sound [(2, 50379804657, 660626524732032, 63), (2, 90022929633, 1172079318072960, 111), (2, 104889101499, 1363874115575808, 129), (2, 124710663987, 1619600512246272, 153), (2, 129666054609, 1683532111413888, 159)] (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 sk_nil))))) 3 825898437 10655266527936 19 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 825898437 10655266527936 159 NB (by decide +kernel) rfl (by decide)))

private theorem near455 : Good 2 1783114725483 23261630748987392 129 NB :=
  (chkN_sound [] sk_nil 2 1783114725483 23261630748987392 129 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 1839275819199 23988556709893248 133 NB :=
  (chkN_sound [] sk_nil 2 1839275819199 23988556709893248 133 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 1923517459773 25078945651252032 139 NB :=
  (chkN_sound [] sk_nil 2 1923517459773 25078945651252032 139 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 2092000740921 27259723533969600 151 NB :=
  (chkN_sound [] sk_nil 2 2092000740921 27259723533969600 151 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 2120081287779 27623186514422528 153 NB :=
  (chkN_sound [] sk_nil 2 2120081287779 27623186514422528 153 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 2204322928353 28713575455781312 159 NB :=
  (chkN_sound [] sk_nil 2 2204322928353 28713575455781312 159 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 2288564568927 29803964397140096 165 NB :=
  (chkN_sound [] sk_nil 2 2288564568927 29803964397140096 165 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 2428967303217 31621279299404736 175 NB :=
  (chkN_sound [] sk_nil 2 2428967303217 31621279299404736 175 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 2513208943791 32711668240763520 181 NB :=
  (chkN_sound [] sk_nil 2 2513208943791 32711668240763520 181 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 2681692224939 34892446123481088 193 NB :=
  (chkN_sound [] sk_nil 2 2681692224939 34892446123481088 193 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near465 : Good 3 14040273429 181731490226464 19 NB :=
  (good_split (chkN_sound [(2, 1783114725483, 23261630748987392, 129), (2, 1839275819199, 23988556709893248, 133), (2, 1923517459773, 25078945651252032, 139), (2, 2092000740921, 27259723533969600, 151), (2, 2120081287779, 27623186514422528, 153), (2, 2204322928353, 28713575455781312, 159), (2, 2288564568927, 29803964397140096, 165), (2, 2428967303217, 31621279299404736, 175), (2, 2513208943791, 32711668240763520, 181), (2, 2681692224939, 34892446123481088, 193)] (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 sk_nil)))))))))) 3 14040273429 181731490226464 19 193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14040273429 181731490226464 193 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near466 : Good 2 43383959073 568280881489920 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 43383959073 568280881489920 49 1085 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 43383959073 568280881489920 1085 NB (by decide +kernel) rfl (by decide)))

private theorem near467 : Good 2 61845218253 805064582110720 69 NB :=
  (chkN_sound [] sk_nil 2 61845218253 805064582110720 69 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 4653160376319 60533753063707520 73 NB :=
  (chkN_sound [] sk_nil 2 4653160376319 60533753063707520 73 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 67383596007 876099692296960 75 NB :=
  (chkN_sound [] sk_nil 2 67383596007 876099692296960 75 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 4919002508511 63967116722709120 75 NB :=
  (chkN_sound [] sk_nil 2 4919002508511 63967116722709120 75 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 72921973761 947134802483200 81 NB :=
  (chkN_sound [] sk_nil 2 72921973761 947134802483200 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near472 : Good 3 923062959 11839185031040 21 NB :=
  (good_split (chkN_sound [(2, 43383959073, 568280881489920, 49), (2, 61845218253, 805064582110720, 69), (2, 4653160376319, 60533753063707520, 73), (2, 67383596007, 876099692296960, 75), (2, 4919002508511, 63967116722709120, 75), (2, 72921973761, 947134802483200, 81)] (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 sk_nil)))))) 3 923062959 11839185031040 21 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 923062959 11839185031040 85 NB (by decide +kernel) rfl (by decide)))

private theorem near473 : Good 2 1280288324133 16689699138257088 75 NB :=
  (chkN_sound [] sk_nil 2 1280288324133 16689699138257088 75 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 1385517501459 18042917987304960 81 NB :=
  (chkN_sound [] sk_nil 2 1385517501459 18042917987304960 81 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 1911663388089 24809012232544320 111 NB :=
  (chkN_sound [] sk_nil 2 1911663388089 24809012232544320 111 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 3 17538196221 225536474841312 21 NB :=
  (chkN_sound [(2, 1280288324133, 16689699138257088, 75), (2, 1385517501459, 18042917987304960, 81), (2, 1911663388089, 24809012232544320, 111)] (sk_cons near473 (sk_cons near474 (sk_cons near475 sk_nil))) 3 17538196221 225536474841312 21 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 2066057813547 26893892716510464 45 NB :=
  (chkN_sound [] sk_nil 2 2066057813547 26893892716510464 45 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 2468318934627 32065248738068736 49 NB :=
  (chkN_sound [] sk_nil 2 2468318934627 32065248738068736 49 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 65926128177 852421322234880 61 NB :=
  (chkN_sound [] sk_nil 2 65926128177 852421322234880 61 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 3889641562443 50307065033895168 61 NB :=
  (chkN_sound [] sk_nil 2 3889641562443 50307065033895168 61 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 68160912183 880835366309376 63 NB :=
  (chkN_sound [] sk_nil 2 68160912183 880835366309376 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near482 : Good 3 1117392003 14207022037248 25 NB :=
  (good_split (chkN_sound [(2, 2066057813547, 26893892716510464, 45), (2, 2468318934627, 32065248738068736, 49), (2, 65926128177, 852421322234880, 61), (2, 3889641562443, 50307065033895168, 61), (2, 68160912183, 880835366309376, 63)] (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 sk_nil))))) 3 1117392003 14207022037248 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1117392003 14207022037248 63 NB (by decide +kernel) rfl (by decide)))

private theorem near483 : Good 2 66217621743 852421322234880 49 NB :=
  (chkN_sound [] sk_nil 2 66217621743 852421322234880 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near484 : Good 3 1408885569 17758777546560 31 NB :=
  (good_split (chkN_sound [(2, 66217621743, 852421322234880, 49)] (sk_cons near483 sk_nil) 3 1408885569 17758777546560 31 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1408885569 17758777546560 57 NB (by decide +kernel) rfl (by decide)))

private theorem near485 : Good 3 1506050091 18942696049664 33 NB :=
  (chkN_sound [] sk_nil 3 1506050091 18942696049664 33 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 3 81666780741 1019945790424096 43 NB :=
  (chkN_sound [] sk_nil 3 81666780741 1019945790424096 43 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 3 89828600589 1120578863187936 45 NB :=
  (chkN_sound [] sk_nil 3 89828600589 1120578863187936 45 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 4 48582261 591959251552 17 NB :=
  (chkN_sound [(3, 825898437, 10655266527936, 19), (3, 14040273429, 181731490226464, 19), (3, 923062959, 11839185031040, 21), (3, 17538196221, 225536474841312, 21), (3, 1117392003, 14207022037248, 25), (3, 1408885569, 17758777546560, 31), (3, 1506050091, 18942696049664, 33), (3, 81666780741, 1019945790424096, 43), (3, 89828600589, 1120578863187936, 45)] (sk_cons near454 (sk_cons near465 (sk_cons near472 (sk_cons near476 (sk_cons near482 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 sk_nil))))))))) 4 48582261 591959251552 17 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 3 238101661161 3001241440754880 31 NB :=
  (chkN_sound [] sk_nil 3 238101661161 3001241440754880 31 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 3 254522465379 3201324203471872 33 NB :=
  (chkN_sound [] sk_nil 3 254522465379 3201324203471872 33 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 3 303784878033 3801572491622848 39 NB :=
  (chkN_sound [] sk_nil 3 303784878033 3801572491622848 39 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 3 385888899123 4801986305207808 49 NB :=
  (chkN_sound [] sk_nil 3 385888899123 4801986305207808 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near493 : Good 4 8210402109 100041381358496 17 NB :=
  (good_split (chkN_sound [(3, 238101661161, 3001241440754880, 31), (3, 254522465379, 3201324203471872, 33), (3, 303784878033, 3801572491622848, 39), (3, 385888899123, 4801986305207808, 49)] (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 sk_nil)))) 4 8210402109 100041381358496 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 8210402109 100041381358496 49 NB (by decide +kernel) rfl (by decide)))

private theorem near494 : Good 4 1387557956421 16906993717432032 17 NB :=
  (chkN_sound [] sk_nil 4 1387557956421 16906993717432032 17 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 104862079413 1375398925686144 43 NB :=
  (chkN_sound [] sk_nil 2 104862079413 1375398925686144 43 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 2682373239 35123362002432 45 NB :=
  (chkN_sound [] sk_nil 2 2682373239 35123362002432 45 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 4553796429 59071108822272 75 NB :=
  (chkN_sound [] sk_nil 2 4553796429 59071108822272 75 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 4928081067 63860658186240 81 NB :=
  (chkN_sound [] sk_nil 2 4928081067 63860658186240 81 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 429741145197 5566254619158144 85 NB :=
  (chkN_sound [] sk_nil 2 429741145197 5566254619158144 85 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 494118102933 6394846659124608 91 NB :=
  (chkN_sound [] sk_nil 2 494118102933 6394846659124608 91 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 636346265373 8224454516160384 103 NB :=
  (chkN_sound [] sk_nil 2 636346265373 8224454516160384 103 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 3 62380773 798258227328 33 NB :=
  (chkN_sound [(2, 104862079413, 1375398925686144, 43), (2, 2682373239, 35123362002432, 45), (2, 4553796429, 59071108822272, 75), (2, 4928081067, 63860658186240, 81), (2, 429741145197, 5566254619158144, 85), (2, 494118102933, 6394846659124608, 91), (2, 636346265373, 8224454516160384, 103)] (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 sk_nil))))))) 3 62380773 798258227328 33 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 3 74454471 947931644952 39 NB :=
  (chkN_sound [] sk_nil 3 74454471 947931644952 39 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 3 86528169 1097605062576 45 NB :=
  (chkN_sound [] sk_nil 3 86528169 1097605062576 45 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 3 7004757123 88332261967764 61 NB :=
  (chkN_sound [] sk_nil 3 7004757123 88332261967764 61 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 4 2012283 24945569604 17 NB :=
  (chkN_sound [(3, 62380773, 798258227328, 33), (3, 74454471, 947931644952, 39), (3, 86528169, 1097605062576, 45), (3, 7004757123, 88332261967764, 61)] (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 sk_nil)))) 4 2012283 24945569604 17 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 993361490667 12956804097970176 129 NB :=
  (chkN_sound [] sk_nil 2 993361490667 12956804097970176 129 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 1228013811297 15993555058431936 159 NB :=
  (chkN_sound [] sk_nil 2 1228013811297 15993555058431936 159 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 1274944275423 16600905250524288 165 NB :=
  (chkN_sound [] sk_nil 2 1274944275423 16600905250524288 165 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 2 1509596596053 19637656210986048 195 NB :=
  (chkN_sound [] sk_nil 2 1509596596053 19637656210986048 195 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 2 1556527060179 20245006403078400 201 NB :=
  (chkN_sound [] sk_nil 2 1556527060179 20245006403078400 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near512 : Good 3 7821744021 101225032015392 25 NB :=
  (good_split (chkN_sound [(2, 993361490667, 12956804097970176, 129), (2, 1228013811297, 15993555058431936, 159), (2, 1274944275423, 16600905250524288, 165), (2, 1509596596053, 19637656210986048, 195), (2, 1556527060179, 20245006403078400, 201)] (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 sk_nil))))) 3 7821744021 101225032015392 25 215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7821744021 101225032015392 215 NB (by decide +kernel) rfl (by decide)))

private theorem near513 : Good 3 9862198983 126531290019240 31 NB :=
  (chkN_sound [] sk_nil 3 9862198983 126531290019240 31 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 706337492679 9177736236062208 69 NB :=
  (chkN_sound [] sk_nil 2 706337492679 9177736236062208 69 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 769591596501 9987536492185344 75 NB :=
  (chkN_sound [] sk_nil 2 769591596501 9987536492185344 75 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 832845700323 10797336748308480 81 NB :=
  (chkN_sound [] sk_nil 2 832845700323 10797336748308480 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near517 : Good 3 10542350637 134966709353856 33 NB :=
  (good_split (chkN_sound [(2, 706337492679, 9177736236062208, 69), (2, 769591596501, 9987536492185344, 75), (2, 832845700323, 10797336748308480, 81)] (sk_cons near514 (sk_cons near515 (sk_cons near516 sk_nil))) 3 10542350637 134966709353856 33 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10542350637 134966709353856 99 NB (by decide +kernel) rfl (by decide)))

private theorem near518 : Good 3 12582805599 160272967357704 39 NB :=
  (chkN_sound [] sk_nil 3 12582805599 160272967357704 39 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 4 340075827 4217709667308 17 NB :=
  (chkN_sound [(3, 7821744021, 101225032015392, 25), (3, 9862198983, 126531290019240, 31), (3, 10542350637, 134966709353856, 33), (3, 12582805599, 160272967357704, 39)] (sk_cons near512 (sk_cons near513 (sk_cons near517 (sk_cons near518 sk_nil)))) 4 340075827 4217709667308 17 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 4 57472814763 712794842179284 17 NB :=
  (chkN_sound [] sk_nil 4 57472814763 712794842179284 17 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 88586734509 1162376015232000 333 NB :=
  (chkN_sound [] sk_nil 2 88586734509 1162376015232000 333 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 92868872733 1218394136448000 349 NB :=
  (chkN_sound [] sk_nil 2 92868872733 1218394136448000 349 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 94474674567 1239400931904000 355 NB :=
  (chkN_sound [] sk_nil 2 94474674567 1239400931904000 355 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 96615743679 1267409992512000 363 NB :=
  (chkN_sound [] sk_nil 2 96615743679 1267409992512000 363 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 98221545513 1288416787968000 369 NB :=
  (chkN_sound [] sk_nil 2 98221545513 1288416787968000 369 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 99827347347 1309423583424000 375 NB :=
  (chkN_sound [] sk_nil 2 99827347347 1309423583424000 375 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 106250554683 1393450765248000 399 NB :=
  (chkN_sound [] sk_nil 2 106250554683 1393450765248000 399 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 107321089239 1407455295552000 403 NB :=
  (chkN_sound [] sk_nil 2 107321089239 1407455295552000 403 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 109462158351 1435464356160000 411 NB :=
  (chkN_sound [] sk_nil 2 109462158351 1435464356160000 411 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 112673762019 1477477947072000 423 NB :=
  (chkN_sound [] sk_nil 2 112673762019 1477477947072000 423 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 118561702077 1554502863744000 445 NB :=
  (chkN_sound [] sk_nil 2 118561702077 1554502863744000 445 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 122308573023 1603518719808000 459 NB :=
  (chkN_sound [] sk_nil 2 122308573023 1603518719808000 459 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 123914374857 1624525515264000 465 NB :=
  (chkN_sound [] sk_nil 2 123914374857 1624525515264000 465 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 2 128196513081 1680543636480000 481 NB :=
  (chkN_sound [] sk_nil 2 128196513081 1680543636480000 481 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 2 130337582193 1708552697088000 489 NB :=
  (chkN_sound [] sk_nil 2 130337582193 1708552697088000 489 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 2 131408116749 1722557227392000 493 NB :=
  (chkN_sound [] sk_nil 2 131408116749 1722557227392000 493 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 133549185861 1750566288000000 501 NB :=
  (chkN_sound [] sk_nil 2 133549185861 1750566288000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 136225522251 1785577613760000 511 NB :=
  (chkN_sound [] sk_nil 2 136225522251 1785577613760000 511 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 139972393197 1834593469824000 525 NB :=
  (chkN_sound [] sk_nil 2 139972393197 1834593469824000 525 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 141042927753 1848598000128000 529 NB :=
  (chkN_sound [] sk_nil 2 141042927753 1848598000128000 529 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 147466135089 1932625181952000 553 NB :=
  (chkN_sound [] sk_nil 2 147466135089 1932625181952000 553 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 150677738757 1974638772864000 565 NB :=
  (chkN_sound [] sk_nil 2 150677738757 1974638772864000 565 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 154424609703 2023654628928000 579 NB :=
  (chkN_sound [] sk_nil 2 154424609703 2023654628928000 579 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 157636213371 2065668219840000 591 NB :=
  (chkN_sound [] sk_nil 2 157636213371 2065668219840000 591 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 160312549761 2100679545600000 601 NB :=
  (chkN_sound [] sk_nil 2 160312549761 2100679545600000 601 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 164059420707 2149695401664000 615 NB :=
  (chkN_sound [] sk_nil 2 164059420707 2149695401664000 615 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 165129955263 2163699931968000 619 NB :=
  (chkN_sound [] sk_nil 2 165129955263 2163699931968000 619 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 165665222541 2170702197120000 621 NB :=
  (chkN_sound [] sk_nil 2 165665222541 2170702197120000 621 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 168876826209 2212715788032000 633 NB :=
  (chkN_sound [] sk_nil 2 168876826209 2212715788032000 633 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 171553162599 2247727113792000 643 NB :=
  (chkN_sound [] sk_nil 2 171553162599 2247727113792000 643 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 178511637213 2338756560768000 669 NB :=
  (chkN_sound [] sk_nil 2 178511637213 2338756560768000 669 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 186540646383 2443790538048000 699 NB :=
  (chkN_sound [] sk_nil 2 186540646383 2443790538048000 699 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 188146448217 2464797333504000 705 NB :=
  (chkN_sound [] sk_nil 2 188146448217 2464797333504000 705 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 189752250051 2485804128960000 711 NB :=
  (chkN_sound [] sk_nil 2 189752250051 2485804128960000 711 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 195640190109 2562829045632000 733 NB :=
  (chkN_sound [] sk_nil 2 195640190109 2562829045632000 733 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 196175457387 2569831310784000 735 NB :=
  (chkN_sound [] sk_nil 2 196175457387 2569831310784000 735 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 197781259221 2590838106240000 741 NB :=
  (chkN_sound [] sk_nil 2 197781259221 2590838106240000 741 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 2 198851793777 2604842636544000 745 NB :=
  (chkN_sound [] sk_nil 2 198851793777 2604842636544000 745 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 2 200992862889 2632851697152000 753 NB :=
  (chkN_sound [] sk_nil 2 200992862889 2632851697152000 753 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 202598664723 2653858492608000 759 NB :=
  (chkN_sound [] sk_nil 2 202598664723 2653858492608000 759 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 2 203669199279 2667863022912000 763 NB :=
  (chkN_sound [] sk_nil 2 203669199279 2667863022912000 763 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near562 : Good 3 267633639 3501132576000 21 NB :=
  (good_split (chkN_sound [(2, 88586734509, 1162376015232000, 333), (2, 92868872733, 1218394136448000, 349), (2, 94474674567, 1239400931904000, 355), (2, 96615743679, 1267409992512000, 363), (2, 98221545513, 1288416787968000, 369), (2, 99827347347, 1309423583424000, 375), (2, 106250554683, 1393450765248000, 399), (2, 107321089239, 1407455295552000, 403), (2, 109462158351, 1435464356160000, 411), (2, 112673762019, 1477477947072000, 423)] (sk_cons near521 (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 sk_nil)))))))))) 3 267633639 3501132576000 21 423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 118561702077, 1554502863744000, 445), (2, 122308573023, 1603518719808000, 459), (2, 123914374857, 1624525515264000, 465), (2, 128196513081, 1680543636480000, 481), (2, 130337582193, 1708552697088000, 489), (2, 131408116749, 1722557227392000, 493), (2, 133549185861, 1750566288000000, 501), (2, 136225522251, 1785577613760000, 511), (2, 139972393197, 1834593469824000, 525), (2, 141042927753, 1848598000128000, 529)] (sk_cons near531 (sk_cons near532 (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 sk_nil)))))))))) 3 267633639 3501132576000 423 529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 147466135089, 1932625181952000, 553), (2, 150677738757, 1974638772864000, 565), (2, 154424609703, 2023654628928000, 579), (2, 157636213371, 2065668219840000, 591), (2, 160312549761, 2100679545600000, 601), (2, 164059420707, 2149695401664000, 615), (2, 165129955263, 2163699931968000, 619), (2, 165665222541, 2170702197120000, 621), (2, 168876826209, 2212715788032000, 633), (2, 171553162599, 2247727113792000, 643)] (sk_cons near541 (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 sk_nil)))))))))) 3 267633639 3501132576000 529 643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 178511637213, 2338756560768000, 669)] (sk_cons near551 sk_nil) 3 267633639 3501132576000 643 671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 186540646383, 2443790538048000, 699), (2, 188146448217, 2464797333504000, 705), (2, 189752250051, 2485804128960000, 711), (2, 195640190109, 2562829045632000, 733), (2, 196175457387, 2569831310784000, 735), (2, 197781259221, 2590838106240000, 741), (2, 198851793777, 2604842636544000, 745), (2, 200992862889, 2632851697152000, 753), (2, 202598664723, 2653858492608000, 759), (2, 203669199279, 2667863022912000, 763)] (sk_cons near552 (sk_cons near553 (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 sk_nil)))))))))) 3 267633639 3501132576000 671 763 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 267633639 3501132576000 763 NB (by decide +kernel) rfl (by decide)))))))

private theorem near563 : Good 2 35313554367 462149500032000 111 NB :=
  (chkN_sound [] sk_nil 2 35313554367 462149500032000 111 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 2 50864477391 663814736409600 159 NB :=
  (chkN_sound [] sk_nil 2 50864477391 663814736409600 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near565 : Good 3 323977563 4201359091200 25 NB :=
  (good_split (chkN_sound [(2, 35313554367, 462149500032000, 111), (2, 50864477391, 663814736409600, 159)] (sk_cons near563 (sk_cons near564 sk_nil)) 3 323977563 4201359091200 25 177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 323977563 4201359091200 177 NB (by decide +kernel) rfl (by decide)))

private theorem near566 : Good 2 2814111370161 36620096178672000 85 NB :=
  (chkN_sound [] sk_nil 2 2814111370161 36620096178672000 85 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 3235676609529 42071359599504000 91 NB :=
  (chkN_sound [] sk_nil 2 3235676609529 42071359599504000 91 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 4167041673249 54108253395792000 103 NB :=
  (chkN_sound [] sk_nil 2 4167041673249 54108253395792000 103 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 44525785941 577686875040000 111 NB :=
  (chkN_sound [] sk_nil 2 44525785941 577686875040000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near570 : Good 3 408493449 5251698864000 31 NB :=
  (good_split (chkN_sound [(2, 2814111370161, 36620096178672000, 85), (2, 3235676609529, 42071359599504000, 91), (2, 4167041673249, 54108253395792000, 103), (2, 44525785941, 577686875040000, 111)] (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 sk_nil)))) 3 408493449 5251698864000 31 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 408493449 5251698864000 125 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near571 : Good 2 20523274317 268886981836800 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 20523274317 268886981836800 49 1281 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 20523274317 268886981836800 1281 NB (by decide +kernel) rfl (by decide)))

private theorem near572 : Good 2 2201230336851 28642065377740800 73 NB :=
  (chkN_sound [] sk_nil 2 2201230336851 28642065377740800 73 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 31876575003 414534096998400 75 NB :=
  (chkN_sound [] sk_nil 2 31876575003 414534096998400 75 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 2326989975219 30266590893004800 75 NB :=
  (chkN_sound [] sk_nil 2 2326989975219 30266590893004800 75 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 34496567469 448144969728000 81 NB :=
  (chkN_sound [] sk_nil 2 34496567469 448144969728000 81 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 2 3008188016379 39061435923916800 85 NB :=
  (chkN_sound [] sk_nil 2 3008188016379 39061435923916800 85 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 3458826720531 44876116906137600 91 NB :=
  (chkN_sound [] sk_nil 2 3458826720531 44876116906137600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near578 : Good 3 436665411 5601812121600 33 NB :=
  (good_split (chkN_sound [(2, 20523274317, 268886981836800, 49), (2, 2201230336851, 28642065377740800, 73), (2, 31876575003, 414534096998400, 75), (2, 2326989975219, 30266590893004800, 75), (2, 34496567469, 448144969728000, 81), (2, 3008188016379, 39061435923916800, 85), (2, 3458826720531, 44876116906137600, 91)] (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 (sk_cons near575 (sk_cons near576 (sk_cons near577 sk_nil))))))) 3 436665411 5601812121600 33 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 436665411 5601812121600 95 NB (by decide +kernel) rfl (by decide)))

private theorem near579 : Good 3 13536627741 173831232398400 33 NB :=
  (chkN_sound [] sk_nil 3 13536627741 173831232398400 33 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 24495520959 319303290931200 49 NB :=
  (chkN_sound [] sk_nil 2 24495520959 319303290931200 49 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 30749696523 399129113664000 61 NB :=
  (chkN_sound [] sk_nil 2 30749696523 399129113664000 61 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 1814232094857 23555269858070400 61 NB :=
  (chkN_sound [] sk_nil 2 1814232094857 23555269858070400 61 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 34919146899 452346328819200 69 NB :=
  (chkN_sound [] sk_nil 2 34919146899 452346328819200 69 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 2627274918177 34012452636067200 73 NB :=
  (chkN_sound [] sk_nil 2 2627274918177 34012452636067200 73 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 2777375131713 35941576685443200 75 NB :=
  (chkN_sound [] sk_nil 2 2777375131713 35941576685443200 75 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 41173322463 532172151552000 81 NB :=
  (chkN_sound [] sk_nil 2 41173322463 532172151552000 81 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 3590417955033 46385455159651200 85 NB :=
  (chkN_sound [] sk_nil 2 3590417955033 46385455159651200 85 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 4128277053537 53290388826038400 91 NB :=
  (chkN_sound [] sk_nil 2 4128277053537 53290388826038400 91 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 52639310997 678519493228800 103 NB :=
  (chkN_sound [] sk_nil 2 52639310997 678519493228800 103 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 5316570410697 68537120968003200 103 NB :=
  (chkN_sound [] sk_nil 2 5316570410697 68537120968003200 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near591 : Good 3 521181297 6652151894400 39 NB :=
  (good_split (chkN_sound [(2, 24495520959, 319303290931200, 49), (2, 30749696523, 399129113664000, 61), (2, 1814232094857, 23555269858070400, 61), (2, 34919146899, 452346328819200, 69), (2, 2627274918177, 34012452636067200, 73), (2, 2777375131713, 35941576685443200, 75), (2, 41173322463, 532172151552000, 81), (2, 3590417955033, 46385455159651200, 85), (2, 4128277053537, 53290388826038400, 91), (2, 52639310997, 678519493228800, 103), (2, 5316570410697, 68537120968003200, 103)] (sk_cons near580 (sk_cons near581 (sk_cons near582 (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 sk_nil))))))))))) 3 521181297 6652151894400 39 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 521181297 6652151894400 103 NB (by decide +kernel) rfl (by decide)))

private theorem near592 : Good 3 23678534061 301622571422400 43 NB :=
  (chkN_sound [] sk_nil 3 23678534061 301622571422400 43 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 3 605697183 7702491667200 45 NB :=
  (chkN_sound [] sk_nil 3 605697183 7702491667200 45 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 3 831072879 10503397728000 61 NB :=
  (chkN_sound [] sk_nil 3 831072879 10503397728000 61 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 3 49033299861 619875522580800 61 NB :=
  (chkN_sound [] sk_nil 3 49033299861 619875522580800 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near596 : Good 4 14085981 175056628800 17 NB :=
  (good_split (chkN_sound [(3, 267633639, 3501132576000, 21), (3, 323977563, 4201359091200, 25), (3, 408493449, 5251698864000, 31), (3, 436665411, 5601812121600, 33), (3, 13536627741, 173831232398400, 33), (3, 521181297, 6652151894400, 39), (3, 23678534061, 301622571422400, 43), (3, 605697183, 7702491667200, 45), (3, 831072879, 10503397728000, 61), (3, 49033299861, 619875522580800, 61)] (sk_cons near562 (sk_cons near565 (sk_cons near570 (sk_cons near578 (sk_cons near579 (sk_cons near591 (sk_cons near592 (sk_cons near593 (sk_cons near594 (sk_cons near595 sk_nil)))))))))) 4 14085981 175056628800 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 14085981 175056628800 61 NB (by decide +kernel) rfl (by decide)))

private theorem near597 : Good 3 69035392881 887938877328000 31 NB :=
  (chkN_sound [] sk_nil 3 69035392881 887938877328000 31 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 3 73796454459 947134802483200 33 NB :=
  (chkN_sound [] sk_nil 3 73796454459 947134802483200 33 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 3 88079639193 1124722577948800 39 NB :=
  (chkN_sound [] sk_nil 3 88079639193 1124722577948800 39 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 3 102362823927 1302310353414400 45 NB :=
  (chkN_sound [] sk_nil 3 102362823927 1302310353414400 45 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 4 2380530789 29597962577600 17 NB :=
  (chkN_sound [(3, 69035392881, 887938877328000, 31), (3, 73796454459, 947134802483200, 33), (3, 88079639193, 1124722577948800, 39), (3, 102362823927, 1302310353414400, 45)] (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 sk_nil)))) 4 2380530789 29597962577600 17 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 4 402309703341 5002069067924800 17 NB :=
  (chkN_sound [] sk_nil 4 402309703341 5002069067924800 17 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 2 247194880569 3236201873974080 111 NB :=
  (chkN_sound [] sk_nil 2 247194880569 3236201873974080 111 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 2 369658399383 4824882793924992 165 NB :=
  (chkN_sound [] sk_nil 2 369658399383 4824882793924992 165 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 437693687613 5707483305008832 195 NB :=
  (chkN_sound [] sk_nil 2 437693687613 5707483305008832 195 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 451300745259 5884003407225600 201 NB :=
  (chkN_sound [] sk_nil 2 451300745259 5884003407225600 201 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 478514860551 6237043611659136 213 NB :=
  (chkN_sound [] sk_nil 2 478514860551 6237043611659136 213 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 3 2267842941 29420017036128 25 NB :=
  (chkN_sound [(2, 247194880569, 3236201873974080, 111), (2, 369658399383, 4824882793924992, 165), (2, 437693687613, 5707483305008832, 195), (2, 451300745259, 5884003407225600, 201), (2, 478514860551, 6237043611659136, 213)] (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 sk_nil))))) 3 2267842941 29420017036128 25 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 3 2859454143 36775021295160 31 NB :=
  (chkN_sound [] sk_nil 3 2859454143 36775021295160 31 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 143662920219 1882881090312192 49 NB :=
  (chkN_sound [] sk_nil 2 143662920219 1882881090312192 49 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 21057316114653 273527705057227392 85 NB :=
  (chkN_sound [] sk_nil 2 21057316114653 273527705057227392 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near612 : Good 3 3056657877 39226689381504 33 NB :=
  (good_split (chkN_sound [(2, 143662920219, 1882881090312192, 49), (2, 21057316114653, 273527705057227392, 85)] (sk_cons near610 (sk_cons near611 sk_nil)) 3 3056657877 39226689381504 33 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3056657877 39226689381504 85 NB (by decide +kernel) rfl (by decide)))

private theorem near613 : Good 2 244434028293 3167555167556448 69 NB :=
  (chkN_sound [] sk_nil 2 244434028293 3167555167556448 69 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 2 288213257241 3726535491242880 81 NB :=
  (chkN_sound [] sk_nil 2 288213257241 3726535491242880 81 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 2 368475176979 4751332751334672 103 NB :=
  (chkN_sound [] sk_nil 2 368475176979 4751332751334672 103 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 3 3648269079 46581693640536 39 NB :=
  (chkN_sound [(2, 244434028293, 3167555167556448, 69), (2, 288213257241, 3726535491242880, 81), (2, 368475176979, 4751332751334672, 103)] (sk_cons near613 (sk_cons near614 (sk_cons near615 sk_nil))) 3 3648269079 46581693640536 39 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 3 165749738427 2112112056385356 43 NB :=
  (chkN_sound [] sk_nil 3 165749738427 2112112056385356 43 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 3 4239880281 53936697899568 45 NB :=
  (chkN_sound [] sk_nil 3 4239880281 53936697899568 45 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 3 4634287749 58840034072256 49 NB :=
  (chkN_sound [] sk_nil 3 4634287749 58840034072256 49 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 3 217811524203 2766707435439204 49 NB :=
  (chkN_sound [] sk_nil 3 217811524203 2766707435439204 49 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 4 98601867 1225834043172 17 NB :=
  (chkN_sound [(3, 2267842941, 29420017036128, 25), (3, 2859454143, 36775021295160, 31), (3, 3056657877, 39226689381504, 33), (3, 3648269079, 46581693640536, 39), (3, 165749738427, 2112112056385356, 43), (3, 4239880281, 53936697899568, 45), (3, 4634287749, 58840034072256, 49), (3, 217811524203, 2766707435439204, 49)] (sk_cons near608 (sk_cons near609 (sk_cons near612 (sk_cons near616 (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 sk_nil)))))))) 4 98601867 1225834043172 17 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 4 16663715523 207259732949644 17 NB :=
  (chkN_sound [] sk_nil 4 16663715523 207259732949644 17 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 3 21396605139 274600830200832 33 NB :=
  (chkN_sound [] sk_nil 3 21396605139 274600830200832 33 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 4 690213069 8581275943776 17 NB :=
  (chkN_sound [(3, 21396605139, 274600830200832, 33)] (sk_cons near623 sk_nil) 4 690213069 8581275943776 17 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 4 116646008661 1450892125553952 17 NB :=
  (chkN_sound [] sk_nil 4 116646008661 1450892125553952 17 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 4 4831491483 60069369248004 17 NB :=
  (chkN_sound [] sk_nil 4 4831491483 60069369248004 17 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 4 816522060627 10156318873784108 17 NB :=
  (chkN_sound [] sk_nil 4 816522060627 10156318873784108 17 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 4 33820440381 420486022377600 17 NB :=
  (chkN_sound [] sk_nil 4 33820440381 420486022377600 17 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 4 1657201578669 20603818597634976 17 NB :=
  (chkN_sound [] sk_nil 4 1657201578669 20603818597634976 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near630 : Good 2 2113759557 27728975155200 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 2113759557 27728975155200 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2113759557 27728975155200 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2113759557 27728975155200 3485 4311 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2113759557 27728975155200 4311 5109 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2113759557 27728975155200 5109 5869 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2113759557 27728975155200 5869 6641 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2113759557 27728975155200 6641 NB (by decide +kernel) rfl (by decide))))))))

private theorem near631 : Good 2 2310388353 30249791078400 49 NB :=
  (chkN_sound [] sk_nil 2 2310388353 30249791078400 49 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 108588252591 1422370384665600 49 NB :=
  (chkN_sound [] sk_nil 2 108588252591 1422370384665600 49 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 2 247801440159 3222232953830400 73 NB :=
  (chkN_sound [] sk_nil 2 247801440159 3222232953830400 73 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 2 3588475527 46635094579200 75 NB :=
  (chkN_sound [] sk_nil 2 3588475527 46635094579200 75 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 2 3883418721 50416318464000 81 NB :=
  (chkN_sound [] sk_nil 2 3883418721 50416318464000 81 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 2 389374173279 5048564090188800 91 NB :=
  (chkN_sound [] sk_nil 2 389374173279 5048564090188800 91 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 462520085391 5991349245465600 99 NB :=
  (chkN_sound [] sk_nil 2 462520085391 5991349245465600 99 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 2 4964877099 64280806041600 103 NB :=
  (chkN_sound [] sk_nil 2 4964877099 64280806041600 103 NB (by decide +kernel) rfl (by decide))

private theorem near639 : Good 2 501452586999 6492991614182400 103 NB :=
  (chkN_sound [] sk_nil 2 501452586999 6492991614182400 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near640 : Good 3 49157199 630203980800 21 NB :=
  (good_split (chkN_sound [(2, 2113759557, 27728975155200, 45), (2, 2310388353, 30249791078400, 49), (2, 108588252591, 1422370384665600, 49), (2, 247801440159, 3222232953830400, 73), (2, 3588475527, 46635094579200, 75), (2, 3883418721, 50416318464000, 81), (2, 389374173279, 5048564090188800, 91), (2, 462520085391, 5991349245465600, 99), (2, 4964877099, 64280806041600, 103), (2, 501452586999, 6492991614182400, 103)] (sk_cons near630 (sk_cons near631 (sk_cons near632 (sk_cons near633 (sk_cons near634 (sk_cons near635 (sk_cons near636 (sk_cons near637 (sk_cons near638 (sk_cons near639 sk_nil)))))))))) 3 49157199 630203980800 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 49157199 630203980800 103 NB (by decide +kernel) rfl (by decide)))

private theorem near641 : Good 3 933986781 12005385834240 21 NB :=
  (chkN_sound [] sk_nil 3 933986781 12005385834240 21 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 2 1792320632739 23269651787059200 103 NB :=
  (chkN_sound [] sk_nil 2 1792320632739 23269651787059200 103 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 2 1934286623451 25094722515456000 111 NB :=
  (chkN_sound [] sk_nil 2 1934286623451 25094722515456000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near644 : Good 3 17745748839 228133841049600 21 NB :=
  (good_split (chkN_sound [(2, 1792320632739, 23269651787059200, 103), (2, 1934286623451, 25094722515456000, 111)] (sk_cons near642 (sk_cons near643 sk_nil)) 3 17745748839 228133841049600 21 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17745748839 228133841049600 123 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near645 : Good 2 1844688573 24199832862720 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 1844688573 24199832862720 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1844688573 24199832862720 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1844688573 24199832862720 3473 4653 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1844688573 24199832862720 4653 5653 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1844688573 24199832862720 5653 6641 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1844688573 24199832862720 6641 7623 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1844688573 24199832862720 7623 NB (by decide +kernel) rfl (by decide))))))))

private theorem near646 : Good 2 3986907561 51424644833280 69 NB :=
  (chkN_sound [] sk_nil 2 3986907561 51424644833280 69 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 2 299970164403 3866679544596480 73 NB :=
  (chkN_sound [] sk_nil 2 299970164403 3866679544596480 73 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 2 4343944059 55962113495040 75 NB :=
  (chkN_sound [] sk_nil 2 4343944059 55962113495040 75 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 4700980557 60499582156800 81 NB :=
  (chkN_sound [] sk_nil 2 4700980557 60499582156800 81 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 409937405787 5273294829742080 85 NB :=
  (chkN_sound [] sk_nil 2 409937405787 5273294829742080 85 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 471347683443 6058276908226560 91 NB :=
  (chkN_sound [] sk_nil 2 471347683443 6058276908226560 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near652 : Good 3 59506083 756244776960 25 NB :=
  (good_split (chkN_sound [(2, 1844688573, 24199832862720, 33), (2, 3986907561, 51424644833280, 69), (2, 299970164403, 3866679544596480, 73), (2, 4343944059, 55962113495040, 75), (2, 4700980557, 60499582156800, 81), (2, 409937405787, 5273294829742080, 85), (2, 471347683443, 6058276908226560, 91)] (sk_cons near645 (sk_cons near646 (sk_cons near647 (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 sk_nil))))))) 3 59506083 756244776960 25 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 59506083 756244776960 91 NB (by decide +kernel) rfl (by decide)))

private theorem near653 : Good 3 31478717907 400809731788800 25 NB :=
  (chkN_sound [] sk_nil 3 31478717907 400809731788800 25 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 3 75029409 945305971200 31 NB :=
  (chkN_sound [] sk_nil 3 75029409 945305971200 31 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 3 80203851 1008326369280 33 NB :=
  (chkN_sound [] sk_nil 3 80203851 1008326369280 33 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 3 95727177 1197387563520 39 NB :=
  (chkN_sound [] sk_nil 3 95727177 1197387563520 39 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 3 111250503 1386448757760 45 NB :=
  (chkN_sound [] sk_nil 3 111250503 1386448757760 45 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 3 4783771629 59648806782720 45 NB :=
  (chkN_sound [] sk_nil 3 4783771629 59648806782720 45 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 3 205702180047 2564930201856000 45 NB :=
  (chkN_sound [] sk_nil 3 205702180047 2564930201856000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near660 : Good 4 2587221 31510199040 17 NB :=
  (good_split (chkN_sound [(3, 49157199, 630203980800, 21), (3, 933986781, 12005385834240, 21), (3, 17745748839, 228133841049600, 21), (3, 59506083, 756244776960, 25), (3, 31478717907, 400809731788800, 25), (3, 75029409, 945305971200, 31), (3, 80203851, 1008326369280, 33), (3, 95727177, 1197387563520, 39), (3, 111250503, 1386448757760, 45), (3, 4783771629, 59648806782720, 45), (3, 205702180047, 2564930201856000, 45)] (sk_cons near640 (sk_cons near641 (sk_cons near644 (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 (sk_cons near657 (sk_cons near658 (sk_cons near659 sk_nil))))))))))) 4 2587221 31510199040 17 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2587221 31510199040 45 NB (by decide +kernel) rfl (by decide)))

private theorem near661 : Good 2 556606964277 7245582585548800 69 NB :=
  (chkN_sound [] sk_nil 2 556606964277 7245582585548800 69 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 2 589837230801 7671793325875200 73 NB :=
  (chkN_sound [] sk_nil 2 589837230801 7671793325875200 73 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 2 606452364063 7884898696038400 75 NB :=
  (chkN_sound [] sk_nil 2 606452364063 7884898696038400 75 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 2 656297763849 8524214806528000 81 NB :=
  (chkN_sound [] sk_nil 2 656297763849 8524214806528000 81 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 739373430159 9589741657344000 91 NB :=
  (chkN_sound [] sk_nil 2 739373430159 9589741657344000 91 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 2 839064229731 10868373878323200 103 NB :=
  (chkN_sound [] sk_nil 2 839064229731 10868373878323200 103 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 2 905524762779 11720795358976000 111 NB :=
  (chkN_sound [] sk_nil 2 905524762779 11720795358976000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near668 : Good 3 8307566631 106552685081600 21 NB :=
  (good_split (chkN_sound [(2, 556606964277, 7245582585548800, 69), (2, 589837230801, 7671793325875200, 73), (2, 606452364063, 7884898696038400, 75), (2, 656297763849, 8524214806528000, 81), (2, 739373430159, 9589741657344000, 91), (2, 839064229731, 10868373878323200, 103), (2, 905524762779, 11720795358976000, 111)] (sk_cons near661 (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 (sk_cons near666 (sk_cons near667 sk_nil))))))) 3 8307566631 106552685081600 21 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8307566631 106552685081600 123 NB (by decide +kernel) rfl (by decide)))

private theorem near669 : Good 2 734126545971 9461878435246080 75 NB :=
  (chkN_sound [] sk_nil 2 734126545971 9461878435246080 75 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 794465714133 10229057767833600 81 NB :=
  (chkN_sound [] sk_nil 2 794465714133 10229057767833600 81 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 3 10056528027 127863222097920 25 NB :=
  (chkN_sound [(2, 734126545971, 9461878435246080, 75), (2, 794465714133, 10229057767833600, 81)] (sk_cons near669 (sk_cons near670 sk_nil)) 3 10056528027 127863222097920 25 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 3 12679970121 159829027622400 31 NB :=
  (chkN_sound [] sk_nil 3 12679970121 159829027622400 31 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 3 16177892913 202450101655040 39 NB :=
  (chkN_sound [] sk_nil 3 16177892913 202450101655040 39 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 4 437240349 5327634254080 17 NB :=
  (chkN_sound [(3, 8307566631, 106552685081600, 21), (3, 10056528027, 127863222097920, 25), (3, 12679970121, 159829027622400, 31), (3, 16177892913, 202450101655040, 39)] (sk_cons near668 (sk_cons near671 (sk_cons near672 (sk_cons near673 sk_nil)))) 4 437240349 5327634254080 17 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 4 73893618981 900372599555840 17 NB :=
  (chkN_sound [] sk_nil 4 73893618981 900372599555840 17 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 2 24141359151 316110316769280 45 NB :=
  (chkN_sound [] sk_nil 2 24141359151 316110316769280 45 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 2 61195538313 790275791923200 111 NB :=
  (chkN_sound [] sk_nil 2 61195538313 790275791923200 111 NB (by decide +kernel) rfl (by decide))

private theorem near678 : Good 3 561426957 7184325381120 33 NB :=
  (chkN_sound [(2, 24141359151, 316110316769280, 45), (2, 61195538313, 790275791923200, 111)] (sk_cons near676 (sk_cons near677 sk_nil)) 3 561426957 7184325381120 33 NB (by decide +kernel) rfl (by decide))

private theorem near679 : Good 3 670090239 8531386390080 39 NB :=
  (chkN_sound [] sk_nil 3 670090239 8531386390080 39 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 4 18110547 224510168160 17 NB :=
  (chkN_sound [(3, 561426957, 7184325381120, 33), (3, 670090239, 8531386390080, 39)] (sk_cons near678 (sk_cons near679 sk_nil)) 4 18110547 224510168160 17 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 3 94881155733 1214700609930240 33 NB :=
  (chkN_sound [] sk_nil 3 94881155733 1214700609930240 33 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 3 113245250391 1442456974292160 39 NB :=
  (chkN_sound [] sk_nil 3 113245250391 1442456974292160 39 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 3 180580264137 2277563643619200 61 NB :=
  (chkN_sound [] sk_nil 3 180580264137 2277563643619200 61 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 3 186701629023 2353482431739840 63 NB :=
  (chkN_sound [] sk_nil 3 186701629023 2353482431739840 63 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 4 3060682443 37959394060320 17 NB :=
  (chkN_sound [(3, 94881155733, 1214700609930240, 33), (3, 113245250391, 1442456974292160, 39), (3, 180580264137, 2277563643619200, 61), (3, 186701629023, 2353482431739840, 63)] (sk_cons near681 (sk_cons near682 (sk_cons near683 (sk_cons near684 sk_nil)))) 4 3060682443 37959394060320 17 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 4 517255332867 6415154771835360 17 NB :=
  (chkN_sound [] sk_nil 4 517255332867 6415154771835360 17 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 2 440285508117 5747460304896000 153 NB :=
  (chkN_sound [] sk_nil 2 440285508117 5747460304896000 153 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 2 457780296519 5974333737984000 159 NB :=
  (chkN_sound [] sk_nil 2 457780296519 5974333737984000 159 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 2 475275084921 6201207171072000 165 NB :=
  (chkN_sound [] sk_nil 2 475275084921 6201207171072000 165 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 2 580243815333 7562447769600000 201 NB :=
  (chkN_sound [] sk_nil 2 580243815333 7562447769600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 2 615233392137 8016194635776000 213 NB :=
  (chkN_sound [] sk_nil 2 615233392137 8016194635776000 213 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 3 2915798067 37812238848000 25 NB :=
  (chkN_sound [(2, 440285508117, 5747460304896000, 153), (2, 457780296519, 5974333737984000, 159), (2, 475275084921, 6201207171072000, 165), (2, 580243815333, 7562447769600000, 201), (2, 615233392137, 8016194635776000, 213)] (sk_cons near687 (sk_cons near688 (sk_cons near689 (sk_cons near690 (sk_cons near691 sk_nil))))) 3 2915798067 37812238848000 25 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 3 3676441041 47265298560000 31 NB :=
  (chkN_sound [] sk_nil 3 3676441041 47265298560000 31 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 184709468853 2419983286272000 49 NB :=
  (chkN_sound [] sk_nil 2 184709468853 2419983286272000 49 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 2 428368768191 5545795031040000 111 NB :=
  (chkN_sound [] sk_nil 2 428368768191 5545795031040000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near696 : Good 3 3929988699 50416318464000 33 NB :=
  (good_split (chkN_sound [(2, 184709468853, 2419983286272000, 49), (2, 428368768191, 5545795031040000, 111)] (sk_cons near694 (sk_cons near695 sk_nil)) 3 3929988699 50416318464000 33 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3929988699 50416318464000 127 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near697 : Good 3 4690631673 59869378176000 39 NB :=
  (good_split (chkN_sound [] sk_nil 3 4690631673 59869378176000 39 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4690631673 59869378176000 99 NB (by decide +kernel) rfl (by decide)))

private theorem near698 : Good 3 5451274647 69322437888000 45 NB :=
  (chkN_sound [] sk_nil 3 5451274647 69322437888000 45 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 3 280043388261 3555925961664000 49 NB :=
  (chkN_sound [] sk_nil 3 280043388261 3555925961664000 49 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 3 7479655911 94530597120000 61 NB :=
  (chkN_sound [] sk_nil 3 7479655911 94530597120000 61 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 4 126773829 1575509952000 17 NB :=
  (chkN_sound [(3, 2915798067, 37812238848000, 25), (3, 3676441041, 47265298560000, 31), (3, 3929988699, 50416318464000, 33), (3, 4690631673, 59869378176000, 39), (3, 5451274647, 69322437888000, 45), (3, 280043388261, 3555925961664000, 49), (3, 7479655911, 94530597120000, 61)] (sk_cons near692 (sk_cons near693 (sk_cons near696 (sk_cons near697 (sk_cons near698 (sk_cons near699 (sk_cons near700 sk_nil))))))) 4 126773829 1575509952000 17 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 4 21424777101 266381712704000 17 NB :=
  (chkN_sound [] sk_nil 4 21424777101 266381712704000 17 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 3 25735087287 330975253166400 31 NB :=
  (chkN_sound [] sk_nil 3 25735087287 330975253166400 31 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 2 2778502010193 36010107544504320 103 NB :=
  (chkN_sound [] sk_nil 2 2778502010193 36010107544504320 103 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 2 2998581377337 38834429704857600 111 NB :=
  (chkN_sound [] sk_nil 2 2998581377337 38834429704857600 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near706 : Good 3 27509920893 353040270044160 33 NB :=
  (good_split (chkN_sound [(2, 2778502010193, 36010107544504320, 103), (2, 2998581377337, 38834429704857600, 111)] (sk_cons near704 (sk_cons near705 sk_nil)) 3 27509920893 353040270044160 33 121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27509920893 353040270044160 121 NB (by decide +kernel) rfl (by decide)))

private theorem near707 : Good 3 32834421711 419235320677440 39 NB :=
  (chkN_sound [] sk_nil 3 32834421711 419235320677440 39 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 3 41708589741 529560405066240 49 NB :=
  (chkN_sound [] sk_nil 3 41708589741 529560405066240 49 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 3 52357591377 661950506332800 61 NB :=
  (chkN_sound [] sk_nil 3 52357591377 661950506332800 61 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 4 887416803 11032508438880 17 NB :=
  (chkN_sound [(3, 25735087287, 330975253166400, 31), (3, 27509920893, 353040270044160, 33), (3, 32834421711, 419235320677440, 39), (3, 41708589741, 529560405066240, 49), (3, 52357591377, 661950506332800, 61)] (sk_cons near703 (sk_cons near706 (sk_cons near707 (sk_cons near708 (sk_cons near709 sk_nil))))) 4 887416803 11032508438880 17 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 4 149973439707 1865337943209760 17 NB :=
  (chkN_sound [] sk_nil 4 149973439707 1865337943209760 17 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 4 6211917621 77231497847040 17 NB :=
  (chkN_sound [] sk_nil 4 6211917621 77231497847040 17 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 4 1049814077949 13058031556750080 17 NB :=
  (chkN_sound [] sk_nil 4 1049814077949 13058031556750080 17 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 4 43483423347 540624423704160 17 NB :=
  (chkN_sound [] sk_nil 4 43483423347 540624423704160 17 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 4 304383963429 3784374904704000 17 NB :=
  (chkN_sound [] sk_nil 4 304383963429 3784374904704000 17 NB (by decide +kernel) rfl (by decide))

private theorem near716 : Good 2 163747804311 2147546138631312 75 NB :=
  (chkN_sound [] sk_nil 2 163747804311 2147546138631312 75 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 2 177206527953 2321671501223040 81 NB :=
  (chkN_sound [] sk_nil 2 177206527953 2321671501223040 81 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 2 293848799517 3830757977018016 133 NB :=
  (chkN_sound [] sk_nil 2 293848799517 3830757977018016 133 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 2 307307523159 4004883339609744 139 NB :=
  (chkN_sound [] sk_nil 2 307307523159 4004883339609744 139 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 2 334224970443 4353134064793200 151 NB :=
  (chkN_sound [] sk_nil 2 334224970443 4353134064793200 151 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 2 338711211657 4411175852323776 153 NB :=
  (chkN_sound [] sk_nil 2 338711211657 4411175852323776 153 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 2 352169935299 4585301214915504 159 NB :=
  (chkN_sound [] sk_nil 2 352169935299 4585301214915504 159 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 2 365628658941 4759426577507232 165 NB :=
  (chkN_sound [] sk_nil 2 365628658941 4759426577507232 165 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 2 428436035937 5572011602935296 193 NB :=
  (chkN_sound [] sk_nil 2 428436035937 5572011602935296 193 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 2 432922277151 5630053390465872 195 NB :=
  (chkN_sound [] sk_nil 2 432922277151 5630053390465872 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near726 : Good 3 2243120607 29020893765288 19 NB :=
  (good_split (chkN_sound [(2, 163747804311, 2147546138631312, 75), (2, 177206527953, 2321671501223040, 81), (2, 293848799517, 3830757977018016, 133), (2, 307307523159, 4004883339609744, 139), (2, 334224970443, 4353134064793200, 151), (2, 338711211657, 4411175852323776, 153), (2, 352169935299, 4585301214915504, 159), (2, 365628658941, 4759426577507232, 165), (2, 428436035937, 5572011602935296, 193), (2, 432922277151, 5630053390465872, 195)] (sk_cons near716 (sk_cons near717 (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 (sk_cons near722 (sk_cons near723 (sk_cons near724 (sk_cons near725 sk_nil)))))))))) 3 2243120607 29020893765288 19 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2243120607 29020893765288 195 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near727 : Good 2 6341278671 83186926753920 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 6341278671 83186926753920 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6341278671 83186926753920 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6341278671 83186926753920 3485 4269 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6341278671 83186926753920 4269 NB (by decide +kernel) rfl (by decide)))))

private theorem near728 : Good 2 6931165059 90749374640640 49 NB :=
  (chkN_sound [] sk_nil 2 6931165059 90749374640640 49 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 2 513348629157 6694656991718880 61 NB :=
  (chkN_sound [] sk_nil 2 513348629157 6694656991718880 61 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 2 9880596999 128561614074240 69 NB :=
  (chkN_sound [] sk_nil 2 9880596999 128561614074240 69 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 2 10765426581 139905285904320 75 NB :=
  (chkN_sound [] sk_nil 2 10765426581 139905285904320 75 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 2 785876140413 10214976482987040 75 NB :=
  (chkN_sound [] sk_nil 2 785876140413 10214976482987040 75 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 2 11650256163 151248957734400 81 NB :=
  (chkN_sound [] sk_nil 2 11650256163 151248957734400 81 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 2 1168122519837 15145692505128480 91 NB :=
  (chkN_sound [] sk_nil 2 1168122519837 15145692505128480 91 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 2 14894631297 192842421111360 103 NB :=
  (chkN_sound [] sk_nil 2 14894631297 192842421111360 103 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 2 1504357760997 19478975144219040 103 NB :=
  (chkN_sound [] sk_nil 2 1504357760997 19478975144219040 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near737 : Good 3 147471597 1890611971680 21 NB :=
  (good_split (chkN_sound [(2, 6341278671, 83186926753920, 45), (2, 6931165059, 90749374640640, 49), (2, 513348629157, 6694656991718880, 61), (2, 9880596999, 128561614074240, 69), (2, 10765426581, 139905285904320, 75), (2, 785876140413, 10214976482987040, 75), (2, 11650256163, 151248957734400, 81), (2, 1168122519837, 15145692505128480, 91), (2, 14894631297, 192842421111360, 103), (2, 1504357760997, 19478975144219040, 103)] (sk_cons near727 (sk_cons near728 (sk_cons near729 (sk_cons near730 (sk_cons near731 (sk_cons near732 (sk_cons near733 (sk_cons near734 (sk_cons near735 (sk_cons near736 sk_nil)))))))))) 3 147471597 1890611971680 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 147471597 1890611971680 103 NB (by decide +kernel) rfl (by decide)))

private theorem near738 : Good 3 2801960343 36016158060504 21 NB :=
  (chkN_sound [] sk_nil 3 2801960343 36016158060504 21 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 3 53237246517 684401533748160 21 NB :=
  (chkN_sound [] sk_nil 3 53237246517 684401533748160 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near740 : Good 2 5534065719 72599499712512 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 5534065719 72599499712512 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5534065719 72599499712512 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5534065719 72599499712512 3473 4623 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5534065719 72599499712512 4623 NB (by decide +kernel) rfl (by decide)))))

private theorem near741 : Good 2 11960722683 154273936889088 69 NB :=
  (chkN_sound [] sk_nil 2 11960722683 154273936889088 69 NB (by decide +kernel) rfl (by decide))

private theorem near742 : Good 2 899910493209 11600038813439808 73 NB :=
  (chkN_sound [] sk_nil 2 899910493209 11600038813439808 73 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 2 13031832177 167886343085184 75 NB :=
  (chkN_sound [] sk_nil 2 13031832177 167886343085184 75 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 2 14102941671 181498749281280 81 NB :=
  (chkN_sound [] sk_nil 2 14102941671 181498749281280 81 NB (by decide +kernel) rfl (by decide))

private theorem near745 : Good 2 1229812217361 15819884734229568 85 NB :=
  (chkN_sound [] sk_nil 2 1229812217361 15819884734229568 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near746 : Good 3 178518249 2268734366016 25 NB :=
  (good_split (chkN_sound [(2, 5534065719, 72599499712512, 33), (2, 11960722683, 154273936889088, 69), (2, 899910493209, 11600038813439808, 73), (2, 13031832177, 167886343085184, 75), (2, 14102941671, 181498749281280, 81), (2, 1229812217361, 15819884734229568, 85)] (sk_cons near740 (sk_cons near741 (sk_cons near742 (sk_cons near743 (sk_cons near744 (sk_cons near745 sk_nil)))))) 3 178518249 2268734366016 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 178518249 2268734366016 89 NB (by decide +kernel) rfl (by decide)))

private theorem near747 : Good 3 225088227 2835917957520 31 NB :=
  (chkN_sound [] sk_nil 3 225088227 2835917957520 31 NB (by decide +kernel) rfl (by decide))

private theorem near748 : Good 3 240611553 3024979154688 33 NB :=
  (chkN_sound [] sk_nil 3 240611553 3024979154688 33 NB (by decide +kernel) rfl (by decide))

private theorem near749 : Good 3 7458958143 93868884393912 33 NB :=
  (chkN_sound [] sk_nil 3 7458958143 93868884393912 33 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 3 287181531 3592162746192 39 NB :=
  (chkN_sound [] sk_nil 3 287181531 3592162746192 39 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 3 13047355503 162876221360232 43 NB :=
  (chkN_sound [] sk_nil 3 13047355503 162876221360232 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near752 : Good 4 7761663 94530598584 17 NB :=
  (good_split (chkN_sound [(3, 2243120607, 29020893765288, 19), (3, 147471597, 1890611971680, 21), (3, 2801960343, 36016158060504, 21), (3, 53237246517, 684401533748160, 21), (3, 178518249, 2268734366016, 25), (3, 225088227, 2835917957520, 31), (3, 240611553, 3024979154688, 33), (3, 7458958143, 93868884393912, 33), (3, 287181531, 3592162746192, 39), (3, 13047355503, 162876221360232, 43)] (sk_cons near726 (sk_cons near737 (sk_cons near738 (sk_cons near739 (sk_cons near746 (sk_cons near747 (sk_cons near748 (sk_cons near749 (sk_cons near750 (sk_cons near751 sk_nil)))))))))) 4 7761663 94530598584 17 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 7761663 94530598584 43 NB (by decide +kernel) rfl (by decide)))

private theorem near753 : Good 3 22299257799 287692254175824 19 NB :=
  (chkN_sound [] sk_nil 3 22299257799 287692254175824 19 NB (by decide +kernel) rfl (by decide))

private theorem near754 : Good 2 1769511692403 23015380334065920 73 NB :=
  (chkN_sound [] sk_nil 2 1769511692403 23015380334065920 73 NB (by decide +kernel) rfl (by decide))

private theorem near755 : Good 2 1819357092189 23654696454456640 75 NB :=
  (chkN_sound [] sk_nil 2 1819357092189 23654696454456640 75 NB (by decide +kernel) rfl (by decide))

private theorem near756 : Good 2 1968893291547 25572644815628800 81 NB :=
  (chkN_sound [] sk_nil 2 1968893291547 25572644815628800 81 NB (by decide +kernel) rfl (by decide))

private theorem near757 : Good 2 2218120290477 28769225417582400 91 NB :=
  (chkN_sound [] sk_nil 2 2218120290477 28769225417582400 91 NB (by decide +kernel) rfl (by decide))

private theorem near758 : Good 2 2517192689193 32605122139926720 103 NB :=
  (chkN_sound [] sk_nil 2 2517192689193 32605122139926720 103 NB (by decide +kernel) rfl (by decide))

private theorem near759 : Good 2 2716574288337 35162386621489600 111 NB :=
  (chkN_sound [] sk_nil 2 2716574288337 35162386621489600 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near760 : Good 3 24922699893 319658060195360 21 NB :=
  (good_split (chkN_sound [(2, 1769511692403, 23015380334065920, 73), (2, 1819357092189, 23654696454456640, 75), (2, 1968893291547, 25572644815628800, 81), (2, 2218120290477, 28769225417582400, 91), (2, 2517192689193, 32605122139926720, 103), (2, 2716574288337, 35162386621489600, 111)] (sk_cons near754 (sk_cons near755 (sk_cons near756 (sk_cons near757 (sk_cons near758 (sk_cons near759 sk_nil)))))) 3 24922699893 319658060195360 21 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24922699893 319658060195360 113 NB (by decide +kernel) rfl (by decide)))

private theorem near761 : Good 3 30169584081 383589672234432 25 NB :=
  (chkN_sound [] sk_nil 3 30169584081 383589672234432 25 NB (by decide +kernel) rfl (by decide))

private theorem near762 : Good 3 38039910363 479487090293040 31 NB :=
  (chkN_sound [] sk_nil 3 38039910363 479487090293040 31 NB (by decide +kernel) rfl (by decide))

private theorem near763 : Good 4 1311721047 15982903009768 17 NB :=
  (chkN_sound [(3, 22299257799, 287692254175824, 19), (3, 24922699893, 319658060195360, 21), (3, 30169584081, 383589672234432, 25), (3, 38039910363, 479487090293040, 31)] (sk_cons near753 (sk_cons near760 (sk_cons near761 (sk_cons near762 sk_nil)))) 4 1311721047 15982903009768 17 NB (by decide +kernel) rfl (by decide))

private theorem near764 : Good 4 221680856943 2701117840499864 17 NB :=
  (chkN_sound [] sk_nil 4 221680856943 2701117840499864 17 NB (by decide +kernel) rfl (by decide))

private theorem near765 : Good 2 72424077453 948330964994688 45 NB :=
  (chkN_sound [] sk_nil 2 72424077453 948330964994688 45 NB (by decide +kernel) rfl (by decide))

private theorem near766 : Good 3 1684280871 21552976477152 33 NB :=
  (chkN_sound [(2, 72424077453, 948330964994688, 45)] (sk_cons near765 sk_nil) 3 1684280871 21552976477152 33 NB (by decide +kernel) rfl (by decide))

private theorem near767 : Good 3 2010270717 25594159566618 39 NB :=
  (chkN_sound [] sk_nil 3 2010270717 25594159566618 39 NB (by decide +kernel) rfl (by decide))

private theorem near768 : Good 4 54331641 673530514911 17 NB :=
  (chkN_sound [(3, 1684280871, 21552976477152, 33), (3, 2010270717, 25594159566618, 39)] (sk_cons near766 (sk_cons near767 sk_nil)) 4 54331641 673530514911 17 NB (by decide +kernel) rfl (by decide))

private theorem near769 : Good 4 9182047329 113878183944597 17 NB :=
  (chkN_sound [] sk_nil 4 9182047329 113878183944597 17 NB (by decide +kernel) rfl (by decide))

private theorem near770 : Good 4 1551765998601 19245464613561531 17 NB :=
  (chkN_sound [] sk_nil 4 1551765998601 19245464613561531 17 NB (by decide +kernel) rfl (by decide))

private theorem near771 : Good 2 1688247080793 22006723350355200 195 NB :=
  (chkN_sound [] sk_nil 2 1688247080793 22006723350355200 195 NB (by decide +kernel) rfl (by decide))

private theorem near772 : Good 2 1740731445999 22687343660160000 201 NB :=
  (chkN_sound [] sk_nil 2 1740731445999 22687343660160000 201 NB (by decide +kernel) rfl (by decide))

private theorem near773 : Good 2 1845700176411 24048584279769600 213 NB :=
  (chkN_sound [] sk_nil 2 1845700176411 24048584279769600 213 NB (by decide +kernel) rfl (by decide))

private theorem near774 : Good 2 2108122002441 27451685828793600 243 NB :=
  (chkN_sound [] sk_nil 2 2108122002441 27451685828793600 243 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near775 : Good 3 8747394201 113436718300800 25 NB :=
  (good_split (chkN_sound [(2, 1688247080793, 22006723350355200, 195), (2, 1740731445999, 22687343660160000, 201), (2, 1845700176411, 24048584279769600, 213), (2, 2108122002441, 27451685828793600, 243)] (sk_cons near771 (sk_cons near772 (sk_cons near773 (sk_cons near774 sk_nil)))) 3 8747394201 113436718300800 25 243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8747394201 113436718300800 243 NB (by decide +kernel) rfl (by decide)))

private theorem near776 : Good 3 11029323123 141795897876000 31 NB :=
  (chkN_sound [] sk_nil 3 11029323123 141795897876000 31 NB (by decide +kernel) rfl (by decide))

private theorem near777 : Good 2 931407321663 12099916618752000 81 NB :=
  (chkN_sound [] sk_nil 2 931407321663 12099916618752000 81 NB (by decide +kernel) rfl (by decide))

private theorem near778 : Good 2 1190786575797 15427393688908800 103 NB :=
  (chkN_sound [] sk_nil 2 1190786575797 15427393688908800 103 NB (by decide +kernel) rfl (by decide))

private theorem near779 : Good 2 1285106304573 16637385350784000 111 NB :=
  (chkN_sound [] sk_nil 2 1285106304573 16637385350784000 111 NB (by decide +kernel) rfl (by decide))

private theorem near780 : Good 2 1332266168961 17242381181721600 115 NB :=
  (chkN_sound [] sk_nil 2 1332266168961 17242381181721600 115 NB (by decide +kernel) rfl (by decide))

private theorem near781 : Good 2 1497325694319 19359866590003200 129 NB :=
  (chkN_sound [] sk_nil 2 1497325694319 19359866590003200 129 NB (by decide +kernel) rfl (by decide))

private theorem near782 : Good 3 11789966097 151248957734400 33 NB :=
  (chkN_sound [(2, 931407321663, 12099916618752000, 81), (2, 1190786575797, 15427393688908800, 103), (2, 1285106304573, 16637385350784000, 111), (2, 1332266168961, 17242381181721600, 115), (2, 1497325694319, 19359866590003200, 129)] (sk_cons near777 (sk_cons near778 (sk_cons near779 (sk_cons near780 (sk_cons near781 sk_nil))))) 3 11789966097 151248957734400 33 NB (by decide +kernel) rfl (by decide))

private theorem near783 : Good 3 14071895019 179608137309600 39 NB :=
  (chkN_sound [] sk_nil 3 14071895019 179608137309600 39 NB (by decide +kernel) rfl (by decide))

private theorem near784 : Good 4 380321487 4726529929200 17 NB :=
  (chkN_sound [(3, 8747394201, 113436718300800, 25), (3, 11029323123, 141795897876000, 31), (3, 11789966097, 151248957734400, 33), (3, 14071895019, 179608137309600, 39)] (sk_cons near775 (sk_cons near776 (sk_cons near782 (sk_cons near783 sk_nil)))) 4 380321487 4726529929200 17 NB (by decide +kernel) rfl (by decide))

private theorem near785 : Good 4 64274331303 799145150488400 17 NB :=
  (chkN_sound [] sk_nil 4 64274331303 799145150488400 17 NB (by decide +kernel) rfl (by decide))

private theorem near786 : Good 3 82529762679 1059120826535136 33 NB :=
  (chkN_sound [] sk_nil 3 82529762679 1059120826535136 33 NB (by decide +kernel) rfl (by decide))

private theorem near787 : Good 3 114476767587 1456291136485812 45 NB :=
  (chkN_sound [] sk_nil 3 114476767587 1456291136485812 45 NB (by decide +kernel) rfl (by decide))

private theorem near788 : Good 3 125125769223 1588681239802704 49 NB :=
  (chkN_sound [] sk_nil 3 125125769223 1588681239802704 49 NB (by decide +kernel) rfl (by decide))

private theorem near789 : Good 3 157072774131 1985851549753380 61 NB :=
  (chkN_sound [] sk_nil 3 157072774131 1985851549753380 61 NB (by decide +kernel) rfl (by decide))

private theorem near790 : Good 4 2662250409 33097525829223 17 NB :=
  (chkN_sound [(3, 82529762679, 1059120826535136, 33), (3, 114476767587, 1456291136485812, 45), (3, 125125769223, 1588681239802704, 49), (3, 157072774131, 1985851549753380, 61)] (sk_cons near786 (sk_cons near787 (sk_cons near788 (sk_cons near789 sk_nil)))) 4 2662250409 33097525829223 17 NB (by decide +kernel) rfl (by decide))

private theorem near791 : Good 4 449920319121 5596013916295021 17 NB :=
  (chkN_sound [] sk_nil 4 449920319121 5596013916295021 17 NB (by decide +kernel) rfl (by decide))

private theorem near792 : Good 4 18635752863 231694497129384 17 NB :=
  (chkN_sound [] sk_nil 4 18635752863 231694497129384 17 NB (by decide +kernel) rfl (by decide))

private theorem near793 : Good 4 130450270041 1621873296230511 17 NB :=
  (chkN_sound [] sk_nil 4 130450270041 1621873296230511 17 NB (by decide +kernel) rfl (by decide))

private theorem near794 : Good 4 913151890287 11353124889938400 17 NB :=
  (chkN_sound [] sk_nil 4 913151890287 11353124889938400 17 NB (by decide +kernel) rfl (by decide))

private theorem near795 : Good 2 3008024733987 39178206852807600 151 NB :=
  (chkN_sound [] sk_nil 2 3008024733987 39178206852807600 151 NB (by decide +kernel) rfl (by decide))

private theorem near796 : Good 2 3048400904913 39700582944178368 153 NB :=
  (chkN_sound [] sk_nil 2 3048400904913 39700582944178368 153 NB (by decide +kernel) rfl (by decide))

private theorem near797 : Good 2 3169529417691 41267711218290672 159 NB :=
  (chkN_sound [] sk_nil 2 3169529417691 41267711218290672 159 NB (by decide +kernel) rfl (by decide))

private theorem near798 : Good 2 3290657930469 42834839492402976 165 NB :=
  (chkN_sound [] sk_nil 2 3290657930469 42834839492402976 165 NB (by decide +kernel) rfl (by decide))

private theorem near799 : Good 2 3492538785099 45446719949256816 175 NB :=
  (chkN_sound [] sk_nil 2 3492538785099 45446719949256816 175 NB (by decide +kernel) rfl (by decide))

private theorem near800 : Good 3 20188085463 261188045685384 19 NB :=
  (chkN_sound [(2, 3008024733987, 39178206852807600, 151), (2, 3048400904913, 39700582944178368, 153), (2, 3169529417691, 41267711218290672, 159), (2, 3290657930469, 42834839492402976, 165), (2, 3492538785099, 45446719949256816, 175)] (sk_cons near795 (sk_cons near796 (sk_cons near797 (sk_cons near798 (sk_cons near799 sk_nil))))) 3 20188085463 261188045685384 19 NB (by decide +kernel) rfl (by decide))

private theorem near801 : Good 2 57071508039 748682345938560 45 NB :=
  (chkN_sound [] sk_nil 2 57071508039 748682345938560 45 NB (by decide +kernel) rfl (by decide))

private theorem near802 : Good 2 62380485531 816744377387520 49 NB :=
  (chkN_sound [] sk_nil 2 62380485531 816744377387520 49 NB (by decide +kernel) rfl (by decide))

private theorem near803 : Good 2 104852305467 1361240628979200 81 NB :=
  (chkN_sound [] sk_nil 2 104852305467 1361240628979200 81 NB (by decide +kernel) rfl (by decide))

private theorem near804 : Good 2 134051681673 1735581801948480 103 NB :=
  (chkN_sound [] sk_nil 2 134051681673 1735581801948480 103 NB (by decide +kernel) rfl (by decide))

private theorem near805 : Good 2 144669636657 1871705864846400 111 NB :=
  (chkN_sound [] sk_nil 2 144669636657 1871705864846400 111 NB (by decide +kernel) rfl (by decide))

private theorem near806 : Good 3 1327244373 17015507862240 21 NB :=
  (chkN_sound [(2, 57071508039, 748682345938560, 45), (2, 62380485531, 816744377387520, 49), (2, 104852305467, 1361240628979200, 81), (2, 134051681673, 1735581801948480, 103), (2, 144669636657, 1871705864846400, 111)] (sk_cons near801 (sk_cons near802 (sk_cons near803 (sk_cons near804 (sk_cons near805 sk_nil))))) 3 1327244373 17015507862240 21 NB (by decide +kernel) rfl (by decide))

private theorem near807 : Good 3 25217643087 324145424775672 21 NB :=
  (chkN_sound [] sk_nil 3 25217643087 324145424775672 21 NB (by decide +kernel) rfl (by decide))

private theorem near808 : Good 2 49806591471 653395501910016 33 NB :=
  (chkN_sound [] sk_nil 2 49806591471 653395501910016 33 NB (by decide +kernel) rfl (by decide))

private theorem near809 : Good 2 126926475039 1633488754775040 81 NB :=
  (chkN_sound [] sk_nil 2 126926475039 1633488754775040 81 NB (by decide +kernel) rfl (by decide))

private theorem near810 : Good 2 12726387452961 163573480181285568 91 NB :=
  (chkN_sound [] sk_nil 2 12726387452961 163573480181285568 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near811 : Good 3 1606664241 20418609434688 25 NB :=
  (good_split (chkN_sound [(2, 49806591471, 653395501910016, 33), (2, 126926475039, 1633488754775040, 81), (2, 12726387452961, 163573480181285568, 91)] (sk_cons near808 (sk_cons near809 (sk_cons near810 sk_nil))) 3 1606664241 20418609434688 25 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1606664241 20418609434688 93 NB (by decide +kernel) rfl (by decide)))

private theorem near812 : Good 3 2025794043 25523261793360 31 NB :=
  (chkN_sound [] sk_nil 3 2025794043 25523261793360 31 NB (by decide +kernel) rfl (by decide))

private theorem near813 : Good 3 2165503977 27224812579584 33 NB :=
  (chkN_sound [] sk_nil 3 2165503977 27224812579584 33 NB (by decide +kernel) rfl (by decide))

private theorem near814 : Good 4 69854967 850775393112 17 NB :=
  (chkN_sound [(3, 20188085463, 261188045685384, 19), (3, 1327244373, 17015507862240, 21), (3, 25217643087, 324145424775672, 21), (3, 1606664241, 20418609434688, 25), (3, 2025794043, 25523261793360, 31), (3, 2165503977, 27224812579584, 33)] (sk_cons near800 (sk_cons near806 (sk_cons near807 (sk_cons near811 (sk_cons near812 (sk_cons near813 sk_nil)))))) 4 69854967 850775393112 17 NB (by decide +kernel) rfl (by decide))

private theorem near815 : Good 3 365970172113 4603076098496768 33 NB :=
  (chkN_sound [] sk_nil 3 365970172113 4603076098496768 33 NB (by decide +kernel) rfl (by decide))

private theorem near816 : Good 3 436803108651 5466152866964912 39 NB :=
  (chkN_sound [] sk_nil 3 436803108651 5466152866964912 39 NB (by decide +kernel) rfl (by decide))

private theorem near817 : Good 3 507636045189 6329229635433056 45 NB :=
  (chkN_sound [] sk_nil 3 507636045189 6329229635433056 45 NB (by decide +kernel) rfl (by decide))

private theorem near818 : Good 4 11805489423 143846128078024 17 NB :=
  (chkN_sound [(3, 365970172113, 4603076098496768, 33), (3, 436803108651, 5466152866964912, 39), (3, 507636045189, 6329229635433056, 45)] (sk_cons near815 (sk_cons near816 (sk_cons near817 sk_nil))) 4 11805489423 143846128078024 17 NB (by decide +kernel) rfl (by decide))

private theorem near819 : Good 3 15158527839 193976789629536 33 NB :=
  (chkN_sound [] sk_nil 3 15158527839 193976789629536 33 NB (by decide +kernel) rfl (by decide))

private theorem near820 : Good 4 488984769 6061774675923 17 NB :=
  (chkN_sound [(3, 15158527839, 193976789629536, 33)] (sk_cons near819 sk_nil) 4 488984769 6061774675923 17 NB (by decide +kernel) rfl (by decide))

private theorem near821 : Good 4 82638425961 1024903662555921 17 NB :=
  (chkN_sound [] sk_nil 4 82638425961 1024903662555921 17 NB (by decide +kernel) rfl (by decide))

private theorem near822 : Good 3 126647055171 1616473246912800 39 NB :=
  (chkN_sound [] sk_nil 3 126647055171 1616473246912800 39 NB (by decide +kernel) rfl (by decide))

private theorem near823 : Good 3 147184415469 1871705864846400 45 NB :=
  (chkN_sound [] sk_nil 3 147184415469 1871705864846400 45 NB (by decide +kernel) rfl (by decide))

private theorem near824 : Good 4 3422893383 42538769655600 17 NB :=
  (chkN_sound [(3, 126647055171, 1616473246912800, 39), (3, 147184415469, 1871705864846400, 45)] (sk_cons near822 (sk_cons near823 sk_nil)) 4 3422893383 42538769655600 17 NB (by decide +kernel) rfl (by decide))

private theorem near825 : Good 4 578468981727 7192306403901200 17 NB :=
  (chkN_sound [] sk_nil 4 578468981727 7192306403901200 17 NB (by decide +kernel) rfl (by decide))

private theorem near826 : Good 4 23960253681 297877734513339 17 NB :=
  (chkN_sound [] sk_nil 4 23960253681 297877734513339 17 NB (by decide +kernel) rfl (by decide))

private theorem near827 : Good 4 167721775767 2085250488517512 17 NB :=
  (chkN_sound [] sk_nil 4 167721775767 2085250488517512 17 NB (by decide +kernel) rfl (by decide))

private theorem near828 : Good 4 1174052430369 14596859766546723 17 NB :=
  (chkN_sound [] sk_nil 4 1174052430369 14596859766546723 17 NB (by decide +kernel) rfl (by decide))

private theorem near829 : Good 2 171214524117 2246047039104000 45 NB :=
  (chkN_sound [] sk_nil 2 171214524117 2246047039104000 45 NB (by decide +kernel) rfl (by decide))

private theorem near830 : Good 2 187141456593 2450233133568000 49 NB :=
  (chkN_sound [] sk_nil 2 187141456593 2450233133568000 49 NB (by decide +kernel) rfl (by decide))

private theorem near831 : Good 3 3981733119 51046523616000 21 NB :=
  (chkN_sound [(2, 171214524117, 2246047039104000, 45), (2, 187141456593, 2450233133568000, 49)] (sk_cons near829 (sk_cons near830 sk_nil)) 3 3981733119 51046523616000 21 NB (by decide +kernel) rfl (by decide))

private theorem near832 : Good 2 149419774413 1960186506854400 33 NB :=
  (chkN_sound [] sk_nil 2 149419774413 1960186506854400 33 NB (by decide +kernel) rfl (by decide))

private theorem near833 : Good 3 4819992723 61255828339200 25 NB :=
  (chkN_sound [(2, 149419774413, 1960186506854400, 33)] (sk_cons near832 sk_nil) 3 4819992723 61255828339200 25 NB (by decide +kernel) rfl (by decide))

private theorem near834 : Good 3 6077382129 76569785424000 31 NB :=
  (chkN_sound [] sk_nil 3 6077382129 76569785424000 31 NB (by decide +kernel) rfl (by decide))

private theorem near835 : Good 3 6496511931 81674437785600 33 NB :=
  (chkN_sound [] sk_nil 3 6496511931 81674437785600 33 NB (by decide +kernel) rfl (by decide))

private theorem near836 : Good 3 352278598581 4397658009518400 43 NB :=
  (chkN_sound [] sk_nil 3 352278598581 4397658009518400 43 NB (by decide +kernel) rfl (by decide))

private theorem near837 : Good 3 9849550347 122511656678400 49 NB :=
  (chkN_sound [] sk_nil 3 9849550347 122511656678400 49 NB (by decide +kernel) rfl (by decide))

private theorem near838 : Good 3 462928866309 5760600190065600 49 NB :=
  (chkN_sound [] sk_nil 3 462928866309 5760600190065600 49 NB (by decide +kernel) rfl (by decide))

private theorem near839 : Good 4 209564901 2552326180800 17 NB :=
  (chkN_sound [(3, 3981733119, 51046523616000, 21), (3, 4819992723, 61255828339200, 25), (3, 6077382129, 76569785424000, 31), (3, 6496511931, 81674437785600, 33), (3, 352278598581, 4397658009518400, 43), (3, 9849550347, 122511656678400, 49), (3, 462928866309, 5760600190065600, 49)] (sk_cons near831 (sk_cons near833 (sk_cons near834 (sk_cons near835 (sk_cons near836 (sk_cons near837 (sk_cons near838 sk_nil))))))) 4 209564901 2552326180800 17 NB (by decide +kernel) rfl (by decide))

private theorem near840 : Good 4 35416468269 431538384481600 17 NB :=
  (chkN_sound [] sk_nil 4 35416468269 431538384481600 17 NB (by decide +kernel) rfl (by decide))

private theorem near841 : Good 4 1466954307 18185324038200 17 NB :=
  (chkN_sound [] sk_nil 4 1466954307 18185324038200 17 NB (by decide +kernel) rfl (by decide))

private theorem near842 : Good 4 247915277883 3074710989431400 17 NB :=
  (chkN_sound [] sk_nil 4 247915277883 3074710989431400 17 NB (by decide +kernel) rfl (by decide))

private theorem near843 : Good 4 10268680149 127616309040000 17 NB :=
  (chkN_sound [] sk_nil 4 10268680149 127616309040000 17 NB (by decide +kernel) rfl (by decide))

private theorem near844 : Good 4 1735406945181 21576919224080000 17 NB :=
  (chkN_sound [] sk_nil 4 1735406945181 21576919224080000 17 NB (by decide +kernel) rfl (by decide))

private theorem near845 : Good 4 71880761043 893633204052600 17 NB :=
  (chkN_sound [] sk_nil 4 71880761043 893633204052600 17 NB (by decide +kernel) rfl (by decide))

private theorem near846 : Good 4 503165327301 6255751469140800 17 NB :=
  (chkN_sound [] sk_nil 4 503165327301 6255751469140800 17 NB (by decide +kernel) rfl (by decide))

private theorem near847 : Good 3 35835598071 459418712661120 21 NB :=
  (chkN_sound [] sk_nil 3 35835598071 459418712661120 21 NB (by decide +kernel) rfl (by decide))

private theorem near848 : Good 4 1886084109 22970935633056 17 NB :=
  (chkN_sound [(3, 35835598071, 459418712661120, 21)] (sk_cons near847 sk_nil) 4 1886084109 22970935633056 17 NB (by decide +kernel) rfl (by decide))

private theorem near849 : Good 4 318748214421 3883845461324512 17 NB :=
  (chkN_sound [] sk_nil 4 318748214421 3883845461324512 17 NB (by decide +kernel) rfl (by decide))

private theorem near850 : Good 4 13202588763 163667916385524 17 NB :=
  (chkN_sound [] sk_nil 4 13202588763 163667916385524 17 NB (by decide +kernel) rfl (by decide))

private theorem near851 : Good 4 92418121341 1148546781652800 17 NB :=
  (chkN_sound [] sk_nil 4 92418121341 1148546781652800 17 NB (by decide +kernel) rfl (by decide))

private theorem near852 : Good 4 646926849387 8042698838523732 17 NB :=
  (chkN_sound [] sk_nil 4 646926849387 8042698838523732 17 NB (by decide +kernel) rfl (by decide))

private theorem near853 : Good 3 164089317483 2067384207018960 31 NB :=
  (chkN_sound [] sk_nil 3 164089317483 2067384207018960 31 NB (by decide +kernel) rfl (by decide))

private theorem near854 : Good 3 175405822137 2205209820820224 33 NB :=
  (chkN_sound [] sk_nil 3 175405822137 2205209820820224 33 NB (by decide +kernel) rfl (by decide))

private theorem near855 : Good 4 5658252327 68912806900632 17 NB :=
  (chkN_sound [(3, 164089317483, 2067384207018960, 31), (3, 175405822137, 2205209820820224, 33)] (sk_cons near853 (sk_cons near854 sk_nil)) 4 5658252327 68912806900632 17 NB (by decide +kernel) rfl (by decide))

private theorem near856 : Good 4 956244643263 11651536384221064 17 NB :=
  (chkN_sound [] sk_nil 4 956244643263 11651536384221064 17 NB (by decide +kernel) rfl (by decide))

private theorem near857 : Good 4 39607766289 491003749167003 17 NB :=
  (chkN_sound [] sk_nil 4 39607766289 491003749167003 17 NB (by decide +kernel) rfl (by decide))

private theorem near858 : Good 4 277254364023 3445640345031600 17 NB :=
  (chkN_sound [] sk_nil 4 277254364023 3445640345031600 17 NB (by decide +kernel) rfl (by decide))

private theorem near859 : Good 4 50924270943 620215262111544 17 NB :=
  (chkN_sound [] sk_nil 4 50924270943 620215262111544 17 NB (by decide +kernel) rfl (by decide))

private theorem near860 : Good 4 356469896601 4419033742544751 17 NB :=
  (chkN_sound [] sk_nil 4 356469896601 4419033742544751 17 NB (by decide +kernel) rfl (by decide))

private theorem near861 : Good 4 152772812829 1860645786336096 17 NB :=
  (chkN_sound [] sk_nil 4 152772812829 1860645786336096 17 NB (by decide +kernel) rfl (by decide))

private theorem near862 : Good 4 1069409689803 13257101227644684 17 NB :=
  (chkN_sound [] sk_nil 4 1069409689803 13257101227644684 17 NB (by decide +kernel) rfl (by decide))

private theorem near863 : Good 4 1374955315461 16745812077030720 17 NB :=
  (chkN_sound [] sk_nil 4 1374955315461 16745812077030720 17 NB (by decide +kernel) rfl (by decide))

private theorem seed_0_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 1 b < NB) : Seed 0 1 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 1 11))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 91) (s := 1102192) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1183) (s := 14407224) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 15379) (s := 187372640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 199927) (s := 2435923048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2599051) (s := 31667078352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 33787663) (s := 411672097304) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 439239619) (s := 5351737343680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5710115047) (s := 69572585546568) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 74231495611) (s := 904443612184112) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 965009442943) (s := 11757766958472184) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 2 b < NB) : Seed 0 2 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 2 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 637) (s := 7853118) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8281) (s := 102651471) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 107653) (s := 1335030060) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1399489) (s := 17355951717) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 18193357) (s := 225627933258) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 236513641) (s := 2933163693291) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3074677333) (s := 38131128573720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 39970805329) (s := 495704672019297) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 519620469277) (s := 6444160736811798) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 3 b < NB) : Seed 0 3 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 3 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4459) (s := 55109600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 57967) (s := 720361200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 753571) (s := 9368632000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9796423) (s := 121796152400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 127353499) (s := 1583353917600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1655595487) (s := 20583604865200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 21522741331) (s := 267586867184000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 279795637303) (s := 3478629277328400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 4 b < NB) : Seed 0 4 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 4 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 31213) (s := 385904974) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 405769) (s := 5044329303) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5274997) (s := 65603845580) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 68574961) (s := 852877557181) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 891474493) (s := 11087435807994) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11589168409) (s := 144136693068563) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 150659189317) (s := 1873777037455960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 5 b < NB) : Seed 0 5 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 5 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 218491) (s := 2701472592) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2840383) (s := 35312106024) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 36924979) (s := 459250340640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 480024727) (s := 5970447390648) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6240321451) (s := 77616009040752) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 81124178863) (s := 1009008310492104) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1054614325219) (s := 13117108229359680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 6 b < NB) : Seed 0 6 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 6 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1529437) (s := 18910445918) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19882681) (s := 247186543071) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 258474853) (s := 3214775806060) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3360173089) (s := 41793436224917) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 43682250157) (s := 543316021670058) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 567869252041) (s := 7063109632456891) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 7 b < NB) : Seed 0 7 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 7 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10706059) (s := 132373259200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 139178767) (s := 1730307602400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1809323971) (s := 22503454064000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 23521211623) (s := 292554358064800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 305775751099) (s := 3803216110075200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 8 b < NB) : Seed 0 8 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 8 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 74942413) (s := 926612952174) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 974251369) (s := 12112155017703) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12665267797) (s := 157524201869580) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 164648481361) (s := 2047880810943981) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 9 b < NB) : Seed 0 9 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 9 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 524596891) (s := 6486290802992) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6819759583) (s := 84785086924824) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 88656874579) (s := 1102669436508640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1152539369527) (s := 14335165981098248) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 10 b < NB) : Seed 0 10 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 10 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3672178237) (s := 45404035758718) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 47738317081) (s := 593495610274671) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 620598122053) (s := 7718686078982060) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 11 b < NB) : Seed 0 11 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 11 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 25705247659) (s := 317828250448800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 334168219567) (s := 4154469273723600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 12 b < NB) : Seed 0 12 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 12 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 179936733613) (s := 2224797753279374) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0_13 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 13 b < NB) : Seed 0 13 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 13 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1259557135291) (s := 15573584273093392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_0 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 0 a b < NB) : Seed 0 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 14 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_0_1 hb h
  · exact seed_0_2 hb h
  · exact seed_0_3 hb h
  · exact seed_0_4 hb h
  · exact seed_0_5 hb h
  · exact seed_0_6 hb h
  · exact seed_0_7 hb h
  · exact seed_0_8 hb h
  · exact seed_0_9 hb h
  · exact seed_0_10 hb h
  · exact seed_0_11 hb h
  · exact seed_0_12 hb h
  · exact seed_0_13 hb h

private theorem seed_3_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 1 b < NB) : Seed 3 1 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 1 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2457) (s := 29760640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 31941) (s := 389014080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 415233) (s := 5059308800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5398029) (s := 65773140160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 70174377) (s := 855052947840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 912266901) (s := 11115690447680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11859469713) (s := 144503977945600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 154173106269) (s := 1878551715418560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 2 b < NB) : Seed 3 2 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 2 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 17199) (s := 212044560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 223587) (s := 2771725320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2906631) (s := 36047575200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 37786203) (s := 468633623640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 491220639) (s := 6092252253360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6385868307) (s := 79199294439720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 83016287991) (s := 1029590842862400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1079211743883) (s := 13384680972357240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 3 b < NB) : Seed 3 3 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 3 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 120393) (s := 1488032000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1565109) (s := 19450704000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 20346417) (s := 252965440000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 264503421) (s := 3288657008000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3438544473) (s := 42752647392000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 44701078149) (s := 555784522384000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 581114015937) (s := 7225198897280000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 4 b < NB) : Seed 3 4 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 4 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 842751) (s := 10419944080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10955763) (s := 136203554760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 142424919) (s := 1771390493600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1851523947) (s := 23028820698520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 24069811311) (s := 299375413362480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 312907547043) (s := 3891881117993960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 5 b < NB) : Seed 3 5 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 5 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 5899257) (s := 72943328640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 76690341) (s := 953473510080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 996974433) (s := 12400365868800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12960667629) (s := 161209966532160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 168488679177) (s := 2095734775155840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 6 b < NB) : Seed 3 6 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 6 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 41294799) (s := 510607020560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 536832387) (s := 6674363197320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6978821031) (s := 86803193495200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 90724673403) (s := 1128477987367640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1179420754239) (s := 14670250307709360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 7 b < NB) : Seed 3 7 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 7 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 289063593) (s := 3574252864000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3757826709) (s := 46720591008000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 48851747217) (s := 607622986880000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 635072713821) (s := 7899354133216000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 8 b < NB) : Seed 3 8 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 8 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2023445151) (s := 25019773768080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 26304786963) (s := 327044185682760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 341962230519) (s := 4253361540573600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 9 b < NB) : Seed 3 9 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 9 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 14164116057) (s := 175138420096640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 184133508741) (s := 2289309348406080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 10 b < NB) : Seed 3 10 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 10 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 99148812399) (s := 1225968944396560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1288934561187) (s := 16025165487469320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 11 b < NB) : Seed 3 11 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 11 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 694041686793) (s := 8581782614496000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 3 a b < NB) : Seed 3 a b := by
  have hmax : a ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 12 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_3_1 hb h
  · exact seed_3_2 hb h
  · exact seed_3_3 hb h
  · exact seed_3_4 hb h
  · exact seed_3_5 hb h
  · exact seed_3_6 hb h
  · exact seed_3_7 hb h
  · exact seed_3_8 hb h
  · exact seed_3_9 hb h
  · exact seed_3_10 hb h
  · exact seed_3_11 hb h

private theorem seed_4_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 1 b < NB) : Seed 4 1 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 1 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 7371) (s := 89282032) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 95823) (s := 1167043704) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near101 (by decide +kernel)
  · exact seed_of_checks (u := 1245699) (s := 15177945440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16194087) (s := 197319668008) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near162 (by decide +kernel)
  · exact seed_of_checks (u := 210523131) (s := 2565162061392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2736800703) (s := 33347113175384) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near169 (by decide +kernel)
  · exact seed_of_checks (u := 35578409139) (s := 433512477657280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 462519318807) (s := 5635662215921928) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near170 (by decide +kernel)

private theorem seed_4_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 2 b < NB) : Seed 4 2 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 2 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 51597) (s := 636134478) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 670761) (s := 8315186391) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near179 (by decide +kernel)
  · exact seed_of_checks (u := 8719893) (s := 108142861260) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 113358609) (s := 1405902634557) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near196 (by decide +kernel)
  · exact seed_of_checks (u := 1473661917) (s := 18276779687418) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19157604921) (s := 237598181374611) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near197 (by decide +kernel)
  · exact seed_of_checks (u := 249048863973) (s := 3088776403308120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 3 b < NB) : Seed 4 3 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 3 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 361179) (s := 4464101600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4695327) (s := 58352185200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near300 (by decide +kernel)
  · exact seed_of_checks (u := 61039251) (s := 758897272000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 793510263) (s := 9865983400400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near313 (by decide +kernel)
  · exact seed_of_checks (u := 10315633419) (s := 128258103069600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 134103234447) (s := 1667355658769200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near314 (by decide +kernel)
  · exact seed_of_checks (u := 1743342047811) (s := 21675623882864000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 4 b < NB) : Seed 4 4 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 4 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2528253) (s := 31259871454) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 32867289) (s := 408611176863) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near362 (by decide +kernel)
  · exact seed_of_checks (u := 427274757) (s := 5314178147180) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5554571841) (s := 69086548761301) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near366 (by decide +kernel)
  · exact seed_of_checks (u := 72209433933) (s := 898127366744874) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 938722641129) (s := 11675658000531323) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near367 (by decide +kernel)

private theorem seed_4_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 5 b < NB) : Seed 4 5 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 5 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 17697771) (s := 218830260432) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 230071023) (s := 2860424118504) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near369 (by decide +kernel)
  · exact seed_of_checks (u := 2990923299) (s := 37201144273440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 38882002887) (s := 483630506287608) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near370 (by decide +kernel)
  · exact seed_of_checks (u := 505466037531) (s := 6287212212471792) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 6 b < NB) : Seed 4 6 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 6 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 123884397) (s := 1531822983278) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1610497161) (s := 20023114709991) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near373 (by decide +kernel)
  · exact seed_of_checks (u := 20936463093) (s := 260409907157260) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 272174020209) (s := 3385438208971757) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near374 (by decide +kernel)

private theorem seed_4_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 7 b < NB) : Seed 4 7 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 7 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 867190779) (s := 10722772043200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11273480127) (s := 140161948850400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near375 (by decide +kernel)
  · exact seed_of_checks (u := 146555241651) (s := 1822871247344000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 8 b < NB) : Seed 4 8 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 8 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 6070335453) (s := 75059415462654) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 78914360889) (s := 981133787833263) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1025886691557) (s := 12760100628651180) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 9 b < NB) : Seed 4 9 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 9 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 42492348171) (s := 525415919398832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 552400526223) (s := 6867936660713304) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near376 (by decide +kernel)

private theorem seed_4_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 4 10 b < NB) : Seed 4 10 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 10 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 297446437197) (s := 3677911446952078) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_4 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 4 a b < NB) : Seed 4 a b := by
  have hmax : a ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 4 11 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_4_1 hb h
  · exact seed_4_2 hb h
  · exact seed_4_3 hb h
  · exact seed_4_4 hb h
  · exact seed_4_5 hb h
  · exact seed_4_6 hb h
  · exact seed_4_7 hb h
  · exact seed_4_8 hb h
  · exact seed_4_9 hb h
  · exact seed_4_10 hb h

private theorem seed_5_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 1 b < NB) : Seed 5 1 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 1 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 22113) (s := 267846208) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 287469) (s := 3501132576) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near448 (by decide +kernel)
  · exact seed_of_checks (u := 3737097) (s := 45533855360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 48582261) (s := 591959251552) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near488 (by decide +kernel)
  · exact seed_of_checks (u := 631569393) (s := 7695489402048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8210402109) (s := 100041381358496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near493 (by decide +kernel)
  · exact seed_of_checks (u := 106735227417) (s := 1300537976792320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1387557956421) (s := 16906993717432032) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near494 (by decide +kernel)

private theorem seed_5_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 2 b < NB) : Seed 5 2 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 2 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 154791) (s := 1908404232) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2012283) (s := 24945569604) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near506 (by decide +kernel)
  · exact seed_of_checks (u := 26159679) (s := 324428719440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 340075827) (s := 4217709667308) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near519 (by decide +kernel)
  · exact seed_of_checks (u := 4420985751) (s := 54830361989592) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 57472814763) (s := 712794842179284) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near520 (by decide +kernel)
  · exact seed_of_checks (u := 747146591919) (s := 9266333084645280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 3 b < NB) : Seed 5 3 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 3 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1083537) (s := 13392310400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 14085981) (s := 175056628800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near596 (by decide +kernel)
  · exact seed_of_checks (u := 183117753) (s := 2276692768000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2380530789) (s := 29597962577600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near601 (by decide +kernel)
  · exact seed_of_checks (u := 30946900257) (s := 384774470102400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 402309703341) (s := 5002069067924800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near602 (by decide +kernel)

private theorem seed_5_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 4 b < NB) : Seed 5 4 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 4 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 7584759) (s := 93779653576) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 98601867) (s := 1225834043172) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near621 (by decide +kernel)
  · exact seed_of_checks (u := 1281824271) (s := 15942541107920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16663715523) (s := 207259732949644) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near622 (by decide +kernel)
  · exact seed_of_checks (u := 216628301799) (s := 2694383226892056) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 5 b < NB) : Seed 5 5 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 5 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 53093313) (s := 656491055808) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 690213069) (s := 8581275943776) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near624 (by decide +kernel)
  · exact seed_of_checks (u := 8972769897) (s := 111603479487360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 116646008661) (s := 1450892125553952) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near625 (by decide +kernel)
  · exact seed_of_checks (u := 1516398112593) (s := 18861644524419648) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 6 b < NB) : Seed 5 6 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 6 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 371653191) (s := 4595470871432) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4831491483) (s := 60069369248004) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near626 (by decide +kernel)
  · exact seed_of_checks (u := 62809389279) (s := 781230048143440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 816522060627) (s := 10156318873784108) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near627 (by decide +kernel)

private theorem seed_5_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 7 b < NB) : Seed 5 7 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 7 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2601572337) (s := 32168329580800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 33820440381) (s := 420486022377600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near628 (by decide +kernel)
  · exact seed_of_checks (u := 439665724953) (s := 5468616028736000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 8 b < NB) : Seed 5 8 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 8 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 18211006359) (s := 225178340546376) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 236743082667) (s := 2943402594284772) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 9 b < NB) : Seed 5 9 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 9 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 127477044513) (s := 1576248417305408) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1657201578669) (s := 20603818597634976) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near629 (by decide +kernel)

private theorem seed_5_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 5 10 b < NB) : Seed 5 10 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 10 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 892339311591) (s := 11033738954618632) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_5 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 5 a b < NB) : Seed 5 a b := by
  have hmax : a ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 5 11 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_5_1 hb h
  · exact seed_5_2 hb h
  · exact seed_5_3 hb h
  · exact seed_5_4 hb h
  · exact seed_5_5 hb h
  · exact seed_5_6 hb h
  · exact seed_5_7 hb h
  · exact seed_5_8 hb h
  · exact seed_5_9 hb h
  · exact seed_5_10 hb h

private theorem seed_6_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 1 b < NB) : Seed 6 1 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 1 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 66339) (s := 803538736) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 862407) (s := 10503399192) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11211291) (s := 136601585120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 145746783) (s := 1775878002184) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1894708179) (s := 23086471424016) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 24631206327) (s := 300124185907832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 320205682251) (s := 3901614474197440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 2 b < NB) : Seed 6 2 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 2 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 464373) (s := 5725213494) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6036849) (s := 74836719243) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 78479037) (s := 973286293980) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1020227481) (s := 12653130765561) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 13262957253) (s := 164491108896114) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 172418444289) (s := 2138384824593303) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 3 b < NB) : Seed 6 3 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 3 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3250611) (s := 40176936800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 42257943) (s := 525169959600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 549353259) (s := 6830079256000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7141592367) (s := 88793900109200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 92840700771) (s := 1154323571200800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1206929110023) (s := 15006209295391600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 4 b < NB) : Seed 6 4 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 4 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 22754277) (s := 281338999942) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 295805601) (s := 3677502642099) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3845472813) (s := 47827629990140) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 49991146569) (s := 621779285514673) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 649884905397) (s := 8083150807333602) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 5 b < NB) : Seed 6 5 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 5 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 159279939) (s := 1969473441936) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2070639207) (s := 25743831419592) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 26918309691) (s := 334810485129120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 349938025983) (s := 4352676983352984) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 6 b < NB) : Seed 6 6 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 6 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1114959573) (s := 13786414535894) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 14494474449) (s := 180208132862043) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 188428167837) (s := 2343690471101980) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 7 b < NB) : Seed 6 7 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 7 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 7804717011) (s := 96505002193600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 101461321143) (s := 1261458242959200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1318997174859) (s := 16405850372912000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 8 b < NB) : Seed 6 8 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 8 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 54633019077) (s := 675535115797542) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 710229248001) (s := 8830209013639299) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 6 9 b < NB) : Seed 6 9 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 9 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 382431133539) (s := 4728745911025136) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_6 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 6 a b < NB) : Seed 6 a b := by
  have hmax : a ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 6 10 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_6_1 hb h
  · exact seed_6_2 hb h
  · exact seed_6_3 hb h
  · exact seed_6_4 hb h
  · exact seed_6_5 hb h
  · exact seed_6_6 hb h
  · exact seed_6_7 hb h
  · exact seed_6_8 hb h
  · exact seed_6_9 hb h

private theorem seed_7_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 1 b < NB) : Seed 7 1 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 1 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 199017) (s := 2410616320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2587221) (s := 31510199040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near660 (by decide +kernel)
  · exact seed_of_checks (u := 33633873) (s := 409804774400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 437240349) (s := 5327634254080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near674 (by decide +kernel)
  · exact seed_of_checks (u := 5684124537) (s := 69259417489920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 73893618981) (s := 900372599555840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near675 (by decide +kernel)
  · exact seed_of_checks (u := 960617046753) (s := 11704843966412800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 2 b < NB) : Seed 7 2 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 2 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1393119) (s := 17175641280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 18110547) (s := 224510168160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near680 (by decide +kernel)
  · exact seed_of_checks (u := 235437111) (s := 2919859017600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3060682443) (s := 37959394060320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near685 (by decide +kernel)
  · exact seed_of_checks (u := 39788871759) (s := 493473349615680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 517255332867) (s := 6415154771835360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near686 (by decide +kernel)

private theorem seed_7_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 3 b < NB) : Seed 7 3 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 3 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9751833) (s := 120530816000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 126773829) (s := 1575509952000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near701 (by decide +kernel)
  · exact seed_of_checks (u := 1648059777) (s := 20490238720000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 21424777101) (s := 266381712704000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near702 (by decide +kernel)
  · exact seed_of_checks (u := 278522102313) (s := 3462970874496000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 4 b < NB) : Seed 7 4 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 4 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 68262831) (s := 844017039040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 887416803) (s := 11032508438880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near710 (by decide +kernel)
  · exact seed_of_checks (u := 11536418439) (s := 143482896636800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 149973439707) (s := 1865337943209760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near711 (by decide +kernel)

private theorem seed_7_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 5 b < NB) : Seed 7 5 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 5 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 477839817) (s := 5908420600320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6211917621) (s := 77231497847040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near712 (by decide +kernel)
  · exact seed_of_checks (u := 80754929073) (s := 1004431502054400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1049814077949) (s := 13058031556750080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near713 (by decide +kernel)

private theorem seed_7_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 6 b < NB) : Seed 7 6 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 6 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3344878719) (s := 41359245529280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 43483423347) (s := 540624423704160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near714 (by decide +kernel)
  · exact seed_of_checks (u := 565284503511) (s := 7031071739977600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 7 b < NB) : Seed 7 7 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 7 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 23414151033) (s := 289515020032000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 304383963429) (s := 3784374904704000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near715 (by decide +kernel)

private theorem seed_7_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 8 b < NB) : Seed 7 8 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 8 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 163899057231) (s := 2026605441551040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 7 9 b < NB) : Seed 7 9 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 9 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1147293400617) (s := 14186238392184320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_7 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 7 a b < NB) : Seed 7 a b := by
  have hmax : a ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 7 10 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_7_1 hb h
  · exact seed_7_2 hb h
  · exact seed_7_3 hb h
  · exact seed_7_4 hb h
  · exact seed_7_5 hb h
  · exact seed_7_6 hb h
  · exact seed_7_7 hb h
  · exact seed_7_8 hb h
  · exact seed_7_9 hb h

private theorem seed_8_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 1 b < NB) : Seed 8 1 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 1 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 597051) (s := 7231849072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7761663) (s := 94530598584) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near752 (by decide +kernel)
  · exact seed_of_checks (u := 100901619) (s := 1229414342240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1311721047) (s := 15982903009768) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near763 (by decide +kernel)
  · exact seed_of_checks (u := 17052373611) (s := 207778255687632) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 221680856943) (s := 2701117840499864) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near764 (by decide +kernel)

private theorem seed_8_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 2 b < NB) : Seed 8 2 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 2 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4179357) (s := 51526924638) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 54331641) (s := 673530514911) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near768 (by decide +kernel)
  · exact seed_of_checks (u := 706311333) (s := 8759577188460) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9182047329) (s := 113878183944597) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near769 (by decide +kernel)
  · exact seed_of_checks (u := 119366615277) (s := 1480420071774378) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1551765998601) (s := 19245464613561531) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near770 (by decide +kernel)

private theorem seed_8_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 3 b < NB) : Seed 8 3 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 3 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 29255499) (s := 361592453600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 380321487) (s := 4726529929200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near784 (by decide +kernel)
  · exact seed_of_checks (u := 4944179331) (s := 61470717112000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 64274331303) (s := 799145150488400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near785 (by decide +kernel)
  · exact seed_of_checks (u := 835566306939) (s := 10388912784381600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_8_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 4 b < NB) : Seed 8 4 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 4 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 204788493) (s := 2532051156334) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2662250409) (s := 33097525829223) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near790 (by decide +kernel)
  · exact seed_of_checks (u := 34609255317) (s := 430448696576780) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 449920319121) (s := 5596013916295021) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near791 (by decide +kernel)

private theorem seed_8_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 5 b < NB) : Seed 8 5 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 5 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1433519451) (s := 17725262075472) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 18635752863) (s := 231694497129384) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near792 (by decide +kernel)
  · exact seed_of_checks (u := 242264787219) (s := 3013294552830240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_8_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 6 b < NB) : Seed 8 6 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 6 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10034636157) (s := 124077738509438) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 130450270041) (s := 1621873296230511) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near793 (by decide +kernel)
  · exact seed_of_checks (u := 1695853510533) (s := 21093215546604460) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_8_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 7 b < NB) : Seed 8 7 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 7 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 70242453099) (s := 868545073547200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 913151890287) (s := 11353124889938400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near794 (by decide +kernel)

private theorem seed_8_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 8 8 b < NB) : Seed 8 8 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 8 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 491697171693) (s := 6079816418811534) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_8 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 8 a b < NB) : Seed 8 a b := by
  have hmax : a ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 8 9 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_8_1 hb h
  · exact seed_8_2 hb h
  · exact seed_8_3 hb h
  · exact seed_8_4 hb h
  · exact seed_8_5 hb h
  · exact seed_8_6 hb h
  · exact seed_8_7 hb h
  · exact seed_8_8 hb h

private theorem seed_9_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 1 b < NB) : Seed 9 1 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 1 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1791153) (s := 21695547328) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 23284989) (s := 283591797216) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 302704857) (s := 3688243045760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3935163141) (s := 47948709276832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 51157120833) (s := 623334770280768) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 665042570829) (s := 8103353563331936) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 2 b < NB) : Seed 9 2 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 2 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 12538071) (s := 154580774712) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 162994923) (s := 2020591555164) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2118933999) (s := 26278731701040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 27546141987) (s := 341634553597428) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 358099845831) (s := 4441260238250472) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 3 b < NB) : Seed 9 3 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 3 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 87766497) (s := 1084777366400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1140964461) (s := 14179589860800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 14832537993) (s := 184412152288000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 192822993909) (s := 2397435463841600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 4 b < NB) : Seed 9 4 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 4 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 614365479) (s := 7596153508216) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7986751227) (s := 99292578000252) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 103827765951) (s := 1291346096396720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1349760957363) (s := 16788041835550804) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 5 b < NB) : Seed 9 5 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 5 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4300558353) (s := 53175786500928) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 55907258589) (s := 695083494976416) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 726794361657) (s := 9039883705157760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 6 b < NB) : Seed 9 6 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 6 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 30103908471) (s := 372233217449912) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 391350810123) (s := 4865619913809564) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 7 b < NB) : Seed 9 7 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 7 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 210727359297) (s := 2605635234092800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 9 8 b < NB) : Seed 9 8 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 8 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1475091515079) (s := 18239449350593016) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_9 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 9 a b < NB) : Seed 9 a b := by
  have hmax : a ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 9 9 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_9_1 hb h
  · exact seed_9_2 hb h
  · exact seed_9_3 hb h
  · exact seed_9_4 hb h
  · exact seed_9_5 hb h
  · exact seed_9_6 hb h
  · exact seed_9_7 hb h
  · exact seed_9_8 hb h

private theorem seed_10_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 1 b < NB) : Seed 10 1 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 1 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 5373459) (s := 65086642096) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 69854967) (s := 850775393112) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near814 (by decide +kernel)
  · exact seed_of_checks (u := 908114571) (s := 11064729156320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11805489423) (s := 143846128078024) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near818 (by decide +kernel)
  · exact seed_of_checks (u := 153471362499) (s := 1870004314060176) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_10_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 2 b < NB) : Seed 10 2 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 2 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 37614213) (s := 463742324934) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 488984769) (s := 6061774675923) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near820 (by decide +kernel)
  · exact seed_of_checks (u := 6356801997) (s := 78836195238780) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 82638425961) (s := 1024903662555921) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near821 (by decide +kernel)
  · exact seed_of_checks (u := 1074299537493) (s := 13323780737678754) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_10_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 3 b < NB) : Seed 10 3 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 3 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 263299491) (s := 3254332104800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3422893383) (s := 42538769655600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near824 (by decide +kernel)
  · exact seed_of_checks (u := 44497613979) (s := 553236457816000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 578468981727) (s := 7192306403901200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near825 (by decide +kernel)

private theorem seed_10_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 4 b < NB) : Seed 10 4 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 4 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1843096437) (s := 22788460563862) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 23960253681) (s := 297877734513339) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near826 (by decide +kernel)
  · exact seed_of_checks (u := 311483297853) (s := 3874038295856540) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_10_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 5 b < NB) : Seed 10 5 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 5 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 12901675059) (s := 159527359777296) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 167721775767) (s := 2085250488517512) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near827 (by decide +kernel)

private theorem seed_10_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 6 b < NB) : Seed 10 6 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 6 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 90311725413) (s := 1116699654271334) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1174052430369) (s := 14596859766546723) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near828 (by decide +kernel)

private theorem seed_10_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 10 7 b < NB) : Seed 10 7 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 7 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 632182077891) (s := 7816905715729600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_10 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 10 a b < NB) : Seed 10 a b := by
  have hmax : a ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 10 8 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_10_1 hb h
  · exact seed_10_2 hb h
  · exact seed_10_3 hb h
  · exact seed_10_4 hb h
  · exact seed_10_5 hb h
  · exact seed_10_6 hb h
  · exact seed_10_7 hb h

private theorem seed_11_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 1 b < NB) : Seed 11 1 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 1 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 16120377) (s := 195259926400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 209564901) (s := 2552326180800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near839 (by decide +kernel)
  · exact seed_of_checks (u := 2724343713) (s := 33194187488000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 35416468269) (s := 431538384481600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near840 (by decide +kernel)
  · exact seed_of_checks (u := 460414087497) (s := 5610012945398400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_11_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 2 b < NB) : Seed 11 2 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 2 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 112842639) (s := 1391226975600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1466954307) (s := 18185324038200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near841 (by decide +kernel)
  · exact seed_of_checks (u := 19070405991) (s := 236508585852000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 247915277883) (s := 3074710989431400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near842 (by decide +kernel)

private theorem seed_11_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 3 b < NB) : Seed 11 3 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 3 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 789898473) (s := 9762996320000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 10268680149) (s := 127616309040000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near843 (by decide +kernel)
  · exact seed_of_checks (u := 133492841937) (s := 1659709374400000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1735406945181) (s := 21576919224080000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near844 (by decide +kernel)

private theorem seed_11_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 4 b < NB) : Seed 11 4 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 4 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 5529289311) (s := 68365381730800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 71880761043) (s := 893633204052600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near845 (by decide +kernel)
  · exact seed_of_checks (u := 934449893559) (s := 11622114894236000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_11_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 5 b < NB) : Seed 11 5 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 5 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 38705025177) (s := 478582079606400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 503165327301) (s := 6255751469140800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near846 (by decide +kernel)

private theorem seed_11_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 11 6 b < NB) : Seed 11 6 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 6 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 270935176239) (s := 3350098964735600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_11 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 11 a b < NB) : Seed 11 a b := by
  have hmax : a ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 11 7 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_11_1 hb h
  · exact seed_11_2 hb h
  · exact seed_11_3 hb h
  · exact seed_11_4 hb h
  · exact seed_11_5 hb h
  · exact seed_11_6 hb h

private theorem seed_12_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 1 b < NB) : Seed 12 1 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 1 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 48361131) (s := 585779779312) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 628694703) (s := 7656978543864) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8173031139) (s := 99582562483040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 106249404807) (s := 1294615153692328) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1381242262491) (s := 16830038839413072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 2 b < NB) : Seed 12 2 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 2 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 338527917) (s := 4173680927598) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4400862921) (s := 54555972125031) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 57211217973) (s := 709525757691660) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 743745833649) (s := 9224132970057837) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 3 b < NB) : Seed 12 3 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 3 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2369695419) (s := 29288988965600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 30806040447) (s := 382848927193200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 400478525811) (s := 4979128124152000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 4 b < NB) : Seed 12 4 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 4 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 16587867933) (s := 205096145231614) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 215642283129) (s := 2680899612670383) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 5 b < NB) : Seed 12 5 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 5 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 116115075531) (s := 1435746239093712) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1509495981903) (s := 18767254411010664) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 12 6 b < NB) : Seed 12 6 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 6 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 812805528717) (s := 10050296896128398) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_12 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 12 a b < NB) : Seed 12 a b := by
  have hmax : a ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 12 7 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_12_1 hb h
  · exact seed_12_2 hb h
  · exact seed_12_3 hb h
  · exact seed_12_4 hb h
  · exact seed_12_5 hb h
  · exact seed_12_6 hb h

private theorem seed_13_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 1 b < NB) : Seed 13 1 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 1 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 145083393) (s := 1757339338048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1886084109) (s := 22970935633056) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near848 (by decide +kernel)
  · exact seed_of_checks (u := 24519093417) (s := 298747687468160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 318748214421) (s := 3883845461324512) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near849 (by decide +kernel)

private theorem seed_13_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 2 b < NB) : Seed 13 2 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 2 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1015583751) (s := 12521042783592) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 13202588763) (s := 163667916385524) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near850 (by decide +kernel)
  · exact seed_of_checks (u := 171633653919) (s := 2128577273210640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_13_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 3 b < NB) : Seed 13 3 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 3 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 7109086257) (s := 87866966902400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 92418121341) (s := 1148546781652800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near851 (by decide +kernel)
  · exact seed_of_checks (u := 1201435577433) (s := 14937384373408000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_13_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 4 b < NB) : Seed 13 4 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 4 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 49763603799) (s := 615288435734056) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 646926849387) (s := 8042698838523732) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near852 (by decide +kernel)

private theorem seed_13_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 13 5 b < NB) : Seed 13 5 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 5 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 348345226593) (s := 4307238717555648) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_13 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 13 a b < NB) : Seed 13 a b := by
  have hmax : a ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 13 6 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_13_1 hb h
  · exact seed_13_2 hb h
  · exact seed_13_3 hb h
  · exact seed_13_4 hb h
  · exact seed_13_5 hb h

private theorem seed_14_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 14 1 b < NB) : Seed 14 1 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 1 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 435250179) (s := 5272018014256) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5658252327) (s := 68912806900632) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near855 (by decide +kernel)
  · exact seed_of_checks (u := 73557280251) (s := 896243062423520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 956244643263) (s := 11651536384221064) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near856 (by decide +kernel)

private theorem seed_14_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 14 2 b < NB) : Seed 14 2 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 2 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3046751253) (s := 37563128351574) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 39607766289) (s := 491003749167003) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near857 (by decide +kernel)
  · exact seed_of_checks (u := 514900961757) (s := 6385731819767580) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_14_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 14 3 b < NB) : Seed 14 3 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 3 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 21327258771) (s := 263600900712800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 277254364023) (s := 3445640345031600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near858 (by decide +kernel)

private theorem seed_14_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 14 4 b < NB) : Seed 14 4 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 4 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 149290811397) (s := 1845865307241382) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_14_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 14 5 b < NB) : Seed 14 5 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 5 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1045035679779) (s := 12921716152941456) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_14 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 14 a b < NB) : Seed 14 a b := by
  have hmax : a ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 14 6 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_14_1 hb h
  · exact seed_14_2 hb h
  · exact seed_14_3 hb h
  · exact seed_14_4 hb h
  · exact seed_14_5 hb h

private theorem seed_15_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 15 1 b < NB) : Seed 15 1 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 15 1 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1305750537) (s := 15816054042880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16974756981) (s := 206738420703360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 220671840753) (s := 2688729187289600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_15_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 15 2 b < NB) : Seed 15 2 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 15 2 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9140253759) (s := 112689385055520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 118823298867) (s := 1473011247511440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1544702885271) (s := 19157195459438400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_15_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 15 3 b < NB) : Seed 15 3 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 15 3 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 63981776313) (s := 790802702144000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 831763092069) (s := 10336921035168000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_15_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 15 4 b < NB) : Seed 15 4 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 15 4 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 447872434191) (s := 5537595921763360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_15 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 15 a b < NB) : Seed 15 a b := by
  have hmax : a ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 15 5 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_15_1 hb h
  · exact seed_15_2 hb h
  · exact seed_15_3 hb h
  · exact seed_15_4 hb h

private theorem seed_16_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 16 1 b < NB) : Seed 16 1 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 16 1 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3917251611) (s := 47448162128752) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 50924270943) (s := 620215262111544) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near859 (by decide +kernel)
  · exact seed_of_checks (u := 662015522259) (s := 8066187561887840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_16_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 16 2 b < NB) : Seed 16 2 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 16 2 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 27420761277) (s := 338068155167358) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 356469896601) (s := 4419033742544751) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near860 (by decide +kernel)

private theorem seed_16_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 16 3 b < NB) : Seed 16 3 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 16 3 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 191945328939) (s := 2372408106437600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_16_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 16 4 b < NB) : Seed 16 4 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 16 4 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1343617302573) (s := 16612787765329294) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_16 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 16 a b < NB) : Seed 16 a b := by
  have hmax : a ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 16 5 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_16_1 hb h
  · exact seed_16_2 hb h
  · exact seed_16_3 hb h
  · exact seed_16_4 hb h

private theorem seed_17_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 17 1 b < NB) : Seed 17 1 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 17 1 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11751754833) (s := 142344486386368) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 152772812829) (s := 1860645786336096) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near861 (by decide +kernel)

private theorem seed_17_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 17 2 b < NB) : Seed 17 2 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 17 2 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 82262283831) (s := 1014204465502872) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1069409689803) (s := 13257101227644684) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near862 (by decide +kernel)

private theorem seed_17_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 17 3 b < NB) : Seed 17 3 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 17 3 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 575835986817) (s := 7117224319318400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_17 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 17 a b < NB) : Seed 17 a b := by
  have hmax : a ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 17 4 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_17_1 hb h
  · exact seed_17_2 hb h
  · exact seed_17_3 hb h

private theorem seed_18_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 18 1 b < NB) : Seed 18 1 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 18 1 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 35255264499) (s := 427033459159216) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 458318438487) (s := 5581937359009752) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_18_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 18 2 b < NB) : Seed 18 2 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 18 2 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 246786851493) (s := 3042613396509414) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_18_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 18 3 b < NB) : Seed 18 3 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 18 3 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1727507960451) (s := 21351672957960800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_18 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 18 a b < NB) : Seed 18 a b := by
  have hmax : a ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 18 4 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_18_1 hb h
  · exact seed_18_2 hb h
  · exact seed_18_3 hb h

private theorem seed_19_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 19 1 b < NB) : Seed 19 1 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 19 1 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 105765793497) (s := 1281100377477760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1374955315461) (s := 16745812077030720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near863 (by decide +kernel)

private theorem seed_19_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 19 2 b < NB) : Seed 19 2 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 19 2 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 740360554479) (s := 9127840189529040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_19 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 19 a b < NB) : Seed 19 a b := by
  have hmax : a ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 19 3 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_19_1 hb h
  · exact seed_19_2 hb h

private theorem seed_20_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 20 1 b < NB) : Seed 20 1 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 20 1 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 317297380491) (s := 3843301132433392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_20 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 20 a b < NB) : Seed 20 a b := by
  have hmax : a ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 20 2 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_20_1 hb h

private theorem seed_21_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 21 1 b < NB) : Seed 21 1 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 21 1 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 951892141473) (s := 11529903397300288) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_21 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 21 a b < NB) : Seed 21 a b := by
  have hmax : a ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 21 2 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_21_1 hb h

private theorem seed_all {t a b : ℕ} (ht : t = 0 ∨ 3 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size t a b < NB) : Seed t a b := by
  have hmax : t ≤ 21 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 22 1 1))
      (lt_of_le_of_lt (size_mono hbig ha hb) h)
  interval_cases t
  · exact seed_0 ha hb h
  · omega
  · omega
  · exact seed_3 ha hb h
  · exact seed_4 ha hb h
  · exact seed_5 ha hb h
  · exact seed_6 ha hb h
  · exact seed_7 ha hb h
  · exact seed_8 ha hb h
  · exact seed_9 ha hb h
  · exact seed_10 ha hb h
  · exact seed_11 ha hb h
  · exact seed_12 ha hb h
  · exact seed_13 ha hb h
  · exact seed_14 ha hb h
  · exact seed_15 ha hb h
  · exact seed_16 ha hb h
  · exact seed_17 ha hb h
  · exact seed_18 ha hb h
  · exact seed_19 ha hb h
  · exact seed_20 ha hb h
  · exact seed_21 ha hb h


private lemma nd_zero {q t a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 6561 * (3 ^ t * (7 ^ a * 13 ^ b)) := by
  rw [show 6561 * (3 ^ t * (7 ^ a * 13 ^ b)) = 3 ^ (8 + t) * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sigma8 (t a b : ℕ) :
    ∑ d ∈ (6561 * (3 ^ t * (7 ^ a * 13 ^ b))).divisors, d =
      sigmaPE 3 (8 + t) * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 3 ^ (8 + t) * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  have h7 : ¬ 7 ∣ 3 ^ (8 + t) := not_dvd_pow (by decide) (by decide) (by decide)
  rw [show 6561 * (3 ^ t * (7 ^ a * 13 ^ b)) = 3 ^ (8 + t) * 7 ^ a * 13 ^ b by ring,
    sig_mul_pow (by decide) hn, sig_mul_pow (by decide) h7,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]

private lemma core {t a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ht : t = 0 ∨ 3 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 6561 * (3 ^ t * (7 ^ a * 13 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (6561 * (3 ^ t * (7 ^ a * 13 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (6561 * (3 ^ t * (7 ^ a * 13 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 3 ^ t * (7 ^ a * 13 ^ b) := by
    have hu : 91 ≤ 7 ^ a * 13 ^ b :=
      Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
    exact hu.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h2457 : 2457 ∣ 6561 * (3 ^ t * (7 ^ a * 13 ^ b)) :=
    (base_dvd ha hb).trans ⟨243 * 3 ^ t, by ring⟩
  have hcov : Cov (6561 * (3 ^ t * (7 ^ a * 13 ^ b))) := by
    rw [show 6561 * (3 ^ t * (7 ^ a * 13 ^ b)) = 7 ^ a * 13 ^ b * 3 ^ (3 + (5 + t)) by ring]
    exact cov3 ha hb (5 + t)
  have small : 6561 * (3 ^ t * (7 ^ a * 13 ^ b)) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 6561 * (3 ^ t * (7 ^ a * 13 ^ b)) * 17 ^ 4 =
      6561 * (3 ^ t * (7 ^ a * 13 ^ b) * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ht ha hb small
  exact core_gen hu0 (sigma8 t a b) hcov h2457 (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef


end Odd8

open Odd8

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro ten nine xs ys ⟨hxs, hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  by_cases h10 : e3 = 10
  · exact ten ((p3', e3) :: xs1) ys
      ⟨.cons ⟨h3.1, h3.2.1, h10.ge, fun _ => h10.symm⟩ hxs1, hys, hlen⟩ hsorted
  by_cases h9 : e3 = 9
  · exact nine ((p3', e3) :: xs1) ys
      ⟨.cons ⟨h3.1, h3.2.1, h9.ge, fun _ => h9.symm⟩ hxs1, hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, he3min, _⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  change 8 ≤ e3 at he3min
  obtain ⟨t, rfl⟩ : ∃ t, e3 = 8 + t := ⟨e3 - 8, by omega⟩
  have ht : t = 0 ∨ 3 ≤ t := by omega
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 6561 * (3 ^ t * (7 ^ a * 13 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ht ha hb hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

