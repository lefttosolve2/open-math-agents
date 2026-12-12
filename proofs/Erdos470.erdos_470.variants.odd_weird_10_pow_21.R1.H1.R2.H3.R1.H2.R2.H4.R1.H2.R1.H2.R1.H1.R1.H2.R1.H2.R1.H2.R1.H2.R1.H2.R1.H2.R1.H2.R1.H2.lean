import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,4,true),(7,3,true),(13,2,false)] 17 4 (10^21) →     closes [(3,4,true),(7,4,false),(13,1,false)] 17 4 (10^21) →     closes [(3,4,true),(7,2,true),(13,1,false)] 17 4 (10^21) →     closes [(3,4,true),(7,1,true),(13,1,false)] 17 4 (10^21) →     closes [(3,7,true),(7,3,true),(13,1,false)] 17 4 (10^21) →     closes [(3,7,true),(7,1,true),(13,1,false)] 17 4 (10^21) →     closes [(3,8,false),(7,1,false),(13,1,false)] 17 4 (10^21) →     closes [(3,6,true),(7,1,false),(13,1,false)] 17 4 (10^21) →     closes [(3,4,false),(7,1,false),(13,1,false)] 17 4 (10^21)

/-
Write the exponent of 3 as 4 + t. After invoking the supplied closures, the
uncovered cases are t = 0 with (a,b) = (3,1), t = 1, and t = 3 with a ≠ 1,3.
The size bound leaves 140 triples. We check two finite trees for each. The
first rules out the excess values 2, 5, 6, 15 and 18. The second verifies that
the interval of sums of distinct proper divisors lifts through the four larger
prime powers. The complement of a sum equal to the excess gives the required
pseudoperfect representation.

Adapted from the S105 interval argument and search verifiers by @adammcarter
in PR #242664. Here u contains 3 ^ t, so a feasible node must have gcd(s,u)
dividing 90. The interval cutoff uses 147 = 81 + 3 * 22.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace Odd4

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
  | u, s, _, [] => s = 2 * (81 * u) + D ∧ 81 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (81 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (81 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (81 * (u * T)) + D ∧ 81 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (81 * (u * q ^ e * T)) + D := hW
        _ = 2 * (81 * (u * (q ^ e * T))) + D := by ring
    · calc 81 * (u * (q ^ e * T)) = 81 * (u * q ^ e * T) := by ring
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
    2 * (81 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 81 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (81 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (81 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (81 * u) * (q - 1) ^ ys.length)
          = 2 * (81 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 81 * u * q ^ ys.length ≤ 81 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 81 * (u * T) := by ring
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
    have h2 : 27 ∣ 2 * (81 * (u * T)) := ⟨6 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (81 * (u * T)) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.gcd_dvd_right s u) T) _) _
    have hgD : g ∣ D := (Nat.dvd_add_right hgu).mp hgs
    exact dvd_trans hgD hD90

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  !(Nat.beq (s % 27) 0) && Nat.beq (90 % Nat.gcd s u) 0 && Nat.blt s (2 * (81 * u))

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
  let m := 81 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (81 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (81 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (81 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u ∣ 90) (h3 : s < 2 * (81 * u)) :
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
    have heq' : s * sigmaPE q e = 2 * (81 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 81 * u * q ^ e < NB := by
      calc 81 * u * q ^ e = 81 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (81 * u) - s) - 1) / (2 * (81 * u) - s)) = true then
        (s - D + (2 * (81 * u) - s) - 1) / (2 * (81 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (81 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (81 * u * q ^ j * q ^ k') NB = true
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
        have : T ≤ 81 * (u * q ^ j * T) := by
          have hp : 0 < 81 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 81 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 81 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 81 * u * q ^ j * q ^ k' ≤ 81 * (u * q ^ e * T) := by
        calc 81 * u * q ^ j * q ^ k' ≤ 81 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 81 * (u * q ^ e * T) := by ring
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

private def okL (x : ℕ) : Bool := Nat.blt (243 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 243 * x * x ≤ 243 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (81 * (u * q ^ e)) < s * sigmaPE q e ∧ 81 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (81 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 81 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (81 * (u * T)) < s * W ∧ 81 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (81 * (u * (q ^ e * T))) = 2 * (81 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 81 * (u * (q ^ e * T)) = 81 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 147 * u ≤ s) : 147 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 147 * (u * q ^ e) = (147 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 147 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 243 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 3 * u ≤ q := by omega
      have h1 : 243 * u * u ≤ 81 * (u * T) := by
        calc 243 * u * u = 81 * u * (3 * u) := by ring
          _ ≤ 81 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 81 * (u * T) := by ring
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
    have e1 : 2 * (81 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (81 * u) * (t - 1) ^ ys.length * T
          = 2 * (81 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 81 * u * t ^ ys.length ≤ 81 * u * T := Nat.mul_le_mul_left _ htT
      _ = 81 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 81 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    81 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 81 * u - 19) / 22 < q := by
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
      (if Nat.blt (s * se) (2 * (81 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 147 * u ≤ s)
    (hnext : ∀ u' s', 147 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (81 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 147 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  147 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 147 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 147 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 81 * u)
    (hs : ∑ d ∈ (81 * u).divisors, d = s) :
    ∑ d ∈ (81 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 81 * (u * q ^ e) = 81 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 81 * u) : ¬ q ∣ 81 * (u * p ^ k) := by
  rw [show 81 * (u * p ^ k) = 81 * u * p ^ k by ring]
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
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (81 * u0).divisors, d = S0)
    (hcov0 : Cov (81 * u0)) (h2457 : 2457 ∣ 81 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 81 * u0)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 81 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 81 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 81 * u0 ∣ 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 81 * u0 ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      81 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 81 * (u0 * q1 ^ e1) ∈
      (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      81 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 81 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      81 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 81 * u0) (by omega)
  have hP1 := propsum (N := 81 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 81 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 81 * u := fun u => ⟨27 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (81 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 81 * u0 * q1 ^ e1 = 81 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (81 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 81 * (u0 * q1 ^ e1) * q2 ^ e2 = 81 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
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
  let s := sigmaPE 3 (4 + t) * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {t a b u s : ℕ} (hu : 3 ^ t * (7 ^ a * 13 ^ b) = u)
    (hs : sigmaPE 3 (4 + t) * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 147 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : LGh 4 u s 17 0) : Seed t a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private def size (t a b : ℕ) := 81 * (3 ^ t * (7 ^ a * 13 ^ b)) * 17 ^ 4

private lemma size_mono {t a b k i j : ℕ} (ht : k ≤ t) (ha : i ≤ a) (hb : j ≤ b) :
    size k i j ≤ size t a b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ht) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem near0 : Good 2 9447890259717 1521457442040960 153 NB :=
  (chkN_sound [] sk_nil 2 9447890259717 1521457442040960 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 3 62568809667 10009588434480 25 NB :=
  (good_split (chkN_sound [(2, 9447890259717, 1521457442040960, 153)] (sk_cons near0 sk_nil) 3 62568809667 10009588434480 25 163 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 62568809667 10009588434480 163 NB (by decide +kernel) rfl (by decide)))

private theorem near2 : Good 3 158138836947 25062923360880 31 NB :=
  (chkN_sound [] sk_nil 3 158138836947 25062923360880 31 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 298041471 48172861440 45 NB :=
  (chkN_sound [] sk_nil 2 298041471 48172861440 45 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 551078679879 89119793664000 45 NB :=
  (chkN_sound [] sk_nil 2 551078679879 89119793664000 45 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 54690478235757 8804927225064960 55 NB :=
  (chkN_sound [] sk_nil 2 54690478235757 8804927225064960 55 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 24127496757 3876820508160 61 NB :=
  (chkN_sound [] sk_nil 2 24127496757 3876820508160 61 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 83987816211117 13495277879170560 61 NB :=
  (chkN_sound [] sk_nil 2 83987816211117 13495277879170560 61 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 464390199 74448967680 69 NB :=
  (chkN_sound [] sk_nil 2 464390199 74448967680 69 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 2084647603311 334275864883200 69 NB :=
  (chkN_sound [] sk_nil 2 2084647603311 334275864883200 69 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 139671389421837 22396484042012160 69 NB :=
  (chkN_sound [] sk_nil 2 139671389421837 22396484042012160 69 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 34940164077 5597905466880 73 NB :=
  (chkN_sound [] sk_nil 2 34940164077 5597905466880 73 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 176133367112157 28219120286860800 73 NB :=
  (chkN_sound [] sk_nil 2 176133367112157 28219120286860800 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 3 6931197 1094837760 33 NB :=
  (good_split (chkN_sound [(2, 298041471, 48172861440, 45), (2, 551078679879, 89119793664000, 45), (2, 54690478235757, 8804927225064960, 55), (2, 24127496757, 3876820508160, 61), (2, 83987816211117, 13495277879170560, 61), (2, 464390199, 74448967680, 69), (2, 2084647603311, 334275864883200, 69), (2, 139671389421837, 22396484042012160, 69), (2, 34940164077, 5597905466880, 73), (2, 176133367112157, 28219120286860800, 73)] (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 sk_nil)))))))))) 3 6931197 1094837760 33 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6931197 1094837760 73 NB (by decide +kernel) rfl (by decide)))

private theorem near14 : Good 2 8878953462561 1436612579265600 45 NB :=
  (chkN_sound [] sk_nil 2 8878953462561 1436612579265600 45 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 3 206487289827 32650285892400 33 NB :=
  (chkN_sound [(2, 8878953462561, 1436612579265600, 45)] (sk_cons near14 sk_nil) 3 206487289827 32650285892400 33 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 554272173 88408149120 69 NB :=
  (chkN_sound [] sk_nil 2 554272173 88408149120 69 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 2488127784597 396952589548800 69 NB :=
  (chkN_sound [] sk_nil 2 2488127784597 396952589548800 69 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 166704561567999 26595824799889440 69 NB :=
  (chkN_sound [] sk_nil 2 166704561567999 26595824799889440 69 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 41702776479 6647512741920 73 NB :=
  (chkN_sound [] sk_nil 2 41702776479 6647512741920 73 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 210223696230639 33510205340647200 73 NB :=
  (chkN_sound [] sk_nil 2 210223696230639 33510205340647200 73 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 234930667887279 37433909812494240 75 NB :=
  (chkN_sound [] sk_nil 2 234930667887279 37433909812494240 75 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 653544801 104009587200 81 NB :=
  (chkN_sound [] sk_nil 2 653544801 104009587200 81 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 4078773103041 649227843302400 81 NB :=
  (chkN_sound [] sk_nil 2 4078773103041 649227843302400 81 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 322223075140239 51289000921009440 81 NB :=
  (chkN_sound [] sk_nil 2 322223075140239 51289000921009440 81 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 56990761191 9065735644320 85 NB :=
  (chkN_sound [] sk_nil 2 56990761191 9065735644320 85 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 392609353844799 62453962063787040 85 NB :=
  (chkN_sound [] sk_nil 2 392609353844799 62453962063787040 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near27 : Good 3 8272719 1300119840 39 NB :=
  (good_split (chkN_sound [(2, 554272173, 88408149120, 69), (2, 2488127784597, 396952589548800, 69), (2, 166704561567999, 26595824799889440, 69), (2, 41702776479, 6647512741920, 73), (2, 210223696230639, 33510205340647200, 73), (2, 234930667887279, 37433909812494240, 75), (2, 653544801, 104009587200, 81), (2, 4078773103041, 649227843302400, 81), (2, 322223075140239, 51289000921009440, 81), (2, 56990761191, 9065735644320, 85), (2, 392609353844799, 62453962063787040, 85)] (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 sk_nil))))))))))) 3 8272719 1300119840 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8272719 1300119840 85 NB (by decide +kernel) rfl (by decide)))

private theorem near28 : Good 3 11325352311 1781164180800 39 NB :=
  (chkN_sound [] sk_nil 3 11325352311 1781164180800 39 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 3 9614241 1505401920 45 NB :=
  (chkN_sound [] sk_nil 3 9614241 1505401920 45 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 3 493903683 77220275760 49 NB :=
  (chkN_sound [] sk_nil 3 493903683 77220275760 49 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 3 1091033235747 170581231410480 49 NB :=
  (chkN_sound [] sk_nil 3 1091033235747 170581231410480 49 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 3 778306347 121150640880 61 NB :=
  (chkN_sound [] sk_nil 3 778306347 121150640880 61 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 3 2709284393907 421727433724080 61 NB :=
  (chkN_sound [] sk_nil 3 2709284393907 421727433724080 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 4 223587 34213680 17 NB :=
  (good_split (chkN_sound [(3, 62568809667, 10009588434480, 25), (3, 158138836947, 25062923360880, 31), (3, 6931197, 1094837760, 33), (3, 206487289827, 32650285892400, 33), (3, 8272719, 1300119840, 39), (3, 11325352311, 1781164180800, 39), (3, 9614241, 1505401920, 45), (3, 493903683, 77220275760, 49), (3, 1091033235747, 170581231410480, 49), (3, 778306347, 121150640880, 61), (3, 2709284393907, 421727433724080, 61)] (sk_cons near1 (sk_cons near2 (sk_cons near13 (sk_cons near15 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 sk_nil))))))))))) 4 223587 34213680 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 223587 34213680 61 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 2 63443034837 10273679343360 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 63443034837 10273679343360 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 63443034837 10273679343360 1795 3105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 63443034837 10273679343360 3105 4069 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 63443034837 10273679343360 4069 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 2 68657530851 11106680371200 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 68657530851 11106680371200 81 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 68657530851 11106680371200 1323 NB (by decide +kernel) rfl (by decide)))

private theorem near37 : Good 2 5987110506741 968086027854720 85 NB :=
  (chkN_sound [] sk_nil 2 5987110506741 968086027854720 85 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 6884003821149 1112195205671040 91 NB :=
  (chkN_sound [] sk_nil 2 6884003821149 1112195205671040 91 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 110373498963 17770688593920 129 NB :=
  (chkN_sound [] sk_nil 2 110373498963 17770688593920 129 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 131231483019 21102692705280 153 NB :=
  (chkN_sound [] sk_nil 2 131231483019 21102692705280 153 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 136445979033 21935693733120 159 NB :=
  (chkN_sound [] sk_nil 2 136445979033 21935693733120 159 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 141660475047 22768694760960 165 NB :=
  (chkN_sound [] sk_nil 2 141660475047 22768694760960 165 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 24237846555741 3895251639684480 169 NB :=
  (chkN_sound [] sk_nil 2 24237846555741 3895251639684480 169 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 26010775200501 4179304990177920 175 NB :=
  (chkN_sound [] sk_nil 2 26010775200501 4179304990177920 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 3 869082669 138833504640 25 NB :=
  (good_split (chkN_sound [(2, 63443034837, 10273679343360, 75), (2, 68657530851, 11106680371200, 81), (2, 5987110506741, 968086027854720, 85), (2, 6884003821149, 1112195205671040, 91), (2, 110373498963, 17770688593920, 129), (2, 131231483019, 21102692705280, 153), (2, 136445979033, 21935693733120, 159), (2, 141660475047, 22768694760960, 165), (2, 24237846555741, 3895251639684480, 169), (2, 26010775200501, 4179304990177920, 175)] (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 sk_nil)))))))))) 3 869082669 138833504640 25 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 869082669 138833504640 175 NB (by decide +kernel) rfl (by decide)))

private theorem near46 : Good 2 72179922908457 11625917678553600 159 NB :=
  (chkN_sound [] sk_nil 2 72179922908457 11625917678553600 159 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 74938391299863 12067408223308800 165 NB :=
  (chkN_sound [] sk_nil 2 74938391299863 12067408223308800 165 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 91489201648299 14716351491840000 201 NB :=
  (chkN_sound [] sk_nil 2 91489201648299 14716351491840000 201 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 97006138431111 15599332581350400 213 NB :=
  (chkN_sound [] sk_nil 2 97006138431111 15599332581350400 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 3 459744731901 73581757459200 25 NB :=
  (good_split (chkN_sound [(2, 72179922908457, 11625917678553600, 159), (2, 74938391299863, 12067408223308800, 165), (2, 91489201648299, 14716351491840000, 201), (2, 97006138431111, 15599332581350400, 213)] (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil)))) 3 459744731901 73581757459200 25 243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 459744731901 73581757459200 243 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 2 2420621950383 391684024965600 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 2420621950383 391684024965600 49 1383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2420621950383 391684024965600 1383 NB (by decide +kernel) rfl (by decide)))

private theorem near52 : Good 2 5523927230367 887319636530400 73 NB :=
  (chkN_sound [] sk_nil 2 5523927230367 887319636530400 73 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 79993391751 12842099179200 75 NB :=
  (chkN_sound [] sk_nil 2 79993391751 12842099179200 75 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 86568191073 13883350464000 81 NB :=
  (chkN_sound [] sk_nil 2 86568191073 13883350464000 81 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 540272080486593 86659873596288000 81 NB :=
  (chkN_sound [] sk_nil 2 540272080486593 86659873596288000 81 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 7548965421543 1210107534818400 85 NB :=
  (chkN_sound [] sk_nil 2 7548965421543 1210107534818400 85 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 8679830904927 1390244007088800 91 NB :=
  (chkN_sound [] sk_nil 2 8679830904927 1390244007088800 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 3 1095799887 173541880800 31 NB :=
  (good_split (chkN_sound [(2, 2420621950383, 391684024965600, 49), (2, 5523927230367, 887319636530400, 73), (2, 79993391751, 12842099179200, 75), (2, 86568191073, 13883350464000, 81), (2, 540272080486593, 86659873596288000, 81), (2, 7548965421543, 1210107534818400, 85), (2, 8679830904927, 1390244007088800, 91)] (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil))))))) 3 1095799887 173541880800 31 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1095799887 173541880800 91 NB (by decide +kernel) rfl (by decide)))

private theorem near59 : Good 3 921567704967 146122263633600 31 NB :=
  (chkN_sound [] sk_nil 3 921567704967 146122263633600 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 2 50369008599 8144898938880 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 50369008599 8144898938880 45 1089 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 50369008599 8144898938880 1089 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 2 2165867369757 350415765711360 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 2165867369757 350415765711360 45 1335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2165867369757 350415765711360 1335 NB (by decide +kernel) rfl (by decide)))

private theorem near62 : Good 2 2587561395237 417796293296640 49 NB :=
  (chkN_sound [] sk_nil 2 2587561395237 417796293296640 49 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 4077546951933 655479253240320 61 NB :=
  (chkN_sound [] sk_nil 2 4077546951933 655479253240320 61 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 240575270164047 38673461052518400 61 NB :=
  (chkN_sound [] sk_nil 2 240575270164047 38673461052518400 61 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 78481943631 12587571087360 69 NB :=
  (chkN_sound [] sk_nil 2 78481943631 12587571087360 69 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 352305444959559 56518194182246400 69 NB :=
  (chkN_sound [] sk_nil 2 352305444959559 56518194182246400 69 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 5904887729013 946474278965760 73 NB :=
  (chkN_sound [] sk_nil 2 5904887729013 946474278965760 73 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 85510177389 13698239124480 75 NB :=
  (chkN_sound [] sk_nil 2 85510177389 13698239124480 75 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 6242242949397 1000156567426560 75 NB :=
  (chkN_sound [] sk_nil 2 6242242949397 1000156567426560 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 3 1171372293 185111339520 33 NB :=
  (good_split (chkN_sound [(2, 50369008599, 8144898938880, 45), (2, 2165867369757, 350415765711360, 45), (2, 2587561395237, 417796293296640, 49), (2, 4077546951933, 655479253240320, 61), (2, 240575270164047, 38673461052518400, 61), (2, 78481943631, 12587571087360, 69), (2, 352305444959559, 56518194182246400, 69), (2, 5904887729013, 946474278965760, 73), (2, 85510177389, 13698239124480, 75), (2, 6242242949397, 1000156567426560, 75)] (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 sk_nil)))))))))) 3 1171372293 185111339520 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1171372293 185111339520 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 2 1561439266569 252746395197120 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 1561439266569 252746395197120 45 1533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1561439266569 252746395197120 1533 NB (by decide +kernel) rfl (by decide)))

private theorem near72 : Good 2 250157095520787 40054559402489040 85 NB :=
  (chkN_sound [] sk_nil 2 250157095520787 40054559402489040 85 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 287631637918443 46017076634639280 91 NB :=
  (chkN_sound [] sk_nil 2 287631637918443 46017076634639280 91 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 370424231587683 59182866129907440 103 NB :=
  (chkN_sound [] sk_nil 2 370424231587683 59182866129907440 103 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 3958066978047 631865987992800 111 NB :=
  (chkN_sound [] sk_nil 2 3958066978047 631865987992800 111 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 3 36312541083 5744236254480 33 NB :=
  (chkN_sound [(2, 1561439266569, 252746395197120, 45), (2, 250157095520787, 40054559402489040, 85), (2, 287631637918443, 46017076634639280, 91), (2, 370424231587683, 59182866129907440, 103), (2, 3958066978047, 631865987992800, 111)] (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil))))) 3 36312541083 5744236254480 33 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 4866749587791 778381613222880 61 NB :=
  (chkN_sound [] sk_nil 2 4866749587791 778381613222880 61 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 287138225679669 45924734999865600 61 NB :=
  (chkN_sound [] sk_nil 2 287138225679669 45924734999865600 61 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 85283460171 13628822372160 63 NB :=
  (chkN_sound [] sk_nil 2 85283460171 13628822372160 63 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 317339755296291 50726476869179520 63 NB :=
  (chkN_sound [] sk_nil 2 317339755296291 50726476869179520 63 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 93671997237 14947740666240 69 NB :=
  (chkN_sound [] sk_nil 2 93671997237 14947740666240 69 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 420493595596893 67115355591417600 69 NB :=
  (chkN_sound [] sk_nil 2 420493595596893 67115355591417600 69 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 7047769224951 1123938206271840 73 NB :=
  (chkN_sound [] sk_nil 2 7047769224951 1123938206271840 73 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 7450419004119 1187685923819040 75 NB :=
  (chkN_sound [] sk_nil 2 7450419004119 1187685923819040 75 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 110449071369 17585577254400 81 NB :=
  (chkN_sound [] sk_nil 2 110449071369 17585577254400 81 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 9631438641279 1532802877436640 85 NB :=
  (chkN_sound [] sk_nil 2 9631438641279 1532802877436640 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near87 : Good 3 1398089511 219819715680 39 NB :=
  (good_split (chkN_sound [(2, 4866749587791, 778381613222880, 61), (2, 287138225679669, 45924734999865600, 61), (2, 85283460171, 13628822372160, 63), (2, 317339755296291, 50726476869179520, 63), (2, 93671997237, 14947740666240, 69), (2, 420493595596893, 67115355591417600, 69), (2, 7047769224951, 1123938206271840, 73), (2, 7450419004119, 1187685923819040, 75), (2, 110449071369, 17585577254400, 81), (2, 9631438641279, 1532802877436640, 85)] (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 sk_nil)))))))))) 3 1398089511 219819715680 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1398089511 219819715680 85 NB (by decide +kernel) rfl (by decide)))

private theorem near88 : Good 3 1913984540559 301153010481600 39 NB :=
  (chkN_sound [] sk_nil 3 1913984540559 301153010481600 39 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 488681746234227 77712517000588800 69 NB :=
  (chkN_sound [] sk_nil 2 488681746234227 77712517000588800 69 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 8190650720889 1301402133577920 73 NB :=
  (chkN_sound [] sk_nil 2 8190650720889 1301402133577920 73 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 118610891217 18835078796160 75 NB :=
  (chkN_sound [] sk_nil 2 118610891217 18835078796160 75 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 8658595058841 1375215280211520 75 NB :=
  (chkN_sound [] sk_nil 2 8658595058841 1375215280211520 75 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 801093084859431 127101147941222400 81 NB :=
  (chkN_sound [] sk_nil 2 801093084859431 127101147941222400 81 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 11193293556081 1774824384400320 85 NB :=
  (chkN_sound [] sk_nil 2 11193293556081 1774824384400320 85 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 3 1624806729 254528091840 45 NB :=
  (chkN_sound [(2, 488681746234227, 77712517000588800, 69), (2, 8190650720889, 1301402133577920, 73), (2, 118610891217, 18835078796160, 75), (2, 8658595058841, 1375215280211520, 75), (2, 801093084859431, 127101147941222400, 81), (2, 11193293556081, 1774824384400320, 85)] (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 sk_nil)))))) 3 1624806729 254528091840 45 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 3 3004267641921 470876969904000 45 NB :=
  (chkN_sound [] sk_nil 3 3004267641921 470876969904000 45 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 3 131533772643 20483726663760 61 NB :=
  (chkN_sound [] sk_nil 3 131533772643 20483726663760 61 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 3 7760492585937 1208545657891200 61 NB :=
  (chkN_sound [] sk_nil 3 7760492585937 1208545657891200 61 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 3 2304958383 358653220320 63 NB :=
  (chkN_sound [] sk_nil 3 2304958383 358653220320 63 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 3 2531675601 393361596480 69 NB :=
  (chkN_sound [] sk_nil 3 2531675601 393361596480 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 4 37786203 5784729360 17 NB :=
  (good_split (chkN_sound [(3, 869082669, 138833504640, 25), (3, 459744731901, 73581757459200, 25), (3, 1095799887, 173541880800, 31), (3, 921567704967, 146122263633600, 31), (3, 1171372293, 185111339520, 33), (3, 36312541083, 5744236254480, 33), (3, 1398089511, 219819715680, 39), (3, 1913984540559, 301153010481600, 39), (3, 1624806729, 254528091840, 45), (3, 3004267641921, 470876969904000, 45)] (sk_cons near45 (sk_cons near50 (sk_cons near58 (sk_cons near59 (sk_cons near70 (sk_cons near76 (sk_cons near87 (sk_cons near88 (sk_cons near95 (sk_cons near96 sk_nil)))))))))) 4 37786203 5784729360 17 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 131533772643, 20483726663760, 61), (3, 7760492585937, 1208545657891200, 61), (3, 2304958383, 358653220320, 63), (3, 2531675601, 393361596480, 69)] (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 sk_nil)))) 4 37786203 5784729360 45 NB (by decide +kernel) rfl (by decide)))

private theorem near102 : Good 2 10721872887453 1736256457601280 75 NB :=
  (chkN_sound [] sk_nil 2 10721872887453 1736256457601280 75 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 11603122713819 1877034008217600 81 NB :=
  (chkN_sound [] sk_nil 2 11603122713819 1877034008217600 81 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 3 146874971061 23462925102720 25 NB :=
  (chkN_sound [(2, 10721872887453, 1736256457601280, 75), (2, 11603122713819, 1877034008217600, 81)] (sk_cons near102 (sk_cons near103 sk_nil)) 3 146874971061 23462925102720 25 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 3 185190180903 29328656378400 31 NB :=
  (chkN_sound [] sk_nil 3 185190180903 29328656378400 31 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 8512362453231 1376491606026240 45 NB :=
  (chkN_sound [] sk_nil 2 8512362453231 1376491606026240 45 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 997926026203197 159954581400276480 73 NB :=
  (chkN_sound [] sk_nil 2 997926026203197 159954581400276480 73 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 14451219978741 2315008610135040 75 NB :=
  (chkN_sound [] sk_nil 2 14451219978741 2315008610135040 75 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 1054939058448093 169026912439994880 75 NB :=
  (chkN_sound [] sk_nil 2 1054939058448093 169026912439994880 75 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 15638991483843 2502712010956800 81 NB :=
  (chkN_sound [] sk_nil 2 15638991483843 2502712010956800 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 3 197961917517 31283900136960 33 NB :=
  (good_split (chkN_sound [(2, 8512362453231, 1376491606026240, 45), (2, 997926026203197, 159954581400276480, 73), (2, 14451219978741, 2315008610135040, 75), (2, 1054939058448093, 169026912439994880, 75), (2, 15638991483843, 2502712010956800, 81)] (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 sk_nil))))) 3 197961917517 31283900136960 33 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 197961917517 31283900136960 85 NB (by decide +kernel) rfl (by decide)))

private theorem near112 : Good 2 18665893061361 2971970513011200 81 NB :=
  (chkN_sound [] sk_nil 2 18665893061361 2971970513011200 81 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 3 236277127359 37149631412640 39 NB :=
  (chkN_sound [(2, 18665893061361, 2971970513011200, 81)] (sk_cons near112 sk_nil) 3 236277127359 37149631412640 39 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 3 274592337201 43015362688320 45 NB :=
  (chkN_sound [] sk_nil 3 274592337201 43015362688320 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 4 6385868307 977621879280 17 NB :=
  (good_split (chkN_sound [(3, 146874971061, 23462925102720, 25), (3, 185190180903, 29328656378400, 31), (3, 197961917517, 31283900136960, 33), (3, 236277127359, 37149631412640, 39), (3, 274592337201, 43015362688320, 45)] (sk_cons near104 (sk_cons near105 (sk_cons near111 (sk_cons near113 (sk_cons near114 sk_nil))))) 4 6385868307 977621879280 17 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 6385868307 977621879280 51 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 2 73480302441 11903407459200 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 73480302441 11903407459200 355 2075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73480302441 11903407459200 2075 3795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73480302441 11903407459200 3795 5515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73480302441 11903407459200 5515 7235 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73480302441 11903407459200 7235 8955 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73480302441 11903407459200 8955 10675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73480302441 11903407459200 10675 12395 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73480302441 11903407459200 12395 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 2 75145578417 12172411017600 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 75145578417 12172411017600 363 2083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75145578417 12172411017600 2083 3803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75145578417 12172411017600 3803 5523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75145578417 12172411017600 5523 7243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75145578417 12172411017600 7243 8963 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75145578417 12172411017600 8963 10515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75145578417 12172411017600 10515 11251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75145578417 12172411017600 11251 12011 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 75145578417 12172411017600 12011 12739 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 75145578417 12172411017600 12739 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 2 76394535399 12374163686400 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 369 2089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 2089 3809 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 3809 5529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 5529 7153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 7153 7889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 7889 8643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 8643 9399 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 9399 10161 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 10161 10933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 10933 11703 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76394535399 12374163686400 11703 12459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 76394535399 12374163686400 12459 NB (by decide +kernel) rfl (by decide)))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near119 : Good 2 77643492381 12575916355200 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 77643492381 12575916355200 375 2095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77643492381 12575916355200 2095 3815 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77643492381 12575916355200 3815 5463 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77643492381 12575916355200 5463 6201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77643492381 12575916355200 6201 6973 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77643492381 12575916355200 6973 7721 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77643492381 12575916355200 7721 8505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77643492381 12575916355200 8505 9259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77643492381 12575916355200 9259 10031 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 77643492381 12575916355200 10031 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near120 : Good 2 79725087351 12912170803200 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 79725087351 12912170803200 385 2105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 79725087351 12912170803200 2105 3825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 79725087351 12912170803200 3825 4825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 79725087351 12912170803200 4825 5781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 79725087351 12912170803200 5781 6709 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 79725087351 12912170803200 6709 7683 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 79725087351 12912170803200 7683 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near121 : Good 2 82639320309 13382927030400 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 82639320309 13382927030400 399 2119 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 82639320309 13382927030400 2119 3299 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 82639320309 13382927030400 3299 4035 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 82639320309 13382927030400 4035 4795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 82639320309 13382927030400 4795 5523 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 82639320309 13382927030400 5523 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near122 : Good 2 83471958297 13517428809600 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 83471958297 13517428809600 403 2123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 83471958297 13517428809600 2123 3321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 83471958297 13517428809600 3321 4297 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 83471958297 13517428809600 4297 5289 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 83471958297 13517428809600 5289 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near123 : Good 2 85137234273 13786432368000 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 85137234273 13786432368000 411 2131 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 85137234273 13786432368000 2131 3015 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 85137234273 13786432368000 3015 3763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 85137234273 13786432368000 3763 4511 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 85137234273 13786432368000 4511 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near124 : Good 2 87635148237 14189937705600 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 87635148237 14189937705600 423 2083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 87635148237 14189937705600 2083 2831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 87635148237 14189937705600 2831 3561 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 87635148237 14189937705600 3561 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 2 90965700189 14727944822400 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 90965700189 14727944822400 439 1967 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 90965700189 14727944822400 1967 2991 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 90965700189 14727944822400 2991 NB (by decide +kernel) rfl (by decide))))

private theorem near126 : Good 2 39752010982593 6436145512833600 439 NB :=
  (chkN_sound [] sk_nil 2 39752010982593 6436145512833600 439 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 2 91382019183 14795195712000 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 91382019183 14795195712000 441 1903 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 91382019183 14795195712000 1903 2671 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 91382019183 14795195712000 2671 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near128 : Good 2 92214657171 14929697491200 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 92214657171 14929697491200 445 1935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 92214657171 14929697491200 1935 2935 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 92214657171 14929697491200 2935 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near129 : Good 2 95128890129 15400453718400 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 95128890129 15400453718400 459 1761 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 95128890129 15400453718400 1761 2521 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 95128890129 15400453718400 2521 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near130 : Good 2 96377847111 15602206387200 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 96377847111 15602206387200 465 1741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 96377847111 15602206387200 1741 2505 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 96377847111 15602206387200 2505 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near131 : Good 2 99708399063 16140213504000 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 99708399063 16140213504000 481 1781 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 99708399063 16140213504000 1781 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 2 101373675039 16409217062400 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 101373675039 16409217062400 489 1645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 101373675039 16409217062400 1645 2391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 101373675039 16409217062400 2391 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 2 102206313027 16543718841600 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 102206313027 16543718841600 493 1755 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 102206313027 16543718841600 1755 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near134 : Good 2 103871589003 16812722400000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 103871589003 16812722400000 501 1599 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 103871589003 16812722400000 1599 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 2 105953183973 17148976848000 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 105953183973 17148976848000 511 1751 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 105953183973 17148976848000 1751 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 2 108867416931 17619733075200 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 108867416931 17619733075200 525 1549 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 108867416931 17619733075200 1549 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near137 : Good 2 109700054919 17754234854400 529 NB :=
  (good_split (chkN_sound [] sk_nil 2 109700054919 17754234854400 529 1725 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 109700054919 17754234854400 1725 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 2 110116373913 17821485744000 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 110116373913 17821485744000 531 1573 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 110116373913 17821485744000 1573 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 2 112614287877 18224991081600 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 112614287877 18224991081600 543 1533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 112614287877 18224991081600 1533 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 2 113863244859 18426743750400 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 113863244859 18426743750400 549 1525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 113863244859 18426743750400 1525 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near141 : Good 2 114695882847 18561245529600 553 NB :=
  (good_split (chkN_sound [] sk_nil 2 114695882847 18561245529600 553 1697 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 114695882847 18561245529600 1697 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near142 : Good 2 117193796811 18964750867200 565 NB :=
  (good_split (chkN_sound [] sk_nil 2 117193796811 18964750867200 565 1685 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 117193796811 18964750867200 1685 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 2 120108029769 19435507094400 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 120108029769 19435507094400 579 1519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 120108029769 19435507094400 1519 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 2 122605943733 19839012432000 591 NB :=
  (good_split (chkN_sound [] sk_nil 2 122605943733 19839012432000 591 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 122605943733 19839012432000 1515 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 2 124687538703 20175266880000 601 NB :=
  (good_split (chkN_sound [] sk_nil 2 124687538703 20175266880000 601 1659 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 124687538703 20175266880000 1659 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 2 127601771661 20646023107200 615 NB :=
  (good_split (chkN_sound [] sk_nil 2 127601771661 20646023107200 615 1461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 127601771661 20646023107200 1461 NB (by decide +kernel) rfl (by decide)))

private theorem near147 : Good 2 128434409649 20780524886400 619 NB :=
  (chkN_sound [] sk_nil 2 128434409649 20780524886400 619 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near148 : Good 2 128850728643 20847775776000 621 NB :=
  (good_split (chkN_sound [] sk_nil 2 128850728643 20847775776000 621 1477 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 128850728643 20847775776000 1477 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near149 : Good 2 131348642607 21251281113600 633 NB :=
  (good_split (chkN_sound [] sk_nil 2 131348642607 21251281113600 633 1461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 131348642607 21251281113600 1461 NB (by decide +kernel) rfl (by decide)))

private theorem near150 : Good 2 133430237577 21587535561600 643 NB :=
  (chkN_sound [] sk_nil 2 133430237577 21587535561600 643 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 135928151541 21991040899200 655 NB :=
  (chkN_sound [] sk_nil 2 135928151541 21991040899200 655 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 137177108523 22192793568000 661 NB :=
  (chkN_sound [] sk_nil 2 137177108523 22192793568000 661 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 2 137593427517 22260044457600 663 NB :=
  (good_split (chkN_sound [] sk_nil 2 137593427517 22260044457600 663 1459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 137593427517 22260044457600 1459 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 2 138842384499 22461797126400 669 NB :=
  (good_split (chkN_sound [] sk_nil 2 138842384499 22461797126400 669 1461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 138842384499 22461797126400 1461 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 2 140091341481 22663549795200 675 NB :=
  (good_split (chkN_sound [] sk_nil 2 140091341481 22663549795200 675 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 140091341481 22663549795200 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near156 : Good 2 140923979469 22798051574400 679 NB :=
  (chkN_sound [] sk_nil 2 140923979469 22798051574400 679 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 143838212427 23268807801600 693 NB :=
  (chkN_sound [] sk_nil 2 143838212427 23268807801600 693 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 146336126391 23672313139200 705 NB :=
  (chkN_sound [] sk_nil 2 146336126391 23672313139200 705 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 147585083373 23874065808000 711 NB :=
  (chkN_sound [] sk_nil 2 147585083373 23874065808000 711 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 152164592307 24613825593600 733 NB :=
  (chkN_sound [] sk_nil 2 152164592307 24613825593600 733 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 152580911301 24681076483200 735 NB :=
  (chkN_sound [] sk_nil 2 152580911301 24681076483200 735 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 153829868283 24882829152000 741 NB :=
  (chkN_sound [] sk_nil 2 153829868283 24882829152000 741 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 154662506271 25017330931200 745 NB :=
  (chkN_sound [] sk_nil 2 154662506271 25017330931200 745 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 156327782247 25286334489600 753 NB :=
  (chkN_sound [] sk_nil 2 156327782247 25286334489600 753 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 157576739229 25488087158400 759 NB :=
  (chkN_sound [] sk_nil 2 157576739229 25488087158400 759 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 158409377217 25622588937600 763 NB :=
  (chkN_sound [] sk_nil 2 158409377217 25622588937600 763 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 163821524139 26496850502400 789 NB :=
  (chkN_sound [] sk_nil 2 163821524139 26496850502400 789 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 166319438103 26900355840000 801 NB :=
  (chkN_sound [] sk_nil 2 166319438103 26900355840000 801 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 170066309049 27505613846400 819 NB :=
  (chkN_sound [] sk_nil 2 170066309049 27505613846400 819 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 171315266031 27707366515200 825 NB :=
  (chkN_sound [] sk_nil 2 171315266031 27707366515200 825 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 175062136977 28312624521600 843 NB :=
  (chkN_sound [] sk_nil 2 175062136977 28312624521600 843 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 177143731947 28648878969600 853 NB :=
  (chkN_sound [] sk_nil 2 177143731947 28648878969600 853 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 178809007923 28917882528000 861 NB :=
  (chkN_sound [] sk_nil 2 178809007923 28917882528000 861 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 182555878869 29523140534400 879 NB :=
  (chkN_sound [] sk_nil 2 182555878869 29523140534400 879 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 184637473839 29859394982400 889 NB :=
  (chkN_sound [] sk_nil 2 184637473839 29859394982400 889 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 185886430821 30061147651200 895 NB :=
  (chkN_sound [] sk_nil 2 185886430821 30061147651200 895 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 193380172713 31271663664000 931 NB :=
  (chkN_sound [] sk_nil 2 193380172713 31271663664000 931 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 195878086677 31675169001600 943 NB :=
  (chkN_sound [] sk_nil 2 195878086677 31675169001600 943 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 197127043659 31876921670400 949 NB :=
  (chkN_sound [] sk_nil 2 197127043659 31876921670400 949 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 201290233599 32549430566400 969 NB :=
  (chkN_sound [] sk_nil 2 201290233599 32549430566400 969 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 203371828569 32885685014400 979 NB :=
  (chkN_sound [] sk_nil 2 203371828569 32885685014400 979 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 204620785551 33087437683200 985 NB :=
  (chkN_sound [] sk_nil 2 204620785551 33087437683200 985 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 206286061527 33356441241600 993 NB :=
  (chkN_sound [] sk_nil 2 206286061527 33356441241600 993 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 207535018509 33558193910400 999 NB :=
  (chkN_sound [] sk_nil 2 207535018509 33558193910400 999 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 208783975491 33759946579200 1005 NB :=
  (chkN_sound [] sk_nil 2 208783975491 33759946579200 1005 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 210032932473 33961699248000 1011 NB :=
  (chkN_sound [] sk_nil 2 210032932473 33961699248000 1011 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near187 : Good 3 208159497 33625444800 21 NB :=
  (good_split (chkN_sound [(2, 73480302441, 11903407459200, 355), (2, 75145578417, 12172411017600, 363), (2, 76394535399, 12374163686400, 369), (2, 77643492381, 12575916355200, 375), (2, 79725087351, 12912170803200, 385), (2, 82639320309, 13382927030400, 399), (2, 83471958297, 13517428809600, 403), (2, 85137234273, 13786432368000, 411), (2, 87635148237, 14189937705600, 423), (2, 90965700189, 14727944822400, 439), (2, 39752010982593, 6436145512833600, 439)] (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil))))))))))) 3 208159497 33625444800 21 439 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 91382019183, 14795195712000, 441), (2, 92214657171, 14929697491200, 445), (2, 95128890129, 15400453718400, 459), (2, 96377847111, 15602206387200, 465), (2, 99708399063, 16140213504000, 481), (2, 101373675039, 16409217062400, 489), (2, 102206313027, 16543718841600, 493), (2, 103871589003, 16812722400000, 501), (2, 105953183973, 17148976848000, 511), (2, 108867416931, 17619733075200, 525)] (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 sk_nil)))))))))) 3 208159497 33625444800 439 525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 109700054919, 17754234854400, 529), (2, 110116373913, 17821485744000, 531), (2, 112614287877, 18224991081600, 543), (2, 113863244859, 18426743750400, 549), (2, 114695882847, 18561245529600, 553), (2, 117193796811, 18964750867200, 565), (2, 120108029769, 19435507094400, 579), (2, 122605943733, 19839012432000, 591), (2, 124687538703, 20175266880000, 601), (2, 127601771661, 20646023107200, 615)] (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 sk_nil)))))))))) 3 208159497 33625444800 525 615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 128434409649, 20780524886400, 619), (2, 128850728643, 20847775776000, 621), (2, 131348642607, 21251281113600, 633), (2, 133430237577, 21587535561600, 643), (2, 135928151541, 21991040899200, 655), (2, 137177108523, 22192793568000, 661), (2, 137593427517, 22260044457600, 663), (2, 138842384499, 22461797126400, 669), (2, 140091341481, 22663549795200, 675), (2, 140923979469, 22798051574400, 679)] (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil)))))))))) 3 208159497 33625444800 615 679 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 143838212427, 23268807801600, 693), (2, 146336126391, 23672313139200, 705), (2, 147585083373, 23874065808000, 711), (2, 152164592307, 24613825593600, 733), (2, 152580911301, 24681076483200, 735), (2, 153829868283, 24882829152000, 741), (2, 154662506271, 25017330931200, 745), (2, 156327782247, 25286334489600, 753), (2, 157576739229, 25488087158400, 759), (2, 158409377217, 25622588937600, 763)] (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 sk_nil)))))))))) 3 208159497 33625444800 679 763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 163821524139, 26496850502400, 789), (2, 166319438103, 26900355840000, 801), (2, 170066309049, 27505613846400, 819), (2, 171315266031, 27707366515200, 825), (2, 175062136977, 28312624521600, 843), (2, 177143731947, 28648878969600, 853), (2, 178809007923, 28917882528000, 861), (2, 182555878869, 29523140534400, 879), (2, 184637473839, 29859394982400, 889), (2, 185886430821, 30061147651200, 895)] (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 sk_nil)))))))))) 3 208159497 33625444800 763 895 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 193380172713, 31271663664000, 931), (2, 195878086677, 31675169001600, 943), (2, 197127043659, 31876921670400, 949), (2, 201290233599, 32549430566400, 969), (2, 203371828569, 32885685014400, 979), (2, 204620785551, 33087437683200, 985), (2, 206286061527, 33356441241600, 993), (2, 207535018509, 33558193910400, 999), (2, 208783975491, 33759946579200, 1005), (2, 210032932473, 33961699248000, 1011)] (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 sk_nil)))))))))) 3 208159497 33625444800 895 1011 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 208159497 33625444800 1011 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near188 : Good 3 3955030443 640564723440 21 NB :=
  (chkN_sound [] sk_nil 3 3955030443 640564723440 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 2 1995953770629 323248125951360 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 1995953770629 323248125951360 91 1811 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1995953770629 323248125951360 1811 NB (by decide +kernel) rfl (by decide)))

private theorem near190 : Good 2 2570473982349 415731549329280 103 NB :=
  (chkN_sound [] sk_nil 2 2570473982349 415731549329280 103 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 27466097841 4438558713600 111 NB :=
  (chkN_sound [] sk_nil 2 27466097841 4438558713600 111 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 38049364899 6133281131520 153 NB :=
  (chkN_sound [] sk_nil 2 38049364899 6133281131520 153 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 39561260193 6375384334080 159 NB :=
  (chkN_sound [] sk_nil 2 39561260193 6375384334080 159 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 41073155487 6617487536640 165 NB :=
  (chkN_sound [] sk_nil 2 41073155487 6617487536640 165 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 7027541309061 1132114925704320 169 NB :=
  (chkN_sound [] sk_nil 2 7027541309061 1132114925704320 169 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 7541585709021 1214672117777280 175 NB :=
  (chkN_sound [] sk_nil 2 7541585709021 1214672117777280 175 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 48632631957 7828003549440 195 NB :=
  (chkN_sound [] sk_nil 2 48632631957 7828003549440 195 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 9779190744141 1573953270376320 199 NB :=
  (chkN_sound [] sk_nil 2 9779190744141 1573953270376320 199 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near199 : Good 3 251982549 40350533760 25 NB :=
  (good_split (chkN_sound [(2, 1995953770629, 323248125951360, 91), (2, 2570473982349, 415731549329280, 103), (2, 27466097841, 4438558713600, 111), (2, 38049364899, 6133281131520, 153), (2, 39561260193, 6375384334080, 159), (2, 41073155487, 6617487536640, 165), (2, 7027541309061, 1132114925704320, 169), (2, 7541585709021, 1214672117777280, 175), (2, 48632631957, 7828003549440, 195), (2, 9779190744141, 1573953270376320, 199)] (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 sk_nil)))))))))) 3 251982549 40350533760 25 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 251982549 40350533760 199 NB (by decide +kernel) rfl (by decide)))

private theorem near200 : Good 2 16928943589467 2737380210278400 129 NB :=
  (chkN_sound [] sk_nil 2 16928943589467 2737380210278400 129 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 20927906642097 3378953697062400 159 NB :=
  (chkN_sound [] sk_nil 2 20927906642097 3378953697062400 159 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 21727699252623 3507268394419200 165 NB :=
  (chkN_sound [] sk_nil 2 21727699252623 3507268394419200 165 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 25726662305253 4148841881203200 195 NB :=
  (chkN_sound [] sk_nil 2 25726662305253 4148841881203200 195 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 26526454915779 4277156578560000 201 NB :=
  (chkN_sound [] sk_nil 2 26526454915779 4277156578560000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near205 : Good 3 133298768421 21385782892800 25 NB :=
  (good_split (chkN_sound [(2, 16928943589467, 2737380210278400, 129), (2, 20927906642097, 3378953697062400, 159), (2, 21727699252623, 3507268394419200, 165), (2, 25726662305253, 4148841881203200, 195), (2, 26526454915779, 4277156578560000, 201)] (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 sk_nil))))) 3 133298768421 21385782892800 25 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 133298768421 21385782892800 201 NB (by decide +kernel) rfl (by decide)))

private theorem near206 : Good 2 95557556267901 15399781209504000 69 NB :=
  (chkN_sound [] sk_nil 2 95557556267901 15399781209504000 69 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 1601612037207 257890348893600 73 NB :=
  (chkN_sound [] sk_nil 2 1601612037207 257890348893600 73 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 23193350271 3732424372800 75 NB :=
  (chkN_sound [] sk_nil 2 23193350271 3732424372800 75 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 25099653033 4035053376000 81 NB :=
  (chkN_sound [] sk_nil 2 25099653033 4035053376000 81 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 2188753287903 351705339885600 85 NB :=
  (chkN_sound [] sk_nil 2 2188753287903 351705339885600 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near211 : Good 3 317717127 50438167200 31 NB :=
  (good_split (chkN_sound [(2, 95557556267901, 15399781209504000, 69), (2, 1601612037207, 257890348893600, 73), (2, 23193350271, 3732424372800, 75), (2, 25099653033, 4035053376000, 81), (2, 2188753287903, 351705339885600, 85)] (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 sk_nil))))) 3 317717127 50438167200 31 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 317717127 50438167200 89 NB (by decide +kernel) rfl (by decide)))

private theorem near212 : Good 2 33934413183489 5436023908147200 129 NB :=
  (chkN_sound [] sk_nil 2 33934413183489 5436023908147200 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near213 : Good 3 267200103807 42468936782400 31 NB :=
  (good_split (chkN_sound [(2, 33934413183489, 5436023908147200, 129)] (sk_cons near212 sk_nil) 3 267200103807 42468936782400 31 157 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 267200103807 42468936782400 157 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near214 : Good 2 15962546691 2582434160640 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 15962546691 2582434160640 49 1265 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 15962546691 2582434160640 1265 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 2 750239694477 121428206261760 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 750239694477 121428206261760 49 1385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 750239694477 121428206261760 1385 2145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 750239694477 121428206261760 2145 NB (by decide +kernel) rfl (by decide))))

private theorem near216 : Good 2 22755119751 3658448394240 69 NB :=
  (chkN_sound [] sk_nil 2 22755119751 3658448394240 69 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 102147732562239 16426433290137600 69 NB :=
  (chkN_sound [] sk_nil 2 102147732562239 16426433290137600 69 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 1712068039773 275083038819840 73 NB :=
  (chkN_sound [] sk_nil 2 1712068039773 275083038819840 73 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 24792891669 3981252664320 75 NB :=
  (chkN_sound [] sk_nil 2 24792891669 3981252664320 75 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 1809881091837 290685245207040 75 NB :=
  (chkN_sound [] sk_nil 2 1809881091837 290685245207040 75 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 26830663587 4304056934400 81 NB :=
  (chkN_sound [] sk_nil 2 26830663587 4304056934400 81 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 167450171446467 26865923384524800 81 NB :=
  (chkN_sound [] sk_nil 2 167450171446467 26865923384524800 81 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 2339701790517 375152362544640 85 NB :=
  (chkN_sound [] sk_nil 2 2339701790517 375152362544640 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near224 : Good 3 339628653 53800711680 33 NB :=
  (good_split (chkN_sound [(2, 15962546691, 2582434160640, 49), (2, 750239694477, 121428206261760, 49), (2, 22755119751, 3658448394240, 69), (2, 102147732562239, 16426433290137600, 69), (2, 1712068039773, 275083038819840, 73), (2, 24792891669, 3981252664320, 75), (2, 1809881091837, 290685245207040, 75), (2, 26830663587, 4304056934400, 81), (2, 167450171446467, 26865923384524800, 81), (2, 2339701790517, 375152362544640, 85)] (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 sk_nil)))))))))) 3 339628653 53800711680 33 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 339628653 53800711680 85 NB (by decide +kernel) rfl (by decide)))

private theorem near225 : Good 2 768579641739 123543246739680 75 NB :=
  (chkN_sound [] sk_nil 2 768579641739 123543246739680 75 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 72530755506027 11641446750213360 85 NB :=
  (chkN_sound [] sk_nil 2 72530755506027 11641446750213360 85 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 83396155372803 13374391211237520 91 NB :=
  (chkN_sound [] sk_nil 2 83396155372803 13374391211237520 91 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 107401108566843 17200892853498960 103 NB :=
  (chkN_sound [] sk_nil 2 107401108566843 17200892853498960 103 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 1147605218487 183645366775200 111 NB :=
  (chkN_sound [] sk_nil 2 1147605218487 183645366775200 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near230 : Good 3 10528488243 1669503334320 33 NB :=
  (good_split (chkN_sound [(2, 768579641739, 123543246739680, 75), (2, 72530755506027, 11641446750213360, 85), (2, 83396155372803, 13374391211237520, 91), (2, 107401108566843, 17200892853498960, 103), (2, 1147605218487, 183645366775200, 111)] (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil))))) 3 10528488243 1669503334320 33 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10528488243 1669503334320 111 NB (by decide +kernel) rfl (by decide)))

private theorem near231 : Good 3 10117877201523 1604446504993200 33 NB :=
  (chkN_sound [] sk_nil 3 10117877201523 1604446504993200 33 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 17430618933 2811087185280 45 NB :=
  (chkN_sound [] sk_nil 2 17430618933 2811087185280 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 1411069407111 226228630069920 61 NB :=
  (chkN_sound [] sk_nil 2 1411069407111 226228630069920 61 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 83253095019549 13347553062470400 61 NB :=
  (chkN_sound [] sk_nil 2 83253095019549 13347553062470400 61 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 27159336477 4344407468160 69 NB :=
  (chkN_sound [] sk_nil 2 27159336477 4344407468160 69 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 121918261445253 19506389532038400 69 NB :=
  (chkN_sound [] sk_nil 2 121918261445253 19506389532038400 69 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 2043436047471 326661108598560 73 NB :=
  (chkN_sound [] sk_nil 2 2043436047471 326661108598560 73 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 2160180657999 345188728683360 75 NB :=
  (chkN_sound [] sk_nil 2 2160180657999 345188728683360 75 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 32023695249 5111067609600 81 NB :=
  (chkN_sound [] sk_nil 2 32023695249 5111067609600 81 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 2792547298359 445493430521760 85 NB :=
  (chkN_sound [] sk_nil 2 2792547298359 445493430521760 85 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 3210882152751 511809532756320 91 NB :=
  (chkN_sound [] sk_nil 2 3210882152751 511809532756320 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 405363231 63888345120 39 NB :=
  (good_split (chkN_sound [(2, 17430618933, 2811087185280, 45), (2, 1411069407111, 226228630069920, 61), (2, 83253095019549, 13347553062470400, 61), (2, 27159336477, 4344407468160, 69), (2, 121918261445253, 19506389532038400, 69), (2, 2043436047471, 326661108598560, 73), (2, 2160180657999, 345188728683360, 75), (2, 32023695249, 5111067609600, 81), (2, 2792547298359, 445493430521760, 85), (2, 3210882152751, 511809532756320, 91)] (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil)))))))))) 3 405363231 63888345120 39 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 405363231 63888345120 91 NB (by decide +kernel) rfl (by decide)))

private theorem near243 : Good 2 37181131637013 5951838231379200 69 NB :=
  (chkN_sound [] sk_nil 2 37181131637013 5951838231379200 69 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 43840438795881 7002162625152000 81 NB :=
  (chkN_sound [] sk_nil 2 43840438795881 7002162625152000 81 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 3 554942263239 87527032814400 39 NB :=
  (chkN_sound [(2, 37181131637013, 5951838231379200, 69), (2, 43840438795881, 7002162625152000, 81)] (sk_cons near243 (sk_cons near244 sk_nil)) 3 554942263239 87527032814400 39 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 3 20532863739843 3238501895405040 39 NB :=
  (chkN_sound [] sk_nil 3 20532863739843 3238501895405040 39 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 141688790328267 22586345773939200 69 NB :=
  (chkN_sound [] sk_nil 2 141688790328267 22586345773939200 69 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 2374804055169 378239178377280 73 NB :=
  (chkN_sound [] sk_nil 2 2374804055169 378239178377280 73 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 34390140057 5474222413440 75 NB :=
  (chkN_sound [] sk_nil 2 34390140057 5474222413440 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near250 : Good 3 471097809 73975978560 45 NB :=
  (good_split (chkN_sound [(2, 141688790328267, 22586345773939200, 69), (2, 2374804055169, 378239178377280, 73), (2, 34390140057, 5474222413440, 75)] (sk_cons near247 (sk_cons near248 (sk_cons near249 sk_nil))) 3 471097809 73975978560 45 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 471097809 73975978560 77 NB (by decide +kernel) rfl (by decide)))

private theorem near251 : Good 3 20257205787 3182648350320 45 NB :=
  (chkN_sound [] sk_nil 3 20257205787 3182648350320 45 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 3 24201280467 3794631445680 49 NB :=
  (chkN_sound [] sk_nil 3 24201280467 3794631445680 49 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 3 646390017 100876334400 61 NB :=
  (chkN_sound [] sk_nil 3 646390017 100876334400 61 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 3 38137011003 5953385001840 61 NB :=
  (chkN_sound [] sk_nil 3 38137011003 5953385001840 61 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 3 734036121 114326512320 69 NB :=
  (chkN_sound [] sk_nil 3 734036121 114326512320 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near256 : Good 4 10955763 1681272240 17 NB :=
  (good_split (chkN_sound [(3, 208159497, 33625444800, 21), (3, 3955030443, 640564723440, 21), (3, 251982549, 40350533760, 25), (3, 133298768421, 21385782892800, 25), (3, 317717127, 50438167200, 31), (3, 267200103807, 42468936782400, 31), (3, 339628653, 53800711680, 33), (3, 10528488243, 1669503334320, 33), (3, 10117877201523, 1604446504993200, 33), (3, 405363231, 63888345120, 39), (3, 554942263239, 87527032814400, 39), (3, 20532863739843, 3238501895405040, 39)] (sk_cons near187 (sk_cons near188 (sk_cons near199 (sk_cons near205 (sk_cons near211 (sk_cons near213 (sk_cons near224 (sk_cons near230 (sk_cons near231 (sk_cons near242 (sk_cons near245 (sk_cons near246 sk_nil)))))))))))) 4 10955763 1681272240 17 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 471097809, 73975978560, 45), (3, 20257205787, 3182648350320, 45), (3, 24201280467, 3794631445680, 49), (3, 646390017, 100876334400, 61), (3, 38137011003, 5953385001840, 61), (3, 734036121, 114326512320, 69)] (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 sk_nil)))))) 4 10955763 1681272240 39 NB (by decide +kernel) rfl (by decide)))

private theorem near257 : Good 2 15443561241927 2501519948224000 441 NB :=
  (chkN_sound [] sk_nil 2 15443561241927 2501519948224000 441 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 15584277061899 2524261038662400 445 NB :=
  (chkN_sound [] sk_nil 2 15584277061899 2524261038662400 445 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 15795350791857 2558372674320000 451 NB :=
  (chkN_sound [] sk_nil 2 15795350791857 2558372674320000 451 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 16076782431801 2603854855196800 459 NB :=
  (chkN_sound [] sk_nil 2 16076782431801 2603854855196800 459 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 16287856161759 2637966490854400 465 NB :=
  (chkN_sound [] sk_nil 2 16287856161759 2637966490854400 465 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 16850719441647 2728930852608000 481 NB :=
  (chkN_sound [] sk_nil 2 16850719441647 2728930852608000 481 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 17132151081591 2774413033484800 489 NB :=
  (chkN_sound [] sk_nil 2 17132151081591 2774413033484800 489 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 17272866901563 2797154123923200 493 NB :=
  (chkN_sound [] sk_nil 2 17272866901563 2797154123923200 493 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 17554298541507 2842636304800000 501 NB :=
  (chkN_sound [] sk_nil 2 17554298541507 2842636304800000 501 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 17906088091437 2899489030896000 511 NB :=
  (chkN_sound [] sk_nil 2 17906088091437 2899489030896000 511 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 21775773140667 3524869017952000 621 NB :=
  (chkN_sound [] sk_nil 2 21775773140667 3524869017952000 621 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 22197920600583 3593092289267200 633 NB :=
  (chkN_sound [] sk_nil 2 22197920600583 3593092289267200 633 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 22549710150513 3649945015363200 643 NB :=
  (chkN_sound [] sk_nil 2 22549710150513 3649945015363200 643 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 22971857610429 3718168286678400 655 NB :=
  (chkN_sound [] sk_nil 2 22971857610429 3718168286678400 655 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 23253289250373 3763650467555200 663 NB :=
  (chkN_sound [] sk_nil 2 23253289250373 3763650467555200 663 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near272 : Good 3 35178954993 5685272609600 21 NB :=
  (good_split (chkN_sound [(2, 15443561241927, 2501519948224000, 441), (2, 15584277061899, 2524261038662400, 445), (2, 15795350791857, 2558372674320000, 451), (2, 16076782431801, 2603854855196800, 459), (2, 16287856161759, 2637966490854400, 465), (2, 16850719441647, 2728930852608000, 481), (2, 17132151081591, 2774413033484800, 489), (2, 17272866901563, 2797154123923200, 493), (2, 17554298541507, 2842636304800000, 501), (2, 17906088091437, 2899489030896000, 511)] (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 sk_nil)))))))))) 3 35178954993 5685272609600 21 511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 35178954993 5685272609600 511 549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 21775773140667, 3524869017952000, 621), (2, 22197920600583, 3593092289267200, 633), (2, 22549710150513, 3649945015363200, 643), (2, 22971857610429, 3718168286678400, 655), (2, 23253289250373, 3763650467555200, 663)] (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 sk_nil))))) 3 35178954993 5685272609600 549 663 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35178954993 5685272609600 663 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 2 4301090128881 695877367415040 103 NB :=
  (good_split (chkN_sound [] sk_nil 2 4301090128881 695877367415040 103 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4301090128881 695877367415040 1389 NB (by decide +kernel) rfl (by decide)))

private theorem near274 : Good 2 4641770535129 750455984467200 111 NB :=
  (chkN_sound [] sk_nil 2 4641770535129 750455984467200 111 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 4812110738253 777745292993280 115 NB :=
  (chkN_sound [] sk_nil 2 4812110738253 777745292993280 115 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 5408301449187 873257872834560 129 NB :=
  (chkN_sound [] sk_nil 2 5408301449187 873257872834560 129 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 6430342667931 1036993723991040 153 NB :=
  (chkN_sound [] sk_nil 2 6430342667931 1036993723991040 153 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 6685852972617 1077927686780160 159 NB :=
  (chkN_sound [] sk_nil 2 6685852972617 1077927686780160 159 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 6941363277303 1118861649569280 165 NB :=
  (chkN_sound [] sk_nil 2 6941363277303 1118861649569280 165 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 7367213785113 1187084920884480 175 NB :=
  (chkN_sound [] sk_nil 2 7367213785113 1187084920884480 175 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 8133744699171 1309886809251840 193 NB :=
  (chkN_sound [] sk_nil 2 8133744699171 1309886809251840 193 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 8218914800733 1323531463514880 195 NB :=
  (chkN_sound [] sk_nil 2 8218914800733 1323531463514880 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near283 : Good 3 42585050781 6822327131520 25 NB :=
  (good_split (chkN_sound [(2, 4301090128881, 695877367415040, 103), (2, 4641770535129, 750455984467200, 111), (2, 4812110738253, 777745292993280, 115), (2, 5408301449187, 873257872834560, 129), (2, 6430342667931, 1036993723991040, 153), (2, 6685852972617, 1077927686780160, 159), (2, 6941363277303, 1118861649569280, 165), (2, 7367213785113, 1187084920884480, 175), (2, 8133744699171, 1309886809251840, 193), (2, 8218914800733, 1323531463514880, 195)] (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 sk_nil)))))))))) 3 42585050781 6822327131520 25 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 42585050781 6822327131520 195 NB (by decide +kernel) rfl (by decide)))

private theorem near284 : Good 2 3167957473317 511674534864000 61 NB :=
  (chkN_sound [] sk_nil 2 3167957473317 511674534864000 61 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 270672434287983 43603198279327200 73 NB :=
  (chkN_sound [] sk_nil 2 270672434287983 43603198279327200 73 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 3919676195799 631065259665600 75 NB :=
  (chkN_sound [] sk_nil 2 3919676195799 631065259665600 75 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 286136362293327 46076291864503200 75 NB :=
  (chkN_sound [] sk_nil 2 286136362293327 46076291864503200 75 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 4241841362577 682232713152000 81 NB :=
  (chkN_sound [] sk_nil 2 4241841362577 682232713152000 81 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 369899305655607 59465108860111200 85 NB :=
  (chkN_sound [] sk_nil 2 369899305655607 59465108860111200 85 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 425311714341423 68317078313258400 91 NB :=
  (chkN_sound [] sk_nil 2 425311714341423 68317078313258400 91 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 505208675702367 81074830049200800 99 NB :=
  (chkN_sound [] sk_nil 2 505208675702367 81074830049200800 99 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 5423113640763 869846709268800 103 NB :=
  (chkN_sound [] sk_nil 2 5423113640763 869846709268800 103 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 547734477717063 87863045545063200 103 NB :=
  (chkN_sound [] sk_nil 2 547734477717063 87863045545063200 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 3 53694194463 8527908914400 31 NB :=
  (good_split (chkN_sound [(2, 3167957473317, 511674534864000, 61), (2, 270672434287983, 43603198279327200, 73), (2, 3919676195799, 631065259665600, 75), (2, 286136362293327, 46076291864503200, 75), (2, 4241841362577, 682232713152000, 81), (2, 369899305655607, 59465108860111200, 85), (2, 425311714341423, 68317078313258400, 91), (2, 505208675702367, 81074830049200800, 99), (2, 5423113640763, 869846709268800, 103), (2, 547734477717063, 87863045545063200, 103)] (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 sk_nil)))))))))) 3 53694194463 8527908914400 31 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 53694194463 8527908914400 103 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 2 2697670390779 436628936417280 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 2697670390779 436628936417280 49 1385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2697670390779 436628936417280 1385 2131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2697670390779 436628936417280 2131 NB (by decide +kernel) rfl (by decide))))

private theorem near296 : Good 2 4075204207347 654943404625920 73 NB :=
  (chkN_sound [] sk_nil 2 4075204207347 654943404625920 73 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 289339498721637 46510078164615680 73 NB :=
  (chkN_sound [] sk_nil 2 289339498721637 46510078164615680 73 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 4189998692061 673136276976640 75 NB :=
  (chkN_sound [] sk_nil 2 4189998692061 673136276976640 75 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 305869904520453 49148044655470080 75 NB :=
  (chkN_sound [] sk_nil 2 305869904520453 49148044655470080 75 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 4534382146203 727714894028800 81 NB :=
  (chkN_sound [] sk_nil 2 4534382146203 727714894028800 81 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 395409602597373 63429449450785280 85 NB :=
  (chkN_sound [] sk_nil 2 395409602597373 63429449450785280 85 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 5108354569773 818679255782400 91 NB :=
  (chkN_sound [] sk_nil 2 5108354569773 818679255782400 91 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 454643556709797 72871550200808960 91 NB :=
  (chkN_sound [] sk_nil 2 454643556709797 72871550200808960 91 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 540050653337013 86479818719147520 99 NB :=
  (chkN_sound [] sk_nil 2 540050653337013 86479818719147520 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near305 : Good 3 57397242357 9096436175360 33 NB :=
  (good_split (chkN_sound [(2, 2697670390779, 436628936417280, 49), (2, 4075204207347, 654943404625920, 73), (2, 289339498721637, 46510078164615680, 73), (2, 4189998692061, 673136276976640, 75), (2, 305869904520453, 49148044655470080, 75), (2, 4534382146203, 727714894028800, 81), (2, 395409602597373, 63429449450785280, 85), (2, 5108354569773, 818679255782400, 91), (2, 454643556709797, 72871550200808960, 91), (2, 540050653337013, 86479818719147520, 99)] (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 sk_nil)))))))))) 3 57397242357 9096436175360 33 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 57397242357 9096436175360 99 NB (by decide +kernel) rfl (by decide)))

private theorem near306 : Good 2 179710765819767 28791926076797280 103 NB :=
  (chkN_sound [] sk_nil 2 179710765819767 28791926076797280 103 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 193945281924303 31050116357330400 111 NB :=
  (chkN_sound [] sk_nil 2 193945281924303 31050116357330400 111 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 201062539976571 32179211497596960 115 NB :=
  (chkN_sound [] sk_nil 2 201062539976571 32179211497596960 115 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 233090201211777 37260139628796480 133 NB :=
  (chkN_sound [] sk_nil 2 233090201211777 37260139628796480 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near310 : Good 3 1779314513067 282273785066640 33 NB :=
  (good_split (chkN_sound [(2, 179710765819767, 28791926076797280, 103), (2, 193945281924303, 31050116357330400, 111), (2, 201062539976571, 32179211497596960, 115), (2, 233090201211777, 37260139628796480, 133)] (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 sk_nil)))) 3 1779314513067 282273785066640 33 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1779314513067 282273785066640 137 NB (by decide +kernel) rfl (by decide)))

private theorem near311 : Good 2 4041876776301 648121077494400 61 NB :=
  (chkN_sound [] sk_nil 2 4041876776301 648121077494400 61 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 238470729801759 38249945590127840 61 NB :=
  (chkN_sound [] sk_nil 2 238470729801759 38249945590127840 61 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 4178889548379 669725113410880 63 NB :=
  (chkN_sound [] sk_nil 2 4178889548379 669725113410880 63 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 4589927864613 734537221160320 69 NB :=
  (chkN_sound [] sk_nil 2 4589927864613 734537221160320 69 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 4863953408769 777745292993280 73 NB :=
  (chkN_sound [] sk_nil 2 4863953408769 777745292993280 73 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 345340692022599 55230717820481120 73 NB :=
  (chkN_sound [] sk_nil 2 345340692022599 55230717820481120 73 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 365070531201831 58363303028370720 75 NB :=
  (chkN_sound [] sk_nil 2 365070531201831 58363303028370720 75 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 5412004497081 864161436659200 81 NB :=
  (chkN_sound [] sk_nil 2 5412004497081 864161436659200 81 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 471940493422671 75322471222807520 85 NB :=
  (chkN_sound [] sk_nil 2 471940493422671 75322471222807520 85 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 542639083814919 86534965863460640 91 NB :=
  (chkN_sound [] sk_nil 2 542639083814919 86534965863460640 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near321 : Good 3 68506386039 10802017958240 39 NB :=
  (good_split (chkN_sound [(2, 4041876776301, 648121077494400, 61), (2, 238470729801759, 38249945590127840, 61), (2, 4178889548379, 669725113410880, 63), (2, 4589927864613, 734537221160320, 69), (2, 4863953408769, 777745292993280, 73), (2, 345340692022599, 55230717820481120, 73), (2, 365070531201831, 58363303028370720, 75), (2, 5412004497081, 864161436659200, 81), (2, 471940493422671, 75322471222807520, 85), (2, 542639083814919, 86534965863460640, 91)] (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 sk_nil)))))))))) 3 68506386039 10802017958240 39 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 68506386039 10802017958240 91 NB (by decide +kernel) rfl (by decide)))

private theorem near322 : Good 2 5334240491307 850516782396160 69 NB :=
  (chkN_sound [] sk_nil 2 5334240491307 850516782396160 69 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 401341885323561 63951357476346560 73 NB :=
  (chkN_sound [] sk_nil 2 401341885323561 63951357476346560 73 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 5811933669633 925562380842880 75 NB :=
  (chkN_sound [] sk_nil 2 5811933669633 925562380842880 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near325 : Good 3 79615529721 12507599741120 45 NB :=
  (good_split (chkN_sound [(2, 5334240491307, 850516782396160, 69), (2, 401341885323561, 63951357476346560, 73), (2, 5811933669633, 925562380842880, 75)] (sk_cons near322 (sk_cons near323 (sk_cons near324 sk_nil))) 3 79615529721 12507599741120 45 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 79615529721 12507599741120 75 NB (by decide +kernel) rfl (by decide)))

private theorem near326 : Good 3 3423467778003 538111052498640 45 NB :=
  (chkN_sound [] sk_nil 3 3423467778003 538111052498640 45 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 3 87021625509 13644654263040 49 NB :=
  (chkN_sound [] sk_nil 3 87021625509 13644654263040 49 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 3 135161248131 21035508655520 75 NB :=
  (chkN_sound [] sk_nil 3 135161248131 21035508655520 75 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 3 9866771113563 1535876395483440 75 NB :=
  (chkN_sound [] sk_nil 3 9866771113563 1535876395483440 75 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 4 1851523947 284263630480 17 NB :=
  (chkN_sound [(3, 35178954993, 5685272609600, 21), (3, 42585050781, 6822327131520, 25), (3, 53694194463, 8527908914400, 31), (3, 57397242357, 9096436175360, 33), (3, 1779314513067, 282273785066640, 33), (3, 68506386039, 10802017958240, 39), (3, 79615529721, 12507599741120, 45), (3, 3423467778003, 538111052498640, 45), (3, 87021625509, 13644654263040, 49), (3, 135161248131, 21035508655520, 75), (3, 9866771113563, 1535876395483440, 75)] (sk_cons near272 (sk_cons near283 (sk_cons near294 (sk_cons near305 (sk_cons near310 (sk_cons near321 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 sk_nil))))))))))) 4 1851523947 284263630480 17 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 3 11577579240591 1825545922575520 39 NB :=
  (chkN_sound [] sk_nil 3 11577579240591 1825545922575520 39 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 3 13455024522849 2113790015613760 45 NB :=
  (chkN_sound [] sk_nil 3 13455024522849 2113790015613760 45 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 3 14706654711021 2305952744305920 49 NB :=
  (chkN_sound [] sk_nil 3 14706654711021 2305952744305920 49 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 3 19087360369623 2978522294728480 63 NB :=
  (chkN_sound [] sk_nil 3 19087360369623 2978522294728480 63 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 4 312907547043 48040682173040 17 NB :=
  (chkN_sound [(3, 11577579240591, 1825545922575520, 39), (3, 13455024522849, 2113790015613760, 45), (3, 14706654711021, 2305952744305920, 49), (3, 19087360369623, 2978522294728480, 63)] (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 sk_nil)))) 4 312907547043 48040682173040 17 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 4 52881375450267 8118875415865680 17 NB :=
  (chkN_sound [] sk_nil 4 52881375450267 8118875415865680 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near337 : Good 2 5251677861339 850040795566080 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 5251677861339 850040795566080 49 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5251677861339 850040795566080 1515 NB (by decide +kernel) rfl (by decide)))

private theorem near338 : Good 2 187814645109 30129935155200 81 NB :=
  (chkN_sound [] sk_nil 2 187814645109 30129935155200 81 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 16377912533619 2626200472965120 85 NB :=
  (chkN_sound [] sk_nil 2 16377912533619 2626200472965120 85 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 18831389922891 3017136381603840 91 NB :=
  (chkN_sound [] sk_nil 2 18831389922891 3017136381603840 91 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 259136662239 41428660838400 111 NB :=
  (chkN_sound [] sk_nil 2 259136662239 41428660838400 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near342 : Good 3 2377400571 376624189440 33 NB :=
  (good_split (chkN_sound [(2, 5251677861339, 850040795566080, 49), (2, 187814645109, 30129935155200, 81), (2, 16377912533619, 2626200472965120, 85), (2, 18831389922891, 3017136381603840, 91), (2, 259136662239, 41428660838400, 111)] (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 sk_nil))))) 3 2377400571 376624189440 33 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2377400571 376624189440 111 NB (by decide +kernel) rfl (by decide)))

private theorem near343 : Good 3 2837542617 447241224960 39 NB :=
  (chkN_sound [] sk_nil 3 2837542617 447241224960 39 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 4 76690341 11769505920 17 NB :=
  (chkN_sound [(3, 2377400571, 376624189440, 33), (3, 2837542617, 447241224960, 39)] (sk_cons near342 (sk_cons near343 sk_nil)) 4 76690341 11769505920 17 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 45012398675517 7259326290616320 153 NB :=
  (chkN_sound [] sk_nil 2 45012398675517 7259326290616320 153 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 46800970808319 7545878644193280 159 NB :=
  (chkN_sound [] sk_nil 2 46800970808319 7545878644193280 159 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 48589542941121 7832430997770240 165 NB :=
  (chkN_sound [] sk_nil 2 48589542941121 7832430997770240 165 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 59320975737933 9551745119232000 201 NB :=
  (chkN_sound [] sk_nil 2 59320975737933 9551745119232000 201 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 62898120003537 10124849826385920 213 NB :=
  (chkN_sound [] sk_nil 2 62898120003537 10124849826385920 213 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 71840980667547 11557611594270720 243 NB :=
  (chkN_sound [] sk_nil 2 71840980667547 11557611594270720 243 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near351 : Good 3 298095355467 47758725596160 25 NB :=
  (good_split (chkN_sound [(2, 45012398675517, 7259326290616320, 153), (2, 46800970808319, 7545878644193280, 159), (2, 48589542941121, 7832430997770240, 165), (2, 59320975737933, 9551745119232000, 201), (2, 62898120003537, 10124849826385920, 213), (2, 71840980667547, 11557611594270720, 243)] (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 sk_nil)))))) 3 298095355467 47758725596160 25 267 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 298095355467 47758725596160 267 NB (by decide +kernel) rfl (by decide)))

private theorem near352 : Good 2 29692889538039 4775872559616000 81 NB :=
  (chkN_sound [] sk_nil 2 29692889538039 4775872559616000 81 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 40968670375269 6566824769472000 111 NB :=
  (chkN_sound [] sk_nil 2 40968670375269 6566824769472000 111 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 47734138877607 7641396095385600 129 NB :=
  (chkN_sound [] sk_nil 2 47734138877607 7641396095385600 129 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 3 375859361241 59698406995200 31 NB :=
  (chkN_sound [(2, 29692889538039, 4775872559616000, 81), (2, 40968670375269, 6566824769472000, 111), (2, 47734138877607, 7641396095385600, 129)] (sk_cons near352 (sk_cons near353 (sk_cons near354 sk_nil))) 3 375859361241 59698406995200 31 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 26919306665433 4330124454051840 69 NB :=
  (chkN_sound [] sk_nil 2 26919306665433 4330124454051840 69 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 29329990844427 4712194258821120 75 NB :=
  (chkN_sound [] sk_nil 2 29329990844427 4712194258821120 75 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 40579850346399 6495186681077760 103 NB :=
  (chkN_sound [] sk_nil 2 40579850346399 6495186681077760 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near359 : Good 3 401780696499 63678300794880 33 NB :=
  (good_split (chkN_sound [(2, 26919306665433, 4330124454051840, 69), (2, 29329990844427, 4712194258821120, 75), (2, 40579850346399, 6495186681077760, 103)] (sk_cons near356 (sk_cons near357 (sk_cons near358 sk_nil))) 3 401780696499 63678300794880 33 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 401780696499 63678300794880 103 NB (by decide +kernel) rfl (by decide)))

private theorem near360 : Good 3 479544702273 75617982193920 39 NB :=
  (chkN_sound [] sk_nil 3 479544702273 75617982193920 39 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 4 12960667629 1989946899840 17 NB :=
  (chkN_sound [(3, 298095355467, 47758725596160, 25), (3, 375859361241, 59698406995200, 31), (3, 401780696499, 63678300794880, 33), (3, 479544702273, 75617982193920, 39)] (sk_cons near351 (sk_cons near355 (sk_cons near359 (sk_cons near360 sk_nil)))) 4 12960667629 1989946899840 17 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 4 2190352829301 336301926472320 17 NB :=
  (chkN_sound [] sk_nil 4 2190352829301 336301926472320 17 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 3682133342433 596482905763200 363 NB :=
  (chkN_sound [] sk_nil 2 3682133342433 596482905763200 363 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 3743332234551 606369362764800 369 NB :=
  (chkN_sound [] sk_nil 2 3743332234551 606369362764800 369 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 3804531126669 616255819766400 375 NB :=
  (chkN_sound [] sk_nil 2 3804531126669 616255819766400 375 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 3906529280199 632733248102400 385 NB :=
  (chkN_sound [] sk_nil 2 3906529280199 632733248102400 385 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 4049326695141 655801647772800 399 NB :=
  (chkN_sound [] sk_nil 2 4049326695141 655801647772800 399 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 4090125956553 662392619107200 403 NB :=
  (chkN_sound [] sk_nil 2 4090125956553 662392619107200 403 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 4171724479377 675574561776000 411 NB :=
  (chkN_sound [] sk_nil 2 4171724479377 675574561776000 411 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 4294122263613 695347475779200 423 NB :=
  (chkN_sound [] sk_nil 2 4294122263613 695347475779200 423 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 4457319309261 721711361116800 439 NB :=
  (chkN_sound [] sk_nil 2 4457319309261 721711361116800 439 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 4477718939967 725006846784000 441 NB :=
  (chkN_sound [] sk_nil 2 4477718939967 725006846784000 441 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 4518518201379 731597818118400 445 NB :=
  (chkN_sound [] sk_nil 2 4518518201379 731597818118400 445 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 4661315616321 754666217788800 459 NB :=
  (chkN_sound [] sk_nil 2 4661315616321 754666217788800 459 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 4722514508439 764552674790400 465 NB :=
  (chkN_sound [] sk_nil 2 4722514508439 764552674790400 465 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 4885711554087 790916560128000 481 NB :=
  (chkN_sound [] sk_nil 2 4885711554087 790916560128000 481 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 4967310076911 804098502796800 489 NB :=
  (chkN_sound [] sk_nil 2 4967310076911 804098502796800 489 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 5008109338323 810689474131200 493 NB :=
  (chkN_sound [] sk_nil 2 5008109338323 810689474131200 493 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 5089707861147 823871416800000 501 NB :=
  (chkN_sound [] sk_nil 2 5089707861147 823871416800000 501 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 5191706014677 840348845136000 511 NB :=
  (chkN_sound [] sk_nil 2 5191706014677 840348845136000 511 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 5334503429619 863417244806400 525 NB :=
  (chkN_sound [] sk_nil 2 5334503429619 863417244806400 525 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 5375302691031 870008216140800 529 NB :=
  (chkN_sound [] sk_nil 2 5375302691031 870008216140800 529 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 5395702321737 873303701808000 531 NB :=
  (chkN_sound [] sk_nil 2 5395702321737 873303701808000 531 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 5518100105973 893076615811200 543 NB :=
  (chkN_sound [] sk_nil 2 5518100105973 893076615811200 543 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 5579298998091 902963072812800 549 NB :=
  (chkN_sound [] sk_nil 2 5579298998091 902963072812800 549 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 5742496043739 929326958150400 565 NB :=
  (chkN_sound [] sk_nil 2 5742496043739 929326958150400 565 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 5885293458681 952395357820800 579 NB :=
  (chkN_sound [] sk_nil 2 5885293458681 952395357820800 579 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 6007691242917 972168271824000 591 NB :=
  (chkN_sound [] sk_nil 2 6007691242917 972168271824000 591 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 6109689396447 988645700160000 601 NB :=
  (chkN_sound [] sk_nil 2 6109689396447 988645700160000 601 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 6252486811389 1011714099830400 615 NB :=
  (chkN_sound [] sk_nil 2 6252486811389 1011714099830400 615 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 6293286072801 1018305071164800 619 NB :=
  (chkN_sound [] sk_nil 2 6293286072801 1018305071164800 619 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 6313685703507 1021600556832000 621 NB :=
  (chkN_sound [] sk_nil 2 6313685703507 1021600556832000 621 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 6436083487743 1041373470835200 633 NB :=
  (chkN_sound [] sk_nil 2 6436083487743 1041373470835200 633 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 6538081641273 1057850899171200 643 NB :=
  (chkN_sound [] sk_nil 2 6538081641273 1057850899171200 643 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 6660479425509 1077623813174400 655 NB :=
  (chkN_sound [] sk_nil 2 6660479425509 1077623813174400 655 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 6721678317627 1087510270176000 661 NB :=
  (chkN_sound [] sk_nil 2 6721678317627 1087510270176000 661 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 6742077948333 1090805755843200 663 NB :=
  (chkN_sound [] sk_nil 2 6742077948333 1090805755843200 663 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 6864475732569 1110578669846400 675 NB :=
  (chkN_sound [] sk_nil 2 6864475732569 1110578669846400 675 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 6905274993981 1117169641180800 679 NB :=
  (chkN_sound [] sk_nil 2 6905274993981 1117169641180800 679 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 7048072408923 1140238040851200 693 NB :=
  (chkN_sound [] sk_nil 2 7048072408923 1140238040851200 693 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 7170470193159 1160010954854400 705 NB :=
  (chkN_sound [] sk_nil 2 7170470193159 1160010954854400 705 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 7231669085277 1169897411856000 711 NB :=
  (chkN_sound [] sk_nil 2 7231669085277 1169897411856000 711 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 7456065023043 1206147754195200 733 NB :=
  (chkN_sound [] sk_nil 2 7456065023043 1206147754195200 733 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 7476464653749 1209443239862400 735 NB :=
  (chkN_sound [] sk_nil 2 7476464653749 1209443239862400 735 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 7537663545867 1219329696864000 741 NB :=
  (chkN_sound [] sk_nil 2 7537663545867 1219329696864000 741 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 7578462807279 1225920668198400 745 NB :=
  (chkN_sound [] sk_nil 2 7578462807279 1225920668198400 745 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 7660061330103 1239102610867200 753 NB :=
  (chkN_sound [] sk_nil 2 7660061330103 1239102610867200 753 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 7721260222221 1248989067868800 759 NB :=
  (chkN_sound [] sk_nil 2 7721260222221 1248989067868800 759 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 7762059483633 1255580039203200 763 NB :=
  (chkN_sound [] sk_nil 2 7762059483633 1255580039203200 763 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 8027254682811 1298421352876800 789 NB :=
  (chkN_sound [] sk_nil 2 8027254682811 1298421352876800 789 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 8149652467047 1318194266880000 801 NB :=
  (chkN_sound [] sk_nil 2 8149652467047 1318194266880000 801 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 8333249143401 1347853637884800 819 NB :=
  (chkN_sound [] sk_nil 2 8333249143401 1347853637884800 819 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 8455646927637 1367626551888000 831 NB :=
  (chkN_sound [] sk_nil 2 8455646927637 1367626551888000 831 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 8680042865403 1403876894227200 853 NB :=
  (chkN_sound [] sk_nil 2 8680042865403 1403876894227200 853 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 8761641388227 1417058836896000 861 NB :=
  (chkN_sound [] sk_nil 2 8761641388227 1417058836896000 861 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 8945238064581 1446718207900800 879 NB :=
  (chkN_sound [] sk_nil 2 8945238064581 1446718207900800 879 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 9047236218111 1463195636236800 889 NB :=
  (chkN_sound [] sk_nil 2 9047236218111 1463195636236800 889 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 9108435110229 1473082093238400 895 NB :=
  (chkN_sound [] sk_nil 2 9108435110229 1473082093238400 895 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 9190033633053 1486264035907200 903 NB :=
  (chkN_sound [] sk_nil 2 9190033633053 1486264035907200 903 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 9251232525171 1496150492908800 909 NB :=
  (chkN_sound [] sk_nil 2 9251232525171 1496150492908800 909 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 9373630309407 1515923406912000 921 NB :=
  (chkN_sound [] sk_nil 2 9373630309407 1515923406912000 921 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 9475628462937 1532400835248000 931 NB :=
  (chkN_sound [] sk_nil 2 9475628462937 1532400835248000 931 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 10108017014823 1634560890931200 993 NB :=
  (chkN_sound [] sk_nil 2 10108017014823 1634560890931200 993 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 10169215906941 1644447347932800 999 NB :=
  (chkN_sound [] sk_nil 2 10169215906941 1644447347932800 999 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 10230414799059 1654333804934400 1005 NB :=
  (chkN_sound [] sk_nil 2 10230414799059 1654333804934400 1005 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 10291613691177 1664220261936000 1011 NB :=
  (chkN_sound [] sk_nil 2 10291613691177 1664220261936000 1011 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 10393611844707 1680697690272000 1021 NB :=
  (chkN_sound [] sk_nil 2 10393611844707 1680697690272000 1021 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 10516009628943 1700470604275200 1033 NB :=
  (chkN_sound [] sk_nil 2 10516009628943 1700470604275200 1033 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 3 10199815353 1647742833600 21 NB :=
  (good_split (chkN_sound [(2, 3682133342433, 596482905763200, 363), (2, 3743332234551, 606369362764800, 369), (2, 3804531126669, 616255819766400, 375), (2, 3906529280199, 632733248102400, 385), (2, 4049326695141, 655801647772800, 399), (2, 4090125956553, 662392619107200, 403), (2, 4171724479377, 675574561776000, 411), (2, 4294122263613, 695347475779200, 423), (2, 4457319309261, 721711361116800, 439), (2, 4477718939967, 725006846784000, 441)] (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 sk_nil)))))))))) 3 10199815353 1647742833600 21 441 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4518518201379, 731597818118400, 445), (2, 4661315616321, 754666217788800, 459), (2, 4722514508439, 764552674790400, 465), (2, 4885711554087, 790916560128000, 481), (2, 4967310076911, 804098502796800, 489), (2, 5008109338323, 810689474131200, 493), (2, 5089707861147, 823871416800000, 501), (2, 5191706014677, 840348845136000, 511), (2, 5334503429619, 863417244806400, 525), (2, 5375302691031, 870008216140800, 529)] (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 sk_nil)))))))))) 3 10199815353 1647742833600 441 529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5395702321737, 873303701808000, 531), (2, 5518100105973, 893076615811200, 543), (2, 5579298998091, 902963072812800, 549), (2, 5742496043739, 929326958150400, 565), (2, 5885293458681, 952395357820800, 579), (2, 6007691242917, 972168271824000, 591), (2, 6109689396447, 988645700160000, 601), (2, 6252486811389, 1011714099830400, 615), (2, 6293286072801, 1018305071164800, 619), (2, 6313685703507, 1021600556832000, 621)] (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 sk_nil)))))))))) 3 10199815353 1647742833600 529 621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6436083487743, 1041373470835200, 633), (2, 6538081641273, 1057850899171200, 643), (2, 6660479425509, 1077623813174400, 655), (2, 6721678317627, 1087510270176000, 661), (2, 6742077948333, 1090805755843200, 663), (2, 6864475732569, 1110578669846400, 675), (2, 6905274993981, 1117169641180800, 679), (2, 7048072408923, 1140238040851200, 693), (2, 7170470193159, 1160010954854400, 705), (2, 7231669085277, 1169897411856000, 711)] (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 sk_nil)))))))))) 3 10199815353 1647742833600 621 711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 7456065023043, 1206147754195200, 733), (2, 7476464653749, 1209443239862400, 735), (2, 7537663545867, 1219329696864000, 741), (2, 7578462807279, 1225920668198400, 745), (2, 7660061330103, 1239102610867200, 753), (2, 7721260222221, 1248989067868800, 759), (2, 7762059483633, 1255580039203200, 763), (2, 8027254682811, 1298421352876800, 789), (2, 8149652467047, 1318194266880000, 801), (2, 8333249143401, 1347853637884800, 819)] (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil)))))))))) 3 10199815353 1647742833600 711 819 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8455646927637, 1367626551888000, 831), (2, 8680042865403, 1403876894227200, 853), (2, 8761641388227, 1417058836896000, 861), (2, 8945238064581, 1446718207900800, 879), (2, 9047236218111, 1463195636236800, 889), (2, 9108435110229, 1473082093238400, 895), (2, 9190033633053, 1486264035907200, 903), (2, 9251232525171, 1496150492908800, 909), (2, 9373630309407, 1515923406912000, 921), (2, 9475628462937, 1532400835248000, 931)] (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 sk_nil)))))))))) 3 10199815353 1647742833600 819 931 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10108017014823, 1634560890931200, 993), (2, 10169215906941, 1644447347932800, 999), (2, 10230414799059, 1654333804934400, 1005), (2, 10291613691177, 1664220261936000, 1011), (2, 10393611844707, 1680697690272000, 1021), (2, 10516009628943, 1700470604275200, 1033)] (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 sk_nil)))))) 3 10199815353 1647742833600 931 1049 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10199815353 1647742833600 1049 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near430 : Good 2 1345838794209 217502054035200 111 NB :=
  (chkN_sound [] sk_nil 2 1345838794209 217502054035200 111 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 1864418880051 300548292848640 153 NB :=
  (chkN_sound [] sk_nil 2 1864418880051 300548292848640 153 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 1938501749457 312412041250560 159 NB :=
  (chkN_sound [] sk_nil 2 1938501749457 312412041250560 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near433 : Good 3 12347144901 1977291400320 25 NB :=
  (good_split (chkN_sound [(2, 1345838794209, 217502054035200, 111), (2, 1864418880051, 300548292848640, 153), (2, 1938501749457, 312412041250560, 159)] (sk_cons near430 (sk_cons near431 (sk_cons near432 sk_nil))) 3 12347144901 1977291400320 25 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12347144901 1977291400320 165 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near434 : Good 2 782164787859 126546649620480 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 782164787859 126546649620480 49 1337 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 782164787859 126546649620480 1337 NB (by decide +kernel) rfl (by decide)))

private theorem near435 : Good 2 1115000867799 179274420295680 69 NB :=
  (chkN_sound [] sk_nil 2 1115000867799 179274420295680 69 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 83891333948877 13479854573114880 73 NB :=
  (chkN_sound [] sk_nil 2 83891333948877 13479854573114880 73 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 1214851691781 195092751498240 75 NB :=
  (chkN_sound [] sk_nil 2 1214851691781 195092751498240 75 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 88684173500013 14244407247905280 75 NB :=
  (chkN_sound [] sk_nil 2 88684173500013 14244407247905280 75 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 1314702515763 210911082700800 81 NB :=
  (chkN_sound [] sk_nil 2 1314702515763 210911082700800 81 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 114645387735333 18383537245908480 85 NB :=
  (chkN_sound [] sk_nil 2 114645387735333 18383537245908480 85 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 131819729460237 21120108543951360 91 NB :=
  (chkN_sound [] sk_nil 2 131819729460237 21120108543951360 91 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 156582733807773 25064145790456320 99 NB :=
  (chkN_sound [] sk_nil 2 156582733807773 25064145790456320 99 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 1680822203697 268911630443520 103 NB :=
  (chkN_sound [] sk_nil 2 1680822203697 268911630443520 103 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 169763042573397 27162711063329280 103 NB :=
  (chkN_sound [] sk_nil 2 169763042573397 27162711063329280 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near445 : Good 3 16641803997 2636388533760 33 NB :=
  (good_split (chkN_sound [(2, 782164787859, 126546649620480, 49), (2, 1115000867799, 179274420295680, 69), (2, 83891333948877, 13479854573114880, 73), (2, 1214851691781, 195092751498240, 75), (2, 88684173500013, 14244407247905280, 75), (2, 1314702515763, 210911082700800, 81), (2, 114645387735333, 18383537245908480, 85), (2, 131819729460237, 21120108543951360, 91), (2, 156582733807773, 25064145790456320, 99), (2, 1680822203697, 268911630443520, 103), (2, 169763042573397, 27162711063329280, 103)] (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 sk_nil))))))))))) 3 16641803997 2636388533760 33 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16641803997 2636388533760 103 NB (by decide +kernel) rfl (by decide)))

private theorem near446 : Good 3 515895923907 81810431688240 33 NB :=
  (chkN_sound [] sk_nil 3 515895923907 81810431688240 33 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 933551520993 150274146424320 49 NB :=
  (chkN_sound [] sk_nil 2 933551520993 150274146424320 49 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 69142400948439 11085849010177440 61 NB :=
  (chkN_sound [] sk_nil 2 69142400948439 11085849010177440 61 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 1330807487373 212888374101120 69 NB :=
  (chkN_sound [] sk_nil 2 1330807487373 212888374101120 69 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 100128366326079 16007327305573920 73 NB :=
  (chkN_sound [] sk_nil 2 100128366326079 16007327305573920 73 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 105848852241951 16915233606887520 75 NB :=
  (chkN_sound [] sk_nil 2 105848852241951 16915233606887520 75 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 1569161067201 250456910707200 81 NB :=
  (chkN_sound [] sk_nil 2 1569161067201 250456910707200 81 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 136834817619591 21830450479516320 85 NB :=
  (chkN_sound [] sk_nil 2 136834817619591 21830450479516320 85 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 157333225484799 25080128895942240 91 NB :=
  (chkN_sound [] sk_nil 2 157333225484799 25080128895942240 91 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 186889069383471 29763673126166880 99 NB :=
  (chkN_sound [] sk_nil 2 186889069383471 29763673126166880 99 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 2006142630219 319332561151680 103 NB :=
  (chkN_sound [] sk_nil 2 2006142630219 319332561151680 103 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 202620405652119 32255719387703520 103 NB :=
  (chkN_sound [] sk_nil 2 202620405652119 32255719387703520 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near458 : Good 3 19862798319 3130711383840 39 NB :=
  (good_split (chkN_sound [(2, 933551520993, 150274146424320, 49), (2, 69142400948439, 11085849010177440, 61), (2, 1330807487373, 212888374101120, 69), (2, 100128366326079, 16007327305573920, 73), (2, 105848852241951, 16915233606887520, 75), (2, 1569161067201, 250456910707200, 81), (2, 136834817619591, 21830450479516320, 85), (2, 157333225484799, 25080128895942240, 91), (2, 186889069383471, 29763673126166880, 99), (2, 2006142630219, 319332561151680, 103), (2, 202620405652119, 32255719387703520, 103)] (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 sk_nil))))))))))) 3 19862798319 3130711383840 39 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 19862798319 3130711383840 103 NB (by decide +kernel) rfl (by decide)))

private theorem near459 : Good 3 23083792641 3625034233920 45 NB :=
  (chkN_sound [] sk_nil 3 23083792641 3625034233920 45 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 3 25231122189 3954582800640 49 NB :=
  (chkN_sound [] sk_nil 3 25231122189 3954582800640 49 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 3 31673110833 4943228500800 61 NB :=
  (chkN_sound [] sk_nil 3 31673110833 4943228500800 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near462 : Good 4 536832387 82387141680 17 NB :=
  (good_split (chkN_sound [(3, 10199815353, 1647742833600, 21), (3, 12347144901, 1977291400320, 25), (3, 16641803997, 2636388533760, 33), (3, 515895923907, 81810431688240, 33), (3, 19862798319, 3130711383840, 39), (3, 23083792641, 3625034233920, 45), (3, 25231122189, 3954582800640, 49), (3, 31673110833, 4943228500800, 61)] (sk_cons near429 (sk_cons near433 (sk_cons near445 (sk_cons near446 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 sk_nil)))))))) 4 536832387 82387141680 17 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 536832387 82387141680 63 NB (by decide +kernel) rfl (by decide)))

private theorem near463 : Good 3 2086667488269 334313514848640 25 NB :=
  (chkN_sound [] sk_nil 3 2086667488269 334313514848640 25 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 222184725163947 35660108250521600 81 NB :=
  (chkN_sound [] sk_nil 2 222184725163947 35660108250521600 81 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 250309373918877 40117621781836800 91 NB :=
  (chkN_sound [] sk_nil 2 250309373918877 40117621781836800 91 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 284058952424793 45466638019415040 103 NB :=
  (chkN_sound [] sk_nil 2 284058952424793 45466638019415040 103 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 306558671428737 49032648844467200 111 NB :=
  (chkN_sound [] sk_nil 2 306558671428737 49032648844467200 111 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 317808530930709 50815654256993280 115 NB :=
  (chkN_sound [] sk_nil 2 317808530930709 50815654256993280 115 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 357183039187611 57056173200834560 129 NB :=
  (chkN_sound [] sk_nil 2 357183039187611 57056173200834560 129 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 368432898689583 58839178613360640 133 NB :=
  (chkN_sound [] sk_nil 2 368432898689583 58839178613360640 133 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 3 2812464875493 445751353131520 33 NB :=
  (chkN_sound [(2, 222184725163947, 35660108250521600, 81), (2, 250309373918877, 40117621781836800, 91), (2, 284058952424793, 45466638019415040, 103), (2, 306558671428737, 49032648844467200, 111), (2, 317808530930709, 50815654256993280, 115), (2, 357183039187611, 57056173200834560, 129), (2, 368432898689583, 58839178613360640, 133)] (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 sk_nil))))))) 3 2812464875493 445751353131520 33 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 265188220356969 42346378547494400 81 NB :=
  (chkN_sound [] sk_nil 2 265188220356969 42346378547494400 81 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 298756349516079 47639675865931200 91 NB :=
  (chkN_sound [] sk_nil 2 298756349516079 47639675865931200 91 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 339038104507011 53991632648055360 103 NB :=
  (chkN_sound [] sk_nil 2 339038104507011 53991632648055360 103 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 3 3356812915911 529329731843680 39 NB :=
  (chkN_sound [(2, 265188220356969, 42346378547494400, 81), (2, 298756349516079, 47639675865931200, 91), (2, 339038104507011, 53991632648055360, 103)] (sk_cons near472 (sk_cons near473 (sk_cons near474 sk_nil))) 3 3356812915911 529329731843680 39 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 3 3901160956329 612908110555840 45 NB :=
  (chkN_sound [] sk_nil 3 3901160956329 612908110555840 45 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 4 90724673403 13929729785360 17 NB :=
  (chkN_sound [(3, 2086667488269, 334313514848640, 25), (3, 2812464875493, 445751353131520, 33), (3, 3356812915911, 529329731843680, 39), (3, 3901160956329, 612908110555840, 45)] (sk_cons near463 (sk_cons near471 (sk_cons near475 (sk_cons near476 sk_nil)))) 4 90724673403 13929729785360 17 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 4 15332469805107 2354130636567280 17 NB :=
  (chkN_sound [] sk_nil 4 15332469805107 2354130636567280 17 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 28345286865987 4590616312320000 399 NB :=
  (chkN_sound [] sk_nil 2 28345286865987 4590616312320000 399 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 28630881695871 4636753159680000 403 NB :=
  (chkN_sound [] sk_nil 2 28630881695871 4636753159680000 403 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 29202071355639 4729026854400000 411 NB :=
  (chkN_sound [] sk_nil 2 29202071355639 4729026854400000 411 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 30058855845291 4867437396480000 423 NB :=
  (chkN_sound [] sk_nil 2 30058855845291 4867437396480000 423 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 31201235164827 5051984785920000 439 NB :=
  (chkN_sound [] sk_nil 2 31201235164827 5051984785920000 439 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 31344032579769 5075053209600000 441 NB :=
  (chkN_sound [] sk_nil 2 31344032579769 5075053209600000 441 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 31629627409653 5121190056960000 445 NB :=
  (chkN_sound [] sk_nil 2 31629627409653 5121190056960000 445 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 32629209314247 5282669022720000 459 NB :=
  (chkN_sound [] sk_nil 2 32629209314247 5282669022720000 459 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 33057601559073 5351874293760000 465 NB :=
  (chkN_sound [] sk_nil 2 33057601559073 5351874293760000 465 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 34199980878609 5536421683200000 481 NB :=
  (chkN_sound [] sk_nil 2 34199980878609 5536421683200000 481 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near489 : Good 3 71398707471 11534211840000 21 NB :=
  (good_split (chkN_sound [(2, 28345286865987, 4590616312320000, 399), (2, 28630881695871, 4636753159680000, 403), (2, 29202071355639, 4729026854400000, 411), (2, 30058855845291, 4867437396480000, 423), (2, 31201235164827, 5051984785920000, 439), (2, 31344032579769, 5075053209600000, 441), (2, 31629627409653, 5121190056960000, 445), (2, 32629209314247, 5282669022720000, 459), (2, 33057601559073, 5351874293760000, 465), (2, 34199980878609, 5536421683200000, 481)] (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 (sk_cons near488 sk_nil)))))))))) 3 71398707471 11534211840000 21 481 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 71398707471 11534211840000 481 NB (by decide +kernel) rfl (by decide)))

private theorem near490 : Good 2 9420871559463 1522515962880000 111 NB :=
  (chkN_sound [] sk_nil 2 9420871559463 1522515962880000 111 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 14088092332041 2269932890112000 165 NB :=
  (chkN_sound [] sk_nil 2 14088092332041 2269932890112000 165 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 16680992761251 2685164516352000 195 NB :=
  (chkN_sound [] sk_nil 2 16680992761251 2685164516352000 195 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 17199572847093 2768210841600000 201 NB :=
  (chkN_sound [] sk_nil 2 17199572847093 2768210841600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 18236733018777 2934303492096000 213 NB :=
  (chkN_sound [] sk_nil 2 18236733018777 2934303492096000 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near495 : Good 3 86430014307 13841054208000 25 NB :=
  (good_split (chkN_sound [(2, 9420871559463, 1522515962880000, 111), (2, 14088092332041, 2269932890112000, 165), (2, 16680992761251, 2685164516352000, 195), (2, 17199572847093, 2768210841600000, 201), (2, 18236733018777, 2934303492096000, 213)] (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 sk_nil))))) 3 86430014307 13841054208000 25 245 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 86430014307 13841054208000 245 NB (by decide +kernel) rfl (by decide)))

private theorem near496 : Good 3 108976974561 17301317760000 31 NB :=
  (chkN_sound [] sk_nil 3 108976974561 17301317760000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near497 : Good 2 5475153515013 885827469312000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 5475153515013 885827469312000 49 1337 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5475153515013 885827469312000 1337 NB (by decide +kernel) rfl (by decide)))

private theorem near498 : Good 2 9202917610341 1476379115520000 81 NB :=
  (chkN_sound [] sk_nil 2 9202917610341 1476379115520000 81 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 802517714147331 128684894656512000 85 NB :=
  (chkN_sound [] sk_nil 2 802517714147331 128684894656512000 85 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 922738106221659 147840913680384000 91 NB :=
  (chkN_sound [] sk_nil 2 922738106221659 147840913680384000 91 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 11765755425879 1882383372288000 103 NB :=
  (chkN_sound [] sk_nil 2 11765755425879 1882383372288000 103 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 12697696449711 2030021283840000 111 NB :=
  (chkN_sound [] sk_nil 2 12697696449711 2030021283840000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near503 : Good 3 116492627979 18454738944000 33 NB :=
  (good_split (chkN_sound [(2, 5475153515013, 885827469312000, 49), (2, 9202917610341, 1476379115520000, 81), (2, 802517714147331, 128684894656512000, 85), (2, 922738106221659, 147840913680384000, 91), (2, 11765755425879, 1882383372288000, 103), (2, 12697696449711, 2030021283840000, 111)] (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 sk_nil)))))) 3 116492627979 18454738944000 33 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 116492627979 18454738944000 111 NB (by decide +kernel) rfl (by decide)))

private theorem near504 : Good 2 9315652411611 1490220169728000 69 NB :=
  (chkN_sound [] sk_nil 2 9315652411611 1490220169728000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near505 : Good 3 139039588233 21915002496000 39 NB :=
  (good_split (chkN_sound [(2, 9315652411611, 1490220169728000, 69)] (sk_cons near504 sk_nil) 3 139039588233 21915002496000 39 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 139039588233 21915002496000 69 NB (by decide +kernel) rfl (by decide)))

private theorem near506 : Good 3 161586548487 25375266048000 45 NB :=
  (chkN_sound [] sk_nil 3 161586548487 25375266048000 45 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 3 176617855323 27682108416000 49 NB :=
  (chkN_sound [] sk_nil 3 176617855323 27682108416000 49 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 3 8301039200181 1301635806144000 49 NB :=
  (chkN_sound [] sk_nil 3 8301039200181 1301635806144000 49 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 3 13080994774029 2042132206272000 61 NB :=
  (chkN_sound [] sk_nil 3 13080994774029 2042132206272000 61 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 3 251774389503 39216320256000 69 NB :=
  (chkN_sound [] sk_nil 3 251774389503 39216320256000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near511 : Good 4 3757826709 576710592000 17 NB :=
  (good_split (chkN_sound [(3, 71398707471, 11534211840000, 21), (3, 86430014307, 13841054208000, 25), (3, 108976974561, 17301317760000, 31), (3, 116492627979, 18454738944000, 33), (3, 139039588233, 21915002496000, 39), (3, 161586548487, 25375266048000, 45), (3, 176617855323, 27682108416000, 49), (3, 8301039200181, 1301635806144000, 49), (3, 13080994774029, 2042132206272000, 61), (3, 251774389503, 39216320256000, 69)] (sk_cons near489 (sk_cons near495 (sk_cons near496 (sk_cons near503 (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 sk_nil)))))))))) 4 3757826709 576710592000 17 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3757826709 576710592000 69 NB (by decide +kernel) rfl (by decide)))

private theorem near512 : Good 4 635072713821 97508209984000 17 NB :=
  (chkN_sound [] sk_nil 4 635072713821 97508209984000 17 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 4 107327288635749 16478931607232000 17 NB :=
  (chkN_sound [] sk_nil 4 107327288635749 16478931607232000 17 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 4 4445508996747 682557571374480 17 NB :=
  (chkN_sound [] sk_nil 4 4445508996747 682557571374480 17 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 3 5708138770971 904282361917440 33 NB :=
  (chkN_sound [] sk_nil 3 5708138770971 904282361917440 33 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 3 6812939823417 1073835304776960 39 NB :=
  (chkN_sound [] sk_nil 3 6812939823417 1073835304776960 39 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 3 8654274910827 1356423542876160 49 NB :=
  (chkN_sound [] sk_nil 3 8654274910827 1356423542876160 49 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 4 184133508741 28258823809920 17 NB :=
  (chkN_sound [(3, 5708138770971, 904282361917440, 33), (3, 6812939823417, 1073835304776960, 39), (3, 8654274910827, 1356423542876160, 49)] (sk_cons near515 (sk_cons near516 (sk_cons near517 sk_nil))) 4 184133508741 28258823809920 17 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 4 31118562977229 4777903101107840 17 NB :=
  (chkN_sound [] sk_nil 4 31118562977229 4777903101107840 17 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 4 1288934561187 197811767269680 17 NB :=
  (chkN_sound [] sk_nil 4 1288934561187 197811767269680 17 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 4 63157793498163 9692776601016240 17 NB :=
  (chkN_sound [] sk_nil 4 63157793498163 9692776601016240 17 NB (by decide +kernel) rfl (by decide))


private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩


private theorem cover0 : LGh 3 102557 16262400 25 0 :=
  lchk_sound [] lsk_nil
    3 102557 16262400 25 0 (by decide +kernel) rfl (by decide)

private theorem cover1 : LGh 4 4459 677600 17 0 :=
  lchk_sound [(3, 102557, 16262400, 25)] (lsk_cons cover0 lsk_nil)
    4 4459 677600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover2 : LGh 2 190281 30820608 43 0 :=
  lchk_sound [] lsk_nil
    2 190281 30820608 43 0 (by decide +kernel) rfl (by decide)

private theorem cover3 : LGh 3 4641 733824 19 0 :=
  lchk_sound [(2, 190281, 30820608, 43)] (lsk_cons cover2 lsk_nil)
    3 4641 733824 19 0 (by decide +kernel) rfl (by decide)

private theorem cover4 : LGh 3 78897 12515776 19 0 :=
  lchk_sound [] lsk_nil
    3 78897 12515776 19 0 (by decide +kernel) rfl (by decide)

private theorem cover5 : LGh 3 5187 815360 21 0 :=
  lchk_sound [] lsk_nil
    3 5187 815360 21 0 (by decide +kernel) rfl (by decide)

private theorem cover6 : LGh 3 98553 15532608 21 0 :=
  lchk_sound [] lsk_nil
    3 98553 15532608 21 0 (by decide +kernel) rfl (by decide)

private theorem cover7 : LGh 4 273 40768 17 0 :=
  lchk_sound [(3, 4641, 733824, 19), (3, 78897, 12515776, 19), (3, 5187, 815360, 21), (3, 98553, 15532608, 21)] (lsk_cons cover3 (lsk_cons cover4 (lsk_cons cover5 (lsk_cons cover6 lsk_nil))))
    4 273 40768 17 0 (by decide +kernel) rfl (by decide)

private theorem cover8 : LGh 3 60333 9592128 19 0 :=
  lchk_sound [] lsk_nil
    3 60333 9592128 19 0 (by decide +kernel) rfl (by decide)

private theorem cover9 : LGh 3 67431 10657920 21 0 :=
  lchk_sound [] lsk_nil
    3 67431 10657920 21 0 (by decide +kernel) rfl (by decide)

private theorem cover10 : LGh 4 3549 532896 17 0 :=
  lchk_sound [(3, 60333, 9592128, 19), (3, 67431, 10657920, 21)] (lsk_cons cover8 (lsk_cons cover9 lsk_nil))
    4 3549 532896 17 0 (by decide +kernel) rfl (by decide)

private theorem cover11 : LGh 4 46137 6930560 17 0 :=
  lchk_sound [] lsk_nil
    4 46137 6930560 17 0 (by decide +kernel) rfl (by decide)

private theorem cover12 : LGh 4 599781 90100192 17 0 :=
  lchk_sound [] lsk_nil
    4 599781 90100192 17 0 (by decide +kernel) rfl (by decide)

private theorem cover13 : LGh 4 7797153 1171305408 17 0 :=
  lchk_sound [] lsk_nil
    4 7797153 1171305408 17 0 (by decide +kernel) rfl (by decide)

private theorem cover14 : LGh 4 101362989 15226973216 17 0 :=
  lchk_sound [] lsk_nil
    4 101362989 15226973216 17 0 (by decide +kernel) rfl (by decide)

private theorem cover15 : LGh 4 1317718857 197950654720 17 0 :=
  lchk_sound [] lsk_nil
    4 1317718857 197950654720 17 0 (by decide +kernel) rfl (by decide)

private theorem cover16 : LGh 4 17130345141 2573358514272 17 0 :=
  lchk_sound [] lsk_nil
    4 17130345141 2573358514272 17 0 (by decide +kernel) rfl (by decide)

private theorem cover17 : LGh 4 222694486833 33453660688448 17 0 :=
  lchk_sound [] lsk_nil
    4 222694486833 33453660688448 17 0 (by decide +kernel) rfl (by decide)

private theorem cover18 : LGh 4 2895028328829 434897588952736 17 0 :=
  lchk_sound [] lsk_nil
    4 2895028328829 434897588952736 17 0 (by decide +kernel) rfl (by decide)

private theorem cover19 : LGh 4 37635368274777 5653668656388480 17 0 :=
  lchk_sound [] lsk_nil
    4 37635368274777 5653668656388480 17 0 (by decide +kernel) rfl (by decide)

private theorem cover20 : LGh 3 36309 5809440 21 0 :=
  lchk_sound [] lsk_nil
    3 36309 5809440 21 0 (by decide +kernel) rfl (by decide)

private theorem cover21 : LGh 3 43953 6971328 25 0 :=
  lchk_sound [] lsk_nil
    3 43953 6971328 25 0 (by decide +kernel) rfl (by decide)

private theorem cover22 : LGh 4 1911 290472 17 0 :=
  lchk_sound [(3, 36309, 5809440, 21), (3, 43953, 6971328, 25)] (lsk_cons cover20 (lsk_cons cover21 lsk_nil))
    4 1911 290472 17 0 (by decide +kernel) rfl (by decide)

private theorem cover23 : LGh 4 24843 3796884 17 0 :=
  lchk_sound [] lsk_nil
    4 24843 3796884 17 0 (by decide +kernel) rfl (by decide)

private theorem cover24 : LGh 4 322959 49380240 17 0 :=
  lchk_sound [] lsk_nil
    4 322959 49380240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover25 : LGh 4 4198467 641963868 17 0 :=
  lchk_sound [] lsk_nil
    4 4198467 641963868 17 0 (by decide +kernel) rfl (by decide)

private theorem cover26 : LGh 4 54580071 8345551032 17 0 :=
  lchk_sound [] lsk_nil
    4 54580071 8345551032 17 0 (by decide +kernel) rfl (by decide)

private theorem cover27 : LGh 4 709540923 108492184164 17 0 :=
  lchk_sound [] lsk_nil
    4 709540923 108492184164 17 0 (by decide +kernel) rfl (by decide)

private theorem cover28 : LGh 4 9224031999 1410398414880 17 0 :=
  lchk_sound [] lsk_nil
    4 9224031999 1410398414880 17 0 (by decide +kernel) rfl (by decide)

private theorem cover29 : LGh 4 119912415987 18335179414188 17 0 :=
  lchk_sound [] lsk_nil
    4 119912415987 18335179414188 17 0 (by decide +kernel) rfl (by decide)

private theorem cover30 : LGh 4 1558861407831 238357332405192 17 0 :=
  lchk_sound [] lsk_nil
    4 1558861407831 238357332405192 17 0 (by decide +kernel) rfl (by decide)

private theorem cover31 : LGh 4 20265198301803 3098645321288244 17 0 :=
  lchk_sound [] lsk_nil
    4 20265198301803 3098645321288244 17 0 (by decide +kernel) rfl (by decide)

private theorem cover32 : LGh 4 13377 2038400 17 0 :=
  lchk_sound [] lsk_nil
    4 13377 2038400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover33 : LGh 4 173901 26644800 17 0 :=
  lchk_sound [] lsk_nil
    4 173901 26644800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover34 : LGh 4 2260713 346528000 17 0 :=
  lchk_sound [] lsk_nil
    4 2260713 346528000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover35 : LGh 4 29389269 4505009600 17 0 :=
  lchk_sound [] lsk_nil
    4 29389269 4505009600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover36 : LGh 4 382060497 58565270400 17 0 :=
  lchk_sound [] lsk_nil
    4 382060497 58565270400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover37 : LGh 4 4966786461 761348660800 17 0 :=
  lchk_sound [] lsk_nil
    4 4966786461 761348660800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover38 : LGh 4 64568223993 9897532736000 17 0 :=
  lchk_sound [] lsk_nil
    4 64568223993 9897532736000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover39 : LGh 4 839386911909 128667925713600 17 0 :=
  lchk_sound [] lsk_nil
    4 839386911909 128667925713600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover40 : LGh 4 10912029854817 1672683034422400 17 0 :=
  lchk_sound [] lsk_nil
    4 10912029854817 1672683034422400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover41 : LGh 4 141856388112621 21744879447636800 17 0 :=
  lchk_sound [] lsk_nil
    4 141856388112621 21744879447636800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover42 : LGh 4 93639 14273896 17 0 :=
  lchk_sound [] lsk_nil
    4 93639 14273896 17 0 (by decide +kernel) rfl (by decide)

private theorem cover43 : LGh 4 1217307 186580212 17 0 :=
  lchk_sound [] lsk_nil
    4 1217307 186580212 17 0 (by decide +kernel) rfl (by decide)

private theorem cover44 : LGh 4 15824991 2426562320 17 0 :=
  lchk_sound [] lsk_nil
    4 15824991 2426562320 17 0 (by decide +kernel) rfl (by decide)

private theorem cover45 : LGh 4 205724883 31546329724 17 0 :=
  lchk_sound [] lsk_nil
    4 205724883 31546329724 17 0 (by decide +kernel) rfl (by decide)

private theorem cover46 : LGh 4 2674423479 410103305976 17 0 :=
  lchk_sound [] lsk_nil
    4 2674423479 410103305976 17 0 (by decide +kernel) rfl (by decide)

private theorem cover47 : LGh 4 34767505227 5331343997252 17 0 :=
  lchk_sound [] lsk_nil
    4 34767505227 5331343997252 17 0 (by decide +kernel) rfl (by decide)

private theorem cover48 : LGh 4 451977567951 69307472983840 17 0 :=
  lchk_sound [] lsk_nil
    4 451977567951 69307472983840 17 0 (by decide +kernel) rfl (by decide)

private theorem cover49 : LGh 4 5875708383363 900997149809484 17 0 :=
  lchk_sound [] lsk_nil
    4 5875708383363 900997149809484 17 0 (by decide +kernel) rfl (by decide)

private theorem cover50 : LGh 4 76384208983719 11712962948542856 17 0 :=
  lchk_sound [] lsk_nil
    4 76384208983719 11712962948542856 17 0 (by decide +kernel) rfl (by decide)

private theorem cover51 : LGh 4 655473 99922368 17 0 :=
  lchk_sound [] lsk_nil
    4 655473 99922368 17 0 (by decide +kernel) rfl (by decide)

private theorem cover52 : LGh 4 8521149 1306128096 17 0 :=
  lchk_sound [] lsk_nil
    4 8521149 1306128096 17 0 (by decide +kernel) rfl (by decide)

private theorem cover53 : LGh 4 110774937 16986802560 17 0 :=
  lchk_sound [] lsk_nil
    4 110774937 16986802560 17 0 (by decide +kernel) rfl (by decide)

private theorem cover54 : LGh 4 1440074181 220835570592 17 0 :=
  lchk_sound [] lsk_nil
    4 1440074181 220835570592 17 0 (by decide +kernel) rfl (by decide)

private theorem cover55 : LGh 4 18720964353 2870869555008 17 0 :=
  lchk_sound [] lsk_nil
    4 18720964353 2870869555008 17 0 (by decide +kernel) rfl (by decide)

private theorem cover56 : LGh 4 243372536589 37321311352416 17 0 :=
  lchk_sound [] lsk_nil
    4 243372536589 37321311352416 17 0 (by decide +kernel) rfl (by decide)

private theorem cover57 : LGh 4 3163842975657 485177054718720 17 0 :=
  lchk_sound [] lsk_nil
    4 3163842975657 485177054718720 17 0 (by decide +kernel) rfl (by decide)

private theorem cover58 : LGh 4 41129958683541 6307301718480672 17 0 :=
  lchk_sound [] lsk_nil
    4 41129958683541 6307301718480672 17 0 (by decide +kernel) rfl (by decide)

private theorem cover59 : LGh 4 4588311 699461672 17 0 :=
  lchk_sound [] lsk_nil
    4 4588311 699461672 17 0 (by decide +kernel) rfl (by decide)

private theorem cover60 : LGh 4 59648043 9142963284 17 0 :=
  lchk_sound [] lsk_nil
    4 59648043 9142963284 17 0 (by decide +kernel) rfl (by decide)

private theorem cover61 : LGh 4 775424559 118908484240 17 0 :=
  lchk_sound [] lsk_nil
    4 775424559 118908484240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover62 : LGh 4 10080519267 1545860256668 17 0 :=
  lchk_sound [] lsk_nil
    4 10080519267 1545860256668 17 0 (by decide +kernel) rfl (by decide)

private theorem cover63 : LGh 4 131046750471 20096233298232 17 0 :=
  lchk_sound [] lsk_nil
    4 131046750471 20096233298232 17 0 (by decide +kernel) rfl (by decide)

private theorem cover64 : LGh 4 1703607756123 261251082838564 17 0 :=
  lchk_sound [] lsk_nil
    4 1703607756123 261251082838564 17 0 (by decide +kernel) rfl (by decide)

private theorem cover65 : LGh 4 22146900829599 3396264126862880 17 0 :=
  lchk_sound [] lsk_nil
    4 22146900829599 3396264126862880 17 0 (by decide +kernel) rfl (by decide)

private theorem cover66 : LGh 4 32118177 4896236800 17 0 :=
  lchk_sound [] lsk_nil
    4 32118177 4896236800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover67 : LGh 4 417536301 64000809600 17 0 :=
  lchk_sound [] lsk_nil
    4 417536301 64000809600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover68 : LGh 4 5427971913 832360256000 17 0 :=
  lchk_sound [] lsk_nil
    4 5427971913 832360256000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover69 : LGh 4 70563634869 10821033059200 17 0 :=
  lchk_sound [] lsk_nil
    4 70563634869 10821033059200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover70 : LGh 4 917327253297 140673779500800 17 0 :=
  lchk_sound [] lsk_nil
    4 917327253297 140673779500800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover71 : LGh 4 11925254292861 1828759483241600 17 0 :=
  lchk_sound [] lsk_nil
    4 11925254292861 1828759483241600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover72 : LGh 4 224827239 34273662696 17 0 :=
  lchk_sound [] lsk_nil
    4 224827239 34273662696 17 0 (by decide +kernel) rfl (by decide)

private theorem cover73 : LGh 4 2922754107 448005733812 17 0 :=
  lchk_sound [] lsk_nil
    4 2922754107 448005733812 17 0 (by decide +kernel) rfl (by decide)

private theorem cover74 : LGh 4 37995803391 5826522658320 17 0 :=
  lchk_sound [] lsk_nil
    4 37995803391 5826522658320 17 0 (by decide +kernel) rfl (by decide)

private theorem cover75 : LGh 4 493945444083 75747242676924 17 0 :=
  lchk_sound [] lsk_nil
    4 493945444083 75747242676924 17 0 (by decide +kernel) rfl (by decide)

private theorem cover76 : LGh 4 6421290773079 984716602918776 17 0 :=
  lchk_sound [] lsk_nil
    4 6421290773079 984716602918776 17 0 (by decide +kernel) rfl (by decide)

private theorem cover77 : LGh 4 83476780050027 12801318286062852 17 0 :=
  lchk_sound [] lsk_nil
    4 83476780050027 12801318286062852 17 0 (by decide +kernel) rfl (by decide)

private theorem cover78 : LGh 4 1573790673 239915643968 17 0 :=
  lchk_sound [] lsk_nil
    4 1573790673 239915643968 17 0 (by decide +kernel) rfl (by decide)

private theorem cover79 : LGh 4 20459278749 3136040203296 17 0 :=
  lchk_sound [] lsk_nil
    4 20459278749 3136040203296 17 0 (by decide +kernel) rfl (by decide)

private theorem cover80 : LGh 4 265970623737 40785659474560 17 0 :=
  lchk_sound [] lsk_nil
    4 265970623737 40785659474560 17 0 (by decide +kernel) rfl (by decide)

private theorem cover81 : LGh 4 3457618108581 530230710000992 17 0 :=
  lchk_sound [] lsk_nil
    4 3457618108581 530230710000992 17 0 (by decide +kernel) rfl (by decide)

private theorem cover82 : LGh 4 44949035411553 6893016366844608 17 0 :=
  lchk_sound [] lsk_nil
    4 44949035411553 6893016366844608 17 0 (by decide +kernel) rfl (by decide)

private theorem cover83 : LGh 4 11016534711 1679409512872 17 0 :=
  lchk_sound [] lsk_nil
    4 11016534711 1679409512872 17 0 (by decide +kernel) rfl (by decide)

private theorem cover84 : LGh 4 143214951243 21952281489684 17 0 :=
  lchk_sound [] lsk_nil
    4 143214951243 21952281489684 17 0 (by decide +kernel) rfl (by decide)

private theorem cover85 : LGh 4 1861794366159 285499617188240 17 0 :=
  lchk_sound [] lsk_nil
    4 1861794366159 285499617188240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover86 : LGh 4 24203326760067 3711614981269468 17 0 :=
  lchk_sound [] lsk_nil
    4 24203326760067 3711614981269468 17 0 (by decide +kernel) rfl (by decide)

private theorem cover87 : LGh 4 77115742977 11755866595200 17 0 :=
  lchk_sound [] lsk_nil
    4 77115742977 11755866595200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover88 : LGh 4 1002504658701 153665970494400 17 0 :=
  lchk_sound [] lsk_nil
    4 1002504658701 153665970494400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover89 : LGh 4 13032560563113 1998497321184000 17 0 :=
  lchk_sound [] lsk_nil
    4 13032560563113 1998497321184000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover90 : LGh 4 539810200839 82291066171496 17 0 :=
  lchk_sound [] lsk_nil
    4 539810200839 82291066171496 17 0 (by decide +kernel) rfl (by decide)

private theorem cover91 : LGh 4 7017532610907 1075661793527412 17 0 :=
  lchk_sound [] lsk_nil
    4 7017532610907 1075661793527412 17 0 (by decide +kernel) rfl (by decide)

private theorem cover92 : LGh 4 91227923941791 13989481249154320 17 0 :=
  lchk_sound [] lsk_nil
    4 91227923941791 13989481249154320 17 0 (by decide +kernel) rfl (by decide)

private theorem cover93 : LGh 4 3778671405873 576037463205568 17 0 :=
  lchk_sound [] lsk_nil
    4 3778671405873 576037463205568 17 0 (by decide +kernel) rfl (by decide)

private theorem cover94 : LGh 4 49122728276349 7529632554758496 17 0 :=
  lchk_sound [] lsk_nil
    4 49122728276349 7529632554758496 17 0 (by decide +kernel) rfl (by decide)

private theorem cover95 : LGh 4 26450699841111 4032262242444072 17 0 :=
  lchk_sound [] lsk_nil
    4 26450699841111 4032262242444072 17 0 (by decide +kernel) rfl (by decide)

private theorem cover96 : LGh 4 17199 2617440 17 0 :=
  lchk_sound [] lsk_nil
    4 17199 2617440 17 0 (by decide +kernel) rfl (by decide)

private theorem cover97 : LGh 4 223587 34213680 17 0 :=
  lchk_sound [] lsk_nil
    4 223587 34213680 17 0 (by decide +kernel) rfl (by decide)

private theorem cover98 : LGh 4 2906631 444964800 17 0 :=
  lchk_sound [] lsk_nil
    4 2906631 444964800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover99 : LGh 4 37786203 5784729360 17 0 :=
  lchk_sound [] lsk_nil
    4 37786203 5784729360 17 0 (by decide +kernel) rfl (by decide)

private theorem cover100 : LGh 4 491220639 75201668640 17 0 :=
  lchk_sound [] lsk_nil
    4 491220639 75201668640 17 0 (by decide +kernel) rfl (by decide)

private theorem cover101 : LGh 4 6385868307 977621879280 17 0 :=
  lchk_sound [] lsk_nil
    4 6385868307 977621879280 17 0 (by decide +kernel) rfl (by decide)

private theorem cover102 : LGh 4 83016287991 12709084617600 17 0 :=
  lchk_sound [] lsk_nil
    4 83016287991 12709084617600 17 0 (by decide +kernel) rfl (by decide)

private theorem cover103 : LGh 4 1079211743883 165218100215760 17 0 :=
  lchk_sound [] lsk_nil
    4 1079211743883 165218100215760 17 0 (by decide +kernel) rfl (by decide)

private theorem cover104 : LGh 4 14029752670479 2147835302991840 17 0 :=
  lchk_sound [] lsk_nil
    4 14029752670479 2147835302991840 17 0 (by decide +kernel) rfl (by decide)

private theorem cover105 : LGh 4 842751 128621920 17 0 :=
  lchk_sound [] lsk_nil
    4 842751 128621920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover106 : LGh 4 10955763 1681272240 17 0 :=
  lchk_sound [] lsk_nil
    4 10955763 1681272240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover107 : LGh 4 142424919 21865726400 17 0 :=
  lchk_sound [] lsk_nil
    4 142424919 21865726400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover108 : LGh 4 1851523947 284263630480 17 0 :=
  lchk_sound [] lsk_nil
    4 1851523947 284263630480 17 0 (by decide +kernel) rfl (by decide)

private theorem cover109 : LGh 4 24069811311 3695436383520 17 0 :=
  lchk_sound [] lsk_nil
    4 24069811311 3695436383520 17 0 (by decide +kernel) rfl (by decide)

private theorem cover110 : LGh 4 312907547043 48040682173040 17 0 :=
  lchk_sound [] lsk_nil
    4 312907547043 48040682173040 17 0 (by decide +kernel) rfl (by decide)

private theorem cover111 : LGh 4 4067798111559 624528877436800 17 0 :=
  lchk_sound [] lsk_nil
    4 4067798111559 624528877436800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover112 : LGh 4 52881375450267 8118875415865680 17 0 :=
  lchk_sound [] lsk_nil
    4 52881375450267 8118875415865680 17 0 (by decide +kernel) rfl (by decide)

private theorem cover113 : LGh 4 5899257 900399360 17 0 :=
  lchk_sound [] lsk_nil
    4 5899257 900399360 17 0 (by decide +kernel) rfl (by decide)

private theorem cover114 : LGh 4 76690341 11769505920 17 0 :=
  lchk_sound [] lsk_nil
    4 76690341 11769505920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover115 : LGh 4 996974433 153067891200 17 0 :=
  lchk_sound [] lsk_nil
    4 996974433 153067891200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover116 : LGh 4 12960667629 1989946899840 17 0 :=
  lchk_sound [] lsk_nil
    4 12960667629 1989946899840 17 0 (by decide +kernel) rfl (by decide)

private theorem cover117 : LGh 4 168488679177 25869374012160 17 0 :=
  lchk_sound [] lsk_nil
    4 168488679177 25869374012160 17 0 (by decide +kernel) rfl (by decide)

private theorem cover118 : LGh 4 2190352829301 336301926472320 17 0 :=
  lchk_sound [] lsk_nil
    4 2190352829301 336301926472320 17 0 (by decide +kernel) rfl (by decide)

private theorem cover119 : LGh 4 28474586780913 4371925108454400 17 0 :=
  lchk_sound [] lsk_nil
    4 28474586780913 4371925108454400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover120 : LGh 4 41294799 6302841440 17 0 :=
  lchk_sound [] lsk_nil
    4 41294799 6302841440 17 0 (by decide +kernel) rfl (by decide)

private theorem cover121 : LGh 4 536832387 82387141680 17 0 :=
  lchk_sound [] lsk_nil
    4 536832387 82387141680 17 0 (by decide +kernel) rfl (by decide)

private theorem cover122 : LGh 4 6978821031 1071483044800 17 0 :=
  lchk_sound [] lsk_nil
    4 6978821031 1071483044800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover123 : LGh 4 90724673403 13929729785360 17 0 :=
  lchk_sound [] lsk_nil
    4 90724673403 13929729785360 17 0 (by decide +kernel) rfl (by decide)

private theorem cover124 : LGh 4 1179420754239 181086937412640 17 0 :=
  lchk_sound [] lsk_nil
    4 1179420754239 181086937412640 17 0 (by decide +kernel) rfl (by decide)

private theorem cover125 : LGh 4 15332469805107 2354130636567280 17 0 :=
  lchk_sound [] lsk_nil
    4 15332469805107 2354130636567280 17 0 (by decide +kernel) rfl (by decide)

private theorem cover126 : LGh 4 289063593 44119936000 17 0 :=
  lchk_sound [] lsk_nil
    4 289063593 44119936000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover127 : LGh 4 3757826709 576710592000 17 0 :=
  lchk_sound [] lsk_nil
    4 3757826709 576710592000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover128 : LGh 4 48851747217 7500389120000 17 0 :=
  lchk_sound [] lsk_nil
    4 48851747217 7500389120000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover129 : LGh 4 635072713821 97508209984000 17 0 :=
  lchk_sound [] lsk_nil
    4 635072713821 97508209984000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover130 : LGh 4 8255945279673 1267609881216000 17 0 :=
  lchk_sound [] lsk_nil
    4 8255945279673 1267609881216000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover131 : LGh 4 107327288635749 16478931607232000 17 0 :=
  lchk_sound [] lsk_nil
    4 107327288635749 16478931607232000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover132 : LGh 4 2023445151 308839597920 17 0 :=
  lchk_sound [] lsk_nil
    4 2023445151 308839597920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover133 : LGh 4 26304786963 4036974744240 17 0 :=
  lchk_sound [] lsk_nil
    4 26304786963 4036974744240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover134 : LGh 4 341962230519 52502731646400 17 0 :=
  lchk_sound [] lsk_nil
    4 341962230519 52502731646400 17 0 (by decide +kernel) rfl (by decide)

private theorem cover135 : LGh 4 4445508996747 682557571374480 17 0 :=
  lchk_sound [] lsk_nil
    4 4445508996747 682557571374480 17 0 (by decide +kernel) rfl (by decide)

private theorem cover136 : LGh 4 57791616957711 8873270487839520 17 0 :=
  lchk_sound [] lsk_nil
    4 57791616957711 8873270487839520 17 0 (by decide +kernel) rfl (by decide)

private theorem cover137 : LGh 4 14164116057 2161877231360 17 0 :=
  lchk_sound [] lsk_nil
    4 14164116057 2161877231360 17 0 (by decide +kernel) rfl (by decide)

private theorem cover138 : LGh 4 184133508741 28258823809920 17 0 :=
  lchk_sound [] lsk_nil
    4 184133508741 28258823809920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover139 : LGh 4 2393735613633 367519129331200 17 0 :=
  lchk_sound [] lsk_nil
    4 2393735613633 367519129331200 17 0 (by decide +kernel) rfl (by decide)

private theorem cover140 : LGh 4 31118562977229 4777903101107840 17 0 :=
  lchk_sound [] lsk_nil
    4 31118562977229 4777903101107840 17 0 (by decide +kernel) rfl (by decide)

private theorem cover141 : LGh 4 99148812399 15133140665440 17 0 :=
  lchk_sound [] lsk_nil
    4 99148812399 15133140665440 17 0 (by decide +kernel) rfl (by decide)

private theorem cover142 : LGh 4 1288934561187 197811767269680 17 0 :=
  lchk_sound [] lsk_nil
    4 1288934561187 197811767269680 17 0 (by decide +kernel) rfl (by decide)

private theorem cover143 : LGh 4 16756149295431 2572633913124800 17 0 :=
  lchk_sound [] lsk_nil
    4 16756149295431 2572633913124800 17 0 (by decide +kernel) rfl (by decide)

private theorem cover144 : LGh 4 694041686793 105931984704000 17 0 :=
  lchk_sound [] lsk_nil
    4 694041686793 105931984704000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover145 : LGh 4 9022541928309 1384682371488000 17 0 :=
  lchk_sound [] lsk_nil
    4 9022541928309 1384682371488000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover146 : LGh 4 117293045068017 18008437399680000 17 0 :=
  lchk_sound [] lsk_nil
    4 117293045068017 18008437399680000 17 0 (by decide +kernel) rfl (by decide)

private theorem cover147 : LGh 4 4858291807551 741523892973920 17 0 :=
  lchk_sound [] lsk_nil
    4 4858291807551 741523892973920 17 0 (by decide +kernel) rfl (by decide)

private theorem cover148 : LGh 4 63157793498163 9692776601016240 17 0 :=
  lchk_sound [] lsk_nil
    4 63157793498163 9692776601016240 17 0 (by decide +kernel) rfl (by decide)

private theorem cover149 : LGh 4 34008042652857 5190667250863360 17 0 :=
  lchk_sound [] lsk_nil
    4 34008042652857 5190667250863360 17 0 (by decide +kernel) rfl (by decide)

private theorem seed_1_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 1 b < NB) : Seed 1 1 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 1 12))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 273) (s := 40768) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover7
  · exact seed_of_checks (u := 3549) (s := 532896) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover10
  · exact seed_of_checks (u := 46137) (s := 6930560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover11
  · exact seed_of_checks (u := 599781) (s := 90100192) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover12
  · exact seed_of_checks (u := 7797153) (s := 1171305408) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover13
  · exact seed_of_checks (u := 101362989) (s := 15226973216) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover14
  · exact seed_of_checks (u := 1317718857) (s := 197950654720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover15
  · exact seed_of_checks (u := 17130345141) (s := 2573358514272) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover16
  · exact seed_of_checks (u := 222694486833) (s := 33453660688448) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover17
  · exact seed_of_checks (u := 2895028328829) (s := 434897588952736) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover18
  · exact seed_of_checks (u := 37635368274777) (s := 5653668656388480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover19

private theorem seed_1_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 2 b < NB) : Seed 1 2 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 2 11))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1911) (s := 290472) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover22
  · exact seed_of_checks (u := 24843) (s := 3796884) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover23
  · exact seed_of_checks (u := 322959) (s := 49380240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover24
  · exact seed_of_checks (u := 4198467) (s := 641963868) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover25
  · exact seed_of_checks (u := 54580071) (s := 8345551032) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover26
  · exact seed_of_checks (u := 709540923) (s := 108492184164) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover27
  · exact seed_of_checks (u := 9224031999) (s := 1410398414880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover28
  · exact seed_of_checks (u := 119912415987) (s := 18335179414188) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover29
  · exact seed_of_checks (u := 1558861407831) (s := 238357332405192) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover30
  · exact seed_of_checks (u := 20265198301803) (s := 3098645321288244) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover31

private theorem seed_1_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 3 b < NB) : Seed 1 3 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 3 11))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 13377) (s := 2038400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover32
  · exact seed_of_checks (u := 173901) (s := 26644800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover33
  · exact seed_of_checks (u := 2260713) (s := 346528000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover34
  · exact seed_of_checks (u := 29389269) (s := 4505009600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover35
  · exact seed_of_checks (u := 382060497) (s := 58565270400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover36
  · exact seed_of_checks (u := 4966786461) (s := 761348660800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover37
  · exact seed_of_checks (u := 64568223993) (s := 9897532736000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover38
  · exact seed_of_checks (u := 839386911909) (s := 128667925713600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover39
  · exact seed_of_checks (u := 10912029854817) (s := 1672683034422400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover40
  · exact seed_of_checks (u := 141856388112621) (s := 21744879447636800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover41

private theorem seed_1_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 4 b < NB) : Seed 1 4 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 4 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 93639) (s := 14273896) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover42
  · exact seed_of_checks (u := 1217307) (s := 186580212) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover43
  · exact seed_of_checks (u := 15824991) (s := 2426562320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover44
  · exact seed_of_checks (u := 205724883) (s := 31546329724) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover45
  · exact seed_of_checks (u := 2674423479) (s := 410103305976) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover46
  · exact seed_of_checks (u := 34767505227) (s := 5331343997252) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover47
  · exact seed_of_checks (u := 451977567951) (s := 69307472983840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover48
  · exact seed_of_checks (u := 5875708383363) (s := 900997149809484) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover49
  · exact seed_of_checks (u := 76384208983719) (s := 11712962948542856) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover50

private theorem seed_1_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 5 b < NB) : Seed 1 5 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 5 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 655473) (s := 99922368) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover51
  · exact seed_of_checks (u := 8521149) (s := 1306128096) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover52
  · exact seed_of_checks (u := 110774937) (s := 16986802560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover53
  · exact seed_of_checks (u := 1440074181) (s := 220835570592) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover54
  · exact seed_of_checks (u := 18720964353) (s := 2870869555008) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover55
  · exact seed_of_checks (u := 243372536589) (s := 37321311352416) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover56
  · exact seed_of_checks (u := 3163842975657) (s := 485177054718720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover57
  · exact seed_of_checks (u := 41129958683541) (s := 6307301718480672) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover58

private theorem seed_1_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 6 b < NB) : Seed 1 6 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 6 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4588311) (s := 699461672) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover59
  · exact seed_of_checks (u := 59648043) (s := 9142963284) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover60
  · exact seed_of_checks (u := 775424559) (s := 118908484240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover61
  · exact seed_of_checks (u := 10080519267) (s := 1545860256668) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover62
  · exact seed_of_checks (u := 131046750471) (s := 20096233298232) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover63
  · exact seed_of_checks (u := 1703607756123) (s := 261251082838564) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover64
  · exact seed_of_checks (u := 22146900829599) (s := 3396264126862880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover65

private theorem seed_1_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 7 b < NB) : Seed 1 7 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 7 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 32118177) (s := 4896236800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover66
  · exact seed_of_checks (u := 417536301) (s := 64000809600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover67
  · exact seed_of_checks (u := 5427971913) (s := 832360256000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover68
  · exact seed_of_checks (u := 70563634869) (s := 10821033059200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover69
  · exact seed_of_checks (u := 917327253297) (s := 140673779500800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover70
  · exact seed_of_checks (u := 11925254292861) (s := 1828759483241600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover71

private theorem seed_1_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 8 b < NB) : Seed 1 8 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 8 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 224827239) (s := 34273662696) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover72
  · exact seed_of_checks (u := 2922754107) (s := 448005733812) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover73
  · exact seed_of_checks (u := 37995803391) (s := 5826522658320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover74
  · exact seed_of_checks (u := 493945444083) (s := 75747242676924) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover75
  · exact seed_of_checks (u := 6421290773079) (s := 984716602918776) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover76
  · exact seed_of_checks (u := 83476780050027) (s := 12801318286062852) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover77

private theorem seed_1_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 9 b < NB) : Seed 1 9 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 9 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1573790673) (s := 239915643968) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover78
  · exact seed_of_checks (u := 20459278749) (s := 3136040203296) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover79
  · exact seed_of_checks (u := 265970623737) (s := 40785659474560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover80
  · exact seed_of_checks (u := 3457618108581) (s := 530230710000992) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover81
  · exact seed_of_checks (u := 44949035411553) (s := 6893016366844608) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover82

private theorem seed_1_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 10 b < NB) : Seed 1 10 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 10 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11016534711) (s := 1679409512872) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover83
  · exact seed_of_checks (u := 143214951243) (s := 21952281489684) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover84
  · exact seed_of_checks (u := 1861794366159) (s := 285499617188240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover85
  · exact seed_of_checks (u := 24203326760067) (s := 3711614981269468) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover86

private theorem seed_1_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 11 b < NB) : Seed 1 11 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 11 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 77115742977) (s := 11755866595200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover87
  · exact seed_of_checks (u := 1002504658701) (s := 153665970494400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover88
  · exact seed_of_checks (u := 13032560563113) (s := 1998497321184000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover89

private theorem seed_1_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 12 b < NB) : Seed 1 12 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 12 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 539810200839) (s := 82291066171496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover90
  · exact seed_of_checks (u := 7017532610907) (s := 1075661793527412) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover91
  · exact seed_of_checks (u := 91227923941791) (s := 13989481249154320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover92

private theorem seed_1_13 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 13 b < NB) : Seed 1 13 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 13 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3778671405873) (s := 576037463205568) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover93
  · exact seed_of_checks (u := 49122728276349) (s := 7529632554758496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover94

private theorem seed_1_14 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 14 b < NB) : Seed 1 14 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 14 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 26450699841111) (s := 4032262242444072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover95

private theorem seed_1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 1 a b < NB) : Seed 1 a b := by
  have hmax : a ≤ 14 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 15 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_1_1 hb h
  · exact seed_1_2 hb h
  · exact seed_1_3 hb h
  · exact seed_1_4 hb h
  · exact seed_1_5 hb h
  · exact seed_1_6 hb h
  · exact seed_1_7 hb h
  · exact seed_1_8 hb h
  · exact seed_1_9 hb h
  · exact seed_1_10 hb h
  · exact seed_1_11 hb h
  · exact seed_1_12 hb h
  · exact seed_1_13 hb h
  · exact seed_1_14 hb h

private theorem seed_3_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 2 b < NB) : Seed 3 2 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 2 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 17199) (s := 2617440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover96
  · exact seed_of_checks (u := 223587) (s := 34213680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near34 cover97
  · exact seed_of_checks (u := 2906631) (s := 444964800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover98
  · exact seed_of_checks (u := 37786203) (s := 5784729360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near101 cover99
  · exact seed_of_checks (u := 491220639) (s := 75201668640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover100
  · exact seed_of_checks (u := 6385868307) (s := 977621879280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near115 cover101
  · exact seed_of_checks (u := 83016287991) (s := 12709084617600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover102
  · exact seed_of_checks (u := 1079211743883) (s := 165218100215760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover103
  · exact seed_of_checks (u := 14029752670479) (s := 2147835302991840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover104

private theorem seed_3_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 4 b < NB) : Seed 3 4 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 4 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 842751) (s := 128621920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover105
  · exact seed_of_checks (u := 10955763) (s := 1681272240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near256 cover106
  · exact seed_of_checks (u := 142424919) (s := 21865726400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover107
  · exact seed_of_checks (u := 1851523947) (s := 284263630480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near330 cover108
  · exact seed_of_checks (u := 24069811311) (s := 3695436383520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover109
  · exact seed_of_checks (u := 312907547043) (s := 48040682173040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near335 cover110
  · exact seed_of_checks (u := 4067798111559) (s := 624528877436800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover111
  · exact seed_of_checks (u := 52881375450267) (s := 8118875415865680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near336 cover112

private theorem seed_3_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 5 b < NB) : Seed 3 5 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 5 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 5899257) (s := 900399360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover113
  · exact seed_of_checks (u := 76690341) (s := 11769505920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near344 cover114
  · exact seed_of_checks (u := 996974433) (s := 153067891200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover115
  · exact seed_of_checks (u := 12960667629) (s := 1989946899840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near361 cover116
  · exact seed_of_checks (u := 168488679177) (s := 25869374012160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover117
  · exact seed_of_checks (u := 2190352829301) (s := 336301926472320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near362 cover118
  · exact seed_of_checks (u := 28474586780913) (s := 4371925108454400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover119

private theorem seed_3_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 6 b < NB) : Seed 3 6 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 6 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 41294799) (s := 6302841440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover120
  · exact seed_of_checks (u := 536832387) (s := 82387141680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near462 cover121
  · exact seed_of_checks (u := 6978821031) (s := 1071483044800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover122
  · exact seed_of_checks (u := 90724673403) (s := 13929729785360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near477 cover123
  · exact seed_of_checks (u := 1179420754239) (s := 181086937412640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover124
  · exact seed_of_checks (u := 15332469805107) (s := 2354130636567280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near478 cover125

private theorem seed_3_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 7 b < NB) : Seed 3 7 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 7 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 289063593) (s := 44119936000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover126
  · exact seed_of_checks (u := 3757826709) (s := 576710592000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near511 cover127
  · exact seed_of_checks (u := 48851747217) (s := 7500389120000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover128
  · exact seed_of_checks (u := 635072713821) (s := 97508209984000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near512 cover129
  · exact seed_of_checks (u := 8255945279673) (s := 1267609881216000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover130
  · exact seed_of_checks (u := 107327288635749) (s := 16478931607232000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near513 cover131

private theorem seed_3_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 8 b < NB) : Seed 3 8 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 8 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2023445151) (s := 308839597920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover132
  · exact seed_of_checks (u := 26304786963) (s := 4036974744240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover133
  · exact seed_of_checks (u := 341962230519) (s := 52502731646400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover134
  · exact seed_of_checks (u := 4445508996747) (s := 682557571374480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near514 cover135
  · exact seed_of_checks (u := 57791616957711) (s := 8873270487839520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover136

private theorem seed_3_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 9 b < NB) : Seed 3 9 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 9 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 14164116057) (s := 2161877231360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover137
  · exact seed_of_checks (u := 184133508741) (s := 28258823809920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near518 cover138
  · exact seed_of_checks (u := 2393735613633) (s := 367519129331200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover139
  · exact seed_of_checks (u := 31118562977229) (s := 4777903101107840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near519 cover140

private theorem seed_3_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 10 b < NB) : Seed 3 10 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 10 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 99148812399) (s := 15133140665440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover141
  · exact seed_of_checks (u := 1288934561187) (s := 197811767269680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near520 cover142
  · exact seed_of_checks (u := 16756149295431) (s := 2572633913124800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover143

private theorem seed_3_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 11 b < NB) : Seed 3 11 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 11 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 694041686793) (s := 105931984704000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover144
  · exact seed_of_checks (u := 9022541928309) (s := 1384682371488000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover145
  · exact seed_of_checks (u := 117293045068017) (s := 18008437399680000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover146

private theorem seed_3_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 12 b < NB) : Seed 3 12 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 12 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4858291807551) (s := 741523892973920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover147
  · exact seed_of_checks (u := 63157793498163) (s := 9692776601016240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near521 cover148

private theorem seed_3_13 {b : ℕ} (hb : 1 ≤ b)
    (h : size 3 13 b < NB) : Seed 3 13 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 13 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 34008042652857) (s := 5190667250863360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover149

private theorem seed_3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h1 : a ≠ 1) (h3 : a ≠ 3)
    (h : size 3 a b < NB) : Seed 3 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 3 14 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · omega
  · exact seed_3_2 hb h
  · omega
  · exact seed_3_4 hb h
  · exact seed_3_5 hb h
  · exact seed_3_6 hb h
  · exact seed_3_7 hb h
  · exact seed_3_8 hb h
  · exact seed_3_9 hb h
  · exact seed_3_10 hb h
  · exact seed_3_11 hb h
  · exact seed_3_12 hb h
  · exact seed_3_13 hb h

private theorem seed_all {t a b : ℕ} (ht : (t = 0 ∧ a = 3 ∧ b = 1) ∨ t = 1 ∨ (t = 3 ∧ a ≠ 1 ∧ a ≠ 3))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : size t a b < NB) : Seed t a b := by
  rcases ht with ⟨rfl, rfl, rfl⟩ | rfl | ⟨rfl, h1, h3⟩
  · exact seed_of_checks (u := 4459) (s := 677600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover1
  · exact seed_1 ha hb h
  · exact seed_3 ha hb h1 h3 h


private lemma nd_zero {q t a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 81 * (3 ^ t * (7 ^ a * 13 ^ b)) := by
  rw [show 81 * (3 ^ t * (7 ^ a * 13 ^ b)) = 3 ^ (4 + t) * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sigma4 (t a b : ℕ) :
    ∑ d ∈ (81 * (3 ^ t * (7 ^ a * 13 ^ b))).divisors, d =
      sigmaPE 3 (4 + t) * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 3 ^ (4 + t) * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  have h7 : ¬ 7 ∣ 3 ^ (4 + t) := not_dvd_pow (by decide) (by decide) (by decide)
  rw [show 81 * (3 ^ t * (7 ^ a * 13 ^ b)) = 3 ^ (4 + t) * 7 ^ a * 13 ^ b by ring,
    sig_mul_pow (by decide) hn, sig_mul_pow (by decide) h7,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]

private lemma core {t a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ht : (t = 0 ∧ a = 3 ∧ b = 1) ∨ t = 1 ∨ (t = 3 ∧ a ≠ 1 ∧ a ≠ 3)) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 81 * (3 ^ t * (7 ^ a * 13 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (81 * (3 ^ t * (7 ^ a * 13 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (81 * (3 ^ t * (7 ^ a * 13 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 3 ^ t * (7 ^ a * 13 ^ b) := by
    have hu : 91 ≤ 7 ^ a * 13 ^ b :=
      Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
    exact hu.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h2457 : 2457 ∣ 81 * (3 ^ t * (7 ^ a * 13 ^ b)) :=
    (base_dvd ha hb).trans ⟨3 * 3 ^ t, by ring⟩
  have hcov : Cov (81 * (3 ^ t * (7 ^ a * 13 ^ b))) := by
    rw [show 81 * (3 ^ t * (7 ^ a * 13 ^ b)) = 7 ^ a * 13 ^ b * 3 ^ (3 + (1 + t)) by ring]
    exact cov3 ha hb (1 + t)
  have small : 81 * (3 ^ t * (7 ^ a * 13 ^ b)) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 81 * (3 ^ t * (7 ^ a * 13 ^ b)) * 17 ^ 4 =
      81 * (3 ^ t * (7 ^ a * 13 ^ b) * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ht ha hb small
  exact core_gen hu0 (sigma4 t a b) hcov h2457 (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef


end Odd4

open Odd4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c43 c44 c42 c41 c73 c71 c8 c6 xs ys ⟨hxs, hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  by_cases h8 : 8 ≤ e3
  · exact c8 ((p3', e3) :: xs1) ys
      ⟨.cons ⟨h3.1, h3.2.1, h8, by simp⟩ hxs1, hys, hlen⟩ hsorted
  by_cases h6 : e3 = 6
  · exact c6 ((p3', e3) :: xs1) ys
      ⟨.cons ⟨h3.1, h3.2.1, h6.ge, fun _ => h6.symm⟩ hxs1, hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  by_cases h41 : e3 = 4 ∧ a = 1
  · exact c41 ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons ⟨h3.1, h3.2.1, h41.1.ge, fun _ => h41.1.symm⟩
        (.cons ⟨h7.1, h7.2.1, h41.2.ge, fun _ => h41.2.symm⟩ hxs2), hys, hlen⟩ hsorted
  by_cases h42 : e3 = 4 ∧ a = 2
  · exact c42 ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons ⟨h3.1, h3.2.1, h42.1.ge, fun _ => h42.1.symm⟩
        (.cons ⟨h7.1, h7.2.1, h42.2.ge, fun _ => h42.2.symm⟩ hxs2), hys, hlen⟩ hsorted
  by_cases h44 : e3 = 4 ∧ 4 ≤ a
  · exact c44 ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons ⟨h3.1, h3.2.1, h44.1.ge, fun _ => h44.1.symm⟩
        (.cons ⟨h7.1, h7.2.1, h44.2, by simp⟩ hxs2), hys, hlen⟩ hsorted
  by_cases h71 : e3 = 7 ∧ a = 1
  · exact c71 ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons ⟨h3.1, h3.2.1, h71.1.ge, fun _ => h71.1.symm⟩
        (.cons ⟨h7.1, h7.2.1, h71.2.ge, fun _ => h71.2.symm⟩ hxs2), hys, hlen⟩ hsorted
  by_cases h73 : e3 = 7 ∧ a = 3
  · exact c73 ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons ⟨h3.1, h3.2.1, h73.1.ge, fun _ => h73.1.symm⟩
        (.cons ⟨h7.1, h7.2.1, h73.2.ge, fun _ => h73.2.symm⟩ hxs2), hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  by_cases h43 : e3 = 4 ∧ a = 3 ∧ 2 ≤ b
  · exact c43 ((p3', e3) :: (p7', a) :: (p13', b) :: xs3) ys
      ⟨.cons ⟨h3.1, h3.2.1, h43.1.ge, fun _ => h43.1.symm⟩
        (.cons ⟨h7.1, h7.2.1, h43.2.1.ge, fun _ => h43.2.1.symm⟩
          (.cons ⟨h13.1, h13.2.1, h43.2.2, by simp⟩ hxs3)), hys, hlen⟩ hsorted
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, he3min, _⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  change 4 ≤ e3 at he3min
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  obtain ⟨t, rfl⟩ : ∃ t, e3 = 4 + t := ⟨e3 - 4, by omega⟩
  have ht : (t = 0 ∧ a = 3 ∧ b = 1) ∨ t = 1 ∨ (t = 3 ∧ a ≠ 1 ∧ a ≠ 3) := by
    by_cases h4 : t = 0
    · left; omega
    · right; omega
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 81 * (3 ^ t * (7 ^ a * 13 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ht ha hb hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

