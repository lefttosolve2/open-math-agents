import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,4,true),(7,4,true),(13,2,true)] 21 4 (10^21) →     closes [(3,4,true),(7,4,false),(13,1,false)] 17 4 (10^21)

/-
For each of the 60 possible exponent pairs for 7 and 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, by complementing a set summing to the excess.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 81 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 147 = 81 + 3 * 22.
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
  Nat.Coprime u 90 → s < 2 * (81 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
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
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)} (hD : D ∈ Ds) (hu : Nat.Coprime u 90)
    (h : Sol D u s lo ys) : s % 27 ≠ 0 ∧ Nat.gcd s u = 1 := by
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
    have hg90 : Nat.Coprime g 90 := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right s u) hu
    exact Nat.Coprime.eq_one_of_dvd hg90 (dvd_trans hgD hD90)

private lemma prime_coprime90 {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : Nat.Coprime q 90 := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have h' : q ∣ 2 * 3 * 3 * 5 := by simpa using h
  rcases (Nat.Prime.dvd_mul hq).mp h' with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hq).mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h2; omega
  · have := Nat.le_of_dvd (by norm_num) h1; omega

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (81 * u))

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

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (81 * u)) :
    okB u s = true := by
  simp only [okB, beqF h1, h2, Nat.beq_refl, Nat.blt_eq.mpr h3]; rfl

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
    (hq : q.Prime) (hq17 : 17 ≤ q) (hu : Nat.Coprime u 90)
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
      · have hcop : Nat.Coprime (u * q ^ j) 90 :=
          Nat.Coprime.mul_left hu (Nat.Coprime.pow_left j (prime_coprime90 hq hq17))
        obtain ⟨hf1, hf2⟩ := sol_filter hD hcop hsol
        have hok := okB_of hf1 hf2 hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hcop hdef D hD ys hlen ?_ hsol
        intro x hx
        have hu0 : 0 < u := by
          rcases Nat.eq_zero_or_pos u with h0 | h0
          · subst h0; simp at hu
          · exact h0
        have hx1 := hhd x hx
        have : T ≤ 81 * (u * q ^ j * T) := by
          have hp : 0 < 81 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 81 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 81 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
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

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : Nat.Coprime u 90)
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
        exact eLoop_sound hk hq h17 hu (hnext q · · hodd h17) 80 1 q (1 + q) (pow_one q).symm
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
  intro hu hdef D hD ys _ _ hsol
  obtain ⟨h1, h2⟩ := sol_filter hD hu hsol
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
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 81 * u0) (hcop : Nat.Coprime u0 90)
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
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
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


/- A seed records the two checks for a given 7-exponent and 13-exponent. -/
private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 13 ^ b
  let s := 121 * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 121 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 147 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    81 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 81 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 1148732039 186067629000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 151 1871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 1871 3591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 3591 5311 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 5311 6971 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 6971 7923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 7923 8865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 8865 9831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 9831 10783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 10783 11711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 11711 12669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1148732039 186067629000 12669 13611 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1148732039 186067629000 13611 NB (by decide +kernel) rfl (by decide)))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 1210408927 195991235880 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 1210408927 195991235880 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1210408927 195991235880 1879 2673 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1210408927 195991235880 2673 3409 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1210408927 195991235880 3409 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 190034201539 30771864484020 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 190034201539 30771864484020 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 190034201539 30771864484020 1879 2999 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 190034201539 30771864484020 2999 3951 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 190034201539 30771864484020 3951 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 1256666593 203433941040 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 1256666593 203433941040 165 1543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1256666593 203433941040 1543 2065 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1256666593 203433941040 2065 2769 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1256666593 203433941040 2769 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 215013341179 34803329779020 169 NB :=
  (good_split (chkN_sound [] sk_nil 2 215013341179 34803329779020 169 1493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 215013341179 34803329779020 1493 2229 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 215013341179 34803329779020 2229 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near5 : Good 2 1333762703 215838449640 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 1333762703 215838449640 175 1345 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1333762703 215838449640 1345 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 230740947619 37341292238580 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 230740947619 37341292238580 175 1363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 230740947619 37341292238580 1363 NB (by decide +kernel) rfl (by decide)))

private theorem near7 : Good 2 39918183938087 6460044797725200 175 NB :=
  (chkN_sound [] sk_nil 2 39918183938087 6460044797725200 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near8 : Good 2 252574565971 40864172680980 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 252574565971 40864172680980 183 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 252574565971 40864172680980 1389 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 2 1472535701 238166565120 193 NB :=
  (good_split (chkN_sound [] sk_nil 2 1472535701 238166565120 193 1165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1472535701 238166565120 1165 NB (by decide +kernel) rfl (by decide)))

private theorem near10 : Good 2 53719574908181 8688792628707840 193 NB :=
  (chkN_sound [] sk_nil 2 53719574908181 8688792628707840 193 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near11 : Good 2 1487954923 240647466840 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 1487954923 240647466840 195 969 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1487954923 240647466840 969 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near12 : Good 2 1534212589 248090172000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 1534212589 248090172000 201 943 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1534212589 248090172000 943 NB (by decide +kernel) rfl (by decide)))

private theorem near13 : Good 2 305308305211 49371184678860 201 NB :=
  (chkN_sound [] sk_nil 2 305308305211 49371184678860 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 2 1626727921 262975582320 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 1626727921 262975582320 213 895 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1626727921 262975582320 895 NB (by decide +kernel) rfl (by decide)))

private theorem near15 : Good 2 383391245419 61964241809580 225 NB :=
  (chkN_sound [] sk_nil 2 383391245419 61964241809580 225 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 397268545219 64202015161020 229 NB :=
  (chkN_sound [] sk_nil 2 397268545219 64202015161020 229 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 1765500919 285303697800 231 NB :=
  (chkN_sound [] sk_nil 2 1765500919 285303697800 231 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 404299710451 65335787247060 231 NB :=
  (chkN_sound [] sk_nil 2 404299710451 65335787247060 231 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 1842597029 297708206400 241 NB :=
  (chkN_sound [] sk_nil 2 1842597029 297708206400 241 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 1858016251 300189108120 243 NB :=
  (chkN_sound [] sk_nil 2 1858016251 300189108120 243 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 485713202611 78462238247580 253 NB :=
  (chkN_sound [] sk_nil 2 485713202611 78462238247580 253 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 1981370027 320036321880 259 NB :=
  (chkN_sound [] sk_nil 2 1981370027 320036321880 259 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 509212096939 82250575174020 259 NB :=
  (chkN_sound [] sk_nil 2 509212096939 82250575174020 259 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 2089304581 337402633920 273 NB :=
  (chkN_sound [] sk_nil 2 2089304581 337402633920 273 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 2135562247 344845339080 279 NB :=
  (chkN_sound [] sk_nil 2 2135562247 344845339080 279 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 2166400691 349807142520 283 NB :=
  (chkN_sound [] sk_nil 2 2166400691 349807142520 283 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 608758594171 98297047498980 283 NB :=
  (chkN_sound [] sk_nil 2 608758594171 98297047498980 283 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 2181819913 352288044240 285 NB :=
  (chkN_sound [] sk_nil 2 2181819913 352288044240 285 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 617455035379 99698756970780 285 NB :=
  (chkN_sound [] sk_nil 2 617455035379 99698756970780 285 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 2228077579 359730749400 291 NB :=
  (chkN_sound [] sk_nil 2 2228077579 359730749400 291 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 2413108243 389501570040 315 NB :=
  (chkN_sound [] sk_nil 2 2413108243 389501570040 315 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 2443946687 394463373480 319 NB :=
  (chkN_sound [] sk_nil 2 2443946687 394463373480 319 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 804336006019 129816903851580 325 NB :=
  (chkN_sound [] sk_nil 2 804336006019 129816903851580 325 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 2551881241 411829685520 333 NB :=
  (chkN_sound [] sk_nil 2 2551881241 411829685520 333 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 875572811659 141296036110020 339 NB :=
  (chkN_sound [] sk_nil 2 875572811659 141296036110020 339 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 2675235017 431676899280 349 NB :=
  (chkN_sound [] sk_nil 2 2675235017 431676899280 349 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 2721492683 439119604440 355 NB :=
  (chkN_sound [] sk_nil 2 2721492683 439119604440 355 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 2783169571 449043211320 363 NB :=
  (chkN_sound [] sk_nil 2 2783169571 449043211320 363 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 2829427237 456485916480 369 NB :=
  (chkN_sound [] sk_nil 2 2829427237 456485916480 369 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 2875684903 463928621640 375 NB :=
  (chkN_sound [] sk_nil 2 2875684903 463928621640 375 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near41 : Good 3 7709611 1240450860 21 NB :=
  (good_split (chkN_sound [(2, 1148732039, 186067629000, 151), (2, 1210408927, 195991235880, 159), (2, 190034201539, 30771864484020, 159), (2, 1256666593, 203433941040, 165), (2, 215013341179, 34803329779020, 169), (2, 1333762703, 215838449640, 175), (2, 230740947619, 37341292238580, 175), (2, 39918183938087, 6460044797725200, 175), (2, 252574565971, 40864172680980, 183), (2, 1472535701, 238166565120, 193), (2, 53719574908181, 8688792628707840, 193)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 sk_nil))))))))))) 3 7709611 1240450860 21 193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1487954923, 240647466840, 195), (2, 1534212589, 248090172000, 201), (2, 305308305211, 49371184678860, 201), (2, 1626727921, 262975582320, 213), (2, 383391245419, 61964241809580, 225), (2, 397268545219, 64202015161020, 229), (2, 1765500919, 285303697800, 231), (2, 404299710451, 65335787247060, 231), (2, 1842597029, 297708206400, 241), (2, 1858016251, 300189108120, 243)] (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil)))))))))) 3 7709611 1240450860 193 243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 485713202611, 78462238247580, 253), (2, 1981370027, 320036321880, 259), (2, 509212096939, 82250575174020, 259), (2, 2089304581, 337402633920, 273), (2, 2135562247, 344845339080, 279), (2, 2166400691, 349807142520, 283), (2, 608758594171, 98297047498980, 283), (2, 2181819913, 352288044240, 285), (2, 617455035379, 99698756970780, 285), (2, 2228077579, 359730749400, 291)] (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 sk_nil)))))))))) 3 7709611 1240450860 243 291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2413108243, 389501570040, 315), (2, 2443946687, 394463373480, 319), (2, 804336006019, 129816903851580, 325), (2, 2551881241, 411829685520, 333), (2, 875572811659, 141296036110020, 339), (2, 2675235017, 431676899280, 349), (2, 2721492683, 439119604440, 355), (2, 2783169571, 449043211320, 363), (2, 2829427237, 456485916480, 369), (2, 2875684903, 463928621640, 375)] (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 sk_nil)))))))))) 3 7709611 1240450860 291 375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7709611 1240450860 375 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near42 : Good 2 35302308769 5718602509686 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 243 1963 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 1963 3683 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 3683 5403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 5403 7123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 7123 8843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 8843 10563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 10563 12283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 12283 14003 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 14003 15573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 15573 16539 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 16539 17479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35302308769 5718602509686 17479 18429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35302308769 5718602509686 18429 NB (by decide +kernel) rfl (by decide))))))))))))))

private theorem near43 : Good 2 9228550849609 1494705638616399 253 NB :=
  (chkN_sound [] sk_nil 2 9228550849609 1494705638616399 253 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 9675029841841 1566873457065081 259 NB :=
  (chkN_sound [] sk_nil 2 9675029841841 1566873457065081 259 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 2 39696787039 6427520176176 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 39696787039 6427520176176 273 1957 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39696787039 6427520176176 1957 2969 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39696787039 6427520176176 2969 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near46 : Good 2 40575682693 6569303709474 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 40575682693 6569303709474 279 1845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40575682693 6569303709474 1845 2811 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40575682693 6569303709474 2811 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 2 41454578347 6711087242772 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 41454578347 6711087242772 285 1761 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41454578347 6711087242772 1761 2749 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41454578347 6711087242772 2749 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 2 42333474001 6852870776070 291 NB :=
  (good_split (chkN_sound [] sk_nil 2 42333474001 6852870776070 291 1723 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42333474001 6852870776070 1723 NB (by decide +kernel) rfl (by decide)))

private theorem near49 : Good 2 12575385500041 2035609818148269 295 NB :=
  (chkN_sound [] sk_nil 2 12575385500041 2035609818148269 295 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 2 45849056617 7420004909262 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 45849056617 7420004909262 315 1543 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45849056617 7420004909262 1543 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 2 48485743579 7845355509156 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 48485743579 7845355509156 333 1513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 48485743579 7845355509156 1513 NB (by decide +kernel) rfl (by decide)))

private theorem near52 : Good 2 52880221849 8554273175646 363 NB :=
  (chkN_sound [] sk_nil 2 52880221849 8554273175646 363 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 53759117503 8696056708944 369 NB :=
  (chkN_sound [] sk_nil 2 53759117503 8696056708944 369 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 54638013157 8837840242242 375 NB :=
  (chkN_sound [] sk_nil 2 54638013157 8837840242242 375 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 58153595773 9404974375434 399 NB :=
  (chkN_sound [] sk_nil 2 58153595773 9404974375434 399 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 59911387081 9688541442030 411 NB :=
  (chkN_sound [] sk_nil 2 59911387081 9688541442030 411 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 61669178389 9972108508626 423 NB :=
  (chkN_sound [] sk_nil 2 61669178389 9972108508626 423 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 64305865351 10397459108520 441 NB :=
  (chkN_sound [] sk_nil 2 64305865351 10397459108520 441 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 66942552313 10822809708414 459 NB :=
  (chkN_sound [] sk_nil 2 66942552313 10822809708414 459 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 67821447967 10964593241712 465 NB :=
  (chkN_sound [] sk_nil 2 67821447967 10964593241712 465 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 33609116291569 5433168626568243 481 NB :=
  (chkN_sound [] sk_nil 2 33609116291569 5433168626568243 481 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 71337030583 11531727374904 489 NB :=
  (chkN_sound [] sk_nil 2 71337030583 11531727374904 489 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 76610404507 12382428574692 525 NB :=
  (chkN_sound [] sk_nil 2 76610404507 12382428574692 525 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 77489300161 12524212107990 531 NB :=
  (chkN_sound [] sk_nil 2 77489300161 12524212107990 531 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 79247091469 12807779174586 543 NB :=
  (chkN_sound [] sk_nil 2 79247091469 12807779174586 543 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 80125987123 12949562707884 549 NB :=
  (chkN_sound [] sk_nil 2 80125987123 12949562707884 549 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 86278256701 13942047440970 591 NB :=
  (chkN_sound [] sk_nil 2 86278256701 13942047440970 591 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near68 : Good 3 146482609 23630588883 21 NB :=
  (good_split (chkN_sound [(2, 35302308769, 5718602509686, 243), (2, 9228550849609, 1494705638616399, 253), (2, 9675029841841, 1566873457065081, 259), (2, 39696787039, 6427520176176, 273), (2, 40575682693, 6569303709474, 279), (2, 41454578347, 6711087242772, 285), (2, 42333474001, 6852870776070, 291), (2, 12575385500041, 2035609818148269, 295), (2, 45849056617, 7420004909262, 315), (2, 48485743579, 7845355509156, 333)] (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 sk_nil)))))))))) 3 146482609 23630588883 21 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 52880221849, 8554273175646, 363), (2, 53759117503, 8696056708944, 369), (2, 54638013157, 8837840242242, 375), (2, 58153595773, 9404974375434, 399), (2, 59911387081, 9688541442030, 411), (2, 61669178389, 9972108508626, 423), (2, 64305865351, 10397459108520, 441), (2, 66942552313, 10822809708414, 459), (2, 67821447967, 10964593241712, 465), (2, 33609116291569, 5433168626568243, 481)] (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 sk_nil)))))))))) 3 146482609 23630588883 333 481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 71337030583, 11531727374904, 489), (2, 76610404507, 12382428574692, 525), (2, 77489300161, 12524212107990, 531), (2, 79247091469, 12807779174586, 543), (2, 80125987123, 12949562707884, 549), (2, 86278256701, 13942047440970, 591)] (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 sk_nil)))))) 3 146482609 23630588883 481 611 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 146482609 23630588883 611 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 2 715274579747 115853148520560 259 NB :=
  (good_split (chkN_sound [] sk_nil 2 715274579747 115853148520560 259 1979 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 715274579747 115853148520560 1979 3699 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 715274579747 115853148520560 3699 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 2 731973597173 118547407788480 265 NB :=
  (good_split (chkN_sound [] sk_nil 2 731973597173 118547407788480 265 1985 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 731973597173 118547407788480 1985 3693 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 731973597173 118547407788480 3693 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 2 754238953741 122139753479040 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 754238953741 122139753479040 273 1993 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 754238953741 122139753479040 1993 3099 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 754238953741 122139753479040 3099 3859 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 754238953741 122139753479040 3859 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near72 : Good 2 770937971167 124834012746960 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 770937971167 124834012746960 279 1999 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 770937971167 124834012746960 1999 2831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 770937971167 124834012746960 2831 3561 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 770937971167 124834012746960 3561 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near73 : Good 2 782070649451 126630185592240 283 NB :=
  (good_split (chkN_sound [] sk_nil 2 782070649451 126630185592240 283 1979 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 782070649451 126630185592240 1979 2955 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 782070649451 126630185592240 2955 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near74 : Good 2 787636988593 127528272014880 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 787636988593 127528272014880 285 1921 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 787636988593 127528272014880 1921 2685 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 787636988593 127528272014880 2685 3415 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 787636988593 127528272014880 3415 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 2 804336006019 130222531282800 291 NB :=
  (good_split (chkN_sound [] sk_nil 2 804336006019 130222531282800 291 1813 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 804336006019 130222531282800 1813 2595 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 804336006019 130222531282800 2595 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 2 871132075723 140999568354480 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 871132075723 140999568354480 315 1519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 871132075723 140999568354480 1519 2255 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 871132075723 140999568354480 2255 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near77 : Good 2 882264754007 142795741199760 319 NB :=
  (good_split (chkN_sound [] sk_nil 2 882264754007 142795741199760 319 1619 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 882264754007 142795741199760 1619 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near78 : Good 2 921229128001 149082346158240 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 921229128001 149082346158240 333 1429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 921229128001 149082346158240 1429 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 2 965759841137 156267037539360 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 965759841137 156267037539360 349 1533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 965759841137 156267037539360 1533 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near80 : Good 2 982458858563 158961296807280 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 982458858563 158961296807280 355 1511 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 982458858563 158961296807280 1511 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 2 1004724215131 162553642497840 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 1004724215131 162553642497840 363 1335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1004724215131 162553642497840 1335 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 2 1021423232557 165247901765760 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 1021423232557 165247901765760 369 1335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1021423232557 165247901765760 1335 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near83 : Good 2 1038122249983 167942161033680 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 1038122249983 167942161033680 375 1329 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1038122249983 167942161033680 1329 NB (by decide +kernel) rfl (by decide)))

private theorem near84 : Good 2 1065953945693 172432593146880 385 NB :=
  (chkN_sound [] sk_nil 2 1065953945693 172432593146880 385 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near85 : Good 2 1104918319687 178719198105360 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 1104918319687 178719198105360 399 1279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1104918319687 178719198105360 1279 NB (by decide +kernel) rfl (by decide)))

private theorem near86 : Good 2 1116050997971 180515370950640 403 NB :=
  (chkN_sound [] sk_nil 2 1116050997971 180515370950640 403 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 1138316354539 184107716641200 411 NB :=
  (chkN_sound [] sk_nil 2 1138316354539 184107716641200 411 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 1171714389391 189496235177040 423 NB :=
  (chkN_sound [] sk_nil 2 1171714389391 189496235177040 423 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 1216245102527 196680926558160 439 NB :=
  (chkN_sound [] sk_nil 2 1216245102527 196680926558160 439 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 1221811441669 197579012980800 441 NB :=
  (chkN_sound [] sk_nil 2 1221811441669 197579012980800 441 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 1232944119953 199375185826080 445 NB :=
  (chkN_sound [] sk_nil 2 1232944119953 199375185826080 445 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 1271908493947 205661790784560 459 NB :=
  (chkN_sound [] sk_nil 2 1271908493947 205661790784560 459 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 1288607511373 208356050052480 465 NB :=
  (chkN_sound [] sk_nil 2 1288607511373 208356050052480 465 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 1333138224509 215540741433600 481 NB :=
  (chkN_sound [] sk_nil 2 1333138224509 215540741433600 481 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 1355403581077 219133087124160 489 NB :=
  (chkN_sound [] sk_nil 2 1355403581077 219133087124160 489 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 1366536259361 220929259969440 493 NB :=
  (chkN_sound [] sk_nil 2 1366536259361 220929259969440 493 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 1388801615929 224521605660000 501 NB :=
  (chkN_sound [] sk_nil 2 1388801615929 224521605660000 501 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 1455597685633 235298642731680 525 NB :=
  (chkN_sound [] sk_nil 2 1455597685633 235298642731680 525 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 1472296703059 237992901999600 531 NB :=
  (chkN_sound [] sk_nil 2 1472296703059 237992901999600 531 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 1522393755337 246075679803360 549 NB :=
  (chkN_sound [] sk_nil 2 1522393755337 246075679803360 549 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 1533526433621 247871852648640 553 NB :=
  (chkN_sound [] sk_nil 2 1533526433621 247871852648640 553 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 1566924468473 253260371184480 565 NB :=
  (chkN_sound [] sk_nil 2 1566924468473 253260371184480 565 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 1605888842467 259546976142960 579 NB :=
  (chkN_sound [] sk_nil 2 1605888842467 259546976142960 579 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 1639286877319 264935494678800 591 NB :=
  (chkN_sound [] sk_nil 2 1639286877319 264935494678800 591 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 1667118573029 269425926792000 601 NB :=
  (chkN_sound [] sk_nil 2 1667118573029 269425926792000 601 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 1706082947023 275712531750480 615 NB :=
  (chkN_sound [] sk_nil 2 1706082947023 275712531750480 615 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 1717215625307 277508704595760 619 NB :=
  (chkN_sound [] sk_nil 2 1717215625307 277508704595760 619 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 1722781964449 278406791018400 621 NB :=
  (chkN_sound [] sk_nil 2 1722781964449 278406791018400 621 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 1856374103857 299960865161760 669 NB :=
  (chkN_sound [] sk_nil 2 1856374103857 299960865161760 669 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 1873073121283 302655124429680 675 NB :=
  (chkN_sound [] sk_nil 2 1873073121283 302655124429680 675 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 1884205799567 304451297274960 679 NB :=
  (chkN_sound [] sk_nil 2 1884205799567 304451297274960 679 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 1923170173561 310737902233440 693 NB :=
  (chkN_sound [] sk_nil 2 1923170173561 310737902233440 693 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 1939869190987 313432161501360 699 NB :=
  (chkN_sound [] sk_nil 2 1939869190987 313432161501360 699 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 1956568208413 316126420769280 705 NB :=
  (chkN_sound [] sk_nil 2 1956568208413 316126420769280 705 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 1973267225839 318820680037200 711 NB :=
  (chkN_sound [] sk_nil 2 1973267225839 318820680037200 711 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 3 2783169571 449043211320 21 NB :=
  (good_split (chkN_sound [(2, 715274579747, 115853148520560, 259), (2, 731973597173, 118547407788480, 265), (2, 754238953741, 122139753479040, 273), (2, 770937971167, 124834012746960, 279), (2, 782070649451, 126630185592240, 283), (2, 787636988593, 127528272014880, 285), (2, 804336006019, 130222531282800, 291), (2, 871132075723, 140999568354480, 315), (2, 882264754007, 142795741199760, 319), (2, 921229128001, 149082346158240, 333)] (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 sk_nil)))))))))) 3 2783169571 449043211320 21 333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 965759841137, 156267037539360, 349), (2, 982458858563, 158961296807280, 355), (2, 1004724215131, 162553642497840, 363), (2, 1021423232557, 165247901765760, 369), (2, 1038122249983, 167942161033680, 375), (2, 1065953945693, 172432593146880, 385), (2, 1104918319687, 178719198105360, 399), (2, 1116050997971, 180515370950640, 403), (2, 1138316354539, 184107716641200, 411), (2, 1171714389391, 189496235177040, 423)] (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 sk_nil)))))))))) 3 2783169571 449043211320 333 423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1216245102527, 196680926558160, 439), (2, 1221811441669, 197579012980800, 441), (2, 1232944119953, 199375185826080, 445), (2, 1271908493947, 205661790784560, 459), (2, 1288607511373, 208356050052480, 465), (2, 1333138224509, 215540741433600, 481), (2, 1355403581077, 219133087124160, 489), (2, 1366536259361, 220929259969440, 493), (2, 1388801615929, 224521605660000, 501), (2, 1455597685633, 235298642731680, 525)] (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 sk_nil)))))))))) 3 2783169571 449043211320 423 525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1472296703059, 237992901999600, 531), (2, 1522393755337, 246075679803360, 549), (2, 1533526433621, 247871852648640, 553), (2, 1566924468473, 253260371184480, 565), (2, 1605888842467, 259546976142960, 579), (2, 1639286877319, 264935494678800, 591), (2, 1667118573029, 269425926792000, 601), (2, 1706082947023, 275712531750480, 615), (2, 1717215625307, 277508704595760, 619), (2, 1722781964449, 278406791018400, 621)] (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 sk_nil)))))))))) 3 2783169571 449043211320 525 621 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 1856374103857, 299960865161760, 669), (2, 1873073121283, 302655124429680, 675), (2, 1884205799567, 304451297274960, 679), (2, 1923170173561, 310737902233440, 693), (2, 1939869190987, 313432161501360, 699), (2, 1956568208413, 316126420769280, 705), (2, 1973267225839, 318820680037200, 711)] (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 sk_nil))))))) 3 2783169571 449043211320 621 NB (by decide +kernel) rfl (by decide))))))

private theorem near117 : Good 2 14330540121079 2320672186233456 273 NB :=
  (chkN_sound [] sk_nil 2 14330540121079 2320672186233456 273 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 14647821452173 2371863484459194 279 NB :=
  (chkN_sound [] sk_nil 2 14647821452173 2371863484459194 279 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 14859342339569 2405991016609686 283 NB :=
  (chkN_sound [] sk_nil 2 14859342339569 2405991016609686 283 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 14965102783267 2423054782684932 285 NB :=
  (chkN_sound [] sk_nil 2 14965102783267 2423054782684932 285 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 15282384114361 2474246080910670 291 NB :=
  (chkN_sound [] sk_nil 2 15282384114361 2474246080910670 291 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 16551509438737 2679011273813622 315 NB :=
  (chkN_sound [] sk_nil 2 16551509438737 2679011273813622 315 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 16763030326133 2713138805964114 319 NB :=
  (chkN_sound [] sk_nil 2 16763030326133 2713138805964114 319 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 17503353432019 2832585168490836 333 NB :=
  (chkN_sound [] sk_nil 2 17503353432019 2832585168490836 333 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 18349436981603 2969095297092804 349 NB :=
  (chkN_sound [] sk_nil 2 18349436981603 2969095297092804 349 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 18666718312697 3020286595318542 355 NB :=
  (chkN_sound [] sk_nil 2 18666718312697 3020286595318542 355 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 20253124968167 3276243086447232 385 NB :=
  (chkN_sound [] sk_nil 2 20253124968167 3276243086447232 385 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 20993448074053 3395689448973954 399 NB :=
  (chkN_sound [] sk_nil 2 20993448074053 3395689448973954 399 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 21204968961449 3429816981124446 403 NB :=
  (chkN_sound [] sk_nil 2 21204968961449 3429816981124446 403 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 21628010736241 3498072045425430 411 NB :=
  (chkN_sound [] sk_nil 2 21628010736241 3498072045425430 411 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 22262573398429 3600454641876906 423 NB :=
  (chkN_sound [] sk_nil 2 22262573398429 3600454641876906 423 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 23108656948013 3736964770478874 439 NB :=
  (chkN_sound [] sk_nil 2 23108656948013 3736964770478874 439 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 23214417391711 3754028536554120 441 NB :=
  (chkN_sound [] sk_nil 2 23214417391711 3754028536554120 441 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 23425938279107 3788156068704612 445 NB :=
  (chkN_sound [] sk_nil 2 23425938279107 3788156068704612 445 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 24166261384993 3907602431231334 459 NB :=
  (chkN_sound [] sk_nil 2 24166261384993 3907602431231334 459 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 24483542716087 3958793729457072 465 NB :=
  (chkN_sound [] sk_nil 2 24483542716087 3958793729457072 465 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 28925481351403 4675471904617404 549 NB :=
  (chkN_sound [] sk_nil 2 28925481351403 4675471904617404 549 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 29771564900987 4811982033219372 565 NB :=
  (chkN_sound [] sk_nil 2 29771564900987 4811982033219372 565 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 30511888006873 4931428395746094 579 NB :=
  (chkN_sound [] sk_nil 2 30511888006873 4931428395746094 579 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 31146450669061 5033810992197570 591 NB :=
  (chkN_sound [] sk_nil 2 31146450669061 5033810992197570 591 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 31675252887551 5119129822573800 601 NB :=
  (chkN_sound [] sk_nil 2 31675252887551 5119129822573800 601 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near142 : Good 3 52880221849 8531883037623 21 NB :=
  (good_split (chkN_sound [(2, 14330540121079, 2320672186233456, 273), (2, 14647821452173, 2371863484459194, 279), (2, 14859342339569, 2405991016609686, 283), (2, 14965102783267, 2423054782684932, 285), (2, 15282384114361, 2474246080910670, 291), (2, 16551509438737, 2679011273813622, 315), (2, 16763030326133, 2713138805964114, 319), (2, 17503353432019, 2832585168490836, 333), (2, 18349436981603, 2969095297092804, 349), (2, 18666718312697, 3020286595318542, 355)] (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil)))))))))) 3 52880221849 8531883037623 21 355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 20253124968167, 3276243086447232, 385), (2, 20993448074053, 3395689448973954, 399), (2, 21204968961449, 3429816981124446, 403), (2, 21628010736241, 3498072045425430, 411), (2, 22262573398429, 3600454641876906, 423), (2, 23108656948013, 3736964770478874, 439), (2, 23214417391711, 3754028536554120, 441), (2, 23425938279107, 3788156068704612, 445), (2, 24166261384993, 3907602431231334, 459), (2, 24483542716087, 3958793729457072, 465)] (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 sk_nil)))))))))) 3 52880221849 8531883037623 355 465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 52880221849 8531883037623 465 505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 28925481351403, 4675471904617404, 549), (2, 29771564900987, 4811982033219372, 565), (2, 30511888006873, 4931428395746094, 579), (2, 31146450669061, 5033810992197570, 591), (2, 31675252887551, 5119129822573800, 601)] (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 sk_nil))))) 3 52880221849 8531883037623 505 613 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 52880221849 8531883037623 613 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 2 625290029 101220790176 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 625290029 101220790176 69 1549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 625290029 101220790176 1549 2285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 625290029 101220790176 2285 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 2 2806926940181 454481347890240 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 2806926940181 454481347890240 69 1789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2806926940181 454481347890240 1789 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 2 47046075167 7610910296616 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 47046075167 7610910296616 73 1313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47046075167 7610910296616 1313 NB (by decide +kernel) rfl (by decide)))

private theorem near146 : Good 2 681286151 110152036368 75 NB :=
  (chkN_sound [] sk_nil 2 681286151 110152036368 75 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 737282273 119083282560 81 NB :=
  (chkN_sound [] sk_nil 2 737282273 119083282560 81 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 4601378665793 743317849739520 81 NB :=
  (chkN_sound [] sk_nil 2 4601378665793 743317849739520 81 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 73924213727 11924702207352 91 NB :=
  (chkN_sound [] sk_nil 2 73924213727 11924702207352 91 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 95202740087 15336438252696 103 NB :=
  (chkN_sound [] sk_nil 2 95202740087 15336438252696 103 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 1017262883 163739513520 111 NB :=
  (chkN_sound [] sk_nil 2 1017262883 163739513520 111 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 1185251249 190533252096 129 NB :=
  (chkN_sound [] sk_nil 2 1185251249 190533252096 129 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 19116917395121 3073301356308480 129 NB :=
  (chkN_sound [] sk_nil 2 19116917395121 3073301356308480 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 3 9332687 1488541032 25 NB :=
  (good_split (chkN_sound [(2, 625290029, 101220790176, 69), (2, 2806926940181, 454481347890240, 69), (2, 47046075167, 7610910296616, 73), (2, 681286151, 110152036368, 75), (2, 737282273, 119083282560, 81), (2, 4601378665793, 743317849739520, 81), (2, 73924213727, 11924702207352, 91), (2, 95202740087, 15336438252696, 103), (2, 1017262883, 163739513520, 111), (2, 1185251249, 190533252096, 129), (2, 19116917395121, 3073301356308480, 129)] (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 sk_nil))))))))))) 3 9332687 1488541032 25 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9332687 1488541032 129 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 2 360400373879 58380579275040 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 360400373879 58380579275040 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 360400373879 58380579275040 1795 3515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 360400373879 58380579275040 3515 5235 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 360400373879 58380579275040 5235 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 2 390022322417 63114139756800 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 390022322417 63114139756800 81 1417 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 390022322417 63114139756800 1417 NB (by decide +kernel) rfl (by decide)))

private theorem near157 : Good 2 50362249506023 8128312273928880 103 NB :=
  (chkN_sound [] sk_nil 2 50362249506023 8128312273928880 103 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 538132065107 86781942165600 111 NB :=
  (chkN_sound [] sk_nil 2 538132065107 86781942165600 111 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 84723709810103 13642910235179280 133 NB :=
  (chkN_sound [] sk_nil 2 84723709810103 13642910235179280 133 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 745485704873 119916865537920 153 NB :=
  (chkN_sound [] sk_nil 2 745485704873 119916865537920 153 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 775107653411 124650426019680 159 NB :=
  (chkN_sound [] sk_nil 2 775107653411 124650426019680 159 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 804729601949 129383986501440 165 NB :=
  (chkN_sound [] sk_nil 2 804729601949 129383986501440 165 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 137687753796047 22134917739456720 169 NB :=
  (chkN_sound [] sk_nil 2 137687753796047 22134917739456720 169 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 147759216298967 23749061863736880 175 NB :=
  (chkN_sound [] sk_nil 2 147759216298967 23749061863736880 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near165 : Good 3 4936991423 788926746960 25 NB :=
  (good_split (chkN_sound [(2, 360400373879, 58380579275040, 75), (2, 390022322417, 63114139756800, 81), (2, 50362249506023, 8128312273928880, 103), (2, 538132065107, 86781942165600, 111), (2, 84723709810103, 13642910235179280, 133), (2, 745485704873, 119916865537920, 153), (2, 775107653411, 124650426019680, 159), (2, 804729601949, 129383986501440, 165), (2, 137687753796047, 22134917739456720, 169), (2, 147759216298967, 23749061863736880, 175)] (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 sk_nil)))))))))) 3 4936991423 788926746960 25 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4936991423 788926746960 175 NB (by decide +kernel) rfl (by decide)))

private theorem near166 : Good 2 8289208599217 1342757912994102 75 NB :=
  (chkN_sound [] sk_nil 2 8289208599217 1342757912994102 75 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 8970513415591 1451630176209840 81 NB :=
  (chkN_sound [] sk_nil 2 8970513415591 1451630176209840 81 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 12831240708377 2068573001099022 115 NB :=
  (chkN_sound [] sk_nil 2 12831240708377 2068573001099022 115 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 14420951946583 2322608281935744 129 NB :=
  (chkN_sound [] sk_nil 2 14420951946583 2322608281935744 129 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 14875155157499 2395189790746236 133 NB :=
  (chkN_sound [] sk_nil 2 14875155157499 2395189790746236 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 3 113550802729 18145377202623 25 NB :=
  (good_split (chkN_sound [(2, 8289208599217, 1342757912994102, 75), (2, 8970513415591, 1451630176209840, 81), (2, 12831240708377, 2068573001099022, 115), (2, 14420951946583, 2322608281935744, 129), (2, 14875155157499, 2395189790746236, 133)] (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 sk_nil))))) 3 113550802729 18145377202623 25 151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 113550802729 18145377202623 151 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 505993943 81869756760 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 505993943 81869756760 45 1213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 505993943 81869756760 1213 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 2 935582800607 151459050006000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 935582800607 151459050006000 45 1609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 935582800607 151459050006000 1609 2583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 935582800607 151459050006000 2583 NB (by decide +kernel) rfl (by decide))))

private theorem near174 : Good 2 25993967909 4199546386530 49 NB :=
  (chkN_sound [] sk_nil 2 25993967909 4199546386530 49 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 40961974781 6588654742890 61 NB :=
  (chkN_sound [] sk_nil 2 40961974781 6588654742890 61 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 142588634212661 22935218800577490 61 NB :=
  (chkN_sound [] sk_nil 2 142588634212661 22935218800577490 61 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 788409167 126525987720 69 NB :=
  (chkN_sound [] sk_nil 2 788409167 126525987720 69 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 3539168750663 568101684862800 69 NB :=
  (chkN_sound [] sk_nil 2 3539168750663 568101684862800 69 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 237124306294421 38062814746483890 69 NB :=
  (chkN_sound [] sk_nil 2 237124306294421 38062814746483890 69 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 59318964341 9513637870770 73 NB :=
  (chkN_sound [] sk_nil 2 59318964341 9513637870770 73 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 859012973 137690045460 75 NB :=
  (chkN_sound [] sk_nil 2 859012973 137690045460 75 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 334170649717541 53573821648707690 75 NB :=
  (chkN_sound [] sk_nil 2 334170649717541 53573821648707690 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near183 : Good 3 11767301 1860676290 31 NB :=
  (good_split (chkN_sound [(2, 505993943, 81869756760, 45), (2, 935582800607, 151459050006000, 45), (2, 25993967909, 4199546386530, 49), (2, 40961974781, 6588654742890, 61), (2, 142588634212661, 22935218800577490, 61), (2, 788409167, 126525987720, 69), (2, 3539168750663, 568101684862800, 69), (2, 237124306294421, 38062814746483890, 69), (2, 59318964341, 9513637870770, 73), (2, 859012973, 137690045460, 75), (2, 334170649717541, 53573821648707690, 75)] (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 sk_nil))))))))))) 3 11767301 1860676290 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11767301 1860676290 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near184 : Good 2 425540906063 68934335191920 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 425540906063 68934335191920 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 425540906063 68934335191920 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 425540906063 68934335191920 3485 5205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 425540906063 68934335191920 5205 NB (by decide +kernel) rfl (by decide)))))

private theorem near185 : Good 2 49887249010781 8010483087188340 73 NB :=
  (chkN_sound [] sk_nil 2 49887249010781 8010483087188340 73 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 722429910293 115935018277320 75 NB :=
  (chkN_sound [] sk_nil 2 722429910293 115935018277320 75 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 781807711139 125335154894400 81 NB :=
  (chkN_sound [] sk_nil 2 781807711139 125335154894400 81 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 68175611671349 10924525438483140 85 NB :=
  (chkN_sound [] sk_nil 2 68175611671349 10924525438483140 85 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 78388593416861 12550749073237980 91 NB :=
  (chkN_sound [] sk_nil 2 78388593416861 12550749073237980 91 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 1078696715369 172335837979800 111 NB :=
  (chkN_sound [] sk_nil 2 1078696715369 172335837979800 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near191 : Good 3 9896300141 1566689436180 31 NB :=
  (good_split (chkN_sound [(2, 425540906063, 68934335191920, 45), (2, 49887249010781, 8010483087188340, 73), (2, 722429910293, 115935018277320, 75), (2, 781807711139, 125335154894400, 81), (2, 68175611671349, 10924525438483140, 85), (2, 78388593416861, 12550749073237980, 91), (2, 1078696715369, 172335837979800, 111)] (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 sk_nil))))))) 3 9896300141 1566689436180 31 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9896300141 1566689436180 111 NB (by decide +kernel) rfl (by decide)))

private theorem near192 : Good 2 12340686275827 1999098449557572 45 NB :=
  (chkN_sound [] sk_nil 2 12340686275827 1999098449557572 45 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 13488657092183 2180834672244624 49 NB :=
  (chkN_sound [] sk_nil 2 13488657092183 2180834672244624 49 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 32430175562057 5179482346580982 115 NB :=
  (chkN_sound [] sk_nil 2 32430175562057 5179482346580982 115 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 36448073419303 5815559125985664 129 NB :=
  (chkN_sound [] sk_nil 2 36448073419303 5815559125985664 129 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 3 286992704089 45434055671763 31 NB :=
  (chkN_sound [(2, 12340686275827, 1999098449557572, 45), (2, 13488657092183, 2180834672244624, 49), (2, 32430175562057, 5179482346580982, 115), (2, 36448073419303, 5815559125985664, 129)] (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 sk_nil)))) 3 286992704089 45434055671763 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near197 : Good 2 21145028359 3419674930848 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 21145028359 3419674930848 43 949 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 21145028359 3419674930848 949 NB (by decide +kernel) rfl (by decide)))

private theorem near198 : Good 2 540890077 87327740544 45 NB :=
  (chkN_sound [] sk_nil 2 540890077 87327740544 45 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 23258273311 3757077564768 45 NB :=
  (chkN_sound [] sk_nil 2 23258273311 3757077564768 45 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 1000105752373 161556320006400 45 NB :=
  (chkN_sound [] sk_nil 2 1000105752373 161556320006400 45 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 591205433 95266626048 49 NB :=
  (chkN_sound [] sk_nil 2 591205433 95266626048 49 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 27786655351 4479516145632 49 NB :=
  (chkN_sound [] sk_nil 2 27786655351 4479516145632 49 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 99253090131559 15961567929216096 55 NB :=
  (chkN_sound [] sk_nil 2 99253090131559 15961567929216096 55 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 43786938559 7027898392416 61 NB :=
  (chkN_sound [] sk_nil 2 43786938559 7027898392416 61 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 2583429374981 414647989873920 61 NB :=
  (chkN_sound [] sk_nil 2 2583429374981 414647989873920 61 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 152422333123879 24464233387282656 61 NB :=
  (chkN_sound [] sk_nil 2 152422333123879 24464233387282656 61 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 918255247 146869381824 75 NB :=
  (chkN_sound [] sk_nil 2 918255247 146869381824 75 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 67032633031 10723449594528 75 NB :=
  (chkN_sound [] sk_nil 2 67032633031 10723449594528 75 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 357216901422199 57145409758621536 75 NB :=
  (chkN_sound [] sk_nil 2 357216901422199 57145409758621536 75 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 993728281 158777710080 81 NB :=
  (chkN_sound [] sk_nil 2 993728281 158777710080 81 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 6201858201721 991090466319360 81 NB :=
  (chkN_sound [] sk_nil 2 6201858201721 991090466319360 81 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 489946797935959 78296148823950816 81 NB :=
  (chkN_sound [] sk_nil 2 489946797935959 78296148823950816 81 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 86655621871 13839462154848 85 NB :=
  (chkN_sound [] sk_nil 2 86655621871 13839462154848 85 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 596970579069319 95340221501343456 85 NB :=
  (chkN_sound [] sk_nil 2 596970579069319 95340221501343456 85 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 99636983719 15899602943136 91 NB :=
  (chkN_sound [] sk_nil 2 99636983719 15899602943136 91 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 118354296151 18868746121632 99 NB :=
  (chkN_sound [] sk_nil 2 118354296151 18868746121632 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 3 12578839 1984721376 33 NB :=
  (good_split (chkN_sound [(2, 21145028359, 3419674930848, 43), (2, 540890077, 87327740544, 45), (2, 23258273311, 3757077564768, 45), (2, 1000105752373, 161556320006400, 45), (2, 591205433, 95266626048, 49), (2, 27786655351, 4479516145632, 49), (2, 99253090131559, 15961567929216096, 55), (2, 43786938559, 7027898392416, 61), (2, 2583429374981, 414647989873920, 61), (2, 152422333123879, 24464233387282656, 61)] (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil)))))))))) 3 12578839 1984721376 33 61 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 918255247, 146869381824, 75), (2, 67032633031, 10723449594528, 75), (2, 357216901422199, 57145409758621536, 75), (2, 993728281, 158777710080, 81), (2, 6201858201721, 991090466319360, 81), (2, 489946797935959, 78296148823950816, 81), (2, 86655621871, 13839462154848, 85), (2, 596970579069319, 95340221501343456, 85), (2, 99636983719, 15899602943136, 91), (2, 118354296151, 18868746121632, 99)] (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil)))))))))) 3 12578839 1984721376 61 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12578839 1984721376 99 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 2 655495879129 106116787697877 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 655495879129 106116787697877 43 1607 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 655495879129 106116787697877 1607 2571 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 655495879129 106116787697877 2571 NB (by decide +kernel) rfl (by decide))))

private theorem near219 : Good 2 16767592387 2709888948756 45 NB :=
  (chkN_sound [] sk_nil 2 16767592387 2709888948756 45 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 1357395095329 218084471989659 61 NB :=
  (chkN_sound [] sk_nil 2 1357395095329 218084471989659 61 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 26126248603 4188010193532 69 NB :=
  (chkN_sound [] sk_nil 2 26126248603 4188010193532 69 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 1965707749369 314901413522487 73 NB :=
  (chkN_sound [] sk_nil 2 1965707749369 314901413522487 73 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 28465912657 4557540504726 75 NB :=
  (chkN_sound [] sk_nil 2 28465912657 4557540504726 75 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 30805576711 4927070815920 81 NB :=
  (chkN_sound [] sk_nil 2 30805576711 4927070815920 81 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 192257604253351 30754776032972640 81 NB :=
  (chkN_sound [] sk_nil 2 192257604253351 30754776032972640 81 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 2686324278001 429455809992627 85 NB :=
  (chkN_sound [] sk_nil 2 2686324278001 429455809992627 85 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 3088746495289 493384553829189 91 NB :=
  (chkN_sound [] sk_nil 2 3088746495289 493384553829189 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near228 : Good 3 389944009 61588385199 33 NB :=
  (good_split (chkN_sound [(2, 655495879129, 106116787697877, 43), (2, 16767592387, 2709888948756, 45), (2, 1357395095329, 218084471989659, 61), (2, 26126248603, 4188010193532, 69), (2, 1965707749369, 314901413522487, 73), (2, 28465912657, 4557540504726, 75), (2, 30805576711, 4927070815920, 81), (2, 192257604253351, 30754776032972640, 81), (2, 2686324278001, 429455809992627, 85), (2, 3088746495289, 493384553829189, 91)] (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 sk_nil)))))))))) 3 389944009 61588385199 33 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 389944009 61588385199 91 NB (by decide +kernel) rfl (by decide)))

private theorem near229 : Good 2 16113656283907 2604290607495060 45 NB :=
  (chkN_sound [] sk_nil 2 16113656283907 2604290607495060 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near230 : Good 3 374736192649 59188422897615 33 NB :=
  (good_split (chkN_sound [(2, 16113656283907, 2604290607495060, 45)] (sk_cons near229 sk_nil) 3 374736192649 59188422897615 33 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 374736192649 59188422897615 77 NB (by decide +kernel) rfl (by decide)))

private theorem near231 : Good 2 645578479 103701691896 45 NB :=
  (chkN_sound [] sk_nil 2 645578479 103701691896 45 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 51328008129853 8249471947183434 45 NB :=
  (chkN_sound [] sk_nil 2 51328008129853 8249471947183434 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 705632291 113129118432 49 NB :=
  (chkN_sound [] sk_nil 2 705632291 113129118432 49 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 73260861348493 11750723888388474 49 NB :=
  (chkN_sound [] sk_nil 2 73260861348493 11750723888388474 49 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 118463365640893 18954361915944114 55 NB :=
  (chkN_sound [] sk_nil 2 118463365640893 18954361915944114 55 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 885793727 141411398040 61 NB :=
  (chkN_sound [] sk_nil 2 885793727 141411398040 61 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 52261829893 8345629340994 61 NB :=
  (chkN_sound [] sk_nil 2 52261829893 8345629340994 61 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 3083447963687 492394487975280 61 NB :=
  (chkN_sound [] sk_nil 2 3083447963687 492394487975280 61 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 181923429857533 29051277147398154 61 NB :=
  (chkN_sound [] sk_nil 2 181923429857533 29051277147398154 61 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 1005901351 160266251112 69 NB :=
  (chkN_sound [] sk_nil 2 1005901351 160266251112 69 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 4515491164639 719595467492880 69 NB :=
  (chkN_sound [] sk_nil 2 4515491164639 719595467492880 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 15013453 2356856634 39 NB :=
  (good_split (chkN_sound [(2, 645578479, 103701691896, 45), (2, 51328008129853, 8249471947183434, 45), (2, 705632291, 113129118432, 49), (2, 73260861348493, 11750723888388474, 49), (2, 118463365640893, 18954361915944114, 55), (2, 885793727, 141411398040, 61), (2, 52261829893, 8345629340994, 61), (2, 3083447963687, 492394487975280, 61), (2, 181923429857533, 29051277147398154, 61), (2, 1005901351, 160266251112, 69), (2, 4515491164639, 719595467492880, 69)] (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil))))))))))) 3 15013453 2356856634 39 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15013453 2356856634 69 NB (by decide +kernel) rfl (by decide)))

private theorem near243 : Good 2 1212651612263 193733615314800 61 NB :=
  (chkN_sound [] sk_nil 2 1212651612263 193733615314800 61 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 71546445123517 11433512197161780 61 NB :=
  (chkN_sound [] sk_nil 2 71546445123517 11433512197161780 61 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 1377078949519 219564764023440 69 NB :=
  (chkN_sound [] sk_nil 2 1377078949519 219564764023440 69 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 103609775888437 16509332918409540 73 NB :=
  (chkN_sound [] sk_nil 2 103609775888437 16509332918409540 73 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 109529160029653 17445712059097740 75 NB :=
  (chkN_sound [] sk_nil 2 109529160029653 17445712059097740 75 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 1623719955403 258311487086400 81 NB :=
  (chkN_sound [] sk_nil 2 1623719955403 258311487086400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 3 20553417157 3228893588580 39 NB :=
  (good_split (chkN_sound [(2, 1212651612263, 193733615314800, 61), (2, 71546445123517, 11433512197161780, 61), (2, 1377078949519, 219564764023440, 69), (2, 103609775888437, 16509332918409540, 73), (2, 109529160029653, 17445712059097740, 75), (2, 1623719955403, 258311487086400, 81)] (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 sk_nil)))))) 3 20553417157 3228893588580 39 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20553417157 3228893588580 81 NB (by decide +kernel) rfl (by decide)))

private theorem near250 : Good 3 760476434809 119469124800003 39 NB :=
  (chkN_sound [] sk_nil 3 760476434809 119469124800003 39 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 40243763651 6411890495340 61 NB :=
  (chkN_sound [] sk_nil 2 40243763651 6411890495340 61 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 2374382055409 378408404066649 61 NB :=
  (chkN_sound [] sk_nil 2 2374382055409 378408404066649 61 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 140088541269131 22326202704773880 61 NB :=
  (chkN_sound [] sk_nil 2 140088541269131 22326202704773880 61 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 45700545163 7266809228052 69 NB :=
  (chkN_sound [] sk_nil 2 45700545163 7266809228052 69 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 205149747236707 32627973433953480 69 NB :=
  (chkN_sound [] sk_nil 2 205149747236707 32627973433953480 69 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 3438454450249 546399935044557 73 NB :=
  (chkN_sound [] sk_nil 2 3438454450249 546399935044557 73 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 49793131297 7907998277586 75 NB :=
  (chkN_sound [] sk_nil 2 49793131297 7907998277586 75 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 3634898584681 577390739105367 75 NB :=
  (chkN_sound [] sk_nil 2 3634898584681 577390739105367 75 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 336300762486871 53364027295883040 81 NB :=
  (chkN_sound [] sk_nil 2 336300762486871 53364027295883040 81 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 4698970979521 745168540400097 85 NB :=
  (chkN_sound [] sk_nil 2 4698970979521 745168540400097 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near261 : Good 3 682097689 106864841589 43 NB :=
  (good_split (chkN_sound [(2, 40243763651, 6411890495340, 61), (2, 2374382055409, 378408404066649, 61), (2, 140088541269131, 22326202704773880, 61), (2, 45700545163, 7266809228052, 69), (2, 205149747236707, 32627973433953480, 69), (2, 3438454450249, 546399935044557, 73), (2, 49793131297, 7907998277586, 75), (2, 3634898584681, 577390739105367, 75), (2, 336300762486871, 53364027295883040, 81), (2, 4698970979521, 745168540400097, 85)] (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 sk_nil)))))))))) 3 682097689 106864841589 43 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 682097689 106864841589 85 NB (by decide +kernel) rfl (by decide)))

private theorem near262 : Good 2 211424526591187 33638320907513652 61 NB :=
  (chkN_sound [] sk_nil 2 211424526591187 33638320907513652 61 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 1169020489 185571448656 69 NB :=
  (chkN_sound [] sk_nil 2 1169020489 185571448656 69 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 5247732975121 833215804465440 69 NB :=
  (chkN_sound [] sk_nil 2 5247732975121 833215804465440 69 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 351598109333107 55825461628176372 69 NB :=
  (chkN_sound [] sk_nil 2 351598109333107 55825461628176372 69 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 87955705747 13953335543796 73 NB :=
  (chkN_sound [] sk_nil 2 87955705747 13953335543796 73 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 443384712670627 70338960963691860 73 NB :=
  (chkN_sound [] sk_nil 2 443384712670627 70338960963691860 73 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 1273708891 201945400008 75 NB :=
  (chkN_sound [] sk_nil 2 1273708891 201945400008 75 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 92980749043 14744743192476 75 NB :=
  (chkN_sound [] sk_nil 2 92980749043 14744743192476 75 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 1378397293 218319351360 81 NB :=
  (chkN_sound [] sk_nil 2 1378397293 218319351360 81 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 8602577505613 1362749391189120 81 NB :=
  (chkN_sound [] sk_nil 2 8602577505613 1362749391189120 81 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 679603622943427 107657204632932372 81 NB :=
  (chkN_sound [] sk_nil 2 679603622943427 107657204632932372 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 3 17448067 2728991892 45 NB :=
  (good_split (chkN_sound [(2, 211424526591187, 33638320907513652, 61), (2, 1169020489, 185571448656, 69), (2, 5247732975121, 833215804465440, 69), (2, 351598109333107, 55825461628176372, 69), (2, 87955705747, 13953335543796, 73), (2, 443384712670627, 70338960963691860, 73), (2, 1273708891, 201945400008, 75), (2, 92980749043, 14744743192476, 75), (2, 1378397293, 218319351360, 81), (2, 8602577505613, 1362749391189120, 81), (2, 679603622943427, 107657204632932372, 81)] (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 sk_nil))))))))))) 3 17448067 2728991892 45 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17448067 2728991892 81 NB (by decide +kernel) rfl (by decide)))

private theorem near274 : Good 3 32261475883 5048635000200 45 NB :=
  (chkN_sound [] sk_nil 3 32261475883 5048635000200 45 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 3 1387243462969 217091367031143 45 NB :=
  (chkN_sound [] sk_nil 3 1387243462969 217091367031143 45 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 3 1980023279689 309229576010223 49 NB :=
  (chkN_sound [] sk_nil 3 1980023279689 309229576010223 49 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 3 3201712584889 498798997788003 55 NB :=
  (chkN_sound [] sk_nil 3 3201712584889 498798997788003 55 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 3 23940371 3721352580 61 NB :=
  (chkN_sound [] sk_nil 3 23940371 3721352580 61 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 3 1412481889 219621824763 61 NB :=
  (chkN_sound [] sk_nil 3 1412481889 219621824763 61 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 3 4916849455609 764507293352583 61 NB :=
  (chkN_sound [] sk_nil 3 4916849455609 764507293352583 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near281 : Good 4 405769 62022543 17 NB :=
  (good_split (chkN_sound [(3, 7709611, 1240450860, 21), (3, 146482609, 23630588883, 21), (3, 2783169571, 449043211320, 21), (3, 52880221849, 8531883037623, 21), (3, 9332687, 1488541032, 25), (3, 4936991423, 788926746960, 25), (3, 113550802729, 18145377202623, 25), (3, 11767301, 1860676290, 31), (3, 9896300141, 1566689436180, 31), (3, 286992704089, 45434055671763, 31)] (sk_cons near41 (sk_cons near68 (sk_cons near116 (sk_cons near142 (sk_cons near154 (sk_cons near165 (sk_cons near171 (sk_cons near183 (sk_cons near191 (sk_cons near196 sk_nil)))))))))) 4 405769 62022543 17 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 12578839, 1984721376, 33), (3, 389944009, 61588385199, 33), (3, 374736192649, 59188422897615, 33), (3, 15013453, 2356856634, 39), (3, 20553417157, 3228893588580, 39), (3, 760476434809, 119469124800003, 39), (3, 682097689, 106864841589, 43), (3, 17448067, 2728991892, 45), (3, 32261475883, 5048635000200, 45), (3, 1387243462969, 217091367031143, 45)] (sk_cons near217 (sk_cons near228 (sk_cons near230 (sk_cons near242 (sk_cons near249 (sk_cons near250 (sk_cons near261 (sk_cons near273 (sk_cons near274 (sk_cons near275 sk_nil)))))))))) 4 405769 62022543 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 1980023279689, 309229576010223, 49), (3, 3201712584889, 498798997788003, 55), (3, 23940371, 3721352580, 61), (3, 1412481889, 219621824763, 61), (3, 4916849455609, 764507293352583, 61)] (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 sk_nil))))) 4 405769 62022543 45 NB (by decide +kernel) rfl (by decide))))

private theorem near282 : Good 2 2344372191707 379781063602776 2013 NB :=
  (chkN_sound [] sk_nil 2 2344372191707 379781063602776 2013 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 2351366837729 380913611506164 2019 NB :=
  (chkN_sound [] sk_nil 2 2351366837729 380913611506164 2019 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 2386340067839 386576351023104 2049 NB :=
  (chkN_sound [] sk_nil 2 2386340067839 386576351023104 2049 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 2400329359883 388841446829880 2061 NB :=
  (chkN_sound [] sk_nil 2 2400329359883 388841446829880 2061 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 2421313297949 392239090540044 2079 NB :=
  (chkN_sound [] sk_nil 2 2421313297949 392239090540044 2079 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 2428307943971 393371638443432 2085 NB :=
  (chkN_sound [] sk_nil 2 2428307943971 393371638443432 2085 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 2435302589993 394504186346820 2091 NB :=
  (chkN_sound [] sk_nil 2 2435302589993 394504186346820 2091 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near289 : Good 3 1165774337 188757983898 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 1165774337 188757983898 19 1739 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2344372191707, 379781063602776, 2013), (2, 2351366837729, 380913611506164, 2019), (2, 2386340067839, 386576351023104, 2049), (2, 2400329359883, 388841446829880, 2061), (2, 2421313297949, 392239090540044, 2079), (2, 2428307943971, 393371638443432, 2085), (2, 2435302589993, 394504186346820, 2091)] (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 sk_nil))))))) 3 1165774337 188757983898 1739 2099 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1165774337 188757983898 2099 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near290 : Good 2 204559108663 33137512728760 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 204559108663 33137512728760 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 204559108663 33137512728760 1879 3599 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 204559108663 33137512728760 3599 5319 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 204559108663 33137512728760 5319 7039 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 204559108663 33137512728760 7039 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near291 : Good 2 212376654217 34395899288080 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 212376654217 34395899288080 165 1885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 212376654217 34395899288080 1885 3605 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 212376654217 34395899288080 3605 4381 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 212376654217 34395899288080 4381 5081 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 212376654217 34395899288080 5081 5769 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 212376654217 34395899288080 5769 6433 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 212376654217 34395899288080 6433 7111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 212376654217 34395899288080 7111 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 2 225405896807 36493210220280 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 225405896807 36493210220280 175 1739 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 225405896807 36493210220280 1739 2475 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 225405896807 36493210220280 2475 3235 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 225405896807 36493210220280 3235 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 2 233223442361 37751596779600 181 NB :=
  (good_split (chkN_sound [] sk_nil 2 233223442361 37751596779600 181 1589 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 233223442361 37751596779600 1589 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 2 248858533469 40268369898240 193 NB :=
  (good_split (chkN_sound [] sk_nil 2 248858533469 40268369898240 193 1305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 248858533469 40268369898240 1305 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 2 251464381987 40687832084680 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 251464381987 40687832084680 195 1243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 251464381987 40687832084680 1243 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near296 : Good 2 256676079023 41526756457560 199 NB :=
  (good_split (chkN_sound [] sk_nil 2 256676079023 41526756457560 199 1403 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 256676079023 41526756457560 1403 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near297 : Good 2 259281927541 41946218644000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 259281927541 41946218644000 201 1189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 259281927541 41946218644000 1189 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 2 274917018649 44462991762640 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 274917018649 44462991762640 213 1123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 274917018649 44462991762640 1123 NB (by decide +kernel) rfl (by decide)))

private theorem near299 : Good 2 64793120475811 10476697299618660 225 NB :=
  (chkN_sound [] sk_nil 2 64793120475811 10476697299618660 225 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 298369655311 48238151440600 231 NB :=
  (chkN_sound [] sk_nil 2 298369655311 48238151440600 231 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 311398897901 50335462372800 241 NB :=
  (chkN_sound [] sk_nil 2 311398897901 50335462372800 241 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 314004746419 50754924559240 243 NB :=
  (chkN_sound [] sk_nil 2 314004746419 50754924559240 243 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 334851534563 54110622050760 259 NB :=
  (chkN_sound [] sk_nil 2 334851534563 54110622050760 259 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 342669080117 55369008610080 265 NB :=
  (chkN_sound [] sk_nil 2 342669080117 55369008610080 265 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 353092474189 57046857355840 273 NB :=
  (chkN_sound [] sk_nil 2 353092474189 57046857355840 273 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 360910019743 58305243915160 279 NB :=
  (chkN_sound [] sk_nil 2 360910019743 58305243915160 279 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 366121716779 59144168288040 283 NB :=
  (chkN_sound [] sk_nil 2 366121716779 59144168288040 283 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 368727565297 59563630474480 285 NB :=
  (chkN_sound [] sk_nil 2 368727565297 59563630474480 285 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 376545110851 60822017033800 291 NB :=
  (chkN_sound [] sk_nil 2 376545110851 60822017033800 291 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 431267929729 69630722949040 333 NB :=
  (chkN_sound [] sk_nil 2 431267929729 69630722949040 333 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 452114717873 72986420440560 349 NB :=
  (chkN_sound [] sk_nil 2 452114717873 72986420440560 349 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 459932263427 74244806999880 355 NB :=
  (chkN_sound [] sk_nil 2 459932263427 74244806999880 355 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 467749808981 75503193559200 361 NB :=
  (chkN_sound [] sk_nil 2 467749808981 75503193559200 361 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 470355657499 75922655745640 363 NB :=
  (chkN_sound [] sk_nil 2 470355657499 75922655745640 363 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 478173203053 77181042304960 369 NB :=
  (chkN_sound [] sk_nil 2 478173203053 77181042304960 369 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 485990748607 78439428864280 375 NB :=
  (chkN_sound [] sk_nil 2 485990748607 78439428864280 375 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 499019991197 80536739796480 385 NB :=
  (chkN_sound [] sk_nil 2 499019991197 80536739796480 385 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 517260930823 83472975101560 399 NB :=
  (chkN_sound [] sk_nil 2 517260930823 83472975101560 399 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 522472627859 84311899474440 403 NB :=
  (chkN_sound [] sk_nil 2 522472627859 84311899474440 403 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near320 : Good 3 1302924259 209731093220 21 NB :=
  (good_split (chkN_sound [(2, 204559108663, 33137512728760, 159), (2, 212376654217, 34395899288080, 165), (2, 225405896807, 36493210220280, 175), (2, 233223442361, 37751596779600, 181), (2, 248858533469, 40268369898240, 193), (2, 251464381987, 40687832084680, 195), (2, 256676079023, 41526756457560, 199), (2, 259281927541, 41946218644000, 201), (2, 274917018649, 44462991762640, 213), (2, 64793120475811, 10476697299618660, 225)] (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 sk_nil)))))))))) 3 1302924259 209731093220 21 225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 298369655311, 48238151440600, 231), (2, 311398897901, 50335462372800, 241), (2, 314004746419, 50754924559240, 243), (2, 334851534563, 54110622050760, 259), (2, 342669080117, 55369008610080, 265), (2, 353092474189, 57046857355840, 273), (2, 360910019743, 58305243915160, 279), (2, 366121716779, 59144168288040, 283), (2, 368727565297, 59563630474480, 285), (2, 376545110851, 60822017033800, 291)] (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 sk_nil)))))))))) 3 1302924259 209731093220 225 291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 431267929729, 69630722949040, 333), (2, 452114717873, 72986420440560, 349), (2, 459932263427, 74244806999880, 355), (2, 467749808981, 75503193559200, 361), (2, 470355657499, 75922655745640, 363), (2, 478173203053, 77181042304960, 369), (2, 485990748607, 78439428864280, 375), (2, 499019991197, 80536739796480, 385), (2, 517260930823, 83472975101560, 399), (2, 522472627859, 84311899474440, 403)] (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 sk_nil)))))))))) 3 1302924259 209731093220 291 403 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1302924259 209731093220 403 NB (by decide +kernel) rfl (by decide)))))

private theorem near321 : Good 2 6708757009591 1086742632628752 273 NB :=
  (chkN_sound [] sk_nil 2 6708757009591 1086742632628752 273 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 6857290375117 1110714896583798 279 NB :=
  (chkN_sound [] sk_nil 2 6857290375117 1110714896583798 279 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 6956312618801 1126696405887162 283 NB :=
  (chkN_sound [] sk_nil 2 6956312618801 1126696405887162 283 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 7005823740643 1134687160538844 285 NB :=
  (chkN_sound [] sk_nil 2 7005823740643 1134687160538844 285 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 7154357106169 1158659424493890 291 NB :=
  (chkN_sound [] sk_nil 2 7154357106169 1158659424493890 291 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 7748490568273 1254548480314074 315 NB :=
  (chkN_sound [] sk_nil 2 7748490568273 1254548480314074 315 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 7847512811957 1270529989617438 319 NB :=
  (chkN_sound [] sk_nil 2 7847512811957 1270529989617438 319 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 8194090664851 1326465272179212 333 NB :=
  (chkN_sound [] sk_nil 2 8194090664851 1326465272179212 333 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 8590179639587 1390391309392668 349 NB :=
  (chkN_sound [] sk_nil 2 8590179639587 1390391309392668 349 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 8738713005113 1414363573347714 355 NB :=
  (chkN_sound [] sk_nil 2 8738713005113 1414363573347714 355 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 8936757492481 1446326591954442 363 NB :=
  (chkN_sound [] sk_nil 2 8936757492481 1446326591954442 363 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 9085290858007 1470298855909488 369 NB :=
  (chkN_sound [] sk_nil 2 9085290858007 1470298855909488 369 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 9233824223533 1494271119864534 375 NB :=
  (chkN_sound [] sk_nil 2 9233824223533 1494271119864534 375 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 9481379832743 1534224893122944 385 NB :=
  (chkN_sound [] sk_nil 2 9481379832743 1534224893122944 385 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 9827957685637 1590160175684718 399 NB :=
  (chkN_sound [] sk_nil 2 9827957685637 1590160175684718 399 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 9926979929321 1606141684988082 403 NB :=
  (chkN_sound [] sk_nil 2 9926979929321 1606141684988082 403 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 10125024416689 1638104703594810 411 NB :=
  (chkN_sound [] sk_nil 2 10125024416689 1638104703594810 411 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 10422091147741 1686049231504902 423 NB :=
  (chkN_sound [] sk_nil 2 10422091147741 1686049231504902 423 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 10818180122477 1749975268718358 439 NB :=
  (chkN_sound [] sk_nil 2 10818180122477 1749975268718358 439 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 10867691244319 1757966023370040 441 NB :=
  (chkN_sound [] sk_nil 2 10867691244319 1757966023370040 441 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 10966713488003 1773947532673404 445 NB :=
  (chkN_sound [] sk_nil 2 10966713488003 1773947532673404 445 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 11313291340897 1829882815235178 459 NB :=
  (chkN_sound [] sk_nil 2 11313291340897 1829882815235178 459 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 11461824706423 1853855079190224 465 NB :=
  (chkN_sound [] sk_nil 2 11461824706423 1853855079190224 465 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 11857913681159 1917781116403680 481 NB :=
  (chkN_sound [] sk_nil 2 11857913681159 1917781116403680 481 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 12055958168527 1949744135010408 489 NB :=
  (chkN_sound [] sk_nil 2 12055958168527 1949744135010408 489 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 12154980412211 1965725644313772 493 NB :=
  (chkN_sound [] sk_nil 2 12154980412211 1965725644313772 493 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 12353024899579 1997688662920500 501 NB :=
  (chkN_sound [] sk_nil 2 12353024899579 1997688662920500 501 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 12947158361683 2093577718740684 525 NB :=
  (chkN_sound [] sk_nil 2 12947158361683 2093577718740684 525 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 13095691727209 2117549982695730 531 NB :=
  (chkN_sound [] sk_nil 2 13095691727209 2117549982695730 531 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 13392758458261 2165494510605822 543 NB :=
  (chkN_sound [] sk_nil 2 13392758458261 2165494510605822 543 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 13541291823787 2189466774560868 549 NB :=
  (chkN_sound [] sk_nil 2 13541291823787 2189466774560868 549 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 14283958651417 2309328094336098 579 NB :=
  (chkN_sound [] sk_nil 2 14283958651417 2309328094336098 579 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 14581025382469 2357272622246190 591 NB :=
  (chkN_sound [] sk_nil 2 14581025382469 2357272622246190 591 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 14828580991679 2397226395504600 601 NB :=
  (chkN_sound [] sk_nil 2 14828580991679 2397226395504600 601 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 15175158844573 2453161678066374 615 NB :=
  (chkN_sound [] sk_nil 2 15175158844573 2453161678066374 615 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 15274181088257 2469143187369738 619 NB :=
  (chkN_sound [] sk_nil 2 15274181088257 2469143187369738 619 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 15323692210099 2477133942021420 621 NB :=
  (chkN_sound [] sk_nil 2 15323692210099 2477133942021420 621 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 15620758941151 2525078469931512 633 NB :=
  (chkN_sound [] sk_nil 2 15620758941151 2525078469931512 633 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 15868314550361 2565032243189922 643 NB :=
  (chkN_sound [] sk_nil 2 15868314550361 2565032243189922 643 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 16165381281413 2612976771100014 655 NB :=
  (chkN_sound [] sk_nil 2 16165381281413 2612976771100014 655 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 16660492499833 2692884317616834 675 NB :=
  (chkN_sound [] sk_nil 2 16660492499833 2692884317616834 675 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 16759514743517 2708865826920198 679 NB :=
  (chkN_sound [] sk_nil 2 16759514743517 2708865826920198 679 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 17106092596411 2764801109481972 693 NB :=
  (chkN_sound [] sk_nil 2 17106092596411 2764801109481972 693 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 17254625961937 2788773373437018 699 NB :=
  (chkN_sound [] sk_nil 2 17254625961937 2788773373437018 699 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 17403159327463 2812745637392064 705 NB :=
  (chkN_sound [] sk_nil 2 17403159327463 2812745637392064 705 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near366 : Good 3 24755560921 3995377325841 21 NB :=
  (good_split (chkN_sound [(2, 6708757009591, 1086742632628752, 273), (2, 6857290375117, 1110714896583798, 279), (2, 6956312618801, 1126696405887162, 283), (2, 7005823740643, 1134687160538844, 285), (2, 7154357106169, 1158659424493890, 291), (2, 7748490568273, 1254548480314074, 315), (2, 7847512811957, 1270529989617438, 319), (2, 8194090664851, 1326465272179212, 333), (2, 8590179639587, 1390391309392668, 349), (2, 8738713005113, 1414363573347714, 355)] (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 sk_nil)))))))))) 3 24755560921 3995377325841 21 355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8936757492481, 1446326591954442, 363), (2, 9085290858007, 1470298855909488, 369), (2, 9233824223533, 1494271119864534, 375), (2, 9481379832743, 1534224893122944, 385), (2, 9827957685637, 1590160175684718, 399), (2, 9926979929321, 1606141684988082, 403), (2, 10125024416689, 1638104703594810, 411), (2, 10422091147741, 1686049231504902, 423), (2, 10818180122477, 1749975268718358, 439), (2, 10867691244319, 1757966023370040, 441)] (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 sk_nil)))))))))) 3 24755560921 3995377325841 355 441 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10966713488003, 1773947532673404, 445), (2, 11313291340897, 1829882815235178, 459), (2, 11461824706423, 1853855079190224, 465), (2, 11857913681159, 1917781116403680, 481), (2, 12055958168527, 1949744135010408, 489), (2, 12154980412211, 1965725644313772, 493), (2, 12353024899579, 1997688662920500, 501), (2, 12947158361683, 2093577718740684, 525), (2, 13095691727209, 2117549982695730, 531), (2, 13392758458261, 2165494510605822, 543)] (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 sk_nil)))))))))) 3 24755560921 3995377325841 441 543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 13541291823787, 2189466774560868, 549), (2, 14283958651417, 2309328094336098, 579), (2, 14581025382469, 2357272622246190, 591), (2, 14828580991679, 2397226395504600, 601), (2, 15175158844573, 2453161678066374, 615), (2, 15274181088257, 2469143187369738, 619), (2, 15323692210099, 2477133942021420, 621), (2, 15620758941151, 2525078469931512, 633), (2, 15868314550361, 2565032243189922, 643), (2, 16165381281413, 2612976771100014, 655)] (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 sk_nil)))))))))) 3 24755560921 3995377325841 543 655 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 16660492499833, 2692884317616834, 675), (2, 16759514743517, 2708865826920198, 679), (2, 17106092596411, 2764801109481972, 693), (2, 17254625961937, 2788773373437018, 699), (2, 17403159327463, 2812745637392064, 705)] (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 sk_nil))))) 3 24755560921 3995377325841 655 723 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24755560921 3995377325841 723 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near367 : Good 2 105674014901 17114057206752 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 105674014901 17114057206752 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 105674014901 17114057206752 1789 3413 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 105674014901 17114057206752 3413 4161 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 105674014901 17114057206752 4161 4899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 105674014901 17114057206752 4899 5647 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 105674014901 17114057206752 5647 6375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 105674014901 17114057206752 6375 NB (by decide +kernel) rfl (by decide))))))))

private theorem near368 : Good 2 7950786703223 1286826095560632 73 NB :=
  (chkN_sound [] sk_nil 2 7950786703223 1286826095560632 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near369 : Good 2 115137359519 18624121077936 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 115137359519 18624121077936 75 1159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 115137359519 18624121077936 1159 NB (by decide +kernel) rfl (by decide)))

private theorem near370 : Good 2 8405027244887 1359812516001192 75 NB :=
  (chkN_sound [] sk_nil 2 8405027244887 1359812516001192 75 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 124600704137 20134184949120 81 NB :=
  (chkN_sound [] sk_nil 2 124600704137 20134184949120 81 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 10865496845567 1754945895627672 85 NB :=
  (chkN_sound [] sk_nil 2 10865496845567 1754945895627672 85 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 159299634403 25671085810128 103 NB :=
  (chkN_sound [] sk_nil 2 159299634403 25671085810128 103 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 16089263074703 2593031344134792 103 NB :=
  (chkN_sound [] sk_nil 2 16089263074703 2593031344134792 103 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 16732770508727 2696219041999032 105 NB :=
  (chkN_sound [] sk_nil 2 16732770508727 2696219041999032 105 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 171917427227 27684504305040 111 NB :=
  (chkN_sound [] sk_nil 2 171917427227 27684504305040 111 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 27066742831583 4352255754064152 133 NB :=
  (chkN_sound [] sk_nil 2 27066742831583 4352255754064152 133 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 235006391347 37751596779600 151 NB :=
  (chkN_sound [] sk_nil 2 235006391347 37751596779600 151 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 238160839553 38254951403328 153 NB :=
  (chkN_sound [] sk_nil 2 238160839553 38254951403328 153 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 247624184171 39765015274512 159 NB :=
  (chkN_sound [] sk_nil 2 247624184171 39765015274512 159 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 257087528789 41275079145696 165 NB :=
  (chkN_sound [] sk_nil 2 257087528789 41275079145696 165 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 43987203008567 7061310338968248 169 NB :=
  (chkN_sound [] sk_nil 2 43987203008567 7061310338968248 169 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 272859769819 43791852264336 175 NB :=
  (chkN_sound [] sk_nil 2 272859769819 43791852264336 175 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 47204740178687 7576242119041992 175 NB :=
  (chkN_sound [] sk_nil 2 47204740178687 7576242119041992 175 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 51671438838383 8291005684735752 183 NB :=
  (chkN_sound [] sk_nil 2 51671438838383 8291005684735752 183 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 301249803673 48322043877888 193 NB :=
  (chkN_sound [] sk_nil 2 301249803673 48322043877888 193 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near387 : Good 3 1577224103 251677311864 25 NB :=
  (good_split (chkN_sound [(2, 105674014901, 17114057206752, 69), (2, 7950786703223, 1286826095560632, 73), (2, 115137359519, 18624121077936, 75), (2, 8405027244887, 1359812516001192, 75), (2, 124600704137, 20134184949120, 81), (2, 10865496845567, 1754945895627672, 85), (2, 159299634403, 25671085810128, 103), (2, 16089263074703, 2593031344134792, 103), (2, 16732770508727, 2696219041999032, 105), (2, 171917427227, 27684504305040, 111)] (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 sk_nil)))))))))) 3 1577224103 251677311864 25 111 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 27066742831583, 4352255754064152, 133), (2, 235006391347, 37751596779600, 151), (2, 238160839553, 38254951403328, 153), (2, 247624184171, 39765015274512, 159), (2, 257087528789, 41275079145696, 165), (2, 43987203008567, 7061310338968248, 169), (2, 272859769819, 43791852264336, 175), (2, 47204740178687, 7576242119041992, 175), (2, 51671438838383, 8291005684735752, 183), (2, 301249803673, 48322043877888, 193)] (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 sk_nil)))))))))) 3 1577224103 251677311864 111 193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1577224103 251677311864 193 NB (by decide +kernel) rfl (by decide))))

private theorem near388 : Good 2 105962646911849 17073788836853760 129 NB :=
  (chkN_sound [] sk_nil 2 105962646911849 17073788836853760 129 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 109300053113797 17607344738005440 133 NB :=
  (chkN_sound [] sk_nil 2 109300053113797 17607344738005440 133 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 124318381022563 20008346293188000 151 NB :=
  (chkN_sound [] sk_nil 2 124318381022563 20008346293188000 151 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 125987084123537 20275124243763840 153 NB :=
  (chkN_sound [] sk_nil 2 125987084123537 20275124243763840 153 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 130993193426459 21075458095491360 159 NB :=
  (chkN_sound [] sk_nil 2 130993193426459 21075458095491360 159 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 135999302729381 21875791947218880 165 NB :=
  (chkN_sound [] sk_nil 2 135999302729381 21875791947218880 165 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 144342818234251 23209681700098080 175 NB :=
  (chkN_sound [] sk_nil 2 144342818234251 23209681700098080 175 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 161029849243991 25877461205856480 195 NB :=
  (chkN_sound [] sk_nil 2 161029849243991 25877461205856480 195 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 166035958546913 26677795057584000 201 NB :=
  (chkN_sound [] sk_nil 2 166035958546913 26677795057584000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 3 834351550487 133388975287920 25 NB :=
  (good_split (chkN_sound [(2, 105962646911849, 17073788836853760, 129), (2, 109300053113797, 17607344738005440, 133), (2, 124318381022563, 20008346293188000, 151), (2, 125987084123537, 20275124243763840, 153), (2, 130993193426459, 21075458095491360, 159), (2, 135999302729381, 21875791947218880, 165), (2, 144342818234251, 23209681700098080, 175), (2, 161029849243991, 25877461205856480, 195), (2, 166035958546913, 26677795057584000, 201)] (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 sk_nil))))))))) 3 834351550487 133388975287920 25 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 834351550487 133388975287920 201 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near398 : Good 2 85512976367 13842252152520 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 85512976367 13842252152520 45 1477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 85512976367 13842252152520 1477 2203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 85512976367 13842252152520 2203 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 2 3677057983781 595531439198190 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 3677057983781 595531439198190 45 1765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3677057983781 595531439198190 1765 NB (by decide +kernel) rfl (by decide)))

private theorem near400 : Good 2 93467671843 15100638711840 49 NB :=
  (chkN_sound [] sk_nil 2 93467671843 15100638711840 49 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 4392980576621 710044616096310 49 NB :=
  (chkN_sound [] sk_nil 2 4392980576621 710044616096310 49 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 121309106009 19504991669460 63 NB :=
  (chkN_sound [] sk_nil 2 121309106009 19504991669460 63 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 133241149223 21392571508440 69 NB :=
  (chkN_sound [] sk_nil 2 133241149223 21392571508440 69 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 10024904973629 1608532619450790 73 NB :=
  (chkN_sound [] sk_nil 2 10024904973629 1608532619450790 73 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 145173192437 23280151347420 75 NB :=
  (chkN_sound [] sk_nil 2 145173192437 23280151347420 75 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 10597643047901 1699765645001490 75 NB :=
  (chkN_sound [] sk_nil 2 10597643047901 1699765645001490 75 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 157105235651 25167731186400 81 NB :=
  (chkN_sound [] sk_nil 2 157105235651 25167731186400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 3 1988673869 314596639830 31 NB :=
  (good_split (chkN_sound [(2, 85512976367, 13842252152520, 45), (2, 3677057983781, 595531439198190, 45), (2, 93467671843, 15100638711840, 49), (2, 4392980576621, 710044616096310, 49), (2, 121309106009, 19504991669460, 63), (2, 133241149223, 21392571508440, 69), (2, 10024904973629, 1608532619450790, 73), (2, 145173192437, 23280151347420, 75), (2, 10597643047901, 1699765645001490, 75), (2, 157105235651, 25167731186400, 81)] (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 sk_nil)))))))))) 3 1988673869 314596639830 31 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1988673869 314596639830 81 NB (by decide +kernel) rfl (by decide)))

private theorem near409 : Good 2 122090654839517 19601887434527640 75 NB :=
  (chkN_sound [] sk_nil 2 122090654839517 19601887434527640 75 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 132125503182491 21191229658948800 81 NB :=
  (chkN_sound [] sk_nil 2 132125503182491 21191229658948800 81 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 168919947106729 27018817815159720 103 NB :=
  (chkN_sound [] sk_nil 2 168919947106729 27018817815159720 103 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 182299744897361 29137940781054600 111 NB :=
  (chkN_sound [] sk_nil 2 182299744897361 29137940781054600 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 3 1672474723829 264890370736860 31 NB :=
  (good_split (chkN_sound [(2, 122090654839517, 19601887434527640, 75), (2, 132125503182491, 21191229658948800, 81), (2, 168919947106729, 27018817815159720, 103), (2, 182299744897361, 29137940781054600, 111)] (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil)))) 3 1672474723829 264890370736860 31 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1672474723829 264890370736860 127 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 2 3573509792671 578186677788896 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 3573509792671 578186677788896 43 1183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3573509792671 578186677788896 1183 NB (by decide +kernel) rfl (by decide)))

private theorem near415 : Good 2 91410423013 14765068962688 45 NB :=
  (chkN_sound [] sk_nil 2 91410423013 14765068962688 45 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 3930648189559 635233535144736 45 NB :=
  (chkN_sound [] sk_nil 2 3930648189559 635233535144736 45 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 99913718177 16107347959296 49 NB :=
  (chkN_sound [] sk_nil 2 99913718177 16107347959296 49 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 7399992616471 1188252481747232 61 NB :=
  (chkN_sound [] sk_nil 2 7399992616471 1188252481747232 61 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 142430193997 22818742942336 69 NB :=
  (chkN_sound [] sk_nil 2 142430193997 22818742942336 69 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 639369140852533 102456155811088640 69 NB :=
  (chkN_sound [] sk_nil 2 639369140852533 102456155811088640 69 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 150933489161 24161021938944 73 NB :=
  (chkN_sound [] sk_nil 2 150933489161 24161021938944 73 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 10716277730431 1715768127414176 73 NB :=
  (chkN_sound [] sk_nil 2 10716277730431 1715768127414176 73 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 155185136743 24832161437248 75 NB :=
  (chkN_sound [] sk_nil 2 155185136743 24832161437248 75 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 11328514982239 1813083354668256 75 NB :=
  (chkN_sound [] sk_nil 2 11328514982239 1813083354668256 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near425 : Good 3 2125823791 335569749152 33 NB :=
  (good_split (chkN_sound [(2, 3573509792671, 578186677788896, 43), (2, 91410423013, 14765068962688, 45), (2, 3930648189559, 635233535144736, 45), (2, 99913718177, 16107347959296, 49), (2, 7399992616471, 1188252481747232, 61), (2, 142430193997, 22818742942336, 69), (2, 639369140852533, 102456155811088640, 69), (2, 150933489161, 24161021938944, 73), (2, 10716277730431, 1715768127414176, 73), (2, 155185136743, 24832161437248, 75), (2, 11328514982239, 1813083354668256, 75)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 sk_nil))))))))))) 3 2125823791 335569749152 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2125823791 335569749152 75 NB (by decide +kernel) rfl (by decide)))

private theorem near426 : Good 2 2833723113403 458178546248412 45 NB :=
  (chkN_sound [] sk_nil 2 2833723113403 458178546248412 45 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 3888131713739 624788926702380 61 NB :=
  (chkN_sound [] sk_nil 2 3888131713739 624788926702380 61 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 229399771110601 36872959824218793 61 NB :=
  (chkN_sound [] sk_nil 2 229399771110601 36872959824218793 61 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 4415336013907 708094116929364 69 NB :=
  (chkN_sound [] sk_nil 2 4415336013907 708094116929364 69 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 332204609643361 53242429703821149 73 NB :=
  (chkN_sound [] sk_nil 2 332204609643361 53242429703821149 73 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 4810739239033 770573009599602 75 NB :=
  (chkN_sound [] sk_nil 2 4810739239033 770573009599602 75 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 5206142464159 833051902269840 81 NB :=
  (chkN_sound [] sk_nil 2 5206142464159 833051902269840 81 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 453988802982169 72610886431594929 85 NB :=
  (chkN_sound [] sk_nil 2 453988802982169 72610886431594929 85 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 521998157703841 83419734863546103 91 NB :=
  (chkN_sound [] sk_nil 2 521998157703841 83419734863546103 91 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 620058157535089 98997805435992111 99 NB :=
  (chkN_sound [] sk_nil 2 620058157535089 98997805435992111 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near436 : Good 3 65900537521 10413148778373 33 NB :=
  (good_split (chkN_sound [(2, 2833723113403, 458178546248412, 45), (2, 3888131713739, 624788926702380, 61), (2, 229399771110601, 36872959824218793, 61), (2, 4415336013907, 708094116929364, 69), (2, 332204609643361, 53242429703821149, 73), (2, 4810739239033, 770573009599602, 75), (2, 5206142464159, 833051902269840, 81), (2, 453988802982169, 72610886431594929, 85), (2, 521998157703841, 83419734863546103, 91), (2, 620058157535089, 98997805435992111, 99)] (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 sk_nil)))))))))) 3 65900537521 10413148778373 33 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 65900537521 10413148778373 99 NB (by decide +kernel) rfl (by decide)))

private theorem near437 : Good 2 119251857179 19127475701664 49 NB :=
  (chkN_sound [] sk_nil 2 119251857179 19127475701664 49 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 149699139863 23909344627080 61 NB :=
  (chkN_sound [] sk_nil 2 149699139863 23909344627080 61 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 8832249251917 1411049822074838 61 NB :=
  (chkN_sound [] sk_nil 2 8832249251917 1411049822074838 61 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 154773686977 24706322781316 63 NB :=
  (chkN_sound [] sk_nil 2 154773686977 24706322781316 63 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 575912889241417 91956933392058152 63 NB :=
  (chkN_sound [] sk_nil 2 575912889241417 91956933392058152 63 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 169997328319 27097257244024 69 NB :=
  (chkN_sound [] sk_nil 2 169997328319 27097257244024 69 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 763118006823991 121666685025667760 69 NB :=
  (chkN_sound [] sk_nil 2 763118006823991 121666685025667760 69 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 180146422547 28691213552496 73 NB :=
  (chkN_sound [] sk_nil 2 180146422547 28691213552496 73 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 12790396000837 2037474651304334 73 NB :=
  (chkN_sound [] sk_nil 2 12790396000837 2037474651304334 73 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 908118116059427 144661098731684832 73 NB :=
  (chkN_sound [] sk_nil 2 908118116059427 144661098731684832 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near447 : Good 3 2537273557 398489077118 39 NB :=
  (good_split (chkN_sound [(2, 119251857179, 19127475701664, 49), (2, 149699139863, 23909344627080, 61), (2, 8832249251917, 1411049822074838, 61), (2, 154773686977, 24706322781316, 63), (2, 575912889241417, 91956933392058152, 63), (2, 169997328319, 27097257244024, 69), (2, 763118006823991, 121666685025667760, 69), (2, 180146422547, 28691213552496, 73), (2, 12790396000837, 2037474651304334, 73), (2, 908118116059427, 144661098731684832, 73)] (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 sk_nil)))))))))) 3 2537273557 398489077118 39 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2537273557 398489077118 73 NB (by decide +kernel) rfl (by decide)))

private theorem near448 : Good 3 3473527499533 545930035651660 39 NB :=
  (chkN_sound [] sk_nil 3 3473527499533 545930035651660 39 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 7031745075901 1120236688215986 63 NB :=
  (chkN_sound [] sk_nil 2 7031745075901 1120236688215986 63 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 7723392132547 1228646690301404 69 NB :=
  (chkN_sound [] sk_nil 2 7723392132547 1228646690301404 69 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 8184490170311 1300920025025016 73 NB :=
  (chkN_sound [] sk_nil 2 8184490170311 1300920025025016 73 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 581098802092081 92383390110457039 73 NB :=
  (chkN_sound [] sk_nil 2 581098802092081 92383390110457039 73 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 8415039189193 1337056692386822 75 NB :=
  (chkN_sound [] sk_nil 2 8415039189193 1337056692386822 75 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 614297860811089 97623206877918909 75 NB :=
  (chkN_sound [] sk_nil 2 614297860811089 97623206877918909 75 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 9106686245839 1445466694472240 81 NB :=
  (chkN_sound [] sk_nil 2 9106686245839 1445466694472240 81 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 10259431340249 1626150031281270 91 NB :=
  (chkN_sound [] sk_nil 2 10259431340249 1626150031281270 91 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 913089389282161 144745421117713933 91 NB :=
  (chkN_sound [] sk_nil 2 913089389282161 144745421117713933 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near458 : Good 3 115274509441 18068333680903 43 NB :=
  (good_split (chkN_sound [(2, 7031745075901, 1120236688215986, 63), (2, 7723392132547, 1228646690301404, 69), (2, 8184490170311, 1300920025025016, 73), (2, 581098802092081, 92383390110457039, 73), (2, 8415039189193, 1337056692386822, 75), (2, 614297860811089, 97623206877918909, 75), (2, 9106686245839, 1445466694472240, 81), (2, 10259431340249, 1626150031281270, 91), (2, 913089389282161, 144745421117713933, 91)] (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 sk_nil))))))))) 3 115274509441 18068333680903 43 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 115274509441 18068333680903 91 NB (by decide +kernel) rfl (by decide)))

private theorem near459 : Good 2 197564462641 31375771545712 69 NB :=
  (chkN_sound [] sk_nil 2 197564462641 31375771545712 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near460 : Good 3 2948723323 461408405084 45 NB :=
  (good_split (chkN_sound [(2, 197564462641, 31375771545712, 69)] (sk_cons near459 sk_nil) 3 2948723323 461408405084 45 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2948723323 461408405084 71 NB (by decide +kernel) rfl (by decide)))

private theorem near461 : Good 3 126795102889 19851047973273 45 NB :=
  (chkN_sound [] sk_nil 3 126795102889 19851047973273 45 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 3 3223023167 503354623728 49 NB :=
  (chkN_sound [] sk_nil 3 3223023167 503354623728 49 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 3 4045922699 629193279660 61 NB :=
  (chkN_sound [] sk_nil 3 4045922699 629193279660 61 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 3 14083856915219 2190850999776120 61 NB :=
  (chkN_sound [] sk_nil 3 14083856915219 2190850999776120 61 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 3 4183072621 650166388982 63 NB :=
  (chkN_sound [] sk_nil 3 4183072621 650166388982 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near466 : Good 4 68574961 10486554661 17 NB :=
  (good_split (chkN_sound [(3, 1165774337, 188757983898, 19), (3, 1302924259, 209731093220, 21), (3, 24755560921, 3995377325841, 21), (3, 1577224103, 251677311864, 25), (3, 834351550487, 133388975287920, 25), (3, 1988673869, 314596639830, 31), (3, 1672474723829, 264890370736860, 31), (3, 2125823791, 335569749152, 33), (3, 65900537521, 10413148778373, 33), (3, 2537273557, 398489077118, 39), (3, 3473527499533, 545930035651660, 39)] (sk_cons near289 (sk_cons near320 (sk_cons near366 (sk_cons near387 (sk_cons near397 (sk_cons near408 (sk_cons near413 (sk_cons near425 (sk_cons near436 (sk_cons near447 (sk_cons near448 sk_nil))))))))))) 4 68574961 10486554661 17 39 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 115274509441, 18068333680903, 43), (3, 2948723323, 461408405084, 45), (3, 126795102889, 19851047973273, 45), (3, 3223023167, 503354623728, 49), (3, 4045922699, 629193279660, 61), (3, 14083856915219, 2190850999776120, 61), (3, 4183072621, 650166388982, 63)] (sk_cons near458 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 sk_nil))))))) 4 68574961 10486554661 39 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 68574961 10486554661 65 NB (by decide +kernel) rfl (by decide))))

private theorem near467 : Good 2 39414761759009 6380036937370800 181 NB :=
  (chkN_sound [] sk_nil 2 39414761759009 6380036937370800 181 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 42057092156261 6805372733195520 193 NB :=
  (chkN_sound [] sk_nil 2 42057092156261 6805372733195520 193 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 42497480555803 6876262032499640 195 NB :=
  (chkN_sound [] sk_nil 2 42497480555803 6876262032499640 195 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 43378257354887 7018040631107880 199 NB :=
  (chkN_sound [] sk_nil 2 43378257354887 7018040631107880 199 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 43818645754429 7088929930412000 201 NB :=
  (chkN_sound [] sk_nil 2 43818645754429 7088929930412000 201 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 46460976151681 7514265726236720 213 NB :=
  (chkN_sound [] sk_nil 2 46460976151681 7514265726236720 213 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 50424471747559 8152269419973800 231 NB :=
  (chkN_sound [] sk_nil 2 50424471747559 8152269419973800 231 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 52626413745269 8506715916494400 241 NB :=
  (chkN_sound [] sk_nil 2 52626413745269 8506715916494400 241 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 53066802144811 8577605215798520 243 NB :=
  (chkN_sound [] sk_nil 2 53066802144811 8577605215798520 243 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 56589909341147 9144719610231480 259 NB :=
  (chkN_sound [] sk_nil 2 56589909341147 9144719610231480 259 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 63636123733819 10278948399097400 291 NB :=
  (chkN_sound [] sk_nil 2 63636123733819 10278948399097400 291 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 68920784528323 11129619990746840 315 NB :=
  (chkN_sound [] sk_nil 2 68920784528323 11129619990746840 315 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 69801561327407 11271398589355080 319 NB :=
  (chkN_sound [] sk_nil 2 69801561327407 11271398589355080 319 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 72884280124201 11767623684483920 333 NB :=
  (chkN_sound [] sk_nil 2 72884280124201 11767623684483920 333 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 76407387320537 12334738078916880 349 NB :=
  (chkN_sound [] sk_nil 2 76407387320537 12334738078916880 349 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 77728552519163 12547405976829240 355 NB :=
  (chkN_sound [] sk_nil 2 77728552519163 12547405976829240 355 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 79490106117331 12830963174045720 363 NB :=
  (chkN_sound [] sk_nil 2 79490106117331 12830963174045720 363 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 80811271315957 13043631071958080 369 NB :=
  (chkN_sound [] sk_nil 2 80811271315957 13043631071958080 369 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 82132436514583 13256298969870440 375 NB :=
  (chkN_sound [] sk_nil 2 82132436514583 13256298969870440 375 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near486 : Good 3 220194199771 35444649652060 21 NB :=
  (good_split (chkN_sound [(2, 39414761759009, 6380036937370800, 181), (2, 42057092156261, 6805372733195520, 193), (2, 42497480555803, 6876262032499640, 195), (2, 43378257354887, 7018040631107880, 199), (2, 43818645754429, 7088929930412000, 201), (2, 46460976151681, 7514265726236720, 213), (2, 50424471747559, 8152269419973800, 231), (2, 52626413745269, 8506715916494400, 241), (2, 53066802144811, 8577605215798520, 243), (2, 56589909341147, 9144719610231480, 259)] (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 sk_nil)))))))))) 3 220194199771 35444649652060 21 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 63636123733819, 10278948399097400, 291), (2, 68920784528323, 11129619990746840, 315), (2, 69801561327407, 11271398589355080, 319), (2, 72884280124201, 11767623684483920, 333), (2, 76407387320537, 12334738078916880, 349), (2, 77728552519163, 12547405976829240, 355), (2, 79490106117331, 12830963174045720, 363), (2, 80811271315957, 13043631071958080, 369), (2, 82132436514583, 13256298969870440, 375)] (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 sk_nil))))))))) 3 220194199771 35444649652060 259 381 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 220194199771 35444649652060 381 NB (by decide +kernel) rfl (by decide))))

private theorem near487 : Good 2 19458213758711 3147484889102928 75 NB :=
  (chkN_sound [] sk_nil 2 19458213758711 3147484889102928 75 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 21057518999153 3402686366597760 81 NB :=
  (chkN_sound [] sk_nil 2 21057518999153 3402686366597760 81 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 29054045201363 4678693754071920 111 NB :=
  (chkN_sound [] sk_nil 2 29054045201363 4678693754071920 111 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 33851960922689 5444298186556416 129 NB :=
  (chkN_sound [] sk_nil 2 33851960922689 5444298186556416 129 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 34918164416317 5614432504886304 133 NB :=
  (chkN_sound [] sk_nil 2 34918164416317 5614432504886304 133 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 39716080137643 6380036937370800 151 NB :=
  (chkN_sound [] sk_nil 2 39716080137643 6380036937370800 151 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 40249181884457 6465104096535744 153 NB :=
  (chkN_sound [] sk_nil 2 40249181884457 6465104096535744 153 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 41848487124899 6720305574030576 159 NB :=
  (chkN_sound [] sk_nil 2 41848487124899 6720305574030576 159 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 43447792365341 6975507051525408 165 NB :=
  (chkN_sound [] sk_nil 2 43447792365341 6975507051525408 165 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 46113301099411 7400842847350128 175 NB :=
  (chkN_sound [] sk_nil 2 46113301099411 7400842847350128 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near497 : Good 3 266550873407 42533579582472 25 NB :=
  (good_split (chkN_sound [(2, 19458213758711, 3147484889102928, 75), (2, 21057518999153, 3402686366597760, 81), (2, 29054045201363, 4678693754071920, 111), (2, 33851960922689, 5444298186556416, 129), (2, 34918164416317, 5614432504886304, 133), (2, 39716080137643, 6380036937370800, 151), (2, 40249181884457, 6465104096535744, 153), (2, 41848487124899, 6720305574030576, 159), (2, 43447792365341, 6975507051525408, 165), (2, 46113301099411, 7400842847350128, 175)] (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 sk_nil)))))))))) 3 266550873407 42533579582472 25 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266550873407 42533579582472 175 NB (by decide +kernel) rfl (by decide)))

private theorem near498 : Good 2 14451693006023 2339346877035960 45 NB :=
  (chkN_sound [] sk_nil 2 14451693006023 2339346877035960 45 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 15796036541467 2552014774948320 49 NB :=
  (chkN_sound [] sk_nil 2 15796036541467 2552014774948320 49 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 26550784825019 4253357958247200 81 NB :=
  (chkN_sound [] sk_nil 2 26550784825019 4253357958247200 81 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 36633361340849 5848367192589900 111 NB :=
  (chkN_sound [] sk_nil 2 36633361340849 5848367192589900 111 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 37977704876293 6061035090502260 115 NB :=
  (chkN_sound [] sk_nil 2 37977704876293 6061035090502260 115 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 3 336085883861 53166974478090 31 NB :=
  (chkN_sound [(2, 14451693006023, 2339346877035960, 45), (2, 15796036541467, 2552014774948320, 49), (2, 26550784825019, 4253357958247200, 81), (2, 36633361340849, 5848367192589900, 111), (2, 37977704876293, 6061035090502260, 115)] (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 sk_nil))))) 3 336085883861 53166974478090 31 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 15448361489197 2495303335505024 45 NB :=
  (chkN_sound [] sk_nil 2 15448361489197 2495303335505024 45 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 25507759668209 4083223639917312 73 NB :=
  (chkN_sound [] sk_nil 2 25507759668209 4083223639917312 73 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 26226288109567 4196646518803904 75 NB :=
  (chkN_sound [] sk_nil 2 26226288109567 4196646518803904 75 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 28381873433641 4536915155463680 81 NB :=
  (chkN_sound [] sk_nil 2 28381873433641 4536915155463680 81 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 36285686288579 5784566823216192 103 NB :=
  (chkN_sound [] sk_nil 2 36285686288579 5784566823216192 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near509 : Good 3 359264220679 56711439443296 33 NB :=
  (good_split (chkN_sound [(2, 15448361489197, 2495303335505024, 45), (2, 25507759668209, 4083223639917312, 73), (2, 26226288109567, 4196646518803904, 75), (2, 28381873433641, 4536915155463680, 81), (2, 36285686288579, 5784566823216192, 103)] (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 sk_nil))))) 3 359264220679 56711439443296 33 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359264220679 56711439443296 113 NB (by decide +kernel) rfl (by decide)))

private theorem near510 : Good 3 428799231133 67344834338914 39 NB :=
  (chkN_sound [] sk_nil 3 428799231133 67344834338914 39 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 3 19481392095529 3053556567524969 43 NB :=
  (chkN_sound [] sk_nil 3 19481392095529 3053556567524969 43 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 3 498334241587 77978229234532 45 NB :=
  (chkN_sound [] sk_nil 3 498334241587 77978229234532 45 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 3 544690915223 85067159164944 49 NB :=
  (chkN_sound [] sk_nil 3 544690915223 85067159164944 49 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 3 25600473015481 3999928713234971 49 NB :=
  (chkN_sound [] sk_nil 3 25600473015481 3999928713234971 49 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 3 40341895231729 6275475220897223 61 NB :=
  (chkN_sound [] sk_nil 3 40341895231729 6275475220897223 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 4 11589168409 1772232482603 17 NB :=
  (good_split (chkN_sound [(3, 220194199771, 35444649652060, 21), (3, 266550873407, 42533579582472, 25), (3, 336085883861, 53166974478090, 31), (3, 359264220679, 56711439443296, 33), (3, 428799231133, 67344834338914, 39), (3, 19481392095529, 3053556567524969, 43), (3, 498334241587, 77978229234532, 45), (3, 544690915223, 85067159164944, 49), (3, 25600473015481, 3999928713234971, 49), (3, 40341895231729, 6275475220897223, 61)] (sk_cons near486 (sk_cons near497 (sk_cons near503 (sk_cons near509 (sk_cons near510 (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 sk_nil)))))))))) 4 11589168409 1772232482603 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 11589168409 1772232482603 61 NB (by decide +kernel) rfl (by decide)))

private theorem near517 : Good 4 1958569461121 299507294304801 17 NB :=
  (chkN_sound [] sk_nil 4 1958569461121 299507294304801 17 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 120023198484553 19307666026680768 153 NB :=
  (chkN_sound [] sk_nil 2 120023198484553 19307666026680768 153 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 124792332199171 20069810738260272 159 NB :=
  (chkN_sound [] sk_nil 2 124792332199171 20069810738260272 159 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 129561465913789 20831955449839776 165 NB :=
  (chkN_sound [] sk_nil 2 129561465913789 20831955449839776 165 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 158176268201497 25404823719316800 201 NB :=
  (chkN_sound [] sk_nil 2 158176268201497 25404823719316800 201 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 167714535630733 26929113142475808 213 NB :=
  (chkN_sound [] sk_nil 2 167714535630733 26929113142475808 213 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 3 794855619103 127024118596584 25 NB :=
  (chkN_sound [(2, 120023198484553, 19307666026680768, 153), (2, 124792332199171, 20069810738260272, 159), (2, 129561465913789, 20831955449839776, 165), (2, 158176268201497, 25404823719316800, 201), (2, 167714535630733, 26929113142475808, 213)] (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 sk_nil))))) 3 794855619103 127024118596584 25 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 148015198513 23938945392384 43 NB :=
  (chkN_sound [] sk_nil 2 148015198513 23938945392384 43 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 1774343947099633 284216845050217728 69 NB :=
  (chkN_sound [] sk_nil 2 1774343947099633 284216845050217728 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near526 : Good 3 88051873 13893758208 33 NB :=
  (good_split (chkN_sound [(2, 148015198513, 23938945392384, 43), (2, 1774343947099633, 284216845050217728, 69)] (sk_cons near524 (sk_cons near525 sk_nil)) 3 88051873 13893758208 33 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 88051873 13893758208 71 NB (by decide +kernel) rfl (by decide)))

private theorem near527 : Good 3 105094171 16498837872 39 NB :=
  (chkN_sound [] sk_nil 3 105094171 16498837872 39 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 3 143873920099 22603407884640 39 NB :=
  (chkN_sound [] sk_nil 3 143873920099 22603407884640 39 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 3 4774683823 748092043512 43 NB :=
  (chkN_sound [] sk_nil 3 4774683823 748092043512 43 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 3 8026243506463 1257560960701320 43 NB :=
  (chkN_sound [] sk_nil 3 8026243506463 1257560960701320 43 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 3 6274406047 979944133608 49 NB :=
  (chkN_sound [] sk_nil 3 6274406047 979944133608 49 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 3 13860162957823 2164717431777384 49 NB :=
  (chkN_sound [] sk_nil 3 13860162957823 2164717431777384 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near533 : Good 4 2840383 434179944 17 NB :=
  (good_split (chkN_sound [(3, 794855619103, 127024118596584, 25), (3, 88051873, 13893758208, 33), (3, 105094171, 16498837872, 39), (3, 143873920099, 22603407884640, 39), (3, 4774683823, 748092043512, 43), (3, 8026243506463, 1257560960701320, 43), (3, 6274406047, 979944133608, 49), (3, 13860162957823, 2164717431777384, 49)] (sk_cons near523 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 sk_nil)))))))) 4 2840383 434179944 17 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2840383 434179944 57 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near534 : Good 2 739718104307 119804510428416 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 739718104307 119804510428416 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 739718104307 119804510428416 1789 3509 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 739718104307 119804510428416 3509 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near535 : Good 2 805961516633 130375496642688 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 805961516633 130375496642688 75 1303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 805961516633 130375496642688 1303 NB (by decide +kernel) rfl (by decide)))

private theorem near536 : Good 2 872204928959 140946482856960 81 NB :=
  (chkN_sound [] sk_nil 2 872204928959 140946482856960 81 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 1203421990589 193801413928320 111 NB :=
  (chkN_sound [] sk_nil 2 1203421990589 193801413928320 111 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 1402152227567 225514372571136 129 NB :=
  (chkN_sound [] sk_nil 2 1402152227567 225514372571136 129 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 189467199821081 30467344100567616 133 NB :=
  (chkN_sound [] sk_nil 2 189467199821081 30467344100567616 133 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 1667125876871 267798317428224 153 NB :=
  (chkN_sound [] sk_nil 2 1667125876871 267798317428224 153 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 1733369289197 278369303642496 159 NB :=
  (chkN_sound [] sk_nil 2 1733369289197 278369303642496 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near542 : Good 3 11040568721 1761831035712 25 NB :=
  (good_split (chkN_sound [(2, 739718104307, 119804510428416, 69), (2, 805961516633, 130375496642688, 75), (2, 872204928959, 140946482856960, 81), (2, 1203421990589, 193801413928320, 111), (2, 1402152227567, 225514372571136, 129), (2, 189467199821081, 30467344100567616, 133), (2, 1667125876871, 267798317428224, 153), (2, 1733369289197, 278369303642496, 159)] (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 (sk_cons near541 sk_nil)))))))) 3 11040568721 1761831035712 25 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11040568721 1761831035712 165 NB (by decide +kernel) rfl (by decide)))

private theorem near543 : Good 2 932688044561 149755638035520 69 NB :=
  (chkN_sound [] sk_nil 2 932688044561 149755638035520 69 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 70174334815403 11260302606994320 73 NB :=
  (chkN_sound [] sk_nil 2 70174334815403 11260302606994320 73 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 1016212347059 162969370803360 75 NB :=
  (chkN_sound [] sk_nil 2 1016212347059 162969370803360 75 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 95899819984787 15356559765024720 85 NB :=
  (chkN_sound [] sk_nil 2 95899819984787 15356559765024720 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near547 : Good 3 13920717083 2202288794640 31 NB :=
  (good_split (chkN_sound [(2, 932688044561, 149755638035520, 69), (2, 70174334815403, 11260302606994320, 73), (2, 1016212347059, 162969370803360, 75), (2, 95899819984787, 15356559765024720, 85)] (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 sk_nil)))) 3 13920717083 2202288794640 31 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13920717083 2202288794640 89 NB (by decide +kernel) rfl (by decide)))

private theorem near548 : Good 2 32871613280233 5301936863469312 49 NB :=
  (chkN_sound [] sk_nil 2 32871613280233 5301936863469312 49 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 51799948315297 8318191596608256 61 NB :=
  (chkN_sound [] sk_nil 2 51799948315297 8318191596608256 61 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 997011357979 159739347237888 69 NB :=
  (chkN_sound [] sk_nil 2 997011357979 159739347237888 69 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 75013944113017 12010989447460608 73 NB :=
  (chkN_sound [] sk_nil 2 75013944113017 12010989447460608 73 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 1086295957201 173833995523584 75 NB :=
  (chkN_sound [] sk_nil 2 1086295957201 173833995523584 75 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 79299604875673 12692230781269248 75 NB :=
  (chkN_sound [] sk_nil 2 79299604875673 12692230781269248 75 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 1175580556423 187928643809280 81 NB :=
  (chkN_sound [] sk_nil 2 1175580556423 187928643809280 81 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 102513600673393 16380330416026368 85 NB :=
  (chkN_sound [] sk_nil 2 102513600673393 16380330416026368 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near556 : Good 3 14880766537 2349108047616 33 NB :=
  (good_split (chkN_sound [(2, 32871613280233, 5301936863469312, 49), (2, 51799948315297, 8318191596608256, 61), (2, 997011357979, 159739347237888, 69), (2, 75013944113017, 12010989447460608, 73), (2, 1086295957201, 173833995523584, 75), (2, 79299604875673, 12692230781269248, 75), (2, 1175580556423, 187928643809280, 81), (2, 102513600673393, 16380330416026368, 85)] (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 (sk_cons near553 (sk_cons near554 (sk_cons near555 sk_nil)))))))) 3 14880766537 2349108047616 33 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14880766537 2349108047616 91 NB (by decide +kernel) rfl (by decide)))

private theorem near557 : Good 2 94647915496771 15072024052757232 75 NB :=
  (chkN_sound [] sk_nil 2 94647915496771 15072024052757232 75 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 2 1403112277021 223165264523520 81 NB :=
  (chkN_sound [] sk_nil 2 1403112277021 223165264523520 81 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 2 122354942739211 19451642369031312 85 NB :=
  (chkN_sound [] sk_nil 2 122354942739211 19451642369031312 85 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 140684206914979 22347211676223984 91 NB :=
  (chkN_sound [] sk_nil 2 140684206914979 22347211676223984 91 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 3 17760914899 2789565806544 39 NB :=
  (chkN_sound [(2, 94647915496771, 15072024052757232, 75), (2, 1403112277021, 223165264523520, 81), (2, 122354942739211, 19451642369031312, 85), (2, 140684206914979, 22347211676223984, 91)] (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 sk_nil)))) 3 17760914899 2789565806544 39 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 3 806921566087 126484786438824 43 NB :=
  (chkN_sound [] sk_nil 3 806921566087 126484786438824 43 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 3 22561162169 3523662071424 49 NB :=
  (chkN_sound [] sk_nil 3 22561162169 3523662071424 49 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 3 1060374621943 165685526983416 49 NB :=
  (chkN_sound [] sk_nil 3 1060374621943 165685526983416 49 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 3 28321458893 4404577589280 61 NB :=
  (chkN_sound [] sk_nil 3 28321458893 4404577589280 61 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 3 29281508347 4551396842256 63 NB :=
  (chkN_sound [] sk_nil 3 29281508347 4551396842256 63 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 4 480024727 73409626488 17 NB :=
  (chkN_sound [(3, 11040568721, 1761831035712, 25), (3, 13920717083, 2202288794640, 31), (3, 14880766537, 2349108047616, 33), (3, 17760914899, 2789565806544, 39), (3, 806921566087, 126484786438824, 43), (3, 22561162169, 3523662071424, 49), (3, 1060374621943, 165685526983416, 49), (3, 28321458893, 4404577589280, 61), (3, 29281508347, 4551396842256, 63)] (sk_cons near542 (sk_cons near547 (sk_cons near556 (sk_cons near561 (sk_cons near562 (sk_cons near563 (sk_cons near564 (sk_cons near565 (sk_cons near566 sk_nil))))))))) 4 480024727 73409626488 17 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 3 1865856113849 297750242218176 25 NB :=
  (chkN_sound [] sk_nil 3 1865856113849 297750242218176 25 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 3 2352601187027 372187802772720 31 NB :=
  (chkN_sound [] sk_nil 3 2352601187027 372187802772720 31 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 3 2514849544753 397000322957568 33 NB :=
  (chkN_sound [] sk_nil 3 2514849544753 397000322957568 33 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 4 81124178863 12406260092424 17 NB :=
  (chkN_sound [(3, 1865856113849, 297750242218176, 25), (3, 2352601187027, 372187802772720, 31), (3, 2514849544753, 397000322957568, 33)] (sk_cons near568 (sk_cons near569 (sk_cons near570 sk_nil))) 4 81124178863 12406260092424 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near572 : Good 2 56287869911 9117845253000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 56287869911 9117845253000 151 1871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 56287869911 9117845253000 1871 3591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 56287869911 9117845253000 3591 5311 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 56287869911 9117845253000 5311 7031 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 56287869911 9117845253000 7031 8751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 56287869911 9117845253000 8751 10471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 56287869911 9117845253000 10471 11915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 56287869911 9117845253000 11915 12855 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 56287869911 9117845253000 12855 13819 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 56287869911 9117845253000 13819 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near573 : Good 2 59310037423 9604130333160 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 59310037423 9604130333160 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 59310037423 9604130333160 1879 2867 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 59310037423 9604130333160 2867 3639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 59310037423 9604130333160 3639 4389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 59310037423 9604130333160 4389 NB (by decide +kernel) rfl (by decide))))))

private theorem near574 : Good 2 9311675875411 1507909247941140 159 NB :=
  (chkN_sound [] sk_nil 2 9311675875411 1507909247941140 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near575 : Good 2 61576663057 9968844143280 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 61576663057 9968844143280 165 1669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61576663057 9968844143280 1669 2441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 61576663057 9968844143280 2441 NB (by decide +kernel) rfl (by decide))))

private theorem near576 : Good 2 10535653717771 1705462561756140 169 NB :=
  (chkN_sound [] sk_nil 2 10535653717771 1705462561756140 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near577 : Good 2 65354372447 10576700493480 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 65354372447 10576700493480 175 1475 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 65354372447 10576700493480 1475 NB (by decide +kernel) rfl (by decide)))

private theorem near578 : Good 2 11306306433331 1829829971007060 175 NB :=
  (chkN_sound [] sk_nil 2 11306306433331 1829829971007060 175 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 12376153732579 2002461174463860 183 NB :=
  (chkN_sound [] sk_nil 2 12376153732579 2002461174463860 183 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 72154249349 11670841923840 193 NB :=
  (chkN_sound [] sk_nil 2 72154249349 11670841923840 193 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near581 : Good 2 72909791227 11792413193880 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 72909791227 11792413193880 195 1195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 72909791227 11792413193880 1195 NB (by decide +kernel) rfl (by decide)))

private theorem near582 : Good 2 75176416861 12157127004000 201 NB :=
  (chkN_sound [] sk_nil 2 75176416861 12157127004000 201 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 14960106955339 2419329059431020 201 NB :=
  (chkN_sound [] sk_nil 2 14960106955339 2419329059431020 201 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 79709668129 12886554624240 213 NB :=
  (chkN_sound [] sk_nil 2 79709668129 12886554624240 213 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 18786171025531 3036424826154060 225 NB :=
  (chkN_sound [] sk_nil 2 18786171025531 3036424826154060 225 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 19466158715731 3146082111730140 229 NB :=
  (chkN_sound [] sk_nil 2 19466158715731 3146082111730140 229 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 86509545031 13980696054600 231 NB :=
  (chkN_sound [] sk_nil 2 86509545031 13980696054600 231 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 90287254421 14588552404800 241 NB :=
  (chkN_sound [] sk_nil 2 90287254421 14588552404800 241 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 91042796299 14710123674840 243 NB :=
  (chkN_sound [] sk_nil 2 91042796299 14710123674840 243 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 23799946927939 3844873771920060 253 NB :=
  (chkN_sound [] sk_nil 2 23799946927939 3844873771920060 253 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 24951392750011 4030513101271140 259 NB :=
  (chkN_sound [] sk_nil 2 24951392750011 4030513101271140 259 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 102375924469 16533692725440 273 NB :=
  (chkN_sound [] sk_nil 2 102375924469 16533692725440 273 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 27743875531099 4480691514229260 273 NB :=
  (chkN_sound [] sk_nil 2 27743875531099 4480691514229260 273 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 104642550103 16898406535560 279 NB :=
  (chkN_sound [] sk_nil 2 104642550103 16898406535560 279 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 106153633859 17141549075640 283 NB :=
  (chkN_sound [] sk_nil 2 106153633859 17141549075640 283 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 29829171114379 4816836075889860 283 NB :=
  (chkN_sound [] sk_nil 2 29829171114379 4816836075889860 283 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 106909175737 17263120345680 285 NB :=
  (chkN_sound [] sk_nil 2 106909175737 17263120345680 285 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 30255296733571 4885523843462460 285 NB :=
  (chkN_sound [] sk_nil 2 30255296733571 4885523843462460 285 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 109175801371 17627834155800 291 NB :=
  (chkN_sound [] sk_nil 2 109175801371 17627834155800 291 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 2 118242303907 19086689396280 315 NB :=
  (chkN_sound [] sk_nil 2 118242303907 19086689396280 315 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 2 119753387663 19329831936360 319 NB :=
  (chkN_sound [] sk_nil 2 119753387663 19329831936360 319 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 2 39412464294931 6361399061748060 325 NB :=
  (chkN_sound [] sk_nil 2 39412464294931 6361399061748060 325 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 2 125042180809 20180830826640 333 NB :=
  (chkN_sound [] sk_nil 2 125042180809 20180830826640 333 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 2 42903067771291 6923909328223140 339 NB :=
  (chkN_sound [] sk_nil 2 42903067771291 6923909328223140 339 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 131086515833 21153400986960 349 NB :=
  (chkN_sound [] sk_nil 2 131086515833 21153400986960 349 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 133353141467 21518114797080 355 NB :=
  (chkN_sound [] sk_nil 2 133353141467 21518114797080 355 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 136375308979 22004399877240 363 NB :=
  (chkN_sound [] sk_nil 2 136375308979 22004399877240 363 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 138641934613 22369113687360 369 NB :=
  (chkN_sound [] sk_nil 2 138641934613 22369113687360 369 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 2 140908560247 22733827497480 375 NB :=
  (chkN_sound [] sk_nil 2 140908560247 22733827497480 375 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near610 : Good 3 377770939 60785635020 21 NB :=
  (good_split (chkN_sound [(2, 56287869911, 9117845253000, 151), (2, 59310037423, 9604130333160, 159), (2, 9311675875411, 1507909247941140, 159), (2, 61576663057, 9968844143280, 165), (2, 10535653717771, 1705462561756140, 169), (2, 65354372447, 10576700493480, 175), (2, 11306306433331, 1829829971007060, 175), (2, 12376153732579, 2002461174463860, 183), (2, 72154249349, 11670841923840, 193), (2, 72909791227, 11792413193880, 195)] (sk_cons near572 (sk_cons near573 (sk_cons near574 (sk_cons near575 (sk_cons near576 (sk_cons near577 (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 sk_nil)))))))))) 3 377770939 60785635020 21 195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 75176416861, 12157127004000, 201), (2, 14960106955339, 2419329059431020, 201), (2, 79709668129, 12886554624240, 213), (2, 18786171025531, 3036424826154060, 225), (2, 19466158715731, 3146082111730140, 229), (2, 86509545031, 13980696054600, 231), (2, 90287254421, 14588552404800, 241), (2, 91042796299, 14710123674840, 243)] (sk_cons near582 (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 sk_nil)))))))) 3 377770939 60785635020 195 247 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 23799946927939, 3844873771920060, 253), (2, 24951392750011, 4030513101271140, 259), (2, 102375924469, 16533692725440, 273), (2, 27743875531099, 4480691514229260, 273), (2, 104642550103, 16898406535560, 279), (2, 106153633859, 17141549075640, 283), (2, 29829171114379, 4816836075889860, 283), (2, 106909175737, 17263120345680, 285), (2, 30255296733571, 4885523843462460, 285), (2, 109175801371, 17627834155800, 291)] (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 (sk_cons near594 (sk_cons near595 (sk_cons near596 (sk_cons near597 (sk_cons near598 (sk_cons near599 sk_nil)))))))))) 3 377770939 60785635020 247 291 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 118242303907, 19086689396280, 315), (2, 119753387663, 19329831936360, 319), (2, 39412464294931, 6361399061748060, 325), (2, 125042180809, 20180830826640, 333), (2, 42903067771291, 6923909328223140, 339), (2, 131086515833, 21153400986960, 349), (2, 133353141467, 21518114797080, 355), (2, 136375308979, 22004399877240, 363), (2, 138641934613, 22369113687360, 369), (2, 140908560247, 22733827497480, 375)] (sk_cons near600 (sk_cons near601 (sk_cons near602 (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 (sk_cons near608 (sk_cons near609 sk_nil)))))))))) 3 377770939 60785635020 291 375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 377770939 60785635020 375 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near611 : Good 2 1729813129681 280227856005702 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 1729813129681 280227856005702 243 1963 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1729813129681 280227856005702 1963 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near612 : Good 2 1945142564911 314966846419632 273 NB :=
  (good_split (chkN_sound [] sk_nil 2 1945142564911 314966846419632 273 1993 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1945142564911 314966846419632 1993 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near613 : Good 2 1988208451957 321914644502418 279 NB :=
  (good_split (chkN_sound [] sk_nil 2 1988208451957 321914644502418 279 1923 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1988208451957 321914644502418 1923 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near614 : Good 2 2031274339003 328862442585204 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 2031274339003 328862442585204 285 1837 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2031274339003 328862442585204 1837 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near615 : Good 2 2074340226049 335810240667990 291 NB :=
  (good_split (chkN_sound [] sk_nil 2 2074340226049 335810240667990 291 1761 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2074340226049 335810240667990 1761 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near616 : Good 2 2246603774233 363601432999134 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 2246603774233 363601432999134 315 1591 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2246603774233 363601432999134 1591 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near617 : Good 2 2375801435371 384444827247492 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 2375801435371 384444827247492 333 1537 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2375801435371 384444827247492 1537 NB (by decide +kernel) rfl (by decide)))

private theorem near618 : Good 2 2591130870601 419183817661422 363 NB :=
  (chkN_sound [] sk_nil 2 2591130870601 419183817661422 363 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 2634196757647 426131615744208 369 NB :=
  (chkN_sound [] sk_nil 2 2634196757647 426131615744208 369 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 2677262644693 433079413826994 375 NB :=
  (chkN_sound [] sk_nil 2 2677262644693 433079413826994 375 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 2849526192877 460870606158138 399 NB :=
  (chkN_sound [] sk_nil 2 2849526192877 460870606158138 399 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 2935657966969 474766202323710 411 NB :=
  (chkN_sound [] sk_nil 2 2935657966969 474766202323710 411 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 3021789741061 488661798489282 423 NB :=
  (chkN_sound [] sk_nil 2 3021789741061 488661798489282 423 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 2 3150987402199 509505192737640 441 NB :=
  (chkN_sound [] sk_nil 2 3150987402199 509505192737640 441 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 2 3280185063337 530348586985998 459 NB :=
  (chkN_sound [] sk_nil 2 3280185063337 530348586985998 459 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 2 3323250950383 537296385068784 465 NB :=
  (chkN_sound [] sk_nil 2 3323250950383 537296385068784 465 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 2 3581646272659 578983173565500 501 NB :=
  (chkN_sound [] sk_nil 2 3581646272659 578983173565500 501 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 2 3796975707889 613722163979430 531 NB :=
  (chkN_sound [] sk_nil 2 3796975707889 613722163979430 531 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 2 3883107481981 627617760145002 543 NB :=
  (chkN_sound [] sk_nil 2 3883107481981 627617760145002 543 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 2 3926173369027 634565558227788 549 NB :=
  (chkN_sound [] sk_nil 2 3926173369027 634565558227788 549 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 4529095787671 731834731386792 633 NB :=
  (chkN_sound [] sk_nil 2 4529095787671 731834731386792 633 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 4744425222901 766573721800722 663 NB :=
  (chkN_sound [] sk_nil 2 4744425222901 766573721800722 663 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 2 4830556996993 780469317966294 675 NB :=
  (chkN_sound [] sk_nil 2 4830556996993 780469317966294 675 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 2 4959754658131 801312712214652 693 NB :=
  (chkN_sound [] sk_nil 2 4959754658131 801312712214652 693 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 2 5045886432223 815208308380224 705 NB :=
  (chkN_sound [] sk_nil 2 5045886432223 815208308380224 705 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near636 : Good 3 7177647841 1157966347131 21 NB :=
  (good_split (chkN_sound [(2, 1729813129681, 280227856005702, 243), (2, 1945142564911, 314966846419632, 273), (2, 1988208451957, 321914644502418, 279), (2, 2031274339003, 328862442585204, 285), (2, 2074340226049, 335810240667990, 291), (2, 2246603774233, 363601432999134, 315), (2, 2375801435371, 384444827247492, 333), (2, 2591130870601, 419183817661422, 363), (2, 2634196757647, 426131615744208, 369), (2, 2677262644693, 433079413826994, 375)] (sk_cons near611 (sk_cons near612 (sk_cons near613 (sk_cons near614 (sk_cons near615 (sk_cons near616 (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 sk_nil)))))))))) 3 7177647841 1157966347131 21 375 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2849526192877, 460870606158138, 399), (2, 2935657966969, 474766202323710, 411), (2, 3021789741061, 488661798489282, 423), (2, 3150987402199, 509505192737640, 441), (2, 3280185063337, 530348586985998, 459), (2, 3323250950383, 537296385068784, 465), (2, 3581646272659, 578983173565500, 501), (2, 3796975707889, 613722163979430, 531), (2, 3883107481981, 627617760145002, 543), (2, 3926173369027, 634565558227788, 549)] (sk_cons near621 (sk_cons near622 (sk_cons near623 (sk_cons near624 (sk_cons near625 (sk_cons near626 (sk_cons near627 (sk_cons near628 (sk_cons near629 (sk_cons near630 sk_nil)))))))))) 3 7177647841 1157966347131 375 549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4529095787671, 731834731386792, 633), (2, 4744425222901, 766573721800722, 663), (2, 4830556996993, 780469317966294, 675), (2, 4959754658131, 801312712214652, 693), (2, 5045886432223, 815208308380224, 705)] (sk_cons near631 (sk_cons near632 (sk_cons near633 (sk_cons near634 (sk_cons near635 sk_nil))))) 3 7177647841 1157966347131 549 707 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7177647841 1157966347131 707 NB (by decide +kernel) rfl (by decide)))))

private theorem near637 : Good 2 38321461823099 6205240765381680 283 NB :=
  (chkN_sound [] sk_nil 2 38321461823099 6205240765381680 283 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 2 38594212441057 6249249565136160 285 NB :=
  (chkN_sound [] sk_nil 2 38594212441057 6249249565136160 285 NB (by decide +kernel) rfl (by decide))

private theorem near639 : Good 2 39412464294931 6381275964399600 291 NB :=
  (chkN_sound [] sk_nil 2 39412464294931 6381275964399600 291 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 2 42685471710427 6909381561453360 315 NB :=
  (chkN_sound [] sk_nil 2 42685471710427 6909381561453360 315 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 2 43230972946343 6997399160962320 319 NB :=
  (chkN_sound [] sk_nil 2 43230972946343 6997399160962320 319 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 2 45140227272049 7305460759243680 333 NB :=
  (chkN_sound [] sk_nil 2 45140227272049 7305460759243680 333 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 2 47322232215713 7657531157279520 349 NB :=
  (chkN_sound [] sk_nil 2 47322232215713 7657531157279520 349 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 2 48140484069587 7789557556542960 355 NB :=
  (chkN_sound [] sk_nil 2 48140484069587 7789557556542960 355 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 2 49231486541419 7965592755560880 363 NB :=
  (chkN_sound [] sk_nil 2 49231486541419 7965592755560880 363 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 2 50049738395293 8097619154824320 369 NB :=
  (chkN_sound [] sk_nil 2 50049738395293 8097619154824320 369 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near647 : Good 3 136375308979 22004399877240 21 NB :=
  (good_split (chkN_sound [(2, 38321461823099, 6205240765381680, 283), (2, 38594212441057, 6249249565136160, 285), (2, 39412464294931, 6381275964399600, 291), (2, 42685471710427, 6909381561453360, 315), (2, 43230972946343, 6997399160962320, 319), (2, 45140227272049, 7305460759243680, 333), (2, 47322232215713, 7657531157279520, 349), (2, 48140484069587, 7789557556542960, 355), (2, 49231486541419, 7965592755560880, 363), (2, 50049738395293, 8097619154824320, 369)] (sk_cons near637 (sk_cons near638 (sk_cons near639 (sk_cons near640 (sk_cons near641 (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 (sk_cons near646 sk_nil)))))))))) 3 136375308979 22004399877240 21 369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 136375308979 22004399877240 369 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near648 : Good 2 30639211421 4960107817632 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 30639211421 4960107817632 69 1633 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30639211421 4960107817632 1633 2649 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30639211421 4960107817632 2649 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near649 : Good 2 2305257683183 372956342228712 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 2305257683183 372956342228712 73 1337 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2305257683183 372956342228712 1337 NB (by decide +kernel) rfl (by decide)))

private theorem near650 : Good 2 33383021399 5397764389776 75 NB :=
  (chkN_sound [] sk_nil 2 33383021399 5397764389776 75 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 36126831377 5835420961920 81 NB :=
  (chkN_sound [] sk_nil 2 36126831377 5835420961920 81 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 3622286472623 584344466574264 91 NB :=
  (chkN_sound [] sk_nil 2 3622286472623 584344466574264 91 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 2 49845881267 8023703822640 111 NB :=
  (chkN_sound [] sk_nil 2 49845881267 8023703822640 111 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 58077311201 9336673539072 129 NB :=
  (chkN_sound [] sk_nil 2 58077311201 9336673539072 129 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 7847753838743 1261399183681032 133 NB :=
  (chkN_sound [] sk_nil 2 7847753838743 1261399183681032 133 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 69052551113 11087299827648 153 NB :=
  (chkN_sound [] sk_nil 2 69052551113 11087299827648 153 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 2 71796361091 11524956399792 159 NB :=
  (chkN_sound [] sk_nil 2 71796361091 11524956399792 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near658 : Good 3 457301663 72942762024 25 NB :=
  (good_split (chkN_sound [(2, 30639211421, 4960107817632, 69), (2, 2305257683183, 372956342228712, 73), (2, 33383021399, 5397764389776, 75), (2, 36126831377, 5835420961920, 81), (2, 3622286472623, 584344466574264, 91), (2, 49845881267, 8023703822640, 111), (2, 58077311201, 9336673539072, 129), (2, 7847753838743, 1261399183681032, 133), (2, 69052551113, 11087299827648, 153), (2, 71796361091, 11524956399792, 159)] (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 (sk_cons near657 sk_nil)))))))))) 3 457301663 72942762024 25 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 457301663 72942762024 159 NB (by decide +kernel) rfl (by decide)))

private theorem near659 : Good 2 26368471190243 4252563025999200 111 NB :=
  (chkN_sound [] sk_nil 2 26368471190243 4252563025999200 111 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 30722897625329 4948436975708160 129 NB :=
  (chkN_sound [] sk_nil 2 30722897625329 4948436975708160 129 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 36528799538777 5876268908653440 153 NB :=
  (chkN_sound [] sk_nil 2 36528799538777 5876268908653440 153 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 2 37980275017139 6108226891889760 159 NB :=
  (chkN_sound [] sk_nil 2 37980275017139 6108226891889760 159 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 2 39431750495501 6340184875126080 165 NB :=
  (chkN_sound [] sk_nil 2 39431750495501 6340184875126080 165 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 2 46689127887311 7499974791307680 195 NB :=
  (chkN_sound [] sk_nil 2 46689127887311 7499974791307680 195 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 51043554322397 8195848741016640 213 NB :=
  (chkN_sound [] sk_nil 2 51043554322397 8195848741016640 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near666 : Good 3 241912579727 38659663872720 25 NB :=
  (good_split (chkN_sound [(2, 26368471190243, 4252563025999200, 111), (2, 30722897625329, 4948436975708160, 129), (2, 36528799538777, 5876268908653440, 153), (2, 37980275017139, 6108226891889760, 159), (2, 39431750495501, 6340184875126080, 165), (2, 46689127887311, 7499974791307680, 195), (2, 51043554322397, 8195848741016640, 213)] (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 sk_nil))))))) 3 241912579727 38659663872720 25 213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 241912579727 38659663872720 213 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near667 : Good 2 1036106389591 167573838623136 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 1036106389591 167573838623136 43 1127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1036106389591 167573838623136 1127 NB (by decide +kernel) rfl (by decide)))

private theorem near668 : Good 2 26503613773 4279308705408 45 NB :=
  (chkN_sound [] sk_nil 2 26503613773 4279308705408 45 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 2 1139655392239 184107531348576 45 NB :=
  (chkN_sound [] sk_nil 2 1139655392239 184107531348576 45 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 1361546112199 219509085184224 49 NB :=
  (chkN_sound [] sk_nil 2 1361546112199 219509085184224 49 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 2 2145559989391 344387093769312 61 NB :=
  (chkN_sound [] sk_nil 2 2145559989391 344387093769312 61 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 2 126588039374069 20318935789405440 61 NB :=
  (chkN_sound [] sk_nil 2 126588039374069 20318935789405440 61 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 2 41296328437 6613477090176 69 NB :=
  (chkN_sound [] sk_nil 2 41296328437 6613477090176 69 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 2 185379218353693 29694512134890240 69 NB :=
  (chkN_sound [] sk_nil 2 185379218353693 29694512134890240 69 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 2 3107086442551 497275122971616 73 NB :=
  (chkN_sound [] sk_nil 2 3107086442551 497275122971616 73 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 2 44994507103 7197019186368 75 NB :=
  (chkN_sound [] sk_nil 2 44994507103 7197019186368 75 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 2 3284599018519 525479657620896 75 NB :=
  (chkN_sound [] sk_nil 2 3284599018519 525479657620896 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near678 : Good 3 616363111 97257016032 33 NB :=
  (good_split (chkN_sound [(2, 1036106389591, 167573838623136, 43), (2, 26503613773, 4279308705408, 45), (2, 1139655392239, 184107531348576, 45), (2, 1361546112199, 219509085184224, 49), (2, 2145559989391, 344387093769312, 61), (2, 126588039374069, 20318935789405440, 61), (2, 41296328437, 6613477090176, 69), (2, 185379218353693, 29694512134890240, 69), (2, 3107086442551, 497275122971616, 73), (2, 44994507103, 7197019186368, 75), (2, 3284599018519, 525479657620896, 75)] (sk_cons near667 (sk_cons near668 (sk_cons near669 (sk_cons near670 (sk_cons near671 (sk_cons near672 (sk_cons near673 (sk_cons near674 (sk_cons near675 (sk_cons near676 (sk_cons near677 sk_nil))))))))))) 3 616363111 97257016032 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 616363111 97257016032 75 NB (by decide +kernel) rfl (by decide)))

private theorem near679 : Good 2 821612026963 132792298264692 45 NB :=
  (chkN_sound [] sk_nil 2 821612026963 132792298264692 45 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 2 1280186181547 205224460954524 69 NB :=
  (chkN_sound [] sk_nil 2 1280186181547 205224460954524 69 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 2 96319679719081 15431068659712959 73 NB :=
  (chkN_sound [] sk_nil 2 96319679719081 15431068659712959 73 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 2 1394829720193 223332501626982 75 NB :=
  (chkN_sound [] sk_nil 2 1394829720193 223332501626982 75 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 2 1509473258839 241440542299440 81 NB :=
  (chkN_sound [] sk_nil 2 1509473258839 241440542299440 81 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 2 131629889622049 21044561268174939 85 NB :=
  (chkN_sound [] sk_nil 2 131629889622049 21044561268174939 85 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 2 151348578269161 24177252304510173 91 NB :=
  (chkN_sound [] sk_nil 2 151348578269161 24177252304510173 91 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 2 194913122954641 31094523841389129 103 NB :=
  (chkN_sound [] sk_nil 2 194913122954641 31094523841389129 103 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 3 19107256441 3018006778743 33 NB :=
  (chkN_sound [(2, 821612026963, 132792298264692, 45), (2, 1280186181547, 205224460954524, 69), (2, 96319679719081, 15431068659712959, 73), (2, 1394829720193, 223332501626982, 75), (2, 1509473258839, 241440542299440, 81), (2, 131629889622049, 21044561268174939, 85), (2, 151348578269161, 24177252304510173, 91), (2, 194913122954641, 31094523841389129, 103)] (sk_cons near679 (sk_cons near680 (sk_cons near681 (sk_cons near682 (sk_cons near683 (sk_cons near684 (sk_cons near685 (sk_cons near686 sk_nil)))))))) 3 19107256441 3018006778743 33 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 2 34575982259 5543649913824 49 NB :=
  (chkN_sound [] sk_nil 2 34575982259 5543649913824 49 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 2 43403892623 6929562392280 61 NB :=
  (chkN_sound [] sk_nil 2 43403892623 6929562392280 61 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 2 2560829664757 408959673851058 61 NB :=
  (chkN_sound [] sk_nil 2 2560829664757 408959673851058 61 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 2 49289166199 7853504044584 69 NB :=
  (chkN_sound [] sk_nil 2 49289166199 7853504044584 69 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 2 221259067067311 35262233160182160 69 NB :=
  (chkN_sound [] sk_nil 2 221259067067311 35262233160182160 69 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 2 3708458012077 590514208528794 73 NB :=
  (chkN_sound [] sk_nil 2 3708458012077 590514208528794 73 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 3920327860813 624007093424814 75 NB :=
  (chkN_sound [] sk_nil 2 3920327860813 624007093424814 75 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 2 58117076563 9239416523040 81 NB :=
  (chkN_sound [] sk_nil 2 58117076563 9239416523040 81 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 2 362708674829683 57672437936815680 81 NB :=
  (chkN_sound [] sk_nil 2 362708674829683 57672437936815680 81 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 2 5067956208133 805330642689474 85 NB :=
  (chkN_sound [] sk_nil 2 5067956208133 805330642689474 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near698 : Good 3 735659197 115492706538 39 NB :=
  (good_split (chkN_sound [(2, 34575982259, 5543649913824, 49), (2, 43403892623, 6929562392280, 61), (2, 2560829664757, 408959673851058, 61), (2, 49289166199, 7853504044584, 69), (2, 221259067067311, 35262233160182160, 69), (2, 3708458012077, 590514208528794, 73), (2, 3920327860813, 624007093424814, 75), (2, 58117076563, 9239416523040, 81), (2, 362708674829683, 57672437936815680, 81), (2, 5067956208133, 805330642689474, 85)] (sk_cons near688 (sk_cons near689 (sk_cons near690 (sk_cons near691 (sk_cons near692 (sk_cons near693 (sk_cons near694 (sk_cons near695 (sk_cons near696 (sk_cons near697 sk_nil)))))))))) 3 735659197 115492706538 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 735659197 115492706538 85 NB (by decide +kernel) rfl (by decide)))

private theorem near699 : Good 3 1007117440693 158225007957060 39 NB :=
  (chkN_sound [] sk_nil 3 1007117440693 158225007957060 39 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 2 2439863433553 387514501816002 75 NB :=
  (chkN_sound [] sk_nil 2 2439863433553 387514501816002 75 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 2 2640400154119 418934596557840 81 NB :=
  (chkN_sound [] sk_nil 2 2640400154119 418934596557840 81 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 3 33422786761 5236682456973 43 NB :=
  (chkN_sound [(2, 2439863433553, 387514501816002, 75), (2, 2640400154119, 418934596557840, 81)] (sk_cons near700 (sk_cons near701 sk_nil)) 3 33422786761 5236682456973 43 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 3 854955283 133728397044 45 NB :=
  (chkN_sound [] sk_nil 3 854955283 133728397044 45 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 3 43920842329 6859658912007 49 NB :=
  (chkN_sound [] sk_nil 3 43920842329 6859658912007 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near705 : Good 4 19882681 3039281751 17 NB :=
  (good_split (chkN_sound [(3, 377770939, 60785635020, 21), (3, 7177647841, 1157966347131, 21), (3, 136375308979, 22004399877240, 21), (3, 457301663, 72942762024, 25), (3, 241912579727, 38659663872720, 25), (3, 616363111, 97257016032, 33), (3, 19107256441, 3018006778743, 33), (3, 735659197, 115492706538, 39), (3, 1007117440693, 158225007957060, 39), (3, 33422786761, 5236682456973, 43)] (sk_cons near610 (sk_cons near636 (sk_cons near647 (sk_cons near658 (sk_cons near666 (sk_cons near678 (sk_cons near687 (sk_cons near698 (sk_cons near699 (sk_cons near702 sk_nil)))))))))) 4 19882681 3039281751 17 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 854955283, 133728397044, 45), (3, 43920842329, 6859658912007, 49)] (sk_cons near703 (sk_cons near704 sk_nil)) 4 19882681 3039281751 43 NB (by decide +kernel) rfl (by decide)))

private theorem near706 : Good 2 10406456056633 1685497304028560 165 NB :=
  (chkN_sound [] sk_nil 2 10406456056633 1685497304028560 165 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 2 11044888943543 1788271529883960 175 NB :=
  (chkN_sound [] sk_nil 2 11044888943543 1788271529883960 175 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 2 12194068139981 1973265136423680 193 NB :=
  (chkN_sound [] sk_nil 2 12194068139981 1973265136423680 193 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 2 12321754717363 1993819981594760 195 NB :=
  (chkN_sound [] sk_nil 2 12321754717363 1993819981594760 195 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 2 12577127872127 2034929671936920 199 NB :=
  (chkN_sound [] sk_nil 2 12577127872127 2034929671936920 199 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 2 12704814449509 2055484517108000 201 NB :=
  (chkN_sound [] sk_nil 2 12704814449509 2055484517108000 201 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 2 13470933913801 2178813588134480 213 NB :=
  (chkN_sound [] sk_nil 2 13470933913801 2178813588134480 213 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 2 14620113110239 2363807194674200 231 NB :=
  (chkN_sound [] sk_nil 2 14620113110239 2363807194674200 231 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 2 15258545997149 2466581420529600 241 NB :=
  (chkN_sound [] sk_nil 2 15258545997149 2466581420529600 241 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 2 15386232574531 2487136265700680 243 NB :=
  (chkN_sound [] sk_nil 2 15386232574531 2487136265700680 243 NB (by decide +kernel) rfl (by decide))

private theorem near716 : Good 2 16407725193587 2651575027069320 259 NB :=
  (chkN_sound [] sk_nil 2 16407725193587 2651575027069320 259 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 2 16790784925733 2713239562582560 265 NB :=
  (chkN_sound [] sk_nil 2 16790784925733 2713239562582560 265 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 2 17301531235261 2795458943266880 273 NB :=
  (chkN_sound [] sk_nil 2 17301531235261 2795458943266880 273 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 2 17684590967407 2857123478780120 279 NB :=
  (chkN_sound [] sk_nil 2 17684590967407 2857123478780120 279 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 2 17939964122171 2898233169122280 283 NB :=
  (chkN_sound [] sk_nil 2 17939964122171 2898233169122280 283 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 2 18067650699553 2918788014293360 285 NB :=
  (chkN_sound [] sk_nil 2 18067650699553 2918788014293360 285 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 2 18450710431699 2980452549806600 291 NB :=
  (chkN_sound [] sk_nil 2 18450710431699 2980452549806600 291 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 2 21132128556721 3412104298399280 333 NB :=
  (chkN_sound [] sk_nil 2 21132128556721 3412104298399280 333 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 2 22153621175777 3576543059767920 349 NB :=
  (chkN_sound [] sk_nil 2 22153621175777 3576543059767920 349 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 2 22536680907923 3638207595281160 355 NB :=
  (chkN_sound [] sk_nil 2 22536680907923 3638207595281160 355 NB (by decide +kernel) rfl (by decide))

private theorem near726 : Good 2 23813546681743 3843756046991960 375 NB :=
  (chkN_sound [] sk_nil 2 23813546681743 3843756046991960 375 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near727 : Good 3 63843288691 10277422585540 21 NB :=
  (good_split (chkN_sound [(2, 10406456056633, 1685497304028560, 165), (2, 11044888943543, 1788271529883960, 175), (2, 12194068139981, 1973265136423680, 193), (2, 12321754717363, 1993819981594760, 195), (2, 12577127872127, 2034929671936920, 199), (2, 12704814449509, 2055484517108000, 201), (2, 13470933913801, 2178813588134480, 213), (2, 14620113110239, 2363807194674200, 231), (2, 15258545997149, 2466581420529600, 241), (2, 15386232574531, 2487136265700680, 243)] (sk_cons near706 (sk_cons near707 (sk_cons near708 (sk_cons near709 (sk_cons near710 (sk_cons near711 (sk_cons near712 (sk_cons near713 (sk_cons near714 (sk_cons near715 sk_nil)))))))))) 3 63843288691 10277422585540 21 243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 16407725193587, 2651575027069320, 259), (2, 16790784925733, 2713239562582560, 265), (2, 17301531235261, 2795458943266880, 273), (2, 17684590967407, 2857123478780120, 279), (2, 17939964122171, 2898233169122280, 283), (2, 18067650699553, 2918788014293360, 285), (2, 18450710431699, 2980452549806600, 291), (2, 21132128556721, 3412104298399280, 333), (2, 22153621175777, 3576543059767920, 349), (2, 22536680907923, 3638207595281160, 355)] (sk_cons near716 (sk_cons near717 (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 (sk_cons near722 (sk_cons near723 (sk_cons near724 (sk_cons near725 sk_nil)))))))))) 3 63843288691 10277422585540 243 355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 23813546681743, 3843756046991960, 375)] (sk_cons near726 sk_nil) 3 63843288691 10277422585540 355 391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 63843288691 10277422585540 391 NB (by decide +kernel) rfl (by decide)))))

private theorem near728 : Good 2 5178026730149 838637682980064 69 NB :=
  (chkN_sound [] sk_nil 2 5178026730149 838637682980064 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near729 : Good 2 5641730616431 912635125595952 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 5641730616431 912635125595952 75 1173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5641730616431 912635125595952 1173 NB (by decide +kernel) rfl (by decide)))

private theorem near730 : Good 2 6105434502713 986632568211840 81 NB :=
  (chkN_sound [] sk_nil 2 6105434502713 986632568211840 81 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 2 9815065592969 1578612109138944 129 NB :=
  (chkN_sound [] sk_nil 2 9815065592969 1578612109138944 129 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 2 10124201517157 1627943737549536 133 NB :=
  (chkN_sound [] sk_nil 2 10124201517157 1627943737549536 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near733 : Good 3 77283981047 12332907102648 25 NB :=
  (good_split (chkN_sound [(2, 5178026730149, 838637682980064, 69), (2, 5641730616431, 912635125595952, 75), (2, 6105434502713, 986632568211840, 81), (2, 9815065592969, 1578612109138944, 129), (2, 10124201517157, 1627943737549536, 133)] (sk_cons near728 (sk_cons near729 (sk_cons near730 (sk_cons near731 (sk_cons near732 sk_nil))))) 3 77283981047 12332907102648 25 149 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 77283981047 12332907102648 149 NB (by decide +kernel) rfl (by decide)))

private theorem near734 : Good 2 4479110727637 723530550022016 45 NB :=
  (chkN_sound [] sk_nil 2 4479110727637 723530550022016 45 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 2 362599638207079 58227765400635424 61 NB :=
  (chkN_sound [] sk_nil 2 362599638207079 58227765400635424 61 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 2 6979079505853 1118183577306752 69 NB :=
  (chkN_sound [] sk_nil 2 6979079505853 1118183577306752 69 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 2 7395740968889 1183959081854208 73 NB :=
  (chkN_sound [] sk_nil 2 7395740968889 1183959081854208 73 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 2 525097608791119 84077538687785632 73 NB :=
  (chkN_sound [] sk_nil 2 525097608791119 84077538687785632 73 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 2 7604071700407 1216846834127936 75 NB :=
  (chkN_sound [] sk_nil 2 7604071700407 1216846834127936 75 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 2 555097234129711 88846262767476192 75 NB :=
  (chkN_sound [] sk_nil 2 555097234129711 88846262767476192 75 NB (by decide +kernel) rfl (by decide))

private theorem near741 : Good 2 8229063894961 1315510090949120 81 NB :=
  (chkN_sound [] sk_nil 2 8229063894961 1315510090949120 81 NB (by decide +kernel) rfl (by decide))

private theorem near742 : Good 2 717595204713751 114663148302352672 85 NB :=
  (chkN_sound [] sk_nil 2 717595204713751 114663148302352672 85 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 2 9270717552551 1479948852317760 91 NB :=
  (chkN_sound [] sk_nil 2 9270717552551 1479948852317760 91 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 2 825093862177039 131731891732417504 91 NB :=
  (chkN_sound [] sk_nil 2 825093862177039 131731891732417504 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near745 : Good 3 104165365759 16443876136864 33 NB :=
  (good_split (chkN_sound [(2, 4479110727637, 723530550022016, 45), (2, 362599638207079, 58227765400635424, 61), (2, 6979079505853, 1118183577306752, 69), (2, 7395740968889, 1183959081854208, 73), (2, 525097608791119, 84077538687785632, 73), (2, 7604071700407, 1216846834127936, 75), (2, 555097234129711, 88846262767476192, 75), (2, 8229063894961, 1315510090949120, 81), (2, 717595204713751, 114663148302352672, 85), (2, 9270717552551, 1479948852317760, 91), (2, 825093862177039, 131731891732417504, 91)] (sk_cons near734 (sk_cons near735 (sk_cons near736 (sk_cons near737 (sk_cons near738 (sk_cons near739 (sk_cons near740 (sk_cons near741 (sk_cons near742 (sk_cons near743 (sk_cons near744 sk_nil))))))))))) 3 104165365759 16443876136864 33 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 104165365759 16443876136864 91 NB (by decide +kernel) rfl (by decide)))

private theorem near746 : Good 2 351974770899661 56130143450926710 111 NB :=
  (chkN_sound [] sk_nil 2 351974770899661 56130143450926710 111 NB (by decide +kernel) rfl (by decide))

private theorem near747 : Good 3 3229126338529 510274031372061 33 NB :=
  (chkN_sound [(2, 351974770899661, 56130143450926710, 111)] (sk_cons near746 sk_nil) 3 3229126338529 510274031372061 33 NB (by decide +kernel) rfl (by decide))

private theorem near748 : Good 2 432780213343933 69145471413254566 61 NB :=
  (chkN_sound [] sk_nil 2 432780213343933 69145471413254566 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near749 : Good 3 124326404293 19527102912526 39 NB :=
  (good_split (chkN_sound [(2, 432780213343933, 69145471413254566, 61)] (sk_cons near748 sk_nil) 3 124326404293 19527102912526 39 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 124326404293 19527102912526 61 NB (by decide +kernel) rfl (by decide)))

private theorem near750 : Good 3 5648450962609 885399955744271 43 NB :=
  (chkN_sound [] sk_nil 3 5648450962609 885399955744271 43 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 3 144487442827 22610329688188 45 NB :=
  (chkN_sound [] sk_nil 3 144487442827 22610329688188 45 NB (by decide +kernel) rfl (by decide))

private theorem near752 : Good 3 157928135183 24665814205296 49 NB :=
  (chkN_sound [] sk_nil 3 157928135183 24665814205296 49 NB (by decide +kernel) rfl (by decide))

private theorem near753 : Good 3 7422622353601 1159807138778189 49 NB :=
  (chkN_sound [] sk_nil 3 7422622353601 1159807138778189 49 NB (by decide +kernel) rfl (by decide))

private theorem near754 : Good 3 11696762522809 1819617668769857 61 NB :=
  (chkN_sound [] sk_nil 3 11696762522809 1819617668769857 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near755 : Good 4 3360173089 513871129277 17 NB :=
  (good_split (chkN_sound [(3, 63843288691, 10277422585540, 21), (3, 77283981047, 12332907102648, 25), (3, 104165365759, 16443876136864, 33), (3, 3229126338529, 510274031372061, 33), (3, 124326404293, 19527102912526, 39), (3, 5648450962609, 885399955744271, 43), (3, 144487442827, 22610329688188, 45), (3, 157928135183, 24665814205296, 49), (3, 7422622353601, 1159807138778189, 49), (3, 11696762522809, 1819617668769857, 61)] (sk_cons near727 (sk_cons near733 (sk_cons near745 (sk_cons near747 (sk_cons near749 (sk_cons near750 (sk_cons near751 (sk_cons near752 (sk_cons near753 (sk_cons near754 sk_nil)))))))))) 4 3360173089 513871129277 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3360173089 513871129277 61 NB (by decide +kernel) rfl (by decide)))

private theorem near756 : Good 3 26689854845927 4168533761336208 49 NB :=
  (chkN_sound [] sk_nil 3 26689854845927 4168533761336208 49 NB (by decide +kernel) rfl (by decide))

private theorem near757 : Good 3 33504285870419 5210667201670260 61 NB :=
  (chkN_sound [] sk_nil 3 33504285870419 5210667201670260 61 NB (by decide +kernel) rfl (by decide))

private theorem near758 : Good 4 567869252041 86844453361171 17 NB :=
  (chkN_sound [(3, 26689854845927, 4168533761336208, 49), (3, 33504285870419, 5210667201670260, 61)] (sk_cons near756 (sk_cons near757 sk_nil)) 4 567869252041 86844453361171 17 NB (by decide +kernel) rfl (by decide))

private theorem near759 : Good 4 95969903594929 14676712850551257 17 NB :=
  (chkN_sound [] sk_nil 4 95969903594929 14676712850551257 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near760 : Good 2 394015089377 63824983200000 151 NB :=
  (good_split (chkN_sound [] sk_nil 2 394015089377 63824983200000 151 1871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 394015089377 63824983200000 1871 3591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 394015089377 63824983200000 3591 5311 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 394015089377 63824983200000 5311 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near761 : Good 2 415170261961 67228982304000 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 415170261961 67228982304000 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 415170261961 67228982304000 1879 2867 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 415170261961 67228982304000 2867 3625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 415170261961 67228982304000 3625 4351 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 415170261961 67228982304000 4351 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near762 : Good 2 431036641399 69781981632000 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 431036641399 69781981632000 165 1669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 431036641399 69781981632000 1669 2417 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 431036641399 69781981632000 2417 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near763 : Good 2 457480607129 74036980512000 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 457480607129 74036980512000 175 1487 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 457480607129 74036980512000 1487 NB (by decide +kernel) rfl (by decide)))

private theorem near764 : Good 2 505079745443 81695978496000 193 NB :=
  (chkN_sound [] sk_nil 2 505079745443 81695978496000 193 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near765 : Good 2 510368538589 82546978272000 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 510368538589 82546978272000 195 1173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 510368538589 82546978272000 1173 NB (by decide +kernel) rfl (by decide)))

private theorem near766 : Good 2 526234918027 85099977600000 201 NB :=
  (chkN_sound [] sk_nil 2 526234918027 85099977600000 201 NB (by decide +kernel) rfl (by decide))

private theorem near767 : Good 2 557967676903 90205976256000 213 NB :=
  (chkN_sound [] sk_nil 2 557967676903 90205976256000 213 NB (by decide +kernel) rfl (by decide))

private theorem near768 : Good 2 605566815217 97864974240000 231 NB :=
  (chkN_sound [] sk_nil 2 605566815217 97864974240000 231 NB (by decide +kernel) rfl (by decide))

private theorem near769 : Good 2 632010780947 102119973120000 241 NB :=
  (chkN_sound [] sk_nil 2 632010780947 102119973120000 241 NB (by decide +kernel) rfl (by decide))

private theorem near770 : Good 2 637299574093 102970972896000 243 NB :=
  (chkN_sound [] sk_nil 2 637299574093 102970972896000 243 NB (by decide +kernel) rfl (by decide))

private theorem near771 : Good 2 716631471283 115735969536000 273 NB :=
  (chkN_sound [] sk_nil 2 716631471283 115735969536000 273 NB (by decide +kernel) rfl (by decide))

private theorem near772 : Good 2 732497850721 118288968864000 279 NB :=
  (chkN_sound [] sk_nil 2 732497850721 118288968864000 279 NB (by decide +kernel) rfl (by decide))

private theorem near773 : Good 2 743075437013 119990968416000 283 NB :=
  (chkN_sound [] sk_nil 2 743075437013 119990968416000 283 NB (by decide +kernel) rfl (by decide))

private theorem near774 : Good 2 748364230159 120841968192000 285 NB :=
  (chkN_sound [] sk_nil 2 748364230159 120841968192000 285 NB (by decide +kernel) rfl (by decide))

private theorem near775 : Good 2 764230609597 123394967520000 291 NB :=
  (chkN_sound [] sk_nil 2 764230609597 123394967520000 291 NB (by decide +kernel) rfl (by decide))

private theorem near776 : Good 2 827696127349 133606964832000 315 NB :=
  (chkN_sound [] sk_nil 2 827696127349 133606964832000 315 NB (by decide +kernel) rfl (by decide))

private theorem near777 : Good 2 838273713641 135308964384000 319 NB :=
  (chkN_sound [] sk_nil 2 838273713641 135308964384000 319 NB (by decide +kernel) rfl (by decide))

private theorem near778 : Good 2 875295265663 141265962816000 333 NB :=
  (chkN_sound [] sk_nil 2 875295265663 141265962816000 333 NB (by decide +kernel) rfl (by decide))

private theorem near779 : Good 2 917605610831 148073961024000 349 NB :=
  (chkN_sound [] sk_nil 2 917605610831 148073961024000 349 NB (by decide +kernel) rfl (by decide))

private theorem near780 : Good 2 1081558198357 174454954080000 411 NB :=
  (chkN_sound [] sk_nil 2 1081558198357 174454954080000 411 NB (by decide +kernel) rfl (by decide))

private theorem near781 : Good 2 1113290957233 179560952736000 423 NB :=
  (chkN_sound [] sk_nil 2 1113290957233 179560952736000 423 NB (by decide +kernel) rfl (by decide))

private theorem near782 : Good 2 1155601302401 186368950944000 439 NB :=
  (chkN_sound [] sk_nil 2 1155601302401 186368950944000 439 NB (by decide +kernel) rfl (by decide))

private theorem near783 : Good 2 1160890095547 187219950720000 441 NB :=
  (chkN_sound [] sk_nil 2 1160890095547 187219950720000 441 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near784 : Good 3 2644396573 425499888000 21 NB :=
  (good_split (chkN_sound [(2, 394015089377, 63824983200000, 151), (2, 415170261961, 67228982304000, 159), (2, 431036641399, 69781981632000, 165), (2, 457480607129, 74036980512000, 175), (2, 505079745443, 81695978496000, 193), (2, 510368538589, 82546978272000, 195), (2, 526234918027, 85099977600000, 201), (2, 557967676903, 90205976256000, 213), (2, 605566815217, 97864974240000, 231), (2, 632010780947, 102119973120000, 241)] (sk_cons near760 (sk_cons near761 (sk_cons near762 (sk_cons near763 (sk_cons near764 (sk_cons near765 (sk_cons near766 (sk_cons near767 (sk_cons near768 (sk_cons near769 sk_nil)))))))))) 3 2644396573 425499888000 21 241 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 637299574093, 102970972896000, 243), (2, 716631471283, 115735969536000, 273), (2, 732497850721, 118288968864000, 279), (2, 743075437013, 119990968416000, 283), (2, 748364230159, 120841968192000, 285), (2, 764230609597, 123394967520000, 291), (2, 827696127349, 133606964832000, 315), (2, 838273713641, 135308964384000, 319), (2, 875295265663, 141265962816000, 333), (2, 917605610831, 148073961024000, 349)] (sk_cons near770 (sk_cons near771 (sk_cons near772 (sk_cons near773 (sk_cons near774 (sk_cons near775 (sk_cons near776 (sk_cons near777 (sk_cons near778 (sk_cons near779 sk_nil)))))))))) 3 2644396573 425499888000 241 349 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 1081558198357, 174454954080000, 411), (2, 1113290957233, 179560952736000, 423), (2, 1155601302401, 186368950944000, 439), (2, 1160890095547, 187219950720000, 441)] (sk_cons near780 (sk_cons near781 (sk_cons near782 (sk_cons near783 sk_nil)))) 3 2644396573 425499888000 349 NB (by decide +kernel) rfl (by decide))))

private theorem near785 : Good 2 13917459163699 2253404856859200 279 NB :=
  (chkN_sound [] sk_nil 2 13917459163699 2253404856859200 279 NB (by decide +kernel) rfl (by decide))

private theorem near786 : Good 2 14218920373021 2302039494057600 285 NB :=
  (chkN_sound [] sk_nil 2 14218920373021 2302039494057600 285 NB (by decide +kernel) rfl (by decide))

private theorem near787 : Good 2 14520381582343 2350674131256000 291 NB :=
  (chkN_sound [] sk_nil 2 14520381582343 2350674131256000 291 NB (by decide +kernel) rfl (by decide))

private theorem near788 : Good 2 18137916094207 2934289777636800 363 NB :=
  (chkN_sound [] sk_nil 2 18137916094207 2934289777636800 363 NB (by decide +kernel) rfl (by decide))

private theorem near789 : Good 2 18439377303529 2982924414835200 369 NB :=
  (chkN_sound [] sk_nil 2 18439377303529 2982924414835200 369 NB (by decide +kernel) rfl (by decide))

private theorem near790 : Good 2 22056911815393 3566540061216000 441 NB :=
  (chkN_sound [] sk_nil 2 22056911815393 3566540061216000 441 NB (by decide +kernel) rfl (by decide))

private theorem near791 : Good 2 22961295443359 3712443972811200 459 NB :=
  (chkN_sound [] sk_nil 2 22961295443359 3712443972811200 459 NB (by decide +kernel) rfl (by decide))

private theorem near792 : Good 2 23262756652681 3761078610009600 465 NB :=
  (chkN_sound [] sk_nil 2 23262756652681 3761078610009600 465 NB (by decide +kernel) rfl (by decide))

private theorem near793 : Good 2 27483213583189 4441963530787200 549 NB :=
  (chkN_sound [] sk_nil 2 27483213583189 4441963530787200 549 NB (by decide +kernel) rfl (by decide))

private theorem near794 : Good 2 28990519629799 4685136716779200 579 NB :=
  (chkN_sound [] sk_nil 2 28990519629799 4685136716779200 579 NB (by decide +kernel) rfl (by decide))

private theorem near795 : Good 2 29593442048443 4782405991176000 591 NB :=
  (chkN_sound [] sk_nil 2 29593442048443 4782405991176000 591 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near796 : Good 3 50243534887 8105772866400 21 NB :=
  (good_split (chkN_sound [(2, 13917459163699, 2253404856859200, 279), (2, 14218920373021, 2302039494057600, 285), (2, 14520381582343, 2350674131256000, 291)] (sk_cons near785 (sk_cons near786 (sk_cons near787 sk_nil))) 3 50243534887 8105772866400 21 293 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 18137916094207, 2934289777636800, 363), (2, 18439377303529, 2982924414835200, 369)] (sk_cons near788 (sk_cons near789 sk_nil)) 3 50243534887 8105772866400 293 377 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 22056911815393, 3566540061216000, 441), (2, 22961295443359, 3712443972811200, 459), (2, 23262756652681, 3761078610009600, 465)] (sk_cons near790 (sk_cons near791 (sk_cons near792 sk_nil))) 3 50243534887 8105772866400 377 473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 27483213583189, 4441963530787200, 549), (2, 28990519629799, 4685136716779200, 579), (2, 29593442048443, 4782405991176000, 591)] (sk_cons near793 (sk_cons near794 (sk_cons near795 sk_nil))) 3 50243534887 8105772866400 473 591 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 50243534887 8105772866400 591 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near797 : Good 2 214474479947 34720790860800 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 214474479947 34720790860800 69 1629 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 214474479947 34720790860800 1629 2629 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 214474479947 34720790860800 2629 NB (by decide +kernel) rfl (by decide))))

private theorem near798 : Good 2 16136803782281 2610697112812800 73 NB :=
  (chkN_sound [] sk_nil 2 16136803782281 2610697112812800 73 NB (by decide +kernel) rfl (by decide))

private theorem near799 : Good 2 233681149793 37784390054400 75 NB :=
  (chkN_sound [] sk_nil 2 233681149793 37784390054400 75 NB (by decide +kernel) rfl (by decide))

private theorem near800 : Good 2 252887819639 40847989248000 81 NB :=
  (chkN_sound [] sk_nil 2 252887819639 40847989248000 81 NB (by decide +kernel) rfl (by decide))

private theorem near801 : Good 2 32654539849841 5260710415276800 103 NB :=
  (chkN_sound [] sk_nil 2 32654539849841 5260710415276800 103 NB (by decide +kernel) rfl (by decide))

private theorem near802 : Good 2 348921168869 56165985216000 111 NB :=
  (chkN_sound [] sk_nil 2 348921168869 56165985216000 111 NB (by decide +kernel) rfl (by decide))

private theorem near803 : Good 2 406541178407 65356782796800 129 NB :=
  (chkN_sound [] sk_nil 2 406541178407 65356782796800 129 NB (by decide +kernel) rfl (by decide))

private theorem near804 : Good 2 483367857791 77611179571200 153 NB :=
  (chkN_sound [] sk_nil 2 483367857791 77611179571200 153 NB (by decide +kernel) rfl (by decide))

private theorem near805 : Good 2 502574527637 80674778764800 159 NB :=
  (chkN_sound [] sk_nil 2 502574527637 80674778764800 159 NB (by decide +kernel) rfl (by decide))

private theorem near806 : Good 2 521781197483 83738377958400 165 NB :=
  (chkN_sound [] sk_nil 2 521781197483 83738377958400 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near807 : Good 3 3201111641 510599865600 25 NB :=
  (good_split (chkN_sound [(2, 214474479947, 34720790860800, 69), (2, 16136803782281, 2610697112812800, 73), (2, 233681149793, 37784390054400, 75), (2, 252887819639, 40847989248000, 81), (2, 32654539849841, 5260710415276800, 103), (2, 348921168869, 56165985216000, 111), (2, 406541178407, 65356782796800, 129), (2, 483367857791, 77611179571200, 153), (2, 502574527637, 80674778764800, 159), (2, 521781197483, 83738377958400, 165)] (sk_cons near797 (sk_cons near798 (sk_cons near799 (sk_cons near800 (sk_cons near801 (sk_cons near802 (sk_cons near803 (sk_cons near804 (sk_cons near805 (sk_cons near806 sk_nil)))))))))) 3 3201111641 510599865600 25 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3201111641 510599865600 165 NB (by decide +kernel) rfl (by decide)))

private theorem near808 : Good 3 1693388058089 270617928768000 25 NB :=
  (chkN_sound [] sk_nil 3 1693388058089 270617928768000 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near809 : Good 2 173555922449 28082992608000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 173555922449 28082992608000 45 1371 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 173555922449 28082992608000 1371 NB (by decide +kernel) rfl (by decide)))

private theorem near810 : Good 2 8915930992787 1440529870824000 49 NB :=
  (chkN_sound [] sk_nil 2 8915930992787 1440529870824000 49 NB (by decide +kernel) rfl (by decide))

private theorem near811 : Good 2 31970615388803 5113019404152000 91 NB :=
  (chkN_sound [] sk_nil 2 31970615388803 5113019404152000 91 NB (by decide +kernel) rfl (by decide))

private theorem near812 : Good 2 41173115462843 6575888019096000 103 NB :=
  (chkN_sound [] sk_nil 2 41173115462843 6575888019096000 103 NB (by decide +kernel) rfl (by decide))

private theorem near813 : Good 2 439944082487 70207481520000 111 NB :=
  (chkN_sound [] sk_nil 2 439944082487 70207481520000 111 NB (by decide +kernel) rfl (by decide))

private theorem near814 : Good 3 4036184243 638249832000 31 NB :=
  (chkN_sound [(2, 173555922449, 28082992608000, 45), (2, 8915930992787, 1440529870824000, 49), (2, 31970615388803, 5113019404152000, 91), (2, 41173115462843, 6575888019096000, 103), (2, 439944082487, 70207481520000, 111)] (sk_cons near809 (sk_cons near810 (sk_cons near811 (sk_cons near812 (sk_cons near813 sk_nil))))) 3 4036184243 638249832000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near815 : Good 2 7252744727137 1173018091238400 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 7252744727137 1173018091238400 43 1115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7252744727137 1173018091238400 1115 NB (by decide +kernel) rfl (by decide)))

private theorem near816 : Good 2 185525296411 29955192115200 45 NB :=
  (chkN_sound [] sk_nil 2 185525296411 29955192115200 45 NB (by decide +kernel) rfl (by decide))

private theorem near817 : Good 2 7977587745673 1288754060774400 45 NB :=
  (chkN_sound [] sk_nil 2 7977587745673 1288754060774400 45 NB (by decide +kernel) rfl (by decide))

private theorem near818 : Good 2 254557964843 40847989248000 61 NB :=
  (chkN_sound [] sk_nil 2 254557964843 40847989248000 61 NB (by decide +kernel) rfl (by decide))

private theorem near819 : Good 2 15018919925737 2410712165452800 61 NB :=
  (chkN_sound [] sk_nil 2 15018919925737 2410712165452800 61 NB (by decide +kernel) rfl (by decide))

private theorem near820 : Good 2 289074299059 46294387814400 69 NB :=
  (chkN_sound [] sk_nil 2 289074299059 46294387814400 69 NB (by decide +kernel) rfl (by decide))

private theorem near821 : Good 2 21749605097857 3480929483750400 73 NB :=
  (chkN_sound [] sk_nil 2 21749605097857 3480929483750400 73 NB (by decide +kernel) rfl (by decide))

private theorem near822 : Good 2 314961549721 50379186739200 75 NB :=
  (chkN_sound [] sk_nil 2 314961549721 50379186739200 75 NB (by decide +kernel) rfl (by decide))

private theorem near823 : Good 2 340848800383 54463985664000 81 NB :=
  (chkN_sound [] sk_nil 2 340848800383 54463985664000 81 NB (by decide +kernel) rfl (by decide))

private theorem near824 : Good 2 29722878301753 4747217150438400 85 NB :=
  (chkN_sound [] sk_nil 2 29722878301753 4747217150438400 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near825 : Good 3 4314541777 680799820800 33 NB :=
  (good_split (chkN_sound [(2, 7252744727137, 1173018091238400, 43), (2, 185525296411, 29955192115200, 45), (2, 7977587745673, 1288754060774400, 45), (2, 254557964843, 40847989248000, 61), (2, 15018919925737, 2410712165452800, 61), (2, 289074299059, 46294387814400, 69), (2, 21749605097857, 3480929483750400, 73), (2, 314961549721, 50379186739200, 75), (2, 340848800383, 54463985664000, 81), (2, 29722878301753, 4747217150438400, 85)] (sk_cons near815 (sk_cons near816 (sk_cons near817 (sk_cons near818 (sk_cons near819 (sk_cons near820 (sk_cons near821 (sk_cons near822 (sk_cons near823 (sk_cons near824 sk_nil)))))))))) 3 4314541777 680799820800 33 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4314541777 680799820800 85 NB (by decide +kernel) rfl (by decide)))

private theorem near826 : Good 2 5751284188741 929547055324800 45 NB :=
  (chkN_sound [] sk_nil 2 5751284188741 929547055324800 45 NB (by decide +kernel) rfl (by decide))

private theorem near827 : Good 3 133750795087 21126069439200 33 NB :=
  (chkN_sound [(2, 5751284188741, 929547055324800, 45)] (sk_cons near826 sk_nil) 3 133750795087 21126069439200 33 NB (by decide +kernel) rfl (by decide))

private theorem near828 : Good 2 303827248361 48506987232000 61 NB :=
  (chkN_sound [] sk_nil 2 303827248361 48506987232000 61 NB (by decide +kernel) rfl (by decide))

private theorem near829 : Good 2 17925807653299 2862720696475200 61 NB :=
  (chkN_sound [] sk_nil 2 17925807653299 2862720696475200 61 NB (by decide +kernel) rfl (by decide))

private theorem near830 : Good 2 345024163393 54974585529600 69 NB :=
  (chkN_sound [] sk_nil 2 345024163393 54974585529600 69 NB (by decide +kernel) rfl (by decide))

private theorem near831 : Good 2 25959206084539 4133603761953600 73 NB :=
  (chkN_sound [] sk_nil 2 25959206084539 4133603761953600 73 NB (by decide +kernel) rfl (by decide))

private theorem near832 : Good 2 27442295025691 4368054200241600 75 NB :=
  (chkN_sound [] sk_nil 2 27442295025691 4368054200241600 75 NB (by decide +kernel) rfl (by decide))

private theorem near833 : Good 2 406819535941 64675982976000 81 NB :=
  (chkN_sound [] sk_nil 2 406819535941 64675982976000 81 NB (by decide +kernel) rfl (by decide))

private theorem near834 : Good 2 35475693456931 5637320366145600 85 NB :=
  (chkN_sound [] sk_nil 2 35475693456931 5637320366145600 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near835 : Good 3 5149614379 808449787200 39 NB :=
  (good_split (chkN_sound [(2, 303827248361, 48506987232000, 61), (2, 17925807653299, 2862720696475200, 61), (2, 345024163393, 54974585529600, 69), (2, 25959206084539, 4133603761953600, 73), (2, 27442295025691, 4368054200241600, 75), (2, 406819535941, 64675982976000, 81), (2, 35475693456931, 5637320366145600, 85)] (sk_cons near828 (sk_cons near829 (sk_cons near830 (sk_cons near831 (sk_cons near832 (sk_cons near833 (sk_cons near834 sk_nil))))))) 3 5149614379 808449787200 39 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5149614379 808449787200 93 NB (by decide +kernel) rfl (by decide)))

private theorem near836 : Good 3 7049822084851 1107576208464000 39 NB :=
  (chkN_sound [] sk_nil 3 7049822084851 1107576208464000 39 NB (by decide +kernel) rfl (by decide))

private theorem near837 : Good 3 233959507327 36656815351200 43 NB :=
  (chkN_sound [] sk_nil 3 233959507327 36656815351200 43 NB (by decide +kernel) rfl (by decide))

private theorem near838 : Good 3 5984686981 936099753600 45 NB :=
  (chkN_sound [] sk_nil 3 5984686981 936099753600 45 NB (by decide +kernel) rfl (by decide))

private theorem near839 : Good 3 484481287927 75334755170400 61 NB :=
  (chkN_sound [] sk_nil 3 484481287927 75334755170400 61 NB (by decide +kernel) rfl (by decide))

private theorem near840 : Good 3 28584395987693 4444771830048000 61 NB :=
  (chkN_sound [] sk_nil 3 28584395987693 4444771830048000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near841 : Good 4 139178767 21274994400 17 NB :=
  (good_split (chkN_sound [(3, 2644396573, 425499888000, 21), (3, 50243534887, 8105772866400, 21), (3, 3201111641, 510599865600, 25), (3, 1693388058089, 270617928768000, 25), (3, 4036184243, 638249832000, 31), (3, 4314541777, 680799820800, 33), (3, 133750795087, 21126069439200, 33), (3, 5149614379, 808449787200, 39), (3, 7049822084851, 1107576208464000, 39), (3, 233959507327, 36656815351200, 43)] (sk_cons near784 (sk_cons near796 (sk_cons near807 (sk_cons near808 (sk_cons near814 (sk_cons near825 (sk_cons near827 (sk_cons near835 (sk_cons near836 (sk_cons near837 sk_nil)))))))))) 4 139178767 21274994400 17 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 5984686981, 936099753600, 45), (3, 484481287927, 75334755170400, 61), (3, 28584395987693, 4444771830048000, 61)] (sk_cons near838 (sk_cons near839 (sk_cons near840 sk_nil))) 4 139178767 21274994400 43 NB (by decide +kernel) rfl (by decide)))

private theorem near842 : Good 2 94296537396607 15251710990912000 213 NB :=
  (chkN_sound [] sk_nil 2 94296537396607 15251710990912000 213 NB (by decide +kernel) rfl (by decide))

private theorem near843 : Good 2 102340791771673 16546667584480000 231 NB :=
  (chkN_sound [] sk_nil 2 102340791771673 16546667584480000 231 NB (by decide +kernel) rfl (by decide))

private theorem near844 : Good 2 106809821980043 17266087914240000 241 NB :=
  (chkN_sound [] sk_nil 2 106809821980043 17266087914240000 241 NB (by decide +kernel) rfl (by decide))

private theorem near845 : Good 2 107703628021717 17409971980192000 243 NB :=
  (chkN_sound [] sk_nil 2 107703628021717 17409971980192000 243 NB (by decide +kernel) rfl (by decide))

private theorem near846 : Good 2 117535494480131 18992696705664000 265 NB :=
  (chkN_sound [] sk_nil 2 117535494480131 18992696705664000 265 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near847 : Good 3 446903020837 71942032976000 21 NB :=
  (good_split (chkN_sound [(2, 94296537396607, 15251710990912000, 213), (2, 102340791771673, 16546667584480000, 231), (2, 106809821980043, 17266087914240000, 241), (2, 107703628021717, 17409971980192000, 243), (2, 117535494480131, 18992696705664000, 265)] (sk_cons near842 (sk_cons near843 (sk_cons near844 (sk_cons near845 (sk_cons near846 sk_nil))))) 3 446903020837 71942032976000 21 265 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 446903020837 71942032976000 265 NB (by decide +kernel) rfl (by decide)))

private theorem near848 : Good 2 54639774600229 8805704836262400 103 NB :=
  (chkN_sound [] sk_nil 2 54639774600229 8805704836262400 103 NB (by decide +kernel) rfl (by decide))

private theorem near849 : Good 2 81689167966679 13122226814822400 153 NB :=
  (chkN_sound [] sk_nil 2 81689167966679 13122226814822400 153 NB (by decide +kernel) rfl (by decide))

private theorem near850 : Good 2 88181022374627 14158192089676800 165 NB :=
  (chkN_sound [] sk_nil 2 88181022374627 14158192089676800 165 NB (by decide +kernel) rfl (by decide))

private theorem near851 : Good 2 93590901047917 15021496485388800 175 NB :=
  (chkN_sound [] sk_nil 2 93590901047917 15021496485388800 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near852 : Good 3 540987867329 86330439571200 25 NB :=
  (good_split (chkN_sound [(2, 54639774600229, 8805704836262400, 103)] (sk_cons near848 sk_nil) 3 540987867329 86330439571200 25 105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 81689167966679, 13122226814822400, 153), (2, 88181022374627, 14158192089676800, 165), (2, 93590901047917, 15021496485388800, 175)] (sk_cons near849 (sk_cons near850 (sk_cons near851 sk_nil))) 3 540987867329 86330439571200 105 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 540987867329 86330439571200 175 NB (by decide +kernel) rfl (by decide))))

private theorem near853 : Good 2 40244793086953 6474782967840000 61 NB :=
  (chkN_sound [] sk_nil 2 40244793086953 6474782967840000 61 NB (by decide +kernel) rfl (by decide))

private theorem near854 : Good 2 41609023361087 6690609066768000 63 NB :=
  (chkN_sound [] sk_nil 2 41609023361087 6690609066768000 63 NB (by decide +kernel) rfl (by decide))

private theorem near855 : Good 2 45701714183489 7338087363552000 69 NB :=
  (chkN_sound [] sk_nil 2 45701714183489 7338087363552000 69 NB (by decide +kernel) rfl (by decide))

private theorem near856 : Good 2 49794405005891 7985565660336000 75 NB :=
  (chkN_sound [] sk_nil 2 49794405005891 7985565660336000 75 NB (by decide +kernel) rfl (by decide))

private theorem near857 : Good 2 53887095828293 8633043957120000 81 NB :=
  (chkN_sound [] sk_nil 2 53887095828293 8633043957120000 81 NB (by decide +kernel) rfl (by decide))

private theorem near858 : Good 2 77079010488571 12302087638896000 115 NB :=
  (chkN_sound [] sk_nil 2 77079010488571 12302087638896000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near859 : Good 3 682115137067 107913049464000 31 NB :=
  (good_split (chkN_sound [(2, 40244793086953, 6474782967840000, 61), (2, 41609023361087, 6690609066768000, 63), (2, 45701714183489, 7338087363552000, 69), (2, 49794405005891, 7985565660336000, 75), (2, 53887095828293, 8633043957120000, 81), (2, 77079010488571, 12302087638896000, 115)] (sk_cons near853 (sk_cons near854 (sk_cons near855 (sk_cons near856 (sk_cons near857 (sk_cons near858 sk_nil)))))) 3 682115137067 107913049464000 31 121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 682115137067 107913049464000 121 NB (by decide +kernel) rfl (by decide)))

private theorem near860 : Good 2 31353775093459 5064719121510400 45 NB :=
  (chkN_sound [] sk_nil 2 31353775093459 5064719121510400 45 NB (by decide +kernel) rfl (by decide))

private theorem near861 : Good 2 53228501902849 8517936704358400 75 NB :=
  (chkN_sound [] sk_nil 2 53228501902849 8517936704358400 75 NB (by decide +kernel) rfl (by decide))

private theorem near862 : Good 2 57603447264727 9208580220928000 81 NB :=
  (chkN_sound [] sk_nil 2 57603447264727 9208580220928000 81 NB (by decide +kernel) rfl (by decide))

private theorem near863 : Good 2 73644913591613 11740939781683200 103 NB :=
  (chkN_sound [] sk_nil 2 73644913591613 11740939781683200 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near864 : Good 3 729157560313 115107252761600 33 NB :=
  (good_split (chkN_sound [(2, 31353775093459, 5064719121510400, 45), (2, 53228501902849, 8517936704358400, 75), (2, 57603447264727, 9208580220928000, 81), (2, 73644913591613, 11740939781683200, 103)] (sk_cons near860 (sk_cons near861 (sk_cons near862 (sk_cons near863 sk_nil)))) 3 729157560313 115107252761600 33 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 729157560313 115107252761600 113 NB (by decide +kernel) rfl (by decide)))

private theorem near865 : Good 3 870284830051 136689862654400 39 NB :=
  (chkN_sound [] sk_nil 3 870284830051 136689862654400 39 NB (by decide +kernel) rfl (by decide))

private theorem near866 : Good 3 1105496946281 172660879142400 49 NB :=
  (chkN_sound [] sk_nil 3 1105496946281 172660879142400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near867 : Good 4 23521211623 3597101648800 17 NB :=
  (good_split (chkN_sound [(3, 446903020837, 71942032976000, 21), (3, 540987867329, 86330439571200, 25), (3, 682115137067, 107913049464000, 31), (3, 729157560313, 115107252761600, 33), (3, 870284830051, 136689862654400, 39), (3, 1105496946281, 172660879142400, 49)] (sk_cons near847 (sk_cons near852 (sk_cons near859 (sk_cons near864 (sk_cons near865 (sk_cons near866 sk_nil)))))) 4 23521211623 3597101648800 17 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 23521211623 3597101648800 55 NB (by decide +kernel) rfl (by decide)))

private theorem near868 : Good 4 3975084764287 607911806242400 17 NB :=
  (chkN_sound [] sk_nil 4 3975084764287 607911806242400 17 NB (by decide +kernel) rfl (by decide))

private theorem near869 : Good 4 164648481361 25179715285461 17 NB :=
  (chkN_sound [] sk_nil 4 164648481361 25179715285461 17 NB (by decide +kernel) rfl (by decide))

private theorem near870 : Good 4 27825593350009 4255383276411003 17 NB :=
  (chkN_sound [] sk_nil 4 27825593350009 4255383276411003 17 NB (by decide +kernel) rfl (by decide))

private theorem near871 : Good 2 21120795428551 3419317681000320 165 NB :=
  (chkN_sound [] sk_nil 2 21120795428551 3419317681000320 165 NB (by decide +kernel) rfl (by decide))

private theorem near872 : Good 2 22416549749321 3627812661549120 175 NB :=
  (chkN_sound [] sk_nil 2 22416549749321 3627812661549120 175 NB (by decide +kernel) rfl (by decide))

private theorem near873 : Good 2 25008058390861 4044802622646720 195 NB :=
  (chkN_sound [] sk_nil 2 25008058390861 4044802622646720 195 NB (by decide +kernel) rfl (by decide))

private theorem near874 : Good 2 25785510983323 4169899610976000 201 NB :=
  (chkN_sound [] sk_nil 2 25785510983323 4169899610976000 201 NB (by decide +kernel) rfl (by decide))

private theorem near875 : Good 2 27340416168247 4420093587634560 213 NB :=
  (chkN_sound [] sk_nil 2 27340416168247 4420093587634560 213 NB (by decide +kernel) rfl (by decide))

private theorem near876 : Good 2 29672773945633 4795384552622400 231 NB :=
  (chkN_sound [] sk_nil 2 29672773945633 4795384552622400 231 NB (by decide +kernel) rfl (by decide))

private theorem near877 : Good 2 30968528266403 5003879533171200 241 NB :=
  (chkN_sound [] sk_nil 2 30968528266403 5003879533171200 241 NB (by decide +kernel) rfl (by decide))

private theorem near878 : Good 2 31227679130557 5045578529280960 243 NB :=
  (chkN_sound [] sk_nil 2 31227679130557 5045578529280960 243 NB (by decide +kernel) rfl (by decide))

private theorem near879 : Good 2 33300886043789 5379170498159040 259 NB :=
  (chkN_sound [] sk_nil 2 33300886043789 5379170498159040 259 NB (by decide +kernel) rfl (by decide))

private theorem near880 : Good 2 34078338636251 5504267486488320 265 NB :=
  (chkN_sound [] sk_nil 2 34078338636251 5504267486488320 265 NB (by decide +kernel) rfl (by decide))

private theorem near881 : Good 2 36410696413637 5879558451476160 283 NB :=
  (chkN_sound [] sk_nil 2 36410696413637 5879558451476160 283 NB (by decide +kernel) rfl (by decide))

private theorem near882 : Good 2 36669847277791 5921257447585920 285 NB :=
  (chkN_sound [] sk_nil 2 36669847277791 5921257447585920 285 NB (by decide +kernel) rfl (by decide))

private theorem near883 : Good 2 37447299870253 6046354435915200 291 NB :=
  (chkN_sound [] sk_nil 2 37447299870253 6046354435915200 291 NB (by decide +kernel) rfl (by decide))

private theorem near884 : Good 2 40557110240101 6546742389232320 315 NB :=
  (chkN_sound [] sk_nil 2 40557110240101 6546742389232320 315 NB (by decide +kernel) rfl (by decide))

private theorem near885 : Good 2 41075411968409 6630140381451840 319 NB :=
  (chkN_sound [] sk_nil 2 41075411968409 6630140381451840 319 NB (by decide +kernel) rfl (by decide))

private theorem near886 : Good 2 42889468017487 6922033354220160 333 NB :=
  (chkN_sound [] sk_nil 2 42889468017487 6922033354220160 333 NB (by decide +kernel) rfl (by decide))

private theorem near887 : Good 2 45740127523181 7380722311427520 355 NB :=
  (chkN_sound [] sk_nil 2 45740127523181 7380722311427520 355 NB (by decide +kernel) rfl (by decide))

private theorem near888 : Good 2 46776730979797 7547518295866560 363 NB :=
  (chkN_sound [] sk_nil 2 46776730979797 7547518295866560 363 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near889 : Good 3 129575432077 20849498054880 21 NB :=
  (good_split (chkN_sound [(2, 21120795428551, 3419317681000320, 165), (2, 22416549749321, 3627812661549120, 175), (2, 25008058390861, 4044802622646720, 195), (2, 25785510983323, 4169899610976000, 201), (2, 27340416168247, 4420093587634560, 213), (2, 29672773945633, 4795384552622400, 231), (2, 30968528266403, 5003879533171200, 241), (2, 31227679130557, 5045578529280960, 243), (2, 33300886043789, 5379170498159040, 259), (2, 34078338636251, 5504267486488320, 265)] (sk_cons near871 (sk_cons near872 (sk_cons near873 (sk_cons near874 (sk_cons near875 (sk_cons near876 (sk_cons near877 (sk_cons near878 (sk_cons near879 (sk_cons near880 sk_nil)))))))))) 3 129575432077 20849498054880 21 265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 36410696413637, 5879558451476160, 283), (2, 36669847277791, 5921257447585920, 285), (2, 37447299870253, 6046354435915200, 291), (2, 40557110240101, 6546742389232320, 315), (2, 41075411968409, 6630140381451840, 319), (2, 42889468017487, 6922033354220160, 333), (2, 45740127523181, 7380722311427520, 355), (2, 46776730979797, 7547518295866560, 363)] (sk_cons near881 (sk_cons near882 (sk_cons near883 (sk_cons near884 (sk_cons near885 (sk_cons near886 (sk_cons near887 (sk_cons near888 sk_nil)))))))) 3 129575432077 20849498054880 265 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 129575432077 20849498054880 363 NB (by decide +kernel) rfl (by decide))))

private theorem near890 : Good 2 10509249517403 1701319041278208 69 NB :=
  (chkN_sound [] sk_nil 2 10509249517403 1701319041278208 69 NB (by decide +kernel) rfl (by decide))

private theorem near891 : Good 2 11450376339857 1851435427273344 75 NB :=
  (chkN_sound [] sk_nil 2 11450376339857 1851435427273344 75 NB (by decide +kernel) rfl (by decide))

private theorem near892 : Good 2 12391503162311 2001551813268480 81 NB :=
  (chkN_sound [] sk_nil 2 12391503162311 2001551813268480 81 NB (by decide +kernel) rfl (by decide))

private theorem near893 : Good 3 156854470409 25019397665856 25 NB :=
  (chkN_sound [(2, 10509249517403, 1701319041278208, 69), (2, 11450376339857, 1851435427273344, 75), (2, 12391503162311, 2001551813268480, 81)] (sk_cons near890 (sk_cons near891 (sk_cons near892 sk_nil))) 3 156854470409 25019397665856 25 NB (by decide +kernel) rfl (by decide))

private theorem near894 : Good 2 8504240200001 1376066871622080 45 NB :=
  (chkN_sound [] sk_nil 2 8504240200001 1376066871622080 45 NB (by decide +kernel) rfl (by decide))

private theorem near895 : Good 3 197773027907 31274247082320 31 NB :=
  (chkN_sound [(2, 8504240200001, 1376066871622080, 45)] (sk_cons near894 sk_nil) 3 197773027907 31274247082320 31 NB (by decide +kernel) rfl (by decide))

private theorem near896 : Good 2 9090739524139 1467804663063552 45 NB :=
  (chkN_sound [] sk_nil 2 9090739524139 1467804663063552 45 NB (by decide +kernel) rfl (by decide))

private theorem near897 : Good 2 15433115936329 2468580569697792 75 NB :=
  (chkN_sound [] sk_nil 2 15433115936329 2468580569697792 75 NB (by decide +kernel) rfl (by decide))

private theorem near898 : Good 2 16701591218767 2668735751024640 81 NB :=
  (chkN_sound [] sk_nil 2 16701591218767 2668735751024640 81 NB (by decide +kernel) rfl (by decide))

private theorem near899 : Good 3 211412547073 33359196887808 33 NB :=
  (chkN_sound [(2, 9090739524139, 1467804663063552, 45), (2, 15433115936329, 2468580569697792, 75), (2, 16701591218767, 2668735751024640, 81)] (sk_cons near896 (sk_cons near897 (sk_cons near898 sk_nil))) 3 211412547073 33359196887808 33 NB (by decide +kernel) rfl (by decide))

private theorem near900 : Good 3 252331104571 39614046304272 39 NB :=
  (chkN_sound [] sk_nil 3 252331104571 39614046304272 39 NB (by decide +kernel) rfl (by decide))

private theorem near901 : Good 3 293249662069 45868895720736 45 NB :=
  (chkN_sound [] sk_nil 3 293249662069 45868895720736 45 NB (by decide +kernel) rfl (by decide))

private theorem near902 : Good 3 12609735468967 1973404990894392 45 NB :=
  (chkN_sound [] sk_nil 3 12609735468967 1973404990894392 45 NB (by decide +kernel) rfl (by decide))

private theorem near903 : Good 3 320528700401 50038795331712 49 NB :=
  (chkN_sound [] sk_nil 3 320528700401 50038795331712 49 NB (by decide +kernel) rfl (by decide))

private theorem near904 : Good 3 15064848918847 2352865855493208 49 NB :=
  (chkN_sound [] sk_nil 3 15064848918847 2352865855493208 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near905 : Good 4 6819759583 1042474902744 17 NB :=
  (good_split (chkN_sound [(3, 129575432077, 20849498054880, 21), (3, 156854470409, 25019397665856, 25), (3, 197773027907, 31274247082320, 31), (3, 211412547073, 33359196887808, 33), (3, 252331104571, 39614046304272, 39), (3, 293249662069, 45868895720736, 45), (3, 12609735468967, 1973404990894392, 45), (3, 320528700401, 50038795331712, 49), (3, 15064848918847, 2352865855493208, 49)] (sk_cons near889 (sk_cons near893 (sk_cons near895 (sk_cons near899 (sk_cons near900 (sk_cons near901 (sk_cons near902 (sk_cons near903 (sk_cons near904 sk_nil))))))))) 4 6819759583 1042474902744 17 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 6819759583 1042474902744 67 NB (by decide +kernel) rfl (by decide)))

private theorem near906 : Good 4 1152539369527 176258010742088 17 NB :=
  (chkN_sound [] sk_nil 4 1152539369527 176258010742088 17 NB (by decide +kernel) rfl (by decide))

private theorem near907 : Good 3 907028024539 145946486827020 21 NB :=
  (chkN_sound [] sk_nil 3 907028024539 145946486827020 21 NB (by decide +kernel) rfl (by decide))

private theorem near908 : Good 2 165795175222313 26620639197248448 153 NB :=
  (chkN_sound [] sk_nil 2 165795175222313 26620639197248448 153 NB (by decide +kernel) rfl (by decide))

private theorem near909 : Good 2 172383062979491 27671453902402992 159 NB :=
  (chkN_sound [] sk_nil 2 172383062979491 27671453902402992 159 NB (by decide +kernel) rfl (by decide))

private theorem near910 : Good 2 178970950736669 28722268607557536 165 NB :=
  (chkN_sound [] sk_nil 2 178970950736669 28722268607557536 165 NB (by decide +kernel) rfl (by decide))

private theorem near911 : Good 3 1097981292863 175135784192424 25 NB :=
  (chkN_sound [(2, 165795175222313, 26620639197248448, 153), (2, 172383062979491, 27671453902402992, 159), (2, 178970950736669, 28722268607557536, 165)] (sk_cons near908 (sk_cons near909 (sk_cons near910 sk_nil))) 3 1097981292863 175135784192424 25 NB (by decide +kernel) rfl (by decide))

private theorem near912 : Good 3 1384411195349 218919730240530 31 NB :=
  (chkN_sound [] sk_nil 3 1384411195349 218919730240530 31 NB (by decide +kernel) rfl (by decide))

private theorem near913 : Good 2 108031811554303 17280064040319168 75 NB :=
  (chkN_sound [] sk_nil 2 108031811554303 17280064040319168 75 NB (by decide +kernel) rfl (by decide))

private theorem near914 : Good 2 116911138531369 18681150313858560 81 NB :=
  (chkN_sound [] sk_nil 2 116911138531369 18681150313858560 81 NB (by decide +kernel) rfl (by decide))

private theorem near915 : Good 2 149468670780611 23818466650169664 103 NB :=
  (chkN_sound [] sk_nil 2 149468670780611 23818466650169664 103 NB (by decide +kernel) rfl (by decide))

private theorem near916 : Good 2 161307773416699 25686581681555520 111 NB :=
  (chkN_sound [] sk_nil 2 161307773416699 25686581681555520 111 NB (by decide +kernel) rfl (by decide))

private theorem near917 : Good 3 1479887829511 233514378923232 33 NB :=
  (chkN_sound [(2, 108031811554303, 17280064040319168, 75), (2, 116911138531369, 18681150313858560, 81), (2, 149468670780611, 23818466650169664, 103), (2, 161307773416699, 25686581681555520, 111)] (sk_cons near913 (sk_cons near914 (sk_cons near915 (sk_cons near916 sk_nil)))) 3 1479887829511 233514378923232 33 NB (by decide +kernel) rfl (by decide))

private theorem near918 : Good 3 1766317731997 277298324971338 39 NB :=
  (chkN_sound [] sk_nil 3 1766317731997 277298324971338 39 NB (by decide +kernel) rfl (by decide))

private theorem near919 : Good 4 47738317081 7297324341351 17 NB :=
  (chkN_sound [(3, 907028024539, 145946486827020, 21), (3, 1097981292863, 175135784192424, 25), (3, 1384411195349, 218919730240530, 31), (3, 1479887829511, 233514378923232, 33), (3, 1766317731997, 277298324971338, 39)] (sk_cons near907 (sk_cons near911 (sk_cons near912 (sk_cons near917 (sk_cons near918 sk_nil))))) 4 47738317081 7297324341351 17 NB (by decide +kernel) rfl (by decide))

private theorem near920 : Good 4 8067775586689 1233806078938477 17 NB :=
  (chkN_sound [] sk_nil 4 8067775586689 1233806078938477 17 NB (by decide +kernel) rfl (by decide))

private theorem near921 : Good 4 2339177536969 357568892903343 17 NB :=
  (chkN_sound [] sk_nil 4 2339177536969 357568892903343 17 NB (by decide +kernel) rfl (by decide))

private theorem near922 : Good 4 16374242758783 2502982250345544 17 NB :=
  (chkN_sound [] sk_nil 4 16374242758783 2502982250345544 17 NB (by decide +kernel) rfl (by decide))

private theorem near923 : Good 4 114619699311481 17520875752440951 17 NB :=
  (chkN_sound [] sk_nil 4 114619699311481 17520875752440951 17 NB (by decide +kernel) rfl (by decide))

private theorem seed4 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 4 * 13 ^ b) * 17 ^ 4 < NB) : Seed 4 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 4 * 13 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 31213) (s := 4744894) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 405769) (s := 62022543) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near281 (by decide +kernel)
  · exact seed_of_checks (u := 5274997) (s := 806631980) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 68574961) (s := 10486554661) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near466 (by decide +kernel)
  · exact seed_of_checks (u := 891474493) (s := 136325549514) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11589168409) (s := 1772232482603) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near516 (by decide +kernel)
  · exact seed_of_checks (u := 150659189317) (s := 23039022612760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1958569461121) (s := 299507294304801) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near517 (by decide +kernel)
  · exact seed_of_checks (u := 25461402994573) (s := 3893594826301334) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed5 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 5 * 13 ^ b) * 17 ^ 4 < NB) : Seed 5 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 5 * 13 ^ 9) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 218491) (s := 33215952) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2840383) (s := 434179944) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near533 (by decide +kernel)
  · exact seed_of_checks (u := 36924979) (s := 5646711840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 480024727) (s := 73409626488) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near567 (by decide +kernel)
  · exact seed_of_checks (u := 6240321451) (s := 954327516912) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 81124178863) (s := 12406260092424) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near571 (by decide +kernel)
  · exact seed_of_checks (u := 1054614325219) (s := 161281383574080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 13709986227847) (s := 2096657988835608) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed6 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 6 * 13 ^ b) * 17 ^ 4 < NB) : Seed 6 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 6 * 13 ^ 9) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1529437) (s := 232513358) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19882681) (s := 3039281751) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near705 (by decide +kernel)
  · exact seed_of_checks (u := 258474853) (s := 39527270860) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3360173089) (s := 513871129277) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near755 (by decide +kernel)
  · exact seed_of_checks (u := 43682250157) (s := 6680341288698) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 567869252041) (s := 86844453361171) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near758 (by decide +kernel)
  · exact seed_of_checks (u := 7382300276533) (s := 1128977910303320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 95969903594929) (s := 14676712850551257) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near759 (by decide +kernel)

private theorem seed7 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 7 * 13 ^ b) * 17 ^ 4 < NB) : Seed 7 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 7 * 13 ^ 8) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10706059) (s := 1627595200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 139178767) (s := 21274994400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near841 (by decide +kernel)
  · exact seed_of_checks (u := 1809323971) (s := 276691184000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 23521211623) (s := 3597101648800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near867 (by decide +kernel)
  · exact seed_of_checks (u := 305775751099) (s := 46762437691200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3975084764287) (s := 607911806242400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near868 (by decide +kernel)
  · exact seed_of_checks (u := 51676101935731) (s := 7902853597408000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed8 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 8 * 13 ^ b) * 17 ^ 4 < NB) : Seed 8 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 8 * 13 ^ 7) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 74942413) (s := 11393168094) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 974251369) (s := 148924982943) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12665267797) (s := 1936838575980) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 164648481361) (s := 25179715285461) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near869 (by decide +kernel)
  · exact seed_of_checks (u := 2140430257693) (s := 327337112508714) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 27825593350009) (s := 4255383276411003) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near870 (by decide +kernel)

private theorem seed9 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 9 * 13 ^ b) * 17 ^ 4 < NB) : Seed 9 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 9 * 13 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 524596891) (s := 79752178352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6819759583) (s := 1042474902744) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near905 (by decide +kernel)
  · exact seed_of_checks (u := 88656874579) (s := 13557870319840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1152539369527) (s := 176258010742088) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near906 (by decide +kernel)
  · exact seed_of_checks (u := 14983011803851) (s := 2291359836231312) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed10 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 10 * 13 ^ b) * 17 ^ 4 < NB) : Seed 10 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 10 * 13 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3672178237) (s := 558265250158) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 47738317081) (s := 7297324341351) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near919 (by decide +kernel)
  · exact seed_of_checks (u := 620598122053) (s := 94905092526860) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8067775586689) (s := 1233806078938477) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near920 (by decide +kernel)
  · exact seed_of_checks (u := 104881082626957) (s := 16039518902289498) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed11 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 11 * 13 ^ b) * 17 ^ 4 < NB) : Seed 11 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 11 * 13 ^ 5) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 25705247659) (s := 3907856752800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 334168219567) (s := 51081270411600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4344186854371) (s := 664335647976000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 56474429106823) (s := 8636642556313200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed12 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 12 * 13 ^ b) * 17 ^ 4 < NB) : Seed 12 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 12 * 13 ^ 4) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 179936733613) (s := 27354997271294) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2339177536969) (s := 357568892903343) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near921 (by decide +kernel)
  · exact seed_of_checks (u := 30409307980597) (s := 4650349536119980) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed13 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 13 * 13 ^ b) * 17 ^ 4 < NB) : Seed 13 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 13 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1259557135291) (s := 191484980900752) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16374242758783) (s := 2502982250345544) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near922 (by decide +kernel)

private theorem seed14 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 14 * 13 ^ b) * 17 ^ 4 < NB) : Seed 14 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 14 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 8816899947037) (s := 1340394866306958) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 114619699311481) (s := 17520875752440951) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near923 (by decide +kernel)

private theorem seed15 {b : ℕ} (hb : 1 ≤ b)
    (h : 81 * (7 ^ 15 * 13 ^ b) * 17 ^ 4 < NB) : Seed 15 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 15 * 13 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 61718299629259) (s := 9382764064150400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_all {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (h : 81 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB) : Seed a b := by
  have hmax : a ≤ 15 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 16 * 13 ^ 1) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono hbig hb) h)
  interval_cases a
  · exact seed4 hb h
  · exact seed5 hb h
  · exact seed6 hb h
  · exact seed7 hb h
  · exact seed8 hb h
  · exact seed9 hb h
  · exact seed10 hb h
  · exact seed11 hb h
  · exact seed12 hb h
  · exact seed13 hb h
  · exact seed14 hb h
  · exact seed15 hb h

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 81 * (7 ^ a * 13 ^ b) := by
  rw [show 81 * (7 ^ a * 13 ^ b) = 3 ^ 4 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma4 (a b : ℕ) :
    ∑ d ∈ (81 * (7 ^ a * 13 ^ b)).divisors, d = 121 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 81 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 81) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (81 : ℕ) = 3 ^ 4 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha0 : 4 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 81 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (81 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (81 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have ha : 1 ≤ a := (by decide : 1 ≤ 4).trans ha0
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have h2457 : 2457 ∣ 81 * (7 ^ a * 13 ^ b) :=
    (base_dvd ha hb).trans ⟨3, by ring⟩
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by decide)) (Nat.Coprime.pow_left b (by decide))
  have hcov : Cov (81 * (7 ^ a * 13 ^ b)) := by
    rw [Nat.mul_comm 81]
    exact cov3 ha hb 1
  have small : 81 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 81 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      81 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ha0 hb small
  exact core_gen hu0 (sigma4 a b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd4

open Odd4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro _ xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 4 := (he3_eq rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 81 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ha hb hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

