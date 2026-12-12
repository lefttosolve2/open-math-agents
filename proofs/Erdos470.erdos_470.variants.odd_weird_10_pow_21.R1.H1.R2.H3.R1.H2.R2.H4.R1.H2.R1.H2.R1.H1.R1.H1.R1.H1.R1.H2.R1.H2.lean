import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,6,true),(7,1,true),(13,2,true)] 21 4 (10^21) →     closes [(3,6,true),(7,1,true),(13,2,true),(17,1,false)] 19 3 (10^21) →     closes [(3,6,true),(7,1,true),(13,1,false)] 17 4 (10^21)

/-
For each of the 11 possible exponents of 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, by complementing a set summing to the excess.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 729 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 1323 = 729 + 27 * 22.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace Odd6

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
  | u, s, _, [] => s = 2 * (729 * u) + D ∧ 729 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (729 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (729 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (729 * (u * T)) + D ∧ 729 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (729 * (u * q ^ e * T)) + D := hW
        _ = 2 * (729 * (u * (q ^ e * T))) + D := by ring
    · calc 729 * (u * (q ^ e * T)) = 729 * (u * q ^ e * T) := by ring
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
    2 * (729 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 729 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (729 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (729 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (729 * u) * (q - 1) ^ ys.length)
          = 2 * (729 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 729 * u * q ^ ys.length ≤ 729 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 729 * (u * T) := by ring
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
    have h2 : 27 ∣ 2 * (729 * (u * T)) := ⟨54 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (729 * (u * T)) :=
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
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (729 * u))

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
  let m := 729 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (729 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (729 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (729 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (729 * u)) :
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
    have heq' : s * sigmaPE q e = 2 * (729 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 729 * u * q ^ e < NB := by
      calc 729 * u * q ^ e = 729 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s)) = true then
        (s - D + (2 * (729 * u) - s) - 1) / (2 * (729 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (729 * u * q ^ j * q ^ k') NB = true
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
        have : T ≤ 729 * (u * q ^ j * T) := by
          have hp : 0 < 729 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 729 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 729 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 729 * u * q ^ j * q ^ k' ≤ 729 * (u * q ^ e * T) := by
        calc 729 * u * q ^ j * q ^ k' ≤ 729 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 729 * (u * q ^ e * T) := by ring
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

private def okL (x : ℕ) : Bool := Nat.blt (19683 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 19683 * x * x ≤ 19683 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (729 * (u * q ^ e)) < s * sigmaPE q e ∧ 729 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (729 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 729 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (729 * (u * T)) < s * W ∧ 729 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (729 * (u * (q ^ e * T))) = 2 * (729 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 729 * (u * (q ^ e * T)) = 729 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 1323 * u ≤ s) : 1323 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 1323 * (u * q ^ e) = (1323 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 1323 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 19683 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 27 * u ≤ q := by omega
      have h1 : 19683 * u * u ≤ 729 * (u * T) := by
        calc 19683 * u * u = 729 * u * (27 * u) := by ring
          _ ≤ 729 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 729 * (u * T) := by ring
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
    have e1 : 2 * (729 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (729 * u) * (t - 1) ^ ys.length * T
          = 2 * (729 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 729 * u * t ^ ys.length ≤ 729 * u * T := Nat.mul_le_mul_left _ htT
      _ = 729 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 729 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    729 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 729 * u - 19) / 22 < q := by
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
      (if Nat.blt (s * se) (2 * (729 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 1323 * u ≤ s)
    (hnext : ∀ u' s', 1323 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 1323 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  1323 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 1323 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 1323 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 729 * u)
    (hs : ∑ d ∈ (729 * u).divisors, d = s) :
    ∑ d ∈ (729 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 729 * (u * q ^ e) = 729 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 729 * u) : ¬ q ∣ 729 * (u * p ^ k) := by
  rw [show 729 * (u * p ^ k) = 729 * u * p ^ k by ring]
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
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (729 * u0).divisors, d = S0)
    (hcov0 : Cov (729 * u0)) (h2457 : 2457 ∣ 729 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 729 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 729 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 729 * u0 ∣ 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 729 * u0 ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 729 * (u0 * q1 ^ e1) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 729 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 729 * u0) (by omega)
  have hP1 := propsum (N := 729 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 729 * u := fun u => ⟨243 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (729 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 729 * u0 * q1 ^ e1 = 729 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 729 * (u0 * q1 ^ e1) * q2 ^ e2 = 729 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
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
  let s := 1093 * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 1093 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 1323 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : LGh 4 u s 17 0) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    729 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 729 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 1723452367 2511744193032 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 1723452367 2511744193032 73 1793 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 2511744193032 1793 2877 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 2511744193032 2877 3625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 2511744193032 3625 4359 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1723452367 2511744193032 4359 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 24957751 36352253136 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 24957751 36352253136 75 1251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24957751 36352253136 1251 1747 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24957751 36352253136 1747 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 1821915823 2654205725592 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 1821915823 2654205725592 75 1539 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1821915823 2654205725592 1539 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 27009073 39299733120 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 27009073 39299733120 81 855 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27009073 39299733120 855 NB (by decide +kernel) rfl (by decide)))

private theorem near4 : Good 2 168563624593 245308934135040 81 NB :=
  (chkN_sound [] sk_nil 2 168563624593 245308934135040 81 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 2355259543 3425462988072 85 NB :=
  (chkN_sound [] sk_nil 2 2355259543 3425462988072 85 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 2708086927 3935377025304 91 NB :=
  (chkN_sound [] sk_nil 2 2708086927 3935377025304 91 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 3216814783 4670282034648 99 NB :=
  (chkN_sound [] sk_nil 2 3216814783 4670282034648 99 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 3487589287 5061314379192 103 NB :=
  (chkN_sound [] sk_nil 2 3487589287 5061314379192 103 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 3627079183 5262725511432 105 NB :=
  (chkN_sound [] sk_nil 2 3627079183 5262725511432 105 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 37265683 54037133040 111 NB :=
  (chkN_sound [] sk_nil 2 37265683 54037133040 111 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 43419649 62879572992 129 NB :=
  (chkN_sound [] sk_nil 2 43419649 62879572992 129 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 700315518721 1014247512360960 129 NB :=
  (chkN_sound [] sk_nil 2 700315518721 1014247512360960 129 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 44787197 64844559648 133 NB :=
  (chkN_sound [] sk_nil 2 44787197 64844559648 133 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 5867122807 8495128560552 133 NB :=
  (chkN_sound [] sk_nil 2 5867122807 8495128560552 133 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 768593087717 1112862332678976 133 NB :=
  (chkN_sound [] sk_nil 2 768593087717 1112862332678976 133 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 46838519 67792039632 139 NB :=
  (chkN_sound [] sk_nil 2 46838519 67792039632 139 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 879112163111 1272456583892640 139 NB :=
  (chkN_sound [] sk_nil 2 879112163111 1272456583892640 139 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 50941163 73686999600 151 NB :=
  (chkN_sound [] sk_nil 2 50941163 73686999600 151 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 51624937 74669492928 153 NB :=
  (chkN_sound [] sk_nil 2 51624937 74669492928 153 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 1770194131979 2558324201712480 175 NB :=
  (chkN_sound [] sk_nil 2 1770194131979 2558324201712480 175 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 11200560007 16183138852152 183 NB :=
  (chkN_sound [] sk_nil 2 11200560007 16183138852152 183 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 65300417 94319359488 193 NB :=
  (chkN_sound [] sk_nil 2 65300417 94319359488 193 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 65984191 95301852816 195 NB :=
  (chkN_sound [] sk_nil 2 65984191 95301852816 195 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 2457845130559 3549994017396000 195 NB :=
  (chkN_sound [] sk_nil 2 2457845130559 3549994017396000 195 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 13268292583 19162058622648 199 NB :=
  (chkN_sound [] sk_nil 2 13268292583 19162058622648 199 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 3 341887 491246664 19 NB :=
  (good_split (chkN_sound [(2, 1723452367, 2511744193032, 73), (2, 24957751, 36352253136, 75), (2, 1821915823, 2654205725592, 75), (2, 27009073, 39299733120, 81), (2, 168563624593, 245308934135040, 81), (2, 2355259543, 3425462988072, 85), (2, 2708086927, 3935377025304, 91), (2, 3216814783, 4670282034648, 99), (2, 3487589287, 5061314379192, 103), (2, 3627079183, 5262725511432, 105)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 341887 491246664 19 105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 37265683, 54037133040, 111), (2, 43419649, 62879572992, 129), (2, 700315518721, 1014247512360960, 129), (2, 44787197, 64844559648, 133), (2, 5867122807, 8495128560552, 133), (2, 768593087717, 1112862332678976, 133), (2, 46838519, 67792039632, 139), (2, 879112163111, 1272456583892640, 139), (2, 50941163, 73686999600, 151), (2, 51624937, 74669492928, 153)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil)))))))))) 3 341887 491246664 105 153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1770194131979, 2558324201712480, 175), (2, 11200560007, 16183138852152, 183), (2, 65300417, 94319359488, 193), (2, 65984191, 95301852816, 195), (2, 2457845130559, 3549994017396000, 195), (2, 13268292583, 19162058622648, 199)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 sk_nil)))))) 3 341887 491246664 153 203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 341887 491246664 203 NB (by decide +kernel) rfl (by decide)))))

private theorem near27 : Good 2 498077734063 726041340175416 73 NB :=
  (chkN_sound [] sk_nil 2 498077734063 726041340175416 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 2 7212790039 10507932558768 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 7212790039 10507932558768 75 1491 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7212790039 10507932558768 1491 2239 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7212790039 10507932558768 2239 NB (by decide +kernel) rfl (by decide))))

private theorem near29 : Good 2 526533672847 767221075878696 75 NB :=
  (chkN_sound [] sk_nil 2 526533672847 767221075878696 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 2 7805622097 11359927090560 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 7805622097 11359927090560 81 1083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7805622097 11359927090560 1083 NB (by decide +kernel) rfl (by decide)))

private theorem near31 : Good 2 680670007927 990159645030936 85 NB :=
  (chkN_sound [] sk_nil 2 680670007927 990159645030936 85 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 782637121903 1137554699030952 91 NB :=
  (chkN_sound [] sk_nil 2 782637121903 1137554699030952 91 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 1048225883887 1521236236514616 105 NB :=
  (chkN_sound [] sk_nil 2 1048225883887 1521236236514616 105 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 10769782387 15619899749520 111 NB :=
  (chkN_sound [] sk_nil 2 10769782387 15619899749520 111 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 11165003759 16187896104048 115 NB :=
  (chkN_sound [] sk_nil 2 11165003759 16187896104048 115 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 12548278561 18175883344896 129 NB :=
  (chkN_sound [] sk_nil 2 12548278561 18175883344896 129 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 1593631377247 2308479183890424 129 NB :=
  (chkN_sound [] sk_nil 2 1593631377247 2308479183890424 129 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 14919606793 21583861472064 153 NB :=
  (chkN_sound [] sk_nil 2 14919606793 21583861472064 153 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 15512438851 22435856003856 159 NB :=
  (chkN_sound [] sk_nil 2 15512438851 22435856003856 159 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 16105270909 23287850535648 165 NB :=
  (chkN_sound [] sk_nil 2 16105270909 23287850535648 165 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 2755582210927 3984068429748024 169 NB :=
  (chkN_sound [] sk_nil 2 2755582210927 3984068429748024 169 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 17093324339 24707841421968 175 NB :=
  (chkN_sound [] sk_nil 2 17093324339 24707841421968 175 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 2957145110647 4274598565089096 175 NB :=
  (chkN_sound [] sk_nil 2 2957145110647 4274598565089096 175 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 3236961842023 4677875976803976 183 NB :=
  (chkN_sound [] sk_nil 2 3236961842023 4677875976803976 183 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 18871820513 27263825017344 193 NB :=
  (chkN_sound [] sk_nil 2 18871820513 27263825017344 193 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 19069431199 27547823194608 195 NB :=
  (chkN_sound [] sk_nil 2 19069431199 27547823194608 195 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 19662263257 28399817726400 201 NB :=
  (chkN_sound [] sk_nil 2 19662263257 28399817726400 201 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 3912790388143 5651705726642232 201 NB :=
  (chkN_sound [] sk_nil 2 3912790388143 5651705726642232 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near49 : Good 3 98805343 141999088632 19 NB :=
  (good_split (chkN_sound [(2, 498077734063, 726041340175416, 73), (2, 7212790039, 10507932558768, 75), (2, 526533672847, 767221075878696, 75), (2, 7805622097, 11359927090560, 81), (2, 680670007927, 990159645030936, 85), (2, 782637121903, 1137554699030952, 91), (2, 1048225883887, 1521236236514616, 105), (2, 10769782387, 15619899749520, 111), (2, 11165003759, 16187896104048, 115), (2, 12548278561, 18175883344896, 129), (2, 1593631377247, 2308479183890424, 129)] (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 sk_nil))))))))))) 3 98805343 141999088632 19 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 14919606793, 21583861472064, 153), (2, 15512438851, 22435856003856, 159), (2, 16105270909, 23287850535648, 165), (2, 2755582210927, 3984068429748024, 169), (2, 17093324339, 24707841421968, 175), (2, 2957145110647, 4274598565089096, 175), (2, 3236961842023, 4677875976803976, 183), (2, 18871820513, 27263825017344, 193), (2, 19069431199, 27547823194608, 195), (2, 19662263257, 28399817726400, 201), (2, 3912790388143, 5651705726642232, 201)] (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 sk_nil))))))))))) 3 98805343 141999088632 129 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 98805343 141999088632 201 NB (by decide +kernel) rfl (by decide))))

private theorem near50 : Good 2 2255824786033 3283021233390720 81 NB :=
  (chkN_sound [] sk_nil 2 2255824786033 3283021233390720 81 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 3226686086351 4678305257581776 115 NB :=
  (chkN_sound [] sk_nil 2 3226686086351 4678305257581776 115 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 3626452504129 5252833973425152 129 NB :=
  (chkN_sound [] sk_nil 2 3626452504129 5252833973425152 129 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 3740671480637 5416985035094688 133 NB :=
  (chkN_sound [] sk_nil 2 3740671480637 5416985035094688 133 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 4254656874923 6155664812607600 151 NB :=
  (chkN_sound [] sk_nil 2 4254656874923 6155664812607600 151 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 4311766363177 6237740343442368 153 NB :=
  (chkN_sound [] sk_nil 2 4311766363177 6237740343442368 153 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 4483094827939 6483966935946672 159 NB :=
  (chkN_sound [] sk_nil 2 4483094827939 6483966935946672 159 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 4654423292701 6730193528450976 165 NB :=
  (chkN_sound [] sk_nil 2 4654423292701 6730193528450976 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 3 28554744127 41037765417384 19 NB :=
  (good_split (chkN_sound [(2, 2255824786033, 3283021233390720, 81), (2, 3226686086351, 4678305257581776, 115), (2, 3626452504129, 5252833973425152, 129), (2, 3740671480637, 5416985035094688, 133), (2, 4254656874923, 6155664812607600, 151), (2, 4311766363177, 6237740343442368, 153), (2, 4483094827939, 6483966935946672, 159), (2, 4654423292701, 6730193528450976, 165)] (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil)))))))) 3 28554744127 41037765417384 19 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28554744127 41037765417384 169 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near59 : Good 2 966511 1408133760 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 966511 1408133760 45 1477 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 1408133760 1477 1975 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 1408133760 1975 2483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 966511 1408133760 2483 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 2 41559973 60581754720 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 41559973 60581754720 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41559973 60581754720 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41559973 60581754720 3485 5025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41559973 60581754720 5025 5977 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41559973 60581754720 5977 6917 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41559973 60581754720 6917 7875 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41559973 60581754720 7875 8839 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41559973 60581754720 8839 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 2 1787078839 2605047456000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 1787078839 2605047456000 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1787078839 2605047456000 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1787078839 2605047456000 3485 5121 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1787078839 2605047456000 5121 5869 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1787078839 2605047456000 5869 6621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1787078839 2605047456000 6621 7369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1787078839 2605047456000 7369 8103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1787078839 2605047456000 8103 8851 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1787078839 2605047456000 8851 9589 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1787078839 2605047456000 9589 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near62 : Good 2 76844390077 112017072611040 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 76844390077 112017072611040 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76844390077 112017072611040 1765 3485 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 76844390077 112017072611040 3485 NB (by decide +kernel) rfl (by decide))))

private theorem near63 : Good 2 1056419 1536145920 49 NB :=
  (chkN_sound [] sk_nil 2 1056419 1536145920 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 2 49651693 72230861280 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 49651693 72230861280 49 841 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49651693 72230861280 841 NB (by decide +kernel) rfl (by decide)))

private theorem near65 : Good 2 109680589837 159559508713440 49 NB :=
  (chkN_sound [] sk_nil 2 109680589837 159559508713440 49 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 78242437 113322764640 61 NB :=
  (chkN_sound [] sk_nil 2 78242437 113322764640 61 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 4616303783 6686075116800 61 NB :=
  (chkN_sound [] sk_nil 2 4616303783 6686075116800 61 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 272361923197 394478463894240 61 NB :=
  (chkN_sound [] sk_nil 2 272361923197 394478463894240 61 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 113306557 163631543520 73 NB :=
  (chkN_sound [] sk_nil 2 113306557 163631543520 73 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 571178353837 824868915103200 73 NB :=
  (chkN_sound [] sk_nil 2 571178353837 824868915103200 73 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 1640821 2368224960 75 NB :=
  (chkN_sound [] sk_nil 2 1640821 2368224960 75 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 119779933 172912425120 75 NB :=
  (chkN_sound [] sk_nil 2 119779933 172912425120 75 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 638307262957 921452681689440 75 NB :=
  (chkN_sound [] sk_nil 2 638307262957 921452681689440 75 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 1775683 2560243200 81 NB :=
  (chkN_sound [] sk_nil 2 1775683 2560243200 81 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 11082037603 15981038054400 81 NB :=
  (chkN_sound [] sk_nil 2 11082037603 15981038054400 81 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 875480970637 1262502038300640 81 NB :=
  (chkN_sound [] sk_nil 2 875480970637 1262502038300640 81 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 1066720681117 1537332624726240 85 NB :=
  (chkN_sound [] sk_nil 2 1066720681117 1537332624726240 85 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 178040317 256376353440 91 NB :=
  (chkN_sound [] sk_nil 2 178040317 256376353440 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 3 22477 32003040 21 NB :=
  (good_split (chkN_sound [(2, 966511, 1408133760, 45), (2, 41559973, 60581754720, 45), (2, 1787078839, 2605047456000, 45), (2, 76844390077, 112017072611040, 45), (2, 1056419, 1536145920, 49), (2, 49651693, 72230861280, 49), (2, 109680589837, 159559508713440, 49), (2, 78242437, 113322764640, 61), (2, 4616303783, 6686075116800, 61), (2, 272361923197, 394478463894240, 61)] (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 sk_nil)))))))))) 3 22477 32003040 21 61 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 113306557, 163631543520, 73), (2, 571178353837, 824868915103200, 73), (2, 1640821, 2368224960, 75), (2, 119779933, 172912425120, 75), (2, 638307262957, 921452681689440, 75), (2, 1775683, 2560243200, 81), (2, 11082037603, 15981038054400, 81), (2, 875480970637, 1262502038300640, 81), (2, 1066720681117, 1537332624726240, 85), (2, 178040317, 256376353440, 91)] (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 sk_nil)))))))))) 3 22477 32003040 61 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22477 32003040 91 NB (by decide +kernel) rfl (by decide))))

private theorem near80 : Good 2 5174876540743 7514814737185272 61 NB :=
  (chkN_sound [] sk_nil 2 5174876540743 7514814737185272 61 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 28613221 41456738016 69 NB :=
  (chkN_sound [] sk_nil 2 28613221 41456738016 69 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 128444749069 186140753691840 69 NB :=
  (chkN_sound [] sk_nil 2 128444749069 186140753691840 69 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 8605798187623 12471431107011192 69 NB :=
  (chkN_sound [] sk_nil 2 8605798187623 12471431107011192 69 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 2152824583 3117180904056 73 NB :=
  (chkN_sound [] sk_nil 2 2152824583 3117180904056 73 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 10852388722903 15713752832715960 73 NB :=
  (chkN_sound [] sk_nil 2 10852388722903 15713752832715960 73 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 31175599 45114685488 75 NB :=
  (chkN_sound [] sk_nil 2 31175599 45114685488 75 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 12127837996183 17553673586183832 75 NB :=
  (chkN_sound [] sk_nil 2 12127837996183 17553673586183832 75 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 33737977 48772632960 81 NB :=
  (chkN_sound [] sk_nil 2 33737977 48772632960 81 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 210558714457 304438774936320 81 NB :=
  (chkN_sound [] sk_nil 2 210558714457 304438774936320 81 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 16634138442103 24050663829627192 81 NB :=
  (chkN_sound [] sk_nil 2 16634138442103 24050663829627192 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 3 427063 609657912 21 NB :=
  (good_split (chkN_sound [(2, 5174876540743, 7514814737185272, 61), (2, 28613221, 41456738016, 69), (2, 128444749069, 186140753691840, 69), (2, 8605798187623, 12471431107011192, 69), (2, 2152824583, 3117180904056, 73), (2, 10852388722903, 15713752832715960, 73), (2, 31175599, 45114685488, 75), (2, 12127837996183, 17553673586183832, 75), (2, 33737977, 48772632960, 81), (2, 210558714457, 304438774936320, 81), (2, 16634138442103, 24050663829627192, 81)] (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 sk_nil))))))))))) 3 427063 609657912 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 427063 609657912 81 NB (by decide +kernel) rfl (by decide)))

private theorem near92 : Good 2 28245519757 41022840799680 61 NB :=
  (chkN_sound [] sk_nil 2 28245519757 41022840799680 61 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 543651199 787786832640 69 NB :=
  (chkN_sound [] sk_nil 2 543651199 787786832640 69 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 2440450232311 3537162878553600 69 NB :=
  (chkN_sound [] sk_nil 2 2440450232311 3537162878553600 69 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 40903667077 59234618754240 73 NB :=
  (chkN_sound [] sk_nil 2 40903667077 59234618754240 73 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 592336381 857297435520 75 NB :=
  (chkN_sound [] sk_nil 2 592336381 857297435520 75 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 43240555813 62594297893440 75 NB :=
  (chkN_sound [] sk_nil 2 43240555813 62594297893440 75 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 641021563 926808038400 81 NB :=
  (chkN_sound [] sk_nil 2 641021563 926808038400 81 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 4000615574683 5785135775692800 81 NB :=
  (chkN_sound [] sk_nil 2 4000615574683 5785135775692800 81 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 64272554437 92808239945280 91 NB :=
  (chkN_sound [] sk_nil 2 64272554437 92808239945280 91 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 76346479573 110139550263360 99 NB :=
  (chkN_sound [] sk_nil 2 76346479573 110139550263360 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 3 8114197 11585100480 21 NB :=
  (good_split (chkN_sound [(2, 28245519757, 41022840799680, 61), (2, 543651199, 787786832640, 69), (2, 2440450232311, 3537162878553600, 69), (2, 40903667077, 59234618754240, 73), (2, 592336381, 857297435520, 75), (2, 43240555813, 62594297893440, 75), (2, 641021563, 926808038400, 81), (2, 4000615574683, 5785135775692800, 81), (2, 64272554437, 92808239945280, 91), (2, 76346479573, 110139550263360, 99)] (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 sk_nil)))))))))) 3 8114197 11585100480 21 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8114197 11585100480 99 NB (by decide +kernel) rfl (by decide)))

private theorem near103 : Good 2 821570560447 1189300305596616 75 NB :=
  (chkN_sound [] sk_nil 2 821570560447 1189300305596616 75 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 12179409697 17609480741760 81 NB :=
  (chkN_sound [] sk_nil 2 12179409697 17609480741760 81 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 76011695918977 109918378790065920 81 NB :=
  (chkN_sound [] sk_nil 2 76011695918977 109918378790065920 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 3 154169743 220118509272 21 NB :=
  (good_split (chkN_sound [] sk_nil 3 154169743 220118509272 21 65 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 821570560447, 1189300305596616, 75), (2, 12179409697, 17609480741760, 81), (2, 76011695918977, 109918378790065920, 81)] (sk_cons near103 (sk_cons near104 (sk_cons near105 sk_nil))) 3 154169743 220118509272 65 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 154169743 220118509272 89 NB (by decide +kernel) rfl (by decide))))

private theorem near107 : Good 2 4396766900617 6357025108018560 81 NB :=
  (chkN_sound [] sk_nil 2 4396766900617 6357025108018560 81 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 6066425217307 8740909523525520 111 NB :=
  (chkN_sound [] sk_nil 2 6066425217307 8740909523525520 111 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 7068220207321 10171240172829696 129 NB :=
  (chkN_sound [] sk_nil 2 7068220207321 10171240172829696 129 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 7290841316213 10489091428230624 133 NB :=
  (chkN_sound [] sk_nil 2 7290841316213 10489091428230624 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 3 55655277223 79462813850232 21 NB :=
  (good_split (chkN_sound [(2, 4396766900617, 6357025108018560, 81), (2, 6066425217307, 8740909523525520, 111), (2, 7068220207321, 10171240172829696, 129), (2, 7290841316213, 10489091428230624, 133)] (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 sk_nil)))) 3 55655277223 79462813850232 21 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 55655277223 79462813850232 137 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 2 843479 1228916736 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 843479 1228916736 33 1555 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 843479 1228916736 1555 2275 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 843479 1228916736 2275 NB (by decide +kernel) rfl (by decide))))

private theorem near113 : Good 2 50994046649 73973913254208 39 NB :=
  (chkN_sound [] sk_nil 2 50994046649 73973913254208 39 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 45738329 66169485504 43 NB :=
  (chkN_sound [] sk_nil 2 45738329 66169485504 43 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 76886131049 111232518085440 43 NB :=
  (chkN_sound [] sk_nil 2 76886131049 111232518085440 43 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1169987 1689760512 45 NB :=
  (chkN_sound [] sk_nil 2 1169987 1689760512 45 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 2163305963 3126056947200 45 NB :=
  (chkN_sound [] sk_nil 2 2163305963 3126056947200 45 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 93022156409 134420487133248 45 NB :=
  (chkN_sound [] sk_nil 2 93022156409 134420487133248 45 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 60104681 86677033536 49 NB :=
  (chkN_sound [] sk_nil 2 60104681 86677033536 49 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 132771240329 191471410456128 49 NB :=
  (chkN_sound [] sk_nil 2 132771240329 191471410456128 49 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 214692097529 308850624422208 55 NB :=
  (chkN_sound [] sk_nil 2 214692097529 308850624422208 55 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 2149511 3072291840 81 NB :=
  (chkN_sound [] sk_nil 2 2149511 3072291840 81 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 1059792753929 1515002445960768 81 NB :=
  (chkN_sound [] sk_nil 2 1059792753929 1515002445960768 81 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 187442801 267788637504 85 NB :=
  (chkN_sound [] sk_nil 2 187442801 267788637504 85 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 215522489 307651624128 91 NB :=
  (chkN_sound [] sk_nil 2 215522489 307651624128 91 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 1707153635369 2436911971046208 91 NB :=
  (chkN_sound [] sk_nil 2 1707153635369 2436911971046208 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 3 27209 38403648 25 NB :=
  (good_split (chkN_sound [(2, 843479, 1228916736, 33), (2, 50994046649, 73973913254208, 39), (2, 45738329, 66169485504, 43), (2, 76886131049, 111232518085440, 43), (2, 1169987, 1689760512, 45), (2, 2163305963, 3126056947200, 45), (2, 93022156409, 134420487133248, 45), (2, 60104681, 86677033536, 49), (2, 132771240329, 191471410456128, 49), (2, 214692097529, 308850624422208, 55)] (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 sk_nil)))))))))) 3 27209 38403648 25 55 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2149511, 3072291840, 81), (2, 1059792753929, 1515002445960768, 81), (2, 187442801, 267788637504, 85), (2, 215522489, 307651624128, 91), (2, 1707153635369, 2436911971046208, 91)] (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil))))) 3 27209 38403648 55 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27209 38403648 91 NB (by decide +kernel) rfl (by decide))))

private theorem near128 : Good 2 26975850677321 39206174024730240 39 NB :=
  (chkN_sound [] sk_nil 2 26975850677321 39206174024730240 39 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 24195576041 35069827317120 43 NB :=
  (chkN_sound [] sk_nil 2 24195576041 35069827317120 43 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 40672763324921 58953234585283200 43 NB :=
  (chkN_sound [] sk_nil 2 40672763324921 58953234585283200 43 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 618923123 895573071360 45 NB :=
  (chkN_sound [] sk_nil 2 618923123 895573071360 45 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 1144388854427 1656810182016000 45 NB :=
  (chkN_sound [] sk_nil 2 1144388854427 1656810182016000 45 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 49208720740361 71242858180621440 45 NB :=
  (chkN_sound [] sk_nil 2 49208720740361 71242858180621440 45 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 31795376249 45938827774080 49 NB :=
  (chkN_sound [] sk_nil 2 31795376249 45938827774080 49 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 70235986134041 101479847541747840 49 NB :=
  (chkN_sound [] sk_nil 2 70235986134041 101479847541747840 49 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 50103985841 72073278311040 61 NB :=
  (chkN_sound [] sk_nil 2 50103985841 72073278311040 61 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 964368587 1384067473920 69 NB :=
  (chkN_sound [] sk_nil 2 964368587 1384067473920 69 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 4329050587043 6214462957900800 69 NB :=
  (chkN_sound [] sk_nil 2 4329050587043 6214462957900800 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 3 14393561 20353933440 25 NB :=
  (good_split (chkN_sound [(2, 26975850677321, 39206174024730240, 39), (2, 24195576041, 35069827317120, 43), (2, 40672763324921, 58953234585283200, 43), (2, 618923123, 895573071360, 45), (2, 1144388854427, 1656810182016000, 45), (2, 49208720740361, 71242858180621440, 45), (2, 31795376249, 45938827774080, 49), (2, 70235986134041, 101479847541747840, 49), (2, 50103985841, 72073278311040, 61), (2, 964368587, 1384067473920, 69), (2, 4329050587043, 6214462957900800, 69)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 sk_nil))))))))))) 3 14393561 20353933440 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14393561 20353933440 69 NB (by decide +kernel) rfl (by decide)))

private theorem near140 : Good 2 12248920411 17789398632336 39 NB :=
  (chkN_sound [] sk_nil 2 12248920411 17789398632336 39 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 26320943651821 38106764438740800 45 NB :=
  (chkN_sound [] sk_nil 2 26320943651821 38106764438740800 45 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 15559439441 22470819325056 49 NB :=
  (chkN_sound [] sk_nil 2 15559439441 22470819325056 49 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 731293653727 1056596650346904 49 NB :=
  (chkN_sound [] sk_nil 2 731293653727 1056596650346904 49 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 19532062277 28088524156320 61 NB :=
  (chkN_sound [] sk_nil 2 19532062277 28088524156320 61 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 1152391674343 1657691067292152 61 NB :=
  (chkN_sound [] sk_nil 2 1152391674343 1657691067292152 61 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 67991108786237 97804241112306240 61 NB :=
  (chkN_sound [] sk_nil 2 67991108786237 97804241112306240 61 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 22180477501 31833660710496 69 NB :=
  (chkN_sound [] sk_nil 2 22180477501 31833660710496 69 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 99568163501989 142933136590127040 69 NB :=
  (chkN_sound [] sk_nil 2 99568163501989 142933136590127040 69 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 1668832643023 2393610400187736 73 NB :=
  (chkN_sound [] sk_nil 2 1668832643023 2393610400187736 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 3 331051903 468142069272 25 NB :=
  (good_split (chkN_sound [(2, 12248920411, 17789398632336, 39), (2, 26320943651821, 38106764438740800, 45), (2, 15559439441, 22470819325056, 49), (2, 731293653727, 1056596650346904, 49), (2, 19532062277, 28088524156320, 61), (2, 1152391674343, 1657691067292152, 61), (2, 67991108786237, 97804241112306240, 61), (2, 22180477501, 31833660710496, 69), (2, 99568163501989, 142933136590127040, 69), (2, 1668832643023, 2393610400187736, 73)] (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 sk_nil)))))))))) 3 331051903 468142069272 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 331051903 468142069272 73 NB (by decide +kernel) rfl (by decide)))

private theorem near151 : Good 2 12784231338151 18325892285591664 75 NB :=
  (chkN_sound [] sk_nil 2 12784231338151 18325892285591664 75 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 13834990078273 19811775443882880 81 NB :=
  (chkN_sound [] sk_nil 2 13834990078273 19811775443882880 81 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 3 175126456687 247647193048536 25 NB :=
  (chkN_sound [(2, 12784231338151, 18325892285591664, 75), (2, 13834990078273, 19811775443882880, 81)] (sk_cons near151 (sk_cons near152 sk_nil)) 3 175126456687 247647193048536 25 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 1737752471 2499117393600 39 NB :=
  (chkN_sound [] sk_nil 2 1737752471 2499117393600 39 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 64296841427 92467391567760 39 NB :=
  (chkN_sound [] sk_nil 2 64296841427 92467391567760 39 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 88022375913563 126587860880436720 39 NB :=
  (chkN_sound [] sk_nil 2 88022375913563 126587860880436720 39 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 57670067 82711856880 43 NB :=
  (chkN_sound [] sk_nil 2 57670067 82711856880 43 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 96943382627 139040647606800 43 NB :=
  (chkN_sound [] sk_nil 2 96943382627 139040647606800 43 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 1475201 2112200640 45 NB :=
  (chkN_sound [] sk_nil 2 1475201 2112200640 45 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 2727646649 3907571184000 45 NB :=
  (chkN_sound [] sk_nil 2 2727646649 3907571184000 45 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 117288805907 168025608916560 45 NB :=
  (chkN_sound [] sk_nil 2 117288805907 168025608916560 45 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 75784163 108346291920 49 NB :=
  (chkN_sound [] sk_nil 2 75784163 108346291920 49 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 167407216067 239339263070160 49 NB :=
  (chkN_sound [] sk_nil 2 167407216067 239339263070160 49 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 369802540292003 528700434426202320 49 NB :=
  (chkN_sound [] sk_nil 2 369802540292003 528700434426202320 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near165 : Good 3 34307 48004560 31 NB :=
  (good_split (chkN_sound [(2, 1737752471, 2499117393600, 39), (2, 64296841427, 92467391567760, 39), (2, 88022375913563, 126587860880436720, 39), (2, 57670067, 82711856880, 43), (2, 96943382627, 139040647606800, 43), (2, 1475201, 2112200640, 45), (2, 2727646649, 3907571184000, 45), (2, 117288805907, 168025608916560, 45), (2, 75784163, 108346291920, 49), (2, 167407216067, 239339263070160, 49), (2, 369802540292003, 528700434426202320, 49)] (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 sk_nil))))))))))) 3 34307 48004560 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34307 48004560 49 NB (by decide +kernel) rfl (by decide)))

private theorem near166 : Good 2 1240644041 1778472938880 45 NB :=
  (chkN_sound [] sk_nil 2 1240644041 1778472938880 45 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 2293950831809 3290174936928000 45 NB :=
  (chkN_sound [] sk_nil 2 2293950831809 3290174936928000 45 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 98639885767787 141477562707743520 45 NB :=
  (chkN_sound [] sk_nil 2 98639885767787 141477562707743520 45 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 63734481083 91227577796640 49 NB :=
  (chkN_sound [] sk_nil 2 63734481083 91227577796640 49 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 140789468712347 201523659505074720 49 NB :=
  (chkN_sound [] sk_nil 2 140789468712347 201523659505074720 49 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 227657633331947 325065282204373920 55 NB :=
  (chkN_sound [] sk_nil 2 227657633331947 325065282204373920 55 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 100434462947 143126651740320 61 NB :=
  (chkN_sound [] sk_nil 2 100434462947 143126651740320 61 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 1933096529 2748549087360 69 NB :=
  (chkN_sound [] sk_nil 2 1933096529 2748549087360 69 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 8677670318681 12340985402246400 69 NB :=
  (chkN_sound [] sk_nil 2 8677670318681 12340985402246400 69 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 145443874667 206666639465760 73 NB :=
  (chkN_sound [] sk_nil 2 145443874667 206666639465760 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 3 28852187 40419839520 31 NB :=
  (good_split (chkN_sound [(2, 1240644041, 1778472938880, 45), (2, 2293950831809, 3290174936928000, 45), (2, 98639885767787, 141477562707743520, 45), (2, 63734481083, 91227577796640, 49), (2, 140789468712347, 201523659505074720, 49), (2, 227657633331947, 325065282204373920, 55), (2, 100434462947, 143126651740320, 61), (2, 1933096529, 2748549087360, 69), (2, 8677670318681, 12340985402246400, 69), (2, 145443874667, 206666639465760, 73)] (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 sk_nil)))))))))) 3 28852187 40419839520 31 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28852187 40419839520 73 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 3 836713423 1172176946232 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 836713423 1172176946232 31 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 836713423 1172176946232 43 NB (by decide +kernel) rfl (by decide)))

private theorem near178 : Good 2 174200572830193 249309152686103808 43 NB :=
  (chkN_sound [] sk_nil 2 174200572830193 249309152686103808 43 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 1576939 2253014016 45 NB :=
  (chkN_sound [] sk_nil 2 1576939 2253014016 45 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 67808377 96930807552 45 NB :=
  (chkN_sound [] sk_nil 2 67808377 96930807552 45 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 2915760211 4168075929600 45 NB :=
  (chkN_sound [] sk_nil 2 2915760211 4168075929600 45 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 125377689073 179227316177664 45 NB :=
  (chkN_sound [] sk_nil 2 125377689073 179227316177664 45 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 1723631 2457833472 49 NB :=
  (chkN_sound [] sk_nil 2 1723631 2457833472 49 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 81010657 115569378048 49 NB :=
  (chkN_sound [] sk_nil 2 81010657 115569378048 49 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 289367609713 411800832562944 55 NB :=
  (chkN_sound [] sk_nil 2 289367609713 411800832562944 55 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 2163707 3072291840 61 NB :=
  (chkN_sound [] sk_nil 2 2163707 3072291840 61 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 127658713 181316423424 61 NB :=
  (chkN_sound [] sk_nil 2 127658713 181316423424 61 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 7531864067 10697720186880 61 NB :=
  (chkN_sound [] sk_nil 2 7531864067 10697720186880 61 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 444379979953 631165542230784 61 NB :=
  (chkN_sound [] sk_nil 2 444379979953 631165542230784 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 3 36673 51204864 33 NB :=
  (good_split (chkN_sound [(2, 174200572830193, 249309152686103808, 43), (2, 1576939, 2253014016, 45), (2, 67808377, 96930807552, 45), (2, 2915760211, 4168075929600, 45), (2, 125377689073, 179227316177664, 45), (2, 1723631, 2457833472, 49), (2, 81010657, 115569378048, 49), (2, 289367609713, 411800832562944, 55), (2, 2163707, 3072291840, 61), (2, 127658713, 181316423424, 61), (2, 7531864067, 10697720186880, 61), (2, 444379979953, 631165542230784, 61)] (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 sk_nil)))))))))))) 3 36673 51204864 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36673 51204864 61 NB (by decide +kernel) rfl (by decide)))

private theorem near191 : Good 2 2511330367 3586262262552 49 NB :=
  (chkN_sound [] sk_nil 2 2511330367 3586262262552 49 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 3957420103 5626475264376 61 NB :=
  (chkN_sound [] sk_nil 2 3957420103 5626475264376 61 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 13775779378543 19585855732349016 61 NB :=
  (chkN_sound [] sk_nil 2 13775779378543 19585855732349016 61 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 76169821 108048663648 69 NB :=
  (chkN_sound [] sk_nil 2 76169821 108048663648 69 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 341926326469 485138499779520 69 NB :=
  (chkN_sound [] sk_nil 2 341926326469 485138499779520 69 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 22909063873423 32504281074178776 69 NB :=
  (chkN_sound [] sk_nil 2 22909063873423 32504281074178776 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near197 : Good 3 1136863 1588950936 33 NB :=
  (good_split (chkN_sound [(2, 2511330367, 3586262262552, 49), (2, 3957420103, 5626475264376, 61), (2, 13775779378543, 19585855732349016, 61), (2, 76169821, 108048663648, 69), (2, 341926326469, 485138499779520, 69), (2, 22909063873423, 32504281074178776, 69)] (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 sk_nil)))))) 3 1136863 1588950936 33 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1136863 1588950936 71 NB (by decide +kernel) rfl (by decide)))

private theorem near198 : Good 3 1092525343 1527033054360 33 NB :=
  (chkN_sound [] sk_nil 3 1092525343 1527033054360 33 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 3 43771 60805776 39 NB :=
  (chkN_sound [] sk_nil 3 43771 60805776 39 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 3 3035254341847 4219595362681224 39 NB :=
  (chkN_sound [] sk_nil 3 3035254341847 4219595362681224 39 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 3 1988623 2757061896 43 NB :=
  (chkN_sound [] sk_nil 3 1988623 2757061896 43 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 3 3342875263 4634688253560 43 NB :=
  (chkN_sound [] sk_nil 3 3342875263 4634688253560 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 4 1183 1600152 17 NB :=
  (good_split (chkN_sound [(3, 341887, 491246664, 19), (3, 98805343, 141999088632, 19), (3, 28554744127, 41037765417384, 19), (3, 22477, 32003040, 21), (3, 427063, 609657912, 21), (3, 8114197, 11585100480, 21), (3, 154169743, 220118509272, 21), (3, 55655277223, 79462813850232, 21), (3, 27209, 38403648, 25), (3, 14393561, 20353933440, 25), (3, 331051903, 468142069272, 25), (3, 175126456687, 247647193048536, 25)] (sk_cons near26 (sk_cons near49 (sk_cons near58 (sk_cons near79 (sk_cons near91 (sk_cons near102 (sk_cons near106 (sk_cons near111 (sk_cons near127 (sk_cons near139 (sk_cons near150 (sk_cons near153 sk_nil)))))))))))) 4 1183 1600152 17 25 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 34307, 48004560, 31), (3, 28852187, 40419839520, 31), (3, 836713423, 1172176946232, 31), (3, 36673, 51204864, 33), (3, 1136863, 1588950936, 33), (3, 1092525343, 1527033054360, 33), (3, 43771, 60805776, 39), (3, 3035254341847, 4219595362681224, 39), (3, 1988623, 2757061896, 43), (3, 3342875263, 4634688253560, 43)] (sk_cons near165 (sk_cons near176 (sk_cons near177 (sk_cons near190 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 sk_nil)))))))))) 4 1183 1600152 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1183 1600152 43 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near204 : Good 2 11831080079 17244195052752 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 11831080079 17244195052752 61 1781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 11831080079 17244195052752 1781 3333 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 11831080079 17244195052752 3333 4273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 11831080079 17244195052752 4273 5235 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 11831080079 17244195052752 5235 6171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11831080079 17244195052752 6171 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near205 : Good 2 207324299 301931684064 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 207324299 301931684064 63 1255 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 207324299 301931684064 1255 NB (by decide +kernel) rfl (by decide)))

private theorem near206 : Good 2 771453716579 1123789728086208 63 NB :=
  (chkN_sound [] sk_nil 2 771453716579 1123789728086208 63 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 248109407 360370074528 75 NB :=
  (chkN_sound [] sk_nil 2 248109407 360370074528 75 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 268501961 389589269760 81 NB :=
  (chkN_sound [] sk_nil 2 268501961 389589269760 81 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 1675720738601 2431816221841920 81 NB :=
  (chkN_sound [] sk_nil 2 1675720738601 2431816221841920 81 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 23414050751 33957574725456 85 NB :=
  (chkN_sound [] sk_nil 2 23414050751 33957574725456 85 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 26921570039 39012495500592 91 NB :=
  (chkN_sound [] sk_nil 2 26921570039 39012495500592 91 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 370464731 535685245920 111 NB :=
  (chkN_sound [] sk_nil 2 370464731 535685245920 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near213 : Good 3 3398759 4869865872 19 NB :=
  (good_split (chkN_sound [(2, 11831080079, 17244195052752, 61), (2, 207324299, 301931684064, 63), (2, 771453716579, 1123789728086208, 63), (2, 248109407, 360370074528, 75), (2, 268501961, 389589269760, 81), (2, 1675720738601, 2431816221841920, 81), (2, 23414050751, 33957574725456, 85), (2, 26921570039, 39012495500592, 91), (2, 370464731, 535685245920, 111)] (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 sk_nil))))))))) 3 3398759 4869865872 19 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3398759 4869865872 111 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near214 : Good 2 4102302113 5980195290816 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 73 1793 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 1793 3513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 3513 5233 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 5233 6641 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 6641 7605 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 7605 8557 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 8557 9497 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 9497 10461 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 10461 11421 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4102302113 5980195290816 11421 12373 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4102302113 5980195290816 12373 NB (by decide +kernel) rfl (by decide))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 2 4217859919 6146311826672 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 4217859919 6146311826672 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4217859919 6146311826672 1795 2507 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4217859919 6146311826672 2507 3205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4217859919 6146311826672 3205 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near216 : Good 2 307903774087 448763821614984 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 307903774087 448763821614984 75 1795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 307903774087 448763821614984 1795 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 2 4564533337 6644661434240 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 4564533337 6644661434240 81 1075 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4564533337 6644661434240 1075 NB (by decide +kernel) rfl (by decide)))

private theorem near218 : Good 2 398038862767 579165302261944 85 NB :=
  (chkN_sound [] sk_nil 2 398038862767 579165302261944 85 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 5142322367 7475244113520 91 NB :=
  (chkN_sound [] sk_nil 2 5142322367 7475244113520 91 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 457666690663 665379784371208 91 NB :=
  (chkN_sound [] sk_nil 2 457666690663 665379784371208 91 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 612976381927 889803224312664 105 NB :=
  (chkN_sound [] sk_nil 2 612976381927 889803224312664 105 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 6297900427 9136409472080 111 NB :=
  (chkN_sound [] sk_nil 2 6297900427 9136409472080 111 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 6529016039 9468642543792 115 NB :=
  (chkN_sound [] sk_nil 2 6529016039 9468642543792 115 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 83369005801991 120914565284223840 115 NB :=
  (chkN_sound [] sk_nil 2 83369005801991 120914565284223840 115 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 991543754383 1436326627278904 133 NB :=
  (chkN_sound [] sk_nil 2 991543754383 1436326627278904 133 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 7915709711 11462040974064 139 NB :=
  (chkN_sound [] sk_nil 2 7915709711 11462040974064 139 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 8609056547 12458740189200 151 NB :=
  (chkN_sound [] sk_nil 2 8609056547 12458740189200 151 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 8724614353 12624856725056 153 NB :=
  (chkN_sound [] sk_nil 2 8724614353 12624856725056 153 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 9071287771 13123206332624 159 NB :=
  (chkN_sound [] sk_nil 2 9071287771 13123206332624 159 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 1424192180047 2060426452489896 159 NB :=
  (chkN_sound [] sk_nil 2 1424192180047 2060426452489896 159 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 9417961189 13621555940192 165 NB :=
  (chkN_sound [] sk_nil 2 9417961189 13621555940192 165 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 1611395825767 2330365823255896 169 NB :=
  (chkN_sound [] sk_nil 2 1611395825767 2330365823255896 169 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 9995750219 14452138619472 175 NB :=
  (chkN_sound [] sk_nil 2 9995750219 14452138619472 175 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 1729264787887 2500303039436584 175 NB :=
  (chkN_sound [] sk_nil 2 1729264787887 2500303039436584 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near235 : Good 3 57778903 83058267928 19 NB :=
  (good_split (chkN_sound [(2, 4102302113, 5980195290816, 73), (2, 4217859919, 6146311826672, 75), (2, 307903774087, 448763821614984, 75), (2, 4564533337, 6644661434240, 81), (2, 398038862767, 579165302261944, 85), (2, 5142322367, 7475244113520, 91), (2, 457666690663, 665379784371208, 91), (2, 612976381927, 889803224312664, 105), (2, 6297900427, 9136409472080, 111), (2, 6529016039, 9468642543792, 115), (2, 83369005801991, 120914565284223840, 115)] (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 sk_nil))))))))))) 3 57778903 83058267928 19 115 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 991543754383, 1436326627278904, 133), (2, 7915709711, 11462040974064, 139), (2, 8609056547, 12458740189200, 151), (2, 8724614353, 12624856725056, 153), (2, 9071287771, 13123206332624, 159), (2, 1424192180047, 2060426452489896, 159), (2, 9417961189, 13621555940192, 165), (2, 1611395825767, 2330365823255896, 169), (2, 9995750219, 14452138619472, 175), (2, 1729264787887, 2500303039436584, 175)] (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 sk_nil)))))))))) 3 57778903 83058267928 115 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 57778903 83058267928 175 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near236 : Good 2 71703618623 104507321613120 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 71703618623 104507321613120 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 71703618623 104507321613120 1795 3251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 71703618623 104507321613120 3251 4233 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 71703618623 104507321613120 4233 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near237 : Good 2 77597066729 112980888230400 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 77597066729 112980888230400 81 1329 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 77597066729 112980888230400 1329 NB (by decide +kernel) rfl (by decide)))

private theorem near238 : Good 2 124744651577 180769421168640 129 NB :=
  (chkN_sound [] sk_nil 2 124744651577 180769421168640 129 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 16856243824511 24422231252103840 133 NB :=
  (chkN_sound [] sk_nil 2 16856243824511 24422231252103840 133 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 148318444001 214663687637760 153 NB :=
  (chkN_sound [] sk_nil 2 148318444001 214663687637760 153 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 154211892107 223137254255040 159 NB :=
  (chkN_sound [] sk_nil 2 154211892107 223137254255040 159 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 160105340213 231610820872320 165 NB :=
  (chkN_sound [] sk_nil 2 160105340213 231610820872320 165 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 27393729038039 39623809763504160 169 NB :=
  (chkN_sound [] sk_nil 2 27393729038039 39623809763504160 169 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 29397501394079 42513295979996640 175 NB :=
  (chkN_sound [] sk_nil 2 29397501394079 42513295979996640 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near245 : Good 3 982241351 1412261102880 19 NB :=
  (good_split (chkN_sound [(2, 71703618623, 104507321613120, 75), (2, 77597066729, 112980888230400, 81), (2, 124744651577, 180769421168640, 129), (2, 16856243824511, 24422231252103840, 133), (2, 148318444001, 214663687637760, 153), (2, 154211892107, 223137254255040, 159), (2, 160105340213, 231610820872320, 165), (2, 27393729038039, 39623809763504160, 169), (2, 29397501394079, 42513295979996640, 175)] (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 sk_nil))))))))) 3 982241351 1412261102880 19 181 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 982241351 1412261102880 181 NB (by decide +kernel) rfl (by decide)))

private theorem near246 : Good 2 1218961516591 1776644487982736 75 NB :=
  (chkN_sound [] sk_nil 2 1218961516591 1776644487982736 75 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 1319150134393 1920696743765120 81 NB :=
  (chkN_sound [] sk_nil 2 1319150134393 1920696743765120 81 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 1486131164063 2160783836735760 91 NB :=
  (chkN_sound [] sk_nil 2 1486131164063 2160783836735760 91 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 2120659076809 3073114790024192 129 NB :=
  (chkN_sound [] sk_nil 2 2120659076809 3073114790024192 129 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 2287640106479 3313201882994832 139 NB :=
  (chkN_sound [] sk_nil 2 2287640106479 3313201882994832 139 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 2488017342083 3601306394559600 151 NB :=
  (chkN_sound [] sk_nil 2 2488017342083 3601306394559600 151 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 2521413548017 3649323813153728 153 NB :=
  (chkN_sound [] sk_nil 2 2521413548017 3649323813153728 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near253 : Good 3 16698102967 24008709297064 19 NB :=
  (good_split (chkN_sound [(2, 1218961516591, 1776644487982736, 75), (2, 1319150134393, 1920696743765120, 81), (2, 1486131164063, 2160783836735760, 91), (2, 2120659076809, 3073114790024192, 129), (2, 2287640106479, 3313201882994832, 139), (2, 2488017342083, 3601306394559600, 151), (2, 2521413548017, 3649323813153728, 153)] (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 sk_nil))))))) 3 16698102967 24008709297064 19 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16698102967 24008709297064 153 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near254 : Good 2 163340359 238082331520 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 163340359 238082331520 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 163340359 238082331520 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 163340359 238082331520 3485 4185 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 163340359 238082331520 4185 4873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 163340359 238082331520 4873 5549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 163340359 238082331520 5549 6213 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 163340359 238082331520 6213 6901 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 163340359 238082331520 6901 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near255 : Good 2 178534811 259726179840 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 178534811 259726179840 49 831 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 178534811 259726179840 831 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near256 : Good 2 8391136117 12212541414560 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 8391136117 12212541414560 49 1071 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8391136117 12212541414560 1071 NB (by decide +kernel) rfl (by decide)))

private theorem near257 : Good 2 13222971853 19160216725280 61 NB :=
  (chkN_sound [] sk_nil 2 13222971853 19160216725280 61 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 46029165020293 66697039078424480 61 NB :=
  (chkN_sound [] sk_nil 2 46029165020293 66697039078424480 61 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 231715393 335479648960 63 NB :=
  (chkN_sound [] sk_nil 2 231715393 335479648960 63 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 862212977353 1248655253429120 63 NB :=
  (chkN_sound [] sk_nil 2 862212977353 1248655253429120 63 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 52594991618533 76167975870138400 63 NB :=
  (chkN_sound [] sk_nil 2 52594991618533 76167975870138400 63 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 254507071 367945421440 69 NB :=
  (chkN_sound [] sk_nil 2 254507071 367945421440 69 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 1142482241719 1652074942265600 69 NB :=
  (chkN_sound [] sk_nil 2 1142482241719 1652074942265600 69 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 76546310195173 110689026542757280 69 NB :=
  (chkN_sound [] sk_nil 2 76546310195173 110689026542757280 69 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 20242808677 29235428118240 75 NB :=
  (chkN_sound [] sk_nil 2 20242808677 29235428118240 75 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 300090427 432876966400 81 NB :=
  (chkN_sound [] sk_nil 2 300090427 432876966400 81 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 1872864354907 2702018024268800 81 NB :=
  (chkN_sound [] sk_nil 2 1872864354907 2702018024268800 81 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 338076557 486986587200 91 NB :=
  (chkN_sound [] sk_nil 2 338076557 486986587200 91 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 30088813573 43347217222880 91 NB :=
  (chkN_sound [] sk_nil 2 30088813573 43347217222880 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near270 : Good 3 3798613 5410962080 21 NB :=
  (good_split (chkN_sound [(2, 163340359, 238082331520, 45), (2, 178534811, 259726179840, 49), (2, 8391136117, 12212541414560, 49), (2, 13222971853, 19160216725280, 61), (2, 46029165020293, 66697039078424480, 61), (2, 231715393, 335479648960, 63), (2, 862212977353, 1248655253429120, 63), (2, 52594991618533, 76167975870138400, 63), (2, 254507071, 367945421440, 69), (2, 1142482241719, 1652074942265600, 69), (2, 76546310195173, 110689026542757280, 69)] (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 sk_nil))))))))))) 3 3798613 5410962080 21 69 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 20242808677, 29235428118240, 75), (2, 300090427, 432876966400, 81), (2, 1872864354907, 2702018024268800, 81), (2, 338076557, 486986587200, 91), (2, 30088813573, 43347217222880, 91)] (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 sk_nil))))) 3 3798613 5410962080 69 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3798613 5410962080 95 NB (by decide +kernel) rfl (by decide))))

private theorem near271 : Good 2 251236465207 365002128616584 61 NB :=
  (chkN_sound [] sk_nil 2 251236465207 365002128616584 61 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 4402592467 6390887312688 63 NB :=
  (chkN_sound [] sk_nil 2 4402592467 6390887312688 63 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 4835634349 7009360278432 69 NB :=
  (chkN_sound [] sk_nil 2 4835634349 7009360278432 69 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 363827354527 527042045641512 73 NB :=
  (chkN_sound [] sk_nil 2 363827354527 527042045641512 73 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 5268676231 7627833244176 75 NB :=
  (chkN_sound [] sk_nil 2 5268676231 7627833244176 75 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 384613364863 556934905652472 75 NB :=
  (chkN_sound [] sk_nil 2 384613364863 556934905652472 75 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 5701718113 8246306209920 81 NB :=
  (chkN_sound [] sk_nil 2 5701718113 8246306209920 81 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 35584422743233 51473443362320640 81 NB :=
  (chkN_sound [] sk_nil 2 35584422743233 51473443362320640 81 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 571687457887 825764488095864 91 NB :=
  (chkN_sound [] sk_nil 2 571687457887 825764488095864 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near280 : Good 3 72173647 103078827624 21 NB :=
  (good_split (chkN_sound [(2, 251236465207, 365002128616584, 61), (2, 4402592467, 6390887312688, 63), (2, 4835634349, 7009360278432, 69), (2, 363827354527, 527042045641512, 73), (2, 5268676231, 7627833244176, 75), (2, 384613364863, 556934905652472, 75), (2, 5701718113, 8246306209920, 81), (2, 35584422743233, 51473443362320640, 81), (2, 571687457887, 825764488095864, 91)] (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 sk_nil))))))))) 3 72173647 103078827624 21 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 72173647 103078827624 95 NB (by decide +kernel) rfl (by decide)))

private theorem near281 : Good 2 83649256873 121443632923520 63 NB :=
  (chkN_sound [] sk_nil 2 83649256873 121443632923520 63 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 91877052631 133196242561280 69 NB :=
  (chkN_sound [] sk_nil 2 91877052631 133196242561280 69 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 97362249803 141031315653120 73 NB :=
  (chkN_sound [] sk_nil 2 97362249803 141031315653120 73 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 6912719736013 10015182179644480 73 NB :=
  (chkN_sound [] sk_nil 2 6912719736013 10015182179644480 73 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 100104848389 144948852199040 75 NB :=
  (chkN_sound [] sk_nil 2 100104848389 144948852199040 75 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 7307653932397 10583224978802880 75 NB :=
  (chkN_sound [] sk_nil 2 7307653932397 10583224978802880 75 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 14548114199437 20984284508220480 105 NB :=
  (chkN_sound [] sk_nil 2 14548114199437 20984284508220480 105 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 149471622937 215464510025600 111 NB :=
  (chkN_sound [] sk_nil 2 149471622937 215464510025600 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near289 : Good 3 1371299293 1958768272960 21 NB :=
  (good_split (chkN_sound [(2, 83649256873, 121443632923520, 63), (2, 91877052631, 133196242561280, 69), (2, 97362249803, 141031315653120, 73), (2, 6912719736013, 10015182179644480, 73), (2, 100104848389, 144948852199040, 75), (2, 7307653932397, 10583224978802880, 75)] (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 sk_nil)))))) 3 1371299293 1958768272960 21 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 14548114199437, 20984284508220480, 105), (2, 149471622937, 215464510025600, 111)] (sk_cons near287 (sk_cons near288 sk_nil)) 3 1371299293 1958768272960 75 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1371299293 1958768272960 125 NB (by decide +kernel) rfl (by decide))))

private theorem near290 : Good 2 2058320238793 2977349418747520 81 NB :=
  (chkN_sound [] sk_nil 2 2058320238793 2977349418747520 81 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 2631523343267 3796120508903088 103 NB :=
  (chkN_sound [] sk_nil 2 2631523343267 3796120508903088 103 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 2839960835803 4093855450777840 111 NB :=
  (chkN_sound [] sk_nil 2 2839960835803 4093855450777840 111 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 3308945194009 4763759069996032 129 NB :=
  (chkN_sound [] sk_nil 2 3308945194009 4763759069996032 129 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 3569492059679 5135927747339472 139 NB :=
  (chkN_sound [] sk_nil 2 3569492059679 5135927747339472 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 3 26054686567 37216867734344 21 NB :=
  (good_split (chkN_sound [] sk_nil 3 26054686567 37216867734344 21 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 2058320238793, 2977349418747520, 81), (2, 2631523343267, 3796120508903088, 103), (2, 2839960835803, 4093855450777840, 111), (2, 3308945194009, 4763759069996032, 129), (2, 3569492059679, 5135927747339472, 139)] (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 sk_nil))))) 3 26054686567 37216867734344 67 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near296 : Good 2 142547951 207780943872 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 142547951 207780943872 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 142547951 207780943872 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 142547951 207780943872 3473 4413 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 142547951 207780943872 4413 5149 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 142547951 207780943872 5149 5873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 142547951 207780943872 5873 6609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 142547951 207780943872 6609 7333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 142547951 207780943872 7333 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near297 : Good 2 170137877 246739870848 39 NB :=
  (chkN_sound [] sk_nil 2 170137877 246739870848 39 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 7729777601 11187705196608 43 NB :=
  (chkN_sound [] sk_nil 2 7729777601 11187705196608 43 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 197727803 285698797824 45 NB :=
  (chkN_sound [] sk_nil 2 197727803 285698797824 45 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 8502295529 12291541460928 45 NB :=
  (chkN_sound [] sk_nil 2 8502295529 12291541460928 45 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 365598707747 528542775974400 45 NB :=
  (chkN_sound [] sk_nil 2 365598707747 528542775974400 45 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 15720744433121 22727345860053696 45 NB :=
  (chkN_sound [] sk_nil 2 15720744433121 22727345860053696 45 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 216121087 311671415808 49 NB :=
  (chkN_sound [] sk_nil 2 216121087 311671415808 49 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 10157691089 14655049697472 49 NB :=
  (chkN_sound [] sk_nil 2 10157691089 14655049697472 49 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 22438339615601 32373316453131456 49 NB :=
  (chkN_sound [] sk_nil 2 22438339615601 32373316453131456 49 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 1043731498901 1498386304114944 63 NB :=
  (chkN_sound [] sk_nil 2 1043731498901 1498386304114944 63 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 308087507 441534505728 69 NB :=
  (chkN_sound [] sk_nil 2 308087507 441534505728 69 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 1383004818923 1982489930718720 69 NB :=
  (chkN_sound [] sk_nil 2 1383004818923 1982489930718720 69 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 92661322867841 132826831851308736 69 NB :=
  (chkN_sound [] sk_nil 2 92661322867841 132826831851308736 69 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 23180136161 33199498938048 73 NB :=
  (chkN_sound [] sk_nil 2 23180136161 33199498938048 73 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 116851066387601 167359141653823680 73 NB :=
  (chkN_sound [] sk_nil 2 116851066387601 167359141653823680 73 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 335677433 480493432704 75 NB :=
  (chkN_sound [] sk_nil 2 335677433 480493432704 75 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 24504452609 35082513741888 75 NB :=
  (chkN_sound [] sk_nil 2 24504452609 35082513741888 75 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 363267359 519452359680 81 NB :=
  (chkN_sound [] sk_nil 2 363267359 519452359680 81 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 2267151587519 3242421629122560 81 NB :=
  (chkN_sound [] sk_nil 2 2267151587519 3242421629122560 81 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 179104975414001 256151315193836736 81 NB :=
  (chkN_sound [] sk_nil 2 179104975414001 256151315193836736 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near317 : Good 3 4598321 6493154496 25 NB :=
  (good_split (chkN_sound [(2, 142547951, 207780943872, 33), (2, 170137877, 246739870848, 39), (2, 7729777601, 11187705196608, 43), (2, 197727803, 285698797824, 45), (2, 8502295529, 12291541460928, 45), (2, 365598707747, 528542775974400, 45), (2, 15720744433121, 22727345860053696, 45), (2, 216121087, 311671415808, 49), (2, 10157691089, 14655049697472, 49), (2, 22438339615601, 32373316453131456, 49)] (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 sk_nil)))))))))) 3 4598321 6493154496 25 49 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1043731498901, 1498386304114944, 63), (2, 308087507, 441534505728, 69), (2, 1383004818923, 1982489930718720, 69), (2, 92661322867841, 132826831851308736, 69), (2, 23180136161, 33199498938048, 73), (2, 116851066387601, 167359141653823680, 73), (2, 335677433, 480493432704, 75), (2, 24504452609, 35082513741888, 75), (2, 363267359, 519452359680, 81), (2, 2267151587519, 3242421629122560, 81), (2, 179104975414001, 256151315193836736, 81)] (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 sk_nil))))))))))) 3 4598321 6493154496 49 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4598321 6493154496 81 NB (by decide +kernel) rfl (by decide))))

private theorem near318 : Good 2 90002936933 130772131549440 39 NB :=
  (chkN_sound [] sk_nil 2 90002936933 130772131549440 39 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 114328055023 165185850378240 49 NB :=
  (chkN_sound [] sk_nil 2 114328055023 165185850378240 49 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 5373418586081 7767176339660160 49 NB :=
  (chkN_sound [] sk_nil 2 5373418586081 7767176339660160 49 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 143518196731 206482312972800 61 NB :=
  (chkN_sound [] sk_nil 2 143518196731 206482312972800 61 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 8467573607129 12185897837278080 61 NB :=
  (chkN_sound [] sk_nil 2 8467573607129 12185897837278080 61 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 148383220349 213365056738560 63 NB :=
  (chkN_sound [] sk_nil 2 148383220349 213365056738560 63 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 162978291203 234013288035840 69 NB :=
  (chkN_sound [] sk_nil 2 162978291203 234013288035840 69 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 12262292029169 17595734437165440 73 NB :=
  (chkN_sound [] sk_nil 2 12262292029169 17595734437165440 73 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 177573362057 254661519333120 75 NB :=
  (chkN_sound [] sk_nil 2 177573362057 254661519333120 75 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 192168432911 275309750630400 81 NB :=
  (chkN_sound [] sk_nil 2 192168432911 275309750630400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near328 : Good 3 2432511809 3441371882880 25 NB :=
  (good_split (chkN_sound [(2, 90002936933, 130772131549440, 39), (2, 114328055023, 165185850378240, 49), (2, 5373418586081, 7767176339660160, 49), (2, 143518196731, 206482312972800, 61), (2, 8467573607129, 12185897837278080, 61), (2, 148383220349, 213365056738560, 63), (2, 162978291203, 234013288035840, 69), (2, 12262292029169, 17595734437165440, 73), (2, 177573362057, 254661519333120, 75), (2, 192168432911, 275309750630400, 81)] (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 sk_nil)))))))))) 3 2432511809 3441371882880 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2432511809 3441371882880 81 NB (by decide +kernel) rfl (by decide)))

private theorem near329 : Good 2 2070067549459 3007769306465072 39 NB :=
  (chkN_sound [] sk_nil 2 2070067549459 3007769306465072 39 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 4084187327311 5857234965221456 75 NB :=
  (chkN_sound [] sk_nil 2 4084187327311 5857234965221456 75 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 4419873956953 6332145908347520 81 NB :=
  (chkN_sound [] sk_nil 2 4419873956953 6332145908347520 81 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 4979351673023 7123664146890960 91 NB :=
  (chkN_sound [] sk_nil 2 4979351673023 7123664146890960 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near333 : Good 3 55947771607 79151823854344 25 NB :=
  (good_split (chkN_sound [(2, 2070067549459, 3007769306465072, 39), (2, 4084187327311, 5857234965221456, 75), (2, 4419873956953, 6332145908347520, 81), (2, 4979351673023, 7123664146890960, 91)] (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 sk_nil)))) 3 55947771607 79151823854344 25 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 55947771607 79151823854344 93 NB (by decide +kernel) rfl (by decide)))

private theorem near334 : Good 2 214521671 308424838560 39 NB :=
  (chkN_sound [] sk_nil 2 214521671 308424838560 39 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 10866166201163 15634063183049520 39 NB :=
  (chkN_sound [] sk_nil 2 10866166201163 15634063183049520 39 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 9746241323 13984631495760 43 NB :=
  (chkN_sound [] sk_nil 2 9746241323 13984631495760 43 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 16383431663963 23508506434983600 43 NB :=
  (chkN_sound [] sk_nil 2 16383431663963 23508506434983600 43 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 249308969 357123497280 45 NB :=
  (chkN_sound [] sk_nil 2 249308969 357123497280 45 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 10720285667 15364426826160 45 NB :=
  (chkN_sound [] sk_nil 2 10720285667 15364426826160 45 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 460972283681 660678469968000 45 NB :=
  (chkN_sound [] sk_nil 2 460972283681 660678469968000 45 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 19821808198283 28409182325067120 45 NB :=
  (chkN_sound [] sk_nil 2 19821808198283 28409182325067120 45 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 272500501 389589269760 49 NB :=
  (chkN_sound [] sk_nil 2 272500501 389589269760 49 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 12807523547 18318812121840 49 NB :=
  (chkN_sound [] sk_nil 2 12807523547 18318812121840 49 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 28291819515323 40466645566414320 49 NB :=
  (chkN_sound [] sk_nil 2 28291819515323 40466645566414320 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near345 : Good 3 5797883 8116443120 31 NB :=
  (good_split (chkN_sound [(2, 214521671, 308424838560, 39), (2, 10866166201163, 15634063183049520, 39), (2, 9746241323, 13984631495760, 43), (2, 16383431663963, 23508506434983600, 43), (2, 249308969, 357123497280, 45), (2, 10720285667, 15364426826160, 45), (2, 460972283681, 660678469968000, 45), (2, 19821808198283, 28409182325067120, 45), (2, 272500501, 389589269760, 49), (2, 12807523547, 18318812121840, 49), (2, 28291819515323, 40466645566414320, 49)] (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 sk_nil))))))))))) 3 5797883 8116443120 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5797883 8116443120 49 NB (by decide +kernel) rfl (by decide)))

private theorem near346 : Good 2 9015760245947 12936847387626720 45 NB :=
  (chkN_sound [] sk_nil 2 9015760245947 12936847387626720 45 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 229172921341 328034165137920 49 NB :=
  (chkN_sound [] sk_nil 2 229172921341 328034165137920 49 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 10771127303027 15424439806589280 49 NB :=
  (chkN_sound [] sk_nil 2 10771127303027 15424439806589280 49 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 287685156577 410042706422400 61 NB :=
  (chkN_sound [] sk_nil 2 287685156577 410042706422400 61 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 16973424238043 24199353724028640 61 NB :=
  (chkN_sound [] sk_nil 2 16973424238043 24199353724028640 61 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 297437195783 423710796636480 63 NB :=
  (chkN_sound [] sk_nil 2 297437195783 423710796636480 63 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 326693313401 464715067278720 69 NB :=
  (chkN_sound [] sk_nil 2 326693313401 464715067278720 69 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 24580014818723 34942472632295520 73 NB :=
  (chkN_sound [] sk_nil 2 24580014818723 34942472632295520 73 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 355949431019 505719337920960 75 NB :=
  (chkN_sound [] sk_nil 2 355949431019 505719337920960 75 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 25984308464387 36924345713337120 75 NB :=
  (chkN_sound [] sk_nil 2 25984308464387 36924345713337120 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near356 : Good 3 4876019603 6834045107040 31 NB :=
  (good_split (chkN_sound [(2, 9015760245947, 12936847387626720, 45), (2, 229172921341, 328034165137920, 49), (2, 10771127303027, 15424439806589280, 49), (2, 287685156577, 410042706422400, 61), (2, 16973424238043, 24199353724028640, 61), (2, 297437195783, 423710796636480, 63), (2, 326693313401, 464715067278720, 69), (2, 24580014818723, 34942472632295520, 73), (2, 355949431019, 505719337920960, 75), (2, 25984308464387, 36924345713337120, 75)] (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 sk_nil)))))))))) 3 4876019603 6834045107040 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4876019603 6834045107040 75 NB (by decide +kernel) rfl (by decide)))

private theorem near357 : Good 3 141404568487 198187578652264 31 NB :=
  (chkN_sound [] sk_nil 3 141404568487 198187578652264 31 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 266502691 380931730432 45 NB :=
  (chkN_sound [] sk_nil 2 266502691 380931730432 45 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 492763475659 704723701299200 45 NB :=
  (chkN_sound [] sk_nil 2 492763475659 704723701299200 45 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 21188829453337 30303127813404928 45 NB :=
  (chkN_sound [] sk_nil 2 21188829453337 30303127813404928 45 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 291293639 415561887744 49 NB :=
  (chkN_sound [] sk_nil 2 291293639 415561887744 49 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 13690801033 19540066263296 49 NB :=
  (chkN_sound [] sk_nil 2 13690801033 19540066263296 49 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 48903126041497 69625844591967488 55 NB :=
  (chkN_sound [] sk_nil 2 48903126041497 69625844591967488 55 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 365666483 519452359680 61 NB :=
  (chkN_sound [] sk_nil 2 365666483 519452359680 61 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 21574322497 30656346760448 61 NB :=
  (chkN_sound [] sk_nil 2 21574322497 30656346760448 61 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 1272885027323 1808733116405760 61 NB :=
  (chkN_sound [] sk_nil 2 1272885027323 1808733116405760 61 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 85812881061817 121868761392221440 63 NB :=
  (chkN_sound [] sk_nil 2 85812881061817 121868761392221440 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 3 6197737 8657539328 33 NB :=
  (good_split (chkN_sound [(2, 266502691, 380931730432, 45), (2, 492763475659, 704723701299200, 45), (2, 21188829453337, 30303127813404928, 45), (2, 291293639, 415561887744, 49), (2, 13690801033, 19540066263296, 49), (2, 48903126041497, 69625844591967488, 55), (2, 365666483, 519452359680, 61), (2, 21574322497, 30656346760448, 61), (2, 1272885027323, 1808733116405760, 61), (2, 85812881061817, 121868761392221440, 63)] (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 sk_nil)))))))))) 3 6197737 8657539328 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6197737 8657539328 63 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near369 : Good 3 192129847 268654267272 33 NB :=
  (good_split (chkN_sound [] sk_nil 3 192129847 268654267272 33 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 192129847 268654267272 51 NB (by decide +kernel) rfl (by decide)))

private theorem near370 : Good 3 7397299 10280827952 39 NB :=
  (chkN_sound [] sk_nil 3 7397299 10280827952 39 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 3 336077287 466154383192 43 NB :=
  (chkN_sound [] sk_nil 3 336077287 466154383192 43 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 3 8596861 11904116576 45 NB :=
  (chkN_sound [] sk_nil 3 8596861 11904116576 45 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 3 369665023 512147560872 45 NB :=
  (chkN_sound [] sk_nil 3 369665023 512147560872 45 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 3 15895595989 22022615665600 45 NB :=
  (chkN_sound [] sk_nil 3 15895595989 22022615665600 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near375 : Good 4 199927 270548104 17 NB :=
  (good_split (chkN_sound [(3, 3398759, 4869865872, 19), (3, 57778903, 83058267928, 19), (3, 982241351, 1412261102880, 19), (3, 16698102967, 24008709297064, 19), (3, 3798613, 5410962080, 21), (3, 72173647, 103078827624, 21), (3, 1371299293, 1958768272960, 21), (3, 26054686567, 37216867734344, 21), (3, 4598321, 6493154496, 25), (3, 2432511809, 3441371882880, 25), (3, 55947771607, 79151823854344, 25)] (sk_cons near213 (sk_cons near235 (sk_cons near245 (sk_cons near253 (sk_cons near270 (sk_cons near280 (sk_cons near289 (sk_cons near295 (sk_cons near317 (sk_cons near328 (sk_cons near333 sk_nil))))))))))) 4 199927 270548104 17 25 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 5797883, 8116443120, 31), (3, 4876019603, 6834045107040, 31), (3, 141404568487, 198187578652264, 31), (3, 6197737, 8657539328, 33), (3, 192129847, 268654267272, 33), (3, 7397299, 10280827952, 39), (3, 336077287, 466154383192, 43), (3, 8596861, 11904116576, 45), (3, 369665023, 512147560872, 45), (3, 15895595989, 22022615665600, 45)] (sk_cons near345 (sk_cons near356 (sk_cons near357 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 sk_nil)))))))))) 4 199927 270548104 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 199927 270548104 45 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near376 : Good 2 35037806531 51026591223072 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 35037806531 51026591223072 63 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35037806531 51026591223072 1389 NB (by decide +kernel) rfl (by decide)))

private theorem near377 : Good 2 41930489783 60902705653344 75 NB :=
  (chkN_sound [] sk_nil 2 41930489783 60902705653344 75 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 45376831409 65840762868480 81 NB :=
  (chkN_sound [] sk_nil 2 45376831409 65840762868480 81 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 3956974576919 5738845493523888 85 NB :=
  (chkN_sound [] sk_nil 2 3956974576919 5738845493523888 85 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 4549745336591 6593129391742416 91 NB :=
  (chkN_sound [] sk_nil 2 4549745336591 6593129391742416 91 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 5859355154471 8479467247924368 103 NB :=
  (chkN_sound [] sk_nil 2 5859355154471 8479467247924368 103 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 62608539539 90531048944160 111 NB :=
  (chkN_sound [] sk_nil 2 62608539539 90531048944160 111 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 72947564417 105345220589568 129 NB :=
  (chkN_sound [] sk_nil 2 72947564417 105345220589568 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 3 574390271 823009535856 19 NB :=
  (good_split (chkN_sound [(2, 35037806531, 51026591223072, 63), (2, 41930489783, 60902705653344, 75), (2, 45376831409, 65840762868480, 81), (2, 3956974576919, 5738845493523888, 85), (2, 4549745336591, 6593129391742416, 91), (2, 5859355154471, 8479467247924368, 103), (2, 62608539539, 90531048944160, 111), (2, 72947564417, 105345220589568, 129)] (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 sk_nil)))))))) 3 574390271 823009535856 19 131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 574390271 823009535856 131 NB (by decide +kernel) rfl (by decide)))

private theorem near385 : Good 2 693289057097 1010655710031168 73 NB :=
  (chkN_sound [] sk_nil 2 693289057097 1010655710031168 73 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 712818326311 1038729479754256 75 NB :=
  (chkN_sound [] sk_nil 2 712818326311 1038729479754256 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near387 : Good 2 771406133953 1122950788923520 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 771406133953 1122950788923520 81 1093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 771406133953 1122950788923520 1093 NB (by decide +kernel) rfl (by decide)))

private theorem near388 : Good 2 1064345172163 1544057334769840 111 NB :=
  (chkN_sound [] sk_nil 2 1064345172163 1544057334769840 111 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 1240108595089 1796721262277632 129 NB :=
  (chkN_sound [] sk_nil 2 1240108595089 1796721262277632 129 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 1279167133517 1852868801723808 133 NB :=
  (chkN_sound [] sk_nil 2 1279167133517 1852868801723808 133 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 1747869594653 2526639275077920 181 NB :=
  (chkN_sound [] sk_nil 2 1747869594653 2526639275077920 181 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 1884574479151 2723155663139536 195 NB :=
  (chkN_sound [] sk_nil 2 1884574479151 2723155663139536 195 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 1923633017579 2779303202585712 199 NB :=
  (chkN_sound [] sk_nil 2 1923633017579 2779303202585712 199 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 1943162286793 2807376972308800 201 NB :=
  (chkN_sound [] sk_nil 2 1943162286793 2807376972308800 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near395 : Good 3 9764634607 14036884861544 19 NB :=
  (good_split (chkN_sound [(2, 693289057097, 1010655710031168, 73), (2, 712818326311, 1038729479754256, 75), (2, 771406133953, 1122950788923520, 81), (2, 1064345172163, 1544057334769840, 111), (2, 1240108595089, 1796721262277632, 129), (2, 1279167133517, 1852868801723808, 133)] (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 sk_nil)))))) 3 9764634607 14036884861544 19 135 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1747869594653, 2526639275077920, 181), (2, 1884574479151, 2723155663139536, 195), (2, 1923633017579, 2779303202585712, 199), (2, 1943162286793, 2807376972308800, 201)] (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 sk_nil)))) 3 9764634607 14036884861544 135 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9764634607 14036884861544 201 NB (by decide +kernel) rfl (by decide))))

private theorem near396 : Good 3 165998788319 238672765398240 19 NB :=
  (chkN_sound [] sk_nil 3 165998788319 238672765398240 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 2 27604520671 40236021752960 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 27604520671 40236021752960 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27604520671 40236021752960 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27604520671 40236021752960 3485 4197 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27604520671 40236021752960 4197 4885 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27604520671 40236021752960 4885 5569 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27604520671 40236021752960 5569 6233 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27604520671 40236021752960 6233 6919 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27604520671 40236021752960 6919 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near398 : Good 2 30172383059 43893841912320 49 NB :=
  (chkN_sound [] sk_nil 2 30172383059 43893841912320 49 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 1418102003773 2063925024918880 49 NB :=
  (chkN_sound [] sk_nil 2 1418102003773 2063925024918880 49 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 39159901417 56696212470080 63 NB :=
  (chkN_sound [] sk_nil 2 39159901417 56696212470080 63 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 43011694999 62182942709120 69 NB :=
  (chkN_sound [] sk_nil 2 43011694999 62182942709120 69 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 3236148574477 4675608618701920 73 NB :=
  (chkN_sound [] sk_nil 2 3236148574477 4675608618701920 73 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 46863488581 67669672948160 75 NB :=
  (chkN_sound [] sk_nil 2 46863488581 67669672948160 75 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 3421034666413 4940800580255520 75 NB :=
  (chkN_sound [] sk_nil 2 3421034666413 4940800580255520 75 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 50715282163 73156403187200 81 NB :=
  (chkN_sound [] sk_nil 2 50715282163 73156403187200 81 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 57134938133 82300953585600 91 NB :=
  (chkN_sound [] sk_nil 2 57134938133 82300953585600 91 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 5085009493837 7325699324158240 91 NB :=
  (chkN_sound [] sk_nil 2 5085009493837 7325699324158240 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 3 641965597 914455039840 21 NB :=
  (good_split (chkN_sound [(2, 27604520671, 40236021752960, 45), (2, 30172383059, 43893841912320, 49), (2, 1418102003773, 2063925024918880, 49), (2, 39159901417, 56696212470080, 63), (2, 43011694999, 62182942709120, 69), (2, 3236148574477, 4675608618701920, 73), (2, 46863488581, 67669672948160, 75), (2, 3421034666413, 4940800580255520, 75), (2, 50715282163, 73156403187200, 81), (2, 57134938133, 82300953585600, 91), (2, 5085009493837, 7325699324158240, 91)] (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 sk_nil))))))))))) 3 641965597 914455039840 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 641965597 914455039840 91 NB (by decide +kernel) rfl (by decide)))

private theorem near409 : Good 2 817222204981 1184585058608736 69 NB :=
  (chkN_sound [] sk_nil 2 817222204981 1184585058608736 69 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 890406283039 1289107269662448 75 NB :=
  (chkN_sound [] sk_nil 2 890406283039 1289107269662448 75 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 963590361097 1393629480716160 81 NB :=
  (chkN_sound [] sk_nil 2 963590361097 1393629480716160 81 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 96615180382903 139554572125214472 91 NB :=
  (chkN_sound [] sk_nil 2 96615180382903 139554572125214472 91 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 114764831741287 165615443414606664 99 NB :=
  (chkN_sound [] sk_nil 2 114764831741287 165615443414606664 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 3 12197346343 17420368508952 21 NB :=
  (good_split (chkN_sound [(2, 817222204981, 1184585058608736, 69), (2, 890406283039, 1289107269662448, 75), (2, 963590361097, 1393629480716160, 81), (2, 96615180382903, 139554572125214472, 91), (2, 114764831741287, 165615443414606664, 99)] (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 sk_nil))))) 3 12197346343 17420368508952 21 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12197346343 17420368508952 99 NB (by decide +kernel) rfl (by decide)))

private theorem near415 : Good 2 16917719377741 24496421607233920 75 NB :=
  (chkN_sound [] sk_nil 2 16917719377741 24496421607233920 75 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 18308216860843 26482617953766400 81 NB :=
  (chkN_sound [] sk_nil 2 18308216860843 26482617953766400 81 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 23406707632217 33765337891052160 103 NB :=
  (chkN_sound [] sk_nil 2 23406707632217 33765337891052160 103 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 25260704276353 36413599686428800 111 NB :=
  (chkN_sound [] sk_nil 2 25260704276353 36413599686428800 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near419 : Good 3 231749580517 331032724422080 21 NB :=
  (good_split (chkN_sound [(2, 16917719377741, 24496421607233920, 75), (2, 18308216860843, 26482617953766400, 81), (2, 23406707632217, 33765337891052160, 103), (2, 25260704276353, 36413599686428800, 111)] (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 sk_nil)))) 3 231749580517 331032724422080 21 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 231749580517 331032724422080 113 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 2 24090603719 35115073529856 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 24090603719 35115073529856 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24090603719 35115073529856 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24090603719 35115073529856 3473 4437 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24090603719 35115073529856 4437 5169 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24090603719 35115073529856 5169 5899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24090603719 35115073529856 5899 6635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24090603719 35115073529856 6635 7359 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24090603719 35115073529856 7359 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near421 : Good 2 33415998707 48283226103552 45 NB :=
  (chkN_sound [] sk_nil 2 33415998707 48283226103552 45 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 61786181609243 89323968291571200 45 NB :=
  (chkN_sound [] sk_nil 2 61786181609243 89323968291571200 45 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 36524463703 52672610294784 49 NB :=
  (chkN_sound [] sk_nil 2 36524463703 52672610294784 49 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 1716649794041 2476710029902656 49 NB :=
  (chkN_sound [] sk_nil 2 1716649794041 2476710029902656 49 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 45849858691 65840762868480 61 NB :=
  (chkN_sound [] sk_nil 2 45849858691 65840762868480 61 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 2705141662769 3885702355288128 61 NB :=
  (chkN_sound [] sk_nil 2 2705141662769 3885702355288128 61 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 159603358103371 229257536308047360 61 NB :=
  (chkN_sound [] sk_nil 2 159603358103371 229257536308047360 61 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 47404091189 68035454964096 63 NB :=
  (chkN_sound [] sk_nil 2 47404091189 68035454964096 63 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 176390623314269 253227963376365312 63 NB :=
  (chkN_sound [] sk_nil 2 176390623314269 253227963376365312 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near430 : Good 3 777116249 1097346047808 25 NB :=
  (good_split (chkN_sound [(2, 24090603719, 35115073529856, 33), (2, 33415998707, 48283226103552, 45), (2, 61786181609243, 89323968291571200, 45), (2, 36524463703, 52672610294784, 49), (2, 1716649794041, 2476710029902656, 49), (2, 45849858691, 65840762868480, 61), (2, 2705141662769, 3885702355288128, 61), (2, 159603358103371, 229257536308047360, 61), (2, 47404091189, 68035454964096, 63), (2, 176390623314269, 253227963376365312, 63)] (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 sk_nil)))))))))) 3 777116249 1097346047808 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 777116249 1097346047808 63 NB (by decide +kernel) rfl (by decide)))

private theorem near431 : Good 3 411094495721 581593405338240 25 NB :=
  (chkN_sound [] sk_nil 3 411094495721 581593405338240 25 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 42133215761 60354032629440 45 NB :=
  (chkN_sound [] sk_nil 2 42133215761 60354032629440 45 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 77904315942089 111654960364464000 45 NB :=
  (chkN_sound [] sk_nil 2 77904315942089 111654960364464000 45 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 46052584669 65840762868480 49 NB :=
  (chkN_sound [] sk_nil 2 46052584669 65840762868480 49 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 2164471479443 3095887537378320 49 NB :=
  (chkN_sound [] sk_nil 2 2164471479443 3095887537378320 49 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 57810691393 82300953585600 61 NB :=
  (chkN_sound [] sk_nil 2 57810691393 82300953585600 61 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 3410830792187 4857127944110160 61 NB :=
  (chkN_sound [] sk_nil 2 3410830792187 4857127944110160 61 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 201239016739033 286571920385059200 61 NB :=
  (chkN_sound [] sk_nil 2 201239016739033 286571920385059200 61 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 59770375847 85044318705120 63 NB :=
  (chkN_sound [] sk_nil 2 59770375847 85044318705120 63 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 222405568526687 316534954220456640 63 NB :=
  (chkN_sound [] sk_nil 2 222405568526687 316534954220456640 63 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 65649429209 93274414063680 69 NB :=
  (chkN_sound [] sk_nil 2 65649429209 93274414063680 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near442 : Good 3 979842227 1371682559760 31 NB :=
  (good_split (chkN_sound [(2, 42133215761, 60354032629440, 45), (2, 77904315942089, 111654960364464000, 45), (2, 46052584669, 65840762868480, 49), (2, 2164471479443, 3095887537378320, 49), (2, 57810691393, 82300953585600, 61), (2, 3410830792187, 4857127944110160, 61), (2, 201239016739033, 286571920385059200, 61), (2, 59770375847, 85044318705120, 63), (2, 222405568526687, 316534954220456640, 63), (2, 65649429209, 93274414063680, 69)] (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 sk_nil)))))))))) 3 979842227 1371682559760 31 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 979842227 1371682559760 69 NB (by decide +kernel) rfl (by decide)))

private theorem near443 : Good 3 824047312907 1154956715317920 31 NB :=
  (chkN_sound [] sk_nil 3 824047312907 1154956715317920 31 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 61797635627 87787683824640 61 NB :=
  (chkN_sound [] sk_nil 2 61797635627 87787683824640 61 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 215117569617587 305676715077396480 61 NB :=
  (chkN_sound [] sk_nil 2 215117569617587 305676715077396480 61 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 70176976051 99492708334592 69 NB :=
  (chkN_sound [] sk_nil 2 70176976051 99492708334592 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near447 : Good 3 1047417553 1463128063744 33 NB :=
  (good_split (chkN_sound [(2, 61797635627, 87787683824640, 61), (2, 215117569617587, 305676715077396480, 61), (2, 70176976051, 99492708334592, 69)] (sk_cons near444 (sk_cons near445 (sk_cons near446 sk_nil))) 3 1047417553 1463128063744 33 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1047417553 1463128063744 69 NB (by decide +kernel) rfl (by decide)))

private theorem near448 : Good 3 32469944143 45402692728056 33 NB :=
  (chkN_sound [] sk_nil 3 32469944143 45402692728056 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near449 : Good 4 33787663 45722751992 17 NB :=
  (good_split (chkN_sound [(3, 574390271, 823009535856, 19), (3, 9764634607, 14036884861544, 19), (3, 165998788319, 238672765398240, 19), (3, 641965597, 914455039840, 21), (3, 12197346343, 17420368508952, 21), (3, 231749580517, 331032724422080, 21), (3, 777116249, 1097346047808, 25), (3, 411094495721, 581593405338240, 25), (3, 979842227, 1371682559760, 31), (3, 824047312907, 1154956715317920, 31)] (sk_cons near384 (sk_cons near395 (sk_cons near396 (sk_cons near408 (sk_cons near414 (sk_cons near419 (sk_cons near430 (sk_cons near431 (sk_cons near442 (sk_cons near443 sk_nil)))))))))) 4 33787663 45722751992 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 1047417553, 1463128063744, 33), (3, 32469944143, 45402692728056, 33)] (sk_cons near447 (sk_cons near448 sk_nil)) 4 33787663 45722751992 31 NB (by decide +kernel) rfl (by decide)))

private theorem near450 : Good 3 108492185893 154542904181280 21 NB :=
  (chkN_sound [] sk_nil 3 108492185893 154542904181280 21 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 4 5710115047 7727145209064 17 NB :=
  (chkN_sound [(3, 108492185893, 154542904181280, 21)] (sk_cons near450 sk_nil) 4 5710115047 7727145209064 17 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 4 965009442943 1305887540454232 17 NB :=
  (chkN_sound [] sk_nil 4 965009442943 1305887540454232 17 NB (by decide +kernel) rfl (by decide))


private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩


private theorem cover0 : LGh 3 1547 2203488 19 0 :=
  lchk_sound [] lsk_nil
    3 1547 2203488 19 0 (by decide +kernel) rfl (by decide)

private theorem cover1 : LGh 4 91 122416 17 0 :=
  lchk_sound [(3, 1547, 2203488, 19)] (lsk_cons cover0 lsk_nil)
    4 91 122416 17 0 (by decide +kernel) rfl (by decide)

private theorem cover2 : LGh 4 1183 1600152 17 0 :=
  lchk_sound [] lsk_nil
    4 1183 1600152 17 0 (by decide +kernel) rfl (by decide)

private theorem cover3 : LGh 4 15379 20810720 17 0 :=
  lchk_sound [] lsk_nil
    4 15379 20810720 17 0 (by decide +kernel) rfl (by decide)

private theorem cover4 : LGh 4 199927 270548104 17 0 :=
  lchk_sound [] lsk_nil
    4 199927 270548104 17 0 (by decide +kernel) rfl (by decide)

private theorem cover5 : LGh 4 2599051 3517134096 17 0 :=
  lchk_sound [] lsk_nil
    4 2599051 3517134096 17 0 (by decide +kernel) rfl (by decide)

private theorem cover6 : LGh 4 33787663 45722751992 17 0 :=
  lchk_sound [] lsk_nil
    4 33787663 45722751992 17 0 (by decide +kernel) rfl (by decide)

private theorem cover7 : LGh 4 439239619 594395784640 17 0 :=
  lchk_sound [] lsk_nil
    4 439239619 594395784640 17 0 (by decide +kernel) rfl (by decide)

private theorem cover8 : LGh 4 5710115047 7727145209064 17 0 :=
  lchk_sound [] lsk_nil
    4 5710115047 7727145209064 17 0 (by decide +kernel) rfl (by decide)

private theorem cover9 : LGh 4 74231495611 100452887726576 17 0 :=
  lchk_sound [] lsk_nil
    4 74231495611 100452887726576 17 0 (by decide +kernel) rfl (by decide)

private theorem cover10 : LGh 4 965009442943 1305887540454232 17 0 :=
  lchk_sound [] lsk_nil
    4 965009442943 1305887540454232 17 0 (by decide +kernel) rfl (by decide)

private theorem cover11 : LGh 4 12545122758259 16976538025913760 17 0 :=
  lchk_sound [] lsk_nil
    4 12545122758259 16976538025913760 17 0 (by decide +kernel) rfl (by decide)

private theorem seed1 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 1 * 13 ^ b) * 17 ^ 4 < NB) : Seed 1 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 1 * 13 ^ 12) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 91) (s := 122416) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover1
  · exact seed_of_checks (u := 1183) (s := 1600152) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near203 cover2
  · exact seed_of_checks (u := 15379) (s := 20810720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover3
  · exact seed_of_checks (u := 199927) (s := 270548104) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near375 cover4
  · exact seed_of_checks (u := 2599051) (s := 3517134096) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover5
  · exact seed_of_checks (u := 33787663) (s := 45722751992) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near449 cover6
  · exact seed_of_checks (u := 439239619) (s := 594395784640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover7
  · exact seed_of_checks (u := 5710115047) (s := 7727145209064) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near451 cover8
  · exact seed_of_checks (u := 74231495611) (s := 100452887726576) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover9
  · exact seed_of_checks (u := 965009442943) (s := 1305887540454232) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near452 cover10
  · exact seed_of_checks (u := 12545122758259) (s := 16976538025913760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover11

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 729 * (7 ^ a * 13 ^ b) := by
  rw [show 729 * (7 ^ a * 13 ^ b) = 3 ^ 6 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma6 (a b : ℕ) :
    ∑ d ∈ (729 * (7 ^ a * 13 ^ b)).divisors, d = 1093 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 729 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 729) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (729 : ℕ) = 3 ^ 6 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haeq : a = 1)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have h2457 : 2457 ∣ 729 * (7 ^ a * 13 ^ b) :=
    (base_dvd ha hb).trans ⟨27, by ring⟩
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by decide)) (Nat.Coprime.pow_left b (by decide))
  have hcov : Cov (729 * (7 ^ a * 13 ^ b)) := by
    rw [Nat.mul_comm 729]
    exact cov3 ha hb 3
  have small : 729 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 729 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      729 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  subst a
  obtain ⟨hg, hl⟩ := seed1 hb small
  exact core_gen hu0 (sigma6 1 b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd6

open Odd6

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro _ _ xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, haeq⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 6 := (he3_eq rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ha hb (haeq rfl).symm hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

