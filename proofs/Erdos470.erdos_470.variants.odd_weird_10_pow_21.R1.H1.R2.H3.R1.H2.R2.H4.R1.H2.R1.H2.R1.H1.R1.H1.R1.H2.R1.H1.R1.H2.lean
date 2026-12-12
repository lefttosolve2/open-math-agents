import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,6,true),(7,3,true),(13,2,true),(31,1,false)] 33 3 (10^21) →     closes [(3,6,true),(7,3,true),(13,1,false)] 17 4 (10^21)

/-
For each of the 9 possible exponents of 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, by complementing a set summing to the excess.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 729 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 1367 = 729 + 29 * 22.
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

private def okL (x : ℕ) : Bool := Nat.blt (21141 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 21141 * x * x ≤ 21141 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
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

private lemma invBound {u s q e : ℕ} (h : 1367 * u ≤ s) : 1367 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 1367 * (u * q ^ e) = (1367 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 1367 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 21141 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 29 * u ≤ q := by omega
      have h1 : 21141 * u * u ≤ 729 * (u * T) := by
        calc 21141 * u * u = 729 * u * (29 * u) := by ring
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
    (hq : q.Prime) (hinv : 1367 * u ≤ s)
    (hnext : ∀ u' s', 1367 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 1367 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  1367 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 1367 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 1367 * u' ≤ s' → next u' s' (q + 2) = true →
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
    (hs : 1093 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 1367 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    729 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 729 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 318296797 464044080000 291 NB :=
  (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 291 2011 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 2011 3731 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 3731 5451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 5451 7171 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 7171 8891 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 8891 10611 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 10611 12331 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 12331 14051 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 14051 14919 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 14919 15673 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 15673 16457 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 16457 17241 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 17241 18003 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 18003 18763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 18763 19543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 19543 20315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 20315 21063 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 21063 21843 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 21843 22615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 22615 23379 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 23379 24163 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 24163 24933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 24933 25701 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 25701 26473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 26473 27243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 318296797 464044080000 27243 28011 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 318296797 464044080000 28011 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 94551770677 137841893736000 295 NB :=
  (good_split (chkN_sound [] sk_nil 2 94551770677 137841893736000 295 2015 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 94551770677 137841893736000 2015 3735 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 94551770677 137841893736000 3735 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 103803303877 151305572664000 309 NB :=
  (good_split (chkN_sound [] sk_nil 2 103803303877 151305572664000 309 2029 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 103803303877 151305572664000 2029 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 344729749 502447728000 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 344729749 502447728000 315 2035 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 502447728000 2035 3311 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 502447728000 3311 4035 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 502447728000 4035 4783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 344729749 502447728000 4783 5515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 344729749 502447728000 5515 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 107900411437 157267739016000 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 107900411437 157267739016000 315 2035 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 107900411437 157267739016000 2035 3443 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 107900411437 157267739016000 3443 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near5 : Good 2 349135241 508848336000 319 NB :=
  (good_split (chkN_sound [] sk_nil 2 349135241 508848336000 319 2039 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 508848336000 2039 3279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 508848336000 3279 4243 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 349135241 508848336000 4243 5207 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 349135241 508848336000 5207 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 114905143717 167460707256000 325 NB :=
  (good_split (chkN_sound [] sk_nil 2 114905143717 167460707256000 325 2045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 114905143717 167460707256000 2045 2973 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 114905143717 167460707256000 2973 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near7 : Good 2 364554463 531250464000 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 364554463 531250464000 333 2013 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 531250464000 2013 2749 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 531250464000 2749 3473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 364554463 531250464000 3473 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near8 : Good 2 125081830237 182268513864000 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 125081830237 182268513864000 339 1951 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 125081830237 182268513864000 1951 2927 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 125081830237 182268513864000 2927 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 2 382176431 556852896000 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 382176431 556852896000 349 1845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 556852896000 1845 2811 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 382176431 556852896000 2811 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 2 388784669 566453808000 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 388784669 566453808000 355 1761 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 566453808000 1761 2733 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 388784669 566453808000 2733 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near11 : Good 2 397595653 579255024000 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 397595653 579255024000 363 1543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 579255024000 1543 2279 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 397595653 579255024000 2279 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near12 : Good 2 404203891 588855936000 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 404203891 588855936000 369 1489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 588855936000 1489 2225 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 404203891 588855936000 2225 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 2 410812129 598456848000 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 410812129 598456848000 375 1449 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 410812129 598456848000 1449 2173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 410812129 598456848000 2173 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 2 158202319093 230455491192000 381 NB :=
  (good_split (chkN_sound [] sk_nil 2 158202319093 230455491192000 381 1659 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 158202319093 230455491192000 1659 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near15 : Good 2 421825859 614458368000 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 421825859 614458368000 385 1539 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 421825859 614458368000 1539 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near16 : Good 2 161559303997 235339155096000 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 161559303997 235339155096000 385 1519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 161559303997 235339155096000 1519 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near17 : Good 2 437245081 636860496000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 437245081 636860496000 399 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 437245081 636860496000 1323 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near18 : Good 2 173586297157 252835217064000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 173586297157 252835217064000 399 1603 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 173586297157 252835217064000 1603 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near19 : Good 2 441650573 643261104000 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 441650573 643261104000 403 1463 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 441650573 643261104000 1463 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 2 450461557 656062320000 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 450461557 656062320000 411 1293 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 450461557 656062320000 1293 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 2 184238776813 268331089032000 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 184238776813 268331089032000 411 1591 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 184238776813 268331089032000 1591 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 2 463678033 675264144000 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 463678033 675264144000 423 1255 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 463678033 675264144000 1255 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 2 195208451893 284287804776000 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 195208451893 284287804776000 423 1567 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 195208451893 284287804776000 1567 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 2 206495322397 300705364296000 435 NB :=
  (good_split (chkN_sound [] sk_nil 2 206495322397 300705364296000 435 1555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 206495322397 300705364296000 1555 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 2 481300001 700866576000 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 481300001 700866576000 439 1391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 481300001 700866576000 1391 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 2 210328100437 306280293864000 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 210328100437 306280293864000 439 1403 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 210328100437 306280293864000 1403 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near27 : Good 2 483502747 704066880000 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 483502747 704066880000 441 1215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 483502747 704066880000 1215 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 2 212257705933 309086960472000 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 212257705933 309086960472000 441 1551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 212257705933 309086960472000 1551 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near29 : Good 2 487908239 710467488000 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 487908239 710467488000 445 1375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 487908239 710467488000 1375 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 2 222037898173 323312311752000 451 NB :=
  (good_split (chkN_sound [] sk_nil 2 222037898173 323312311752000 451 1379 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 222037898173 323312311752000 1379 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near31 : Good 2 503327461 732869616000 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 503327461 732869616000 459 1183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 503327461 732869616000 1183 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 2 234064891333 340805173416000 463 NB :=
  (good_split (chkN_sound [] sk_nil 2 234064891333 340805173416000 463 1365 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 234064891333 340805173416000 1365 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 2 509935699 742470528000 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 509935699 742470528000 465 1173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 509935699 742470528000 1173 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 2 527557667 768072960000 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 527557667 768072960000 481 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 527557667 768072960000 1323 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 2 252700122493 367908547992000 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 252700122493 367908547992000 481 1363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 252700122493 367908547992000 1363 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 2 536368651 780874176000 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 536368651 780874176000 489 1129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 536368651 780874176000 1129 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near37 : Good 2 540774143 787274784000 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 540774143 787274784000 493 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 540774143 787274784000 1323 NB (by decide +kernel) rfl (by decide)))

private theorem near38 : Good 2 265520104213 386553519096000 493 NB :=
  (chkN_sound [] sk_nil 2 265520104213 386553519096000 493 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 267687606277 389705818536000 495 NB :=
  (chkN_sound [] sk_nil 2 267687606277 389705818536000 495 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 2 549585127 800076000000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 549585127 800076000000 501 1105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 549585127 800076000000 1105 NB (by decide +kernel) rfl (by decide)))

private theorem near41 : Good 2 560598857 816077520000 511 NB :=
  (chkN_sound [] sk_nil 2 560598857 816077520000 511 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 285344818213 415385057832000 511 NB :=
  (chkN_sound [] sk_nil 2 285344818213 415385057832000 511 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 298957788493 435182138376000 523 NB :=
  (chkN_sound [] sk_nil 2 298957788493 435182138376000 523 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 2 576018079 838479648000 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 576018079 838479648000 525 1081 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 576018079 838479648000 1081 NB (by decide +kernel) rfl (by decide)))

private theorem near45 : Good 2 580423571 844880256000 529 NB :=
  (chkN_sound [] sk_nil 2 580423571 844880256000 529 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near46 : Good 2 582626317 848080560000 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 582626317 848080560000 531 1083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 582626317 848080560000 1083 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 2 595842793 867282384000 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 595842793 867282384000 543 1071 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 595842793 867282384000 1071 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 2 602451031 876883296000 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 602451031 876883296000 549 1065 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 602451031 876883296000 1065 NB (by decide +kernel) rfl (by decide)))

private theorem near49 : Good 2 329540713957 479656763064000 549 NB :=
  (chkN_sound [] sk_nil 2 329540713957 479656763064000 549 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 606856523 883283904000 553 NB :=
  (chkN_sound [] sk_nil 2 606856523 883283904000 553 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 334377944173 486691031256000 553 NB :=
  (chkN_sound [] sk_nil 2 334377944173 486691031256000 553 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 620072999 902485728000 565 NB :=
  (chkN_sound [] sk_nil 2 620072999 902485728000 565 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 349101098437 508101065016000 565 NB :=
  (chkN_sound [] sk_nil 2 349101098437 508101065016000 565 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near54 : Good 2 635492221 924887856000 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 635492221 924887856000 579 1093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 635492221 924887856000 1093 NB (by decide +kernel) rfl (by decide)))

private theorem near55 : Good 2 379498993237 552303663864000 589 NB :=
  (chkN_sound [] sk_nil 2 379498993237 552303663864000 589 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 648708697 944089680000 591 NB :=
  (chkN_sound [] sk_nil 2 648708697 944089680000 591 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 382089422533 556070421672000 591 NB :=
  (chkN_sound [] sk_nil 2 382089422533 556070421672000 591 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 387296714077 563642340936000 595 NB :=
  (chkN_sound [] sk_nil 2 387296714077 563642340936000 595 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 659722427 960091200000 601 NB :=
  (chkN_sound [] sk_nil 2 659722427 960091200000 601 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 675141649 982493328000 615 NB :=
  (chkN_sound [] sk_nil 2 675141649 982493328000 615 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 679547141 988893936000 619 NB :=
  (chkN_sound [] sk_nil 2 679547141 988893936000 619 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 419280585997 610149158664000 619 NB :=
  (chkN_sound [] sk_nil 2 419280585997 610149158664000 619 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 681749887 992094240000 621 NB :=
  (chkN_sound [] sk_nil 2 681749887 992094240000 621 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 435748315093 634093833192000 631 NB :=
  (chkN_sound [] sk_nil 2 435748315093 634093833192000 631 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 694966363 1011296064000 633 NB :=
  (chkN_sound [] sk_nil 2 694966363 1011296064000 633 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 705980093 1027297584000 643 NB :=
  (chkN_sound [] sk_nil 2 705980093 1027297584000 643 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 461044650157 670874927064000 649 NB :=
  (chkN_sound [] sk_nil 2 461044650157 670874927064000 649 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 719196569 1046499408000 655 NB :=
  (chkN_sound [] sk_nil 2 719196569 1046499408000 655 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 725804807 1056100320000 661 NB :=
  (chkN_sound [] sk_nil 2 725804807 1056100320000 661 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 728007553 1059300624000 663 NB :=
  (chkN_sound [] sk_nil 2 728007553 1059300624000 663 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 734615791 1068901536000 669 NB :=
  (chkN_sound [] sk_nil 2 734615791 1068901536000 669 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 741224029 1078502448000 675 NB :=
  (chkN_sound [] sk_nil 2 741224029 1078502448000 675 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 745629521 1084903056000 679 NB :=
  (chkN_sound [] sk_nil 2 745629521 1084903056000 679 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 504791185717 734480969064000 679 NB :=
  (chkN_sound [] sk_nil 2 504791185717 734480969064000 679 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 761048743 1107305184000 693 NB :=
  (chkN_sound [] sk_nil 2 761048743 1107305184000 693 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 767656981 1116906096000 699 NB :=
  (chkN_sound [] sk_nil 2 767656981 1116906096000 699 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 541215793573 787439599656000 703 NB :=
  (chkN_sound [] sk_nil 2 541215793573 787439599656000 703 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 774265219 1126507008000 705 NB :=
  (chkN_sound [] sk_nil 2 774265219 1126507008000 705 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 780873457 1136107920000 711 NB :=
  (chkN_sound [] sk_nil 2 780873457 1136107920000 711 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 805103663 1171311264000 733 NB :=
  (chkN_sound [] sk_nil 2 805103663 1171311264000 733 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 807306409 1174511568000 735 NB :=
  (chkN_sound [] sk_nil 2 807306409 1174511568000 735 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 813914647 1184112480000 741 NB :=
  (chkN_sound [] sk_nil 2 813914647 1184112480000 741 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 818320139 1190513088000 745 NB :=
  (chkN_sound [] sk_nil 2 818320139 1190513088000 745 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 608011863277 884552824536000 745 NB :=
  (chkN_sound [] sk_nil 2 608011863277 884552824536000 745 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 827131123 1203314304000 753 NB :=
  (chkN_sound [] sk_nil 2 827131123 1203314304000 753 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 833739361 1212915216000 759 NB :=
  (chkN_sound [] sk_nil 2 833739361 1212915216000 759 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 838144853 1219315824000 763 NB :=
  (chkN_sound [] sk_nil 2 838144853 1219315824000 763 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 651309038653 947499603912000 771 NB :=
  (chkN_sound [] sk_nil 2 651309038653 947499603912000 771 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 899821741 1308924336000 819 NB :=
  (chkN_sound [] sk_nil 2 899821741 1308924336000 819 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 904227233 1315324944000 823 NB :=
  (chkN_sound [] sk_nil 2 904227233 1315324944000 823 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 906429979 1318525248000 825 NB :=
  (chkN_sound [] sk_nil 2 906429979 1318525248000 825 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 753260934517 1095715283064000 829 NB :=
  (chkN_sound [] sk_nil 2 753260934517 1095715283064000 829 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 913038217 1328126160000 831 NB :=
  (chkN_sound [] sk_nil 2 913038217 1328126160000 831 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 756908681893 1101018186792000 831 NB :=
  (chkN_sound [] sk_nil 2 756908681893 1101018186792000 831 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 775279583533 1127724723672000 841 NB :=
  (chkN_sound [] sk_nil 2 775279583533 1127724723672000 841 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 926254693 1347327984000 843 NB :=
  (chkN_sound [] sk_nil 2 926254693 1347327984000 843 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near97 : Good 3 1101373 1600152000 21 NB :=
  (good_split (chkN_sound [(2, 318296797, 464044080000, 291), (2, 94551770677, 137841893736000, 295), (2, 103803303877, 151305572664000, 309), (2, 344729749, 502447728000, 315), (2, 107900411437, 157267739016000, 315), (2, 349135241, 508848336000, 319), (2, 114905143717, 167460707256000, 325), (2, 364554463, 531250464000, 333), (2, 125081830237, 182268513864000, 339), (2, 382176431, 556852896000, 349)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 1101373 1600152000 21 349 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 388784669, 566453808000, 355), (2, 397595653, 579255024000, 363), (2, 404203891, 588855936000, 369), (2, 410812129, 598456848000, 375), (2, 158202319093, 230455491192000, 381), (2, 421825859, 614458368000, 385), (2, 161559303997, 235339155096000, 385), (2, 437245081, 636860496000, 399), (2, 173586297157, 252835217064000, 399), (2, 441650573, 643261104000, 403)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil)))))))))) 3 1101373 1600152000 349 403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 450461557, 656062320000, 411), (2, 184238776813, 268331089032000, 411), (2, 463678033, 675264144000, 423), (2, 195208451893, 284287804776000, 423), (2, 206495322397, 300705364296000, 435), (2, 481300001, 700866576000, 439), (2, 210328100437, 306280293864000, 439), (2, 483502747, 704066880000, 441), (2, 212257705933, 309086960472000, 441), (2, 487908239, 710467488000, 445)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 sk_nil)))))))))) 3 1101373 1600152000 403 445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 222037898173, 323312311752000, 451), (2, 503327461, 732869616000, 459), (2, 234064891333, 340805173416000, 463), (2, 509935699, 742470528000, 465), (2, 527557667, 768072960000, 481), (2, 252700122493, 367908547992000, 481), (2, 536368651, 780874176000, 489), (2, 540774143, 787274784000, 493), (2, 265520104213, 386553519096000, 493), (2, 267687606277, 389705818536000, 495)] (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 sk_nil)))))))))) 3 1101373 1600152000 445 495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 549585127, 800076000000, 501), (2, 560598857, 816077520000, 511), (2, 285344818213, 415385057832000, 511), (2, 298957788493, 435182138376000, 523), (2, 576018079, 838479648000, 525), (2, 580423571, 844880256000, 529), (2, 582626317, 848080560000, 531), (2, 595842793, 867282384000, 543), (2, 602451031, 876883296000, 549), (2, 329540713957, 479656763064000, 549)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil)))))))))) 3 1101373 1600152000 495 549 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 606856523, 883283904000, 553), (2, 334377944173, 486691031256000, 553), (2, 620072999, 902485728000, 565), (2, 349101098437, 508101065016000, 565), (2, 635492221, 924887856000, 579), (2, 379498993237, 552303663864000, 589), (2, 648708697, 944089680000, 591), (2, 382089422533, 556070421672000, 591), (2, 387296714077, 563642340936000, 595), (2, 659722427, 960091200000, 601)] (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil)))))))))) 3 1101373 1600152000 549 601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 675141649, 982493328000, 615), (2, 679547141, 988893936000, 619), (2, 419280585997, 610149158664000, 619), (2, 681749887, 992094240000, 621), (2, 435748315093, 634093833192000, 631), (2, 694966363, 1011296064000, 633), (2, 705980093, 1027297584000, 643), (2, 461044650157, 670874927064000, 649), (2, 719196569, 1046499408000, 655), (2, 725804807, 1056100320000, 661)] (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 sk_nil)))))))))) 3 1101373 1600152000 601 661 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 728007553, 1059300624000, 663), (2, 734615791, 1068901536000, 669), (2, 741224029, 1078502448000, 675), (2, 745629521, 1084903056000, 679), (2, 504791185717, 734480969064000, 679), (2, 761048743, 1107305184000, 693), (2, 767656981, 1116906096000, 699), (2, 541215793573, 787439599656000, 703), (2, 774265219, 1126507008000, 705), (2, 780873457, 1136107920000, 711)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 sk_nil)))))))))) 3 1101373 1600152000 661 711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 805103663, 1171311264000, 733), (2, 807306409, 1174511568000, 735), (2, 813914647, 1184112480000, 741), (2, 818320139, 1190513088000, 745), (2, 608011863277, 884552824536000, 745), (2, 827131123, 1203314304000, 753), (2, 833739361, 1212915216000, 759), (2, 838144853, 1219315824000, 763), (2, 651309038653, 947499603912000, 771)] (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 sk_nil))))))))) 3 1101373 1600152000 711 771 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 899821741, 1308924336000, 819), (2, 904227233, 1315324944000, 823), (2, 906429979, 1318525248000, 825), (2, 753260934517, 1095715283064000, 829), (2, 913038217, 1328126160000, 831), (2, 756908681893, 1101018186792000, 831), (2, 775279583533, 1127724723672000, 841), (2, 926254693, 1347327984000, 843)] (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 sk_nil)))))))) 3 1101373 1600152000 771 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 2 23499995701 34262774654400 1125 NB :=
  (good_split (chkN_sound [] sk_nil 2 23499995701 34262774654400 1125 2845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23499995701 34262774654400 2845 4565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23499995701 34262774654400 4565 6285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23499995701 34262774654400 6285 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 2 23625552223 34445672028000 1131 NB :=
  (good_split (chkN_sound [] sk_nil 2 23625552223 34445672028000 1131 2851 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23625552223 34445672028000 2851 4571 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23625552223 34445672028000 4571 6291 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23625552223 34445672028000 6291 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 2 24127778311 35177261522400 1155 NB :=
  (good_split (chkN_sound [] sk_nil 2 24127778311 35177261522400 1155 2875 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24127778311 35177261522400 2875 4595 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24127778311 35177261522400 4595 6315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24127778311 35177261522400 6315 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 2 24504447877 35725953643200 1173 NB :=
  (good_split (chkN_sound [] sk_nil 2 24504447877 35725953643200 1173 2893 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24504447877 35725953643200 2893 4613 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24504447877 35725953643200 4613 6333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24504447877 35725953643200 6333 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 2 25132230487 36640440511200 1203 NB :=
  (good_split (chkN_sound [] sk_nil 2 25132230487 36640440511200 1203 2923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25132230487 36640440511200 2923 4643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25132230487 36640440511200 4643 6363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25132230487 36640440511200 6363 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near103 : Good 2 25257787009 36823337884800 1209 NB :=
  (good_split (chkN_sound [] sk_nil 2 25257787009 36823337884800 1209 2929 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25257787009 36823337884800 2929 4649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25257787009 36823337884800 4649 6369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25257787009 36823337884800 6369 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 2 25383343531 37006235258400 1215 NB :=
  (good_split (chkN_sound [] sk_nil 2 25383343531 37006235258400 1215 2935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25383343531 37006235258400 2935 4655 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25383343531 37006235258400 4655 6375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25383343531 37006235258400 6375 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 2 25508900053 37189132632000 1221 NB :=
  (good_split (chkN_sound [] sk_nil 2 25508900053 37189132632000 1221 2941 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25508900053 37189132632000 2941 4661 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25508900053 37189132632000 4661 6381 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25508900053 37189132632000 6381 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 2 25885569619 37737824752800 1239 NB :=
  (good_split (chkN_sound [] sk_nil 2 25885569619 37737824752800 1239 2959 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25885569619 37737824752800 2959 4679 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 25885569619 37737824752800 4679 6399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25885569619 37737824752800 6399 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 2 26136682663 38103619500000 1251 NB :=
  (good_split (chkN_sound [] sk_nil 2 26136682663 38103619500000 1251 2971 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26136682663 38103619500000 2971 4691 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26136682663 38103619500000 4691 6411 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26136682663 38103619500000 6411 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near108 : Good 2 26764465273 39018106368000 1281 NB :=
  (good_split (chkN_sound [] sk_nil 2 26764465273 39018106368000 1281 3001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26764465273 39018106368000 3001 4721 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 26764465273 39018106368000 4721 6441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26764465273 39018106368000 6441 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 2 27141134839 39566798488800 1299 NB :=
  (good_split (chkN_sound [] sk_nil 2 27141134839 39566798488800 1299 3019 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27141134839 39566798488800 3019 4739 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27141134839 39566798488800 4739 6459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27141134839 39566798488800 6459 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near110 : Good 2 27266691361 39749695862400 1305 NB :=
  (good_split (chkN_sound [] sk_nil 2 27266691361 39749695862400 1305 3025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27266691361 39749695862400 3025 4745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27266691361 39749695862400 4745 6465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27266691361 39749695862400 6465 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 2 27643360927 40298387983200 1323 NB :=
  (good_split (chkN_sound [] sk_nil 2 27643360927 40298387983200 1323 3043 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27643360927 40298387983200 3043 4763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27643360927 40298387983200 4763 6483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27643360927 40298387983200 6483 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 2 27768917449 40481285356800 1329 NB :=
  (good_split (chkN_sound [] sk_nil 2 27768917449 40481285356800 1329 3049 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27768917449 40481285356800 3049 4769 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27768917449 40481285356800 4769 6489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27768917449 40481285356800 6489 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 2 27894473971 40664182730400 1335 NB :=
  (good_split (chkN_sound [] sk_nil 2 27894473971 40664182730400 1335 3055 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27894473971 40664182730400 3055 4775 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27894473971 40664182730400 4775 6495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27894473971 40664182730400 6495 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 2 28522256581 41578669598400 1365 NB :=
  (good_split (chkN_sound [] sk_nil 2 28522256581 41578669598400 1365 3085 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28522256581 41578669598400 3085 4805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28522256581 41578669598400 4805 6357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28522256581 41578669598400 6357 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 2 28647813103 41761566972000 1371 NB :=
  (good_split (chkN_sound [] sk_nil 2 28647813103 41761566972000 1371 3091 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28647813103 41761566972000 3091 4811 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28647813103 41761566972000 4811 6315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28647813103 41761566972000 6315 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 2 28898926147 42127361719200 1383 NB :=
  (good_split (chkN_sound [] sk_nil 2 28898926147 42127361719200 1383 3103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28898926147 42127361719200 3103 4823 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 28898926147 42127361719200 4823 6201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28898926147 42127361719200 6201 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 2 29024482669 42310259092800 1389 NB :=
  (good_split (chkN_sound [] sk_nil 2 29024482669 42310259092800 1389 3109 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29024482669 42310259092800 3109 4829 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29024482669 42310259092800 4829 6165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29024482669 42310259092800 6165 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 2 29526708757 43041848587200 1413 NB :=
  (good_split (chkN_sound [] sk_nil 2 29526708757 43041848587200 1413 3133 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29526708757 43041848587200 3133 4853 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29526708757 43041848587200 4853 6033 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29526708757 43041848587200 6033 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near119 : Good 2 29777821801 43407643334400 1425 NB :=
  (good_split (chkN_sound [] sk_nil 2 29777821801 43407643334400 1425 3145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29777821801 43407643334400 3145 4865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29777821801 43407643334400 4865 5949 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29777821801 43407643334400 5949 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near120 : Good 2 30280047889 44139232828800 1449 NB :=
  (good_split (chkN_sound [] sk_nil 2 30280047889 44139232828800 1449 3169 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30280047889 44139232828800 3169 4877 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30280047889 44139232828800 4877 5829 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30280047889 44139232828800 5829 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near121 : Good 2 30405604411 44322130202400 1455 NB :=
  (good_split (chkN_sound [] sk_nil 2 30405604411 44322130202400 1455 3175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30405604411 44322130202400 3175 4869 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30405604411 44322130202400 4869 5821 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30405604411 44322130202400 5821 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near122 : Good 2 30531160933 44505027576000 1461 NB :=
  (good_split (chkN_sound [] sk_nil 2 30531160933 44505027576000 1461 3181 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30531160933 44505027576000 3181 4841 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30531160933 44505027576000 4841 5793 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30531160933 44505027576000 5793 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near123 : Good 2 30782273977 44870822323200 1473 NB :=
  (good_split (chkN_sound [] sk_nil 2 30782273977 44870822323200 1473 3193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30782273977 44870822323200 3193 4781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30782273977 44870822323200 4781 5751 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30782273977 44870822323200 5751 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near124 : Good 2 31158943543 45419514444000 1491 NB :=
  (good_split (chkN_sound [] sk_nil 2 31158943543 45419514444000 1491 3211 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31158943543 45419514444000 3211 4725 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31158943543 45419514444000 4725 5689 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31158943543 45419514444000 5689 6629 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 31158943543 45419514444000 6629 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 2 31410056587 45785309191200 1503 NB :=
  (good_split (chkN_sound [] sk_nil 2 31410056587 45785309191200 1503 3223 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31410056587 45785309191200 3223 4679 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31410056587 45785309191200 4679 5655 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31410056587 45785309191200 5655 6607 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 31410056587 45785309191200 6607 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near126 : Good 2 31661169631 46151103938400 1515 NB :=
  (good_split (chkN_sound [] sk_nil 2 31661169631 46151103938400 1515 3235 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31661169631 46151103938400 3235 4653 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 31661169631 46151103938400 4653 5629 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 31661169631 46151103938400 5629 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 2 32037839197 46699796059200 1533 NB :=
  (good_split (chkN_sound [] sk_nil 2 32037839197 46699796059200 1533 3253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32037839197 46699796059200 3253 4589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32037839197 46699796059200 4589 5553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32037839197 46699796059200 5553 6495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32037839197 46699796059200 6495 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near128 : Good 2 32163395719 46882693432800 1539 NB :=
  (good_split (chkN_sound [] sk_nil 2 32163395719 46882693432800 1539 3259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32163395719 46882693432800 3259 4583 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32163395719 46882693432800 4583 5583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32163395719 46882693432800 5583 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near129 : Good 2 32288952241 47065590806400 1545 NB :=
  (good_split (chkN_sound [] sk_nil 2 32288952241 47065590806400 1545 3265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32288952241 47065590806400 3265 4565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32288952241 47065590806400 4565 5523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32288952241 47065590806400 5523 6471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32288952241 47065590806400 6471 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near130 : Good 2 32414508763 47248488180000 1551 NB :=
  (good_split (chkN_sound [] sk_nil 2 32414508763 47248488180000 1551 3271 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32414508763 47248488180000 3271 4563 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32414508763 47248488180000 4563 5529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32414508763 47248488180000 5529 6495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32414508763 47248488180000 6495 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near131 : Good 2 33042291373 48162975048000 1581 NB :=
  (good_split (chkN_sound [] sk_nil 2 33042291373 48162975048000 1581 3301 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33042291373 48162975048000 3301 4481 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33042291373 48162975048000 4481 5451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33042291373 48162975048000 5451 6391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33042291373 48162975048000 6391 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 2 33293404417 48528769795200 1593 NB :=
  (good_split (chkN_sound [] sk_nil 2 33293404417 48528769795200 1593 3313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33293404417 48528769795200 3313 4457 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33293404417 48528769795200 4457 5457 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33293404417 48528769795200 5457 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 2 33418960939 48711667168800 1599 NB :=
  (good_split (chkN_sound [] sk_nil 2 33418960939 48711667168800 1599 3319 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33418960939 48711667168800 3319 4487 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33418960939 48711667168800 4487 5499 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33418960939 48711667168800 5499 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near134 : Good 2 33921187027 49443256663200 1623 NB :=
  (good_split (chkN_sound [] sk_nil 2 33921187027 49443256663200 1623 3343 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33921187027 49443256663200 3343 4403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33921187027 49443256663200 4403 5379 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 33921187027 49443256663200 5379 6319 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33921187027 49443256663200 6319 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 2 34046743549 49626154036800 1629 NB :=
  (good_split (chkN_sound [] sk_nil 2 34046743549 49626154036800 1629 3349 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34046743549 49626154036800 3349 4421 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34046743549 49626154036800 4421 5409 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34046743549 49626154036800 5409 6339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 34046743549 49626154036800 6339 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 2 34674526159 50540640904800 1659 NB :=
  (good_split (chkN_sound [] sk_nil 2 34674526159 50540640904800 1659 3379 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34674526159 50540640904800 3379 4355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34674526159 50540640904800 4355 5331 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34674526159 50540640904800 5331 6259 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 34674526159 50540640904800 6259 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near137 : Good 2 34925639203 50906435652000 1671 NB :=
  (good_split (chkN_sound [] sk_nil 2 34925639203 50906435652000 1671 3379 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34925639203 50906435652000 3379 4343 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34925639203 50906435652000 4343 5319 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 34925639203 50906435652000 5319 6247 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 34925639203 50906435652000 6247 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 2 35176752247 51272230399200 1683 NB :=
  (good_split (chkN_sound [] sk_nil 2 35176752247 51272230399200 1683 3367 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35176752247 51272230399200 3367 4359 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35176752247 51272230399200 4359 5355 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35176752247 51272230399200 5355 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 2 35553421813 51820922520000 1701 NB :=
  (good_split (chkN_sound [] sk_nil 2 35553421813 51820922520000 1701 3337 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35553421813 51820922520000 3337 4325 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35553421813 51820922520000 4325 5325 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35553421813 51820922520000 5325 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 2 35804534857 52186717267200 1713 NB :=
  (good_split (chkN_sound [] sk_nil 2 35804534857 52186717267200 1713 3337 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35804534857 52186717267200 3337 4311 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35804534857 52186717267200 4311 5325 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35804534857 52186717267200 5325 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near141 : Good 2 35930091379 52369614640800 1719 NB :=
  (good_split (chkN_sound [] sk_nil 2 35930091379 52369614640800 1719 3321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35930091379 52369614640800 3321 4321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 35930091379 52369614640800 4321 5309 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35930091379 52369614640800 5309 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near142 : Good 2 36055647901 52552512014400 1725 NB :=
  (good_split (chkN_sound [] sk_nil 2 36055647901 52552512014400 1725 3315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36055647901 52552512014400 3315 4269 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36055647901 52552512014400 4269 5235 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36055647901 52552512014400 5235 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 2 36683430511 53466998882400 1755 NB :=
  (good_split (chkN_sound [] sk_nil 2 36683430511 53466998882400 1755 3295 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36683430511 53466998882400 3295 4247 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36683430511 53466998882400 4247 5211 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36683430511 53466998882400 5211 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 2 36808987033 53649896256000 1761 NB :=
  (good_split (chkN_sound [] sk_nil 2 36808987033 53649896256000 1761 3279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36808987033 53649896256000 3279 4245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 36808987033 53649896256000 4245 5211 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 36808987033 53649896256000 5211 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 2 37311213121 54381485750400 1785 NB :=
  (good_split (chkN_sound [] sk_nil 2 37311213121 54381485750400 1785 3265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37311213121 54381485750400 3265 4221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37311213121 54381485750400 4221 5193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37311213121 54381485750400 5193 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 2 37436769643 54564383124000 1791 NB :=
  (good_split (chkN_sound [] sk_nil 2 37436769643 54564383124000 1791 3271 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37436769643 54564383124000 3271 4233 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37436769643 54564383124000 4233 5209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37436769643 54564383124000 5209 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near147 : Good 2 37687882687 54930177871200 1803 NB :=
  (good_split (chkN_sound [] sk_nil 2 37687882687 54930177871200 1803 3273 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37687882687 54930177871200 3273 4261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 37687882687 54930177871200 4261 5261 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 37687882687 54930177871200 5261 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near148 : Good 2 38315665297 55844664739200 1833 NB :=
  (good_split (chkN_sound [] sk_nil 2 38315665297 55844664739200 1833 3253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 38315665297 55844664739200 3253 4203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 38315665297 55844664739200 4203 5179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38315665297 55844664739200 5179 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near149 : Good 2 38566778341 56210459486400 1845 NB :=
  (good_split (chkN_sound [] sk_nil 2 38566778341 56210459486400 1845 3253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 38566778341 56210459486400 3253 4203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 38566778341 56210459486400 4203 5179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38566778341 56210459486400 5179 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 2 38692334863 56393356860000 1851 NB :=
  (good_split (chkN_sound [] sk_nil 2 38692334863 56393356860000 1851 3259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 38692334863 56393356860000 3259 4245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 38692334863 56393356860000 4245 5233 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38692334863 56393356860000 5233 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 2 39069004429 56942048980800 1869 NB :=
  (good_split (chkN_sound [] sk_nil 2 39069004429 56942048980800 1869 3219 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39069004429 56942048980800 3219 4191 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39069004429 56942048980800 4191 5151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39069004429 56942048980800 5151 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near152 : Good 2 39194560951 57124946354400 1875 NB :=
  (good_split (chkN_sound [] sk_nil 2 39194560951 57124946354400 1875 3219 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39194560951 57124946354400 3219 4185 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39194560951 57124946354400 4185 5145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39194560951 57124946354400 5145 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 2 39320117473 57307843728000 1881 NB :=
  (good_split (chkN_sound [] sk_nil 2 39320117473 57307843728000 1881 3217 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39320117473 57307843728000 3217 4193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39320117473 57307843728000 4193 5169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39320117473 57307843728000 5169 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 2 39947900083 58222330596000 1911 NB :=
  (good_split (chkN_sound [] sk_nil 2 39947900083 58222330596000 1911 3211 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39947900083 58222330596000 3211 4191 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 39947900083 58222330596000 4191 5179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 39947900083 58222330596000 5179 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 2 40199013127 58588125343200 1923 NB :=
  (good_split (chkN_sound [] sk_nil 2 40199013127 58588125343200 1923 3223 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40199013127 58588125343200 3223 4221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40199013127 58588125343200 4221 5233 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40199013127 58588125343200 5233 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 2 40324569649 58771022716800 1929 NB :=
  (good_split (chkN_sound [] sk_nil 2 40324569649 58771022716800 1929 3195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40324569649 58771022716800 3195 4191 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40324569649 58771022716800 4191 5167 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40324569649 58771022716800 5167 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 2 40450126171 58953920090400 1935 NB :=
  (good_split (chkN_sound [] sk_nil 2 40450126171 58953920090400 1935 3187 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40450126171 58953920090400 3187 4151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40450126171 58953920090400 4151 5109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40450126171 58953920090400 5109 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 2 40826795737 59502612211200 1953 NB :=
  (good_split (chkN_sound [] sk_nil 2 40826795737 59502612211200 1953 3193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40826795737 59502612211200 3193 4169 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40826795737 59502612211200 4169 5121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40826795737 59502612211200 5121 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 2 40952352259 59685509584800 1959 NB :=
  (good_split (chkN_sound [] sk_nil 2 40952352259 59685509584800 1959 3189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40952352259 59685509584800 3189 4165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 40952352259 59685509584800 4165 5129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 40952352259 59685509584800 5129 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 2 41705691391 60782893826400 1995 NB :=
  (good_split (chkN_sound [] sk_nil 2 41705691391 60782893826400 1995 3187 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41705691391 60782893826400 3187 4151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41705691391 60782893826400 4151 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near161 : Good 2 41831247913 60965791200000 2001 NB :=
  (good_split (chkN_sound [] sk_nil 2 41831247913 60965791200000 2001 3189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41831247913 60965791200000 3189 4155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41831247913 60965791200000 4155 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 2 42082360957 61331585947200 2013 NB :=
  (good_split (chkN_sound [] sk_nil 2 42082360957 61331585947200 2013 3193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42082360957 61331585947200 3193 4169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42082360957 61331585947200 4169 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 2 42207917479 61514483320800 2019 NB :=
  (good_split (chkN_sound [] sk_nil 2 42207917479 61514483320800 2019 3189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42207917479 61514483320800 3189 4165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42207917479 61514483320800 4165 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 2 42835700089 62428970188800 2049 NB :=
  (good_split (chkN_sound [] sk_nil 2 42835700089 62428970188800 2049 3195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42835700089 62428970188800 3195 4185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42835700089 62428970188800 4185 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near165 : Good 2 43086813133 62794764936000 2061 NB :=
  (good_split (chkN_sound [] sk_nil 2 43086813133 62794764936000 2061 3193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 43086813133 62794764936000 3193 4185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 43086813133 62794764936000 4185 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 2 43463482699 63343457056800 2079 NB :=
  (good_split (chkN_sound [] sk_nil 2 43463482699 63343457056800 2079 3195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 43463482699 63343457056800 3195 4191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 43463482699 63343457056800 4191 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near167 : Good 2 43589039221 63526354430400 2085 NB :=
  (good_split (chkN_sound [] sk_nil 2 43589039221 63526354430400 2085 3189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 43589039221 63526354430400 3189 4155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 43589039221 63526354430400 4155 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near168 : Good 2 44719047919 65172430792800 2139 NB :=
  (good_split (chkN_sound [] sk_nil 2 44719047919 65172430792800 2139 3183 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 44719047919 65172430792800 3183 4147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 44719047919 65172430792800 4147 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 2 44844604441 65355328166400 2145 NB :=
  (good_split (chkN_sound [] sk_nil 2 44844604441 65355328166400 2145 3189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 44844604441 65355328166400 3189 4155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 44844604441 65355328166400 4155 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 2 45221274007 65904020287200 2163 NB :=
  (good_split (chkN_sound [] sk_nil 2 45221274007 65904020287200 2163 3195 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 45221274007 65904020287200 3195 4207 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45221274007 65904020287200 4207 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 2 45472387051 66269815034400 2175 NB :=
  (good_split (chkN_sound [] sk_nil 2 45472387051 66269815034400 2175 3189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 45472387051 66269815034400 3189 4189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45472387051 66269815034400 4189 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 45597943573 66452712408000 2181 NB :=
  (good_split (chkN_sound [] sk_nil 2 45597943573 66452712408000 2181 3183 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 45597943573 66452712408000 3183 4155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 45597943573 66452712408000 4155 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 2 46476839227 67732994023200 2223 NB :=
  (good_split (chkN_sound [] sk_nil 2 46476839227 67732994023200 2223 3189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46476839227 67732994023200 3189 4155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 46476839227 67732994023200 4155 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 2 46602395749 67915891396800 2229 NB :=
  (good_split (chkN_sound [] sk_nil 2 46602395749 67915891396800 2229 3219 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46602395749 67915891396800 3219 4219 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 46602395749 67915891396800 4219 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near175 : Good 2 47104621837 68647480891200 2253 NB :=
  (good_split (chkN_sound [] sk_nil 2 47104621837 68647480891200 2253 3205 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 47104621837 68647480891200 3205 4179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47104621837 68647480891200 4179 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 2 47355734881 69013275638400 2265 NB :=
  (good_split (chkN_sound [] sk_nil 2 47355734881 69013275638400 2265 3253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 47355734881 69013275638400 3253 4229 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47355734881 69013275638400 4229 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 2 47481291403 69196173012000 2271 NB :=
  (good_split (chkN_sound [] sk_nil 2 47481291403 69196173012000 2271 3235 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 47481291403 69196173012000 3235 4199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47481291403 69196173012000 4199 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near178 : Good 2 47983517491 69927762506400 2295 NB :=
  (good_split (chkN_sound [] sk_nil 2 47983517491 69927762506400 2295 3279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 47983517491 69927762506400 3279 4263 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47983517491 69927762506400 4263 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near179 : Good 2 48360187057 70476454627200 2313 NB :=
  (good_split (chkN_sound [] sk_nil 2 48360187057 70476454627200 2313 3301 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 48360187057 70476454627200 3301 4275 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 48360187057 70476454627200 4275 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 2 48736856623 71025146748000 2331 NB :=
  (good_split (chkN_sound [] sk_nil 2 48736856623 71025146748000 2331 3315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 48736856623 71025146748000 3315 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 2 48987969667 71390941495200 2343 NB :=
  (good_split (chkN_sound [] sk_nil 2 48987969667 71390941495200 2343 3307 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 48987969667 71390941495200 3307 4259 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 48987969667 71390941495200 4259 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 2 49113526189 71573838868800 2349 NB :=
  (good_split (chkN_sound [] sk_nil 2 49113526189 71573838868800 2349 3313 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49113526189 71573838868800 3313 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near183 : Good 2 49615752277 72305428363200 2373 NB :=
  (good_split (chkN_sound [] sk_nil 2 49615752277 72305428363200 2373 3325 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49615752277 72305428363200 3325 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near184 : Good 2 49741308799 72488325736800 2379 NB :=
  (good_split (chkN_sound [] sk_nil 2 49741308799 72488325736800 2379 3367 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49741308799 72488325736800 3367 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near185 : Good 2 49866865321 72671223110400 2385 NB :=
  (good_split (chkN_sound [] sk_nil 2 49866865321 72671223110400 2385 3349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49866865321 72671223110400 3349 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near186 : Good 2 49992421843 72854120484000 2391 NB :=
  (good_split (chkN_sound [] sk_nil 2 49992421843 72854120484000 2391 3355 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49992421843 72854120484000 3355 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near187 : Good 2 50620204453 73768607352000 2421 NB :=
  (good_split (chkN_sound [] sk_nil 2 50620204453 73768607352000 2421 3397 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 50620204453 73768607352000 3397 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near188 : Good 2 50996874019 74317299472800 2439 NB :=
  (good_split (chkN_sound [] sk_nil 2 50996874019 74317299472800 2439 3435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 50996874019 74317299472800 3435 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 2 51499100107 75048888967200 2463 NB :=
  (good_split (chkN_sound [] sk_nil 2 51499100107 75048888967200 2463 3439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 51499100107 75048888967200 3439 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 2 51624656629 75231786340800 2469 NB :=
  (good_split (chkN_sound [] sk_nil 2 51624656629 75231786340800 2469 3429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 51624656629 75231786340800 3429 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near191 : Good 2 51750213151 75414683714400 2475 NB :=
  (good_split (chkN_sound [] sk_nil 2 51750213151 75414683714400 2475 3435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 51750213151 75414683714400 3435 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near192 : Good 2 51875769673 75597581088000 2481 NB :=
  (good_split (chkN_sound [] sk_nil 2 51875769673 75597581088000 2481 3471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 51875769673 75597581088000 3471 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near193 : Good 2 52377995761 76329170582400 2505 NB :=
  (good_split (chkN_sound [] sk_nil 2 52377995761 76329170582400 2505 3465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 52377995761 76329170582400 3465 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 2 53131334893 77426554824000 2541 NB :=
  (good_split (chkN_sound [] sk_nil 2 53131334893 77426554824000 2541 3483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 53131334893 77426554824000 3483 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near195 : Good 2 53382447937 77792349571200 2553 NB :=
  (good_split (chkN_sound [] sk_nil 2 53382447937 77792349571200 2553 3529 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 53382447937 77792349571200 3529 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near196 : Good 2 53508004459 77975246944800 2559 NB :=
  (good_split (chkN_sound [] sk_nil 2 53508004459 77975246944800 2559 3513 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 53508004459 77975246944800 3513 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near197 : Good 2 54010230547 78706836439200 2583 NB :=
  (good_split (chkN_sound [] sk_nil 2 54010230547 78706836439200 2583 3531 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54010230547 78706836439200 3531 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 2 54261343591 79072631186400 2595 NB :=
  (good_split (chkN_sound [] sk_nil 2 54261343591 79072631186400 2595 3547 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 54261343591 79072631186400 3547 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near199 : Good 2 55265795767 80535810175200 2643 NB :=
  (good_split (chkN_sound [] sk_nil 2 55265795767 80535810175200 2643 3583 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55265795767 80535810175200 3583 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near200 : Good 2 55391352289 80718707548800 2649 NB :=
  (good_split (chkN_sound [] sk_nil 2 55391352289 80718707548800 2649 3591 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55391352289 80718707548800 3591 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near201 : Good 2 55893578377 81450297043200 2673 NB :=
  (good_split (chkN_sound [] sk_nil 2 55893578377 81450297043200 2673 3625 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 55893578377 81450297043200 3625 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near202 : Good 2 56144691421 81816091790400 2685 NB :=
  (good_split (chkN_sound [] sk_nil 2 56144691421 81816091790400 2685 3633 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 56144691421 81816091790400 3633 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 2 56270247943 81998989164000 2691 NB :=
  (good_split (chkN_sound [] sk_nil 2 56270247943 81998989164000 2691 3639 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 56270247943 81998989164000 3639 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near204 : Good 2 56646917509 82547681284800 2709 NB :=
  (good_split (chkN_sound [] sk_nil 2 56646917509 82547681284800 2709 3649 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 56646917509 82547681284800 3649 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near205 : Good 2 56772474031 82730578658400 2715 NB :=
  (good_split (chkN_sound [] sk_nil 2 56772474031 82730578658400 2715 3699 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 56772474031 82730578658400 3699 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near206 : Good 2 56898030553 82913476032000 2721 NB :=
  (good_split (chkN_sound [] sk_nil 2 56898030553 82913476032000 2721 3699 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 56898030553 82913476032000 3699 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 2 57149143597 83279270779200 2733 NB :=
  (good_split (chkN_sound [] sk_nil 2 57149143597 83279270779200 2733 3685 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 57149143597 83279270779200 3685 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near208 : Good 2 57525813163 83827962900000 2751 NB :=
  (good_split (chkN_sound [] sk_nil 2 57525813163 83827962900000 2751 3703 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 57525813163 83827962900000 3703 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 2 57902482729 84376655020800 2769 NB :=
  (good_split (chkN_sound [] sk_nil 2 57902482729 84376655020800 2769 3733 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 57902482729 84376655020800 3733 NB (by decide +kernel) rfl (by decide)))

private theorem near210 : Good 2 58404708817 85108244515200 2793 NB :=
  (chkN_sound [] sk_nil 2 58404708817 85108244515200 2793 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 58530265339 85291141888800 2799 NB :=
  (chkN_sound [] sk_nil 2 58530265339 85291141888800 2799 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 58655821861 85474039262400 2805 NB :=
  (chkN_sound [] sk_nil 2 58655821861 85474039262400 2805 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 58781378383 85656936636000 2811 NB :=
  (chkN_sound [] sk_nil 2 58781378383 85656936636000 2811 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 59409160993 86571423504000 2841 NB :=
  (chkN_sound [] sk_nil 2 59409160993 86571423504000 2841 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 59660274037 86937218251200 2853 NB :=
  (chkN_sound [] sk_nil 2 59660274037 86937218251200 2853 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 59785830559 87120115624800 2859 NB :=
  (chkN_sound [] sk_nil 2 59785830559 87120115624800 2859 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 60288056647 87851705119200 2883 NB :=
  (chkN_sound [] sk_nil 2 60288056647 87851705119200 2883 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 61041395779 88949089360800 2919 NB :=
  (chkN_sound [] sk_nil 2 61041395779 88949089360800 2919 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 61166952301 89131986734400 2925 NB :=
  (chkN_sound [] sk_nil 2 61166952301 89131986734400 2925 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 61292508823 89314884108000 2931 NB :=
  (chkN_sound [] sk_nil 2 61292508823 89314884108000 2931 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 61543621867 89680678855200 2943 NB :=
  (chkN_sound [] sk_nil 2 61543621867 89680678855200 2943 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 62171404477 90595165723200 2973 NB :=
  (chkN_sound [] sk_nil 2 62171404477 90595165723200 2973 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 62422517521 90960960470400 2985 NB :=
  (chkN_sound [] sk_nil 2 62422517521 90960960470400 2985 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 62924743609 91692549964800 3009 NB :=
  (chkN_sound [] sk_nil 2 62924743609 91692549964800 3009 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 63050300131 91875447338400 3015 NB :=
  (chkN_sound [] sk_nil 2 63050300131 91875447338400 3015 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 63175856653 92058344712000 3021 NB :=
  (chkN_sound [] sk_nil 2 63175856653 92058344712000 3021 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 63678082741 92789934206400 3045 NB :=
  (chkN_sound [] sk_nil 2 63678082741 92789934206400 3045 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 63803639263 92972831580000 3051 NB :=
  (chkN_sound [] sk_nil 2 63803639263 92972831580000 3051 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 64933647961 94618907942400 3105 NB :=
  (chkN_sound [] sk_nil 2 64933647961 94618907942400 3105 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 65059204483 94801805316000 3111 NB :=
  (chkN_sound [] sk_nil 2 65059204483 94801805316000 3111 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 65435874049 95350497436800 3129 NB :=
  (chkN_sound [] sk_nil 2 65435874049 95350497436800 3129 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 65686987093 95716292184000 3141 NB :=
  (chkN_sound [] sk_nil 2 65686987093 95716292184000 3141 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 65938100137 96082086931200 3153 NB :=
  (chkN_sound [] sk_nil 2 65938100137 96082086931200 3153 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 66314769703 96630779052000 3171 NB :=
  (chkN_sound [] sk_nil 2 66314769703 96630779052000 3171 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 66565882747 96996573799200 3183 NB :=
  (chkN_sound [] sk_nil 2 66565882747 96996573799200 3183 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 66691439269 97179471172800 3189 NB :=
  (chkN_sound [] sk_nil 2 66691439269 97179471172800 3189 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 66816995791 97362368546400 3195 NB :=
  (chkN_sound [] sk_nil 2 66816995791 97362368546400 3195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near238 : Good 3 20926087 30482895600 21 NB :=
  (good_split (chkN_sound [(2, 23499995701, 34262774654400, 1125), (2, 23625552223, 34445672028000, 1131), (2, 24127778311, 35177261522400, 1155), (2, 24504447877, 35725953643200, 1173), (2, 25132230487, 36640440511200, 1203), (2, 25257787009, 36823337884800, 1209), (2, 25383343531, 37006235258400, 1215), (2, 25508900053, 37189132632000, 1221), (2, 25885569619, 37737824752800, 1239), (2, 26136682663, 38103619500000, 1251)] (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 sk_nil)))))))))) 3 20926087 30482895600 21 1251 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 26764465273, 39018106368000, 1281), (2, 27141134839, 39566798488800, 1299), (2, 27266691361, 39749695862400, 1305), (2, 27643360927, 40298387983200, 1323), (2, 27768917449, 40481285356800, 1329), (2, 27894473971, 40664182730400, 1335), (2, 28522256581, 41578669598400, 1365), (2, 28647813103, 41761566972000, 1371), (2, 28898926147, 42127361719200, 1383), (2, 29024482669, 42310259092800, 1389)] (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 sk_nil)))))))))) 3 20926087 30482895600 1251 1389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 29526708757, 43041848587200, 1413), (2, 29777821801, 43407643334400, 1425), (2, 30280047889, 44139232828800, 1449), (2, 30405604411, 44322130202400, 1455), (2, 30531160933, 44505027576000, 1461), (2, 30782273977, 44870822323200, 1473), (2, 31158943543, 45419514444000, 1491), (2, 31410056587, 45785309191200, 1503), (2, 31661169631, 46151103938400, 1515), (2, 32037839197, 46699796059200, 1533)] (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 sk_nil)))))))))) 3 20926087 30482895600 1389 1533 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 32163395719, 46882693432800, 1539), (2, 32288952241, 47065590806400, 1545), (2, 32414508763, 47248488180000, 1551), (2, 33042291373, 48162975048000, 1581), (2, 33293404417, 48528769795200, 1593), (2, 33418960939, 48711667168800, 1599), (2, 33921187027, 49443256663200, 1623), (2, 34046743549, 49626154036800, 1629), (2, 34674526159, 50540640904800, 1659), (2, 34925639203, 50906435652000, 1671)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 sk_nil)))))))))) 3 20926087 30482895600 1533 1671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 35176752247, 51272230399200, 1683), (2, 35553421813, 51820922520000, 1701), (2, 35804534857, 52186717267200, 1713), (2, 35930091379, 52369614640800, 1719), (2, 36055647901, 52552512014400, 1725), (2, 36683430511, 53466998882400, 1755), (2, 36808987033, 53649896256000, 1761), (2, 37311213121, 54381485750400, 1785), (2, 37436769643, 54564383124000, 1791), (2, 37687882687, 54930177871200, 1803)] (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 sk_nil)))))))))) 3 20926087 30482895600 1671 1803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 38315665297, 55844664739200, 1833), (2, 38566778341, 56210459486400, 1845), (2, 38692334863, 56393356860000, 1851), (2, 39069004429, 56942048980800, 1869), (2, 39194560951, 57124946354400, 1875), (2, 39320117473, 57307843728000, 1881), (2, 39947900083, 58222330596000, 1911), (2, 40199013127, 58588125343200, 1923), (2, 40324569649, 58771022716800, 1929), (2, 40450126171, 58953920090400, 1935)] (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 sk_nil)))))))))) 3 20926087 30482895600 1803 1935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 40826795737, 59502612211200, 1953), (2, 40952352259, 59685509584800, 1959), (2, 41705691391, 60782893826400, 1995), (2, 41831247913, 60965791200000, 2001), (2, 42082360957, 61331585947200, 2013), (2, 42207917479, 61514483320800, 2019), (2, 42835700089, 62428970188800, 2049), (2, 43086813133, 62794764936000, 2061), (2, 43463482699, 63343457056800, 2079), (2, 43589039221, 63526354430400, 2085)] (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 sk_nil)))))))))) 3 20926087 30482895600 1935 2085 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 44719047919, 65172430792800, 2139), (2, 44844604441, 65355328166400, 2145), (2, 45221274007, 65904020287200, 2163), (2, 45472387051, 66269815034400, 2175), (2, 45597943573, 66452712408000, 2181), (2, 46476839227, 67732994023200, 2223), (2, 46602395749, 67915891396800, 2229), (2, 47104621837, 68647480891200, 2253), (2, 47355734881, 69013275638400, 2265), (2, 47481291403, 69196173012000, 2271)] (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 sk_nil)))))))))) 3 20926087 30482895600 2085 2271 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 47983517491, 69927762506400, 2295), (2, 48360187057, 70476454627200, 2313), (2, 48736856623, 71025146748000, 2331), (2, 48987969667, 71390941495200, 2343), (2, 49113526189, 71573838868800, 2349), (2, 49615752277, 72305428363200, 2373), (2, 49741308799, 72488325736800, 2379), (2, 49866865321, 72671223110400, 2385), (2, 49992421843, 72854120484000, 2391), (2, 50620204453, 73768607352000, 2421)] (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 sk_nil)))))))))) 3 20926087 30482895600 2271 2421 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 50996874019, 74317299472800, 2439), (2, 51499100107, 75048888967200, 2463), (2, 51624656629, 75231786340800, 2469), (2, 51750213151, 75414683714400, 2475), (2, 51875769673, 75597581088000, 2481), (2, 52377995761, 76329170582400, 2505), (2, 53131334893, 77426554824000, 2541), (2, 53382447937, 77792349571200, 2553), (2, 53508004459, 77975246944800, 2559), (2, 54010230547, 78706836439200, 2583)] (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 sk_nil)))))))))) 3 20926087 30482895600 2421 2583 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 54261343591, 79072631186400, 2595), (2, 55265795767, 80535810175200, 2643), (2, 55391352289, 80718707548800, 2649), (2, 55893578377, 81450297043200, 2673), (2, 56144691421, 81816091790400, 2685), (2, 56270247943, 81998989164000, 2691), (2, 56646917509, 82547681284800, 2709), (2, 56772474031, 82730578658400, 2715), (2, 56898030553, 82913476032000, 2721), (2, 57149143597, 83279270779200, 2733)] (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 sk_nil)))))))))) 3 20926087 30482895600 2583 2733 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 57525813163, 83827962900000, 2751), (2, 57902482729, 84376655020800, 2769), (2, 58404708817, 85108244515200, 2793), (2, 58530265339, 85291141888800, 2799), (2, 58655821861, 85474039262400, 2805), (2, 58781378383, 85656936636000, 2811), (2, 59409160993, 86571423504000, 2841), (2, 59660274037, 86937218251200, 2853), (2, 59785830559, 87120115624800, 2859), (2, 60288056647, 87851705119200, 2883)] (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 sk_nil)))))))))) 3 20926087 30482895600 2733 2883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 61041395779, 88949089360800, 2919), (2, 61166952301, 89131986734400, 2925), (2, 61292508823, 89314884108000, 2931), (2, 61543621867, 89680678855200, 2943), (2, 62171404477, 90595165723200, 2973), (2, 62422517521, 90960960470400, 2985), (2, 62924743609, 91692549964800, 3009), (2, 63050300131, 91875447338400, 3015), (2, 63175856653, 92058344712000, 3021), (2, 63678082741, 92789934206400, 3045)] (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 sk_nil)))))))))) 3 20926087 30482895600 2883 3045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 63803639263, 92972831580000, 3051), (2, 64933647961, 94618907942400, 3105), (2, 65059204483, 94801805316000, 3111), (2, 65435874049, 95350497436800, 3129), (2, 65686987093, 95716292184000, 3141), (2, 65938100137, 96082086931200, 3153), (2, 66314769703, 96630779052000, 3171), (2, 66565882747, 96996573799200, 3183), (2, 66691439269, 97179471172800, 3189), (2, 66816995791, 97362368546400, 3195)] (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 sk_nil)))))))))) 3 20926087 30482895600 3045 3195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20926087 30482895600 3195 NB (by decide +kernel) rfl (by decide))))))))))))))))

private theorem near239 : Good 2 525223857613 765775141728000 1323 NB :=
  (chkN_sound [] sk_nil 2 525223857613 765775141728000 1323 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 527609431531 769250671872000 1329 NB :=
  (chkN_sound [] sk_nil 2 527609431531 769250671872000 1329 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 529995005449 772726202016000 1335 NB :=
  (chkN_sound [] sk_nil 2 529995005449 772726202016000 1335 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 541127683733 788945342688000 1363 NB :=
  (chkN_sound [] sk_nil 2 541127683733 788945342688000 1363 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 541922875039 790103852736000 1365 NB :=
  (chkN_sound [] sk_nil 2 541922875039 790103852736000 1365 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 544308448957 793579382880000 1371 NB :=
  (chkN_sound [] sk_nil 2 544308448957 793579382880000 1371 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 545898831569 795896402976000 1375 NB :=
  (chkN_sound [] sk_nil 2 545898831569 795896402976000 1375 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 549079596793 800530443168000 1383 NB :=
  (chkN_sound [] sk_nil 2 549079596793 800530443168000 1383 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 551465170711 804005973312000 1389 NB :=
  (chkN_sound [] sk_nil 2 551465170711 804005973312000 1389 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 560212275077 816749583840000 1411 NB :=
  (chkN_sound [] sk_nil 2 560212275077 816749583840000 1411 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 3 397595653 579255024000 21 NB :=
  (good_split (chkN_sound [(2, 525223857613, 765775141728000, 1323), (2, 527609431531, 769250671872000, 1329), (2, 529995005449, 772726202016000, 1335), (2, 541127683733, 788945342688000, 1363), (2, 541922875039, 790103852736000, 1365), (2, 544308448957, 793579382880000, 1371), (2, 545898831569, 795896402976000, 1375), (2, 549079596793, 800530443168000, 1383), (2, 551465170711, 804005973312000, 1389), (2, 560212275077, 816749583840000, 1411)] (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 sk_nil)))))))))) 3 397595653 579255024000 21 1411 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 397595653 579255024000 1411 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near250 : Good 2 9184697249 13389431875200 85 NB :=
  (good_split (chkN_sound [] sk_nil 2 9184697249 13389431875200 85 1805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9184697249 13389431875200 1805 3525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9184697249 13389431875200 3525 5245 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9184697249 13389431875200 5245 6965 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9184697249 13389431875200 6965 8037 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9184697249 13389431875200 8037 9001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9184697249 13389431875200 9001 9977 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9184697249 13389431875200 9977 10941 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 9184697249 13389431875200 10941 11925 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9184697249 13389431875200 11925 NB (by decide +kernel) rfl (by decide)))))))))))

set_option maxHeartbeats 3000000 in
private theorem near251 : Good 2 10560601961 15382581206400 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 10560601961 15382581206400 91 1475 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10560601961 15382581206400 1475 NB (by decide +kernel) rfl (by decide)))

private theorem near252 : Good 2 13600391441 19783639267200 103 NB :=
  (chkN_sound [] sk_nil 2 13600391441 19783639267200 103 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 145323269 211220064000 111 NB :=
  (chkN_sound [] sk_nil 2 145323269 211220064000 111 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 22879748801 33205714243200 133 NB :=
  (chkN_sound [] sk_nil 2 22879748801 33205714243200 133 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 201319391 291867724800 153 NB :=
  (chkN_sound [] sk_nil 2 201319391 291867724800 153 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 209318837 303388819200 159 NB :=
  (chkN_sound [] sk_nil 2 209318837 303388819200 159 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 5159500013213 7478534393280000 159 NB :=
  (chkN_sound [] sk_nil 2 5159500013213 7478534393280000 159 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 217318283 314909913600 165 NB :=
  (chkN_sound [] sk_nil 2 217318283 314909913600 165 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 5773929461027 8367156404352000 165 NB :=
  (chkN_sound [] sk_nil 2 5773929461027 8367156404352000 165 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 281313851 407078668800 213 NB :=
  (chkN_sound [] sk_nil 2 281313851 407078668800 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near261 : Good 3 1333241 1920182400 25 NB :=
  (good_split (chkN_sound [(2, 9184697249, 13389431875200, 85), (2, 10560601961, 15382581206400, 91), (2, 13600391441, 19783639267200, 103), (2, 145323269, 211220064000, 111), (2, 22879748801, 33205714243200, 133), (2, 201319391, 291867724800, 153), (2, 209318837, 303388819200, 159), (2, 5159500013213, 7478534393280000, 159), (2, 217318283, 314909913600, 165), (2, 5773929461027, 8367156404352000, 165)] (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 sk_nil)))))))))) 3 1333241 1920182400 25 165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 281313851, 407078668800, 213)] (sk_cons near260 sk_nil) 3 1333241 1920182400 165 217 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1333241 1920182400 217 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near262 : Good 2 76876009301 111946633920000 111 NB :=
  (good_split (chkN_sound [] sk_nil 2 76876009301 111946633920000 111 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 76876009301 111946633920000 1389 NB (by decide +kernel) rfl (by decide)))

private theorem near263 : Good 2 89571130103 130265174016000 129 NB :=
  (chkN_sound [] sk_nil 2 89571130103 130265174016000 129 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 110729664773 160796074176000 159 NB :=
  (chkN_sound [] sk_nil 2 110729664773 160796074176000 159 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 114961371707 166902254208000 165 NB :=
  (chkN_sound [] sk_nil 2 114961371707 166902254208000 165 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 136119906377 197433154368000 195 NB :=
  (chkN_sound [] sk_nil 2 136119906377 197433154368000 195 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 140351613311 203539334400000 201 NB :=
  (chkN_sound [] sk_nil 2 140351613311 203539334400000 201 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 148815027179 215751694464000 213 NB :=
  (chkN_sound [] sk_nil 2 148815027179 215751694464000 213 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 169973561849 246282594624000 243 NB :=
  (chkN_sound [] sk_nil 2 169973561849 246282594624000 243 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 195363803453 282919674816000 279 NB :=
  (chkN_sound [] sk_nil 2 195363803453 282919674816000 279 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 3 705284489 1017696672000 25 NB :=
  (good_split (chkN_sound [(2, 76876009301, 111946633920000, 111), (2, 89571130103, 130265174016000, 129), (2, 110729664773, 160796074176000, 159), (2, 114961371707, 166902254208000, 165), (2, 136119906377, 197433154368000, 195), (2, 140351613311, 203539334400000, 201), (2, 148815027179, 215751694464000, 213), (2, 169973561849, 246282594624000, 243), (2, 195363803453, 282919674816000, 279)] (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 sk_nil))))))))) 3 705284489 1017696672000 25 289 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 705284489 1017696672000 289 NB (by decide +kernel) rfl (by decide)))

private theorem near272 : Good 2 1768148213923 2574781380996000 111 NB :=
  (chkN_sound [] sk_nil 2 1768148213923 2574781380996000 111 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 1833034386911 2668409794850400 115 NB :=
  (chkN_sound [] sk_nil 2 1833034386911 2668409794850400 115 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 2060135992369 2996109243340800 129 NB :=
  (chkN_sound [] sk_nil 2 2060135992369 2996109243340800 129 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 2125022165357 3089737657195200 133 NB :=
  (chkN_sound [] sk_nil 2 2125022165357 3089737657195200 133 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 2449453030297 3557879726467200 153 NB :=
  (chkN_sound [] sk_nil 2 2449453030297 3557879726467200 153 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 2546782289779 3698322347248800 159 NB :=
  (chkN_sound [] sk_nil 2 2546782289779 3698322347248800 159 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 2644111549261 3838764968030400 165 NB :=
  (chkN_sound [] sk_nil 2 2644111549261 3838764968030400 165 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 2806326981731 4072836002666400 175 NB :=
  (chkN_sound [] sk_nil 2 2806326981731 4072836002666400 175 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 3098314760177 4494163865011200 193 NB :=
  (chkN_sound [] sk_nil 2 3098314760177 4494163865011200 193 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 3130757846671 4540978071938400 195 NB :=
  (chkN_sound [] sk_nil 2 3130757846671 4540978071938400 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 3 16221543247 23407103463600 25 NB :=
  (good_split (chkN_sound [(2, 1768148213923, 2574781380996000, 111), (2, 1833034386911, 2668409794850400, 115), (2, 2060135992369, 2996109243340800, 129), (2, 2125022165357, 3089737657195200, 133), (2, 2449453030297, 3557879726467200, 153), (2, 2546782289779, 3698322347248800, 159), (2, 2644111549261, 3838764968030400, 165), (2, 2806326981731, 4072836002666400, 175), (2, 3098314760177, 4494163865011200, 193), (2, 3130757846671, 4540978071938400, 195)] (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 sk_nil)))))))))) 3 16221543247 23407103463600 25 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16221543247 23407103463600 195 NB (by decide +kernel) rfl (by decide)))

private theorem near283 : Good 2 112629881 163215504000 69 NB :=
  (chkN_sound [] sk_nil 2 112629881 163215504000 69 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 505595535809 732837612960000 69 NB :=
  (chkN_sound [] sk_nil 2 505595535809 732837612960000 69 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 8474137763 12272365764000 73 NB :=
  (chkN_sound [] sk_nil 2 8474137763 12272365764000 73 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 122716139 177616872000 75 NB :=
  (chkN_sound [] sk_nil 2 122716139 177616872000 75 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 47738664245363 69108951126708000 75 NB :=
  (chkN_sound [] sk_nil 2 47738664245363 69108951126708000 75 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 132802397 192018240000 81 NB :=
  (chkN_sound [] sk_nil 2 132802397 192018240000 81 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 828819759677 1198577854080000 81 NB :=
  (chkN_sound [] sk_nil 2 828819759677 1198577854080000 81 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 65476761014483 94687652872548000 81 NB :=
  (chkN_sound [] sk_nil 2 65476761014483 94687652872548000 81 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 11580705227 16736789844000 85 NB :=
  (chkN_sound [] sk_nil 2 11580705227 16736789844000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 3 1681043 2400228000 31 NB :=
  (good_split (chkN_sound [(2, 112629881, 163215504000, 69), (2, 505595535809, 732837612960000, 69), (2, 8474137763, 12272365764000, 73), (2, 122716139, 177616872000, 75), (2, 47738664245363, 69108951126708000, 75), (2, 132802397, 192018240000, 81), (2, 828819759677, 1198577854080000, 81), (2, 65476761014483, 94687652872548000, 81), (2, 11580705227, 16736789844000, 85)] (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 sk_nil))))))))) 3 1681043 2400228000 31 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1681043 2400228000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near293 : Good 2 103204272899 149553406224000 75 NB :=
  (chkN_sound [] sk_nil 2 103204272899 149553406224000 75 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 111686815877 161679358080000 81 NB :=
  (chkN_sound [] sk_nil 2 111686815877 161679358080000 81 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 9739373095907 14092377048648000 85 NB :=
  (chkN_sound [] sk_nil 2 9739373095907 14092377048648000 85 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 11198370488123 16190166719736000 91 NB :=
  (chkN_sound [] sk_nil 2 11198370488123 16190166719736000 91 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 14421736819763 20822280328728000 103 NB :=
  (chkN_sound [] sk_nil 2 14421736819763 20822280328728000 103 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 154099530767 222309117360000 111 NB :=
  (chkN_sound [] sk_nil 2 154099530767 222309117360000 111 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 24261486674243 34949014240968000 133 NB :=
  (chkN_sound [] sk_nil 2 24261486674243 34949014240968000 133 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 3 1413757163 2020991976000 31 NB :=
  (chkN_sound [(2, 103204272899, 149553406224000, 75), (2, 111686815877, 161679358080000, 81), (2, 9739373095907, 14092377048648000, 85), (2, 11198370488123, 16190166719736000, 91), (2, 14421736819763, 20822280328728000, 103), (2, 154099530767, 222309117360000, 111), (2, 24261486674243, 34949014240968000, 133)] (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 sk_nil))))))) 3 1413757163 2020991976000 31 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 2418938505893 3516530838696000 61 NB :=
  (chkN_sound [] sk_nil 2 2418938505893 3516530838696000 61 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 4140894730427 5978102425783200 103 NB :=
  (chkN_sound [] sk_nil 2 4140894730427 5978102425783200 103 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 4468886392243 6446973204276000 111 NB :=
  (chkN_sound [] sk_nil 2 4468886392243 6446973204276000 111 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 5206867631329 7501932455884800 129 NB :=
  (chkN_sound [] sk_nil 2 5206867631329 7501932455884800 129 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 5370863462237 7736367845131200 133 NB :=
  (chkN_sound [] sk_nil 2 5370863462237 7736367845131200 133 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 5616857208599 8088020929000800 139 NB :=
  (chkN_sound [] sk_nil 2 5616857208599 8088020929000800 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near307 : Good 3 40998957727 58608847311600 31 NB :=
  (good_split (chkN_sound [(2, 2418938505893, 3516530838696000, 61), (2, 4140894730427, 5978102425783200, 103), (2, 4468886392243, 6446973204276000, 111), (2, 5206867631329, 7501932455884800, 129), (2, 5370863462237, 7736367845131200, 133), (2, 5616857208599, 8088020929000800, 139)] (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 sk_nil)))))) 3 40998957727 58608847311600 31 149 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40998957727 58608847311600 149 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near308 : Good 2 77270011 112650700800 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 3485 5205 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 5205 6925 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 6925 8645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 8645 10365 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 10365 12085 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 12085 13085 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 13085 13815 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 13815 14553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 14553 15289 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 15289 16023 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 16023 16759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 16759 17483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 17483 18207 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 18207 18943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 18943 19663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 19663 20389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 20389 21129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 21129 21865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 21865 22589 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 22589 23343 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 23343 24055 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 77270011 112650700800 24055 24771 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 77270011 112650700800 24771 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))

private theorem near309 : Good 2 84457919 122891673600 49 NB :=
  (chkN_sound [] sk_nil 2 84457919 122891673600 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near310 : Good 2 3969522193 5778468902400 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 3969522193 5778468902400 49 1121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3969522193 5778468902400 1121 NB (by decide +kernel) rfl (by decide)))

private theorem near311 : Good 2 6255276937 9065821171200 61 NB :=
  (chkN_sound [] sk_nil 2 6255276937 9065821171200 61 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 120397459 174096537600 69 NB :=
  (chkN_sound [] sk_nil 2 120397459 174096537600 69 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 540464193451 781693453824000 69 NB :=
  (chkN_sound [] sk_nil 2 540464193451 781693453824000 69 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 36211100961217 52373463966451200 69 NB :=
  (chkN_sound [] sk_nil 2 36211100961217 52373463966451200 69 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 9058561057 13090523481600 73 NB :=
  (chkN_sound [] sk_nil 2 9058561057 13090523481600 73 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 45664206288337 65989513208256000 73 NB :=
  (chkN_sound [] sk_nil 2 45664206288337 65989513208256000 73 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 885979743103 1278483044352000 81 NB :=
  (chkN_sound [] sk_nil 2 885979743103 1278483044352000 81 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 12379374553 17852575833600 85 NB :=
  (chkN_sound [] sk_nil 2 12379374553 17852575833600 85 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 14233854817 20510108275200 91 NB :=
  (chkN_sound [] sk_nil 2 14233854817 20510108275200 91 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 112746364005457 162460798069747200 91 NB :=
  (chkN_sound [] sk_nil 2 112746364005457 162460798069747200 91 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 16907756593 24340232102400 99 NB :=
  (chkN_sound [] sk_nil 2 16907756593 24340232102400 99 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 181494677 261144806400 103 NB :=
  (chkN_sound [] sk_nil 2 181494677 261144806400 103 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 18330962377 26378185689600 103 NB :=
  (chkN_sound [] sk_nil 2 18330962377 26378185689600 103 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 1851427200077 2664199314892800 103 NB :=
  (chkN_sound [] sk_nil 2 1851427200077 2664199314892800 103 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 19064128993 27427885401600 105 NB :=
  (chkN_sound [] sk_nil 2 19064128993 27427885401600 105 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 195870493 281626752000 111 NB :=
  (chkN_sound [] sk_nil 2 195870493 281626752000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near327 : Good 3 1796977 2560243200 33 NB :=
  (good_split (chkN_sound [(2, 77270011, 112650700800, 45), (2, 84457919, 122891673600, 49), (2, 3969522193, 5778468902400, 49), (2, 6255276937, 9065821171200, 61), (2, 120397459, 174096537600, 69), (2, 540464193451, 781693453824000, 69), (2, 36211100961217, 52373463966451200, 69), (2, 9058561057, 13090523481600, 73), (2, 45664206288337, 65989513208256000, 73)] (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 sk_nil))))))))) 3 1796977 2560243200 33 73 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 885979743103, 1278483044352000, 81), (2, 12379374553, 17852575833600, 85), (2, 14233854817, 20510108275200, 91), (2, 112746364005457, 162460798069747200, 91), (2, 16907756593, 24340232102400, 99), (2, 181494677, 261144806400, 103), (2, 18330962377, 26378185689600, 103), (2, 1851427200077, 2664199314892800, 103), (2, 19064128993, 27427885401600, 105), (2, 195870493, 281626752000, 111)] (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 sk_nil)))))))))) 3 1796977 2560243200 73 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1796977 2560243200 111 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near328 : Good 2 123055187983 179313113127600 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 123055187983 179313113127600 49 1769 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 123055187983 179313113127600 1769 2751 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 123055187983 179313113127600 2751 NB (by decide +kernel) rfl (by decide))))

private theorem near329 : Good 2 4066558951 5879118463200 75 NB :=
  (chkN_sound [] sk_nil 2 4066558951 5879118463200 75 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 4400796673 6355803744000 81 NB :=
  (chkN_sound [] sk_nil 2 4400796673 6355803744000 81 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 27465372036193 39672926970048000 81 NB :=
  (chkN_sound [] sk_nil 2 27465372036193 39672926970048000 81 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 383760611143 553987743836400 85 NB :=
  (chkN_sound [] sk_nil 2 383760611143 553987743836400 85 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 441249499327 636454297414800 91 NB :=
  (chkN_sound [] sk_nil 2 441249499327 636454297414800 91 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 568259833687 818548074680400 103 NB :=
  (chkN_sound [] sk_nil 2 568259833687 818548074680400 103 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 6071985283 8739230148000 111 NB :=
  (chkN_sound [] sk_nil 2 6071985283 8739230148000 111 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 3 55706287 79447546800 33 NB :=
  (chkN_sound [(2, 123055187983, 179313113127600, 49), (2, 4066558951, 5879118463200, 75), (2, 4400796673, 6355803744000, 81), (2, 27465372036193, 39672926970048000, 81), (2, 383760611143, 553987743836400, 85), (2, 441249499327, 636454297414800, 91), (2, 568259833687, 818548074680400, 103), (2, 6071985283, 8739230148000, 111)] (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 sk_nil)))))))) 3 55706287 79447546800 33 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 3586760701069 5191912384824000 69 NB :=
  (chkN_sound [] sk_nil 2 3586760701069 5191912384824000 69 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 4229165602753 6108132217440000 81 NB :=
  (chkN_sound [] sk_nil 2 4229165602753 6108132217440000 81 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 5406907922507 7787868577236000 103 NB :=
  (chkN_sound [] sk_nil 2 5406907922507 7787868577236000 103 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 5835177856963 8398681798980000 111 NB :=
  (chkN_sound [] sk_nil 2 5835177856963 8398681798980000 111 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 6049312824191 8704088409852000 115 NB :=
  (chkN_sound [] sk_nil 2 6049312824191 8704088409852000 115 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 6798785209489 9773011547904000 129 NB :=
  (chkN_sound [] sk_nil 2 6798785209489 9773011547904000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near343 : Good 3 53533741807 76351652718000 33 NB :=
  (good_split (chkN_sound [(2, 3586760701069, 5191912384824000, 69), (2, 4229165602753, 6108132217440000, 81), (2, 5406907922507, 7787868577236000, 103), (2, 5835177856963, 8398681798980000, 111), (2, 6049312824191, 8704088409852000, 115), (2, 6798785209489, 9773011547904000, 129)] (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 sk_nil)))))) 3 53533741807 76351652718000 33 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 53533741807 76351652718000 133 NB (by decide +kernel) rfl (by decide)))

private theorem near344 : Good 2 3605373499 5238417602400 43 NB :=
  (chkN_sound [] sk_nil 2 3605373499 5238417602400 43 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 92225497 133772707200 45 NB :=
  (chkN_sound [] sk_nil 2 92225497 133772707200 45 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 7332572589979 10641621898048800 45 NB :=
  (chkN_sound [] sk_nil 2 7332572589979 10641621898048800 45 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 100804613 145933862400 49 NB :=
  (chkN_sound [] sk_nil 2 100804613 145933862400 49 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 10465837335499 15158153327776800 49 NB :=
  (chkN_sound [] sk_nil 2 10465837335499 15158153327776800 49 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 126541961 182417328000 61 NB :=
  (chkN_sound [] sk_nil 2 126541961 182417328000 61 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 7465975699 10765662640800 61 NB :=
  (chkN_sound [] sk_nil 2 7465975699 10765662640800 61 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 440492566241 635177136096000 61 NB :=
  (chkN_sound [] sk_nil 2 440492566241 635177136096000 61 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 25989061408219 37475454069952800 61 NB :=
  (chkN_sound [] sk_nil 2 25989061408219 37475454069952800 61 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 143700193 206739638400 69 NB :=
  (chkN_sound [] sk_nil 2 143700193 206739638400 69 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 645070166377 928260976416000 69 NB :=
  (chkN_sound [] sk_nil 2 645070166377 928260976416000 69 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 43219701147259 62193488460160800 69 NB :=
  (chkN_sound [] sk_nil 2 43219701147259 62193488460160800 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near356 : Good 3 2144779 3040288800 39 NB :=
  (good_split (chkN_sound [(2, 3605373499, 5238417602400, 43), (2, 92225497, 133772707200, 45), (2, 7332572589979, 10641621898048800, 45), (2, 100804613, 145933862400, 49), (2, 10465837335499, 15158153327776800, 49), (2, 126541961, 182417328000, 61), (2, 7465975699, 10765662640800, 61), (2, 440492566241, 635177136096000, 61), (2, 25989061408219, 37475454069952800, 61), (2, 143700193, 206739638400, 69), (2, 645070166377, 928260976416000, 69), (2, 43219701147259, 62193488460160800, 69)] (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 sk_nil)))))))))))) 3 2144779 3040288800 39 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2144779 3040288800 69 NB (by decide +kernel) rfl (by decide)))

private theorem near357 : Good 2 5429038331899 7884715376808000 45 NB :=
  (chkN_sound [] sk_nil 2 5429038331899 7884715376808000 45 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 138001515197 199929391488000 49 NB :=
  (chkN_sound [] sk_nil 2 138001515197 199929391488000 49 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 10220920731931 14748957817896000 61 NB :=
  (chkN_sound [] sk_nil 2 10220920731931 14748957817896000 61 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 196725564217 283233304608000 69 NB :=
  (chkN_sound [] sk_nil 2 196725564217 283233304608000 69 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 14801396555491 21296645389128000 73 NB :=
  (chkN_sound [] sk_nil 2 14801396555491 21296645389128000 73 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 15647022861379 22504552129368000 75 NB :=
  (chkN_sound [] sk_nil 2 15647022861379 22504552129368000 75 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 231959993629 333215652480000 81 NB :=
  (chkN_sound [] sk_nil 2 231959993629 333215652480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 20227498684939 29043909309288000 85 NB :=
  (chkN_sound [] sk_nil 2 20227498684939 29043909309288000 85 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 23257659614371 33367382400216000 91 NB :=
  (chkN_sound [] sk_nil 2 23257659614371 33367382400216000 91 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 296556447551 424849956912000 103 NB :=
  (chkN_sound [] sk_nil 2 296556447551 424849956912000 103 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 29952201202651 42914010843768000 103 NB :=
  (chkN_sound [] sk_nil 2 29952201202651 42914010843768000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 3 2936202451 4165195656000 39 NB :=
  (good_split (chkN_sound [(2, 5429038331899, 7884715376808000, 45), (2, 138001515197, 199929391488000, 49), (2, 10220920731931, 14748957817896000, 61), (2, 196725564217, 283233304608000, 69), (2, 14801396555491, 21296645389128000, 73), (2, 15647022861379, 22504552129368000, 75), (2, 231959993629, 333215652480000, 81), (2, 20227498684939, 29043909309288000, 85), (2, 23257659614371, 33367382400216000, 91), (2, 296556447551, 424849956912000, 103), (2, 29952201202651, 42914010843768000, 103)] (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 sk_nil))))))))))) 3 2936202451 4165195656000 39 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2936202451 4165195656000 103 NB (by decide +kernel) rfl (by decide)))

private theorem near369 : Good 2 8582519764273 12328985542368000 81 NB :=
  (chkN_sound [] sk_nil 2 8582519764273 12328985542368000 81 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 3 108639490687 154112319279600 39 NB :=
  (chkN_sound [(2, 8582519764273, 12328985542368000, 81)] (sk_cons near369 sk_nil) 3 108639490687 154112319279600 39 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 4579798769 6616948550400 49 NB :=
  (chkN_sound [] sk_nil 2 4579798769 6616948550400 49 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 215250542143 311134434963600 49 NB :=
  (chkN_sound [] sk_nil 2 215250542143 311134434963600 49 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 339197436487 488137808686800 61 NB :=
  (chkN_sound [] sk_nil 2 339197436487 488137808686800 61 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 20012648752733 28800268565616000 61 NB :=
  (chkN_sound [] sk_nil 2 20012648752733 28800268565616000 61 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 6528649309 9374010446400 69 NB :=
  (chkN_sound [] sk_nil 2 6528649309 9374010446400 69 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 29307106748101 42089306904336000 69 NB :=
  (chkN_sound [] sk_nil 2 29307106748101 42089306904336000 69 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 491207778607 704842873712400 73 NB :=
  (chkN_sound [] sk_nil 2 491207778607 704842873712400 73 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 7113304471 10201129015200 75 NB :=
  (chkN_sound [] sk_nil 2 7113304471 10201129015200 75 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 519271226383 744820271204400 75 NB :=
  (chkN_sound [] sk_nil 2 519271226383 744820271204400 75 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 7697959633 11028247584000 81 NB :=
  (chkN_sound [] sk_nil 2 7697959633 11028247584000 81 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 48042966069553 68838321419328000 81 NB :=
  (chkN_sound [] sk_nil 2 48042966069553 68838321419328000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near382 : Good 3 97442527 137853094800 43 NB :=
  (good_split (chkN_sound [(2, 4579798769, 6616948550400, 49), (2, 215250542143, 311134434963600, 49), (2, 339197436487, 488137808686800, 61), (2, 20012648752733, 28800268565616000, 61), (2, 6528649309, 9374010446400, 69), (2, 29307106748101, 42089306904336000, 69), (2, 491207778607, 704842873712400, 73), (2, 7113304471, 10201129015200, 75), (2, 519271226383, 744820271204400, 75), (2, 7697959633, 11028247584000, 81), (2, 48042966069553, 68838321419328000, 81)] (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 sk_nil))))))))))) 3 97442527 137853094800 43 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 97442527 137853094800 81 NB (by decide +kernel) rfl (by decide)))

private theorem near383 : Good 3 163800887887 231734412678000 43 NB :=
  (chkN_sound [] sk_nil 3 163800887887 231734412678000 43 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 8676674461 12465504110400 61 NB :=
  (chkN_sound [] sk_nil 2 8676674461 12465504110400 61 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 511923793199 735468262848000 61 NB :=
  (chkN_sound [] sk_nil 2 511923793199 735468262848000 61 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 167002927 239382739200 69 NB :=
  (chkN_sound [] sk_nil 2 167002927 239382739200 69 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 749676139303 1074828499008000 69 NB :=
  (chkN_sound [] sk_nil 2 749676139303 1074828499008000 69 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 50228301333301 72013512953870400 69 NB :=
  (chkN_sound [] sk_nil 2 50228301333301 72013512953870400 69 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 12565100821 17999469787200 73 NB :=
  (chkN_sound [] sk_nil 2 12565100821 17999469787200 73 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 63340673238661 90735580661352000 73 NB :=
  (chkN_sound [] sk_nil 2 63340673238661 90735580661352000 73 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 181958413 260504745600 75 NB :=
  (chkN_sound [] sk_nil 2 181958413 260504745600 75 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 13282964149 19020366763200 75 NB :=
  (chkN_sound [] sk_nil 2 13282964149 19020366763200 75 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 70784915950021 101359794985838400 75 NB :=
  (chkN_sound [] sk_nil 2 70784915950021 101359794985838400 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near394 : Good 3 2492581 3520334400 45 NB :=
  (good_split (chkN_sound [(2, 8676674461, 12465504110400, 61), (2, 511923793199, 735468262848000, 61), (2, 167002927, 239382739200, 69), (2, 749676139303, 1074828499008000, 69), (2, 50228301333301, 72013512953870400, 69), (2, 12565100821, 17999469787200, 73), (2, 63340673238661, 90735580661352000, 73), (2, 181958413, 260504745600, 75), (2, 13282964149, 19020366763200, 75), (2, 70784915950021, 101359794985838400, 75)] (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 sk_nil)))))))))) 3 2492581 3520334400 45 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2492581 3520334400 75 NB (by decide +kernel) rfl (by decide)))

private theorem near395 : Good 3 107180983 151454386800 45 NB :=
  (chkN_sound [] sk_nil 3 107180983 151454386800 45 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 3 4608782269 6512618640000 45 NB :=
  (chkN_sound [] sk_nil 3 4608782269 6512618640000 45 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 3 2724449 3840364800 49 NB :=
  (chkN_sound [] sk_nil 3 2724449 3840364800 49 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 3 128049103 180577153200 49 NB :=
  (chkN_sound [] sk_nil 3 128049103 180577153200 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 4 57967 80007600 17 NB :=
  (good_split (chkN_sound [(3, 1101373, 1600152000, 21), (3, 20926087, 30482895600, 21), (3, 397595653, 579255024000, 21), (3, 1333241, 1920182400, 25), (3, 705284489, 1017696672000, 25), (3, 16221543247, 23407103463600, 25), (3, 1681043, 2400228000, 31), (3, 1413757163, 2020991976000, 31), (3, 40998957727, 58608847311600, 31), (3, 1796977, 2560243200, 33), (3, 55706287, 79447546800, 33), (3, 53533741807, 76351652718000, 33)] (sk_cons near97 (sk_cons near238 (sk_cons near249 (sk_cons near261 (sk_cons near271 (sk_cons near282 (sk_cons near292 (sk_cons near300 (sk_cons near307 (sk_cons near327 (sk_cons near336 (sk_cons near343 sk_nil)))))))))))) 4 57967 80007600 17 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 2144779, 3040288800, 39), (3, 2936202451, 4165195656000, 39), (3, 108639490687, 154112319279600, 39), (3, 97442527, 137853094800, 43), (3, 163800887887, 231734412678000, 43), (3, 2492581, 3520334400, 45), (3, 107180983, 151454386800, 45), (3, 4608782269, 6512618640000, 45), (3, 2724449, 3840364800, 49), (3, 128049103, 180577153200, 49)] (sk_cons near356 (sk_cons near368 (sk_cons near370 (sk_cons near382 (sk_cons near383 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 sk_nil)))))))))) 4 57967 80007600 33 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 57967 80007600 49 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 2 61609704247 89821970528000 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 61609704247 89821970528000 333 2053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61609704247 89821970528000 2053 3773 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 61609704247 89821970528000 3773 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 2 64587816839 94150740192000 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 64587816839 94150740192000 349 2069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 64587816839 94150740192000 2069 3789 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 64587816839 94150740192000 3789 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near402 : Good 2 65704609061 95774028816000 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 65704609061 95774028816000 355 2075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 65704609061 95774028816000 2075 3795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 65704609061 95774028816000 3795 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near403 : Good 2 66821401283 97397317440000 361 NB :=
  (good_split (chkN_sound [] sk_nil 2 66821401283 97397317440000 361 2081 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 66821401283 97397317440000 2081 3651 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 66821401283 97397317440000 3651 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near404 : Good 2 67193665357 97938413648000 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 67193665357 97938413648000 363 2083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 67193665357 97938413648000 2083 3471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 67193665357 97938413648000 3471 4147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 67193665357 97938413648000 4147 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near405 : Good 2 68310457579 99561702272000 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 68310457579 99561702272000 369 2089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 68310457579 99561702272000 2089 3255 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 68310457579 99561702272000 3255 3933 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 68310457579 99561702272000 3933 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near406 : Good 2 69427249801 101184990896000 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 69427249801 101184990896000 375 2095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 69427249801 101184990896000 2095 3055 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 69427249801 101184990896000 3055 3741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 69427249801 101184990896000 3741 4441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 69427249801 101184990896000 4441 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near407 : Good 2 71288570171 103890471936000 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 71288570171 103890471936000 385 2105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 71288570171 103890471936000 2105 2841 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 71288570171 103890471936000 2841 3565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 71288570171 103890471936000 3565 4277 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 71288570171 103890471936000 4277 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 2 73894418689 107678145392000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 73894418689 107678145392000 399 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73894418689 107678145392000 1915 2595 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73894418689 107678145392000 2595 3271 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73894418689 107678145392000 3271 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near409 : Good 2 74638946837 108760337808000 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 74638946837 108760337808000 403 1883 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 74638946837 108760337808000 1883 2631 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 74638946837 108760337808000 2631 3351 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 74638946837 108760337808000 3351 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near410 : Good 2 76128003133 110924722640000 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 76128003133 110924722640000 411 1803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76128003133 110924722640000 1803 2479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 76128003133 110924722640000 2479 3171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 76128003133 110924722640000 3171 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near411 : Good 2 78361587577 114171299888000 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 78361587577 114171299888000 423 1693 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 78361587577 114171299888000 1693 2369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 78361587577 114171299888000 2369 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near412 : Good 2 81339700169 118500069552000 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 81339700169 118500069552000 439 1645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 81339700169 118500069552000 1645 2383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 81339700169 118500069552000 2383 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 2 81711964243 119041165760000 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 81711964243 119041165760000 441 1599 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 81711964243 119041165760000 1599 2271 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 81711964243 119041165760000 2271 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 2 82456492391 120123358176000 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 82456492391 120123358176000 445 1623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 82456492391 120123358176000 1623 2365 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 82456492391 120123358176000 2365 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near415 : Good 2 83573284613 121746646800000 451 NB :=
  (good_split (chkN_sound [] sk_nil 2 83573284613 121746646800000 451 1713 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 83573284613 121746646800000 1713 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near416 : Good 2 85062340909 123911031632000 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 85062340909 123911031632000 459 1539 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 85062340909 123911031632000 1539 2209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 85062340909 123911031632000 2209 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near417 : Good 2 86179133131 125534320256000 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 86179133131 125534320256000 465 1525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 86179133131 125534320256000 1525 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near418 : Good 2 89157245723 129863089920000 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 89157245723 129863089920000 481 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 89157245723 129863089920000 1515 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near419 : Good 2 90646302019 132027474752000 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 90646302019 132027474752000 489 1465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 90646302019 132027474752000 1465 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 2 91390830167 133109667168000 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 91390830167 133109667168000 493 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 91390830167 133109667168000 1491 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 2 92879886463 135274052000000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 92879886463 135274052000000 501 1441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 92879886463 135274052000000 1441 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near422 : Good 2 94741206833 137979533040000 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 94741206833 137979533040000 511 1487 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 94741206833 137979533040000 1487 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near423 : Good 2 96974791277 141226110288000 523 NB :=
  (good_split (chkN_sound [] sk_nil 2 96974791277 141226110288000 523 1629 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 96974791277 141226110288000 1629 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near424 : Good 2 97347055351 141767206496000 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 97347055351 141767206496000 525 1411 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 97347055351 141767206496000 1411 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near425 : Good 2 98091583499 142849398912000 529 NB :=
  (good_split (chkN_sound [] sk_nil 2 98091583499 142849398912000 529 1469 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98091583499 142849398912000 1469 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near426 : Good 2 98463847573 143390495120000 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 98463847573 143390495120000 531 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 98463847573 143390495120000 1425 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near427 : Good 2 100697432017 146637072368000 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 100697432017 146637072368000 543 1375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 100697432017 146637072368000 1375 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near428 : Good 2 101814224239 148260360992000 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 101814224239 148260360992000 549 1375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 101814224239 148260360992000 1375 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 2 102558752387 149342553408000 553 NB :=
  (good_split (chkN_sound [] sk_nil 2 102558752387 149342553408000 553 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 102558752387 149342553408000 1453 NB (by decide +kernel) rfl (by decide)))

private theorem near430 : Good 2 103675544609 150965842032000 559 NB :=
  (chkN_sound [] sk_nil 2 103675544609 150965842032000 559 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near431 : Good 2 104792336831 152589130656000 565 NB :=
  (good_split (chkN_sound [] sk_nil 2 104792336831 152589130656000 565 1445 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 104792336831 152589130656000 1445 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near432 : Good 2 107398185349 156376804112000 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 107398185349 156376804112000 579 1387 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 107398185349 156376804112000 1387 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near433 : Good 2 109631769793 159623381360000 591 NB :=
  (good_split (chkN_sound [] sk_nil 2 109631769793 159623381360000 591 1375 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 109631769793 159623381360000 1375 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near434 : Good 2 111493090163 162328862400000 601 NB :=
  (good_split (chkN_sound [] sk_nil 2 111493090163 162328862400000 601 1397 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 111493090163 162328862400000 1397 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near435 : Good 2 114098938681 166116535856000 615 NB :=
  (good_split (chkN_sound [] sk_nil 2 114098938681 166116535856000 615 1329 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 114098938681 166116535856000 1329 NB (by decide +kernel) rfl (by decide)))

private theorem near436 : Good 2 114843466829 167198728272000 619 NB :=
  (chkN_sound [] sk_nil 2 114843466829 167198728272000 619 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near437 : Good 2 115215730903 167739824480000 621 NB :=
  (good_split (chkN_sound [] sk_nil 2 115215730903 167739824480000 621 1357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 115215730903 167739824480000 1357 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near438 : Good 2 117449315347 170986401728000 633 NB :=
  (good_split (chkN_sound [] sk_nil 2 117449315347 170986401728000 633 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 117449315347 170986401728000 1323 NB (by decide +kernel) rfl (by decide)))

private theorem near439 : Good 2 119310635717 173691882768000 643 NB :=
  (chkN_sound [] sk_nil 2 119310635717 173691882768000 643 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 121544220161 176938460016000 655 NB :=
  (chkN_sound [] sk_nil 2 121544220161 176938460016000 655 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 122661012383 178561748640000 661 NB :=
  (chkN_sound [] sk_nil 2 122661012383 178561748640000 661 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 123033276457 179102844848000 663 NB :=
  (chkN_sound [] sk_nil 2 123033276457 179102844848000 663 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 124150068679 180726133472000 669 NB :=
  (chkN_sound [] sk_nil 2 124150068679 180726133472000 669 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 125266860901 182349422096000 675 NB :=
  (chkN_sound [] sk_nil 2 125266860901 182349422096000 675 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 126011389049 183431614512000 679 NB :=
  (chkN_sound [] sk_nil 2 126011389049 183431614512000 679 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 128617237567 187219287968000 693 NB :=
  (chkN_sound [] sk_nil 2 128617237567 187219287968000 693 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 129734029789 188842576592000 699 NB :=
  (chkN_sound [] sk_nil 2 129734029789 188842576592000 699 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 130850822011 190465865216000 705 NB :=
  (chkN_sound [] sk_nil 2 130850822011 190465865216000 705 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 131967614233 192089153840000 711 NB :=
  (chkN_sound [] sk_nil 2 131967614233 192089153840000 711 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 136062519047 198041212128000 733 NB :=
  (chkN_sound [] sk_nil 2 136062519047 198041212128000 733 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 136434783121 198582308336000 735 NB :=
  (chkN_sound [] sk_nil 2 136434783121 198582308336000 735 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 137551575343 200205596960000 741 NB :=
  (chkN_sound [] sk_nil 2 137551575343 200205596960000 741 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 138296103491 201287789376000 745 NB :=
  (chkN_sound [] sk_nil 2 138296103491 201287789376000 745 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 139785159787 203452174208000 753 NB :=
  (chkN_sound [] sk_nil 2 139785159787 203452174208000 753 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 140901952009 205075462832000 759 NB :=
  (chkN_sound [] sk_nil 2 140901952009 205075462832000 759 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 141646480157 206157655248000 763 NB :=
  (chkN_sound [] sk_nil 2 141646480157 206157655248000 763 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 146485913119 213191905952000 789 NB :=
  (chkN_sound [] sk_nil 2 146485913119 213191905952000 789 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 148719497563 216438483200000 801 NB :=
  (chkN_sound [] sk_nil 2 148719497563 216438483200000 801 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 152069874229 221308349072000 819 NB :=
  (chkN_sound [] sk_nil 2 152069874229 221308349072000 819 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 154303458673 224554926320000 831 NB :=
  (chkN_sound [] sk_nil 2 154303458673 224554926320000 831 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 156537043117 227801503568000 843 NB :=
  (chkN_sound [] sk_nil 2 156537043117 227801503568000 843 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 158398363487 230506984608000 853 NB :=
  (chkN_sound [] sk_nil 2 158398363487 230506984608000 853 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 167332701263 243493293600000 901 NB :=
  (chkN_sound [] sk_nil 2 167332701263 243493293600000 901 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 167704965337 244034389808000 903 NB :=
  (chkN_sound [] sk_nil 2 167704965337 244034389808000 903 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 168821757559 245657678432000 909 NB :=
  (chkN_sound [] sk_nil 2 168821757559 245657678432000 909 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 171055342003 248904255680000 921 NB :=
  (chkN_sound [] sk_nil 2 171055342003 248904255680000 921 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 172916662373 251609736720000 931 NB :=
  (chkN_sound [] sk_nil 2 172916662373 251609736720000 931 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 175150246817 254856313968000 943 NB :=
  (chkN_sound [] sk_nil 2 175150246817 254856313968000 943 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 175522510891 255397410176000 945 NB :=
  (chkN_sound [] sk_nil 2 175522510891 255397410176000 945 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 177383831261 258102891216000 955 NB :=
  (chkN_sound [] sk_nil 2 177383831261 258102891216000 955 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near471 : Good 3 186132037 270548104000 21 NB :=
  (good_split (chkN_sound [(2, 61609704247, 89821970528000, 333), (2, 64587816839, 94150740192000, 349), (2, 65704609061, 95774028816000, 355), (2, 66821401283, 97397317440000, 361), (2, 67193665357, 97938413648000, 363), (2, 68310457579, 99561702272000, 369), (2, 69427249801, 101184990896000, 375), (2, 71288570171, 103890471936000, 385), (2, 73894418689, 107678145392000, 399), (2, 74638946837, 108760337808000, 403)] (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 sk_nil)))))))))) 3 186132037 270548104000 21 403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 76128003133, 110924722640000, 411), (2, 78361587577, 114171299888000, 423), (2, 81339700169, 118500069552000, 439), (2, 81711964243, 119041165760000, 441), (2, 82456492391, 120123358176000, 445), (2, 83573284613, 121746646800000, 451), (2, 85062340909, 123911031632000, 459), (2, 86179133131, 125534320256000, 465), (2, 89157245723, 129863089920000, 481), (2, 90646302019, 132027474752000, 489)] (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 sk_nil)))))))))) 3 186132037 270548104000 403 489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 91390830167, 133109667168000, 493), (2, 92879886463, 135274052000000, 501), (2, 94741206833, 137979533040000, 511), (2, 96974791277, 141226110288000, 523), (2, 97347055351, 141767206496000, 525), (2, 98091583499, 142849398912000, 529), (2, 98463847573, 143390495120000, 531), (2, 100697432017, 146637072368000, 543), (2, 101814224239, 148260360992000, 549), (2, 102558752387, 149342553408000, 553)] (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 sk_nil)))))))))) 3 186132037 270548104000 489 553 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 103675544609, 150965842032000, 559), (2, 104792336831, 152589130656000, 565), (2, 107398185349, 156376804112000, 579), (2, 109631769793, 159623381360000, 591), (2, 111493090163, 162328862400000, 601), (2, 114098938681, 166116535856000, 615), (2, 114843466829, 167198728272000, 619), (2, 115215730903, 167739824480000, 621), (2, 117449315347, 170986401728000, 633), (2, 119310635717, 173691882768000, 643)] (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 sk_nil)))))))))) 3 186132037 270548104000 553 643 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 121544220161, 176938460016000, 655), (2, 122661012383, 178561748640000, 661), (2, 123033276457, 179102844848000, 663), (2, 124150068679, 180726133472000, 669), (2, 125266860901, 182349422096000, 675), (2, 126011389049, 183431614512000, 679), (2, 128617237567, 187219287968000, 693), (2, 129734029789, 188842576592000, 699), (2, 130850822011, 190465865216000, 705), (2, 131967614233, 192089153840000, 711)] (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 sk_nil)))))))))) 3 186132037 270548104000 643 711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 136062519047, 198041212128000, 733), (2, 136434783121, 198582308336000, 735), (2, 137551575343, 200205596960000, 741), (2, 138296103491, 201287789376000, 745), (2, 139785159787, 203452174208000, 753), (2, 140901952009, 205075462832000, 759), (2, 141646480157, 206157655248000, 763), (2, 146485913119, 213191905952000, 789), (2, 148719497563, 216438483200000, 801), (2, 152069874229, 221308349072000, 819)] (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 sk_nil)))))))))) 3 186132037 270548104000 711 819 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 154303458673, 224554926320000, 831), (2, 156537043117, 227801503568000, 843), (2, 158398363487, 230506984608000, 853)] (sk_cons near460 (sk_cons near461 (sk_cons near462 sk_nil))) 3 186132037 270548104000 819 859 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 167332701263, 243493293600000, 901), (2, 167704965337, 244034389808000, 903), (2, 168821757559, 245657678432000, 909), (2, 171055342003, 248904255680000, 921), (2, 172916662373, 251609736720000, 931), (2, 175150246817, 254856313968000, 943), (2, 175522510891, 255397410176000, 945), (2, 177383831261, 258102891216000, 955)] (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 sk_nil)))))))) 3 186132037 270548104000 859 959 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 186132037 270548104000 959 NB (by decide +kernel) rfl (by decide))))))))))

private theorem near472 : Good 2 22757090629 33115087929600 103 NB :=
  (chkN_sound [] sk_nil 2 22757090629 33115087929600 103 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 2298466153529 3344948538614400 103 NB :=
  (chkN_sound [] sk_nil 2 2298466153529 3344948538614400 103 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 2390395786961 3478058205782400 105 NB :=
  (chkN_sound [] sk_nil 2 2390395786961 3478058205782400 105 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 24559632461 35712349728000 111 NB :=
  (chkN_sound [] sk_nil 2 24559632461 35712349728000 111 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 25460903377 37010980627200 115 NB :=
  (chkN_sound [] sk_nil 2 25460903377 37010980627200 115 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 28615351583 41556188774400 129 NB :=
  (chkN_sound [] sk_nil 2 28615351583 41556188774400 129 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 3634149651041 5277960632073600 129 NB :=
  (chkN_sound [] sk_nil 2 3634149651041 5277960632073600 129 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 29516622499 42854819673600 133 NB :=
  (chkN_sound [] sk_nil 2 29516622499 42854819673600 133 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 3866677547369 5614306034966400 133 NB :=
  (chkN_sound [] sk_nil 2 3866677547369 5614306034966400 133 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 35374883453 51295920518400 159 NB :=
  (chkN_sound [] sk_nil 2 35374883453 51295920518400 159 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 36726789827 53243866867200 165 NB :=
  (chkN_sound [] sk_nil 2 36726789827 53243866867200 165 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 6283886144081 9108921784713600 169 NB :=
  (chkN_sound [] sk_nil 2 6283886144081 9108921784713600 169 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 38979967117 56490444115200 175 NB :=
  (chkN_sound [] sk_nil 2 38979967117 56490444115200 175 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 6743534311241 9773171489654400 175 NB :=
  (chkN_sound [] sk_nil 2 6743534311241 9773171489654400 175 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 7381634119769 10695199428086400 183 NB :=
  (chkN_sound [] sk_nil 2 7381634119769 10695199428086400 183 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 43035686239 62334283161600 193 NB :=
  (chkN_sound [] sk_nil 2 43035686239 62334283161600 193 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 43486321697 62983598611200 195 NB :=
  (chkN_sound [] sk_nil 2 43486321697 62983598611200 195 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 8744355744761 12663923871273600 199 NB :=
  (chkN_sound [] sk_nil 2 8744355744761 12663923871273600 199 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 44838228071 64931544960000 201 NB :=
  (chkN_sound [] sk_nil 2 44838228071 64931544960000 201 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 8922807386129 12921702104764800 201 NB :=
  (chkN_sound [] sk_nil 2 8922807386129 12921702104764800 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near492 : Good 3 225317729 324657724800 25 NB :=
  (good_split (chkN_sound [(2, 22757090629, 33115087929600, 103), (2, 2298466153529, 3344948538614400, 103), (2, 2390395786961, 3478058205782400, 105), (2, 24559632461, 35712349728000, 111), (2, 25460903377, 37010980627200, 115), (2, 28615351583, 41556188774400, 129), (2, 3634149651041, 5277960632073600, 129), (2, 29516622499, 42854819673600, 133), (2, 3866677547369, 5614306034966400, 133)] (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 sk_nil))))))))) 3 225317729 324657724800 25 145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 35374883453, 51295920518400, 159), (2, 36726789827, 53243866867200, 165), (2, 6283886144081, 9108921784713600, 169), (2, 38979967117, 56490444115200, 175), (2, 6743534311241, 9773171489654400, 175), (2, 7381634119769, 10695199428086400, 183), (2, 43035686239, 62334283161600, 193), (2, 43486321697, 62983598611200, 195), (2, 8744355744761, 12663923871273600, 199), (2, 44838228071, 64931544960000, 201), (2, 8922807386129, 12921702104764800, 201)] (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 sk_nil))))))))))) 3 225317729 324657724800 145 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 225317729 324657724800 201 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near493 : Good 3 119193078641 172068594144000 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 119193078641 172068594144000 25 177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 119193078641 172068594144000 177 NB (by decide +kernel) rfl (by decide)))

private theorem near494 : Good 2 988939105427 1437016254396000 61 NB :=
  (chkN_sound [] sk_nil 2 988939105427 1437016254396000 61 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 17329872287 25160973672000 63 NB :=
  (chkN_sound [] sk_nil 2 17329872287 25160973672000 63 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 19034449889 27595906608000 69 NB :=
  (chkN_sound [] sk_nil 2 19034449889 27595906608000 69 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 20739027491 30030839544000 75 NB :=
  (chkN_sound [] sk_nil 2 20739027491 30030839544000 75 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 1513949006843 2192657108868000 75 NB :=
  (chkN_sound [] sk_nil 2 1513949006843 2192657108868000 75 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 22443605093 32465772480000 81 NB :=
  (chkN_sound [] sk_nil 2 22443605093 32465772480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 1957139183363 2829797893788000 85 NB :=
  (chkN_sound [] sk_nil 2 1957139183363 2829797893788000 85 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 2250326530907 3251041291716000 91 NB :=
  (chkN_sound [] sk_nil 2 2250326530907 3251041291716000 91 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 28693722967 41393859912000 103 NB :=
  (chkN_sound [] sk_nil 2 28693722967 41393859912000 103 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 2898066019667 4181185673268000 103 NB :=
  (chkN_sound [] sk_nil 2 2898066019667 4181185673268000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near504 : Good 3 284096267 405822156000 31 NB :=
  (good_split (chkN_sound [(2, 988939105427, 1437016254396000, 61), (2, 17329872287, 25160973672000, 63), (2, 19034449889, 27595906608000, 69), (2, 20739027491, 30030839544000, 75), (2, 1513949006843, 2192657108868000, 75), (2, 22443605093, 32465772480000, 81), (2, 1957139183363, 2829797893788000, 85), (2, 2250326530907, 3251041291716000, 91), (2, 28693722967, 41393859912000, 103), (2, 2898066019667, 4181185673268000, 103)] (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 (sk_cons near503 sk_nil)))))))))) 3 284096267 405822156000 31 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 284096267 405822156000 103 NB (by decide +kernel) rfl (by decide)))

private theorem near505 : Good 2 24131421015247 34853630045904000 103 NB :=
  (chkN_sound [] sk_nil 2 24131421015247 34853630045904000 103 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 26042820699623 37587248088720000 111 NB :=
  (chkN_sound [] sk_nil 2 26042820699623 37587248088720000 111 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 26998520541811 38954057110128000 115 NB :=
  (chkN_sound [] sk_nil 2 26998520541811 38954057110128000 115 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 30343469989469 43737888685056000 129 NB :=
  (chkN_sound [] sk_nil 2 30343469989469 43737888685056000 129 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 32732719594939 47154911238576000 139 NB :=
  (chkN_sound [] sk_nil 2 32732719594939 47154911238576000 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near510 : Good 3 238924960547 341702255352000 31 NB :=
  (good_split (chkN_sound [(2, 24131421015247, 34853630045904000, 103), (2, 26042820699623, 37587248088720000, 111), (2, 26998520541811, 38954057110128000, 115), (2, 30343469989469, 43737888685056000, 129), (2, 32732719594939, 47154911238576000, 139)] (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 sk_nil))))) 3 238924960547 341702255352000 31 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 238924960547 341702255352000 139 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near511 : Good 2 14273388311 20778094387200 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 14273388311 20778094387200 49 1131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14273388311 20778094387200 1131 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near512 : Good 2 670849250617 977003313164800 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 670849250617 977003313164800 49 1241 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 670849250617 977003313164800 1241 NB (by decide +kernel) rfl (by decide)))

private theorem near513 : Good 2 20347170571 29435633715200 69 NB :=
  (chkN_sound [] sk_nil 2 20347170571 29435633715200 69 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 21561927023 31167141580800 73 NB :=
  (chkN_sound [] sk_nil 2 21561927023 31167141580800 73 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 1530896818633 2213299929203200 73 NB :=
  (chkN_sound [] sk_nil 2 1530896818633 2213299929203200 73 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 22169305249 32032895513600 75 NB :=
  (chkN_sound [] sk_nil 2 22169305249 32032895513600 75 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 1618359283177 2338834249459200 75 NB :=
  (chkN_sound [] sk_nil 2 1618359283177 2338834249459200 75 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 23991439927 34630157312000 81 NB :=
  (chkN_sound [] sk_nil 2 23991439927 34630157312000 81 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 2092114299457 3018451086707200 85 NB :=
  (chkN_sound [] sk_nil 2 2092114299457 3018451086707200 85 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 27028331057 38958926976000 91 NB :=
  (chkN_sound [] sk_nil 2 27028331057 38958926976000 91 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 2405521464073 3467777377830400 91 NB :=
  (chkN_sound [] sk_nil 2 2405521464073 3467777377830400 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near522 : Good 3 303689113 432876966400 33 NB :=
  (good_split (chkN_sound [(2, 14273388311, 20778094387200, 49), (2, 670849250617, 977003313164800, 49), (2, 20347170571, 29435633715200, 69), (2, 21561927023, 31167141580800, 73), (2, 1530896818633, 2213299929203200, 73), (2, 22169305249, 32032895513600, 75), (2, 1618359283177, 2338834249459200, 75), (2, 23991439927, 34630157312000, 81), (2, 2092114299457, 3018451086707200, 85), (2, 27028331057, 38958926976000, 91), (2, 2405521464073, 3467777377830400, 91)] (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 sk_nil))))))))))) 3 303689113 432876966400 33 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 303689113 432876966400 91 NB (by decide +kernel) rfl (by decide)))

private theorem near523 : Good 2 442475037641 644770241452800 49 NB :=
  (chkN_sound [] sk_nil 2 442475037641 644770241452800 49 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 687248462719 994020788906400 75 NB :=
  (chkN_sound [] sk_nil 2 687248462719 994020788906400 75 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 743734637737 1074617069088000 81 NB :=
  (chkN_sound [] sk_nil 2 743734637737 1074617069088000 81 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 64855543283167 93666310284382800 85 NB :=
  (chkN_sound [] sk_nil 2 64855543283167 93666310284382800 85 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 74571165386263 107609466755799600 91 NB :=
  (chkN_sound [] sk_nil 2 74571165386263 107609466755799600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near528 : Good 3 9414362503 13432713363600 33 NB :=
  (good_split (chkN_sound [(2, 442475037641, 644770241452800, 49), (2, 687248462719, 994020788906400, 75), (2, 743734637737, 1074617069088000, 81), (2, 64855543283167, 93666310284382800, 85), (2, 74571165386263, 107609466755799600, 91)] (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 sk_nil))))) 3 9414362503 13432713363600 33 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9414362503 13432713363600 99 NB (by decide +kernel) rfl (by decide)))

private theorem near529 : Good 2 609308121331 885693328064800 43 NB :=
  (chkN_sound [] sk_nil 2 609308121331 885693328064800 43 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 15586108993 22617821494400 45 NB :=
  (chkN_sound [] sk_nil 2 15586108993 22617821494400 45 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 21385591409 30842483856000 61 NB :=
  (chkN_sound [] sk_nil 2 21385591409 30842483856000 61 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 1261749893131 1820220588901600 61 NB :=
  (chkN_sound [] sk_nil 2 1261749893131 1820220588901600 61 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 22110526711 31870566651200 63 NB :=
  (chkN_sound [] sk_nil 2 22110526711 31870566651200 63 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 2 24285332617 34954815036800 69 NB :=
  (chkN_sound [] sk_nil 2 24285332617 34954815036800 69 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 2 109016858117713 156947119515232000 69 NB :=
  (chkN_sound [] sk_nil 2 109016858117713 156947119515232000 69 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 2 25735203221 37010980627200 73 NB :=
  (chkN_sound [] sk_nil 2 25735203221 37010980627200 73 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 1827199428691 2628293665928800 73 NB :=
  (chkN_sound [] sk_nil 2 1827199428691 2628293665928800 73 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 129731159437061 186609364322342400 73 NB :=
  (chkN_sound [] sk_nil 2 129731159437061 186609364322342400 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near539 : Good 3 362467651 514041397600 39 NB :=
  (good_split (chkN_sound [(2, 609308121331, 885693328064800, 43), (2, 15586108993, 22617821494400, 45), (2, 21385591409, 30842483856000, 61), (2, 1261749893131, 1820220588901600, 61), (2, 22110526711, 31870566651200, 63), (2, 24285332617, 34954815036800, 69), (2, 109016858117713, 156947119515232000, 69), (2, 25735203221, 37010980627200, 73), (2, 1827199428691, 2628293665928800, 73), (2, 129731159437061, 186609364322342400, 73)] (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 sk_nil)))))))))) 3 362467651 514041397600 39 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 362467651 514041397600 73 NB (by decide +kernel) rfl (by decide)))

private theorem near540 : Good 3 496218214219 704236714712000 39 NB :=
  (chkN_sound [] sk_nil 3 496218214219 704236714712000 39 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 57324366766303 82532633544143600 61 NB :=
  (chkN_sound [] sk_nil 2 57324366766303 82532633544143600 61 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 1004535010843 1445078587895200 63 NB :=
  (chkN_sound [] sk_nil 2 1004535010843 1445078587895200 63 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 1103341733221 1584924902852800 69 NB :=
  (chkN_sound [] sk_nil 2 1103341733221 1584924902852800 69 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 1169212881473 1678155779491200 73 NB :=
  (chkN_sound [] sk_nil 2 1169212881473 1678155779491200 73 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 83014114584583 119172368063034800 73 NB :=
  (chkN_sound [] sk_nil 2 83014114584583 119172368063034800 73 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 1202148455599 1724771217810400 75 NB :=
  (chkN_sound [] sk_nil 2 1202148455599 1724771217810400 75 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 87756837258727 125931606619318800 75 NB :=
  (chkN_sound [] sk_nil 2 87756837258727 125931606619318800 75 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 1300955177977 1864617532768000 81 NB :=
  (chkN_sound [] sk_nil 2 1300955177977 1864617532768000 81 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 1465633048607 2097694724364000 91 NB :=
  (chkN_sound [] sk_nil 2 1465633048607 2097694724364000 91 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 130441341326023 186718138187555600 91 NB :=
  (chkN_sound [] sk_nil 2 130441341326023 186718138187555600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near551 : Good 3 16467787063 23307719159600 43 NB :=
  (good_split (chkN_sound [(2, 57324366766303, 82532633544143600, 61), (2, 1004535010843, 1445078587895200, 63), (2, 1103341733221, 1584924902852800, 69), (2, 1169212881473, 1678155779491200, 73), (2, 83014114584583, 119172368063034800, 73), (2, 1202148455599, 1724771217810400, 75), (2, 87756837258727, 125931606619318800, 75), (2, 1300955177977, 1864617532768000, 81), (2, 1465633048607, 2097694724364000, 91), (2, 130441341326023, 186718138187555600, 91)] (sk_cons near541 (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 sk_nil)))))))))) 3 16467787063 23307719159600 43 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16467787063 23307719159600 91 NB (by decide +kernel) rfl (by decide)))

private theorem near552 : Good 2 25696017529 36902761385600 63 NB :=
  (chkN_sound [] sk_nil 2 25696017529 36902761385600 63 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 28223494663 40473996358400 69 NB :=
  (chkN_sound [] sk_nil 2 28223494663 40473996358400 69 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 29908479419 42854819673600 73 NB :=
  (chkN_sound [] sk_nil 2 29908479419 42854819673600 73 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 2123502038749 3043287402654400 73 NB :=
  (chkN_sound [] sk_nil 2 2123502038749 3043287402654400 73 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 150768644751179 216074000794291200 73 NB :=
  (chkN_sound [] sk_nil 2 150768644751179 216074000794291200 73 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 30750971797 44045231331200 75 NB :=
  (chkN_sound [] sk_nil 2 30750971797 44045231331200 75 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 2 2244820941181 3215897093006400 75 NB :=
  (chkN_sound [] sk_nil 2 2244820941181 3215897093006400 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near559 : Good 3 421246189 595205828800 45 NB :=
  (good_split (chkN_sound [(2, 25696017529, 36902761385600, 63), (2, 28223494663, 40473996358400, 69), (2, 29908479419, 42854819673600, 73), (2, 2123502038749, 3043287402654400, 73), (2, 150768644751179, 216074000794291200, 73), (2, 30750971797, 44045231331200, 75), (2, 2244820941181, 3215897093006400, 75)] (sk_cons near552 (sk_cons near553 (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 sk_nil))))))) 3 421246189 595205828800 45 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 421246189 595205828800 79 NB (by decide +kernel) rfl (by decide)))

private theorem near560 : Good 2 1430973304033 2048590243488000 81 NB :=
  (chkN_sound [] sk_nil 2 1430973304033 2048590243488000 81 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 3 18113586127 25607378043600 45 NB :=
  (chkN_sound [(2, 1430973304033, 2048590243488000, 81)] (sk_cons near560 sk_nil) 3 18113586127 25607378043600 45 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 3 778884203461 1101130783280000 45 NB :=
  (chkN_sound [] sk_nil 3 778884203461 1101130783280000 45 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 3 460431881 649315449600 49 NB :=
  (chkN_sound [] sk_nil 3 460431881 649315449600 49 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 3 21640298407 30531353536400 49 NB :=
  (chkN_sound [] sk_nil 3 21640298407 30531353536400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near565 : Good 4 9796423 13527405200 17 NB :=
  (good_split (chkN_sound [(3, 186132037, 270548104000, 21), (3, 225317729, 324657724800, 25), (3, 119193078641, 172068594144000, 25), (3, 284096267, 405822156000, 31), (3, 238924960547, 341702255352000, 31), (3, 303689113, 432876966400, 33), (3, 9414362503, 13432713363600, 33), (3, 362467651, 514041397600, 39), (3, 496218214219, 704236714712000, 39), (3, 16467787063, 23307719159600, 43)] (sk_cons near471 (sk_cons near492 (sk_cons near493 (sk_cons near504 (sk_cons near510 (sk_cons near522 (sk_cons near528 (sk_cons near539 (sk_cons near540 (sk_cons near551 sk_nil)))))))))) 4 9796423 13527405200 17 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 421246189, 595205828800, 45), (3, 18113586127, 25607378043600, 45), (3, 778884203461, 1101130783280000, 45), (3, 460431881, 649315449600, 49), (3, 21640298407, 30531353536400, 49)] (sk_cons near559 (sk_cons near561 (sk_cons near562 (sk_cons near563 (sk_cons near564 sk_nil))))) 4 9796423 13527405200 43 NB (by decide +kernel) rfl (by decide)))

private theorem near566 : Good 2 4302892670713 6254872472505600 115 NB :=
  (chkN_sound [] sk_nil 2 4302892670713 6254872472505600 115 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 4835994417527 7023014705971200 129 NB :=
  (chkN_sound [] sk_nil 2 4835994417527 7023014705971200 129 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 4988309202331 7242483915532800 133 NB :=
  (chkN_sound [] sk_nil 2 4988309202331 7242483915532800 133 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 5673725733949 8230095358560000 151 NB :=
  (chkN_sound [] sk_nil 2 5673725733949 8230095358560000 151 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 5749883126351 8339829963340800 153 NB :=
  (chkN_sound [] sk_nil 2 5749883126351 8339829963340800 153 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 5978355303557 8669033777683200 159 NB :=
  (chkN_sound [] sk_nil 2 5978355303557 8669033777683200 159 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 6206827480763 8998237592025600 165 NB :=
  (chkN_sound [] sk_nil 2 6206827480763 8998237592025600 165 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 6587614442773 9546910615929600 175 NB :=
  (chkN_sound [] sk_nil 2 6587614442773 9546910615929600 175 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 7349188366793 10644256663737600 195 NB :=
  (chkN_sound [] sk_nil 2 7349188366793 10644256663737600 195 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 7577660543999 10973460478080000 201 NB :=
  (chkN_sound [] sk_nil 2 7577660543999 10973460478080000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near576 : Good 3 38078696201 54867302390400 25 NB :=
  (good_split (chkN_sound [(2, 4302892670713, 6254872472505600, 115), (2, 4835994417527, 7023014705971200, 129), (2, 4988309202331, 7242483915532800, 133), (2, 5673725733949, 8230095358560000, 151), (2, 5749883126351, 8339829963340800, 153), (2, 5978355303557, 8669033777683200, 159), (2, 6206827480763, 8998237592025600, 165), (2, 6587614442773, 9546910615929600, 175), (2, 7349188366793, 10644256663737600, 195), (2, 7577660543999, 10973460478080000, 201)] (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 (sk_cons near575 sk_nil)))))))))) 3 38078696201 54867302390400 25 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38078696201 54867302390400 201 NB (by decide +kernel) rfl (by decide)))

private theorem near577 : Good 2 3216822031241 4663720703184000 69 NB :=
  (chkN_sound [] sk_nil 2 3216822031241 4663720703184000 69 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 3504895645979 5075225471112000 75 NB :=
  (chkN_sound [] sk_nil 2 3504895645979 5075225471112000 75 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 3792969260717 5486730239040000 81 NB :=
  (chkN_sound [] sk_nil 2 3792969260717 5486730239040000 81 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 5233337334407 7544254078680000 111 NB :=
  (chkN_sound [] sk_nil 2 5233337334407 7544254078680000 111 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 5425386410899 7818590590632000 115 NB :=
  (chkN_sound [] sk_nil 2 5425386410899 7818590590632000 115 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 6097558178621 8778768382464000 129 NB :=
  (chkN_sound [] sk_nil 2 6097558178621 8778768382464000 129 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 6289607255113 9053104894416000 133 NB :=
  (chkN_sound [] sk_nil 2 6289607255113 9053104894416000 133 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 6577680869851 9464609662344000 139 NB :=
  (chkN_sound [] sk_nil 2 6577680869851 9464609662344000 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near585 : Good 3 48012269123 68584127988000 31 NB :=
  (good_split (chkN_sound [(2, 3216822031241, 4663720703184000, 69), (2, 3504895645979, 5075225471112000, 75), (2, 3792969260717, 5486730239040000, 81), (2, 5233337334407, 7544254078680000, 111), (2, 5425386410899, 7818590590632000, 115), (2, 6097558178621, 8778768382464000, 129), (2, 6289607255113, 9053104894416000, 133), (2, 6577680869851, 9464609662344000, 139)] (sk_cons near577 (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 (sk_cons near582 (sk_cons near583 (sk_cons near584 sk_nil)))))))) 3 48012269123 68584127988000 31 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 48012269123 68584127988000 139 NB (by decide +kernel) rfl (by decide)))

private theorem near586 : Good 2 2412202624559 3511507352985600 49 NB :=
  (chkN_sound [] sk_nil 2 2412202624559 3511507352985600 49 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 4054553347663 5852512254976000 81 NB :=
  (chkN_sound [] sk_nil 2 4054553347663 5852512254976000 81 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 4567787948633 6584076286848000 91 NB :=
  (chkN_sound [] sk_nil 2 4567787948633 6584076286848000 91 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 5183669469797 7461953125094400 103 NB :=
  (chkN_sound [] sk_nil 2 5183669469797 7461953125094400 103 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 5594257150573 8047204350592000 111 NB :=
  (chkN_sound [] sk_nil 2 5594257150573 8047204350592000 111 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 5799550990961 8339829963340800 115 NB :=
  (chkN_sound [] sk_nil 2 5799550990961 8339829963340800 115 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 3 51323460097 73156403187200 33 NB :=
  (chkN_sound [(2, 2412202624559, 3511507352985600, 49), (2, 4054553347663, 5852512254976000, 81), (2, 4567787948633, 6584076286848000, 91), (2, 5183669469797, 7461953125094400, 103), (2, 5594257150573, 8047204350592000, 111), (2, 5799550990961, 8339829963340800, 115)] (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 sk_nil)))))) 3 51323460097 73156403187200 33 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 3736679014159 5386140184657600 63 NB :=
  (chkN_sound [] sk_nil 2 3736679014159 5386140184657600 63 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 4104221212273 5907379557366400 69 NB :=
  (chkN_sound [] sk_nil 2 4104221212273 5907379557366400 69 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 4839305608501 6949858302784000 81 NB :=
  (chkN_sound [] sk_nil 2 4839305608501 6949858302784000 81 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 5451875938691 7818590590632000 91 NB :=
  (chkN_sound [] sk_nil 2 5451875938691 7818590590632000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near597 : Good 3 61257033019 86873228784800 39 NB :=
  (good_split (chkN_sound [(2, 3736679014159, 5386140184657600, 63), (2, 4104221212273, 5907379557366400, 69), (2, 4839305608501, 6949858302784000, 81), (2, 5451875938691, 7818590590632000, 91)] (sk_cons near593 (sk_cons near594 (sk_cons near595 (sk_cons near596 sk_nil)))) 3 61257033019 86873228784800 39 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 61257033019 86873228784800 93 NB (by decide +kernel) rfl (by decide)))

private theorem near598 : Good 3 71190605941 100590054382400 45 NB :=
  (chkN_sound [] sk_nil 3 71190605941 100590054382400 45 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 3 77812987889 109734604780800 49 NB :=
  (chkN_sound [] sk_nil 3 77812987889 109734604780800 49 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 3 97680133733 137168255976000 61 NB :=
  (chkN_sound [] sk_nil 3 97680133733 137168255976000 61 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 3 110924897629 155457356772800 69 NB :=
  (chkN_sound [] sk_nil 3 110924897629 155457356772800 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near602 : Good 4 1655595487 2286137599600 17 NB :=
  (good_split (chkN_sound [(3, 38078696201, 54867302390400, 25), (3, 48012269123, 68584127988000, 31), (3, 51323460097, 73156403187200, 33), (3, 61257033019, 86873228784800, 39), (3, 71190605941, 100590054382400, 45), (3, 77812987889, 109734604780800, 49), (3, 97680133733, 137168255976000, 61), (3, 110924897629, 155457356772800, 69)] (sk_cons near576 (sk_cons near585 (sk_cons near592 (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 (sk_cons near601 sk_nil)))))))) 4 1655595487 2286137599600 17 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1655595487 2286137599600 69 NB (by decide +kernel) rfl (by decide)))

private theorem near603 : Good 4 279795637303 386357260453200 17 NB :=
  (chkN_sound [] sk_nil 4 279795637303 386357260453200 17 NB (by decide +kernel) rfl (by decide))

private theorem seed3 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 3 * 13 ^ b) * 17 ^ 4 < NB) : Seed 3 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 3 * 13 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4459) (s := 6120800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 57967) (s := 80007600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near399 (by decide +kernel)
  · exact seed_of_checks (u := 753571) (s := 1040536000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9796423) (s := 13527405200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near565 (by decide +kernel)
  · exact seed_of_checks (u := 127353499) (s := 175856704800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1655595487) (s := 2286137599600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near602 (by decide +kernel)
  · exact seed_of_checks (u := 21522741331) (s := 29719789232000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 279795637303) (s := 386357260453200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near603 (by decide +kernel)
  · exact seed_of_checks (u := 3637343284939) (s := 5022644386328800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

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

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haeq : a = 3)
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
  obtain ⟨hg, hl⟩ := seed3 hb small
  exact core_gen hu0 (sigma6 3 b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd6

open Odd6

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro _ xs ys ⟨hxs, hys, hlen⟩ _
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
  exact core ((by decide : 1 ≤ 3).trans ha) hb (haeq rfl).symm hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

