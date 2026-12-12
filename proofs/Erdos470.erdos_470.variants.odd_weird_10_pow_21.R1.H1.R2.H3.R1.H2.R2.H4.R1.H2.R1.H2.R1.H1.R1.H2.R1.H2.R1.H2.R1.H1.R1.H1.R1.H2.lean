import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,9,true),(7,1,true),(13,2,true)] 19 4 (10^21) →     closes [(3,9,true),(7,1,false),(13,1,false)] 17 4 (10^21)

/-
For each of the 62 possible exponent pairs for 7 and 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, including the smaller branch in H2.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 19683 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 35083 = 19683 + 700 * 22.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace Odd9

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
  | u, s, _, [] => s = 2 * (19683 * u) + D ∧ 19683 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (19683 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (19683 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (19683 * (u * T)) + D ∧ 19683 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (19683 * (u * q ^ e * T)) + D := hW
        _ = 2 * (19683 * (u * (q ^ e * T))) + D := by ring
    · calc 19683 * (u * (q ^ e * T)) = 19683 * (u * q ^ e * T) := by ring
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
    2 * (19683 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 19683 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (19683 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (19683 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (19683 * u) * (q - 1) ^ ys.length)
          = 2 * (19683 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 19683 * u * q ^ ys.length ≤ 19683 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 19683 * (u * T) := by ring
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
    have h2 : 27 ∣ 2 * (19683 * (u * T)) := ⟨1458 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (19683 * (u * T)) :=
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
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (19683 * u))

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
  let m := 19683 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (19683 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (19683 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (19683 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (19683 * u)) :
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
    have heq' : s * sigmaPE q e = 2 * (19683 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 19683 * u * q ^ e < NB := by
      calc 19683 * u * q ^ e = 19683 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (19683 * u) - s) - 1) / (2 * (19683 * u) - s)) = true then
        (s - D + (2 * (19683 * u) - s) - 1) / (2 * (19683 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (19683 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (19683 * u * q ^ j * q ^ k') NB = true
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
        have : T ≤ 19683 * (u * q ^ j * T) := by
          have hp : 0 < 19683 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 19683 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 19683 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 19683 * u * q ^ j * q ^ k' ≤ 19683 * (u * q ^ e * T) := by
        calc 19683 * u * q ^ j * q ^ k' ≤ 19683 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 19683 * (u * q ^ e * T) := by ring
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

private def okL (x : ℕ) : Bool := Nat.blt (13778100 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 13778100 * x * x ≤ 13778100 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (19683 * (u * q ^ e)) < s * sigmaPE q e ∧ 19683 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (19683 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 19683 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (19683 * (u * T)) < s * W ∧ 19683 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (19683 * (u * (q ^ e * T))) = 2 * (19683 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 19683 * (u * (q ^ e * T)) = 19683 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 35083 * u ≤ s) : 35083 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 35083 * (u * q ^ e) = (35083 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 35083 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 13778100 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 700 * u ≤ q := by omega
      have h1 : 13778100 * u * u ≤ 19683 * (u * T) := by
        calc 13778100 * u * u = 19683 * u * (700 * u) := by ring
          _ ≤ 19683 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 19683 * (u * T) := by ring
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
    have e1 : 2 * (19683 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (19683 * u) * (t - 1) ^ ys.length * T
          = 2 * (19683 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 19683 * u * t ^ ys.length ≤ 19683 * u * T := Nat.mul_le_mul_left _ htT
      _ = 19683 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 19683 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    19683 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 19683 * u - 19) / 22 < q := by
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
      (if Nat.blt (s * se) (2 * (19683 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 35083 * u ≤ s)
    (hnext : ∀ u' s', 35083 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (19683 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 35083 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  35083 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 35083 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 35083 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 19683 * u)
    (hs : ∑ d ∈ (19683 * u).divisors, d = s) :
    ∑ d ∈ (19683 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 19683 * (u * q ^ e) = 19683 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 19683 * u) : ¬ q ∣ 19683 * (u * p ^ k) := by
  rw [show 19683 * (u * p ^ k) = 19683 * u * p ^ k by ring]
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
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (19683 * u0).divisors, d = S0)
    (hcov0 : Cov (19683 * u0)) (h2457 : 2457 ∣ 19683 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 19683 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 19683 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 19683 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 19683 * u0 ∣ 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 19683 * u0 ∈ (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      19683 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 19683 * (u0 * q1 ^ e1) ∈
      (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      19683 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 19683 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      19683 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 19683 * u0) (by omega)
  have hP1 := propsum (N := 19683 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 19683 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 19683 * u := fun u => ⟨6561 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (19683 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 19683 * u0 * q1 ^ e1 = 19683 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (19683 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 19683 * (u0 * q1 ^ e1) * q2 ^ e2 = 19683 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (19683 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (19683 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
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
  let s := 29524 * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 29524 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 35083 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    19683 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 19683 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 24957751 981943203648 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 24957751 981943203648 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24957751 981943203648 1795 2543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24957751 981943203648 2543 3289 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24957751 981943203648 3289 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 1821915823 71695123369056 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 1821915823 71695123369056 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1821915823 71695123369056 1795 3167 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1821915823 71695123369056 3167 4119 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1821915823 71695123369056 4119 5071 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1821915823 71695123369056 5071 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 27009073 1061560220160 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 27009073 1061560220160 81 945 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27009073 1061560220160 945 NB (by decide +kernel) rfl (by decide)))

private theorem near3 : Good 2 2355259543 92528242689696 85 NB :=
  (chkN_sound [] sk_nil 2 2355259543 92528242689696 85 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 2708086927 106301986546272 91 NB :=
  (chkN_sound [] sk_nil 2 2708086927 106301986546272 91 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 3487589287 136715686853856 103 NB :=
  (chkN_sound [] sk_nil 2 3487589287 136715686853856 103 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 43419649 1698496352256 129 NB :=
  (chkN_sound [] sk_nil 2 43419649 1698496352256 129 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 5514295423 215722306239264 129 NB :=
  (chkN_sound [] sk_nil 2 5514295423 215722306239264 129 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 700315518721 27396746161889280 129 NB :=
  (chkN_sound [] sk_nil 2 700315518721 27396746161889280 129 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 44787197 1751574363264 133 NB :=
  (chkN_sound [] sk_nil 2 44787197 1751574363264 133 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 5867122807 229469511090336 133 NB :=
  (chkN_sound [] sk_nil 2 5867122807 229469511090336 133 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 768593087717 30060519222336768 133 NB :=
  (chkN_sound [] sk_nil 2 768593087717 30060519222336768 133 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 46838519 1831191379776 139 NB :=
  (chkN_sound [] sk_nil 2 46838519 1831191379776 139 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 879112163111 34371462198395520 139 NB :=
  (chkN_sound [] sk_nil 2 879112163111 34371462198395520 139 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 50941163 1990425412800 151 NB :=
  (chkN_sound [] sk_nil 2 50941163 1990425412800 151 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 51624937 2016964418304 153 NB :=
  (chkN_sound [] sk_nil 2 51624937 2016964418304 153 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 13268292583 517603493847264 199 NB :=
  (chkN_sound [] sk_nil 2 13268292583 517603493847264 199 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 68035513 2653900550400 201 NB :=
  (chkN_sound [] sk_nil 2 68035513 2653900550400 201 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 13539067087 528139479032352 201 NB :=
  (chkN_sound [] sk_nil 2 13539067087 528139479032352 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near19 : Good 3 341887 13269502752 19 NB :=
  (good_split (chkN_sound [(2, 24957751, 981943203648, 75), (2, 1821915823, 71695123369056, 75), (2, 27009073, 1061560220160, 81), (2, 2355259543, 92528242689696, 85), (2, 2708086927, 106301986546272, 91), (2, 3487589287, 136715686853856, 103)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 sk_nil)))))) 3 341887 13269502752 19 105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 43419649, 1698496352256, 129), (2, 5514295423, 215722306239264, 129), (2, 700315518721, 27396746161889280, 129), (2, 44787197, 1751574363264, 133), (2, 5867122807, 229469511090336, 133), (2, 768593087717, 30060519222336768, 133), (2, 46838519, 1831191379776, 139), (2, 879112163111, 34371462198395520, 139), (2, 50941163, 1990425412800, 151), (2, 51624937, 2016964418304, 153)] (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 sk_nil)))))))))) 3 341887 13269502752 105 153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 13268292583, 517603493847264, 199), (2, 68035513, 2653900550400, 201), (2, 13539067087, 528139479032352, 201)] (sk_cons near16 (sk_cons near17 (sk_cons near18 sk_nil))) 3 341887 13269502752 153 205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 341887 13269502752 205 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 2 7212790039 283839159071424 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 7212790039 283839159071424 75 1795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7212790039 283839159071424 1795 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 2 7805622097 306853144942080 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 7805622097 306853144942080 81 1201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7805622097 306853144942080 1201 NB (by decide +kernel) rfl (by decide)))

private theorem near22 : Good 2 11165003759 437265731542464 115 NB :=
  (chkN_sound [] sk_nil 2 11165003759 437265731542464 115 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 12548278561 490965031907328 129 NB :=
  (chkN_sound [] sk_nil 2 12548278561 490965031907328 129 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 12943499933 506307689154432 133 NB :=
  (chkN_sound [] sk_nil 2 12943499933 506307689154432 133 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 1695598491223 66330142943542368 133 NB :=
  (chkN_sound [] sk_nil 2 1695598491223 66330142943542368 133 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 13536331991 529321675025088 139 NB :=
  (chkN_sound [] sk_nil 2 13536331991 529321675025088 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near27 : Good 3 98805343 3835664311776 19 NB :=
  (good_split (chkN_sound [(2, 7212790039, 283839159071424, 75), (2, 7805622097, 306853144942080, 81), (2, 11165003759, 437265731542464, 115), (2, 12548278561, 490965031907328, 129), (2, 12943499933, 506307689154432, 133), (2, 1695598491223, 66330142943542368, 133), (2, 13536331991, 529321675025088, 139)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 sk_nil))))))) 3 98805343 3835664311776 19 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 98805343 3835664311776 143 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 2 966511 38036359680 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 966511 38036359680 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 38036359680 1765 3401 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 38036359680 3401 3975 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 38036359680 3975 4723 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 38036359680 4723 5479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 38036359680 5479 6199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 966511 38036359680 6199 NB (by decide +kernel) rfl (by decide))))))))

private theorem near29 : Good 2 1056419 41494210560 49 NB :=
  (chkN_sound [] sk_nil 2 1056419 41494210560 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 2 49651693 1951092359040 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 49651693 1951092359040 49 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49651693 1951092359040 921 NB (by decide +kernel) rfl (by decide)))

private theorem near31 : Good 2 1326143 51867763200 61 NB :=
  (chkN_sound [] sk_nil 2 1326143 51867763200 61 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 78242437 3061062491520 61 NB :=
  (chkN_sound [] sk_nil 2 78242437 3061062491520 61 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 4616303783 180603551462400 61 NB :=
  (chkN_sound [] sk_nil 2 4616303783 180603551462400 61 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 272361923197 10655610400744320 61 NB :=
  (chkN_sound [] sk_nil 2 272361923197 10655610400744320 61 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 1505959 58783464960 69 NB :=
  (chkN_sound [] sk_nil 2 1505959 58783464960 69 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 6760249951 263937757670400 69 NB :=
  (chkN_sound [] sk_nil 2 6760249951 263937757670400 69 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 452936746717 17683830628379520 69 NB :=
  (chkN_sound [] sk_nil 2 452936746717 17683830628379520 69 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 1989872649037 77327453284033920 99 NB :=
  (chkN_sound [] sk_nil 2 1989872649037 77327453284033920 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 3 22477 864462720 21 NB :=
  (good_split (chkN_sound [(2, 966511, 38036359680, 45), (2, 1056419, 41494210560, 49), (2, 49651693, 1951092359040, 49), (2, 1326143, 51867763200, 61), (2, 78242437, 3061062491520, 61), (2, 4616303783, 180603551462400, 61), (2, 272361923197, 10655610400744320, 61), (2, 1505959, 58783464960, 69), (2, 6760249951, 263937757670400, 69), (2, 452936746717, 17683830628379520, 69)] (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 sk_nil)))))))))) 3 22477 864462720 21 69 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 22477 864462720 69 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1989872649037, 77327453284033920, 99)] (sk_cons near38 sk_nil) 3 22477 864462720 75 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22477 864462720 101 NB (by decide +kernel) rfl (by decide)))))

private theorem near40 : Good 2 128444749069 5028014283621120 69 NB :=
  (chkN_sound [] sk_nil 2 128444749069 5028014283621120 69 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 2152824583 84200959754208 73 NB :=
  (chkN_sound [] sk_nil 2 2152824583 84200959754208 73 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 31175599 1218633096384 75 NB :=
  (chkN_sound [] sk_nil 2 31175599 1218633096384 75 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 33737977 1317441185280 81 NB :=
  (chkN_sound [] sk_nil 2 33737977 1317441185280 81 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 3382766023 131925266690976 91 NB :=
  (chkN_sound [] sk_nil 2 3382766023 131925266690976 91 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 4356469663 169669956649248 103 NB :=
  (chkN_sound [] sk_nil 2 4356469663 169669956649248 103 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 46549867 1811481629760 111 NB :=
  (chkN_sound [] sk_nil 2 46549867 1811481629760 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 3 427063 16468014816 21 NB :=
  (good_split (chkN_sound [(2, 128444749069, 5028014283621120, 69), (2, 2152824583, 84200959754208, 73), (2, 31175599, 1218633096384, 75), (2, 33737977, 1317441185280, 81), (2, 3382766023, 131925266690976, 91), (2, 4356469663, 169669956649248, 103), (2, 46549867, 1811481629760, 111)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 sk_nil))))))) 3 427063 16468014816 21 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 427063 16468014816 125 NB (by decide +kernel) rfl (by decide)))

private theorem near48 : Good 2 28245519757 1108104621930240 61 NB :=
  (chkN_sound [] sk_nil 2 28245519757 1108104621930240 61 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 40903667077 1600039235224320 73 NB :=
  (chkN_sound [] sk_nil 2 40903667077 1600039235224320 73 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 592336381 23157227343360 75 NB :=
  (chkN_sound [] sk_nil 2 592336381 23157227343360 75 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 43240555813 1690790531569920 75 NB :=
  (chkN_sound [] sk_nil 2 43240555813 1690790531569920 75 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 641021563 25034840371200 81 NB :=
  (chkN_sound [] sk_nil 2 641021563 25034840371200 81 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 4000615574683 156267473597030400 81 NB :=
  (chkN_sound [] sk_nil 2 4000615574683 156267473597030400 81 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 64272554437 2506926327671040 91 NB :=
  (chkN_sound [] sk_nil 2 64272554437 2506926327671040 91 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 76346479573 2975077842612480 99 NB :=
  (chkN_sound [] sk_nil 2 76346479573 2975077842612480 99 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 819533897 31919421473280 103 NB :=
  (chkN_sound [] sk_nil 2 819533897 31919421473280 103 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 82772923597 3224174504305920 103 NB :=
  (chkN_sound [] sk_nil 2 82772923597 3224174504305920 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 3 8114197 312935504640 21 NB :=
  (good_split (chkN_sound [(2, 28245519757, 1108104621930240, 61), (2, 40903667077, 1600039235224320, 73), (2, 592336381, 23157227343360, 75), (2, 43240555813, 1690790531569920, 75), (2, 641021563, 25034840371200, 81), (2, 4000615574683, 156267473597030400, 81), (2, 64272554437, 2506926327671040, 91), (2, 76346479573, 2975077842612480, 99), (2, 819533897, 31919421473280, 103), (2, 82772923597, 3224174504305920, 103)] (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil)))))))))) 3 8114197 312935504640 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8114197 312935504640 103 NB (by decide +kernel) rfl (by decide)))

private theorem near59 : Good 2 777169674463 30400966469156448 73 NB :=
  (chkN_sound [] sk_nil 2 777169674463 30400966469156448 73 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 11254391239 439990518035904 75 NB :=
  (chkN_sound [] sk_nil 2 11254391239 439990518035904 75 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 821570560447 32125253634432288 75 NB :=
  (chkN_sound [] sk_nil 2 821570560447 32125253634432288 75 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 12179409697 475665424903680 81 NB :=
  (chkN_sound [] sk_nil 2 12179409697 475665424903680 81 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 1221178534303 47631946486292256 91 NB :=
  (chkN_sound [] sk_nil 2 1221178534303 47631946486292256 91 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 15571144043 606473416752192 103 NB :=
  (chkN_sound [] sk_nil 2 15571144043 606473416752192 103 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 1572685548343 61259760909782688 103 NB :=
  (chkN_sound [] sk_nil 2 1572685548343 61259760909782688 103 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 1635586803487 63697546212414048 105 NB :=
  (chkN_sound [] sk_nil 2 1635586803487 63697546212414048 105 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 16804501987 654039959242560 111 NB :=
  (chkN_sound [] sk_nil 2 16804501987 654039959242560 111 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 19579557361 761064679845888 129 NB :=
  (chkN_sound [] sk_nil 2 19579557361 761064679845888 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 3 154169743 5945817811296 21 NB :=
  (good_split (chkN_sound [(2, 777169674463, 30400966469156448, 73), (2, 11254391239, 439990518035904, 75), (2, 821570560447, 32125253634432288, 75), (2, 12179409697, 475665424903680, 81), (2, 1221178534303, 47631946486292256, 91), (2, 15571144043, 606473416752192, 103), (2, 1572685548343, 61259760909782688, 103), (2, 1635586803487, 63697546212414048, 105), (2, 16804501987, 654039959242560, 111), (2, 19579557361, 761064679845888, 129)] (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 sk_nil)))))))))) 3 154169743 5945817811296 21 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 154169743 5945817811296 129 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 2 843479 33195368448 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 843479 33195368448 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 843479 33195368448 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 843479 33195368448 3473 4473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 843479 33195368448 4473 5437 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 843479 33195368448 5437 6375 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 843479 33195368448 6375 7329 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 843479 33195368448 7329 NB (by decide +kernel) rfl (by decide))))))))

private theorem near71 : Good 2 50994046649 1998175493977344 39 NB :=
  (chkN_sound [] sk_nil 2 50994046649 1998175493977344 39 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 45738329 1787363119872 43 NB :=
  (chkN_sound [] sk_nil 2 45738329 1787363119872 43 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 1169987 45643631616 45 NB :=
  (chkN_sound [] sk_nil 2 1169987 45643631616 45 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 2163305963 84440718489600 45 NB :=
  (chkN_sound [] sk_nil 2 2163305963 84440718489600 45 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 93022156409 3630951932408064 45 NB :=
  (chkN_sound [] sk_nil 2 93022156409 3630951932408064 45 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 60104681 2341310830848 49 NB :=
  (chkN_sound [] sk_nil 2 60104681 2341310830848 49 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 132771240329 5172005418395904 49 NB :=
  (chkN_sound [] sk_nil 2 132771240329 5172005418395904 49 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 214692097529 8342640288601344 55 NB :=
  (chkN_sound [] sk_nil 2 214692097529 8342640288601344 55 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 94714529 3673274989824 61 NB :=
  (chkN_sound [] sk_nil 2 94714529 3673274989824 61 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 329701275449 12786732480893184 61 NB :=
  (chkN_sound [] sk_nil 2 329701275449 12786732480893184 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 27209 1037355264 25 NB :=
  (good_split (chkN_sound [(2, 843479, 33195368448, 33), (2, 50994046649, 1998175493977344, 39), (2, 45738329, 1787363119872, 43), (2, 1169987, 45643631616, 45), (2, 2163305963, 84440718489600, 45), (2, 93022156409, 3630951932408064, 45), (2, 60104681, 2341310830848, 49), (2, 132771240329, 5172005418395904, 49), (2, 214692097529, 8342640288601344, 55), (2, 94714529, 3673274989824, 61), (2, 329701275449, 12786732480893184, 61)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 sk_nil))))))))))) 3 27209 1037355264 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27209 1037355264 61 NB (by decide +kernel) rfl (by decide)))

private theorem near82 : Good 2 618923123 24191124756480 45 NB :=
  (chkN_sound [] sk_nil 2 618923123 24191124756480 45 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 1144388854427 44753580799488000 45 NB :=
  (chkN_sound [] sk_nil 2 1144388854427 44753580799488000 45 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 31795376249 1240894740349440 49 NB :=
  (chkN_sound [] sk_nil 2 31795376249 1240894740349440 49 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 964368587 37386283714560 69 NB :=
  (chkN_sound [] sk_nil 2 964368587 37386283714560 69 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 4329050587043 167864413878374400 69 NB :=
  (chkN_sound [] sk_nil 2 4329050587043 167864413878374400 69 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 72557941001 2811118656360960 73 NB :=
  (chkN_sound [] sk_nil 2 72557941001 2811118656360960 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 3 14393561 549798289920 25 NB :=
  (good_split (chkN_sound [(2, 618923123, 24191124756480, 45), (2, 1144388854427, 44753580799488000, 45), (2, 31795376249, 1240894740349440, 49), (2, 964368587, 37386283714560, 69), (2, 4329050587043, 167864413878374400, 69), (2, 72557941001, 2811118656360960, 73)] (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 sk_nil)))))) 3 14393561 549798289920 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14393561 549798289920 73 NB (by decide +kernel) rfl (by decide)))

private theorem near89 : Good 2 12248920411 480525347869248 39 NB :=
  (chkN_sound [] sk_nil 2 12248920411 480525347869248 39 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 731293653727 28540676582655072 49 NB :=
  (chkN_sound [] sk_nil 2 731293653727 28540676582655072 49 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 1152391674343 44777375179079136 61 NB :=
  (chkN_sound [] sk_nil 2 1152391674343 44777375179079136 61 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 22180477501 859887464608128 69 NB :=
  (chkN_sound [] sk_nil 2 22180477501 859887464608128 69 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 1668832643023 64655950096196448 73 NB :=
  (chkN_sound [] sk_nil 2 1668832643023 64655950096196448 73 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 24166788919 935759887955904 75 NB :=
  (chkN_sound [] sk_nil 2 24166788919 935759887955904 75 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 1764175591087 68323117224672288 75 NB :=
  (chkN_sound [] sk_nil 2 1764175591087 68323117224672288 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 3 331051903 12645403891296 25 NB :=
  (good_split (chkN_sound [(2, 12248920411, 480525347869248, 39), (2, 731293653727, 28540676582655072, 49), (2, 1152391674343, 44777375179079136, 61), (2, 22180477501, 859887464608128, 69), (2, 1668832643023, 64655950096196448, 73), (2, 24166788919, 935759887955904, 75), (2, 1764175591087, 68323117224672288, 75)] (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 sk_nil))))))) 3 331051903 12645403891296 25 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 331051903 12645403891296 77 NB (by decide +kernel) rfl (by decide)))

private theorem near97 : Good 2 57670067 2234203899840 43 NB :=
  (chkN_sound [] sk_nil 2 57670067 2234203899840 43 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 1475201 57054539520 45 NB :=
  (chkN_sound [] sk_nil 2 1475201 57054539520 45 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 2727646649 105550898112000 45 NB :=
  (chkN_sound [] sk_nil 2 2727646649 105550898112000 45 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 117288805907 4538689915510080 45 NB :=
  (chkN_sound [] sk_nil 2 117288805907 4538689915510080 45 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 75784163 2926638538560 49 NB :=
  (chkN_sound [] sk_nil 2 75784163 2926638538560 49 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 167407216067 6465006772994880 49 NB :=
  (chkN_sound [] sk_nil 2 167407216067 6465006772994880 49 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 270698731667 10428300360751680 55 NB :=
  (chkN_sound [] sk_nil 2 270698731667 10428300360751680 55 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 119422667 4591593737280 61 NB :=
  (chkN_sound [] sk_nil 2 119422667 4591593737280 61 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 415710303827 15983415601116480 61 NB :=
  (chkN_sound [] sk_nil 2 415710303827 15983415601116480 61 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 2298569 88175197440 69 NB :=
  (chkN_sound [] sk_nil 2 2298569 88175197440 69 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 10318276241 395906636505600 69 NB :=
  (chkN_sound [] sk_nil 2 10318276241 395906636505600 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near108 : Good 3 34307 1296694080 31 NB :=
  (good_split (chkN_sound [(2, 57670067, 2234203899840, 43), (2, 1475201, 57054539520, 45), (2, 2727646649, 105550898112000, 45), (2, 117288805907, 4538689915510080, 45), (2, 75784163, 2926638538560, 49), (2, 167407216067, 6465006772994880, 49), (2, 270698731667, 10428300360751680, 55), (2, 119422667, 4591593737280, 61), (2, 415710303827, 15983415601116480, 61), (2, 2298569, 88175197440, 69), (2, 10318276241, 395906636505600, 69)] (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 sk_nil))))))))))) 3 34307 1296694080 31 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34307 1296694080 69 NB (by decide +kernel) rfl (by decide)))

private theorem near109 : Good 2 145443874667 5582457331735680 73 NB :=
  (chkN_sound [] sk_nil 2 145443874667 5582457331735680 73 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 3 28852187 1091816415360 31 NB :=
  (chkN_sound [(2, 145443874667, 5582457331735680, 73)] (sk_cons near109 sk_nil) 3 28852187 1091816415360 31 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 39325530881 1519810524891648 49 NB :=
  (chkN_sound [] sk_nil 2 39325530881 1519810524891648 49 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 49366091957 1899763156114560 61 NB :=
  (chkN_sound [] sk_nil 2 49366091957 1899763156114560 61 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 2912599425463 112117688930027616 61 NB :=
  (chkN_sound [] sk_nil 2 2912599425463 112117688930027616 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 3 836713423 31662719268576 31 NB :=
  (good_split (chkN_sound [(2, 39325530881, 1519810524891648, 49), (2, 49366091957, 1899763156114560, 61), (2, 2912599425463, 112117688930027616, 61)] (sk_cons near111 (sk_cons near112 (sk_cons near113 sk_nil))) 3 836713423 31662719268576 31 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 836713423 31662719268576 65 NB (by decide +kernel) rfl (by decide)))

private theorem near115 : Good 2 67808377 2618284686336 45 NB :=
  (chkN_sound [] sk_nil 2 67808377 2618284686336 45 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 2915760211 112587624652800 45 NB :=
  (chkN_sound [] sk_nil 2 2915760211 112587624652800 45 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 125377689073 4841269243210752 45 NB :=
  (chkN_sound [] sk_nil 2 125377689073 4841269243210752 45 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 1723631 66390736896 49 NB :=
  (chkN_sound [] sk_nil 2 1723631 66390736896 49 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 81010657 3121747774464 49 NB :=
  (chkN_sound [] sk_nil 2 81010657 3121747774464 49 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 289367609713 11123520384801792 55 NB :=
  (chkN_sound [] sk_nil 2 289367609713 11123520384801792 55 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 2163707 82988421120 61 NB :=
  (chkN_sound [] sk_nil 2 2163707 82988421120 61 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 127658713 4897699986432 61 NB :=
  (chkN_sound [] sk_nil 2 127658713 4897699986432 61 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 7531864067 288965682339840 61 NB :=
  (chkN_sound [] sk_nil 2 7531864067 288965682339840 61 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 444379979953 17048976641190912 61 NB :=
  (chkN_sound [] sk_nil 2 444379979953 17048976641190912 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 3 36673 1383140352 33 NB :=
  (good_split (chkN_sound [(2, 67808377, 2618284686336, 45), (2, 2915760211, 112587624652800, 45), (2, 125377689073, 4841269243210752, 45), (2, 1723631, 66390736896, 49), (2, 81010657, 3121747774464, 49), (2, 289367609713, 11123520384801792, 55), (2, 2163707, 82988421120, 61), (2, 127658713, 4897699986432, 61), (2, 7531864067, 288965682339840, 61), (2, 444379979953, 17048976641190912, 61)] (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 sk_nil)))))))))) 3 36673 1383140352 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36673 1383140352 61 NB (by decide +kernel) rfl (by decide)))

private theorem near126 : Good 3 1136863 42920574048 33 NB :=
  (chkN_sound [] sk_nil 3 1136863 42920574048 33 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 3 1092525343 41248054800480 33 NB :=
  (chkN_sound [] sk_nil 3 1092525343 41248054800480 33 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 3 43771 1642479168 39 NB :=
  (chkN_sound [] sk_nil 3 43771 1642479168 39 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 3 50869 1901817984 45 NB :=
  (chkN_sound [] sk_nil 3 50869 1901817984 45 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 3 2187367 81821396448 45 NB :=
  (chkN_sound [] sk_nil 3 2187367 81821396448 45 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 3 94056781 3518363270400 45 NB :=
  (chkN_sound [] sk_nil 3 94056781 3518363270400 45 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 3 4044441583 151289663850336 45 NB :=
  (chkN_sound [] sk_nil 3 4044441583 151289663850336 45 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 3 55601 2074710528 49 NB :=
  (chkN_sound [] sk_nil 3 55601 2074710528 49 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 3 2613247 97554617952 49 NB :=
  (chkN_sound [] sk_nil 3 2613247 97554617952 49 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 3 5772662623 215500225766496 49 NB :=
  (chkN_sound [] sk_nil 3 5772662623 215500225766496 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 4 1183 43223136 17 NB :=
  (good_split (chkN_sound [(3, 341887, 13269502752, 19), (3, 98805343, 3835664311776, 19), (3, 22477, 864462720, 21), (3, 427063, 16468014816, 21), (3, 8114197, 312935504640, 21), (3, 154169743, 5945817811296, 21), (3, 27209, 1037355264, 25), (3, 14393561, 549798289920, 25), (3, 331051903, 12645403891296, 25), (3, 34307, 1296694080, 31), (3, 28852187, 1091816415360, 31), (3, 836713423, 31662719268576, 31)] (sk_cons near19 (sk_cons near27 (sk_cons near39 (sk_cons near47 (sk_cons near58 (sk_cons near69 (sk_cons near81 (sk_cons near88 (sk_cons near96 (sk_cons near108 (sk_cons near110 (sk_cons near114 sk_nil)))))))))))) 4 1183 43223136 17 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 36673, 1383140352, 33), (3, 1136863, 42920574048, 33), (3, 1092525343, 41248054800480, 33), (3, 43771, 1642479168, 39), (3, 50869, 1901817984, 45), (3, 2187367, 81821396448, 45), (3, 94056781, 3518363270400, 45), (3, 4044441583, 151289663850336, 45), (3, 55601, 2074710528, 49), (3, 2613247, 97554617952, 49), (3, 5772662623, 215500225766496, 49)] (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 sk_nil))))))))))) 4 1183 43223136 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1183 43223136 49 NB (by decide +kernel) rfl (by decide))))

private theorem near137 : Good 2 17133144119 672586006390848 73 NB :=
  (chkN_sound [] sk_nil 2 17133144119 672586006390848 73 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 248109407 9734278207104 75 NB :=
  (chkN_sound [] sk_nil 2 248109407 9734278207104 75 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 34670740559 1355300923889088 103 NB :=
  (chkN_sound [] sk_nil 2 34670740559 1355300923889088 103 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 370464731 14469873010560 111 NB :=
  (chkN_sound [] sk_nil 2 370464731 14469873010560 111 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 431642393 16837670412288 129 NB :=
  (chkN_sound [] sk_nil 2 431642393 16837670412288 129 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 58326103199 2274795581560128 133 NB :=
  (chkN_sound [] sk_nil 2 58326103199 2274795581560128 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 3 3398759 131544300096 19 NB :=
  (good_split (chkN_sound [(2, 17133144119, 672586006390848, 73), (2, 248109407, 9734278207104, 75), (2, 34670740559, 1355300923889088, 103), (2, 370464731, 14469873010560, 111), (2, 431642393, 16837670412288, 129), (2, 58326103199, 2274795581560128, 133)] (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 sk_nil)))))) 3 3398759 131544300096 19 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3398759 131544300096 137 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 2 4217859919 166023522754496 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 4217859919 166023522754496 75 1795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4217859919 166023522754496 1795 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 2 4564533337 179484889464320 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 4564533337 179484889464320 81 1251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4564533337 179484889464320 1251 NB (by decide +kernel) rfl (by decide)))

private theorem near146 : Good 2 5142322367 201920500647360 91 NB :=
  (chkN_sound [] sk_nil 2 5142322367 201920500647360 91 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 6297900427 246791723013440 111 NB :=
  (chkN_sound [] sk_nil 2 6297900427 246791723013440 111 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 6529016039 255765967486656 115 NB :=
  (chkN_sound [] sk_nil 2 6529016039 255765967486656 115 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 7337920681 287175823142912 129 NB :=
  (chkN_sound [] sk_nil 2 7337920681 287175823142912 129 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 7569036293 296150067616128 133 NB :=
  (chkN_sound [] sk_nil 2 7569036293 296150067616128 133 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 7915709711 309611434325952 139 NB :=
  (chkN_sound [] sk_nil 2 7915709711 309611434325952 139 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 8609056547 336534167745600 151 NB :=
  (chkN_sound [] sk_nil 2 8609056547 336534167745600 151 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 8724614353 341021289982208 153 NB :=
  (chkN_sound [] sk_nil 2 8724614353 341021289982208 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 3 57778903 2243561118304 19 NB :=
  (good_split (chkN_sound [(2, 4217859919, 166023522754496, 75), (2, 4564533337, 179484889464320, 81), (2, 5142322367, 201920500647360, 91), (2, 6297900427, 246791723013440, 111), (2, 6529016039, 255765967486656, 115), (2, 7337920681, 287175823142912, 129), (2, 7569036293, 296150067616128, 133), (2, 7915709711, 309611434325952, 139), (2, 8609056547, 336534167745600, 151), (2, 8724614353, 341021289982208, 153)] (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 sk_nil)))))))))) 3 57778903 2243561118304 19 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 57778903 2243561118304 153 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 3 982241351 38147847027840 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 982241351 38147847027840 19 147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 982241351 38147847027840 147 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 2 178534811 7015696005120 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 178534811 7015696005120 49 1037 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 178534811 7015696005120 1037 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 2 8391136117 329883872574080 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 8391136117 329883872574080 49 1173 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8391136117 329883872574080 1173 NB (by decide +kernel) rfl (by decide)))

private theorem near158 : Good 2 254507071 9938902673920 69 NB :=
  (chkN_sound [] sk_nil 2 254507071 9938902673920 69 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 1142482241719 44625673005900800 69 NB :=
  (chkN_sound [] sk_nil 2 1142482241719 44625673005900800 69 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 269701523 10523544007680 73 NB :=
  (chkN_sound [] sk_nil 2 269701523 10523544007680 73 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 19148808133 747317784878720 73 NB :=
  (chkN_sound [] sk_nil 2 19148808133 747317784878720 73 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 1359565377443 53059708886722560 73 NB :=
  (chkN_sound [] sk_nil 2 1359565377443 53059708886722560 73 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 277298749 10815864674560 75 NB :=
  (chkN_sound [] sk_nil 2 277298749 10815864674560 75 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 20242808677 789704281576320 75 NB :=
  (chkN_sound [] sk_nil 2 20242808677 789704281576320 75 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 300090427 11692826675200 81 NB :=
  (chkN_sound [] sk_nil 2 300090427 11692826675200 81 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 1872864354907 72986624106598400 81 NB :=
  (chkN_sound [] sk_nil 2 1872864354907 72986624106598400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near167 : Good 3 3798613 146160333440 21 NB :=
  (good_split (chkN_sound [(2, 178534811, 7015696005120, 49), (2, 8391136117, 329883872574080, 49), (2, 254507071, 9938902673920, 69), (2, 1142482241719, 44625673005900800, 69), (2, 269701523, 10523544007680, 73), (2, 19148808133, 747317784878720, 73), (2, 1359565377443, 53059708886722560, 73), (2, 277298749, 10815864674560, 75), (2, 20242808677, 789704281576320, 75), (2, 300090427, 11692826675200, 81), (2, 1872864354907, 72986624106598400, 81)] (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 sk_nil))))))))))) 3 3798613 146160333440 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3798613 146160333440 81 NB (by decide +kernel) rfl (by decide)))

private theorem near168 : Good 2 4835634349 189336095938176 69 NB :=
  (chkN_sound [] sk_nil 2 4835634349 189336095938176 69 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 363827354527 14236403801939616 73 NB :=
  (chkN_sound [] sk_nil 2 363827354527 14236403801939616 73 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 5268676231 206042222050368 75 NB :=
  (chkN_sound [] sk_nil 2 5268676231 206042222050368 75 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 5701718113 222748348162560 81 NB :=
  (chkN_sound [] sk_nil 2 5701718113 222748348162560 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 3 72173647 2784354352032 21 NB :=
  (good_split (chkN_sound [(2, 4835634349, 189336095938176, 69), (2, 363827354527, 14236403801939616, 73), (2, 5268676231, 206042222050368, 75), (2, 5701718113, 222748348162560, 81)] (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 sk_nil)))) 3 72173647 2784354352032 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 72173647 2784354352032 81 NB (by decide +kernel) rfl (by decide)))

private theorem near173 : Good 2 80906658287 3174602442316800 61 NB :=
  (chkN_sound [] sk_nil 2 80906658287 3174602442316800 61 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 108332644147 4232803256422400 81 NB :=
  (chkN_sound [] sk_nil 2 108332644147 4232803256422400 81 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 122045637077 4761903663475200 91 NB :=
  (chkN_sound [] sk_nil 2 122045637077 4761903663475200 91 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 138501228593 5396824151938560 103 NB :=
  (chkN_sound [] sk_nil 2 138501228593 5396824151938560 103 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 149471622937 5820104477580800 111 NB :=
  (chkN_sound [] sk_nil 2 149471622937 5820104477580800 111 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 179640207383 6984125373096960 133 NB :=
  (chkN_sound [] sk_nil 2 179640207383 6984125373096960 133 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 187868003141 7301585617328640 139 NB :=
  (chkN_sound [] sk_nil 2 187868003141 7301585617328640 139 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 1371299293 52910040705280 21 NB :=
  (chkN_sound [(2, 80906658287, 3174602442316800, 61), (2, 108332644147, 4232803256422400, 81), (2, 122045637077, 4761903663475200, 91), (2, 138501228593, 5396824151938560, 103), (2, 149471622937, 5820104477580800, 111), (2, 179640207383, 6984125373096960, 133), (2, 187868003141, 7301585617328640, 139)] (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 sk_nil))))))) 3 1371299293 52910040705280 21 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 170137877 6664911204864 39 NB :=
  (chkN_sound [] sk_nil 2 170137877 6664911204864 39 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 197727803 7717265605632 45 NB :=
  (chkN_sound [] sk_nil 2 197727803 7717265605632 45 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 365598707747 14276941370419200 45 NB :=
  (chkN_sound [] sk_nil 2 365598707747 14276941370419200 45 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 216121087 8418835206144 49 NB :=
  (chkN_sound [] sk_nil 2 216121087 8418835206144 49 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 10157691089 395860647088896 49 NB :=
  (chkN_sound [] sk_nil 2 10157691089 395860647088896 49 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 271300939 10523544007680 61 NB :=
  (chkN_sound [] sk_nil 2 271300939 10523544007680 61 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 16006755401 621064488853248 61 NB :=
  (chkN_sound [] sk_nil 2 16006755401 621064488853248 61 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 944398568659 36642980234741760 61 NB :=
  (chkN_sound [] sk_nil 2 944398568659 36642980234741760 61 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 308087507 11926683208704 69 NB :=
  (chkN_sound [] sk_nil 2 308087507 11926683208704 69 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 1383004818923 53550807607080960 69 NB :=
  (chkN_sound [] sk_nil 2 1383004818923 53550807607080960 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near191 : Good 3 4598321 175392400128 25 NB :=
  (good_split (chkN_sound [(2, 170137877, 6664911204864, 39), (2, 197727803, 7717265605632, 45), (2, 365598707747, 14276941370419200, 45), (2, 216121087, 8418835206144, 49), (2, 10157691089, 395860647088896, 49), (2, 271300939, 10523544007680, 61), (2, 16006755401, 621064488853248, 61), (2, 944398568659, 36642980234741760, 61), (2, 308087507, 11926683208704, 69), (2, 1383004818923, 53550807607080960, 69)] (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 sk_nil)))))))))) 3 4598321 175392400128 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4598321 175392400128 69 NB (by decide +kernel) rfl (by decide)))

private theorem near192 : Good 2 90002936933 3532402938577920 39 NB :=
  (chkN_sound [] sk_nil 2 90002936933 3532402938577920 39 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 3 2432511809 92957972067840 25 NB :=
  (chkN_sound [(2, 90002936933, 3532402938577920, 39)] (sk_cons near192 sk_nil) 3 2432511809 92957972067840 25 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 3 55947771607 2138040665576992 25 NB :=
  (chkN_sound [] sk_nil 3 55947771607 2138040665576992 25 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 9746241323 377751381775680 43 NB :=
  (chkN_sound [] sk_nil 2 9746241323 377751381775680 43 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 249308969 9646582007040 45 NB :=
  (chkN_sound [] sk_nil 2 249308969 9646582007040 45 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 460972283681 17846176713024000 45 NB :=
  (chkN_sound [] sk_nil 2 460972283681 17846176713024000 45 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 272500501 10523544007680 49 NB :=
  (chkN_sound [] sk_nil 2 272500501 10523544007680 49 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 12807523547 494825808861120 49 NB :=
  (chkN_sound [] sk_nil 2 12807523547 494825808861120 49 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 342075097 13154430009600 61 NB :=
  (chkN_sound [] sk_nil 2 342075097 13154430009600 61 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 20182430723 776330611066560 61 NB :=
  (chkN_sound [] sk_nil 2 20182430723 776330611066560 61 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 1190763412657 45803725293427200 61 NB :=
  (chkN_sound [] sk_nil 2 1190763412657 45803725293427200 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 3 5797883 219240500160 31 NB :=
  (good_split (chkN_sound [(2, 9746241323, 377751381775680, 43), (2, 249308969, 9646582007040, 45), (2, 460972283681, 17846176713024000, 45), (2, 272500501, 10523544007680, 49), (2, 12807523547, 494825808861120, 49), (2, 342075097, 13154430009600, 61), (2, 20182430723, 776330611066560, 61), (2, 1190763412657, 45803725293427200, 61)] (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 sk_nil)))))))) 3 5797883 219240500160 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5797883 219240500160 63 NB (by decide +kernel) rfl (by decide)))

private theorem near204 : Good 3 4876019603 184600501134720 31 NB :=
  (chkN_sound [] sk_nil 3 4876019603 184600501134720 31 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 3 141404568487 5353421840923552 31 NB :=
  (chkN_sound [] sk_nil 3 141404568487 5353421840923552 31 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 291293639 11225113608192 49 NB :=
  (chkN_sound [] sk_nil 2 291293639 11225113608192 49 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 13690801033 527814196118528 49 NB :=
  (chkN_sound [] sk_nil 2 13690801033 527814196118528 49 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 21574322497 828085985137664 61 NB :=
  (chkN_sound [] sk_nil 2 21574322497 828085985137664 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 3 6197737 233856533504 33 NB :=
  (good_split (chkN_sound [(2, 291293639, 11225113608192, 49), (2, 13690801033, 527814196118528, 49), (2, 21574322497, 828085985137664, 61)] (sk_cons near206 (sk_cons near207 (sk_cons near208 sk_nil))) 3 6197737 233856533504 33 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6197737 233856533504 65 NB (by decide +kernel) rfl (by decide)))

private theorem near210 : Good 3 192129847 7256860555296 33 NB :=
  (chkN_sound [] sk_nil 3 192129847 7256860555296 33 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 3 8596861 321552733568 45 NB :=
  (chkN_sound [] sk_nil 3 8596861 321552733568 45 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 3 15895595989 594872557100800 45 NB :=
  (chkN_sound [] sk_nil 3 15895595989 594872557100800 45 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 3 9396569 350784800256 49 NB :=
  (chkN_sound [] sk_nil 3 9396569 350784800256 49 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 3 441638743 16494193628704 49 NB :=
  (chkN_sound [] sk_nil 3 441638743 16494193628704 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 4 199927 7308016672 17 NB :=
  (good_split (chkN_sound [(3, 3398759, 131544300096, 19), (3, 57778903, 2243561118304, 19), (3, 982241351, 38147847027840, 19), (3, 3798613, 146160333440, 21), (3, 72173647, 2784354352032, 21), (3, 1371299293, 52910040705280, 21), (3, 4598321, 175392400128, 25), (3, 2432511809, 92957972067840, 25), (3, 55947771607, 2138040665576992, 25), (3, 5797883, 219240500160, 31), (3, 4876019603, 184600501134720, 31), (3, 141404568487, 5353421840923552, 31)] (sk_cons near143 (sk_cons near154 (sk_cons near155 (sk_cons near167 (sk_cons near172 (sk_cons near180 (sk_cons near191 (sk_cons near193 (sk_cons near194 (sk_cons near203 (sk_cons near204 (sk_cons near205 sk_nil)))))))))))) 4 199927 7308016672 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 6197737, 233856533504, 33), (3, 192129847, 7256860555296, 33), (3, 8596861, 321552733568, 45), (3, 15895595989, 594872557100800, 45), (3, 9396569, 350784800256, 49), (3, 441638743, 16494193628704, 49)] (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 sk_nil)))))) 4 199927 7308016672 31 NB (by decide +kernel) rfl (by decide)))

private theorem near216 : Good 2 62608539539 2445415086026880 111 NB :=
  (chkN_sound [] sk_nil 2 62608539539 2445415086026880 111 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 86732930921 3379119027964416 153 NB :=
  (chkN_sound [] sk_nil 2 86732930921 3379119027964416 153 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 90179272547 3512505305384064 159 NB :=
  (chkN_sound [] sk_nil 2 90179272547 3512505305384064 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 3 574390271 22231046236608 19 NB :=
  (good_split (chkN_sound [(2, 62608539539, 2445415086026880, 111), (2, 86732930921, 3379119027964416, 153), (2, 90179272547, 3512505305384064, 159)] (sk_cons near216 (sk_cons near217 (sk_cons near218 sk_nil))) 3 574390271 22231046236608 19 167 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 574390271 22231046236608 167 NB (by decide +kernel) rfl (by decide)))

private theorem near220 : Good 3 9764634607 379162844146592 19 NB :=
  (chkN_sound [] sk_nil 3 9764634607 379162844146592 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 2 30172383059 1185655799285760 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 30172383059 1185655799285760 49 1089 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30172383059 1185655799285760 1089 NB (by decide +kernel) rfl (by decide)))

private theorem near222 : Good 2 46863488581 1827886023898880 75 NB :=
  (chkN_sound [] sk_nil 2 46863488581 1827886023898880 75 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 50715282163 1976092998809600 81 NB :=
  (chkN_sound [] sk_nil 2 50715282163 1976092998809600 81 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 64838525297 2519518573482240 103 NB :=
  (chkN_sound [] sk_nil 2 64838525297 2519518573482240 103 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 69974250073 2717127873363200 111 NB :=
  (chkN_sound [] sk_nil 2 69974250073 2717127873363200 111 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 3 641965597 24701162485120 21 NB :=
  (chkN_sound [(2, 30172383059, 1185655799285760, 49), (2, 46863488581, 1827886023898880, 75), (2, 50715282163, 1976092998809600, 81), (2, 64838525297, 2519518573482240, 103), (2, 69974250073, 2717127873363200, 111)] (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 sk_nil))))) 3 641965597 24701162485120 21 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 3 12197346343 470557145341536 21 NB :=
  (chkN_sound [] sk_nil 3 12197346343 470557145341536 21 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 1716649794041 66900628474699008 49 NB :=
  (chkN_sound [] sk_nil 2 1716649794041 66900628474699008 49 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 45849858691 1778483698928640 61 NB :=
  (chkN_sound [] sk_nil 2 45849858691 1778483698928640 61 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 2705141662769 104960179631771904 61 NB :=
  (chkN_sound [] sk_nil 2 2705141662769 104960179631771904 61 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 52066788683 2015614858785792 69 NB :=
  (chkN_sound [] sk_nil 2 52066788683 2015614858785792 69 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 3917443011209 151556452543702272 73 NB :=
  (chkN_sound [] sk_nil 2 3917443011209 151556452543702272 73 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 56729486177 2193463228678656 75 NB :=
  (chkN_sound [] sk_nil 2 56729486177 2193463228678656 75 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 61392183671 2371311598571520 81 NB :=
  (chkN_sound [] sk_nil 2 61392183671 2371311598571520 81 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 5353553839361 206689447210490112 85 NB :=
  (chkN_sound [] sk_nil 2 5353553839361 206689447210490112 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near236 : Good 3 777116249 29641394982144 25 NB :=
  (good_split (chkN_sound [(2, 1716649794041, 66900628474699008, 49), (2, 45849858691, 1778483698928640, 61), (2, 2705141662769, 104960179631771904, 61), (2, 52066788683, 2015614858785792, 69), (2, 3917443011209, 151556452543702272, 73), (2, 56729486177, 2193463228678656, 75), (2, 61392183671, 2371311598571520, 81), (2, 5353553839361, 206689447210490112, 85)] (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 sk_nil)))))))) 3 777116249 29641394982144 25 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 777116249 29641394982144 95 NB (by decide +kernel) rfl (by decide)))

private theorem near237 : Good 2 2164471479443 83625785593373760 49 NB :=
  (chkN_sound [] sk_nil 2 2164471479443 83625785593373760 49 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 3410830792187 131200224539714880 61 NB :=
  (chkN_sound [] sk_nil 2 3410830792187 131200224539714880 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near239 : Good 3 979842227 37051743727680 31 NB :=
  (good_split (chkN_sound [(2, 2164471479443, 83625785593373760, 49), (2, 3410830792187, 131200224539714880, 61)] (sk_cons near237 (sk_cons near238 sk_nil)) 3 979842227 37051743727680 31 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 979842227 37051743727680 67 NB (by decide +kernel) rfl (by decide)))

private theorem near240 : Good 3 1047417553 39521859976192 33 NB :=
  (chkN_sound [] sk_nil 3 1047417553 39521859976192 33 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 4 33787663 1235058124256 17 NB :=
  (chkN_sound [(3, 574390271, 22231046236608, 19), (3, 9764634607, 379162844146592, 19), (3, 641965597, 24701162485120, 21), (3, 12197346343, 470557145341536, 21), (3, 777116249, 29641394982144, 25), (3, 979842227, 37051743727680, 31), (3, 1047417553, 39521859976192, 33)] (sk_cons near219 (sk_cons near220 (sk_cons near226 (sk_cons near227 (sk_cons near236 (sk_cons near239 (sk_cons near240 sk_nil))))))) 4 33787663 1235058124256 17 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 4 5710115047 208724826305952 17 NB :=
  (chkN_sound [] sk_nil 4 5710115047 208724826305952 17 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 377730221323 14776154446979376 165 NB :=
  (chkN_sound [] sk_nil 2 377730221323 14776154446979376 165 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 447251120953 17479109528743896 195 NB :=
  (chkN_sound [] sk_nil 2 447251120953 17479109528743896 195 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 488963660731 19100882577802608 213 NB :=
  (chkN_sound [] sk_nil 2 488963660731 19100882577802608 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near246 : Good 3 2317363321 90098502725484 25 NB :=
  (good_split (chkN_sound [(2, 377730221323, 14776154446979376, 165), (2, 447251120953, 17479109528743896, 195), (2, 488963660731, 19100882577802608, 213)] (sk_cons near243 (sk_cons near244 (sk_cons near245 sk_nil))) 3 2317363321 90098502725484 25 217 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2317363321 90098502725484 217 NB (by decide +kernel) rfl (by decide)))

private theorem near247 : Good 3 5856993961 225596874788604 31 NB :=
  (chkN_sound [] sk_nil 3 5856993961 225596874788604 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near248 : Good 2 431531191 16979949638784 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 431531191 16979949638784 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 431531191 16979949638784 1763 2943 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 431531191 16979949638784 2943 3919 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 431531191 16979949638784 3919 NB (by decide +kernel) rfl (by decide)))))

private theorem near249 : Good 2 11038573 433614500352 45 NB :=
  (chkN_sound [] sk_nil 2 11038573 433614500352 45 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 20410321477 802186825651200 45 NB :=
  (chkN_sound [] sk_nil 2 20410321477 802186825651200 45 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 893610991 34896112403328 61 NB :=
  (chkN_sound [] sk_nil 2 893610991 34896112403328 61 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 17199637 670131500544 69 NB :=
  (chkN_sound [] sk_nil 2 17199637 670131500544 69 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 1294080151 50387975915904 73 NB :=
  (chkN_sound [] sk_nil 2 1294080151 50387975915904 73 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 18739903 729260750592 75 NB :=
  (chkN_sound [] sk_nil 2 18739903 729260750592 75 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 20280169 788390000640 81 NB :=
  (chkN_sound [] sk_nil 2 20280169 788390000640 81 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 126568534729 4921130383994880 81 NB :=
  (chkN_sound [] sk_nil 2 126568534729 4921130383994880 81 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 1768482079 68718043430784 85 NB :=
  (chkN_sound [] sk_nil 2 1768482079 68718043430784 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near258 : Good 3 256711 9854875008 33 NB :=
  (good_split (chkN_sound [(2, 431531191, 16979949638784, 43), (2, 11038573, 433614500352, 45), (2, 20410321477, 802186825651200, 45), (2, 893610991, 34896112403328, 61), (2, 17199637, 670131500544, 69), (2, 1294080151, 50387975915904, 73), (2, 18739903, 729260750592, 75), (2, 20280169, 788390000640, 81), (2, 126568534729, 4921130383994880, 81), (2, 1768482079, 68718043430784, 85)] (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 sk_nil)))))))))) 3 256711 9854875008 33 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 256711 9854875008 85 NB (by decide +kernel) rfl (by decide)))

private theorem near259 : Good 3 7647677401 293892390453420 33 NB :=
  (chkN_sound [] sk_nil 3 7647677401 293892390453420 33 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 1495119619357 58346686126278792 49 NB :=
  (chkN_sound [] sk_nil 2 1495119619357 58346686126278792 49 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 1066567957 41439133478952 61 NB :=
  (chkN_sound [] sk_nil 2 1066567957 41439133478952 61 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 3712723058317 144250325800076232 61 NB :=
  (chkN_sound [] sk_nil 2 3712723058317 144250325800076232 61 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 20528599 795781156896 69 NB :=
  (chkN_sound [] sk_nil 2 20528599 795781156896 69 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 92152880911 3573057394463040 69 NB :=
  (chkN_sound [] sk_nil 2 92152880911 3573057394463040 69 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 6174243021037 239394857131687752 69 NB :=
  (chkN_sound [] sk_nil 2 6174243021037 239394857131687752 69 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 1544547277 59835721400136 73 NB :=
  (chkN_sound [] sk_nil 2 1544547277 59835721400136 73 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 7786062823357 301632714169898760 73 NB :=
  (chkN_sound [] sk_nil 2 7786062823357 301632714169898760 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near268 : Good 3 306397 11702664072 39 NB :=
  (good_split (chkN_sound [(2, 1495119619357, 58346686126278792, 49), (2, 1066567957, 41439133478952, 61), (2, 3712723058317, 144250325800076232, 61), (2, 20528599, 795781156896, 69), (2, 92152880911, 3573057394463040, 69), (2, 6174243021037, 239394857131687752, 69), (2, 1544547277, 59835721400136, 73), (2, 7786062823357, 301632714169898760, 73)] (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil)))))))) 3 306397 11702664072 39 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 306397 11702664072 77 NB (by decide +kernel) rfl (by decide)))

private theorem near269 : Good 3 419457493 16032649778640 39 NB :=
  (chkN_sound [] sk_nil 3 419457493 16032649778640 39 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 3 13920361 530623426212 43 NB :=
  (chkN_sound [] sk_nil 3 13920361 530623426212 43 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 3 356083 13550453136 45 NB :=
  (chkN_sound [] sk_nil 3 356083 13550453136 45 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 3 28311091081 1077938854933644 45 NB :=
  (chkN_sound [] sk_nil 3 28311091081 1077938854933644 45 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 3 18292729 695076652908 49 NB :=
  (chkN_sound [] sk_nil 3 18292729 695076652908 49 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 3 40408638361 1535439108586284 49 NB :=
  (chkN_sound [] sk_nil 3 40408638361 1535439108586284 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near275 : Good 4 8281 307964844 17 NB :=
  (good_split (chkN_sound [(3, 2317363321, 90098502725484, 25), (3, 5856993961, 225596874788604, 31), (3, 256711, 9854875008, 33), (3, 7647677401, 293892390453420, 33), (3, 306397, 11702664072, 39), (3, 419457493, 16032649778640, 39), (3, 13920361, 530623426212, 43), (3, 356083, 13550453136, 45), (3, 28311091081, 1077938854933644, 45), (3, 18292729, 695076652908, 49), (3, 40408638361, 1535439108586284, 49)] (sk_cons near246 (sk_cons near247 (sk_cons near258 (sk_cons near259 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil))))))))))) 4 8281 307964844 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 8281 307964844 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near276 : Good 2 2349742031 92475642967488 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 2349742031 92475642967488 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2349742031 92475642967488 1795 3515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2349742031 92475642967488 3515 4611 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2349742031 92475642967488 4611 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near277 : Good 2 2542871513 99973668072960 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 2542871513 99973668072960 81 1357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2542871513 99973668072960 1357 NB (by decide +kernel) rfl (by decide)))

private theorem near278 : Good 2 3508518923 137463793600320 111 NB :=
  (chkN_sound [] sk_nil 2 3508518923 137463793600320 111 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 552382506767 21610558024821216 133 NB :=
  (chkN_sound [] sk_nil 2 552382506767 21610558024821216 133 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 4860425297 189949969338624 153 NB :=
  (chkN_sound [] sk_nil 2 4860425297 189949969338624 153 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 5053554779 197447994444096 159 NB :=
  (chkN_sound [] sk_nil 2 5053554779 197447994444096 159 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 5246684261 204946019549568 165 NB :=
  (chkN_sound [] sk_nil 2 5246684261 204946019549568 165 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 897698020583 35062015064037984 169 NB :=
  (chkN_sound [] sk_nil 2 897698020583 35062015064037984 169 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 963362044463 37618841625003936 175 NB :=
  (chkN_sound [] sk_nil 2 963362044463 37618841625003936 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near285 : Good 3 32188247 1249670850912 25 NB :=
  (good_split (chkN_sound [(2, 2349742031, 92475642967488, 75), (2, 2542871513, 99973668072960, 81), (2, 3508518923, 137463793600320, 111), (2, 552382506767, 21610558024821216, 133), (2, 4860425297, 189949969338624, 153), (2, 5053554779, 197447994444096, 159), (2, 5246684261, 204946019549568, 165), (2, 897698020583, 35062015064037984, 169), (2, 963362044463, 37618841625003936, 175)] (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 sk_nil))))))))) 3 32188247 1249670850912 25 187 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32188247 1249670850912 187 NB (by decide +kernel) rfl (by decide)))

private theorem near286 : Good 2 204589897421 7986958825891320 73 NB :=
  (chkN_sound [] sk_nil 2 204589897421 7986958825891320 73 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 2962718213 115594553709360 75 NB :=
  (chkN_sound [] sk_nil 2 2962718213 115594553709360 75 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 3206229299 124967085091200 81 NB :=
  (chkN_sound [] sk_nil 2 3206229299 124967085091200 81 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 279591311909 10892443554261720 85 NB :=
  (chkN_sound [] sk_nil 2 279591311909 10892443554261720 85 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 321475218701 12513891483320040 91 NB :=
  (chkN_sound [] sk_nil 2 321475218701 12513891483320040 91 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 4423784729 171829742000400 111 NB :=
  (chkN_sound [] sk_nil 2 4423784729 171829742000400 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 3 40585181 1562088563640 31 NB :=
  (good_split (chkN_sound [(2, 204589897421, 7986958825891320, 73), (2, 2962718213, 115594553709360, 75), (2, 3206229299, 124967085091200, 81), (2, 279591311909, 10892443554261720, 85), (2, 321475218701, 12513891483320040, 91), (2, 4423784729, 171829742000400, 111)] (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 sk_nil)))))) 3 40585181 1562088563640 31 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40585181 1562088563640 117 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 2 1865518837 73314023253504 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 1865518837 73314023253504 45 1125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1865518837 73314023253504 1125 NB (by decide +kernel) rfl (by decide)))

private theorem near294 : Good 2 2039055473 79978934458368 49 NB :=
  (chkN_sound [] sk_nil 2 2039055473 79978934458368 49 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 95835607231 3760676147344512 49 NB :=
  (chkN_sound [] sk_nil 2 95835607231 3760676147344512 49 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 2559665381 99973668072960 61 NB :=
  (chkN_sound [] sk_nil 2 2559665381 99973668072960 61 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 151020257479 5900112644105856 61 NB :=
  (chkN_sound [] sk_nil 2 151020257479 5900112644105856 61 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 2906738653 113303490482688 69 NB :=
  (chkN_sound [] sk_nil 2 2906738653 113303490482688 69 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 218699545519 8519422747617408 73 NB :=
  (chkN_sound [] sk_nil 2 218699545519 8519422747617408 73 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 3167043607 123300857289984 75 NB :=
  (chkN_sound [] sk_nil 2 3167043607 123300857289984 75 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 231194183311 9002628809970048 75 NB :=
  (chkN_sound [] sk_nil 2 231194183311 9002628809970048 75 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 3427348561 133298224097280 81 NB :=
  (chkN_sound [] sk_nil 2 3427348561 133298224097280 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near303 : Good 3 43384159 1666227801216 33 NB :=
  (good_split (chkN_sound [(2, 1865518837, 73314023253504, 45), (2, 2039055473, 79978934458368, 49), (2, 95835607231, 3760676147344512, 49), (2, 2559665381, 99973668072960, 61), (2, 151020257479, 5900112644105856, 61), (2, 2906738653, 113303490482688, 69), (2, 218699545519, 8519422747617408, 73), (2, 3167043607, 123300857289984, 75), (2, 231194183311, 9002628809970048, 75), (2, 3427348561, 133298224097280, 81)] (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 sk_nil)))))))))) 3 43384159 1666227801216 33 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 43384159 1666227801216 81 NB (by decide +kernel) rfl (by decide)))

private theorem near304 : Good 2 57831083947 2275025784085296 45 NB :=
  (chkN_sound [] sk_nil 2 57831083947 2275025784085296 45 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 3 1344908929 51705131456484 33 NB :=
  (chkN_sound [(2, 57831083947, 2275025784085296, 45)] (sk_cons near304 sk_nil) 3 1344908929 51705131456484 33 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 2433711371 94974984669312 49 NB :=
  (chkN_sound [] sk_nil 2 2433711371 94974984669312 49 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 3055084487 118718730836640 61 NB :=
  (chkN_sound [] sk_nil 2 3055084487 118718730836640 61 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 180249984733 7006383764875704 61 NB :=
  (chkN_sound [] sk_nil 2 180249984733 7006383764875704 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near309 : Good 3 51781093 1978645513944 39 NB :=
  (good_split (chkN_sound [(2, 2433711371, 94974984669312, 49), (2, 3055084487, 118718730836640, 61), (2, 180249984733, 7006383764875704, 61)] (sk_cons near306 (sk_cons near307 (sk_cons near308 sk_nil))) 3 51781093 1978645513944 39 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51781093 1978645513944 65 NB (by decide +kernel) rfl (by decide)))

private theorem near310 : Good 3 2352541009 89715953171724 43 NB :=
  (chkN_sound [] sk_nil 3 2352541009 89715953171724 43 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 3 60178027 2291063226672 45 NB :=
  (chkN_sound [] sk_nil 3 60178027 2291063226672 45 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 3 65775983 2499341701824 49 NB :=
  (chkN_sound [] sk_nil 3 65775983 2499341701824 49 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 3 82569851 3124177127280 61 NB :=
  (chkN_sound [] sk_nil 3 82569851 3124177127280 61 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 3 4871621209 184378520128308 61 NB :=
  (chkN_sound [] sk_nil 3 4871621209 184378520128308 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near315 : Good 4 1399489 52069618788 17 NB :=
  (good_split (chkN_sound [(3, 32188247, 1249670850912, 25), (3, 40585181, 1562088563640, 31), (3, 43384159, 1666227801216, 33), (3, 1344908929, 51705131456484, 33), (3, 51781093, 1978645513944, 39), (3, 2352541009, 89715953171724, 43), (3, 60178027, 2291063226672, 45), (3, 65775983, 2499341701824, 49), (3, 82569851, 3124177127280, 61), (3, 4871621209, 184378520128308, 61)] (sk_cons near285 (sk_cons near292 (sk_cons near303 (sk_cons near305 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 sk_nil)))))))))) 4 1399489 52069618788 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1399489 52069618788 61 NB (by decide +kernel) rfl (by decide)))

private theorem near316 : Good 3 5439813743 211194939247776 25 NB :=
  (chkN_sound [] sk_nil 3 5439813743 211194939247776 25 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 3 6858895589 263993674059720 31 NB :=
  (chkN_sound [] sk_nil 3 6858895589 263993674059720 31 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 579221906809 22527460186429440 81 NB :=
  (chkN_sound [] sk_nil 2 579221906809 22527460186429440 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near319 : Good 3 7331922871 281593252330368 33 NB :=
  (good_split (chkN_sound [(2, 579221906809, 22527460186429440, 81)] (sk_cons near318 sk_nil) 3 7331922871 281593252330368 33 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7331922871 281593252330368 91 NB (by decide +kernel) rfl (by decide)))

private theorem near320 : Good 3 8751004717 334391987142312 39 NB :=
  (chkN_sound [] sk_nil 3 8751004717 334391987142312 39 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 4 236513641 8799789135324 17 NB :=
  (chkN_sound [(3, 5439813743, 211194939247776, 25), (3, 6858895589, 263993674059720, 31), (3, 7331922871, 281593252330368, 33), (3, 8751004717, 334391987142312, 39)] (sk_cons near316 (sk_cons near317 (sk_cons near319 (sk_cons near320 sk_nil)))) 4 236513641 8799789135324 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near322 : Good 2 364554463 14350081152000 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 364554463 14350081152000 333 2053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 14350081152000 2053 3773 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 14350081152000 3773 5493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 14350081152000 5493 7213 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 14350081152000 7213 8933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364554463 14350081152000 8933 10653 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 364554463 14350081152000 10653 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near323 : Good 2 382176431 15041651328000 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 382176431 15041651328000 349 2069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 15041651328000 2069 3789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 15041651328000 3789 5211 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 15041651328000 5211 6163 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 15041651328000 6163 7127 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 15041651328000 7127 8103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382176431 15041651328000 8103 9051 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 382176431 15041651328000 9051 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near324 : Good 2 388784669 15300990144000 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 388784669 15300990144000 355 2075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 15300990144000 2075 3795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 15300990144000 3795 4807 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 15300990144000 4807 5771 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 15300990144000 5771 6705 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 388784669 15300990144000 6705 7657 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 388784669 15300990144000 7657 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near325 : Good 2 397595653 15646775232000 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 397595653 15646775232000 363 2083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 15646775232000 2083 3429 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 15646775232000 3429 4165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 15646775232000 4165 4905 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 397595653 15646775232000 4905 5629 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 397595653 15646775232000 5629 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near326 : Good 2 404203891 15906114048000 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 404203891 15906114048000 369 2089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 15906114048000 2089 3211 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 15906114048000 3211 3955 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 15906114048000 3955 4723 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 404203891 15906114048000 4723 5481 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 404203891 15906114048000 5481 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near327 : Good 2 410812129 16165452864000 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 410812129 16165452864000 375 2095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 410812129 16165452864000 2095 3059 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 410812129 16165452864000 3059 3805 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 410812129 16165452864000 3805 4565 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 410812129 16165452864000 4565 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near328 : Good 2 421825859 16597684224000 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 421825859 16597684224000 385 2105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 421825859 16597684224000 2105 3069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 421825859 16597684224000 3069 4023 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 421825859 16597684224000 4023 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near329 : Good 2 437245081 17202808128000 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 437245081 17202808128000 399 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 437245081 17202808128000 1915 2671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 437245081 17202808128000 2671 3393 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 437245081 17202808128000 3393 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near330 : Good 2 441650573 17375700672000 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 441650573 17375700672000 403 1923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 441650573 17375700672000 1923 2919 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 441650573 17375700672000 2919 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near331 : Good 2 450461557 17721485760000 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 450461557 17721485760000 411 1803 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 450461557 17721485760000 1803 2553 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 450461557 17721485760000 2553 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 2 463678033 18240163392000 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 463678033 18240163392000 423 1699 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 463678033 18240163392000 1699 2425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 463678033 18240163392000 2425 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near333 : Good 2 481300001 18931733568000 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 481300001 18931733568000 439 1761 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 481300001 18931733568000 1761 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 2 483502747 19018179840000 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 483502747 19018179840000 441 1609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 483502747 19018179840000 1609 2349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 483502747 19018179840000 2349 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 2 487908239 19191072384000 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 487908239 19191072384000 445 1721 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 487908239 19191072384000 1721 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near336 : Good 2 503327461 19796196288000 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 503327461 19796196288000 459 1551 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 503327461 19796196288000 1551 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near337 : Good 2 509935699 20055535104000 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 509935699 20055535104000 465 1543 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 509935699 20055535104000 1543 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near338 : Good 2 527557667 20747105280000 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 527557667 20747105280000 481 1649 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 527557667 20747105280000 1649 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near339 : Good 2 536368651 21092890368000 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 536368651 21092890368000 489 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 536368651 21092890368000 1491 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near340 : Good 2 540774143 21265782912000 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 540774143 21265782912000 493 1629 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 540774143 21265782912000 1629 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near341 : Good 2 549585127 21611568000000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 549585127 21611568000000 501 1477 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 549585127 21611568000000 1477 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near342 : Good 2 560598857 22043799360000 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 560598857 22043799360000 511 1655 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 560598857 22043799360000 1655 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near343 : Good 2 576018079 22648923264000 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 576018079 22648923264000 525 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 576018079 22648923264000 1453 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near344 : Good 2 580423571 22821815808000 529 NB :=
  (good_split (chkN_sound [] sk_nil 2 580423571 22821815808000 529 1637 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 580423571 22821815808000 1637 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near345 : Good 2 582626317 22908262080000 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 582626317 22908262080000 531 1461 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 582626317 22908262080000 1461 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near346 : Good 2 595842793 23426939712000 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 595842793 23426939712000 543 1435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 595842793 23426939712000 1435 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near347 : Good 2 602451031 23686278528000 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 602451031 23686278528000 549 1429 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 602451031 23686278528000 1429 NB (by decide +kernel) rfl (by decide)))

private theorem near348 : Good 2 606856523 23859171072000 553 NB :=
  (chkN_sound [] sk_nil 2 606856523 23859171072000 553 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 620072999 24377848704000 565 NB :=
  (chkN_sound [] sk_nil 2 620072999 24377848704000 565 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near350 : Good 2 635492221 24982972608000 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 635492221 24982972608000 579 1435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 635492221 24982972608000 1435 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near351 : Good 2 648708697 25501650240000 591 NB :=
  (good_split (chkN_sound [] sk_nil 2 648708697 25501650240000 591 1435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 648708697 25501650240000 1435 NB (by decide +kernel) rfl (by decide)))

private theorem near352 : Good 2 659722427 25933881600000 601 NB :=
  (chkN_sound [] sk_nil 2 659722427 25933881600000 601 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 675141649 26539005504000 615 NB :=
  (chkN_sound [] sk_nil 2 675141649 26539005504000 615 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 679547141 26711898048000 619 NB :=
  (chkN_sound [] sk_nil 2 679547141 26711898048000 619 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 681749887 26798344320000 621 NB :=
  (chkN_sound [] sk_nil 2 681749887 26798344320000 621 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 694966363 27317021952000 633 NB :=
  (chkN_sound [] sk_nil 2 694966363 27317021952000 633 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 705980093 27749253312000 643 NB :=
  (chkN_sound [] sk_nil 2 705980093 27749253312000 643 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 719196569 28267930944000 655 NB :=
  (chkN_sound [] sk_nil 2 719196569 28267930944000 655 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 725804807 28527269760000 661 NB :=
  (chkN_sound [] sk_nil 2 725804807 28527269760000 661 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 728007553 28613716032000 663 NB :=
  (chkN_sound [] sk_nil 2 728007553 28613716032000 663 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 734615791 28873054848000 669 NB :=
  (chkN_sound [] sk_nil 2 734615791 28873054848000 669 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 741224029 29132393664000 675 NB :=
  (chkN_sound [] sk_nil 2 741224029 29132393664000 675 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 745629521 29305286208000 679 NB :=
  (chkN_sound [] sk_nil 2 745629521 29305286208000 679 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 761048743 29910410112000 693 NB :=
  (chkN_sound [] sk_nil 2 761048743 29910410112000 693 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 767656981 30169748928000 699 NB :=
  (chkN_sound [] sk_nil 2 767656981 30169748928000 699 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 774265219 30429087744000 705 NB :=
  (chkN_sound [] sk_nil 2 774265219 30429087744000 705 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 780873457 30688426560000 711 NB :=
  (chkN_sound [] sk_nil 2 780873457 30688426560000 711 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 807306409 31725781824000 735 NB :=
  (chkN_sound [] sk_nil 2 807306409 31725781824000 735 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 813914647 31985120640000 741 NB :=
  (chkN_sound [] sk_nil 2 813914647 31985120640000 741 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 827131123 32503798272000 753 NB :=
  (chkN_sound [] sk_nil 2 827131123 32503798272000 753 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 833739361 32763137088000 759 NB :=
  (chkN_sound [] sk_nil 2 833739361 32763137088000 759 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 879997027 34578508800000 801 NB :=
  (chkN_sound [] sk_nil 2 879997027 34578508800000 801 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 899821741 35356525248000 819 NB :=
  (chkN_sound [] sk_nil 2 899821741 35356525248000 819 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 904227233 35529417792000 823 NB :=
  (chkN_sound [] sk_nil 2 904227233 35529417792000 823 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 906429979 35615864064000 825 NB :=
  (chkN_sound [] sk_nil 2 906429979 35615864064000 825 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 913038217 35875202880000 831 NB :=
  (chkN_sound [] sk_nil 2 913038217 35875202880000 831 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 926254693 36393880512000 843 NB :=
  (chkN_sound [] sk_nil 2 926254693 36393880512000 843 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 937268423 36826111872000 853 NB :=
  (chkN_sound [] sk_nil 2 937268423 36826111872000 853 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 946079407 37171896960000 861 NB :=
  (chkN_sound [] sk_nil 2 946079407 37171896960000 861 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 965904121 37949913408000 879 NB :=
  (chkN_sound [] sk_nil 2 965904121 37949913408000 879 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 976917851 38382144768000 889 NB :=
  (chkN_sound [] sk_nil 2 976917851 38382144768000 889 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near382 : Good 3 1101373 43223136000 21 NB :=
  (good_split (chkN_sound [(2, 364554463, 14350081152000, 333), (2, 382176431, 15041651328000, 349), (2, 388784669, 15300990144000, 355), (2, 397595653, 15646775232000, 363), (2, 404203891, 15906114048000, 369), (2, 410812129, 16165452864000, 375), (2, 421825859, 16597684224000, 385), (2, 437245081, 17202808128000, 399), (2, 441650573, 17375700672000, 403), (2, 450461557, 17721485760000, 411)] (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 sk_nil)))))))))) 3 1101373 43223136000 21 411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 463678033, 18240163392000, 423), (2, 481300001, 18931733568000, 439), (2, 483502747, 19018179840000, 441), (2, 487908239, 19191072384000, 445), (2, 503327461, 19796196288000, 459), (2, 509935699, 20055535104000, 465), (2, 527557667, 20747105280000, 481), (2, 536368651, 21092890368000, 489), (2, 540774143, 21265782912000, 493), (2, 549585127, 21611568000000, 501)] (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 sk_nil)))))))))) 3 1101373 43223136000 411 501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 560598857, 22043799360000, 511), (2, 576018079, 22648923264000, 525), (2, 580423571, 22821815808000, 529), (2, 582626317, 22908262080000, 531), (2, 595842793, 23426939712000, 543), (2, 602451031, 23686278528000, 549), (2, 606856523, 23859171072000, 553), (2, 620072999, 24377848704000, 565), (2, 635492221, 24982972608000, 579), (2, 648708697, 25501650240000, 591)] (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 sk_nil)))))))))) 3 1101373 43223136000 501 591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 659722427, 25933881600000, 601), (2, 675141649, 26539005504000, 615), (2, 679547141, 26711898048000, 619), (2, 681749887, 26798344320000, 621), (2, 694966363, 27317021952000, 633), (2, 705980093, 27749253312000, 643), (2, 719196569, 28267930944000, 655), (2, 725804807, 28527269760000, 661), (2, 728007553, 28613716032000, 663), (2, 734615791, 28873054848000, 669)] (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 sk_nil)))))))))) 3 1101373 43223136000 591 669 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 741224029, 29132393664000, 675), (2, 745629521, 29305286208000, 679), (2, 761048743, 29910410112000, 693), (2, 767656981, 30169748928000, 699), (2, 774265219, 30429087744000, 705), (2, 780873457, 30688426560000, 711), (2, 807306409, 31725781824000, 735), (2, 813914647, 31985120640000, 741), (2, 827131123, 32503798272000, 753), (2, 833739361, 32763137088000, 759)] (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 sk_nil)))))))))) 3 1101373 43223136000 669 759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 879997027, 34578508800000, 801), (2, 899821741, 35356525248000, 819), (2, 904227233, 35529417792000, 823), (2, 906429979, 35615864064000, 825), (2, 913038217, 35875202880000, 831), (2, 926254693, 36393880512000, 843), (2, 937268423, 36826111872000, 853), (2, 946079407, 37171896960000, 861), (2, 965904121, 37949913408000, 879), (2, 976917851, 38382144768000, 889)] (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 sk_nil)))))))))) 3 1101373 43223136000 759 889 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1101373 43223136000 889 NB (by decide +kernel) rfl (by decide))))))))

private theorem near383 : Good 3 20926087 823400740800 21 NB :=
  (chkN_sound [] sk_nil 3 20926087 823400740800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 2 10560601961 415512650995200 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 10560601961 415512650995200 91 1811 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10560601961 415512650995200 1811 NB (by decide +kernel) rfl (by decide)))

private theorem near385 : Good 2 13600391441 534393564249600 103 NB :=
  (chkN_sound [] sk_nil 2 13600391441 534393564249600 103 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 145323269 5705453952000 111 NB :=
  (chkN_sound [] sk_nil 2 145323269 5705453952000 111 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 201319391 7883900006400 153 NB :=
  (chkN_sound [] sk_nil 2 201319391 7883900006400 153 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 209318837 8195106585600 159 NB :=
  (chkN_sound [] sk_nil 2 209318837 8195106585600 159 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 217318283 8506313164800 165 NB :=
  (chkN_sound [] sk_nil 2 217318283 8506313164800 165 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 37182758249 1455253832102400 169 NB :=
  (chkN_sound [] sk_nil 2 37182758249 1455253832102400 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near391 : Good 3 1333241 51867763200 25 NB :=
  (good_split (chkN_sound [(2, 10560601961, 415512650995200, 91), (2, 13600391441, 534393564249600, 103), (2, 145323269, 5705453952000, 111), (2, 201319391, 7883900006400, 153), (2, 209318837, 8195106585600, 159), (2, 217318283, 8506313164800, 165), (2, 37182758249, 1455253832102400, 169)] (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 sk_nil))))))) 3 1333241 51867763200 25 181 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1333241 51867763200 181 NB (by decide +kernel) rfl (by decide)))

private theorem near392 : Good 2 89571130103 3518709055488000 129 NB :=
  (chkN_sound [] sk_nil 2 89571130103 3518709055488000 129 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 110729664773 4343406490368000 159 NB :=
  (chkN_sound [] sk_nil 2 110729664773 4343406490368000 159 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 114961371707 4508345977344000 165 NB :=
  (chkN_sound [] sk_nil 2 114961371707 4508345977344000 165 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 136119906377 5333043412224000 195 NB :=
  (chkN_sound [] sk_nil 2 136119906377 5333043412224000 195 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 140351613311 5497982899200000 201 NB :=
  (chkN_sound [] sk_nil 2 140351613311 5497982899200000 201 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 148815027179 5827861873152000 213 NB :=
  (chkN_sound [] sk_nil 2 148815027179 5827861873152000 213 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 169973561849 6652559308032000 243 NB :=
  (chkN_sound [] sk_nil 2 169973561849 6652559308032000 243 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 195363803453 7642196229888000 279 NB :=
  (chkN_sound [] sk_nil 2 195363803453 7642196229888000 279 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 199595510387 7807135716864000 285 NB :=
  (chkN_sound [] sk_nil 2 199595510387 7807135716864000 285 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 203827217321 7972075203840000 291 NB :=
  (chkN_sound [] sk_nil 2 203827217321 7972075203840000 291 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near402 : Good 3 705284489 27489914496000 25 NB :=
  (good_split (chkN_sound [(2, 89571130103, 3518709055488000, 129), (2, 110729664773, 4343406490368000, 159), (2, 114961371707, 4508345977344000, 165), (2, 136119906377, 5333043412224000, 195), (2, 140351613311, 5497982899200000, 201), (2, 148815027179, 5827861873152000, 213), (2, 169973561849, 6652559308032000, 243), (2, 195363803453, 7642196229888000, 279), (2, 199595510387, 7807135716864000, 285), (2, 203827217321, 7972075203840000, 291)] (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 sk_nil)))))))))) 3 705284489 27489914496000 25 291 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 705284489 27489914496000 291 NB (by decide +kernel) rfl (by decide)))

private theorem near403 : Good 2 8474137763 331499841552000 73 NB :=
  (chkN_sound [] sk_nil 2 8474137763 331499841552000 73 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 122716139 4797768096000 75 NB :=
  (chkN_sound [] sk_nil 2 122716139 4797768096000 75 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 132802397 5186776320000 81 NB :=
  (chkN_sound [] sk_nil 2 132802397 5186776320000 81 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 828819759677 32375857789440000 81 NB :=
  (chkN_sound [] sk_nil 2 828819759677 32375857789440000 81 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 11580705227 452092390992000 85 NB :=
  (chkN_sound [] sk_nil 2 11580705227 452092390992000 85 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 13315541603 519390813744000 91 NB :=
  (chkN_sound [] sk_nil 2 13315541603 519390813744000 91 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 17148319643 667991955312000 103 NB :=
  (chkN_sound [] sk_nil 2 17148319643 667991955312000 103 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 183233687 7131817440000 111 NB :=
  (chkN_sound [] sk_nil 2 183233687 7131817440000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near411 : Good 3 1681043 64834704000 31 NB :=
  (good_split (chkN_sound [(2, 8474137763, 331499841552000, 73), (2, 122716139, 4797768096000, 75), (2, 132802397, 5186776320000, 81), (2, 828819759677, 32375857789440000, 81), (2, 11580705227, 452092390992000, 85), (2, 13315541603, 519390813744000, 91), (2, 17148319643, 667991955312000, 103), (2, 183233687, 7131817440000, 111)] (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 sk_nil)))))))) 3 1681043 64834704000 31 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1681043 64834704000 125 NB (by decide +kernel) rfl (by decide)))

private theorem near412 : Good 3 1413757163 54590820768000 31 NB :=
  (chkN_sound [] sk_nil 3 1413757163 54590820768000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 2 84457919 3319536844800 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 84457919 3319536844800 49 1205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 84457919 3319536844800 1205 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 2 3969522193 156087388723200 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 3969522193 156087388723200 49 1277 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3969522193 156087388723200 1277 NB (by decide +kernel) rfl (by decide)))

private theorem near415 : Good 2 120397459 4702677196800 69 NB :=
  (chkN_sound [] sk_nil 2 120397459 4702677196800 69 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 540464193451 21115020613632000 69 NB :=
  (chkN_sound [] sk_nil 2 540464193451 21115020613632000 69 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 9058561057 353599830988800 73 NB :=
  (chkN_sound [] sk_nil 2 9058561057 353599830988800 73 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 131179321 5117619302400 75 NB :=
  (chkN_sound [] sk_nil 2 131179321 5117619302400 75 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 9576090433 373655366092800 75 NB :=
  (chkN_sound [] sk_nil 2 9576090433 373655366092800 75 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 141961183 5532561408000 81 NB :=
  (chkN_sound [] sk_nil 2 141961183 5532561408000 81 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 885979743103 34534248308736000 81 NB :=
  (chkN_sound [] sk_nil 2 885979743103 34534248308736000 81 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 12379374553 482231883724800 85 NB :=
  (chkN_sound [] sk_nil 2 12379374553 482231883724800 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near423 : Good 3 1796977 69157017600 33 NB :=
  (good_split (chkN_sound [(2, 84457919, 3319536844800, 49), (2, 3969522193, 156087388723200, 49), (2, 120397459, 4702677196800, 69), (2, 540464193451, 21115020613632000, 69), (2, 9058561057, 353599830988800, 73), (2, 131179321, 5117619302400, 75), (2, 9576090433, 373655366092800, 75), (2, 141961183, 5532561408000, 81), (2, 885979743103, 34534248308736000, 81), (2, 12379374553, 482231883724800, 85)] (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 sk_nil)))))))))) 3 1796977 69157017600 33 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1796977 69157017600 85 NB (by decide +kernel) rfl (by decide)))

private theorem near424 : Good 2 280815392767 10972644755371200 73 NB :=
  (chkN_sound [] sk_nil 2 280815392767 10972644755371200 73 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 4066558951 158806123977600 75 NB :=
  (chkN_sound [] sk_nil 2 4066558951 158806123977600 75 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 4400796673 171682296192000 81 NB :=
  (chkN_sound [] sk_nil 2 4400796673 171682296192000 81 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 383760611143 14964258141835200 85 NB :=
  (chkN_sound [] sk_nil 2 383760611143 14964258141835200 85 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 441249499327 17191835934926400 91 NB :=
  (chkN_sound [] sk_nil 2 441249499327 17191835934926400 91 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 568259833687 22110533720827200 103 NB :=
  (chkN_sound [] sk_nil 2 568259833687 22110533720827200 103 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 6071985283 236063157264000 111 NB :=
  (chkN_sound [] sk_nil 2 6071985283 236063157264000 111 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 3 55706287 2146028702400 33 NB :=
  (chkN_sound [(2, 280815392767, 10972644755371200, 73), (2, 4066558951, 158806123977600, 75), (2, 4400796673, 171682296192000, 81), (2, 383760611143, 14964258141835200, 85), (2, 441249499327, 17191835934926400, 91), (2, 568259833687, 22110533720827200, 103), (2, 6071985283, 236063157264000, 111)] (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 sk_nil))))))) 3 55706287 2146028702400 33 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 3 53533741807 2062402740024000 33 NB :=
  (chkN_sound [] sk_nil 3 53533741807 2062402740024000 33 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 3605373499 141499580323200 43 NB :=
  (chkN_sound [] sk_nil 2 3605373499 141499580323200 43 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 92225497 3613454169600 45 NB :=
  (chkN_sound [] sk_nil 2 92225497 3613454169600 45 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 7465975699 290800936694400 61 NB :=
  (chkN_sound [] sk_nil 2 7465975699 290800936694400 61 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 143700193 5584429171200 69 NB :=
  (chkN_sound [] sk_nil 2 143700193 5584429171200 69 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 645070166377 25074086978688000 69 NB :=
  (chkN_sound [] sk_nil 2 645070166377 25074086978688000 69 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 10811830939 419899799299200 73 NB :=
  (chkN_sound [] sk_nil 2 10811830939 419899799299200 73 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 11429527291 443715747235200 75 NB :=
  (chkN_sound [] sk_nil 2 11429527291 443715747235200 75 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 169437541 6569916672000 81 NB :=
  (chkN_sound [] sk_nil 2 169437541 6569916672000 81 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 1057459693381 41009419866624000 81 NB :=
  (chkN_sound [] sk_nil 2 1057459693381 41009419866624000 81 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 14775382531 572650361923200 85 NB :=
  (chkN_sound [] sk_nil 2 14775382531 572650361923200 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near443 : Good 3 2144779 82123958400 39 NB :=
  (good_split (chkN_sound [(2, 3605373499, 141499580323200, 43), (2, 92225497, 3613454169600, 45), (2, 7465975699, 290800936694400, 61), (2, 143700193, 5584429171200, 69), (2, 645070166377, 25074086978688000, 69), (2, 10811830939, 419899799299200, 73), (2, 11429527291, 443715747235200, 75), (2, 169437541, 6569916672000, 81), (2, 1057459693381, 41009419866624000, 81), (2, 14775382531, 572650361923200, 85)] (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 sk_nil)))))))))) 3 2144779 82123958400 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2144779 82123958400 85 NB (by decide +kernel) rfl (by decide)))

private theorem near444 : Good 2 196725564217 7650667964544000 69 NB :=
  (chkN_sound [] sk_nil 2 196725564217 7650667964544000 69 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 296556447551 11476001946816000 103 NB :=
  (chkN_sound [] sk_nil 2 296556447551 11476001946816000 103 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 3 2936202451 112509823008000 39 NB :=
  (chkN_sound [(2, 196725564217, 7650667964544000, 69), (2, 296556447551, 11476001946816000, 103)] (sk_cons near444 (sk_cons near445 sk_nil)) 3 2936202451 112509823008000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near447 : Good 3 97442527 3723673166400 43 NB :=
  (good_split (chkN_sound [] sk_nil 3 97442527 3723673166400 43 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 97442527 3723673166400 57 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near448 : Good 3 2492581 95090899200 45 NB :=
  (good_split (chkN_sound [] sk_nil 3 2492581 95090899200 45 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2492581 95090899200 71 NB (by decide +kernel) rfl (by decide)))

private theorem near449 : Good 3 107180983 4091069822400 45 NB :=
  (chkN_sound [] sk_nil 3 107180983 4091069822400 45 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 3 128049103 4877730897600 49 NB :=
  (chkN_sound [] sk_nil 3 128049103 4877730897600 49 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 3 3420053 129669408000 61 NB :=
  (chkN_sound [] sk_nil 3 3420053 129669408000 61 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 3 201783127 7652656228800 61 NB :=
  (chkN_sound [] sk_nil 3 201783127 7652656228800 61 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 3 3883789 146958662400 69 NB :=
  (chkN_sound [] sk_nil 3 3883789 146958662400 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near454 : Good 4 57967 2161156800 17 NB :=
  (good_split (chkN_sound [(3, 1101373, 43223136000, 21), (3, 20926087, 823400740800, 21), (3, 1333241, 51867763200, 25), (3, 705284489, 27489914496000, 25), (3, 1681043, 64834704000, 31), (3, 1413757163, 54590820768000, 31), (3, 1796977, 69157017600, 33), (3, 55706287, 2146028702400, 33), (3, 53533741807, 2062402740024000, 33), (3, 2144779, 82123958400, 39), (3, 2936202451, 112509823008000, 39)] (sk_cons near382 (sk_cons near383 (sk_cons near391 (sk_cons near402 (sk_cons near411 (sk_cons near412 (sk_cons near423 (sk_cons near431 (sk_cons near432 (sk_cons near443 (sk_cons near446 sk_nil))))))))))) 4 57967 2161156800 17 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 97442527, 3723673166400, 43), (3, 2492581, 95090899200, 45), (3, 107180983, 4091069822400, 45), (3, 128049103, 4877730897600, 49), (3, 3420053, 129669408000, 61), (3, 201783127, 7652656228800, 61), (3, 3883789, 146958662400, 69)] (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 sk_nil))))))) 4 57967 2161156800 39 NB (by decide +kernel) rfl (by decide)))

private theorem near455 : Good 2 76128003133 2996286835520000 411 NB :=
  (chkN_sound [] sk_nil 2 76128003133 2996286835520000 411 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 78361587577 3083983035584000 423 NB :=
  (chkN_sound [] sk_nil 2 78361587577 3083983035584000 423 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 96974791277 3814784702784000 523 NB :=
  (chkN_sound [] sk_nil 2 96974791277 3814784702784000 523 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 97347055351 3829400736128000 525 NB :=
  (chkN_sound [] sk_nil 2 97347055351 3829400736128000 525 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 98091583499 3858632802816000 529 NB :=
  (chkN_sound [] sk_nil 2 98091583499 3858632802816000 529 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 98463847573 3873248836160000 531 NB :=
  (chkN_sound [] sk_nil 2 98463847573 3873248836160000 531 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 100697432017 3960945036224000 543 NB :=
  (chkN_sound [] sk_nil 2 100697432017 3960945036224000 543 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 101814224239 4004793136256000 549 NB :=
  (chkN_sound [] sk_nil 2 101814224239 4004793136256000 549 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 102558752387 4034025202944000 553 NB :=
  (chkN_sound [] sk_nil 2 102558752387 4034025202944000 553 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 103675544609 4077873302976000 559 NB :=
  (chkN_sound [] sk_nil 2 103675544609 4077873302976000 559 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 104792336831 4121721403008000 565 NB :=
  (chkN_sound [] sk_nil 2 104792336831 4121721403008000 565 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 107398185349 4224033636416000 579 NB :=
  (chkN_sound [] sk_nil 2 107398185349 4224033636416000 579 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near467 : Good 3 186132037 7308016672000 21 NB :=
  (good_split (chkN_sound [(2, 76128003133, 2996286835520000, 411), (2, 78361587577, 3083983035584000, 423)] (sk_cons near455 (sk_cons near456 sk_nil)) 3 186132037 7308016672000 21 425 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 186132037 7308016672000 425 461 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 96974791277, 3814784702784000, 523), (2, 97347055351, 3829400736128000, 525), (2, 98091583499, 3858632802816000, 529), (2, 98463847573, 3873248836160000, 531), (2, 100697432017, 3960945036224000, 543), (2, 101814224239, 4004793136256000, 549), (2, 102558752387, 4034025202944000, 553), (2, 103675544609, 4077873302976000, 559), (2, 104792336831, 4121721403008000, 565), (2, 107398185349, 4224033636416000, 579)] (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 sk_nil)))))))))) 3 186132037 7308016672000 461 579 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 186132037 7308016672000 579 NB (by decide +kernel) rfl (by decide)))))

private theorem near468 : Good 2 22757090629 894501240652800 103 NB :=
  (chkN_sound [] sk_nil 2 22757090629 894501240652800 103 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 24559632461 964658200704000 111 NB :=
  (chkN_sound [] sk_nil 2 24559632461 964658200704000 111 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 25460903377 999736680729600 115 NB :=
  (chkN_sound [] sk_nil 2 25460903377 999736680729600 115 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 29516622499 1157589840844800 133 NB :=
  (chkN_sound [] sk_nil 2 29516622499 1157589840844800 133 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 34022977079 1332982240972800 153 NB :=
  (chkN_sound [] sk_nil 2 34022977079 1332982240972800 153 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 35374883453 1385599961011200 159 NB :=
  (chkN_sound [] sk_nil 2 35374883453 1385599961011200 159 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 36726789827 1438217681049600 165 NB :=
  (chkN_sound [] sk_nil 2 36726789827 1438217681049600 165 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 38979967117 1525913881113600 175 NB :=
  (chkN_sound [] sk_nil 2 38979967117 1525913881113600 175 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 43035686239 1683767041228800 193 NB :=
  (chkN_sound [] sk_nil 2 43035686239 1683767041228800 193 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 43486321697 1701306281241600 195 NB :=
  (chkN_sound [] sk_nil 2 43486321697 1701306281241600 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near478 : Good 3 225317729 8769620006400 25 NB :=
  (good_split (chkN_sound [(2, 22757090629, 894501240652800, 103), (2, 24559632461, 964658200704000, 111), (2, 25460903377, 999736680729600, 115), (2, 29516622499, 1157589840844800, 133), (2, 34022977079, 1332982240972800, 153), (2, 35374883453, 1385599961011200, 159), (2, 36726789827, 1438217681049600, 165), (2, 38979967117, 1525913881113600, 175), (2, 43035686239, 1683767041228800, 193), (2, 43486321697, 1701306281241600, 195)] (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 sk_nil)))))))))) 3 225317729 8769620006400 25 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 225317729 8769620006400 195 NB (by decide +kernel) rfl (by decide)))

private theorem near479 : Good 2 20739027491 811189850592000 75 NB :=
  (chkN_sound [] sk_nil 2 20739027491 811189850592000 75 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 1513949006843 59227821118224000 75 NB :=
  (chkN_sound [] sk_nil 2 1513949006843 59227821118224000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near481 : Good 3 284096267 10962025008000 31 NB :=
  (good_split (chkN_sound [(2, 20739027491, 811189850592000, 75), (2, 1513949006843, 59227821118224000, 75)] (sk_cons near479 (sk_cons near480 sk_nil)) 3 284096267 10962025008000 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 284096267 10962025008000 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near482 : Good 2 14273388311 561255680409600 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 14273388311 561255680409600 49 1277 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14273388311 561255680409600 1277 NB (by decide +kernel) rfl (by decide)))

private theorem near483 : Good 2 21561927023 841883520614400 73 NB :=
  (chkN_sound [] sk_nil 2 21561927023 841883520614400 73 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 22169305249 865269173964800 75 NB :=
  (chkN_sound [] sk_nil 2 22169305249 865269173964800 75 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 1618359283177 63176342526105600 75 NB :=
  (chkN_sound [] sk_nil 2 1618359283177 63176342526105600 75 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 23991439927 935426134016000 81 NB :=
  (chkN_sound [] sk_nil 2 23991439927 935426134016000 81 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 2092114299457 81534080406169600 85 NB :=
  (chkN_sound [] sk_nil 2 2092114299457 81534080406169600 85 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 27028331057 1052354400768000 91 NB :=
  (chkN_sound [] sk_nil 2 27028331057 1052354400768000 91 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 2405521464073 93671234495027200 91 NB :=
  (chkN_sound [] sk_nil 2 2405521464073 93671234495027200 91 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 2857410864217 111163703201126400 99 NB :=
  (chkN_sound [] sk_nil 2 2857410864217 111163703201126400 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near491 : Good 3 303689113 11692826675200 33 NB :=
  (good_split (chkN_sound [(2, 14273388311, 561255680409600, 49), (2, 21561927023, 841883520614400, 73), (2, 22169305249, 865269173964800, 75), (2, 1618359283177, 63176342526105600, 75), (2, 23991439927, 935426134016000, 81), (2, 2092114299457, 81534080406169600, 85), (2, 27028331057, 1052354400768000, 91), (2, 2405521464073, 93671234495027200, 91), (2, 2857410864217, 111163703201126400, 99)] (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 sk_nil))))))))) 3 303689113 11692826675200 33 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 303689113 11692826675200 101 NB (by decide +kernel) rfl (by decide)))

private theorem near492 : Good 2 743734637737 29027442221184000 81 NB :=
  (chkN_sound [] sk_nil 2 743734637737 29027442221184000 81 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 1026165512827 39912733054128000 111 NB :=
  (chkN_sound [] sk_nil 2 1026165512827 39912733054128000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near494 : Good 3 9414362503 362843027764800 33 NB :=
  (good_split (chkN_sound [(2, 743734637737, 29027442221184000, 81), (2, 1026165512827, 39912733054128000, 111)] (sk_cons near492 (sk_cons near493 sk_nil)) 3 9414362503 362843027764800 33 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9414362503 362843027764800 127 NB (by decide +kernel) rfl (by decide)))

private theorem near495 : Good 2 17035979597 666491120486400 49 NB :=
  (chkN_sound [] sk_nil 2 17035979597 666491120486400 49 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 1261749893131 49167605367548800 61 NB :=
  (chkN_sound [] sk_nil 2 1261749893131 49167605367548800 61 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 24285332617 944195754022400 69 NB :=
  (chkN_sound [] sk_nil 2 24285332617 944195754022400 69 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 25735203221 999736680729600 73 NB :=
  (chkN_sound [] sk_nil 2 25735203221 999736680729600 73 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 1827199428691 70995189563478400 73 NB :=
  (chkN_sound [] sk_nil 2 1827199428691 70995189563478400 73 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 1931590112179 75021906749750400 75 NB :=
  (chkN_sound [] sk_nil 2 1931590112179 75021906749750400 75 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 28634944429 1110818534144000 81 NB :=
  (chkN_sound [] sk_nil 2 28634944429 1110818534144000 81 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 2497039647739 96821720482326400 85 NB :=
  (chkN_sound [] sk_nil 2 2497039647739 96821720482326400 85 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 2871106263571 111234590962844800 91 NB :=
  (chkN_sound [] sk_nil 2 2871106263571 111234590962844800 91 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 3410458128259 132006897551337600 99 NB :=
  (chkN_sound [] sk_nil 2 3410458128259 132006897551337600 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near505 : Good 3 362467651 13885231676800 39 NB :=
  (good_split (chkN_sound [(2, 17035979597, 666491120486400, 49), (2, 1261749893131, 49167605367548800, 61), (2, 24285332617, 944195754022400, 69), (2, 25735203221, 999736680729600, 73), (2, 1827199428691, 70995189563478400, 73), (2, 1931590112179, 75021906749750400, 75), (2, 28634944429, 1110818534144000, 81), (2, 2497039647739, 96821720482326400, 85), (2, 2871106263571, 111234590962844800, 91), (2, 3410458128259, 132006897551337600, 99)] (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 (sk_cons near503 (sk_cons near504 sk_nil)))))))))) 3 362467651 13885231676800 39 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 362467651 13885231676800 99 NB (by decide +kernel) rfl (by decide)))

private theorem near506 : Good 3 16467787063 629585636292800 43 NB :=
  (chkN_sound [] sk_nil 3 16467787063 629585636292800 43 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 30750971797 1189745114201600 75 NB :=
  (chkN_sound [] sk_nil 2 30750971797 1189745114201600 75 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 2244820941181 86867470973395200 75 NB :=
  (chkN_sound [] sk_nil 2 2244820941181 86867470973395200 75 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 33278448931 1286210934272000 81 NB :=
  (chkN_sound [] sk_nil 2 33278448931 1286210934272000 81 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 2 37490910821 1446987301056000 91 NB :=
  (chkN_sound [] sk_nil 2 37490910821 1446987301056000 91 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 2 3336691063069 128797947430662400 91 NB :=
  (chkN_sound [] sk_nil 2 3336691063069 128797947430662400 91 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 3 421246189 16077636678400 45 NB :=
  (chkN_sound [(2, 30750971797, 1189745114201600, 75), (2, 2244820941181, 86867470973395200, 75), (2, 33278448931, 1286210934272000, 81), (2, 37490910821, 1446987301056000, 91), (2, 3336691063069, 128797947430662400, 91)] (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 sk_nil))))) 3 421246189 16077636678400 45 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 3 460431881 17539240012800 49 NB :=
  (chkN_sound [] sk_nil 3 460431881 17539240012800 49 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 3 577988957 21924050016000 61 NB :=
  (chkN_sound [] sk_nil 3 577988957 21924050016000 61 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 3 34101348463 1293884351777600 61 NB :=
  (chkN_sound [] sk_nil 3 34101348463 1293884351777600 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 4 9796423 365400833600 17 NB :=
  (good_split (chkN_sound [(3, 186132037, 7308016672000, 21), (3, 225317729, 8769620006400, 25), (3, 284096267, 10962025008000, 31), (3, 303689113, 11692826675200, 33), (3, 9414362503, 362843027764800, 33), (3, 362467651, 13885231676800, 39), (3, 16467787063, 629585636292800, 43), (3, 421246189, 16077636678400, 45), (3, 460431881, 17539240012800, 49), (3, 577988957, 21924050016000, 61), (3, 34101348463, 1293884351777600, 61)] (sk_cons near467 (sk_cons near478 (sk_cons near481 (sk_cons near491 (sk_cons near494 (sk_cons near505 (sk_cons near506 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 sk_nil))))))))))) 4 9796423 365400833600 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9796423 365400833600 61 NB (by decide +kernel) rfl (by decide)))

private theorem near517 : Good 3 71190605941 2717127873363200 45 NB :=
  (chkN_sound [] sk_nil 3 71190605941 2717127873363200 45 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 3 97680133733 3705174372768000 61 NB :=
  (chkN_sound [] sk_nil 3 97680133733 3705174372768000 61 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 3 110924897629 4199197622470400 69 NB :=
  (chkN_sound [] sk_nil 3 110924897629 4199197622470400 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near520 : Good 4 1655595487 61752906212800 17 NB :=
  (good_split (chkN_sound [(3, 71190605941, 2717127873363200, 45), (3, 97680133733, 3705174372768000, 61), (3, 110924897629, 4199197622470400, 69)] (sk_cons near517 (sk_cons near518 (sk_cons near519 sk_nil))) 4 1655595487 61752906212800 17 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1655595487 61752906212800 69 NB (by decide +kernel) rfl (by decide)))

private theorem near521 : Good 4 279795637303 10436241315297600 17 NB :=
  (chkN_sound [] sk_nil 4 279795637303 10436241315297600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near522 : Good 2 2829427237 111382563621120 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 2829427237 111382563621120 369 2089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2829427237 111382563621120 2089 3809 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2829427237 111382563621120 3809 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near523 : Good 2 2875684903 113198583680160 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 2875684903 113198583680160 375 2095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2875684903 113198583680160 2095 3815 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2875684903 113198583680160 3815 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near524 : Good 2 2952781013 116225283778560 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 2952781013 116225283778560 385 2105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2952781013 116225283778560 2105 3825 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2952781013 116225283778560 3825 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near525 : Good 2 3060715567 120462663916320 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 3060715567 120462663916320 399 2119 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3060715567 120462663916320 2119 3839 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3060715567 120462663916320 3839 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near526 : Good 2 3091554011 121673343955680 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 3091554011 121673343955680 403 2123 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3091554011 121673343955680 2123 3843 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3091554011 121673343955680 3843 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near527 : Good 2 3153230899 124094704034400 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 3153230899 124094704034400 411 2131 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3153230899 124094704034400 2131 3659 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3153230899 124094704034400 3659 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near528 : Good 2 3245746231 127726744152480 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 3245746231 127726744152480 423 2143 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3245746231 127726744152480 2143 3275 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3245746231 127726744152480 3275 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near529 : Good 2 3369100007 132569464309920 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 3369100007 132569464309920 439 2159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3369100007 132569464309920 2159 3189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3369100007 132569464309920 3189 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near530 : Good 2 3384519229 133174804329600 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 3384519229 133174804329600 441 2161 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3384519229 133174804329600 2161 2923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3384519229 133174804329600 2923 3651 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3384519229 133174804329600 3651 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near531 : Good 2 3415357673 134385484368960 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 3415357673 134385484368960 445 2145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3415357673 134385484368960 2145 3121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3415357673 134385484368960 3121 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near532 : Good 2 3523292227 138622864506720 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 3523292227 138622864506720 459 1999 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3523292227 138622864506720 1999 2723 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3523292227 138622864506720 2723 3459 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3523292227 138622864506720 3459 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near533 : Good 2 3569549893 140438884565760 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 3569549893 140438884565760 465 1935 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3569549893 140438884565760 1935 2709 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3569549893 140438884565760 2709 3457 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3569549893 140438884565760 3457 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near534 : Good 2 3692903669 145281604723200 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 3692903669 145281604723200 481 1913 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3692903669 145281604723200 1913 2877 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3692903669 145281604723200 2877 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near535 : Good 2 3754580557 147702964801920 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 3754580557 147702964801920 489 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3754580557 147702964801920 1765 2501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3754580557 147702964801920 2501 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near536 : Good 2 3785419001 148913644841280 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 3785419001 148913644841280 493 1853 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3785419001 148913644841280 1853 2841 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3785419001 148913644841280 2841 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near537 : Good 2 3847095889 151335004920000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 3847095889 151335004920000 501 1719 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3847095889 151335004920000 1719 2455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3847095889 151335004920000 2455 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near538 : Good 2 3924191999 154361705018400 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 3924191999 154361705018400 511 1823 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3924191999 154361705018400 1823 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near539 : Good 2 4032126553 158599085156160 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 4032126553 158599085156160 525 1645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4032126553 158599085156160 1645 2383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4032126553 158599085156160 2383 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near540 : Good 2 4062964997 159809765195520 529 NB :=
  (good_split (chkN_sound [] sk_nil 2 4062964997 159809765195520 529 1785 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4062964997 159809765195520 1785 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near541 : Good 2 4078384219 160415105215200 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 4078384219 160415105215200 531 1651 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4078384219 160415105215200 1651 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near542 : Good 2 4170899551 164047145333280 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 4170899551 164047145333280 543 1603 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4170899551 164047145333280 1603 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near543 : Good 2 4217157217 165863165392320 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 4217157217 165863165392320 549 1593 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4217157217 165863165392320 1593 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near544 : Good 2 4247995661 167073845431680 553 NB :=
  (good_split (chkN_sound [] sk_nil 2 4247995661 167073845431680 553 1757 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4247995661 167073845431680 1757 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near545 : Good 2 4340510993 170705885549760 565 NB :=
  (good_split (chkN_sound [] sk_nil 2 4340510993 170705885549760 565 1721 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4340510993 170705885549760 1721 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near546 : Good 2 4448445547 174943265687520 579 NB :=
  (good_split (chkN_sound [] sk_nil 2 4448445547 174943265687520 579 1567 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4448445547 174943265687520 1567 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near547 : Good 2 4540960879 178575305805600 591 NB :=
  (good_split (chkN_sound [] sk_nil 2 4540960879 178575305805600 591 1545 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4540960879 178575305805600 1545 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near548 : Good 2 4618056989 181602005904000 601 NB :=
  (good_split (chkN_sound [] sk_nil 2 4618056989 181602005904000 601 1697 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4618056989 181602005904000 1697 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near549 : Good 2 4725991543 185839386041760 615 NB :=
  (good_split (chkN_sound [] sk_nil 2 4725991543 185839386041760 615 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4725991543 185839386041760 1515 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near550 : Good 2 4756829987 187050066081120 619 NB :=
  (good_split (chkN_sound [] sk_nil 2 4756829987 187050066081120 619 1683 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4756829987 187050066081120 1683 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near551 : Good 2 4772249209 187655406100800 621 NB :=
  (good_split (chkN_sound [] sk_nil 2 4772249209 187655406100800 621 1519 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4772249209 187655406100800 1519 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near552 : Good 2 4864764541 191287446218880 633 NB :=
  (good_split (chkN_sound [] sk_nil 2 4864764541 191287446218880 633 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4864764541 191287446218880 1501 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near553 : Good 2 4941860651 194314146317280 643 NB :=
  (good_split (chkN_sound [] sk_nil 2 4941860651 194314146317280 643 1679 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4941860651 194314146317280 1679 NB (by decide +kernel) rfl (by decide)))

private theorem near554 : Good 2 5034375983 197946186435360 655 NB :=
  (chkN_sound [] sk_nil 2 5034375983 197946186435360 655 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 5080633649 199762206494400 661 NB :=
  (chkN_sound [] sk_nil 2 5080633649 199762206494400 661 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near556 : Good 2 5096052871 200367546514080 663 NB :=
  (good_split (chkN_sound [] sk_nil 2 5096052871 200367546514080 663 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5096052871 200367546514080 1491 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near557 : Good 2 5142310537 202183566573120 669 NB :=
  (good_split (chkN_sound [] sk_nil 2 5142310537 202183566573120 669 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5142310537 202183566573120 1501 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near558 : Good 2 5188568203 203999586632160 675 NB :=
  (good_split (chkN_sound [] sk_nil 2 5188568203 203999586632160 675 1483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5188568203 203999586632160 1483 NB (by decide +kernel) rfl (by decide)))

private theorem near559 : Good 2 5219406647 205210266671520 679 NB :=
  (chkN_sound [] sk_nil 2 5219406647 205210266671520 679 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near560 : Good 2 5327341201 209447646809280 693 NB :=
  (good_split (chkN_sound [] sk_nil 2 5327341201 209447646809280 693 1489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5327341201 209447646809280 1489 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near561 : Good 2 5373598867 211263666868320 699 NB :=
  (good_split (chkN_sound [] sk_nil 2 5373598867 211263666868320 699 1507 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5373598867 211263666868320 1507 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near562 : Good 2 5419856533 213079686927360 705 NB :=
  (good_split (chkN_sound [] sk_nil 2 5419856533 213079686927360 705 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5419856533 213079686927360 1491 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near563 : Good 2 5466114199 214895706986400 711 NB :=
  (good_split (chkN_sound [] sk_nil 2 5466114199 214895706986400 711 1489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5466114199 214895706986400 1489 NB (by decide +kernel) rfl (by decide)))

private theorem near564 : Good 2 5635725641 221554447202880 733 NB :=
  (chkN_sound [] sk_nil 2 5635725641 221554447202880 733 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 2 5651144863 222159787222560 735 NB :=
  (chkN_sound [] sk_nil 2 5651144863 222159787222560 735 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 5697402529 223975807281600 741 NB :=
  (chkN_sound [] sk_nil 2 5697402529 223975807281600 741 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 5728240973 225186487320960 745 NB :=
  (chkN_sound [] sk_nil 2 5728240973 225186487320960 745 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 5789917861 227607847399680 753 NB :=
  (chkN_sound [] sk_nil 2 5789917861 227607847399680 753 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 5836175527 229423867458720 759 NB :=
  (chkN_sound [] sk_nil 2 5836175527 229423867458720 759 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 5867013971 230634547498080 763 NB :=
  (chkN_sound [] sk_nil 2 5867013971 230634547498080 763 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 6067463857 238503967753920 789 NB :=
  (chkN_sound [] sk_nil 2 6067463857 238503967753920 789 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 6159979189 242136007872000 801 NB :=
  (chkN_sound [] sk_nil 2 6159979189 242136007872000 801 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 6298752187 247584068049120 819 NB :=
  (chkN_sound [] sk_nil 2 6298752187 247584068049120 819 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 6329590631 248794748088480 823 NB :=
  (chkN_sound [] sk_nil 2 6329590631 248794748088480 823 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 6345009853 249400088108160 825 NB :=
  (chkN_sound [] sk_nil 2 6345009853 249400088108160 825 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 2 6391267519 251216108167200 831 NB :=
  (chkN_sound [] sk_nil 2 6391267519 251216108167200 831 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 6483782851 254848148285280 843 NB :=
  (chkN_sound [] sk_nil 2 6483782851 254848148285280 843 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 6622555849 260296208462400 861 NB :=
  (chkN_sound [] sk_nil 2 6622555849 260296208462400 861 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 6761328847 265744268639520 879 NB :=
  (chkN_sound [] sk_nil 2 6761328847 265744268639520 879 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 6884682623 270586988796960 895 NB :=
  (chkN_sound [] sk_nil 2 6884682623 270586988796960 895 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 6946359511 273008348875680 903 NB :=
  (chkN_sound [] sk_nil 2 6946359511 273008348875680 903 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 7162228619 281483109151200 931 NB :=
  (chkN_sound [] sk_nil 2 7162228619 281483109151200 931 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 7254743951 285115149269280 943 NB :=
  (chkN_sound [] sk_nil 2 7254743951 285115149269280 943 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 7270163173 285720489288960 945 NB :=
  (chkN_sound [] sk_nil 2 7270163173 285720489288960 945 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 7301001617 286931169328320 949 NB :=
  (chkN_sound [] sk_nil 2 7301001617 286931169328320 949 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 7455193837 292984569525120 969 NB :=
  (chkN_sound [] sk_nil 2 7455193837 292984569525120 969 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 7532289947 296011269623520 979 NB :=
  (chkN_sound [] sk_nil 2 7532289947 296011269623520 979 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 7578547613 297827289682560 985 NB :=
  (chkN_sound [] sk_nil 2 7578547613 297827289682560 985 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 7640224501 300248649761280 993 NB :=
  (chkN_sound [] sk_nil 2 7640224501 300248649761280 993 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 7686482167 302064669820320 999 NB :=
  (chkN_sound [] sk_nil 2 7686482167 302064669820320 999 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 7732739833 303880689879360 1005 NB :=
  (chkN_sound [] sk_nil 2 7732739833 303880689879360 1005 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near592 : Good 3 7709611 302670009840 21 NB :=
  (good_split (chkN_sound [(2, 2829427237, 111382563621120, 369), (2, 2875684903, 113198583680160, 375), (2, 2952781013, 116225283778560, 385), (2, 3060715567, 120462663916320, 399), (2, 3091554011, 121673343955680, 403), (2, 3153230899, 124094704034400, 411), (2, 3245746231, 127726744152480, 423), (2, 3369100007, 132569464309920, 439), (2, 3384519229, 133174804329600, 441), (2, 3415357673, 134385484368960, 445)] (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 sk_nil)))))))))) 3 7709611 302670009840 21 445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3523292227, 138622864506720, 459), (2, 3569549893, 140438884565760, 465), (2, 3692903669, 145281604723200, 481), (2, 3754580557, 147702964801920, 489), (2, 3785419001, 148913644841280, 493), (2, 3847095889, 151335004920000, 501), (2, 3924191999, 154361705018400, 511), (2, 4032126553, 158599085156160, 525), (2, 4062964997, 159809765195520, 529), (2, 4078384219, 160415105215200, 531)] (sk_cons near532 (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 (sk_cons near541 sk_nil)))))))))) 3 7709611 302670009840 445 531 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4170899551, 164047145333280, 543), (2, 4217157217, 165863165392320, 549), (2, 4247995661, 167073845431680, 553), (2, 4340510993, 170705885549760, 565), (2, 4448445547, 174943265687520, 579), (2, 4540960879, 178575305805600, 591), (2, 4618056989, 181602005904000, 601), (2, 4725991543, 185839386041760, 615), (2, 4756829987, 187050066081120, 619), (2, 4772249209, 187655406100800, 621)] (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 sk_nil)))))))))) 3 7709611 302670009840 531 621 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4864764541, 191287446218880, 633), (2, 4941860651, 194314146317280, 643), (2, 5034375983, 197946186435360, 655), (2, 5080633649, 199762206494400, 661), (2, 5096052871, 200367546514080, 663), (2, 5142310537, 202183566573120, 669), (2, 5188568203, 203999586632160, 675), (2, 5219406647, 205210266671520, 679), (2, 5327341201, 209447646809280, 693), (2, 5373598867, 211263666868320, 699)] (sk_cons near552 (sk_cons near553 (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 sk_nil)))))))))) 3 7709611 302670009840 621 699 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5419856533, 213079686927360, 705), (2, 5466114199, 214895706986400, 711), (2, 5635725641, 221554447202880, 733), (2, 5651144863, 222159787222560, 735), (2, 5697402529, 223975807281600, 741), (2, 5728240973, 225186487320960, 745), (2, 5789917861, 227607847399680, 753), (2, 5836175527, 229423867458720, 759), (2, 5867013971, 230634547498080, 763), (2, 6067463857, 238503967753920, 789)] (sk_cons near562 (sk_cons near563 (sk_cons near564 (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 sk_nil)))))))))) 3 7709611 302670009840 699 789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6159979189, 242136007872000, 801), (2, 6298752187, 247584068049120, 819), (2, 6329590631, 248794748088480, 823), (2, 6345009853, 249400088108160, 825), (2, 6391267519, 251216108167200, 831), (2, 6483782851, 254848148285280, 843), (2, 6622555849, 260296208462400, 861), (2, 6761328847, 265744268639520, 879), (2, 6884682623, 270586988796960, 895), (2, 6946359511, 273008348875680, 903)] (sk_cons near572 (sk_cons near573 (sk_cons near574 (sk_cons near575 (sk_cons near576 (sk_cons near577 (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 sk_nil)))))))))) 3 7709611 302670009840 789 903 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 7162228619, 281483109151200, 931), (2, 7254743951, 285115149269280, 943), (2, 7270163173, 285720489288960, 945), (2, 7301001617, 286931169328320, 949), (2, 7455193837, 292984569525120, 969), (2, 7532289947, 296011269623520, 979), (2, 7578547613, 297827289682560, 985), (2, 7640224501, 300248649761280, 993), (2, 7686482167, 302064669820320, 999), (2, 7732739833, 303880689879360, 1005)] (sk_cons near582 (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 sk_nil)))))))))) 3 7709611 302670009840 903 1005 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7709611 302670009840 1005 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near593 : Good 2 1017262883 39952441298880 111 NB :=
  (chkN_sound [] sk_nil 2 1017262883 39952441298880 111 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 1185251249 46490113511424 129 NB :=
  (chkN_sound [] sk_nil 2 1185251249 46490113511424 129 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 160158241607 6280886976195744 133 NB :=
  (chkN_sound [] sk_nil 2 160158241607 6280886976195744 133 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 1409235737 55207009794816 153 NB :=
  (chkN_sound [] sk_nil 2 1409235737 55207009794816 153 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 1465231859 57386233865664 159 NB :=
  (chkN_sound [] sk_nil 2 1465231859 57386233865664 159 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 1521227981 59565457936512 165 NB :=
  (chkN_sound [] sk_nil 2 1521227981 59565457936512 165 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 260279307743 10190414959297056 169 NB :=
  (chkN_sound [] sk_nil 2 260279307743 10190414959297056 169 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 2 279317989223 10933530367456224 175 NB :=
  (chkN_sound [] sk_nil 2 279317989223 10933530367456224 175 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 2 1801208591 70461578290752 195 NB :=
  (chkN_sound [] sk_nil 2 1801208591 70461578290752 195 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 2 362192249783 14167498888594656 199 NB :=
  (chkN_sound [] sk_nil 2 362192249783 14167498888594656 199 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near603 : Good 3 9332687 363204011808 25 NB :=
  (good_split (chkN_sound [(2, 1017262883, 39952441298880, 111), (2, 1185251249, 46490113511424, 129), (2, 160158241607, 6280886976195744, 133), (2, 1409235737, 55207009794816, 153), (2, 1465231859, 57386233865664, 159), (2, 1521227981, 59565457936512, 165), (2, 260279307743, 10190414959297056, 169), (2, 279317989223, 10933530367456224, 175), (2, 1801208591, 70461578290752, 195), (2, 362192249783, 14167498888594656, 199)] (sk_cons near593 (sk_cons near594 (sk_cons near595 (sk_cons near596 (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 (sk_cons near601 (sk_cons near602 sk_nil)))))))))) 3 9332687 363204011808 25 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9332687 363204011808 199 NB (by decide +kernel) rfl (by decide)))

private theorem near604 : Good 3 4936991423 192498126258240 25 NB :=
  (chkN_sound [] sk_nil 3 4936991423 192498126258240 25 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 59318964341 2321327640467880 73 NB :=
  (chkN_sound [] sk_nil 2 59318964341 2321327640467880 73 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 859012973 33596371092240 75 NB :=
  (chkN_sound [] sk_nil 2 859012973 33596371092240 75 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 929616779 36320401180800 81 NB :=
  (chkN_sound [] sk_nil 2 929616779 36320401180800 81 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 81064936589 3165776967921480 85 NB :=
  (chkN_sound [] sk_nil 2 81064936589 3165776967921480 85 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 2 93208791221 3637034173242360 91 NB :=
  (chkN_sound [] sk_nil 2 93208791221 3637034173242360 91 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 120038237501 4677613667072280 103 NB :=
  (chkN_sound [] sk_nil 2 120038237501 4677613667072280 103 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 1282635809 49940551623600 111 NB :=
  (chkN_sound [] sk_nil 2 1282635809 49940551623600 111 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 201938652461 7851108720244680 133 NB :=
  (chkN_sound [] sk_nil 2 201938652461 7851108720244680 133 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 3 11767301 454005014760 31 NB :=
  (chkN_sound [(2, 59318964341, 2321327640467880, 73), (2, 859012973, 33596371092240, 75), (2, 929616779, 36320401180800, 81), (2, 81064936589, 3165776967921480, 85), (2, 93208791221, 3637034173242360, 91), (2, 120038237501, 4677613667072280, 103), (2, 1282635809, 49940551623600, 111), (2, 201938652461, 7851108720244680, 133)] (sk_cons near605 (sk_cons near606 (sk_cons near607 (sk_cons near608 (sk_cons near609 (sk_cons near610 (sk_cons near611 (sk_cons near612 sk_nil)))))))) 3 11767301 454005014760 31 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 3 9896300141 382272222427920 31 NB :=
  (chkN_sound [] sk_nil 3 9896300141 382272222427920 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near615 : Good 2 591205433 23245056755712 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 591205433 23245056755712 49 1349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 591205433 23245056755712 1349 NB (by decide +kernel) rfl (by decide)))

private theorem near616 : Good 2 27786655351 1093001939534208 49 NB :=
  (chkN_sound [] sk_nil 2 27786655351 1093001939534208 49 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 2 842782213 32930497070592 69 NB :=
  (chkN_sound [] sk_nil 2 842782213 32930497070592 69 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 2 918255247 35836129165056 75 NB :=
  (chkN_sound [] sk_nil 2 918255247 35836129165056 75 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 67032633031 2616521701064832 75 NB :=
  (chkN_sound [] sk_nil 2 67032633031 2616521701064832 75 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 993728281 38741761259520 81 NB :=
  (chkN_sound [] sk_nil 2 993728281 38741761259520 81 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 6201858201721 241826073781923840 81 NB :=
  (chkN_sound [] sk_nil 2 6201858201721 241826073781923840 81 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 86655621871 3376828765782912 85 NB :=
  (chkN_sound [] sk_nil 2 86655621871 3376828765782912 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near623 : Good 3 12578839 484272015744 33 NB :=
  (good_split (chkN_sound [(2, 591205433, 23245056755712, 49), (2, 27786655351, 1093001939534208, 49), (2, 842782213, 32930497070592, 69), (2, 918255247, 35836129165056, 75), (2, 67032633031, 2616521701064832, 75), (2, 993728281, 38741761259520, 81), (2, 6201858201721, 241826073781923840, 81), (2, 86655621871, 3376828765782912, 85)] (sk_cons near615 (sk_cons near616 (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 sk_nil)))))))) 3 12578839 484272015744 33 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12578839 484272015744 85 NB (by decide +kernel) rfl (by decide)))

private theorem near624 : Good 3 389944009 15027565988556 33 NB :=
  (chkN_sound [] sk_nil 3 389944009 15027565988556 33 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 2 25237614493 990850811213208 43 NB :=
  (chkN_sound [] sk_nil 2 25237614493 990850811213208 43 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 2 645578479 25303212822624 45 NB :=
  (chkN_sound [] sk_nil 2 645578479 25303212822624 45 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 2 52261829893 2036333559202536 61 NB :=
  (chkN_sound [] sk_nil 2 52261829893 2036333559202536 61 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 2 1005901351 39104965271328 69 NB :=
  (chkN_sound [] sk_nil 2 1005901351 39104965271328 69 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 2 75682816573 2940348344592648 73 NB :=
  (chkN_sound [] sk_nil 2 75682816573 2940348344592648 73 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 2 80006691037 3107119520014488 75 NB :=
  (chkN_sound [] sk_nil 2 80006691037 3107119520014488 75 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 1186062787 46005841495680 81 NB :=
  (chkN_sound [] sk_nil 2 1186062787 46005841495680 81 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 103427677717 4009984159367208 85 NB :=
  (chkN_sound [] sk_nil 2 103427677717 4009984159367208 85 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 2 141261579277 5467219188742872 99 NB :=
  (chkN_sound [] sk_nil 2 141261579277 5467219188742872 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near634 : Good 3 15013453 575073018696 39 NB :=
  (good_split (chkN_sound [(2, 25237614493, 990850811213208, 43), (2, 645578479, 25303212822624, 45), (2, 52261829893, 2036333559202536, 61), (2, 1005901351, 39104965271328, 69), (2, 75682816573, 2940348344592648, 73), (2, 80006691037, 3107119520014488, 75), (2, 1186062787, 46005841495680, 81), (2, 103427677717, 4009984159367208, 85), (2, 141261579277, 5467219188742872, 99)] (sk_cons near625 (sk_cons near626 (sk_cons near627 (sk_cons near628 (sk_cons near629 (sk_cons near630 (sk_cons near631 (sk_cons near632 (sk_cons near633 sk_nil))))))))) 3 15013453 575073018696 39 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15013453 575073018696 101 NB (by decide +kernel) rfl (by decide)))

private theorem near635 : Good 3 20553417157 787850035613520 39 NB :=
  (chkN_sound [] sk_nil 3 20553417157 787850035613520 39 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 2 45700545163 1773101451644688 69 NB :=
  (chkN_sound [] sk_nil 2 45700545163 1773101451644688 69 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 49793131297 1929551579730984 75 NB :=
  (chkN_sound [] sk_nil 2 49793131297 1929551579730984 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near638 : Good 3 682097689 26075021347716 43 NB :=
  (good_split (chkN_sound [(2, 45700545163, 1773101451644688, 69), (2, 49793131297, 1929551579730984, 75)] (sk_cons near636 (sk_cons near637 sk_nil)) 3 682097689 26075021347716 43 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 682097689 26075021347716 77 NB (by decide +kernel) rfl (by decide)))

private theorem near639 : Good 2 92980749043 3597717338964144 75 NB :=
  (chkN_sound [] sk_nil 2 92980749043 3597717338964144 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near640 : Good 3 17448067 665874021648 45 NB :=
  (good_split (chkN_sound [(2, 92980749043, 3597717338964144, 75)] (sk_cons near639 sk_nil) 3 17448067 665874021648 45 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17448067 665874021648 77 NB (by decide +kernel) rfl (by decide)))

private theorem near641 : Good 3 19071143 726408023616 49 NB :=
  (chkN_sound [] sk_nil 3 19071143 726408023616 49 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 3 896343721 34156310610444 49 NB :=
  (chkN_sound [] sk_nil 3 896343721 34156310610444 49 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 3 1412481889 53587725242172 61 NB :=
  (chkN_sound [] sk_nil 3 1412481889 53587725242172 61 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 3 83336431451 3161690922788640 61 NB :=
  (chkN_sound [] sk_nil 3 83336431451 3161690922788640 61 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 3 27186523 1029078033456 69 NB :=
  (chkN_sound [] sk_nil 3 27186523 1029078033456 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near646 : Good 4 405769 15133500492 17 NB :=
  (good_split (chkN_sound [(3, 7709611, 302670009840, 21), (3, 9332687, 363204011808, 25), (3, 4936991423, 192498126258240, 25), (3, 11767301, 454005014760, 31), (3, 9896300141, 382272222427920, 31), (3, 12578839, 484272015744, 33), (3, 389944009, 15027565988556, 33), (3, 15013453, 575073018696, 39), (3, 20553417157, 787850035613520, 39), (3, 682097689, 26075021347716, 43)] (sk_cons near592 (sk_cons near603 (sk_cons near604 (sk_cons near613 (sk_cons near614 (sk_cons near623 (sk_cons near624 (sk_cons near634 (sk_cons near635 (sk_cons near638 sk_nil)))))))))) 4 405769 15133500492 17 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 17448067, 665874021648, 45), (3, 19071143, 726408023616, 49), (3, 896343721, 34156310610444, 49), (3, 1412481889, 53587725242172, 61), (3, 83336431451, 3161690922788640, 61), (3, 27186523, 1029078033456, 69)] (sk_cons near640 (sk_cons near641 (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 sk_nil)))))) 4 405769 15133500492 43 NB (by decide +kernel) rfl (by decide)))

private theorem near647 : Good 2 200307461081 7860385804136448 129 NB :=
  (chkN_sound [] sk_nil 2 200307461081 7860385804136448 129 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 2 206616357493 8106022860515712 133 NB :=
  (chkN_sound [] sk_nil 2 206616357493 8106022860515712 133 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 235006391347 9211389614222400 151 NB :=
  (chkN_sound [] sk_nil 2 235006391347 9211389614222400 151 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 238160839553 9334208142412032 153 NB :=
  (chkN_sound [] sk_nil 2 238160839553 9334208142412032 153 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 247624184171 9702663726980928 159 NB :=
  (chkN_sound [] sk_nil 2 247624184171 9702663726980928 159 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 257087528789 10071119311549824 165 NB :=
  (chkN_sound [] sk_nil 2 257087528789 10071119311549824 165 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 2 272859769819 10685211952497984 175 NB :=
  (chkN_sound [] sk_nil 2 272859769819 10685211952497984 175 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 301249803673 11790578706204672 193 NB :=
  (chkN_sound [] sk_nil 2 301249803673 11790578706204672 193 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 304404251879 11913397234394304 195 NB :=
  (chkN_sound [] sk_nil 2 304404251879 11913397234394304 195 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 313867596497 12281852818963200 201 NB :=
  (chkN_sound [] sk_nil 2 313867596497 12281852818963200 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near657 : Good 3 1577224103 61409264094816 25 NB :=
  (good_split (chkN_sound [(2, 200307461081, 7860385804136448, 129), (2, 206616357493, 8106022860515712, 133), (2, 235006391347, 9211389614222400, 151), (2, 238160839553, 9334208142412032, 153), (2, 247624184171, 9702663726980928, 159), (2, 257087528789, 10071119311549824, 165), (2, 272859769819, 10685211952497984, 175), (2, 301249803673, 11790578706204672, 193), (2, 304404251879, 11913397234394304, 195), (2, 313867596497, 12281852818963200, 201)] (sk_cons near647 (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 sk_nil)))))))))) 3 1577224103 61409264094816 25 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1577224103 61409264094816 201 NB (by decide +kernel) rfl (by decide)))

private theorem near658 : Good 2 145173192437 5680356928770480 75 NB :=
  (chkN_sound [] sk_nil 2 145173192437 5680356928770480 75 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 2 157105235651 6140926409481600 81 NB :=
  (chkN_sound [] sk_nil 2 157105235651 6140926409481600 81 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 200856060769 7829681172089040 103 NB :=
  (chkN_sound [] sk_nil 2 200856060769 7829681172089040 103 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 216765451721 8443773813037200 111 NB :=
  (chkN_sound [] sk_nil 2 216765451721 8443773813037200 111 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 2 252561581363 9825482255170560 129 NB :=
  (chkN_sound [] sk_nil 2 252561581363 9825482255170560 129 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 2 260516276839 10132528575644640 133 NB :=
  (chkN_sound [] sk_nil 2 260516276839 10132528575644640 133 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 2 272448320053 10593098056355760 139 NB :=
  (chkN_sound [] sk_nil 2 272448320053 10593098056355760 139 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 296312406481 11514237017778000 151 NB :=
  (chkN_sound [] sk_nil 2 296312406481 11514237017778000 151 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 3 1988673869 76761580118520 31 NB :=
  (chkN_sound [(2, 145173192437, 5680356928770480, 75), (2, 157105235651, 6140926409481600, 81), (2, 200856060769, 7829681172089040, 103), (2, 216765451721, 8443773813037200, 111), (2, 252561581363, 9825482255170560, 129), (2, 260516276839, 10132528575644640, 133), (2, 272448320053, 10593098056355760, 139), (2, 296312406481, 11514237017778000, 151)] (sk_cons near658 (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 sk_nil)))))))) 3 1988673869 76761580118520 31 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 2 142430193997 5567773277929984 69 NB :=
  (chkN_sound [] sk_nil 2 142430193997 5567773277929984 69 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 2 155185136743 6059047390688512 75 NB :=
  (chkN_sound [] sk_nil 2 155185136743 6059047390688512 75 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 2 167940079489 6550321503447040 81 NB :=
  (chkN_sound [] sk_nil 2 167940079489 6550321503447040 81 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 189198317399 7369111691377920 91 NB :=
  (chkN_sound [] sk_nil 2 189198317399 7369111691377920 91 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 2 214708202891 8351659916894976 103 NB :=
  (chkN_sound [] sk_nil 2 214708202891 8351659916894976 103 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 2 231714793219 9006692067239680 111 NB :=
  (chkN_sound [] sk_nil 2 231714793219 9006692067239680 111 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 2 240218088383 9334208142412032 115 NB :=
  (chkN_sound [] sk_nil 2 240218088383 9334208142412032 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near674 : Good 3 2125823791 81879018793088 33 NB :=
  (good_split (chkN_sound [(2, 142430193997, 5567773277929984, 69), (2, 155185136743, 6059047390688512, 75), (2, 167940079489, 6550321503447040, 81), (2, 189198317399, 7369111691377920, 91), (2, 214708202891, 8351659916894976, 103), (2, 231714793219, 9006692067239680, 111), (2, 240218088383, 9334208142412032, 115)] (sk_cons near667 (sk_cons near668 (sk_cons near669 (sk_cons near670 (sk_cons near671 (sk_cons near672 (sk_cons near673 sk_nil))))))) 3 2125823791 81879018793088 33 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2125823791 81879018793088 125 NB (by decide +kernel) rfl (by decide)))

private theorem near675 : Good 2 149699139863 5833880089007520 61 NB :=
  (chkN_sound [] sk_nil 2 149699139863 5833880089007520 61 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 2 169997328319 6611730767541856 69 NB :=
  (chkN_sound [] sk_nil 2 169997328319 6611730767541856 69 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 2 200444611003 7778506785343360 81 NB :=
  (chkN_sound [] sk_nil 2 200444611003 7778506785343360 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near678 : Good 3 2537273557 97231334816792 39 NB :=
  (good_split (chkN_sound [(2, 149699139863, 5833880089007520, 61), (2, 169997328319, 6611730767541856, 69), (2, 200444611003, 7778506785343360, 81)] (sk_cons near675 (sk_cons near676 (sk_cons near677 sk_nil))) 3 2537273557 97231334816792 39 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2537273557 97231334816792 95 NB (by decide +kernel) rfl (by decide)))

private theorem near679 : Good 3 2948723323 112583650840496 45 NB :=
  (chkN_sound [] sk_nil 3 2948723323 112583650840496 45 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 4 68574961 2558719337284 17 NB :=
  (chkN_sound [(3, 1577224103, 61409264094816, 25), (3, 1988673869, 76761580118520, 31), (3, 2125823791, 81879018793088, 33), (3, 2537273557, 97231334816792, 39), (3, 2948723323, 112583650840496, 45)] (sk_cons near657 (sk_cons near666 (sk_cons near674 (sk_cons near678 (sk_cons near679 sk_nil))))) 4 68574961 2558719337284 17 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 4 11589168409 432424725755132 17 NB :=
  (chkN_sound [] sk_nil 4 11589168409 432424725755132 17 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 2 6427786729 250865698203648 75 NB :=
  (chkN_sound [] sk_nil 2 6427786729 250865698203648 75 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 2 6956097967 271206160220160 81 NB :=
  (chkN_sound [] sk_nil 2 6956097967 271206160220160 81 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 2 606589353097 23639006940189696 85 NB :=
  (chkN_sound [] sk_nil 2 606589353097 23639006940189696 85 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 2 697458886033 27157906869046272 91 NB :=
  (chkN_sound [] sk_nil 2 697458886033 27157906869046272 91 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 2 898217156473 34927963359353856 103 NB :=
  (chkN_sound [] sk_nil 2 898217156473 34927963359353856 103 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 2 9597654157 372908470302720 111 NB :=
  (chkN_sound [] sk_nil 2 9597654157 372908470302720 111 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 3 88051873 3390077002752 33 NB :=
  (chkN_sound [(2, 6427786729, 250865698203648, 75), (2, 6956097967, 271206160220160, 81), (2, 606589353097, 23639006940189696, 85), (2, 697458886033, 27157906869046272, 91), (2, 898217156473, 34927963359353856, 103), (2, 9597654157, 372908470302720, 111)] (sk_cons near682 (sk_cons near683 (sk_cons near684 (sk_cons near685 (sk_cons near686 (sk_cons near687 sk_nil)))))) 3 88051873 3390077002752 33 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 3 105094171 4025716440768 39 NB :=
  (chkN_sound [] sk_nil 3 105094171 4025716440768 39 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 4 2840383 105939906336 17 NB :=
  (chkN_sound [(3, 88051873, 3390077002752, 33), (3, 105094171, 4025716440768, 39)] (sk_cons near688 (sk_cons near689 sk_nil)) 4 2840383 105939906336 17 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 3 13920717083 537358465892160 31 NB :=
  (chkN_sound [] sk_nil 3 13920717083 537358465892160 31 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 2 1949380416347 75660071997616128 133 NB :=
  (chkN_sound [] sk_nil 2 1949380416347 75660071997616128 133 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 3 14880766537 573182363618304 33 NB :=
  (chkN_sound [(2, 1949380416347, 75660071997616128, 133)] (sk_cons near692 sk_nil) 3 14880766537 573182363618304 33 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 3 17760914899 680654056796736 39 NB :=
  (chkN_sound [] sk_nil 3 17760914899 680654056796736 39 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 4 480024727 17911948863072 17 NB :=
  (chkN_sound [(3, 13920717083, 537358465892160, 31), (3, 14880766537, 573182363618304, 33), (3, 17760914899, 680654056796736, 39)] (sk_cons near691 (sk_cons near693 (sk_cons near694 sk_nil))) 4 480024727 17911948863072 17 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 4 81124178863 3027127462551456 17 NB :=
  (chkN_sound [] sk_nil 4 81124178863 3027127462551456 17 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 2 172641319123 6792916284755040 459 NB :=
  (chkN_sound [] sk_nil 2 172641319123 6792916284755040 459 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 2 174907944757 6881906454424320 465 NB :=
  (chkN_sound [] sk_nil 2 174907944757 6881906454424320 465 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 2 180952279781 7119213573542400 481 NB :=
  (chkN_sound [] sk_nil 2 180952279781 7119213573542400 481 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near700 : Good 3 377770939 14831694944880 21 NB :=
  (good_split (chkN_sound [(2, 172641319123, 6792916284755040, 459), (2, 174907944757, 6881906454424320, 465), (2, 180952279781, 7119213573542400, 481)] (sk_cons near697 (sk_cons near698 (sk_cons near699 sk_nil))) 3 377770939 14831694944880 21 489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 377770939 14831694944880 489 NB (by decide +kernel) rfl (by decide)))

private theorem near701 : Good 2 49845881267 1957783732724160 111 NB :=
  (chkN_sound [] sk_nil 2 49845881267 1957783732724160 111 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 2 74540171069 2918877565152384 165 NB :=
  (chkN_sound [] sk_nil 2 74540171069 2918877565152384 165 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 2 88259220959 3452818583168064 195 NB :=
  (chkN_sound [] sk_nil 2 88259220959 3452818583168064 195 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 2 91003030937 3559606786771200 201 NB :=
  (chkN_sound [] sk_nil 2 91003030937 3559606786771200 201 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 2 96490650893 3773183193977472 213 NB :=
  (chkN_sound [] sk_nil 2 96490650893 3773183193977472 213 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 2 110209700783 4307124211993152 243 NB :=
  (chkN_sound [] sk_nil 2 110209700783 4307124211993152 243 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 3 457301663 17798033933856 25 NB :=
  (chkN_sound [(2, 49845881267, 1957783732724160, 111), (2, 74540171069, 2918877565152384, 165), (2, 88259220959, 3452818583168064, 195), (2, 91003030937, 3559606786771200, 201), (2, 96490650893, 3773183193977472, 213), (2, 110209700783, 4307124211993152, 243)] (sk_cons near701 (sk_cons near702 (sk_cons near703 (sk_cons near704 (sk_cons near705 (sk_cons near706 sk_nil)))))) 3 457301663 17798033933856 25 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 2 28969066217 1139074171766784 49 NB :=
  (chkN_sound [] sk_nil 2 28969066217 1139074171766784 49 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 2 48692685769 1898456952944640 81 NB :=
  (chkN_sound [] sk_nil 2 48692685769 1898456952944640 81 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 2 62252674211 2420532615004416 103 NB :=
  (chkN_sound [] sk_nil 2 62252674211 2420532615004416 103 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 2 67183579099 2610378310298880 111 NB :=
  (chkN_sound [] sk_nil 2 67183579099 2610378310298880 111 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 2 69649031543 2705301157946112 115 NB :=
  (chkN_sound [] sk_nil 2 69649031543 2705301157946112 115 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 2 78278115097 3037531124711424 129 NB :=
  (chkN_sound [] sk_nil 2 78278115097 3037531124711424 129 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 2 80743567541 3132453972358656 133 NB :=
  (chkN_sound [] sk_nil 2 80743567541 3132453972358656 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near715 : Good 3 616363111 23730711911808 33 NB :=
  (good_split (chkN_sound [(2, 28969066217, 1139074171766784, 49), (2, 48692685769, 1898456952944640, 81), (2, 62252674211, 2420532615004416, 103), (2, 67183579099, 2610378310298880, 111), (2, 69649031543, 2705301157946112, 115), (2, 78278115097, 3037531124711424, 129), (2, 80743567541, 3132453972358656, 133)] (sk_cons near708 (sk_cons near709 (sk_cons near710 (sk_cons near711 (sk_cons near712 (sk_cons near713 (sk_cons near714 sk_nil))))))) 3 616363111 23730711911808 33 135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 616363111 23730711911808 135 NB (by decide +kernel) rfl (by decide)))

private theorem near716 : Good 2 2560829664757 99786160419658152 61 NB :=
  (chkN_sound [] sk_nil 2 2560829664757 99786160419658152 61 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 2 49289166199 1916254986878496 69 NB :=
  (chkN_sound [] sk_nil 2 49289166199 1916254986878496 69 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 2 3708458012077 144085466881025736 73 NB :=
  (chkN_sound [] sk_nil 2 3708458012077 144085466881025736 73 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 2 3920327860813 152257730795654616 75 NB :=
  (chkN_sound [] sk_nil 2 3920327860813 152257730795654616 75 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 2 58117076563 2254417631621760 81 NB :=
  (chkN_sound [] sk_nil 2 58117076563 2254417631621760 81 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 2 74301578897 2874382480317744 103 NB :=
  (chkN_sound [] sk_nil 2 74301578897 2874382480317744 103 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 3 735659197 28180220395272 39 NB :=
  (chkN_sound [(2, 2560829664757, 99786160419658152, 61), (2, 49289166199, 1916254986878496, 69), (2, 3708458012077, 144085466881025736, 73), (2, 3920327860813, 152257730795654616, 75), (2, 58117076563, 2254417631621760, 81), (2, 74301578897, 2874382480317744, 103)] (sk_cons near716 (sk_cons near717 (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 sk_nil)))))) 3 735659197 28180220395272 39 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 3 33422786761 1277750519501412 43 NB :=
  (chkN_sound [] sk_nil 3 33422786761 1277750519501412 43 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 3 854955283 32629728878736 45 NB :=
  (chkN_sound [] sk_nil 3 854955283 32629728878736 45 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 3 43920842329 1673756774529708 49 NB :=
  (chkN_sound [] sk_nil 3 43920842329 1673756774529708 49 NB (by decide +kernel) rfl (by decide))

private theorem near726 : Good 3 1173078179 44495084834640 61 NB :=
  (chkN_sound [] sk_nil 3 1173078179 44495084834640 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near727 : Good 4 19882681 741584747244 17 NB :=
  (good_split (chkN_sound [(3, 377770939, 14831694944880, 21), (3, 457301663, 17798033933856, 25), (3, 616363111, 23730711911808, 33), (3, 735659197, 28180220395272, 39), (3, 33422786761, 1277750519501412, 43), (3, 854955283, 32629728878736, 45), (3, 43920842329, 1673756774529708, 49), (3, 1173078179, 44495084834640, 61)] (sk_cons near700 (sk_cons near707 (sk_cons near715 (sk_cons near722 (sk_cons near723 (sk_cons near724 (sk_cons near725 (sk_cons near726 sk_nil)))))))) 4 19882681 741584747244 17 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 19882681 741584747244 63 NB (by decide +kernel) rfl (by decide)))

private theorem near728 : Good 4 3360173089 125384555543588 17 NB :=
  (chkN_sound [] sk_nil 4 3360173089 125384555543588 17 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 4 567869252041 21190046620125724 17 NB :=
  (chkN_sound [] sk_nil 4 567869252041 21190046620125724 17 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 2 637021216559 24917273441280000 201 NB :=
  (chkN_sound [] sk_nil 2 637021216559 24917273441280000 201 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 2 675434556251 26412309847756800 213 NB :=
  (chkN_sound [] sk_nil 2 675434556251 26412309847756800 213 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 3 3201111641 124586367206400 25 NB :=
  (chkN_sound [(2, 637021216559, 24917273441280000, 201), (2, 675434556251, 26412309847756800, 213)] (sk_cons near730 (sk_cons near731 sk_nil)) 3 3201111641 124586367206400 25 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 3 4036184243 155732959008000 31 NB :=
  (chkN_sound [] sk_nil 3 4036184243 155732959008000 31 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 2 340848800383 13289212502016000 81 NB :=
  (chkN_sound [] sk_nil 2 340848800383 13289212502016000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near735 : Good 3 4314541777 166115156275200 33 NB :=
  (good_split (chkN_sound [(2, 340848800383, 13289212502016000, 81)] (sk_cons near734 sk_nil) 3 4314541777 166115156275200 33 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4314541777 166115156275200 89 NB (by decide +kernel) rfl (by decide)))

private theorem near736 : Good 2 406819535941 15780939846144000 81 NB :=
  (chkN_sound [] sk_nil 2 406819535941 15780939846144000 81 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 3 5149614379 197261748076800 39 NB :=
  (chkN_sound [(2, 406819535941, 15780939846144000, 81)] (sk_cons near736 sk_nil) 3 5149614379 197261748076800 39 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 4 139178767 5191098633600 17 NB :=
  (chkN_sound [(3, 3201111641, 124586367206400, 25), (3, 4036184243, 155732959008000, 31), (3, 4314541777, 166115156275200, 33), (3, 5149614379, 197261748076800, 39)] (sk_cons near732 (sk_cons near733 (sk_cons near735 (sk_cons near737 sk_nil)))) 4 139178767 5191098633600 17 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 4 23521211623 877692802307200 17 NB :=
  (chkN_sound [] sk_nil 4 23521211623 877692802307200 17 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 4 164648481361 6143850529652484 17 NB :=
  (chkN_sound [] sk_nil 4 164648481361 6143850529652484 17 NB (by decide +kernel) rfl (by decide))

private theorem near741 : Good 4 6819759583 254363876269536 17 NB :=
  (chkN_sound [] sk_nil 4 6819759583 254363876269536 17 NB (by decide +kernel) rfl (by decide))

private theorem near742 : Good 4 47738317081 1780547139289644 17 NB :=
  (chkN_sound [] sk_nil 4 47738317081 1780547139289644 17 NB (by decide +kernel) rfl (by decide))

private theorem seed1 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 1 * 13 ^ b) * 17 ^ 4 < NB) : Seed 1 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 1 * 13 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 91) (s := 3306688) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1183) (s := 43223136) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near136 (by decide +kernel)
  · exact seed_of_checks (u := 15379) (s := 562136960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 199927) (s := 7308016672) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near215 (by decide +kernel)
  · exact seed_of_checks (u := 2599051) (s := 95004452928) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 33787663) (s := 1235058124256) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near241 (by decide +kernel)
  · exact seed_of_checks (u := 439239619) (s := 16055755851520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5710115047) (s := 208724826305952) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near242 (by decide +kernel)
  · exact seed_of_checks (u := 74231495611) (s := 2713422742213568) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed2 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 2 * 13 ^ b) * 17 ^ 4 < NB) : Seed 2 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 2 * 13 ^ 10) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 637) (s := 23560152) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8281) (s := 307964844) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near275 (by decide +kernel)
  · exact seed_of_checks (u := 107653) (s := 4005225840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1399489) (s := 52069618788) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near315 (by decide +kernel)
  · exact seed_of_checks (u := 18193357) (s := 676906727112) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 236513641) (s := 8799789135324) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near321 (by decide +kernel)
  · exact seed_of_checks (u := 3074677333) (s := 114397260442080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 39970805329) (s := 1487164387429908) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 519620469277) (s := 19333137038271672) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed3 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 3 * 13 ^ b) * 17 ^ 4 < NB) : Seed 3 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 3 * 13 ^ 9) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4459) (s := 165334400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 57967) (s := 2161156800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near454 (by decide +kernel)
  · exact seed_of_checks (u := 753571) (s := 28106848000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 9796423) (s := 365400833600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near516 (by decide +kernel)
  · exact seed_of_checks (u := 127353499) (s := 4750222646400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1655595487) (s := 61752906212800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near520 (by decide +kernel)
  · exact seed_of_checks (u := 21522741331) (s := 802787792576000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 279795637303) (s := 10436241315297600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near521 (by decide +kernel)

private theorem seed4 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 4 * 13 ^ b) * 17 ^ 4 < NB) : Seed 4 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 4 * 13 ^ 8) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 31213) (s := 1157754136) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 405769) (s := 15133500492) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near646 (by decide +kernel)
  · exact seed_of_checks (u := 5274997) (s := 196818203120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 68574961) (s := 2558719337284) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near680 (by decide +kernel)
  · exact seed_of_checks (u := 891474493) (s := 33263434081416) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11589168409) (s := 432424725755132) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near681 (by decide +kernel)
  · exact seed_of_checks (u := 150659189317) (s := 5621521517513440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed5 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 5 * 13 ^ b) * 17 ^ 4 < NB) : Seed 5 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 5 * 13 ^ 7) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 218491) (s := 8104692288) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2840383) (s := 105939906336) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near690 (by decide +kernel)
  · exact seed_of_checks (u := 36924979) (s := 1377797688960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 480024727) (s := 17911948863072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near695 (by decide +kernel)
  · exact seed_of_checks (u := 6240321451) (s := 232855914126528) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 81124178863) (s := 3027127462551456) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near696 (by decide +kernel)

private theorem seed6 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 6 * 13 ^ b) * 17 ^ 4 < NB) : Seed 6 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 6 * 13 ^ 7) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1529437) (s := 56733259352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19882681) (s := 741584747244) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near727 (by decide +kernel)
  · exact seed_of_checks (u := 258474853) (s := 9644654089840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3360173089) (s := 125384555543588) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near728 (by decide +kernel)
  · exact seed_of_checks (u := 43682250157) (s := 1630003274442312) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 567869252041) (s := 21190046620125724) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near729 (by decide +kernel)

private theorem seed7 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 7 * 13 ^ b) * 17 ^ 4 < NB) : Seed 7 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 7 * 13 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10706059) (s := 397133228800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 139178767) (s := 5191098633600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near738 (by decide +kernel)
  · exact seed_of_checks (u := 1809323971) (s := 67512648896000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 23521211623) (s := 877692802307200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near739 (by decide +kernel)
  · exact seed_of_checks (u := 305775751099) (s := 11410034796652800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed8 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 8 * 13 ^ b) * 17 ^ 4 < NB) : Seed 8 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 8 * 13 ^ 5) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 74942413) (s := 2779933014936) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 974251369) (s := 36337695838092) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12665267797) (s := 472588612539120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 164648481361) (s := 6143850529652484) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near740 (by decide +kernel)

private theorem seed9 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 9 * 13 ^ b) * 17 ^ 4 < NB) : Seed 9 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 9 * 13 ^ 4) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 524596891) (s := 19459531517888) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6819759583) (s := 254363876269536) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near741 (by decide +kernel)
  · exact seed_of_checks (u := 88656874579) (s := 3308120358040960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed10 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 10 * 13 ^ b) * 17 ^ 4 < NB) : Seed 10 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 10 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3672178237) (s := 136216721038552) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 47738317081) (s := 1780547139289644) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near742 (by decide +kernel)

private theorem seed11 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 11 * 13 ^ b) * 17 ^ 4 < NB) : Seed 11 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 11 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 25705247659) (s := 953517047683200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 334168219567) (s := 12463829980430400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed12 {b : ℕ} (hb : 1 ≤ b)
    (h : 19683 * (7 ^ 12 * 13 ^ b) * 17 ^ 4 < NB) : Seed 12 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 12 * 13 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 179936733613) (s := 6674619334195736) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_all {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 19683 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB) : Seed a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 19683 * (7 ^ 13 * 13 ^ 1) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono hbig hb) h)
  interval_cases a
  · exact seed1 hb h
  · exact seed2 hb h
  · exact seed3 hb h
  · exact seed4 hb h
  · exact seed5 hb h
  · exact seed6 hb h
  · exact seed7 hb h
  · exact seed8 hb h
  · exact seed9 hb h
  · exact seed10 hb h
  · exact seed11 hb h
  · exact seed12 hb h

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 19683 * (7 ^ a * 13 ^ b) := by
  rw [show 19683 * (7 ^ a * 13 ^ b) = 3 ^ 9 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma9 (a b : ℕ) :
    ∑ d ∈ (19683 * (7 ^ a * 13 ^ b)).divisors, d = 29524 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 19683 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 19683) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (19683 : ℕ) = 3 ^ 9 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 19683 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (19683 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (19683 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have h2457 : 2457 ∣ 19683 * (7 ^ a * 13 ^ b) :=
    (base_dvd ha hb).trans ⟨729, by ring⟩
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by decide)) (Nat.Coprime.pow_left b (by decide))
  have hcov : Cov (19683 * (7 ^ a * 13 ^ b)) := by
    rw [Nat.mul_comm 19683]
    exact cov3 ha hb 6
  have small : 19683 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 19683 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      19683 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ha hb small
  exact core_gen hu0 (sigma9 a b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd9

open Odd9

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro _ xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 9 := (he3_eq rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 19683 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ha hb hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

