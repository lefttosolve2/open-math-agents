import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,6,true),(7,3,true),(13,1,false)] 17 4 (10^21) →     closes [(3,6,true),(7,1,true),(13,1,false)] 17 4 (10^21) →     closes [(3,6,true),(7,1,false),(13,1,false)] 17 4 (10^21)

/-
Use the hypotheses at a = 1 and a = 3. For each of the 61 remaining exponent pairs for 7 and 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, by complementing a set summing to the excess.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 729 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 1345 = 729 + 28 * 22.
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

private def okL (x : ℕ) : Bool := Nat.blt (20412 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 20412 * x * x ≤ 20412 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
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

private lemma invBound {u s q e : ℕ} (h : 1345 * u ≤ s) : 1345 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 1345 * (u * q ^ e) = (1345 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 1345 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 20412 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 28 * u ≤ q := by omega
      have h1 : 20412 * u * u ≤ 729 * (u * T) := by
        calc 20412 * u * u = 729 * u * (28 * u) := by ring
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
    (hq : q.Prime) (hinv : 1345 * u ≤ s)
    (hnext : ∀ u' s', 1345 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 1345 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  1345 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 1345 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 1345 * u' ≤ s' → next u' s' (q + 2) = true →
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
    (hs : 1093 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 1345 * u ≤ s)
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
private theorem near0 : Good 2 183071702359 266840979485040 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 183071702359 266840979485040 81 1801 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 183071702359 266840979485040 1801 NB (by decide +kernel) rfl (by decide)))

private theorem near1 : Good 2 39768271951681 57681013227934959 133 NB :=
  (chkN_sound [] sk_nil 2 39768271951681 57681013227934959 133 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 349921861471 506997861021576 153 NB :=
  (chkN_sound [] sk_nil 2 349921861471 506997861021576 153 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 3 2317363321 3335512243563 25 NB :=
  (good_split (chkN_sound [(2, 183071702359, 266840979485040, 81), (2, 39768271951681, 57681013227934959, 133), (2, 349921861471, 506997861021576, 153)] (sk_cons near0 (sk_cons near1 (sk_cons near2 sk_nil))) 3 2317363321 3335512243563 25 157 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2317363321 3335512243563 157 NB (by decide +kernel) rfl (by decide)))

private theorem near4 : Good 2 40348831397329 58236827653289619 85 NB :=
  (chkN_sound [] sk_nil 2 40348831397329 58236827653289619 85 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 46393249165081 66905955303384933 91 NB :=
  (chkN_sound [] sk_nil 2 46393249165081 66905955303384933 91 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 638412341749 918693681609330 111 NB :=
  (chkN_sound [] sk_nil 2 638412341749 918693681609330 111 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 743838233047 1069025374963584 129 NB :=
  (chkN_sound [] sk_nil 2 743838233047 1069025374963584 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near8 : Good 3 5856993961 8351760741903 31 NB :=
  (good_split (chkN_sound [(2, 40348831397329, 58236827653289619, 85), (2, 46393249165081, 66905955303384933, 91), (2, 638412341749, 918693681609330, 111), (2, 743838233047, 1069025374963584, 129)] (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 sk_nil)))) 3 5856993961 8351760741903 31 135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5856993961 8351760741903 135 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 2 431531191 628610112288 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 431531191 628610112288 43 1379 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 431531191 628610112288 1379 NB (by decide +kernel) rfl (by decide)))

private theorem near10 : Good 2 725403932071 1056708921811680 43 NB :=
  (chkN_sound [] sk_nil 2 725403932071 1056708921811680 43 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 11038573 16052724864 45 NB :=
  (chkN_sound [] sk_nil 2 11038573 16052724864 45 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 20410321477 29697540998400 45 NB :=
  (chkN_sound [] sk_nil 2 20410321477 29697540998400 45 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 877643823511 1276994627765856 45 NB :=
  (chkN_sound [] sk_nil 2 877643823511 1276994627765856 45 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 3110659859671 4497054488394336 61 NB :=
  (chkN_sound [] sk_nil 2 3110659859671 4497054488394336 61 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 17199637 24808756608 69 NB :=
  (chkN_sound [] sk_nil 2 17199637 24808756608 69 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 77209170493 111391317169920 69 NB :=
  (chkN_sound [] sk_nil 2 77209170493 111391317169920 69 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 5173014423031 7463218615219296 69 NB :=
  (chkN_sound [] sk_nil 2 5173014423031 7463218615219296 69 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 1294080151 1865399596128 73 NB :=
  (chkN_sound [] sk_nil 2 1294080151 1865399596128 73 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 6523458041191 9403505632176480 73 NB :=
  (chkN_sound [] sk_nil 2 6523458041191 9403505632176480 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 3 256711 364834656 33 NB :=
  (good_split (chkN_sound [(2, 431531191, 628610112288, 43), (2, 725403932071, 1056708921811680, 43), (2, 11038573, 16052724864, 45), (2, 20410321477, 29697540998400, 45), (2, 877643823511, 1276994627765856, 45), (2, 3110659859671, 4497054488394336, 61), (2, 17199637, 24808756608, 69), (2, 77209170493, 111391317169920, 69), (2, 5173014423031, 7463218615219296, 69), (2, 1294080151, 1865399596128, 73), (2, 6523458041191, 9403505632176480, 73)] (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil))))))))))) 3 256711 364834656 33 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 256711 364834656 73 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 2 328850128243 478724862541860 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 328850128243 478724862541860 45 1285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 328850128243 478724862541860 1285 NB (by decide +kernel) rfl (by decide)))

private theorem near22 : Good 3 7647677401 10880110512315 33 NB :=
  (chkN_sound [(2, 328850128243, 478724862541860, 45)] (sk_cons near21 sk_nil) 3 7647677401 10880110512315 33 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 1047510369997 1516431120471954 45 NB :=
  (chkN_sound [] sk_nil 2 1047510369997 1516431120471954 45 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 1495119619357 2160036849208194 49 NB :=
  (chkN_sound [] sk_nil 2 1495119619357 2160036849208194 49 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 2417619706957 3484221106763034 55 NB :=
  (chkN_sound [] sk_nil 2 2417619706957 3484221106763034 55 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 1066567957 1534106926314 61 NB :=
  (chkN_sound [] sk_nil 2 1066567957 1534106926314 61 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 20528599 29460398472 69 NB :=
  (chkN_sound [] sk_nil 2 20528599 29460398472 69 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 92152880911 132277189139280 69 NB :=
  (chkN_sound [] sk_nil 2 92152880911 132277189139280 69 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 6174243021037 8862572105572914 69 NB :=
  (chkN_sound [] sk_nil 2 6174243021037 8862572105572914 69 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 1544547277 2215162020402 73 NB :=
  (chkN_sound [] sk_nil 2 1544547277 2215162020402 73 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 7786062823357 11166662938209570 73 NB :=
  (chkN_sound [] sk_nil 2 7786062823357 11166662938209570 73 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 8701135847677 12474165678370794 75 NB :=
  (chkN_sound [] sk_nil 2 8701135847677 12474165678370794 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 3 306397 433241154 39 NB :=
  (good_split (chkN_sound [(2, 1047510369997, 1516431120471954, 45), (2, 1495119619357, 2160036849208194, 49), (2, 2417619706957, 3484221106763034, 55), (2, 1066567957, 1534106926314, 61), (2, 20528599, 29460398472, 69), (2, 92152880911, 132277189139280, 69), (2, 6174243021037, 8862572105572914, 69), (2, 1544547277, 2215162020402, 73), (2, 7786062823357, 11166662938209570, 73), (2, 8701135847677, 12474165678370794, 75)] (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 sk_nil)))))))))) 3 306397 433241154 39 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 306397 433241154 75 NB (by decide +kernel) rfl (by decide)))

private theorem near34 : Good 3 419457493 593540380980 39 NB :=
  (chkN_sound [] sk_nil 3 419457493 593540380980 39 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 3 15519927241 21961005497343 39 NB :=
  (chkN_sound [] sk_nil 3 15519927241 21961005497343 39 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 1016186353 1453660884666 75 NB :=
  (chkN_sound [] sk_nil 2 1016186353 1453660884666 75 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 1099708519 1571525280720 81 NB :=
  (chkN_sound [] sk_nil 2 1099708519 1571525280720 81 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 6863280867079 9809460802254240 81 NB :=
  (chkN_sound [] sk_nil 2 6863280867079 9809460802254240 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 3 13920361 19644066009 43 NB :=
  (good_split (chkN_sound [(2, 1016186353, 1453660884666, 75), (2, 1099708519, 1571525280720, 81), (2, 6863280867079, 9809460802254240, 81)] (sk_cons near36 (sk_cons near37 (sk_cons near38 sk_nil))) 3 13920361 19644066009 43 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13920361 19644066009 83 NB (by decide +kernel) rfl (by decide)))

private theorem near40 : Good 3 23400126841 33022153806615 43 NB :=
  (chkN_sound [] sk_nil 3 23400126841 33022153806615 43 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 3 356083 501647652 45 NB :=
  (chkN_sound [] sk_nil 3 356083 501647652 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near42 : Good 4 8281 11401083 17 NB :=
  (good_split (chkN_sound [(3, 2317363321, 3335512243563, 25), (3, 5856993961, 8351760741903, 31), (3, 256711, 364834656, 33), (3, 7647677401, 10880110512315, 33), (3, 306397, 433241154, 39), (3, 419457493, 593540380980, 39), (3, 15519927241, 21961005497343, 39), (3, 13920361, 19644066009, 43), (3, 23400126841, 33022153806615, 43), (3, 356083, 501647652, 45)] (sk_cons near3 (sk_cons near8 (sk_cons near20 (sk_cons near22 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near39 (sk_cons near40 (sk_cons near41 sk_nil)))))))))) 4 8281 11401083 17 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 8281 11401083 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near43 : Good 2 162260953127 236546429933592 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 162260953127 236546429933592 73 1793 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 162260953127 236546429933592 1793 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 2 2349742031 3423515708016 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 2349742031 3423515708016 75 1635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2349742031 3423515708016 1635 2623 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2349742031 3423515708016 2623 NB (by decide +kernel) rfl (by decide))))

private theorem near45 : Good 2 2542871513 3701098062720 81 NB :=
  (chkN_sound [] sk_nil 2 2542871513 3701098062720 81 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 221744833583 322596959891832 85 NB :=
  (chkN_sound [] sk_nil 2 221744833583 322596959891832 85 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 3508518923 5089009836240 111 NB :=
  (chkN_sound [] sk_nil 2 3508518923 5089009836240 111 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 4087907369 5921756900352 129 NB :=
  (chkN_sound [] sk_nil 2 4087907369 5921756900352 129 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 552382506767 800038609982712 133 NB :=
  (chkN_sound [] sk_nil 2 552382506767 800038609982712 133 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 4860425297 7032086319168 153 NB :=
  (chkN_sound [] sk_nil 2 4860425297 7032086319168 153 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 5053554779 7309668673872 159 NB :=
  (chkN_sound [] sk_nil 2 5053554779 7309668673872 159 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 5246684261 7587251028576 165 NB :=
  (chkN_sound [] sk_nil 2 5246684261 7587251028576 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near53 : Good 3 32188247 46263725784 25 NB :=
  (good_split (chkN_sound [(2, 162260953127, 236546429933592, 73), (2, 2349742031, 3423515708016, 75), (2, 2542871513, 3701098062720, 81), (2, 221744833583, 322596959891832, 85), (2, 3508518923, 5089009836240, 111), (2, 4087907369, 5921756900352, 129), (2, 552382506767, 800038609982712, 133), (2, 4860425297, 7032086319168, 153), (2, 5053554779, 7309668673872, 159), (2, 5246684261, 7587251028576, 165)] (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 sk_nil)))))))))) 3 32188247 46263725784 25 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32188247 46263725784 165 NB (by decide +kernel) rfl (by decide)))

private theorem near54 : Good 2 2673330478091 3874124397152160 159 NB :=
  (chkN_sound [] sk_nil 2 2673330478091 3874124397152160 159 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 2775495974069 4021243045145280 165 NB :=
  (chkN_sound [] sk_nil 2 2775495974069 4021243045145280 165 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 3286323453959 4756836285110880 195 NB :=
  (chkN_sound [] sk_nil 2 3286323453959 4756836285110880 195 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 3388488949937 4903954933104000 201 NB :=
  (chkN_sound [] sk_nil 2 3388488949937 4903954933104000 201 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 3592819941893 5198192229090240 213 NB :=
  (chkN_sound [] sk_nil 2 3592819941893 5198192229090240 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near59 : Good 3 17027582663 24519774665520 25 NB :=
  (good_split (chkN_sound [(2, 2673330478091, 3874124397152160, 159), (2, 2775495974069, 4021243045145280, 165), (2, 3286323453959, 4756836285110880, 195), (2, 3388488949937, 4903954933104000, 201), (2, 3592819941893, 5198192229090240, 213)] (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 sk_nil))))) 3 17027582663 24519774665520 25 231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17027582663 24519774665520 231 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 2 89652664829 130521536368110 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 89652664829 130521536368110 49 1301 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 89652664829 130521536368110 1301 NB (by decide +kernel) rfl (by decide)))

private theorem near61 : Good 2 12206520793103 17656550945463600 69 NB :=
  (chkN_sound [] sk_nil 2 12206520793103 17656550945463600 69 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 204589897421 295683037416990 73 NB :=
  (chkN_sound [] sk_nil 2 204589897421 295683037416990 73 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 2962718213 4279394635020 75 NB :=
  (chkN_sound [] sk_nil 2 2962718213 4279394635020 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 3 40585181 57829657230 31 NB :=
  (good_split (chkN_sound [(2, 89652664829, 130521536368110, 49), (2, 12206520793103, 17656550945463600, 69), (2, 204589897421, 295683037416990, 73), (2, 2962718213, 4279394635020, 75)] (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 sk_nil)))) 3 40585181 57829657230 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 40585181 57829657230 75 NB (by decide +kernel) rfl (by decide)))

private theorem near65 : Good 3 34132137221 48692571387660 31 NB :=
  (chkN_sound [] sk_nil 3 34132137221 48692571387660 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 2 72928771279 106283199367776 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 72928771279 106283199367776 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 72928771279 106283199367776 1763 2793 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 72928771279 106283199367776 2793 3541 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 72928771279 106283199367776 3541 4277 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 72928771279 106283199367776 4277 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near67 : Good 2 1865518837 2714138579328 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 1865518837 2714138579328 45 879 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1865518837 2714138579328 879 NB (by decide +kernel) rfl (by decide)))

private theorem near68 : Good 2 80217309991 116769643878816 45 NB :=
  (chkN_sound [] sk_nil 2 80217309991 116769643878816 45 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 95835607231 139222972125984 49 NB :=
  (chkN_sound [] sk_nil 2 95835607231 139222972125984 49 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 2559665381 3701098062720 61 NB :=
  (chkN_sound [] sk_nil 2 2559665381 3701098062720 61 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 151020257479 218426470668192 61 NB :=
  (chkN_sound [] sk_nil 2 151020257479 218426470668192 61 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 8910195191261 12887223454391040 61 NB :=
  (chkN_sound [] sk_nil 2 8910195191261 12887223454391040 61 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 2906738653 4194577804416 69 NB :=
  (chkN_sound [] sk_nil 2 2906738653 4194577804416 69 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 13048349813317 18833654341827840 69 NB :=
  (chkN_sound [] sk_nil 2 13048349813317 18833654341827840 69 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 218699545519 315395239911456 73 NB :=
  (chkN_sound [] sk_nil 2 218699545519 315395239911456 73 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 4381800059 6291866706624 103 NB :=
  (chkN_sound [] sk_nil 2 4381800059 6291866706624 103 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 442561805959 635540222336736 103 NB :=
  (chkN_sound [] sk_nil 2 442561805959 635540222336736 103 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 44698742401859 64189624140978048 103 NB :=
  (chkN_sound [] sk_nil 2 44698742401859 64189624140978048 103 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 460262542831 660831059098656 105 NB :=
  (chkN_sound [] sk_nil 2 460262542831 660831059098656 105 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 4728873331 6785346448320 111 NB :=
  (chkN_sound [] sk_nil 2 4728873331 6785346448320 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 43384159 61684967712 33 NB :=
  (good_split (chkN_sound [(2, 72928771279, 106283199367776, 43), (2, 1865518837, 2714138579328, 45), (2, 80217309991, 116769643878816, 45), (2, 95835607231, 139222972125984, 49), (2, 2559665381, 3701098062720, 61), (2, 151020257479, 218426470668192, 61), (2, 8910195191261, 12887223454391040, 61), (2, 2906738653, 4194577804416, 69), (2, 13048349813317, 18833654341827840, 69), (2, 218699545519, 315395239911456, 73)] (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil)))))))))) 3 43384159 61684967712 33 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 4381800059, 6291866706624, 103), (2, 442561805959, 635540222336736, 103), (2, 44698742401859, 64189624140978048, 103), (2, 460262542831, 660831059098656, 105), (2, 4728873331, 6785346448320, 111)] (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 sk_nil))))) 3 43384159 61684967712 73 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 2 57831083947 84223112789772 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 57831083947 84223112789772 45 1383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 57831083947 84223112789772 1383 NB (by decide +kernel) rfl (by decide)))

private theorem near83 : Good 2 6779685911089 9787108538502369 73 NB :=
  (chkN_sound [] sk_nil 2 6779685911089 9787108538502369 73 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 98178351817 141647962419162 75 NB :=
  (chkN_sound [] sk_nil 2 98178351817 141647962419162 75 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 106247805391 153132932345040 81 NB :=
  (chkN_sound [] sk_nil 2 106247805391 153132932345040 81 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 9265077611881 13347449215524549 85 NB :=
  (chkN_sound [] sk_nil 2 9265077611881 13347449215524549 85 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 10653023626609 15334349012701443 91 NB :=
  (chkN_sound [] sk_nil 2 10653023626609 15334349012701443 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 3 1344908929 1914161654313 33 NB :=
  (good_split (chkN_sound [(2, 57831083947, 84223112789772, 45), (2, 6779685911089, 9787108538502369, 73), (2, 98178351817, 141647962419162, 75), (2, 106247805391, 153132932345040, 81), (2, 9265077611881, 13347449215524549, 85), (2, 10653023626609, 15334349012701443, 91)] (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 sk_nil)))))) 3 1344908929 1914161654313 33 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1344908929 1914161654313 109 NB (by decide +kernel) rfl (by decide)))

private theorem near89 : Good 3 1292457480769 1839571034762505 33 NB :=
  (chkN_sound [] sk_nil 3 1292457480769 1839571034762505 33 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 95743240957 138663952106094 45 NB :=
  (chkN_sound [] sk_nil 2 95743240957 138663952106094 45 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 408577730475733 589099919477349918 55 NB :=
  (chkN_sound [] sk_nil 2 408577730475733 589099919477349918 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 3 51781093 73250899158 39 NB :=
  (good_split (chkN_sound [(2, 95743240957, 138663952106094, 45), (2, 408577730475733, 589099919477349918, 55)] (sk_cons near90 (sk_cons near91 sk_nil)) 3 51781093 73250899158 39 57 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 51781093 73250899158 57 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51781093 73250899158 73 NB (by decide +kernel) rfl (by decide))))

private theorem near93 : Good 3 70888316317 100353731846460 39 NB :=
  (chkN_sound [] sk_nil 3 70888316317 100353731846460 39 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 143505001549 205923698775066 63 NB :=
  (chkN_sound [] sk_nil 2 143505001549 205923698775066 63 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 157620247603 225851798656524 69 NB :=
  (chkN_sound [] sk_nil 2 157620247603 225851798656524 69 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 171735493657 245779898537982 75 NB :=
  (chkN_sound [] sk_nil 2 171735493657 245779898537982 75 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 12536691036961 17945253943252929 75 NB :=
  (chkN_sound [] sk_nil 2 12536691036961 17945253943252929 75 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 185850739711 265707998419440 81 NB :=
  (chkN_sound [] sk_nil 2 185850739711 265707998419440 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 3 2352541009 3321349980243 43 NB :=
  (good_split (chkN_sound [(2, 143505001549, 205923698775066, 63), (2, 157620247603, 225851798656524, 69), (2, 171735493657, 245779898537982, 75), (2, 12536691036961, 17945253943252929, 75), (2, 185850739711, 265707998419440, 81)] (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 sk_nil))))) 3 2352541009 3321349980243 43 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2352541009 3321349980243 85 NB (by decide +kernel) rfl (by decide)))

private theorem near100 : Good 2 18099323934601 25896274720013280 69 NB :=
  (chkN_sound [] sk_nil 2 18099323934601 25896274720013280 69 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 303357434107 433668454878252 73 NB :=
  (chkN_sound [] sk_nil 2 303357434107 433668454878252 73 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 4392995971 6276445464696 75 NB :=
  (chkN_sound [] sk_nil 2 4392995971 6276445464696 75 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 320688705883 458265335753412 75 NB :=
  (chkN_sound [] sk_nil 2 320688705883 458265335753412 75 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 4754064133 6785346448320 81 NB :=
  (chkN_sound [] sk_nil 2 4754064133 6785346448320 81 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 29670114254053 42354132530413440 81 NB :=
  (chkN_sound [] sk_nil 2 29670114254053 42354132530413440 81 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 414566428003 591427759801692 85 NB :=
  (chkN_sound [] sk_nil 2 414566428003 591427759801692 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 3 60178027 84816830604 45 NB :=
  (good_split (chkN_sound [(2, 18099323934601, 25896274720013280, 69), (2, 303357434107, 433668454878252, 73), (2, 4392995971, 6276445464696, 75), (2, 320688705883, 458265335753412, 75), (2, 4754064133, 6785346448320, 81), (2, 29670114254053, 42354132530413440, 81), (2, 414566428003, 591427759801692, 85)] (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 sk_nil))))))) 3 60178027 84816830604 45 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 60178027 84816830604 85 NB (by decide +kernel) rfl (by decide)))

private theorem near108 : Good 3 65775983 92527451568 49 NB :=
  (chkN_sound [] sk_nil 3 65775983 92527451568 49 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 3 3091471201 4350717878937 49 NB :=
  (chkN_sound [] sk_nil 3 3091471201 4350717878937 49 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 3 82569851 115659314460 61 NB :=
  (chkN_sound [] sk_nil 3 82569851 115659314460 61 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 3 4871621209 6825827208381 61 NB :=
  (chkN_sound [] sk_nil 3 4871621209 6825827208381 61 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 3 85368829 119514624942 63 NB :=
  (chkN_sound [] sk_nil 3 85368829 119514624942 63 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 3 317657412709 444833434034124 63 NB :=
  (chkN_sound [] sk_nil 3 317657412709 444833434034124 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 4 1399489 1927655241 17 NB :=
  (good_split (chkN_sound [(3, 32188247, 46263725784, 25), (3, 17027582663, 24519774665520, 25), (3, 40585181, 57829657230, 31), (3, 34132137221, 48692571387660, 31), (3, 43384159, 61684967712, 33), (3, 1344908929, 1914161654313, 33), (3, 1292457480769, 1839571034762505, 33), (3, 51781093, 73250899158, 39), (3, 70888316317, 100353731846460, 39), (3, 2352541009, 3321349980243, 43)] (sk_cons near53 (sk_cons near59 (sk_cons near64 (sk_cons near65 (sk_cons near81 (sk_cons near88 (sk_cons near89 (sk_cons near92 (sk_cons near93 (sk_cons near99 sk_nil)))))))))) 4 1399489 1927655241 17 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 60178027, 84816830604, 45), (3, 65775983, 92527451568, 49), (3, 3091471201, 4350717878937, 49), (3, 82569851, 115659314460, 61), (3, 4871621209, 6825827208381, 61), (3, 85368829, 119514624942, 63), (3, 317657412709, 444833434034124, 63)] (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 sk_nil))))))) 4 1399489 1927655241 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 2 397106403239 578575703706768 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 397106403239 578575703706768 75 1639 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 397106403239 578575703706768 1639 NB (by decide +kernel) rfl (by decide)))

private theorem near116 : Good 2 429745285697 625487247250560 81 NB :=
  (chkN_sound [] sk_nil 2 429745285697 625487247250560 81 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 886689640109 1282248856863648 165 NB :=
  (chkN_sound [] sk_nil 2 886689640109 1282248856863648 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 3 5439813743 7818590590632 25 NB :=
  (good_split (chkN_sound [(2, 397106403239, 578575703706768, 75), (2, 429745285697, 625487247250560, 81), (2, 886689640109, 1282248856863648, 165)] (sk_cons near115 (sk_cons near116 (sk_cons near117 sk_nil))) 3 5439813743 7818590590632 25 205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5439813743 7818590590632 205 NB (by decide +kernel) rfl (by decide)))

private theorem near119 : Good 2 541852751531 781859059063200 81 NB :=
  (chkN_sound [] sk_nil 2 541852751531 781859059063200 81 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 47250931712621 68148790235596170 85 NB :=
  (chkN_sound [] sk_nil 2 47250931712621 68148790235596170 85 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 54329311960469 78293411526941190 91 NB :=
  (chkN_sound [] sk_nil 2 54329311960469 78293411526941190 91 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 69967593903389 100693673569101870 103 NB :=
  (chkN_sound [] sk_nil 2 69967593903389 100693673569101870 103 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 747619619201 1075056206211900 111 NB :=
  (chkN_sound [] sk_nil 2 747619619201 1075056206211900 111 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 3 6858895589 9773238238290 31 NB :=
  (chkN_sound [(2, 541852751531, 781859059063200, 81), (2, 47250931712621, 68148790235596170, 85), (2, 54329311960469, 78293411526941190, 91), (2, 69967593903389, 100693673569101870, 103), (2, 747619619201, 1075056206211900, 111)] (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 sk_nil))))) 3 6858895589 9773238238290 31 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 315272683453 458690647983744 45 NB :=
  (chkN_sound [] sk_nil 2 315272683453 458690647983744 45 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 432583449389 625487247250560 61 NB :=
  (chkN_sound [] sk_nil 2 432583449389 625487247250560 61 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 25522423513951 36914172375237216 61 NB :=
  (chkN_sound [] sk_nil 2 25522423513951 36914172375237216 61 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 491238832357 708885546883968 69 NB :=
  (chkN_sound [] sk_nil 2 491238832357 708885546883968 69 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 36960223192711 53301938253201888 73 NB :=
  (chkN_sound [] sk_nil 2 36960223192711 53301938253201888 73 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 535230369583 771434271609024 75 NB :=
  (chkN_sound [] sk_nil 2 535230369583 771434271609024 75 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 579221906809 833982996334080 81 NB :=
  (chkN_sound [] sk_nil 2 579221906809 833982996334080 81 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 50509616658319 72692042917969248 85 NB :=
  (chkN_sound [] sk_nil 2 50509616658319 72692042917969248 85 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 58076161061191 83512972295403936 91 NB :=
  (chkN_sound [] sk_nil 2 58076161061191 83512972295403936 91 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 68986062293239 99108454326851232 99 NB :=
  (chkN_sound [] sk_nil 2 68986062293239 99108454326851232 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 3 7331922871 10424787454176 33 NB :=
  (good_split (chkN_sound [(2, 315272683453, 458690647983744, 45), (2, 432583449389, 625487247250560, 61), (2, 25522423513951, 36914172375237216, 61), (2, 491238832357, 708885546883968, 69), (2, 36960223192711, 53301938253201888, 73), (2, 535230369583, 771434271609024, 75), (2, 579221906809, 833982996334080, 81), (2, 50509616658319, 72692042917969248, 85), (2, 58076161061191, 83512972295403936, 91), (2, 68986062293239, 99108454326851232, 99)] (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 sk_nil)))))))))) 3 7331922871 10424787454176 33 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7331922871 10424787454176 99 NB (by decide +kernel) rfl (by decide)))

private theorem near136 : Good 3 227289609001 323494185687399 33 NB :=
  (chkN_sound [] sk_nil 3 227289609001 323494185687399 33 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 516309278303 742766106110040 61 NB :=
  (chkN_sound [] sk_nil 2 516309278303 742766106110040 61 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 30462247419877 43835579695594194 61 NB :=
  (chkN_sound [] sk_nil 2 30462247419877 43835579695594194 61 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 533811287737 767524976313708 63 NB :=
  (chkN_sound [] sk_nil 2 533811287737 767524976313708 63 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 586317316039 841801586924712 69 NB :=
  (chkN_sound [] sk_nil 2 586317316039 841801586924712 69 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 46634104136893 66886087855209102 75 NB :=
  (chkN_sound [] sk_nil 2 46634104136893 66886087855209102 75 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 691329372643 990354808146720 81 NB :=
  (chkN_sound [] sk_nil 2 691329372643 990354808146720 81 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 60285671495413 86321800965088482 85 NB :=
  (chkN_sound [] sk_nil 2 60285671495413 86321800965088482 85 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 69316708363357 99171654600792174 91 NB :=
  (chkN_sound [] sk_nil 2 69316708363357 99171654600792174 91 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 3 8751004717 12379435101834 39 NB :=
  (chkN_sound [(2, 516309278303, 742766106110040, 61), (2, 30462247419877, 43835579695594194, 61), (2, 533811287737, 767524976313708, 63), (2, 586317316039, 841801586924712, 69), (2, 46634104136893, 66886087855209102, 75), (2, 691329372643, 990354808146720, 81), (2, 60285671495413, 86321800965088482, 85), (2, 69316708363357, 99171654600792174, 91)] (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 sk_nil)))))))) 3 8751004717 12379435101834 39 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 3 397579430521 561309649485789 43 NB :=
  (chkN_sound [] sk_nil 3 397579430521 561309649485789 43 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 3 10170086563 14334082749492 45 NB :=
  (chkN_sound [] sk_nil 3 10170086563 14334082749492 45 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 4 236513641 325774607943 17 NB :=
  (chkN_sound [(3, 5439813743, 7818590590632, 25), (3, 6858895589, 9773238238290, 31), (3, 7331922871, 10424787454176, 33), (3, 227289609001, 323494185687399, 33), (3, 8751004717, 12379435101834, 39), (3, 397579430521, 561309649485789, 43), (3, 10170086563, 14334082749492, 45)] (sk_cons near118 (sk_cons near124 (sk_cons near135 (sk_cons near136 (sk_cons near145 (sk_cons near146 (sk_cons near147 sk_nil))))))) 4 236513641 325774607943 17 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 4 6755066100601 9304448725736403 17 NB :=
  (chkN_sound [] sk_nil 4 6755066100601 9304448725736403 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 2 2443946687 3563210472840 319 NB :=
  (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 319 2039 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 2039 3759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 3759 5479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 5479 7199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 7199 8919 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 8919 10639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 10639 12359 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 12359 14079 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 14079 15799 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 15799 17519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 17519 19239 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 19239 20959 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2443946687 3563210472840 20959 22679 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2443946687 3563210472840 22679 NB (by decide +kernel) rfl (by decide)))))))))))))))

private theorem near151 : Good 2 804336006019 1172643602560140 325 NB :=
  (chkN_sound [] sk_nil 2 804336006019 1172643602560140 325 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near152 : Good 2 2551881241 3720081374160 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 333 2053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 2053 3773 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 3773 5493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 5493 6871 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 6871 7595 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 7595 8331 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 8331 9067 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 9067 9799 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 9799 10533 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 10533 11253 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 11253 12013 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2551881241 3720081374160 12013 12737 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2551881241 3720081374160 12737 NB (by decide +kernel) rfl (by decide))))))))))))))

private theorem near153 : Good 2 875572811659 1276335268332660 339 NB :=
  (chkN_sound [] sk_nil 2 875572811659 1276335268332660 339 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 2 2675235017 3899362404240 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 2675235017 3899362404240 349 2069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2675235017 3899362404240 2069 3645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2675235017 3899362404240 3645 4623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2675235017 3899362404240 4623 5587 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2675235017 3899362404240 5587 6539 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2675235017 3899362404240 6539 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 2 2721492683 3966592790520 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 2721492683 3966592790520 355 2075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2721492683 3966592790520 2075 3423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2721492683 3966592790520 3423 4389 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2721492683 3966592790520 4389 5373 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2721492683 3966592790520 5373 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 2 2783169571 4056233305560 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 2783169571 4056233305560 363 2083 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2783169571 4056233305560 2083 3059 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2783169571 4056233305560 3059 3793 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2783169571 4056233305560 3793 4533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2783169571 4056233305560 4533 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 2 2829427237 4123463691840 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 2829427237 4123463691840 369 2089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2829427237 4123463691840 2089 2919 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2829427237 4123463691840 2919 3661 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2829427237 4123463691840 3661 4401 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2829427237 4123463691840 4401 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 2 2875684903 4190694078120 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 2875684903 4190694078120 375 2065 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2875684903 4190694078120 2065 2825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2875684903 4190694078120 2825 3591 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2875684903 4190694078120 3591 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 2 2952781013 4302744721920 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 2952781013 4302744721920 385 1953 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2952781013 4302744721920 1953 2929 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2952781013 4302744721920 2929 NB (by decide +kernel) rfl (by decide))))

private theorem near160 : Good 2 1130915127979 1647962433559740 385 NB :=
  (chkN_sound [] sk_nil 2 1130915127979 1647962433559740 385 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near161 : Good 2 3060715567 4459615623240 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 3060715567 4459615623240 399 1771 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3060715567 4459615623240 1771 2507 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3060715567 4459615623240 2507 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 2 3091554011 4504435880760 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 3091554011 4504435880760 403 1833 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3091554011 4504435880760 1833 2805 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3091554011 4504435880760 2805 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 2 3153230899 4594076395800 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 3153230899 4594076395800 411 1699 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3153230899 4594076395800 1699 2443 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3153230899 4594076395800 2443 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 2 3245746231 4728537168360 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 3245746231 4728537168360 423 1615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3245746231 4728537168360 1615 2363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3245746231 4728537168360 2363 NB (by decide +kernel) rfl (by decide))))

private theorem near165 : Good 2 1366459163251 1990725352943940 423 NB :=
  (chkN_sound [] sk_nil 2 1366459163251 1990725352943940 423 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 1445467256779 2105689313482740 435 NB :=
  (chkN_sound [] sk_nil 2 1445467256779 2105689313482740 435 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near167 : Good 2 3369100007 4907818198440 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 3369100007 4907818198440 439 1713 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3369100007 4907818198440 1713 NB (by decide +kernel) rfl (by decide)))

private theorem near168 : Good 2 1472296703059 2144727757782660 439 NB :=
  (chkN_sound [] sk_nil 2 1472296703059 2144727757782660 439 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 2 3384519229 4930228327200 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 3384519229 4930228327200 441 1545 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3384519229 4930228327200 1545 NB (by decide +kernel) rfl (by decide)))

private theorem near170 : Good 2 1485803941531 2164381440705180 441 NB :=
  (chkN_sound [] sk_nil 2 1485803941531 2164381440705180 441 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 2 3415357673 4975048584720 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 3415357673 4975048584720 445 1697 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3415357673 4975048584720 1697 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 3523292227 5131919486040 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 3523292227 5131919486040 459 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3523292227 5131919486040 1515 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 2 3569549893 5199149872320 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 3569549893 5199149872320 465 1503 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3569549893 5199149872320 1503 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 2 3692903669 5378430902400 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 3692903669 5378430902400 481 1625 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3692903669 5378430902400 1625 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near175 : Good 2 3754580557 5468071417440 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 3754580557 5468071417440 489 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3754580557 5468071417440 1455 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 2 3785419001 5512891674960 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 3785419001 5512891674960 493 1623 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3785419001 5512891674960 1623 NB (by decide +kernel) rfl (by decide)))

private theorem near177 : Good 2 1858640729491 2706841017469740 493 NB :=
  (chkN_sound [] sk_nil 2 1858640729491 2706841017469740 493 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 1873813243939 2728914994298340 495 NB :=
  (chkN_sound [] sk_nil 2 1873813243939 2728914994298340 495 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near179 : Good 2 3847095889 5602532190000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 3847095889 5602532190000 501 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3847095889 5602532190000 1453 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 2 3924191999 5714582833800 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 3924191999 5714582833800 511 1631 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3924191999 5714582833800 1631 NB (by decide +kernel) rfl (by decide)))

private theorem near181 : Good 2 1997413727491 2908733867468580 511 NB :=
  (chkN_sound [] sk_nil 2 1997413727491 2908733867468580 511 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 2 4032126553 5871453735120 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 4032126553 5871453735120 525 1417 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4032126553 5871453735120 1417 NB (by decide +kernel) rfl (by decide)))

private theorem near183 : Good 2 4062964997 5916273992640 529 NB :=
  (chkN_sound [] sk_nil 2 4062964997 5916273992640 529 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near184 : Good 2 4078384219 5938684121400 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 4078384219 5938684121400 531 1447 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4078384219 5938684121400 1447 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near185 : Good 2 4170899551 6073144893960 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 4170899551 6073144893960 543 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4170899551 6073144893960 1413 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near186 : Good 2 4217157217 6140375280240 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 4217157217 6140375280240 549 1411 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4217157217 6140375280240 1411 NB (by decide +kernel) rfl (by decide)))

private theorem near187 : Good 2 4247995661 6185195537760 553 NB :=
  (chkN_sound [] sk_nil 2 4247995661 6185195537760 553 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 4340510993 6319656310320 565 NB :=
  (chkN_sound [] sk_nil 2 4340510993 6319656310320 565 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 4448445547 6476527211640 579 NB :=
  (chkN_sound [] sk_nil 2 4448445547 6476527211640 579 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 4540960879 6610987984200 591 NB :=
  (chkN_sound [] sk_nil 2 4540960879 6610987984200 591 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 4618056989 6723038628000 601 NB :=
  (chkN_sound [] sk_nil 2 4618056989 6723038628000 601 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 4725991543 6879909529320 615 NB :=
  (chkN_sound [] sk_nil 2 4725991543 6879909529320 615 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 4756829987 6924729786840 619 NB :=
  (chkN_sound [] sk_nil 2 4756829987 6924729786840 619 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 4772249209 6947139915600 621 NB :=
  (chkN_sound [] sk_nil 2 4772249209 6947139915600 621 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 4864764541 7081600688160 633 NB :=
  (chkN_sound [] sk_nil 2 4864764541 7081600688160 633 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 4941860651 7193651331960 643 NB :=
  (chkN_sound [] sk_nil 2 4941860651 7193651331960 643 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 5034375983 7328112104520 655 NB :=
  (chkN_sound [] sk_nil 2 5034375983 7328112104520 655 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 5080633649 7395342490800 661 NB :=
  (chkN_sound [] sk_nil 2 5080633649 7395342490800 661 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 5096052871 7417752619560 663 NB :=
  (chkN_sound [] sk_nil 2 5096052871 7417752619560 663 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 5142310537 7484983005840 669 NB :=
  (chkN_sound [] sk_nil 2 5142310537 7484983005840 669 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 5188568203 7552213392120 675 NB :=
  (chkN_sound [] sk_nil 2 5188568203 7552213392120 675 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 5219406647 7597033649640 679 NB :=
  (chkN_sound [] sk_nil 2 5219406647 7597033649640 679 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 5327341201 7753904550960 693 NB :=
  (chkN_sound [] sk_nil 2 5327341201 7753904550960 693 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 5373598867 7821134937240 699 NB :=
  (chkN_sound [] sk_nil 2 5373598867 7821134937240 699 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 5419856533 7888365323520 705 NB :=
  (chkN_sound [] sk_nil 2 5419856533 7888365323520 705 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 5466114199 7955595709800 711 NB :=
  (chkN_sound [] sk_nil 2 5466114199 7955595709800 711 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 5651144863 8224517254920 735 NB :=
  (chkN_sound [] sk_nil 2 5651144863 8224517254920 735 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 5728240973 8336567898720 745 NB :=
  (chkN_sound [] sk_nil 2 5728240973 8336567898720 745 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 5789917861 8426208413760 753 NB :=
  (chkN_sound [] sk_nil 2 5789917861 8426208413760 753 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 5836175527 8493438800040 759 NB :=
  (chkN_sound [] sk_nil 2 5836175527 8493438800040 759 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 5867013971 8538259057560 763 NB :=
  (chkN_sound [] sk_nil 2 5867013971 8538259057560 763 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 6329590631 9210562920360 823 NB :=
  (chkN_sound [] sk_nil 2 6329590631 9210562920360 823 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 6345009853 9232973049120 825 NB :=
  (chkN_sound [] sk_nil 2 6345009853 9232973049120 825 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 6391267519 9300203435400 831 NB :=
  (chkN_sound [] sk_nil 2 6391267519 9300203435400 831 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 6946359511 10106968070760 903 NB :=
  (chkN_sound [] sk_nil 2 6946359511 10106968070760 903 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 6992617177 10174198457040 909 NB :=
  (chkN_sound [] sk_nil 2 6992617177 10174198457040 909 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 7162228619 10420709873400 931 NB :=
  (chkN_sound [] sk_nil 2 7162228619 10420709873400 931 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 7254743951 10555170645960 943 NB :=
  (chkN_sound [] sk_nil 2 7254743951 10555170645960 943 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 7270163173 10577580774720 945 NB :=
  (chkN_sound [] sk_nil 2 7270163173 10577580774720 945 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 3 7709611 11205064380 21 NB :=
  (good_split (chkN_sound [(2, 2443946687, 3563210472840, 319), (2, 804336006019, 1172643602560140, 325), (2, 2551881241, 3720081374160, 333), (2, 875572811659, 1276335268332660, 339), (2, 2675235017, 3899362404240, 349), (2, 2721492683, 3966592790520, 355), (2, 2783169571, 4056233305560, 363), (2, 2829427237, 4123463691840, 369), (2, 2875684903, 4190694078120, 375), (2, 2952781013, 4302744721920, 385), (2, 1130915127979, 1647962433559740, 385)] (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 sk_nil))))))))))) 3 7709611 11205064380 21 385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3060715567, 4459615623240, 399), (2, 3091554011, 4504435880760, 403), (2, 3153230899, 4594076395800, 411), (2, 3245746231, 4728537168360, 423), (2, 1366459163251, 1990725352943940, 423), (2, 1445467256779, 2105689313482740, 435), (2, 3369100007, 4907818198440, 439), (2, 1472296703059, 2144727757782660, 439), (2, 3384519229, 4930228327200, 441), (2, 1485803941531, 2164381440705180, 441)] (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 sk_nil)))))))))) 3 7709611 11205064380 385 441 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3415357673, 4975048584720, 445), (2, 3523292227, 5131919486040, 459), (2, 3569549893, 5199149872320, 465), (2, 3692903669, 5378430902400, 481), (2, 3754580557, 5468071417440, 489), (2, 3785419001, 5512891674960, 493), (2, 1858640729491, 2706841017469740, 493), (2, 1873813243939, 2728914994298340, 495), (2, 3847095889, 5602532190000, 501), (2, 3924191999, 5714582833800, 511), (2, 1997413727491, 2908733867468580, 511)] (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 sk_nil))))))))))) 3 7709611 11205064380 441 511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4032126553, 5871453735120, 525), (2, 4062964997, 5916273992640, 529), (2, 4078384219, 5938684121400, 531), (2, 4170899551, 6073144893960, 543), (2, 4217157217, 6140375280240, 549), (2, 4247995661, 6185195537760, 553), (2, 4340510993, 6319656310320, 565), (2, 4448445547, 6476527211640, 579), (2, 4540960879, 6610987984200, 591), (2, 4618056989, 6723038628000, 601)] (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 sk_nil)))))))))) 3 7709611 11205064380 511 601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4725991543, 6879909529320, 615), (2, 4756829987, 6924729786840, 619), (2, 4772249209, 6947139915600, 621), (2, 4864764541, 7081600688160, 633), (2, 4941860651, 7193651331960, 643), (2, 5034375983, 7328112104520, 655), (2, 5080633649, 7395342490800, 661), (2, 5096052871, 7417752619560, 663), (2, 5142310537, 7484983005840, 669), (2, 5188568203, 7552213392120, 675)] (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 sk_nil)))))))))) 3 7709611 11205064380 601 675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5219406647, 7597033649640, 679), (2, 5327341201, 7753904550960, 693), (2, 5373598867, 7821134937240, 699), (2, 5419856533, 7888365323520, 705), (2, 5466114199, 7955595709800, 711), (2, 5651144863, 8224517254920, 735), (2, 5728240973, 8336567898720, 745), (2, 5789917861, 8426208413760, 753), (2, 5836175527, 8493438800040, 759), (2, 5867013971, 8538259057560, 763)] (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 sk_nil)))))))))) 3 7709611 11205064380 675 763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6329590631, 9210562920360, 823), (2, 6345009853, 9232973049120, 825), (2, 6391267519, 9300203435400, 831)] (sk_cons near212 (sk_cons near213 (sk_cons near214 sk_nil))) 3 7709611 11205064380 763 837 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 6946359511, 10106968070760, 903), (2, 6992617177, 10174198457040, 909), (2, 7162228619, 10420709873400, 931), (2, 7254743951, 10555170645960, 943), (2, 7270163173, 10577580774720, 945)] (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 sk_nil))))) 3 7709611 11205064380 837 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near221 : Good 2 281393091889 410263347715758 1923 NB :=
  (chkN_sound [] sk_nil 2 281393091889 410263347715758 1923 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 282271987543 411544086574392 1929 NB :=
  (chkN_sound [] sk_nil 2 282271987543 411544086574392 1929 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 283150883197 412824825433026 1935 NB :=
  (chkN_sound [] sk_nil 2 283150883197 412824825433026 1935 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 285787570159 416667042008928 1953 NB :=
  (chkN_sound [] sk_nil 2 285787570159 416667042008928 1953 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 286666465813 417947780867562 1959 NB :=
  (chkN_sound [] sk_nil 2 286666465813 417947780867562 1959 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 291939839737 425632214019366 1995 NB :=
  (chkN_sound [] sk_nil 2 291939839737 425632214019366 1995 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 292818735391 426912952878000 2001 NB :=
  (chkN_sound [] sk_nil 2 292818735391 426912952878000 2001 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 294576526699 429474430595268 2013 NB :=
  (chkN_sound [] sk_nil 2 294576526699 429474430595268 2013 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 295455422353 430755169453902 2019 NB :=
  (chkN_sound [] sk_nil 2 295455422353 430755169453902 2019 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 299849900623 437158863747072 2049 NB :=
  (chkN_sound [] sk_nil 2 299849900623 437158863747072 2049 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near231 : Good 3 146482609 213456476439 21 NB :=
  (good_split (chkN_sound [] sk_nil 3 146482609 213456476439 21 1741 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 281393091889, 410263347715758, 1923), (2, 282271987543, 411544086574392, 1929), (2, 283150883197, 412824825433026, 1935), (2, 285787570159, 416667042008928, 1953), (2, 286666465813, 417947780867562, 1959), (2, 291939839737, 425632214019366, 1995), (2, 292818735391, 426912952878000, 2001), (2, 294576526699, 429474430595268, 2013), (2, 295455422353, 430755169453902, 2019), (2, 299849900623, 437158863747072, 2049)] (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 sk_nil)))))))))) 3 146482609 213456476439 1741 2049 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 146482609 213456476439 2049 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near232 : Good 2 73924213727 107716524897816 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 73924213727 107716524897816 91 1739 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 73924213727 107716524897816 1739 2715 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 73924213727 107716524897816 2715 NB (by decide +kernel) rfl (by decide))))

private theorem near233 : Good 2 95202740087 138534933968568 103 NB :=
  (chkN_sound [] sk_nil 2 95202740087 138534933968568 103 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 1017262883 1479068498160 111 NB :=
  (chkN_sound [] sk_nil 2 1017262883 1479068498160 111 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 1409235737 2043803742912 153 NB :=
  (chkN_sound [] sk_nil 2 1409235737 2043803742912 153 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 1465231859 2124480206448 159 NB :=
  (chkN_sound [] sk_nil 2 1465231859 2124480206448 159 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 1521227981 2205156669984 165 NB :=
  (chkN_sound [] sk_nil 2 1521227981 2205156669984 165 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 260279307743 377256589571592 169 NB :=
  (chkN_sound [] sk_nil 2 260279307743 377256589571592 169 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 279317989223 404767263637368 175 NB :=
  (chkN_sound [] sk_nil 2 279317989223 404767263637368 175 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 1801208591 2608538987664 195 NB :=
  (chkN_sound [] sk_nil 2 1801208591 2608538987664 195 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 362192249783 524491135524792 199 NB :=
  (chkN_sound [] sk_nil 2 362192249783 524491135524792 199 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 9332687 13446077256 25 NB :=
  (good_split (chkN_sound [(2, 73924213727, 107716524897816, 91), (2, 95202740087, 138534933968568, 103), (2, 1017262883, 1479068498160, 111), (2, 1409235737, 2043803742912, 153), (2, 1465231859, 2124480206448, 159), (2, 1521227981, 2205156669984, 165), (2, 260279307743, 377256589571592, 169), (2, 279317989223, 404767263637368, 175), (2, 1801208591, 2608538987664, 195), (2, 362192249783, 524491135524792, 199)] (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil)))))))))) 3 9332687 13446077256 25 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9332687 13446077256 199 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near243 : Good 2 538132065107 783906304024800 111 NB :=
  (good_split (chkN_sound [] sk_nil 2 538132065107 783906304024800 111 1531 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 538132065107 783906304024800 1531 NB (by decide +kernel) rfl (by decide)))

private theorem near244 : Good 2 626997910721 912181881047040 129 NB :=
  (chkN_sound [] sk_nil 2 626997910721 912181881047040 129 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 804729601949 1168733035091520 165 NB :=
  (chkN_sound [] sk_nil 2 804729601949 1168733035091520 165 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 952839344639 1382525663461920 195 NB :=
  (chkN_sound [] sk_nil 2 952839344639 1382525663461920 195 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 982461293177 1425284189136000 201 NB :=
  (chkN_sound [] sk_nil 2 982461293177 1425284189136000 201 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 1041705190253 1510801240484160 213 NB :=
  (chkN_sound [] sk_nil 2 1041705190253 1510801240484160 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 3 4936991423 7126420945680 25 NB :=
  (good_split (chkN_sound [(2, 538132065107, 783906304024800, 111), (2, 626997910721, 912181881047040, 129), (2, 804729601949, 1168733035091520, 165), (2, 952839344639, 1382525663461920, 195), (2, 982461293177, 1425284189136000, 201), (2, 1041705190253, 1510801240484160, 213)] (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 sk_nil)))))) 3 4936991423 7126420945680 25 267 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4936991423 7126420945680 267 NB (by decide +kernel) rfl (by decide)))

private theorem near250 : Good 2 19644288872117 28520034108671466 175 NB :=
  (chkN_sound [] sk_nil 2 19644288872117 28520034108671466 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near251 : Good 3 113550802729 163908242003859 25 NB :=
  (good_split (chkN_sound [(2, 19644288872117, 28520034108671466, 175)] (sk_cons near250 sk_nil) 3 113550802729 163908242003859 25 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 113550802729 163908242003859 175 NB (by decide +kernel) rfl (by decide)))

private theorem near252 : Good 2 3539168750663 5131695384752400 69 NB :=
  (chkN_sound [] sk_nil 2 3539168750663 5131695384752400 69 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 59318964341 85937241262410 73 NB :=
  (chkN_sound [] sk_nil 2 59318964341 85937241262410 73 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 859012973 1243762146180 75 NB :=
  (chkN_sound [] sk_nil 2 859012973 1243762146180 75 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 929616779 1344607725600 81 NB :=
  (chkN_sound [] sk_nil 2 929616779 1344607725600 81 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 81064936589 117199370882610 85 NB :=
  (chkN_sound [] sk_nil 2 81064936589 117199370882610 85 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 93208791221 134645656122270 91 NB :=
  (chkN_sound [] sk_nil 2 93208791221 134645656122270 91 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 120038237501 173168667460710 103 NB :=
  (chkN_sound [] sk_nil 2 120038237501 173168667460710 103 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 1282635809 1848835622700 111 NB :=
  (chkN_sound [] sk_nil 2 1282635809 1848835622700 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 3 11767301 16807596570 31 NB :=
  (good_split (chkN_sound [(2, 3539168750663, 5131695384752400, 69), (2, 59318964341, 85937241262410, 73), (2, 859012973, 1243762146180, 75), (2, 929616779, 1344607725600, 81), (2, 81064936589, 117199370882610, 85), (2, 93208791221, 134645656122270, 91), (2, 120038237501, 173168667460710, 103), (2, 1282635809, 1848835622700, 111)] (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 sk_nil)))))))) 3 11767301 16807596570 31 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11767301 16807596570 113 NB (by decide +kernel) rfl (by decide)))

private theorem near261 : Good 2 1078696715369 1556719594313400 111 NB :=
  (chkN_sound [] sk_nil 2 1078696715369 1556719594313400 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near262 : Good 3 9896300141 14151996311940 31 NB :=
  (good_split (chkN_sound [(2, 1078696715369, 1556719594313400, 111)] (sk_cons near261 sk_nil) 3 9896300141 14151996311940 31 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9896300141 14151996311940 111 NB (by decide +kernel) rfl (by decide)))

private theorem near263 : Good 2 36448073419303 52532282022333312 129 NB :=
  (chkN_sound [] sk_nil 2 36448073419303 52532282022333312 129 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 37596044235659 54173915835531228 133 NB :=
  (chkN_sound [] sk_nil 2 37596044235659 54173915835531228 133 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 39318000460193 56636366555328102 139 NB :=
  (chkN_sound [] sk_nil 2 39318000460193 56636366555328102 139 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 42761912909261 61561267994921850 151 NB :=
  (chkN_sound [] sk_nil 2 42761912909261 61561267994921850 151 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 43335898317439 62382084901520808 153 NB :=
  (chkN_sound [] sk_nil 2 43335898317439 62382084901520808 153 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 3 286992704089 410408453299479 31 NB :=
  (chkN_sound [(2, 36448073419303, 52532282022333312, 129), (2, 37596044235659, 54173915835531228, 133), (2, 39318000460193, 56636366555328102, 139), (2, 42761912909261, 61561267994921850, 151), (2, 43335898317439, 62382084901520808, 153)] (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil))))) 3 286992704089 410408453299479 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near269 : Good 2 591205433 860548944384 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 591205433 860548944384 49 1093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 591205433 860548944384 1093 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near270 : Good 2 27786655351 40463728489056 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 27786655351 40463728489056 49 1251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27786655351 40463728489056 1251 NB (by decide +kernel) rfl (by decide)))

private theorem near271 : Good 2 2583429374981 3745539280431360 61 NB :=
  (chkN_sound [] sk_nil 2 2583429374981 3745539280431360 61 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 842782213 1219111004544 69 NB :=
  (chkN_sound [] sk_nil 2 842782213 1219111004544 69 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 3783249354157 5473808410402560 69 NB :=
  (chkN_sound [] sk_nil 2 3783249354157 5473808410402560 69 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 63409927399 91666390679904 73 NB :=
  (chkN_sound [] sk_nil 2 63409927399 91666390679904 73 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 918255247 1326679622592 75 NB :=
  (chkN_sound [] sk_nil 2 918255247 1326679622592 75 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 993728281 1434248240640 81 NB :=
  (chkN_sound [] sk_nil 2 993728281 1434248240640 81 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 6201858201721 8952577518074880 81 NB :=
  (chkN_sound [] sk_nil 2 6201858201721 8952577518074880 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 3 12578839 17928103008 33 NB :=
  (good_split (chkN_sound [(2, 591205433, 860548944384, 49), (2, 27786655351, 40463728489056, 49), (2, 2583429374981, 3745539280431360, 61), (2, 842782213, 1219111004544, 69), (2, 3783249354157, 5473808410402560, 69), (2, 63409927399, 91666390679904, 73), (2, 918255247, 1326679622592, 75), (2, 993728281, 1434248240640, 81), (2, 6201858201721, 8952577518074880, 81)] (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 sk_nil))))))))) 3 12578839 17928103008 33 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12578839 17928103008 83 NB (by decide +kernel) rfl (by decide)))

private theorem near279 : Good 2 861386315881 1255640074676019 49 NB :=
  (chkN_sound [] sk_nil 2 861386315881 1255640074676019 49 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 30805576711 44506515717360 81 NB :=
  (chkN_sound [] sk_nil 2 30805576711 44506515717360 81 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 2686324278001 3879299176214391 85 NB :=
  (chkN_sound [] sk_nil 2 2686324278001 3879299176214391 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 3 389944009 556331446467 33 NB :=
  (good_split (chkN_sound [(2, 861386315881, 1255640074676019, 49), (2, 30805576711, 44506515717360, 81), (2, 2686324278001, 3879299176214391, 85)] (sk_cons near279 (sk_cons near280 (sk_cons near281 sk_nil))) 3 389944009 556331446467 33 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 389944009 556331446467 85 NB (by decide +kernel) rfl (by decide)))

private theorem near283 : Good 2 42345189769337 60950379089988630 115 NB :=
  (chkN_sound [] sk_nil 2 42345189769337 60950379089988630 115 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 47591496466423 68435513364197760 129 NB :=
  (chkN_sound [] sk_nil 2 47591496466423 68435513364197760 129 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 3 374736192649 534652448157795 33 NB :=
  (chkN_sound [(2, 42345189769337, 60950379089988630, 115), (2, 47591496466423, 68435513364197760, 129)] (sk_cons near283 (sk_cons near284 sk_nil)) 3 374736192649 534652448157795 33 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 25237614493 36682019260806 43 NB :=
  (chkN_sound [] sk_nil 2 25237614493 36682019260806 43 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 645578479 936743382168 45 NB :=
  (chkN_sound [] sk_nil 2 645578479 936743382168 45 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 885793727 1277377339320 61 NB :=
  (chkN_sound [] sk_nil 2 885793727 1277377339320 61 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 52261829893 75386552642202 61 NB :=
  (chkN_sound [] sk_nil 2 52261829893 75386552642202 61 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 3083447963687 4447827895512240 61 NB :=
  (chkN_sound [] sk_nil 2 3083447963687 4447827895512240 61 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 1005901351 1447694317896 69 NB :=
  (chkN_sound [] sk_nil 2 1005901351 1447694317896 69 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 4515491164639 6500147487353040 69 NB :=
  (chkN_sound [] sk_nil 2 4515491164639 6500147487353040 69 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 75682816573 108853838932386 73 NB :=
  (chkN_sound [] sk_nil 2 75682816573 108853838932386 73 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 80006691037 115027829405766 75 NB :=
  (chkN_sound [] sk_nil 2 80006691037 115027829405766 75 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 1186062787 1703169785760 81 NB :=
  (chkN_sound [] sk_nil 2 1186062787 1703169785760 81 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 7402217853667 10631185802713920 81 NB :=
  (chkN_sound [] sk_nil 2 7402217853667 10631185802713920 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near297 : Good 3 15013453 21289622322 39 NB :=
  (good_split (chkN_sound [(2, 25237614493, 36682019260806, 43), (2, 645578479, 936743382168, 45), (2, 885793727, 1277377339320, 61), (2, 52261829893, 75386552642202, 61), (2, 3083447963687, 4447827895512240, 61), (2, 1005901351, 1447694317896, 69), (2, 4515491164639, 6500147487353040, 69), (2, 75682816573, 108853838932386, 73), (2, 80006691037, 115027829405766, 75), (2, 1186062787, 1703169785760, 81), (2, 7402217853667, 10631185802713920, 81)] (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 sk_nil))))))))))) 3 15013453 21289622322 39 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15013453 21289622322 81 NB (by decide +kernel) rfl (by decide)))

private theorem near298 : Good 2 71546445123517 103279577119816740 61 NB :=
  (chkN_sound [] sk_nil 2 71546445123517 103279577119816740 61 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 1377078949519 1983341215517520 69 NB :=
  (chkN_sound [] sk_nil 2 1377078949519 1983341215517520 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near300 : Good 3 20553417157 29166782581140 39 NB :=
  (good_split (chkN_sound [(2, 71546445123517, 103279577119816740, 61), (2, 1377078949519, 1983341215517520, 69)] (sk_cons near298 (sk_cons near299 sk_nil)) 3 20553417157 29166782581140 39 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20553417157 29166782581140 69 NB (by decide +kernel) rfl (by decide)))

private theorem near301 : Good 3 760476434809 1079171515755399 39 NB :=
  (chkN_sound [] sk_nil 3 760476434809 1079171515755399 39 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 1506753795001 2178718880832609 49 NB :=
  (chkN_sound [] sk_nil 2 1506753795001 2178718880832609 49 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 2374382055409 3418185005329317 61 NB :=
  (chkN_sound [] sk_nil 2 2374382055409 3418185005329317 61 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 140088541269131 201673880630726040 61 NB :=
  (chkN_sound [] sk_nil 2 140088541269131 201673880630726040 61 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 45700545163 65641508150916 69 NB :=
  (chkN_sound [] sk_nil 2 45700545163 65641508150916 69 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 205149747236707 294730371597612840 69 NB :=
  (chkN_sound [] sk_nil 2 205149747236707 294730371597612840 69 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 3438454450249 4935662223171081 73 NB :=
  (chkN_sound [] sk_nil 2 3438454450249 4935662223171081 73 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 49793131297 71433405928938 75 NB :=
  (chkN_sound [] sk_nil 2 49793131297 71433405928938 75 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 3634898584681 5215603949108811 75 NB :=
  (chkN_sound [] sk_nil 2 3634898584681 5215603949108811 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near310 : Good 3 682097689 965316296337 43 NB :=
  (good_split (chkN_sound [(2, 1506753795001, 2178718880832609, 49), (2, 2374382055409, 3418185005329317, 61), (2, 140088541269131, 201673880630726040, 61), (2, 45700545163, 65641508150916, 69), (2, 205149747236707, 294730371597612840, 69), (2, 3438454450249, 4935662223171081, 73), (2, 49793131297, 71433405928938, 75), (2, 3634898584681, 5215603949108811, 75)] (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 sk_nil)))))))) 3 682097689 965316296337 43 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 682097689 965316296337 77 NB (by decide +kernel) rfl (by decide)))

private theorem near311 : Good 2 1169020489 1676277631248 69 NB :=
  (chkN_sound [] sk_nil 2 1169020489 1676277631248 69 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 87955705747 126041287184868 73 NB :=
  (chkN_sound [] sk_nil 2 87955705747 126041287184868 73 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 1273708891 1824184481064 75 NB :=
  (chkN_sound [] sk_nil 2 1273708891 1824184481064 75 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 92980749043 133190118259308 75 NB :=
  (chkN_sound [] sk_nil 2 92980749043 133190118259308 75 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 1378397293 1972091330880 81 NB :=
  (chkN_sound [] sk_nil 2 1378397293 1972091330880 81 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 8602577505613 12309794087352960 81 NB :=
  (chkN_sound [] sk_nil 2 8602577505613 12309794087352960 81 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 120199733563 171892410627828 85 NB :=
  (chkN_sound [] sk_nil 2 120199733563 171892410627828 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near318 : Good 3 17448067 24651141636 45 NB :=
  (good_split (chkN_sound [(2, 1169020489, 1676277631248, 69), (2, 87955705747, 126041287184868, 73), (2, 1273708891, 1824184481064, 75), (2, 92980749043, 133190118259308, 75), (2, 1378397293, 1972091330880, 81), (2, 8602577505613, 12309794087352960, 81), (2, 120199733563, 171892410627828, 85)] (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 sk_nil))))))) 3 17448067 24651141636 45 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17448067 24651141636 85 NB (by decide +kernel) rfl (by decide)))

private theorem near319 : Good 3 750266881 1060559343567 45 NB :=
  (chkN_sound [] sk_nil 3 750266881 1060559343567 45 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 3 32261475883 45604612026600 45 NB :=
  (chkN_sound [] sk_nil 3 32261475883 45604612026600 45 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 3 19071143 26892154512 49 NB :=
  (chkN_sound [] sk_nil 3 19071143 26892154512 49 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 3 896343721 1264491515283 49 NB :=
  (chkN_sound [] sk_nil 3 896343721 1264491515283 49 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 3 3201712584889 4505680203159399 55 NB :=
  (chkN_sound [] sk_nil 3 3201712584889 4505680203159399 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near324 : Good 4 405769 560253219 17 NB :=
  (good_split (chkN_sound [(3, 7709611, 11205064380, 21), (3, 146482609, 213456476439, 21), (3, 9332687, 13446077256, 25), (3, 4936991423, 7126420945680, 25), (3, 113550802729, 163908242003859, 25), (3, 11767301, 16807596570, 31), (3, 9896300141, 14151996311940, 31), (3, 286992704089, 410408453299479, 31), (3, 12578839, 17928103008, 33), (3, 389944009, 556331446467, 33), (3, 374736192649, 534652448157795, 33)] (sk_cons near220 (sk_cons near231 (sk_cons near242 (sk_cons near249 (sk_cons near251 (sk_cons near260 (sk_cons near262 (sk_cons near268 (sk_cons near278 (sk_cons near282 (sk_cons near285 sk_nil))))))))))) 4 405769 560253219 17 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 15013453, 21289622322, 39), (3, 20553417157, 29166782581140, 39), (3, 760476434809, 1079171515755399, 39), (3, 682097689, 965316296337, 43), (3, 17448067, 24651141636, 45), (3, 750266881, 1060559343567, 45), (3, 32261475883, 45604612026600, 45), (3, 19071143, 26892154512, 49), (3, 896343721, 1264491515283, 49), (3, 3201712584889, 4505680203159399, 55)] (sk_cons near297 (sk_cons near300 (sk_cons near301 (sk_cons near310 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 sk_nil)))))))))) 4 405769 560253219 33 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 405769 560253219 55 NB (by decide +kernel) rfl (by decide))))

private theorem near325 : Good 2 485990748607 708547898749240 375 NB :=
  (chkN_sound [] sk_nil 2 485990748607 708547898749240 375 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 499019991197 727493029731840 385 NB :=
  (chkN_sound [] sk_nil 2 499019991197 727493029731840 385 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 517260930823 754016213107480 399 NB :=
  (chkN_sound [] sk_nil 2 517260930823 754016213107480 399 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 522472627859 761594265500520 403 NB :=
  (chkN_sound [] sk_nil 2 522472627859 761594265500520 403 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 532896021931 776750370286600 411 NB :=
  (chkN_sound [] sk_nil 2 532896021931 776750370286600 411 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 548531113039 799484527465720 423 NB :=
  (chkN_sound [] sk_nil 2 548531113039 799484527465720 423 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 569377901183 829796737037880 439 NB :=
  (chkN_sound [] sk_nil 2 569377901183 829796737037880 439 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 571983749701 833585763234400 441 NB :=
  (chkN_sound [] sk_nil 2 571983749701 833585763234400 441 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 577195446737 841163815627440 445 NB :=
  (chkN_sound [] sk_nil 2 577195446737 841163815627440 445 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 585012992291 852530894217000 451 NB :=
  (chkN_sound [] sk_nil 2 585012992291 852530894217000 451 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 595436386363 867686999003080 459 NB :=
  (chkN_sound [] sk_nil 2 595436386363 867686999003080 459 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 603253931917 879054077592640 465 NB :=
  (chkN_sound [] sk_nil 2 603253931917 879054077592640 465 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 624100720061 909366287164800 481 NB :=
  (chkN_sound [] sk_nil 2 624100720061 909366287164800 481 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 634524114133 924522391950880 489 NB :=
  (chkN_sound [] sk_nil 2 634524114133 924522391950880 489 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 639735811169 932100444343920 493 NB :=
  (chkN_sound [] sk_nil 2 639735811169 932100444343920 493 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 650159205241 947256549130000 501 NB :=
  (chkN_sound [] sk_nil 2 650159205241 947256549130000 501 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 663188447831 966201680112600 511 NB :=
  (chkN_sound [] sk_nil 2 663188447831 966201680112600 511 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 678823538939 988935837291720 523 NB :=
  (chkN_sound [] sk_nil 2 678823538939 988935837291720 523 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 681429387457 992724863488240 525 NB :=
  (chkN_sound [] sk_nil 2 681429387457 992724863488240 525 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 686641084493 1000302915881280 529 NB :=
  (chkN_sound [] sk_nil 2 686641084493 1000302915881280 529 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 689246933011 1004091942077800 531 NB :=
  (chkN_sound [] sk_nil 2 689246933011 1004091942077800 531 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 704882024119 1026826099256920 543 NB :=
  (chkN_sound [] sk_nil 2 704882024119 1026826099256920 543 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 712699569673 1038193177846480 549 NB :=
  (chkN_sound [] sk_nil 2 712699569673 1038193177846480 549 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 717911266709 1045771230239520 553 NB :=
  (chkN_sound [] sk_nil 2 717911266709 1045771230239520 553 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 725728812263 1057138308829080 559 NB :=
  (chkN_sound [] sk_nil 2 725728812263 1057138308829080 559 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 733546357817 1068505387418640 565 NB :=
  (chkN_sound [] sk_nil 2 733546357817 1068505387418640 565 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 751787297443 1095028570794280 579 NB :=
  (chkN_sound [] sk_nil 2 751787297443 1095028570794280 579 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 767422388551 1117762727973400 591 NB :=
  (chkN_sound [] sk_nil 2 767422388551 1117762727973400 591 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 780451631141 1136707858956000 601 NB :=
  (chkN_sound [] sk_nil 2 780451631141 1136707858956000 601 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 798692570767 1163231042331640 615 NB :=
  (chkN_sound [] sk_nil 2 798692570767 1163231042331640 615 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 803904267803 1170809094724680 619 NB :=
  (chkN_sound [] sk_nil 2 803904267803 1170809094724680 619 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 806510116321 1174598120921200 621 NB :=
  (chkN_sound [] sk_nil 2 806510116321 1174598120921200 621 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 822145207429 1197332278100320 633 NB :=
  (chkN_sound [] sk_nil 2 822145207429 1197332278100320 633 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 835174450019 1216277409082920 643 NB :=
  (chkN_sound [] sk_nil 2 835174450019 1216277409082920 643 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 850809541127 1239011566262040 655 NB :=
  (chkN_sound [] sk_nil 2 850809541127 1239011566262040 655 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 858627086681 1250378644851600 661 NB :=
  (chkN_sound [] sk_nil 2 858627086681 1250378644851600 661 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 861232935199 1254167671048120 663 NB :=
  (chkN_sound [] sk_nil 2 861232935199 1254167671048120 663 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 869050480753 1265534749637680 669 NB :=
  (chkN_sound [] sk_nil 2 869050480753 1265534749637680 669 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 876868026307 1276901828227240 675 NB :=
  (chkN_sound [] sk_nil 2 876868026307 1276901828227240 675 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 882079723343 1284479880620280 679 NB :=
  (chkN_sound [] sk_nil 2 882079723343 1284479880620280 679 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 900320662969 1311003063995920 693 NB :=
  (chkN_sound [] sk_nil 2 900320662969 1311003063995920 693 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 908138208523 1322370142585480 699 NB :=
  (chkN_sound [] sk_nil 2 908138208523 1322370142585480 699 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 915955754077 1333737221175040 705 NB :=
  (chkN_sound [] sk_nil 2 915955754077 1333737221175040 705 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 923773299631 1345104299764600 711 NB :=
  (chkN_sound [] sk_nil 2 923773299631 1345104299764600 711 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 952437633329 1386783587926320 733 NB :=
  (chkN_sound [] sk_nil 2 952437633329 1386783587926320 733 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 955043481847 1390572614122840 735 NB :=
  (chkN_sound [] sk_nil 2 955043481847 1390572614122840 735 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 962861027401 1401939692712400 741 NB :=
  (chkN_sound [] sk_nil 2 962861027401 1401939692712400 741 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 968072724437 1409517745105440 745 NB :=
  (chkN_sound [] sk_nil 2 968072724437 1409517745105440 745 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 978496118509 1424673849891520 753 NB :=
  (chkN_sound [] sk_nil 2 978496118509 1424673849891520 753 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 986313664063 1436040928481080 759 NB :=
  (chkN_sound [] sk_nil 2 986313664063 1436040928481080 759 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 991525361099 1443618980874120 763 NB :=
  (chkN_sound [] sk_nil 2 991525361099 1443618980874120 763 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 1025401391833 1492876321428880 789 NB :=
  (chkN_sound [] sk_nil 2 1025401391833 1492876321428880 789 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 1064489119603 1549711714376680 819 NB :=
  (chkN_sound [] sk_nil 2 1064489119603 1549711714376680 819 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 1069700816639 1557289766769720 823 NB :=
  (chkN_sound [] sk_nil 2 1069700816639 1557289766769720 823 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 1072306665157 1561078792966240 825 NB :=
  (chkN_sound [] sk_nil 2 1072306665157 1561078792966240 825 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 1077518362193 1568656845359280 829 NB :=
  (chkN_sound [] sk_nil 2 1077518362193 1568656845359280 829 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 1080124210711 1572445871555800 831 NB :=
  (chkN_sound [] sk_nil 2 1080124210711 1572445871555800 831 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 1095759301819 1595180028734920 843 NB :=
  (chkN_sound [] sk_nil 2 1095759301819 1595180028734920 843 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 1108788544409 1614125159717520 853 NB :=
  (chkN_sound [] sk_nil 2 1108788544409 1614125159717520 853 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 1119211938481 1629281264503600 861 NB :=
  (chkN_sound [] sk_nil 2 1119211938481 1629281264503600 861 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 1171328908841 1705061788434000 901 NB :=
  (chkN_sound [] sk_nil 2 1171328908841 1705061788434000 901 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 1173934757359 1708850814630520 903 NB :=
  (chkN_sound [] sk_nil 2 1173934757359 1708850814630520 903 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 1181752302913 1720217893220080 909 NB :=
  (chkN_sound [] sk_nil 2 1181752302913 1720217893220080 909 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 1197387394021 1742952050399200 921 NB :=
  (chkN_sound [] sk_nil 2 1197387394021 1742952050399200 921 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 1210416636611 1761897181381800 931 NB :=
  (chkN_sound [] sk_nil 2 1210416636611 1761897181381800 931 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 1226051727719 1784631338560920 943 NB :=
  (chkN_sound [] sk_nil 2 1226051727719 1784631338560920 943 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 1228657576237 1788420364757440 945 NB :=
  (chkN_sound [] sk_nil 2 1228657576237 1788420364757440 945 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 1233869273273 1795998417150480 949 NB :=
  (chkN_sound [] sk_nil 2 1233869273273 1795998417150480 949 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 1241686818827 1807365495740040 955 NB :=
  (chkN_sound [] sk_nil 2 1241686818827 1807365495740040 955 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 1259927758453 1833888679115680 969 NB :=
  (chkN_sound [] sk_nil 2 1259927758453 1833888679115680 969 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near395 : Good 3 1302924259 1894513098260 21 NB :=
  (good_split (chkN_sound [(2, 485990748607, 708547898749240, 375), (2, 499019991197, 727493029731840, 385), (2, 517260930823, 754016213107480, 399), (2, 522472627859, 761594265500520, 403), (2, 532896021931, 776750370286600, 411), (2, 548531113039, 799484527465720, 423), (2, 569377901183, 829796737037880, 439), (2, 571983749701, 833585763234400, 441), (2, 577195446737, 841163815627440, 445), (2, 585012992291, 852530894217000, 451)] (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 sk_nil)))))))))) 3 1302924259 1894513098260 21 451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 595436386363, 867686999003080, 459), (2, 603253931917, 879054077592640, 465), (2, 624100720061, 909366287164800, 481), (2, 634524114133, 924522391950880, 489), (2, 639735811169, 932100444343920, 493), (2, 650159205241, 947256549130000, 501), (2, 663188447831, 966201680112600, 511), (2, 678823538939, 988935837291720, 523), (2, 681429387457, 992724863488240, 525), (2, 686641084493, 1000302915881280, 529)] (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 sk_nil)))))))))) 3 1302924259 1894513098260 451 529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 689246933011, 1004091942077800, 531), (2, 704882024119, 1026826099256920, 543), (2, 712699569673, 1038193177846480, 549), (2, 717911266709, 1045771230239520, 553), (2, 725728812263, 1057138308829080, 559), (2, 733546357817, 1068505387418640, 565), (2, 751787297443, 1095028570794280, 579), (2, 767422388551, 1117762727973400, 591), (2, 780451631141, 1136707858956000, 601), (2, 798692570767, 1163231042331640, 615)] (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 sk_nil)))))))))) 3 1302924259 1894513098260 529 615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 803904267803, 1170809094724680, 619), (2, 806510116321, 1174598120921200, 621), (2, 822145207429, 1197332278100320, 633), (2, 835174450019, 1216277409082920, 643), (2, 850809541127, 1239011566262040, 655), (2, 858627086681, 1250378644851600, 661), (2, 861232935199, 1254167671048120, 663), (2, 869050480753, 1265534749637680, 669), (2, 876868026307, 1276901828227240, 675), (2, 882079723343, 1284479880620280, 679)] (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 sk_nil)))))))))) 3 1302924259 1894513098260 615 679 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 900320662969, 1311003063995920, 693), (2, 908138208523, 1322370142585480, 699), (2, 915955754077, 1333737221175040, 705), (2, 923773299631, 1345104299764600, 711), (2, 952437633329, 1386783587926320, 733), (2, 955043481847, 1390572614122840, 735), (2, 962861027401, 1401939692712400, 741), (2, 968072724437, 1409517745105440, 745), (2, 978496118509, 1424673849891520, 753), (2, 986313664063, 1436040928481080, 759)] (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 sk_nil)))))))))) 3 1302924259 1894513098260 679 759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 991525361099, 1443618980874120, 763), (2, 1025401391833, 1492876321428880, 789), (2, 1064489119603, 1549711714376680, 819), (2, 1069700816639, 1557289766769720, 823), (2, 1072306665157, 1561078792966240, 825), (2, 1077518362193, 1568656845359280, 829), (2, 1080124210711, 1572445871555800, 831), (2, 1095759301819, 1595180028734920, 843), (2, 1108788544409, 1614125159717520, 853), (2, 1119211938481, 1629281264503600, 861)] (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 sk_nil)))))))))) 3 1302924259 1894513098260 759 861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1171328908841, 1705061788434000, 901), (2, 1173934757359, 1708850814630520, 903), (2, 1181752302913, 1720217893220080, 909), (2, 1197387394021, 1742952050399200, 921), (2, 1210416636611, 1761897181381800, 931), (2, 1226051727719, 1784631338560920, 943), (2, 1228657576237, 1788420364757440, 945), (2, 1233869273273, 1795998417150480, 949), (2, 1241686818827, 1807365495740040, 955), (2, 1259927758453, 1833888679115680, 969)] (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 sk_nil)))))))))) 3 1302924259 1894513098260 861 969 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1302924259 1894513098260 969 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near396 : Good 2 159299634403 231888403227024 103 NB :=
  (chkN_sound [] sk_nil 2 159299634403 231888403227024 103 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 171917427227 250075728970320 111 NB :=
  (chkN_sound [] sk_nil 2 171917427227 250075728970320 111 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 178226323639 259169391841968 115 NB :=
  (chkN_sound [] sk_nil 2 178226323639 259169391841968 115 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 200307461081 290997211892736 129 NB :=
  (chkN_sound [] sk_nil 2 200307461081 290997211892736 129 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 257087528789 372840177737568 165 NB :=
  (chkN_sound [] sk_nil 2 257087528789 372840177737568 165 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 272859769819 395574334916688 175 NB :=
  (chkN_sound [] sk_nil 2 272859769819 395574334916688 175 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 301249803673 436495817839104 193 NB :=
  (chkN_sound [] sk_nil 2 301249803673 436495817839104 193 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 304404251879 441042649274928 195 NB :=
  (chkN_sound [] sk_nil 2 304404251879 441042649274928 195 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 313867596497 454683143582400 201 NB :=
  (chkN_sound [] sk_nil 2 313867596497 454683143582400 201 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 332794285733 481964132197344 213 NB :=
  (chkN_sound [] sk_nil 2 332794285733 481964132197344 213 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 376956560617 545619772298880 241 NB :=
  (chkN_sound [] sk_nil 2 376956560617 545619772298880 241 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 380111008823 550166603734704 243 NB :=
  (chkN_sound [] sk_nil 2 380111008823 550166603734704 243 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 3 1577224103 2273415717912 25 NB :=
  (good_split (chkN_sound [(2, 159299634403, 231888403227024, 103), (2, 171917427227, 250075728970320, 111), (2, 178226323639, 259169391841968, 115), (2, 200307461081, 290997211892736, 129)] (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 sk_nil)))) 3 1577224103 2273415717912 25 135 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 257087528789, 372840177737568, 165), (2, 272859769819, 395574334916688, 175), (2, 301249803673, 436495817839104, 193), (2, 304404251879, 441042649274928, 195), (2, 313867596497, 454683143582400, 201), (2, 332794285733, 481964132197344, 213), (2, 376956560617, 545619772298880, 241), (2, 380111008823, 550166603734704, 243)] (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 sk_nil)))))))) 3 1577224103 2273415717912 135 NB (by decide +kernel) rfl (by decide)))

private theorem near409 : Good 2 121309106009 176189718138180 63 NB :=
  (chkN_sound [] sk_nil 2 121309106009 176189718138180 63 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 133241149223 193240336022520 69 NB :=
  (chkN_sound [] sk_nil 2 133241149223 193240336022520 69 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 10024904973629 14529968207105070 73 NB :=
  (chkN_sound [] sk_nil 2 10024904973629 14529968207105070 73 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 145173192437 210290953906860 75 NB :=
  (chkN_sound [] sk_nil 2 145173192437 210290953906860 75 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 157105235651 227341571791200 81 NB :=
  (chkN_sound [] sk_nil 2 157105235651 227341571791200 81 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 224720147197 323961739802460 115 NB :=
  (chkN_sound [] sk_nil 2 224720147197 323961739802460 115 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 252561581363 363746514865920 129 NB :=
  (chkN_sound [] sk_nil 2 252561581363 363746514865920 129 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 32075320833101 46198649157619230 129 NB :=
  (chkN_sound [] sk_nil 2 32075320833101 46198649157619230 129 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 260516276839 375113593455480 133 NB :=
  (chkN_sound [] sk_nil 2 260516276839 375113593455480 133 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 34127632265909 49142722512315270 133 NB :=
  (chkN_sound [] sk_nil 2 34127632265909 49142722512315270 133 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 272448320053 392164211339820 139 NB :=
  (chkN_sound [] sk_nil 2 272448320053 392164211339820 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 3 1988673869 2841769647390 31 NB :=
  (good_split (chkN_sound [(2, 121309106009, 176189718138180, 63), (2, 133241149223, 193240336022520, 69), (2, 10024904973629, 14529968207105070, 73), (2, 145173192437, 210290953906860, 75), (2, 157105235651, 227341571791200, 81)] (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 sk_nil))))) 3 1988673869 2841769647390 31 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 224720147197, 323961739802460, 115), (2, 252561581363, 363746514865920, 129), (2, 32075320833101, 46198649157619230, 129), (2, 260516276839, 375113593455480, 133), (2, 34127632265909, 49142722512315270, 133), (2, 272448320053, 392164211339820, 139)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 sk_nil)))))) 3 1988673869 2841769647390 83 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 2 99913718177 145498605946368 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 99913718177 145498605946368 49 1231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 99913718177 145498605946368 1231 NB (by decide +kernel) rfl (by decide)))

private theorem near422 : Good 2 7399992616471 10733553409501856 61 NB :=
  (chkN_sound [] sk_nil 2 7399992616471 10733553409501856 61 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 150933489161 218247908919552 73 NB :=
  (chkN_sound [] sk_nil 2 150933489161 218247908919552 73 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 10716277730431 15498632754245408 73 NB :=
  (chkN_sound [] sk_nil 2 10716277730431 15498632754245408 73 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 155185136743 224310350833984 75 NB :=
  (chkN_sound [] sk_nil 2 155185136743 224310350833984 75 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 11328514982239 16377686831838048 75 NB :=
  (chkN_sound [] sk_nil 2 11328514982239 16377686831838048 75 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 167940079489 242497676577280 81 NB :=
  (chkN_sound [] sk_nil 2 167940079489 242497676577280 81 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 14644800096199 21136703734667168 85 NB :=
  (chkN_sound [] sk_nil 2 14644800096199 21136703734667168 85 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 189198317399 272809886149440 91 NB :=
  (chkN_sound [] sk_nil 2 189198317399 272809886149440 91 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 16838650248511 24283111088257376 91 NB :=
  (chkN_sound [] sk_nil 2 16838650248511 24283111088257376 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near431 : Good 3 2125823791 3031220957216 33 NB :=
  (good_split (chkN_sound [(2, 99913718177, 145498605946368, 49), (2, 7399992616471, 10733553409501856, 61), (2, 150933489161, 218247908919552, 73), (2, 10716277730431, 15498632754245408, 73), (2, 155185136743, 224310350833984, 75), (2, 11328514982239, 16377686831838048, 75), (2, 167940079489, 242497676577280, 81), (2, 14644800096199, 21136703734667168, 85), (2, 189198317399, 272809886149440, 91), (2, 16838650248511, 24283111088257376, 91)] (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 sk_nil)))))))))) 3 2125823791 3031220957216 33 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2125823791 3031220957216 91 NB (by decide +kernel) rfl (by decide)))

private theorem near432 : Good 2 4810739239033 6960630574317066 75 NB :=
  (chkN_sound [] sk_nil 2 4810739239033 6960630574317066 75 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 5206142464159 7525006026288720 81 NB :=
  (chkN_sound [] sk_nil 2 5206142464159 7525006026288720 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near434 : Good 3 65900537521 94062575328609 33 NB :=
  (good_split (chkN_sound [(2, 4810739239033, 6960630574317066, 75), (2, 5206142464159, 7525006026288720, 81)] (sk_cons near432 (sk_cons near433 sk_nil)) 3 65900537521 94062575328609 33 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 65900537521 94062575328609 99 NB (by decide +kernel) rfl (by decide)))

private theorem near435 : Good 2 4691418806893 6813995260511742 45 NB :=
  (chkN_sound [] sk_nil 2 4691418806893 6813995260511742 45 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 119251857179 172779594561312 49 NB :=
  (chkN_sound [] sk_nil 2 119251857179 172779594561312 49 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 149699139863 215974493201640 61 NB :=
  (chkN_sound [] sk_nil 2 149699139863 215974493201640 61 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 8832249251917 12746094673783454 61 NB :=
  (chkN_sound [] sk_nil 2 8832249251917 12746094673783454 61 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 154773686977 223173642975028 63 NB :=
  (chkN_sound [] sk_nil 2 154773686977 223173642975028 63 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 169997328319 244771092295192 69 NB :=
  (chkN_sound [] sk_nil 2 169997328319 244771092295192 69 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 12790396000837 18404626395666422 73 NB :=
  (chkN_sound [] sk_nil 2 12790396000837 18404626395666422 73 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 13521130785253 19448503112807682 75 NB :=
  (chkN_sound [] sk_nil 2 13521130785253 19448503112807682 75 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 200444611003 287965990935520 81 NB :=
  (chkN_sound [] sk_nil 2 200444611003 287965990935520 81 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 17479277534173 25099835684917262 85 NB :=
  (chkN_sound [] sk_nil 2 17479277534173 25099835684917262 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near445 : Good 3 2537273557 3599574886694 39 NB :=
  (good_split (chkN_sound [(2, 4691418806893, 6813995260511742, 45), (2, 119251857179, 172779594561312, 49), (2, 149699139863, 215974493201640, 61), (2, 8832249251917, 12746094673783454, 61), (2, 154773686977, 223173642975028, 63), (2, 169997328319, 244771092295192, 69), (2, 12790396000837, 18404626395666422, 73), (2, 13521130785253, 19448503112807682, 75), (2, 200444611003, 287965990935520, 81), (2, 17479277534173, 25099835684917262, 85)] (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 sk_nil)))))))))) 3 2537273557 3599574886694 39 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2537273557 3599574886694 85 NB (by decide +kernel) rfl (by decide)))

private theorem near446 : Good 2 8415039189193 12077710452717326 75 NB :=
  (chkN_sound [] sk_nil 2 8415039189193 12077710452717326 75 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 9106686245839 13056984273207920 81 NB :=
  (chkN_sound [] sk_nil 2 9106686245839 13056984273207920 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near448 : Good 3 115274509441 163212303415099 43 NB :=
  (good_split (chkN_sound [(2, 8415039189193, 12077710452717326, 75), (2, 9106686245839, 13056984273207920, 81)] (sk_cons near446 (sk_cons near447 sk_nil)) 3 115274509441 163212303415099 43 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 115274509441 163212303415099 91 NB (by decide +kernel) rfl (by decide)))

private theorem near449 : Good 2 197564462641 283419159499696 69 NB :=
  (chkN_sound [] sk_nil 2 197564462641 283419159499696 69 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 14864514271243 21310620037087436 73 NB :=
  (chkN_sound [] sk_nil 2 14864514271243 21310620037087436 73 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 215256802579 308426732396728 75 NB :=
  (chkN_sound [] sk_nil 2 215256802579 308426732396728 75 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 15713746588267 22519319393777316 75 NB :=
  (chkN_sound [] sk_nil 2 15713746588267 22519319393777316 75 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 232949142517 333434305293760 81 NB :=
  (chkN_sound [] sk_nil 2 232949142517 333434305293760 81 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 20313754972147 29062967635167356 85 NB :=
  (chkN_sound [] sk_nil 2 20313754972147 29062967635167356 85 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 262436375747 375113593455480 91 NB :=
  (chkN_sound [] sk_nil 2 262436375747 375113593455480 91 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 23356837441483 33389277746353892 91 NB :=
  (chkN_sound [] sk_nil 2 23356837441483 33389277746353892 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near457 : Good 3 2948723323 4167928816172 45 NB :=
  (good_split (chkN_sound [(2, 197564462641, 283419159499696, 69), (2, 14864514271243, 21310620037087436, 73), (2, 215256802579, 308426732396728, 75), (2, 15713746588267, 22519319393777316, 75), (2, 232949142517, 333434305293760, 81), (2, 20313754972147, 29062967635167356, 85), (2, 262436375747, 375113593455480, 91), (2, 23356837441483, 33389277746353892, 91)] (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 sk_nil)))))))) 3 2948723323 4167928816172 45 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2948723323 4167928816172 95 NB (by decide +kernel) rfl (by decide)))

private theorem near458 : Good 3 126795102889 179315664750309 45 NB :=
  (chkN_sound [] sk_nil 3 126795102889 179315664750309 45 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 3 3223023167 4546831435824 49 NB :=
  (chkN_sound [] sk_nil 3 3223023167 4546831435824 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near460 : Good 4 68574961 94725654913 17 NB :=
  (good_split (chkN_sound [(3, 1302924259, 1894513098260, 21), (3, 1577224103, 2273415717912, 25), (3, 1988673869, 2841769647390, 31), (3, 2125823791, 3031220957216, 33), (3, 65900537521, 94062575328609, 33), (3, 2537273557, 3599574886694, 39), (3, 115274509441, 163212303415099, 43), (3, 2948723323, 4167928816172, 45), (3, 126795102889, 179315664750309, 45), (3, 3223023167, 4546831435824, 49)] (sk_cons near395 (sk_cons near408 (sk_cons near420 (sk_cons near431 (sk_cons near434 (sk_cons near445 (sk_cons near448 (sk_cons near457 (sk_cons near458 (sk_cons near459 sk_nil)))))))))) 4 68574961 94725654913 17 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 68574961 94725654913 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near461 : Good 3 336085883861 480260356235970 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 336085883861 480260356235970 31 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 336085883861 480260356235970 117 NB (by decide +kernel) rfl (by decide)))

private theorem near462 : Good 2 28381873433641 40982217065469440 81 NB :=
  (chkN_sound [] sk_nil 2 28381873433641 40982217065469440 81 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 36285686288579 52252326758473536 103 NB :=
  (chkN_sound [] sk_nil 2 36285686288579 52252326758473536 103 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 39159800054011 56350548465020480 111 NB :=
  (chkN_sound [] sk_nil 2 39159800054011 56350548465020480 111 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 40596856936727 58399659318293952 115 NB :=
  (chkN_sound [] sk_nil 2 40596856936727 58399659318293952 115 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 45626556026233 65571547304751104 129 NB :=
  (chkN_sound [] sk_nil 2 45626556026233 65571547304751104 129 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 3 359264220679 512277713318368 33 NB :=
  (chkN_sound [(2, 28381873433641, 40982217065469440, 81), (2, 36285686288579, 52252326758473536, 103), (2, 39159800054011, 56350548465020480, 111), (2, 40596856936727, 58399659318293952, 115), (2, 45626556026233, 65571547304751104, 129)] (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 sk_nil))))) 3 359264220679 512277713318368 33 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 43308722344433 62049638025687324 103 NB :=
  (chkN_sound [] sk_nil 2 43308722344433 62049638025687324 103 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 3 428799231133 608329784565562 39 NB :=
  (chkN_sound [(2, 43308722344433, 62049638025687324, 103)] (sk_cons near468 sk_nil) 3 428799231133 608329784565562 39 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 3 498334241587 704381855812756 45 NB :=
  (chkN_sound [] sk_nil 3 498334241587 704381855812756 45 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 3 706939272949 992538069554338 63 NB :=
  (chkN_sound [] sk_nil 3 706939272949 992538069554338 63 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 4 11589168409 16008678541199 17 NB :=
  (chkN_sound [(3, 336085883861, 480260356235970, 31), (3, 359264220679, 512277713318368, 33), (3, 428799231133, 608329784565562, 39), (3, 498334241587, 704381855812756, 45), (3, 706939272949, 992538069554338, 63)] (sk_cons near461 (sk_cons near467 (sk_cons near469 (sk_cons near470 (sk_cons near471 sk_nil))))) 4 11589168409 16008678541199 17 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 4 1958569461121 2705466716323533 17 NB :=
  (chkN_sound [] sk_nil 4 1958569461121 2705466716323533 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near474 : Good 2 194506587457 283260545595648 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 194506587457 283260545595648 49 1397 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 194506587457 283260545595648 1397 NB (by decide +kernel) rfl (by decide)))

private theorem near475 : Good 2 6956097967 10040249733120 81 NB :=
  (chkN_sound [] sk_nil 2 6956097967 10040249733120 81 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 43413007412047 62671238834135040 81 NB :=
  (chkN_sound [] sk_nil 2 43413007412047 62671238834135040 81 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 606589353097 875133267363072 85 NB :=
  (chkN_sound [] sk_nil 2 606589353097 875133267363072 85 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 697458886033 1005405507650304 91 NB :=
  (chkN_sound [] sk_nil 2 697458886033 1005405507650304 91 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 898217156473 1293058662504192 103 NB :=
  (chkN_sound [] sk_nil 2 898217156473 1293058662504192 103 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 9597654157 13805343383040 111 NB :=
  (chkN_sound [] sk_nil 2 9597654157 13805343383040 111 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 3 88051873 125503121664 33 NB :=
  (chkN_sound [(2, 194506587457, 283260545595648, 49), (2, 6956097967, 10040249733120, 81), (2, 43413007412047, 62671238834135040, 81), (2, 606589353097, 875133267363072, 85), (2, 697458886033, 1005405507650304, 91), (2, 898217156473, 1293058662504192, 103), (2, 9597654157, 13805343383040, 111)] (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 sk_nil))))))) 3 88051873 125503121664 33 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 8302439509 11922796558080 81 NB :=
  (chkN_sound [] sk_nil 2 8302439509 11922796558080 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near483 : Good 3 105094171 149034956976 39 NB :=
  (good_split (chkN_sound [(2, 8302439509, 11922796558080, 81)] (sk_cons near482 sk_nil) 3 105094171 149034956976 39 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 105094171 149034956976 81 NB (by decide +kernel) rfl (by decide)))

private theorem near484 : Good 3 4774683823 6757558707096 43 NB :=
  (chkN_sound [] sk_nil 3 4774683823 6757558707096 43 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 4 2840383 3921972552 17 NB :=
  (chkN_sound [(3, 88051873, 125503121664, 33), (3, 105094171, 149034956976, 39), (3, 4774683823, 6757558707096, 43)] (sk_cons near481 (sk_cons near483 (sk_cons near484 sk_nil))) 4 2840383 3921972552 17 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 1203421990589 1750619383666560 111 NB :=
  (chkN_sound [] sk_nil 2 1203421990589 1750619383666560 111 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 1799612701523 2610014353830144 165 NB :=
  (chkN_sound [] sk_nil 2 1799612701523 2610014353830144 165 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 2130829763153 3087456003921024 195 NB :=
  (chkN_sound [] sk_nil 2 2130829763153 3087456003921024 195 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 2197073175479 3182944333939200 201 NB :=
  (chkN_sound [] sk_nil 2 2197073175479 3182944333939200 201 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 2329560000131 3373920993975552 213 NB :=
  (chkN_sound [] sk_nil 2 2329560000131 3373920993975552 213 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 2660777061761 3851362644066432 243 NB :=
  (chkN_sound [] sk_nil 2 2660777061761 3851362644066432 243 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 3 11040568721 15914721669696 25 NB :=
  (chkN_sound [(2, 1203421990589, 1750619383666560, 111), (2, 1799612701523, 2610014353830144, 165), (2, 2130829763153, 3087456003921024, 195), (2, 2197073175479, 3182944333939200, 201), (2, 2329560000131, 3373920993975552, 213), (2, 2660777061761, 3851362644066432, 243)] (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 sk_nil)))))) 3 11040568721 15914721669696 25 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 1099736649557 1591472166969600 81 NB :=
  (chkN_sound [] sk_nil 2 1099736649557 1591472166969600 81 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 95899819984787 138716692753487760 85 NB :=
  (chkN_sound [] sk_nil 2 95899819984787 138716692753487760 85 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 110266000014443 159366044119918320 91 NB :=
  (chkN_sound [] sk_nil 2 110266000014443 159366044119918320 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near496 : Good 3 13920717083 19893402087120 31 NB :=
  (good_split (chkN_sound [(2, 1099736649557, 1591472166969600, 81), (2, 95899819984787, 138716692753487760, 85), (2, 110266000014443, 159366044119918320, 91)] (sk_cons near493 (sk_cons near494 (sk_cons near495 sk_nil))) 3 13920717083 19893402087120 31 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13920717083 19893402087120 103 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near497 : Good 2 699396027239 1018542186860544 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 699396027239 1018542186860544 49 1397 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 699396027239 1018542186860544 1397 NB (by decide +kernel) rfl (by decide)))

private theorem near498 : Good 2 1175580556423 1697570311434240 81 NB :=
  (chkN_sound [] sk_nil 2 1175580556423 1697570311434240 81 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 102513600673393 147964472270386944 85 NB :=
  (chkN_sound [] sk_nil 2 102513600673393 147964472270386944 85 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 1502957420237 2164402147078656 103 NB :=
  (chkN_sound [] sk_nil 2 1502957420237 2164402147078656 103 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 1622003552533 2334159178222080 111 NB :=
  (chkN_sound [] sk_nil 2 1622003552533 2334159178222080 111 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 1681526618681 2419037693793792 115 NB :=
  (chkN_sound [] sk_nil 2 1681526618681 2419037693793792 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near503 : Good 3 14880766537 21219628892928 33 NB :=
  (good_split (chkN_sound [(2, 699396027239, 1018542186860544, 49), (2, 1175580556423, 1697570311434240, 81), (2, 102513600673393, 147964472270386944, 85), (2, 1502957420237, 2164402147078656, 103), (2, 1622003552533, 2334159178222080, 111), (2, 1681526618681, 2419037693793792, 115)] (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 sk_nil)))))) 3 14880766537 21219628892928 33 119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14880766537 21219628892928 119 NB (by decide +kernel) rfl (by decide)))

private theorem near504 : Good 2 1403112277021 2015864744828160 81 NB :=
  (chkN_sound [] sk_nil 2 1403112277021 2015864744828160 81 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 122354942739211 175707810821084496 85 NB :=
  (chkN_sound [] sk_nil 2 122354942739211 175707810821084496 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near506 : Good 3 17760914899 25198309310352 39 NB :=
  (good_split (chkN_sound [(2, 1403112277021, 2015864744828160, 81), (2, 122354942739211, 175707810821084496, 85)] (sk_cons near504 (sk_cons near505 sk_nil)) 3 17760914899 25198309310352 39 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17760914899 25198309310352 91 NB (by decide +kernel) rfl (by decide)))

private theorem near507 : Good 3 806921566087 1142544393203592 43 NB :=
  (chkN_sound [] sk_nil 3 806921566087 1142544393203592 43 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 3 1060374621943 1496646950354328 49 NB :=
  (chkN_sound [] sk_nil 3 1060374621943 1496646950354328 49 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 3 28321458893 39786804174240 61 NB :=
  (chkN_sound [] sk_nil 3 28321458893 39786804174240 61 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 3 29281508347 41113030980048 63 NB :=
  (chkN_sound [] sk_nil 3 29281508347 41113030980048 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near511 : Good 4 480024727 663113402904 17 NB :=
  (good_split (chkN_sound [(3, 11040568721, 15914721669696, 25), (3, 13920717083, 19893402087120, 31), (3, 14880766537, 21219628892928, 33), (3, 17760914899, 25198309310352, 39), (3, 806921566087, 1142544393203592, 43), (3, 1060374621943, 1496646950354328, 49), (3, 28321458893, 39786804174240, 61), (3, 29281508347, 41113030980048, 63)] (sk_cons near492 (sk_cons near496 (sk_cons near503 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 sk_nil)))))))) 4 480024727 663113402904 17 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 480024727 663113402904 73 NB (by decide +kernel) rfl (by decide)))

private theorem near512 : Good 4 81124178863 112066465132392 17 NB :=
  (chkN_sound [] sk_nil 4 81124178863 112066465132392 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near513 : Good 2 125042180809 182294612343120 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 125042180809 182294612343120 333 2053 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 125042180809 182294612343120 2053 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near514 : Good 2 131086515833 191079894865680 349 NB :=
  (good_split (chkN_sound [] sk_nil 2 131086515833 191079894865680 349 2069 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 131086515833 191079894865680 2069 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near515 : Good 2 133353141467 194374375811640 355 NB :=
  (good_split (chkN_sound [] sk_nil 2 133353141467 194374375811640 355 2075 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 133353141467 194374375811640 2075 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 2 136375308979 198767017072920 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 136375308979 198767017072920 363 2083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 136375308979 198767017072920 2083 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near517 : Good 2 138641934613 202061498018880 369 NB :=
  (good_split (chkN_sound [] sk_nil 2 138641934613 202061498018880 369 2089 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 138641934613 202061498018880 2089 3125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 138641934613 202061498018880 3125 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near518 : Good 2 140908560247 205355978964840 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 140908560247 205355978964840 375 2095 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 140908560247 205355978964840 2095 2995 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 140908560247 205355978964840 2995 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near519 : Good 2 144686269637 210846780541440 385 NB :=
  (good_split (chkN_sound [] sk_nil 2 144686269637 210846780541440 385 2049 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 144686269637 210846780541440 2049 3045 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 144686269637 210846780541440 3045 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near520 : Good 2 149975062783 218533902748680 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 149975062783 218533902748680 399 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 149975062783 218533902748680 1879 2651 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 149975062783 218533902748680 2651 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near521 : Good 2 151486146539 220730223379320 403 NB :=
  (good_split (chkN_sound [] sk_nil 2 151486146539 220730223379320 403 1895 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 151486146539 220730223379320 1895 2895 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 151486146539 220730223379320 2895 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near522 : Good 2 154508314051 225122864640600 411 NB :=
  (good_split (chkN_sound [] sk_nil 2 154508314051 225122864640600 411 1761 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 154508314051 225122864640600 1761 2541 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 154508314051 225122864640600 2541 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near523 : Good 2 159041565319 231711826532520 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 159041565319 231711826532520 423 1675 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 159041565319 231711826532520 1675 2425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 159041565319 231711826532520 2425 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near524 : Good 2 165085900343 240497109055080 439 NB :=
  (good_split (chkN_sound [] sk_nil 2 165085900343 240497109055080 439 1761 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 165085900343 240497109055080 1761 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near525 : Good 2 165841442221 241595269370400 441 NB :=
  (good_split (chkN_sound [] sk_nil 2 165841442221 241595269370400 441 1597 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 165841442221 241595269370400 1597 2357 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 165841442221 241595269370400 2357 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near526 : Good 2 167352525977 243791590001040 445 NB :=
  (good_split (chkN_sound [] sk_nil 2 167352525977 243791590001040 445 1725 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 167352525977 243791590001040 1725 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near527 : Good 2 172641319123 251478712208280 459 NB :=
  (good_split (chkN_sound [] sk_nil 2 172641319123 251478712208280 459 1545 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 172641319123 251478712208280 1545 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near528 : Good 2 174907944757 254773193154240 465 NB :=
  (good_split (chkN_sound [] sk_nil 2 174907944757 254773193154240 465 1537 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 174907944757 254773193154240 1537 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near529 : Good 2 180952279781 263558475676800 481 NB :=
  (good_split (chkN_sound [] sk_nil 2 180952279781 263558475676800 481 1659 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 180952279781 263558475676800 1659 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near530 : Good 2 183974447293 267951116938080 489 NB :=
  (good_split (chkN_sound [] sk_nil 2 183974447293 267951116938080 489 1501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 183974447293 267951116938080 1501 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near531 : Good 2 185485531049 270147437568720 493 NB :=
  (good_split (chkN_sound [] sk_nil 2 185485531049 270147437568720 493 1659 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 185485531049 270147437568720 1659 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near532 : Good 2 188507698561 274540078830000 501 NB :=
  (good_split (chkN_sound [] sk_nil 2 188507698561 274540078830000 501 1489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 188507698561 274540078830000 1489 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near533 : Good 2 192285407951 280030880406600 511 NB :=
  (good_split (chkN_sound [] sk_nil 2 192285407951 280030880406600 511 1667 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 192285407951 280030880406600 1667 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near534 : Good 2 197574201097 287718002613840 525 NB :=
  (good_split (chkN_sound [] sk_nil 2 197574201097 287718002613840 525 1455 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 197574201097 287718002613840 1455 NB (by decide +kernel) rfl (by decide)))

private theorem near535 : Good 2 199085284853 289914323244480 529 NB :=
  (chkN_sound [] sk_nil 2 199085284853 289914323244480 529 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near536 : Good 2 199840826731 291012483559800 531 NB :=
  (good_split (chkN_sound [] sk_nil 2 199840826731 291012483559800 531 1471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 199840826731 291012483559800 1471 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near537 : Good 2 204374077999 297601445451720 543 NB :=
  (good_split (chkN_sound [] sk_nil 2 204374077999 297601445451720 543 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 204374077999 297601445451720 1449 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near538 : Good 2 206640703633 300895926397680 549 NB :=
  (good_split (chkN_sound [] sk_nil 2 206640703633 300895926397680 549 1441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 206640703633 300895926397680 1441 NB (by decide +kernel) rfl (by decide)))

private theorem near539 : Good 2 212685038657 309681208920240 565 NB :=
  (chkN_sound [] sk_nil 2 212685038657 309681208920240 565 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 217973831803 317368331127480 579 NB :=
  (chkN_sound [] sk_nil 2 217973831803 317368331127480 579 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 222507083071 323957293019400 591 NB :=
  (chkN_sound [] sk_nil 2 222507083071 323957293019400 591 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 226284792461 329448094596000 601 NB :=
  (chkN_sound [] sk_nil 2 226284792461 329448094596000 601 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 231573585607 337135216803240 615 NB :=
  (chkN_sound [] sk_nil 2 231573585607 337135216803240 615 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 233084669363 339331537433880 619 NB :=
  (chkN_sound [] sk_nil 2 233084669363 339331537433880 619 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 233840211241 340429697749200 621 NB :=
  (chkN_sound [] sk_nil 2 233840211241 340429697749200 621 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 238373462509 347018659641120 633 NB :=
  (chkN_sound [] sk_nil 2 238373462509 347018659641120 633 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 242151171899 352509461217720 643 NB :=
  (chkN_sound [] sk_nil 2 242151171899 352509461217720 643 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 246684423167 359098423109640 655 NB :=
  (chkN_sound [] sk_nil 2 246684423167 359098423109640 655 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 248951048801 362392904055600 661 NB :=
  (chkN_sound [] sk_nil 2 248951048801 362392904055600 661 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 249706590679 363491064370920 663 NB :=
  (chkN_sound [] sk_nil 2 249706590679 363491064370920 663 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 254239841947 370080026262840 675 NB :=
  (chkN_sound [] sk_nil 2 254239841947 370080026262840 675 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 255750925703 372276346893480 679 NB :=
  (chkN_sound [] sk_nil 2 255750925703 372276346893480 679 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 261039718849 379963469100720 693 NB :=
  (chkN_sound [] sk_nil 2 261039718849 379963469100720 693 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 263306344483 383257950046680 699 NB :=
  (chkN_sound [] sk_nil 2 263306344483 383257950046680 699 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 265572970117 386552430992640 705 NB :=
  (chkN_sound [] sk_nil 2 265572970117 386552430992640 705 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 267839595751 389846911938600 711 NB :=
  (chkN_sound [] sk_nil 2 267839595751 389846911938600 711 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 276906098287 403024835722440 735 NB :=
  (chkN_sound [] sk_nil 2 276906098287 403024835722440 735 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 2 279172723921 406319316668400 741 NB :=
  (chkN_sound [] sk_nil 2 279172723921 406319316668400 741 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 2 283705975189 412908278560320 753 NB :=
  (chkN_sound [] sk_nil 2 283705975189 412908278560320 753 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 285972600823 416202759506280 759 NB :=
  (chkN_sound [] sk_nil 2 285972600823 416202759506280 759 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 2 287483684579 418399080136920 763 NB :=
  (chkN_sound [] sk_nil 2 287483684579 418399080136920 763 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 2 297305728993 432675164236080 789 NB :=
  (chkN_sound [] sk_nil 2 297305728993 432675164236080 789 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 2 310905482797 452442049911840 825 NB :=
  (chkN_sound [] sk_nil 2 310905482797 452442049911840 825 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 2 313172108431 455736530857800 831 NB :=
  (chkN_sound [] sk_nil 2 313172108431 455736530857800 831 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 2 321483069089 467816294326320 853 NB :=
  (chkN_sound [] sk_nil 2 321483069089 467816294326320 853 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 324505236601 472208935587600 861 NB :=
  (chkN_sound [] sk_nil 2 324505236601 472208935587600 861 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 331305113503 482092378425480 879 NB :=
  (chkN_sound [] sk_nil 2 331305113503 482092378425480 879 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 335082822893 487583180002080 889 NB :=
  (chkN_sound [] sk_nil 2 335082822893 487583180002080 889 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 337349448527 490877660948040 895 NB :=
  (chkN_sound [] sk_nil 2 337349448527 490877660948040 895 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 340371616039 495270302209320 903 NB :=
  (chkN_sound [] sk_nil 2 340371616039 495270302209320 903 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 342638241673 498564783155280 909 NB :=
  (chkN_sound [] sk_nil 2 342638241673 498564783155280 909 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 347171492941 505153745047200 921 NB :=
  (chkN_sound [] sk_nil 2 347171492941 505153745047200 921 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near573 : Good 3 377770939 549080157660 21 NB :=
  (good_split (chkN_sound [(2, 125042180809, 182294612343120, 333), (2, 131086515833, 191079894865680, 349), (2, 133353141467, 194374375811640, 355), (2, 136375308979, 198767017072920, 363), (2, 138641934613, 202061498018880, 369), (2, 140908560247, 205355978964840, 375), (2, 144686269637, 210846780541440, 385), (2, 149975062783, 218533902748680, 399), (2, 151486146539, 220730223379320, 403), (2, 154508314051, 225122864640600, 411)] (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 sk_nil)))))))))) 3 377770939 549080157660 21 411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 159041565319, 231711826532520, 423), (2, 165085900343, 240497109055080, 439), (2, 165841442221, 241595269370400, 441), (2, 167352525977, 243791590001040, 445), (2, 172641319123, 251478712208280, 459), (2, 174907944757, 254773193154240, 465), (2, 180952279781, 263558475676800, 481), (2, 183974447293, 267951116938080, 489), (2, 185485531049, 270147437568720, 493), (2, 188507698561, 274540078830000, 501)] (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 sk_nil)))))))))) 3 377770939 549080157660 411 501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 192285407951, 280030880406600, 511), (2, 197574201097, 287718002613840, 525), (2, 199085284853, 289914323244480, 529), (2, 199840826731, 291012483559800, 531), (2, 204374077999, 297601445451720, 543), (2, 206640703633, 300895926397680, 549), (2, 212685038657, 309681208920240, 565), (2, 217973831803, 317368331127480, 579), (2, 222507083071, 323957293019400, 591), (2, 226284792461, 329448094596000, 601)] (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 (sk_cons near541 (sk_cons near542 sk_nil)))))))))) 3 377770939 549080157660 501 601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 231573585607, 337135216803240, 615), (2, 233084669363, 339331537433880, 619), (2, 233840211241, 340429697749200, 621), (2, 238373462509, 347018659641120, 633), (2, 242151171899, 352509461217720, 643), (2, 246684423167, 359098423109640, 655), (2, 248951048801, 362392904055600, 661), (2, 249706590679, 363491064370920, 663), (2, 254239841947, 370080026262840, 675), (2, 255750925703, 372276346893480, 679)] (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 sk_nil)))))))))) 3 377770939 549080157660 601 679 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 261039718849, 379963469100720, 693), (2, 263306344483, 383257950046680, 699), (2, 265572970117, 386552430992640, 705), (2, 267839595751, 389846911938600, 711), (2, 276906098287, 403024835722440, 735), (2, 279172723921, 406319316668400, 741), (2, 283705975189, 412908278560320, 753), (2, 285972600823, 416202759506280, 759), (2, 287483684579, 418399080136920, 763), (2, 297305728993, 432675164236080, 789)] (sk_cons near553 (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 sk_nil)))))))))) 3 377770939 549080157660 679 789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 310905482797, 452442049911840, 825), (2, 313172108431, 455736530857800, 831), (2, 321483069089, 467816294326320, 853), (2, 324505236601, 472208935587600, 861), (2, 331305113503, 482092378425480, 879), (2, 335082822893, 487583180002080, 889), (2, 337349448527, 490877660948040, 895), (2, 340371616039, 495270302209320, 903), (2, 342638241673, 498564783155280, 909), (2, 347171492941, 505153745047200, 921)] (sk_cons near563 (sk_cons near564 (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 sk_nil)))))))))) 3 377770939 549080157660 789 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 377770939 549080157660 921 NB (by decide +kernel) rfl (by decide))))))))

private theorem near574 : Good 2 49845881267 72478580811120 111 NB :=
  (chkN_sound [] sk_nil 2 49845881267 72478580811120 111 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 7847753838743 11394291799697256 133 NB :=
  (chkN_sound [] sk_nil 2 7847753838743 11394291799697256 133 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 2 13686581471927 19834751983246776 175 NB :=
  (chkN_sound [] sk_nil 2 13686581471927 19834751983246776 175 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 88259220959 127825860703248 195 NB :=
  (chkN_sound [] sk_nil 2 88259220959 127825860703248 195 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 91003030937 131779237838400 201 NB :=
  (chkN_sound [] sk_nil 2 91003030937 131779237838400 201 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 96490650893 139685992108704 213 NB :=
  (chkN_sound [] sk_nil 2 96490650893 139685992108704 213 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 110209700783 159452877784464 243 NB :=
  (chkN_sound [] sk_nil 2 110209700783 159452877784464 243 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near581 : Good 3 457301663 658896189192 25 NB :=
  (good_split (chkN_sound [(2, 49845881267, 72478580811120, 111), (2, 7847753838743, 11394291799697256, 133)] (sk_cons near574 (sk_cons near575 sk_nil)) 3 457301663 658896189192 25 143 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 13686581471927, 19834751983246776, 175), (2, 88259220959, 127825860703248, 195), (2, 91003030937, 131779237838400, 201), (2, 96490650893, 139685992108704, 213), (2, 110209700783, 159452877784464, 243)] (sk_cons near576 (sk_cons near577 (sk_cons near578 (sk_cons near579 (sk_cons near580 sk_nil))))) 3 457301663 658896189192 143 243 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 457301663 658896189192 243 NB (by decide +kernel) rfl (by decide))))

private theorem near582 : Good 2 28969066217 42169356108288 49 NB :=
  (chkN_sound [] sk_nil 2 28969066217 42169356108288 49 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 1361546112199 1982838265341792 49 NB :=
  (chkN_sound [] sk_nil 2 1361546112199 1982838265341792 49 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 3107086442551 4491914953784928 73 NB :=
  (chkN_sound [] sk_nil 2 3107086442551 4491914953784928 73 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 44994507103 65011090666944 75 NB :=
  (chkN_sound [] sk_nil 2 44994507103 65011090666944 75 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 3284599018519 4746688146939168 75 NB :=
  (chkN_sound [] sk_nil 2 3284599018519 4746688146939168 75 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 48692685769 70282260180480 81 NB :=
  (chkN_sound [] sk_nil 2 48692685769 70282260180480 81 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 4246125471679 6125977502981088 85 NB :=
  (chkN_sound [] sk_nil 2 4246125471679 6125977502981088 85 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 4882212202231 7037889828822816 91 NB :=
  (chkN_sound [] sk_nil 2 4882212202231 7037889828822816 91 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 5799360511399 8352168094197792 99 NB :=
  (chkN_sound [] sk_nil 2 5799360511399 8352168094197792 99 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 62252674211 89609881730112 103 NB :=
  (chkN_sound [] sk_nil 2 62252674211 89609881730112 103 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 6287520095311 9051476582993568 103 NB :=
  (chkN_sound [] sk_nil 2 6287520095311 9051476582993568 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near593 : Good 3 616363111 878528252256 33 NB :=
  (good_split (chkN_sound [(2, 28969066217, 42169356108288, 49), (2, 1361546112199, 1982838265341792, 49), (2, 3107086442551, 4491914953784928, 73), (2, 44994507103, 65011090666944, 75), (2, 3284599018519, 4746688146939168, 75), (2, 48692685769, 70282260180480, 81), (2, 4246125471679, 6125977502981088, 85), (2, 4882212202231, 7037889828822816, 91), (2, 5799360511399, 8352168094197792, 99), (2, 62252674211, 89609881730112, 103), (2, 6287520095311, 9051476582993568, 103)] (sk_cons near582 (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 sk_nil))))))))))) 3 616363111 878528252256 33 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 616363111 878528252256 103 NB (by decide +kernel) rfl (by decide)))

private theorem near594 : Good 3 19107256441 27261829827819 33 NB :=
  (chkN_sound [] sk_nil 3 19107256441 27261829827819 33 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 1236643110157 1797523712131542 43 NB :=
  (chkN_sound [] sk_nil 2 1236643110157 1797523712131542 43 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 34575982259 50076110378592 49 NB :=
  (chkN_sound [] sk_nil 2 34575982259 50076110378592 49 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 2560829664757 3694156392720714 61 NB :=
  (chkN_sound [] sk_nil 2 2560829664757 3694156392720714 61 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 151088950220663 217956270422821680 61 NB :=
  (chkN_sound [] sk_nil 2 151088950220663 217956270422821680 61 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 49289166199 70941156369672 69 NB :=
  (chkN_sound [] sk_nil 2 49289166199 70941156369672 69 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 2 3708458012077 5334149007619602 73 NB :=
  (chkN_sound [] sk_nil 2 3708458012077 5334149007619602 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near601 : Good 3 735659197 1043252299554 39 NB :=
  (good_split (chkN_sound [(2, 1236643110157, 1797523712131542, 43), (2, 34575982259, 50076110378592, 49), (2, 2560829664757, 3694156392720714, 61), (2, 151088950220663, 217956270422821680, 61), (2, 49289166199, 70941156369672, 69), (2, 3708458012077, 5334149007619602, 73)] (sk_cons near595 (sk_cons near596 (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 sk_nil)))))) 3 735659197 1043252299554 39 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 735659197 1043252299554 73 NB (by decide +kernel) rfl (by decide)))

private theorem near602 : Good 3 1007117440693 1429255650388980 39 NB :=
  (chkN_sound [] sk_nil 3 1007117440693 1429255650388980 39 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 3 33422786761 47303255582409 43 NB :=
  (chkN_sound [] sk_nil 3 33422786761 47303255582409 43 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 2 6772100796643 9677098514631372 91 NB :=
  (chkN_sound [] sk_nil 2 6772100796643 9677098514631372 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near605 : Good 3 854955283 1207976346852 45 NB :=
  (good_split (chkN_sound [(2, 6772100796643, 9677098514631372, 91)] (sk_cons near604 sk_nil) 3 854955283 1207976346852 45 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 854955283 1207976346852 93 NB (by decide +kernel) rfl (by decide)))

private theorem near606 : Good 3 36763077169 51970436922519 45 NB :=
  (chkN_sound [] sk_nil 3 36763077169 51970436922519 45 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 3 1580812318267 2234756241676200 45 NB :=
  (chkN_sound [] sk_nil 3 1580812318267 2234756241676200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near608 : Good 4 19882681 27454007883 17 NB :=
  (good_split (chkN_sound [(3, 377770939, 549080157660, 21), (3, 457301663, 658896189192, 25), (3, 616363111, 878528252256, 33), (3, 19107256441, 27261829827819, 33), (3, 735659197, 1043252299554, 39), (3, 1007117440693, 1429255650388980, 39), (3, 33422786761, 47303255582409, 43), (3, 854955283, 1207976346852, 45), (3, 36763077169, 51970436922519, 45), (3, 1580812318267, 2234756241676200, 45)] (sk_cons near573 (sk_cons near581 (sk_cons near593 (sk_cons near594 (sk_cons near601 (sk_cons near602 (sk_cons near603 (sk_cons near605 (sk_cons near606 (sk_cons near607 sk_nil)))))))))) 4 19882681 27454007883 17 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 19882681 27454007883 45 NB (by decide +kernel) rfl (by decide)))

private theorem near609 : Good 2 11515313176003 16710579499827600 151 NB :=
  (chkN_sound [] sk_nil 2 11515313176003 16710579499827600 151 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 11669881138097 16933387226491968 153 NB :=
  (chkN_sound [] sk_nil 2 11669881138097 16933387226491968 153 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 12133585024379 17601810406485072 159 NB :=
  (chkN_sound [] sk_nil 2 12133585024379 17601810406485072 159 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 12597288910661 18270233586478176 165 NB :=
  (chkN_sound [] sk_nil 2 12597288910661 18270233586478176 165 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 2 13370128721131 19384272219800016 175 NB :=
  (chkN_sound [] sk_nil 2 13370128721131 19384272219800016 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near614 : Good 3 77283981047 111403863332184 25 NB :=
  (good_split (chkN_sound [(2, 11515313176003, 16710579499827600, 151), (2, 11669881138097, 16933387226491968, 153), (2, 12133585024379, 17601810406485072, 159), (2, 12597288910661, 18270233586478176, 165), (2, 13370128721131, 19384272219800016, 175)] (sk_cons near609 (sk_cons near610 (sk_cons near611 (sk_cons near612 (sk_cons near613 sk_nil))))) 3 77283981047 111403863332184 25 177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 77283981047 111403863332184 177 NB (by decide +kernel) rfl (by decide)))

private theorem near615 : Good 2 7395740968889 10694770879889664 73 NB :=
  (chkN_sound [] sk_nil 2 7395740968889 10694770879889664 73 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 2 7604071700407 10991847848775488 75 NB :=
  (chkN_sound [] sk_nil 2 7604071700407 10991847848775488 75 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 2 8229063894961 11883078755432960 81 NB :=
  (chkN_sound [] sk_nil 2 8229063894961 11883078755432960 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near618 : Good 3 104165365759 148538484442912 33 NB :=
  (good_split (chkN_sound [(2, 7395740968889, 10694770879889664, 73), (2, 7604071700407, 10991847848775488, 75), (2, 8229063894961, 11883078755432960, 81)] (sk_cons near615 (sk_cons near616 (sk_cons near617 sk_nil))) 3 104165365759 148538484442912 33 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 104165365759 148538484442912 91 NB (by decide +kernel) rfl (by decide)))

private theorem near619 : Good 2 7583910661873 10936145917109396 63 NB :=
  (chkN_sound [] sk_nil 2 7583910661873 10936145917109396 63 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 8329869087631 11994482618765144 69 NB :=
  (chkN_sound [] sk_nil 2 8329869087631 11994482618765144 69 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 8827174704803 12700040419868976 73 NB :=
  (chkN_sound [] sk_nil 2 8827174704803 12700040419868976 73 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 9821785939147 14111156022076640 81 NB :=
  (chkN_sound [] sk_nil 2 9821785939147 14111156022076640 81 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 12556966833593 17991723928147716 103 NB :=
  (chkN_sound [] sk_nil 2 12556966833593 17991723928147716 103 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 3 124326404293 176389450275958 39 NB :=
  (chkN_sound [(2, 7583910661873, 10936145917109396, 63), (2, 8329869087631, 11994482618765144, 69), (2, 8827174704803, 12700040419868976, 73), (2, 9821785939147, 14111156022076640, 81), (2, 12556966833593, 17991723928147716, 103)] (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 (sk_cons near623 sk_nil))))) 3 124326404293 176389450275958 39 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 3 144487442827 204240416109004 45 NB :=
  (chkN_sound [] sk_nil 3 144487442827 204240416109004 45 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 4 3360173089 4641827638841 17 NB :=
  (chkN_sound [(3, 77283981047, 111403863332184, 25), (3, 104165365759, 148538484442912, 33), (3, 124326404293, 176389450275958, 39), (3, 144487442827, 204240416109004, 45)] (sk_cons near614 (sk_cons near618 (sk_cons near624 (sk_cons near625 sk_nil)))) 4 3360173089 4641827638841 17 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 4 567869252041 784470971270743 17 NB :=
  (chkN_sound [] sk_nil 4 567869252041 784470971270743 17 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 2 875295265663 1276063614528000 333 NB :=
  (chkN_sound [] sk_nil 2 875295265663 1276063614528000 333 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 2 917605610831 1337560656192000 349 NB :=
  (chkN_sound [] sk_nil 2 917605610831 1337560656192000 349 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 2 954627162853 1391370567648000 363 NB :=
  (chkN_sound [] sk_nil 2 954627162853 1391370567648000 363 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 970493542291 1414431958272000 369 NB :=
  (chkN_sound [] sk_nil 2 970493542291 1414431958272000 369 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 986359921729 1437493348896000 375 NB :=
  (chkN_sound [] sk_nil 2 986359921729 1437493348896000 375 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 2 1012803887459 1475928999936000 385 NB :=
  (chkN_sound [] sk_nil 2 1012803887459 1475928999936000 385 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 2 1049825439481 1529738911392000 399 NB :=
  (chkN_sound [] sk_nil 2 1049825439481 1529738911392000 399 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 2 1060403025773 1545113171808000 403 NB :=
  (chkN_sound [] sk_nil 2 1060403025773 1545113171808000 403 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 2 1081558198357 1575861692640000 411 NB :=
  (chkN_sound [] sk_nil 2 1081558198357 1575861692640000 411 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 1113290957233 1621984473888000 423 NB :=
  (chkN_sound [] sk_nil 2 1113290957233 1621984473888000 423 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 2 1171467681839 1706542906176000 445 NB :=
  (chkN_sound [] sk_nil 2 1171467681839 1706542906176000 445 NB (by decide +kernel) rfl (by decide))

private theorem near639 : Good 2 1208489233861 1760352817632000 459 NB :=
  (chkN_sound [] sk_nil 2 1208489233861 1760352817632000 459 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 2 1224355613299 1783414208256000 465 NB :=
  (chkN_sound [] sk_nil 2 1224355613299 1783414208256000 465 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 2 1266665958467 1844911249920000 481 NB :=
  (chkN_sound [] sk_nil 2 1266665958467 1844911249920000 481 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 2 1287821131051 1875659770752000 489 NB :=
  (chkN_sound [] sk_nil 2 1287821131051 1875659770752000 489 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 2 1298398717343 1891034031168000 493 NB :=
  (chkN_sound [] sk_nil 2 1298398717343 1891034031168000 493 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 2 1319553889927 1921782552000000 501 NB :=
  (chkN_sound [] sk_nil 2 1319553889927 1921782552000000 501 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 2 1345997855657 1960218203040000 511 NB :=
  (chkN_sound [] sk_nil 2 1345997855657 1960218203040000 511 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 2 1383019407679 2014028114496000 525 NB :=
  (chkN_sound [] sk_nil 2 1383019407679 2014028114496000 525 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 2 1393596993971 2029402374912000 529 NB :=
  (chkN_sound [] sk_nil 2 1393596993971 2029402374912000 529 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 2 1446484925431 2106273676992000 549 NB :=
  (chkN_sound [] sk_nil 2 1446484925431 2106273676992000 549 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 1457062511723 2121647937408000 553 NB :=
  (chkN_sound [] sk_nil 2 1457062511723 2121647937408000 553 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 1488795270599 2167770718656000 565 NB :=
  (chkN_sound [] sk_nil 2 1488795270599 2167770718656000 565 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 1525816822621 2221580630112000 579 NB :=
  (chkN_sound [] sk_nil 2 1525816822621 2221580630112000 579 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 1557549581497 2267703411360000 591 NB :=
  (chkN_sound [] sk_nil 2 1557549581497 2267703411360000 591 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 2 1583993547227 2306139062400000 601 NB :=
  (chkN_sound [] sk_nil 2 1583993547227 2306139062400000 601 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 1621015099249 2359948973856000 615 NB :=
  (chkN_sound [] sk_nil 2 1621015099249 2359948973856000 615 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 1631592685541 2375323234272000 619 NB :=
  (chkN_sound [] sk_nil 2 1631592685541 2375323234272000 619 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 1636881478687 2383010364480000 621 NB :=
  (chkN_sound [] sk_nil 2 1636881478687 2383010364480000 621 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 2 1668614237563 2429133145728000 633 NB :=
  (chkN_sound [] sk_nil 2 1668614237563 2429133145728000 633 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 2 1747946134753 2544440098848000 663 NB :=
  (chkN_sound [] sk_nil 2 1747946134753 2544440098848000 663 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 2 1763812514191 2567501489472000 669 NB :=
  (chkN_sound [] sk_nil 2 1763812514191 2567501489472000 669 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 1779678893629 2590562880096000 675 NB :=
  (chkN_sound [] sk_nil 2 1779678893629 2590562880096000 675 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 1790256479921 2605937140512000 679 NB :=
  (chkN_sound [] sk_nil 2 1790256479921 2605937140512000 679 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 2 1827278031943 2659747051968000 693 NB :=
  (chkN_sound [] sk_nil 2 1827278031943 2659747051968000 693 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 2 1843144411381 2682808442592000 699 NB :=
  (chkN_sound [] sk_nil 2 1843144411381 2682808442592000 699 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 2 1859010790819 2705869833216000 705 NB :=
  (chkN_sound [] sk_nil 2 1859010790819 2705869833216000 705 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 1874877170257 2728931223840000 711 NB :=
  (chkN_sound [] sk_nil 2 1874877170257 2728931223840000 711 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 2 1933053894863 2813489656128000 733 NB :=
  (chkN_sound [] sk_nil 2 1933053894863 2813489656128000 733 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 2 1938342688009 2821176786336000 735 NB :=
  (chkN_sound [] sk_nil 2 1938342688009 2821176786336000 735 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near668 : Good 3 2644396573 3843565104000 21 NB :=
  (good_split (chkN_sound [(2, 875295265663, 1276063614528000, 333), (2, 917605610831, 1337560656192000, 349), (2, 954627162853, 1391370567648000, 363), (2, 970493542291, 1414431958272000, 369), (2, 986359921729, 1437493348896000, 375), (2, 1012803887459, 1475928999936000, 385), (2, 1049825439481, 1529738911392000, 399), (2, 1060403025773, 1545113171808000, 403), (2, 1081558198357, 1575861692640000, 411), (2, 1113290957233, 1621984473888000, 423)] (sk_cons near628 (sk_cons near629 (sk_cons near630 (sk_cons near631 (sk_cons near632 (sk_cons near633 (sk_cons near634 (sk_cons near635 (sk_cons near636 (sk_cons near637 sk_nil)))))))))) 3 2644396573 3843565104000 21 423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1171467681839, 1706542906176000, 445), (2, 1208489233861, 1760352817632000, 459), (2, 1224355613299, 1783414208256000, 465), (2, 1266665958467, 1844911249920000, 481), (2, 1287821131051, 1875659770752000, 489), (2, 1298398717343, 1891034031168000, 493), (2, 1319553889927, 1921782552000000, 501), (2, 1345997855657, 1960218203040000, 511), (2, 1383019407679, 2014028114496000, 525), (2, 1393596993971, 2029402374912000, 529)] (sk_cons near638 (sk_cons near639 (sk_cons near640 (sk_cons near641 (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 (sk_cons near646 (sk_cons near647 sk_nil)))))))))) 3 2644396573 3843565104000 423 529 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1446484925431, 2106273676992000, 549), (2, 1457062511723, 2121647937408000, 553), (2, 1488795270599, 2167770718656000, 565), (2, 1525816822621, 2221580630112000, 579), (2, 1557549581497, 2267703411360000, 591), (2, 1583993547227, 2306139062400000, 601), (2, 1621015099249, 2359948973856000, 615), (2, 1631592685541, 2375323234272000, 619), (2, 1636881478687, 2383010364480000, 621), (2, 1668614237563, 2429133145728000, 633)] (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 (sk_cons near657 sk_nil)))))))))) 3 2644396573 3843565104000 529 633 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1747946134753, 2544440098848000, 663), (2, 1763812514191, 2567501489472000, 669), (2, 1779678893629, 2590562880096000, 675), (2, 1790256479921, 2605937140512000, 679), (2, 1827278031943, 2659747051968000, 693), (2, 1843144411381, 2682808442592000, 699), (2, 1859010790819, 2705869833216000, 705), (2, 1874877170257, 2728931223840000, 711), (2, 1933053894863, 2813489656128000, 733), (2, 1938342688009, 2821176786336000, 735)] (sk_cons near658 (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 (sk_cons near666 (sk_cons near667 sk_nil)))))))))) 3 2644396573 3843565104000 633 735 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2644396573 3843565104000 735 NB (by decide +kernel) rfl (by decide))))))

private theorem near669 : Good 2 348921168869 507350593728000 111 NB :=
  (chkN_sound [] sk_nil 2 348921168869 507350593728000 111 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 521781197483 756413612467200 165 NB :=
  (chkN_sound [] sk_nil 2 521781197483 756413612467200 165 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 2 617814546713 894781956211200 195 NB :=
  (chkN_sound [] sk_nil 2 617814546713 894781956211200 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near672 : Good 3 3201111641 4612278124800 25 NB :=
  (good_split (chkN_sound [(2, 348921168869, 507350593728000, 111), (2, 521781197483, 756413612467200, 165), (2, 617814546713, 894781956211200, 195)] (sk_cons near669 (sk_cons near670 (sk_cons near671 sk_nil))) 3 3201111641 4612278124800 25 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3201111641 4612278124800 199 NB (by decide +kernel) rfl (by decide)))

private theorem near673 : Good 2 27805273250027 40201769205288000 85 NB :=
  (chkN_sound [] sk_nil 2 27805273250027 40201769205288000 85 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 2 31970615388803 46186200072216000 91 NB :=
  (chkN_sound [] sk_nil 2 31970615388803 46186200072216000 91 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 2 41173115462843 59400376899768000 103 NB :=
  (chkN_sound [] sk_nil 2 41173115462843 59400376899768000 103 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 2 439944082487 634188242160000 111 NB :=
  (chkN_sound [] sk_nil 2 439944082487 634188242160000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near677 : Good 3 4036184243 5765347656000 31 NB :=
  (good_split (chkN_sound [(2, 27805273250027, 40201769205288000, 85), (2, 31970615388803, 46186200072216000, 91), (2, 41173115462843, 59400376899768000, 103), (2, 439944082487, 634188242160000, 111)] (sk_cons near673 (sk_cons near674 (sk_cons near675 (sk_cons near676 sk_nil)))) 3 4036184243 5765347656000 31 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4036184243 5765347656000 133 NB (by decide +kernel) rfl (by decide)))

private theorem near678 : Good 2 202783463519 295185799987200 49 NB :=
  (chkN_sound [] sk_nil 2 202783463519 295185799987200 49 NB (by decide +kernel) rfl (by decide))

private theorem near679 : Good 2 21749605097857 31443437402803200 73 NB :=
  (chkN_sound [] sk_nil 2 21749605097857 31443437402803200 73 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 2 314961549721 455078108313600 75 NB :=
  (chkN_sound [] sk_nil 2 314961549721 455078108313600 75 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 2 22992193129633 33226851611059200 75 NB :=
  (chkN_sound [] sk_nil 2 22992193129633 33226851611059200 75 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 2 340848800383 491976333312000 81 NB :=
  (chkN_sound [] sk_nil 2 340848800383 491976333312000 81 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 2 29722878301753 42881887152307200 85 NB :=
  (chkN_sound [] sk_nil 2 29722878301753 42881887152307200 85 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 2 34175485415617 49265280077030400 91 NB :=
  (chkN_sound [] sk_nil 2 34175485415617 49265280077030400 91 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 2 40595523579793 58465237509964800 99 NB :=
  (chkN_sound [] sk_nil 2 40595523579793 58465237509964800 99 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 2 435768719477 627269824972800 103 NB :=
  (chkN_sound [] sk_nil 2 435768719477 627269824972800 103 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 2 44012640667177 63360402026419200 103 NB :=
  (chkN_sound [] sk_nil 2 44012640667177 63360402026419200 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near688 : Good 3 4314541777 6149704166400 33 NB :=
  (good_split (chkN_sound [(2, 202783463519, 295185799987200, 49), (2, 21749605097857, 31443437402803200, 73), (2, 314961549721, 455078108313600, 75), (2, 22992193129633, 33226851611059200, 75), (2, 340848800383, 491976333312000, 81), (2, 29722878301753, 42881887152307200, 85), (2, 34175485415617, 49265280077030400, 91), (2, 40595523579793, 58465237509964800, 99), (2, 435768719477, 627269824972800, 103), (2, 44012640667177, 63360402026419200, 103)] (sk_cons near678 (sk_cons near679 (sk_cons near680 (sk_cons near681 (sk_cons near682 (sk_cons near683 (sk_cons near684 (sk_cons near685 (sk_cons near686 (sk_cons near687 sk_nil)))))))))) 3 4314541777 6149704166400 33 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4314541777 6149704166400 103 NB (by decide +kernel) rfl (by decide)))

private theorem near689 : Good 3 133750795087 190833007413600 33 NB :=
  (chkN_sound [] sk_nil 3 133750795087 190833007413600 33 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 2 242031875813 350533137484800 49 NB :=
  (chkN_sound [] sk_nil 2 242031875813 350533137484800 49 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 2 303827248361 438166421856000 61 NB :=
  (chkN_sound [] sk_nil 2 303827248361 438166421856000 61 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 2 17925807653299 25859121663201600 61 NB :=
  (chkN_sound [] sk_nil 2 17925807653299 25859121663201600 61 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 2 345024163393 496588611436800 69 NB :=
  (chkN_sound [] sk_nil 2 345024163393 496588611436800 69 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 25959206084539 37339081915828800 73 NB :=
  (chkN_sound [] sk_nil 2 25959206084539 37339081915828800 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near695 : Good 3 5149614379 7302773697600 39 NB :=
  (good_split (chkN_sound [(2, 242031875813, 350533137484800, 49), (2, 303827248361, 438166421856000, 61), (2, 17925807653299, 25859121663201600, 61), (2, 345024163393, 496588611436800, 69), (2, 25959206084539, 37339081915828800, 73)] (sk_cons near690 (sk_cons near691 (sk_cons near692 (sk_cons near693 (sk_cons near694 sk_nil))))) 3 5149614379 7302773697600 39 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5149614379 7302773697600 79 NB (by decide +kernel) rfl (by decide)))

private theorem near696 : Good 3 233959507327 331123133709600 43 NB :=
  (chkN_sound [] sk_nil 3 233959507327 331123133709600 43 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 3 5984686981 8455843228800 45 NB :=
  (chkN_sound [] sk_nil 3 5984686981 8455843228800 45 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 3 8211547253 11530695312000 61 NB :=
  (chkN_sound [] sk_nil 3 8211547253 11530695312000 61 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 3 484481287927 680503201663200 61 NB :=
  (chkN_sound [] sk_nil 3 484481287927 680503201663200 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near700 : Good 4 139178767 192178255200 17 NB :=
  (good_split (chkN_sound [(3, 2644396573, 3843565104000, 21), (3, 3201111641, 4612278124800, 25), (3, 4036184243, 5765347656000, 31), (3, 4314541777, 6149704166400, 33), (3, 133750795087, 190833007413600, 33), (3, 5149614379, 7302773697600, 39), (3, 233959507327, 331123133709600, 43), (3, 5984686981, 8455843228800, 45), (3, 8211547253, 11530695312000, 61), (3, 484481287927, 680503201663200, 61)] (sk_cons near668 (sk_cons near672 (sk_cons near677 (sk_cons near688 (sk_cons near689 (sk_cons near695 (sk_cons near696 (sk_cons near697 (sk_cons near698 (sk_cons near699 sk_nil)))))))))) 4 139178767 192178255200 17 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 139178767 192178255200 61 NB (by decide +kernel) rfl (by decide)))

private theorem near701 : Good 3 729157560313 1039770473292800 33 NB :=
  (chkN_sound [] sk_nil 3 729157560313 1039770473292800 33 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 3 870284830051 1234727437035200 39 NB :=
  (chkN_sound [] sk_nil 3 870284830051 1234727437035200 39 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 3 1011412099789 1429684400777600 45 NB :=
  (chkN_sound [] sk_nil 3 1011412099789 1429684400777600 45 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 3 1105496946281 1559655709939200 49 NB :=
  (chkN_sound [] sk_nil 3 1105496946281 1559655709939200 49 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 4 23521211623 32492827290400 17 NB :=
  (chkN_sound [(3, 729157560313, 1039770473292800, 33), (3, 870284830051, 1234727437035200, 39), (3, 1011412099789, 1429684400777600, 45), (3, 1105496946281, 1559655709939200, 49)] (sk_cons near701 (sk_cons near702 (sk_cons near703 (sk_cons near704 sk_nil)))) 4 23521211623 32492827290400 17 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 4 3975084764287 5491302514239200 17 NB :=
  (chkN_sound [] sk_nil 4 3975084764287 5491302514239200 17 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 4 164648481361 227449824851313 17 NB :=
  (chkN_sound [] sk_nil 4 164648481361 227449824851313 17 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 3 156854470409 226001666518848 25 NB :=
  (chkN_sound [] sk_nil 3 156854470409 226001666518848 25 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 3 197773027907 282502083148560 31 NB :=
  (chkN_sound [] sk_nil 3 197773027907 282502083148560 31 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 2 21352667254373 30736226646563328 103 NB :=
  (chkN_sound [] sk_nil 2 21352667254373 30736226646563328 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near711 : Good 3 211412547073 301335555358464 33 NB :=
  (good_split (chkN_sound [(2, 21352667254373, 30736226646563328, 103)] (sk_cons near710 sk_nil) 3 211412547073 301335555358464 33 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 211412547073 301335555358464 107 NB (by decide +kernel) rfl (by decide)))

private theorem near712 : Good 3 252331104571 357835971988176 39 NB :=
  (chkN_sound [] sk_nil 3 252331104571 357835971988176 39 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 4 6819759583 9416736104952 17 NB :=
  (chkN_sound [(3, 156854470409, 226001666518848, 25), (3, 197773027907, 282502083148560, 31), (3, 211412547073, 301335555358464, 33), (3, 252331104571, 357835971988176, 39)] (sk_cons near708 (sk_cons near709 (sk_cons near711 (sk_cons near712 sk_nil)))) 4 6819759583 9416736104952 17 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 4 1152539369527 1592148807777704 17 NB :=
  (chkN_sound [] sk_nil 4 1152539369527 1592148807777704 17 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 4 47738317081 65917152934683 17 NB :=
  (chkN_sound [] sk_nil 4 47738317081 65917152934683 17 NB (by decide +kernel) rfl (by decide))

private theorem near716 : Good 4 8067775586689 11145041688262441 17 NB :=
  (chkN_sound [] sk_nil 4 8067775586689 11145041688262441 17 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 4 2339177536969 3229940495399619 17 NB :=
  (chkN_sound [] sk_nil 4 2339177536969 3229940495399619 17 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 4 16374242758783 22609583467997352 17 NB :=
  (chkN_sound [] sk_nil 4 16374242758783 22609583467997352 17 NB (by decide +kernel) rfl (by decide))

private theorem seed2 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 2 * 13 ^ b) * 17 ^ 4 < NB) : Seed 2 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 2 * 13 ^ 11) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 637) (s := 872214) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8281) (s := 11401083) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near42 (by decide +kernel)
  · exact seed_of_checks (u := 107653) (s := 148276380) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1399489) (s := 1927655241) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near114 (by decide +kernel)
  · exact seed_of_checks (u := 18193357) (s := 25059580434) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 236513641) (s := 325774607943) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near148 (by decide +kernel)
  · exact seed_of_checks (u := 3074677333) (s := 4235069965560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 39970805329) (s := 55055909614581) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 519620469277) (s := 715726825051854) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6755066100601) (s := 9304448725736403) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near149 (by decide +kernel)

private theorem seed4 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 4 * 13 ^ b) * 17 ^ 4 < NB) : Seed 4 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 4 * 13 ^ 9) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 31213) (s := 42860902) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 405769) (s := 560253219) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near324 (by decide +kernel)
  · exact seed_of_checks (u := 5274997) (s := 7286353340) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 68574961) (s := 94725654913) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near460 (by decide +kernel)
  · exact seed_of_checks (u := 891474493) (s := 1231436575362) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11589168409) (s := 16008678541199) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near472 (by decide +kernel)
  · exact seed_of_checks (u := 150659189317) (s := 208112824097080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1958569461121) (s := 2705466716323533) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near473 (by decide +kernel)

private theorem seed5 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 5 * 13 ^ b) * 17 ^ 4 < NB) : Seed 5 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 5 * 13 ^ 9) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 218491) (s := 300041616) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2840383) (s := 3921972552) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near485 (by decide +kernel)
  · exact seed_of_checks (u := 36924979) (s := 51007074720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 480024727) (s := 663113402904) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near511 (by decide +kernel)
  · exact seed_of_checks (u := 6240321451) (s := 8620495669296) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 81124178863) (s := 112066465132392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near512 (by decide +kernel)
  · exact seed_of_checks (u := 1054614325219) (s := 1456864068152640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 13709986227847) (s := 18939232907415864) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed6 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 6 * 13 ^ b) * 17 ^ 4 < NB) : Seed 6 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 6 * 13 ^ 8) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1529437) (s := 2100306614) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 19882681) (s := 27454007883) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near608 (by decide +kernel)
  · exact seed_of_checks (u := 258474853) (s := 357052124380) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3360173089) (s := 4641827638841) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near626 (by decide +kernel)
  · exact seed_of_checks (u := 43682250157) (s := 60343909326834) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 567869252041) (s := 784470971270743) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near627 (by decide +kernel)
  · exact seed_of_checks (u := 7382300276533) (s := 10198122776541560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed7 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 7 * 13 ^ b) * 17 ^ 4 < NB) : Seed 7 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 7 * 13 ^ 7) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 10706059) (s := 14702161600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 139178767) (s := 192178255200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near700 (by decide +kernel)
  · exact seed_of_checks (u := 1809323971) (s := 2499367472000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 23521211623) (s := 32492827290400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near705 (by decide +kernel)
  · exact seed_of_checks (u := 305775751099) (s := 422407804929600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 3975084764287) (s := 5491302514239200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near706 (by decide +kernel)

private theorem seed8 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 8 * 13 ^ b) * 17 ^ 4 < NB) : Seed 8 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 8 * 13 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 74942413) (s := 102915146502) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 974251369) (s := 1345247986419) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 12665267797) (s := 17495574905340) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 164648481361) (s := 227449824851313) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near707 (by decide +kernel)
  · exact seed_of_checks (u := 2140430257693) (s := 2956855074148962) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed9 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 9 * 13 ^ b) * 17 ^ 4 < NB) : Seed 9 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 9 * 13 ^ 6) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 524596891) (s := 720406040816) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6819759583) (s := 9416736104952) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near713 (by decide +kernel)
  · exact seed_of_checks (u := 88656874579) (s := 122469026938720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1152539369527) (s := 1592148807777704) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near714 (by decide +kernel)
  · exact seed_of_checks (u := 14983011803851) (s := 20697985958684496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed10 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 10 * 13 ^ b) * 17 ^ 4 < NB) : Seed 10 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 10 * 13 ^ 5) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3672178237) (s := 5042842301014) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 47738317081) (s := 65917152934683) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near715 (by decide +kernel)
  · exact seed_of_checks (u := 620598122053) (s := 857283191172380) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8067775586689) (s := 11145041688262441) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near716 (by decide +kernel)

private theorem seed11 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 11 * 13 ^ b) * 17 ^ 4 < NB) : Seed 11 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 11 * 13 ^ 4) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 25705247659) (s := 35299896122400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 334168219567) (s := 461420070742800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4344186854371) (s := 6000982340808000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed12 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 12 * 13 ^ b) * 17 ^ 4 < NB) : Seed 12 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 12 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 179936733613) (s := 247099272872102) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2339177536969) (s := 3229940495399619) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near717 (by decide +kernel)

private theorem seed13 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 13 * 13 ^ b) * 17 ^ 4 < NB) : Seed 13 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 13 * 13 ^ 3) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1259557135291) (s := 1729694910120016) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 16374242758783) (s := 22609583467997352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near718 (by decide +kernel)

private theorem seed14 {b : ℕ} (hb : 1 ≤ b)
    (h : 729 * (7 ^ 14 * 13 ^ b) * 17 ^ 4 < NB) : Seed 14 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 14 * 13 ^ 2) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 8816899947037) (s := 12107864370855414) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)

private theorem seed_all {a b : ℕ} (ha : 2 ≤ a) (ha3 : a ≠ 3) (hb : 1 ≤ b)
    (h : 729 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB) : Seed a b := by
  have hmax : a ≤ 14 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 15 * 13 ^ 1) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono hbig hb) h)
  rcases eq_or_lt_of_le ha with rfl | ha
  · exact seed2 hb h
  have ha4 : 4 ≤ a := by omega
  clear ha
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

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha0 : 2 ≤ a) (ha3 : a ≠ 3) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have ha : 1 ≤ a := (by decide : 1 ≤ 2).trans ha0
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
  obtain ⟨hg, hl⟩ := seed_all ha0 ha3 hb small
  exact core_gen hu0 (sigma6 a b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd6

open Odd6

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro three one xs ys ⟨hxs, hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  by_cases ha1 : a = 1
  · exact one ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons h3 (.cons ⟨h7.1, h7.2.1, ha1.ge, fun _ => ha1.symm⟩ hxs2), hys, hlen⟩ hsorted
  by_cases ha3 : a = 3
  · exact three ((p3', e3) :: (p7', a) :: xs2) ys
      ⟨.cons h3 (.cons ⟨h7.1, h7.2.1, ha3.ge, fun _ => ha3.symm⟩ hxs2), hys, hlen⟩ hsorted
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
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
  change 1 ≤ a at ha
  exact core (by omega) ha3 hb hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

