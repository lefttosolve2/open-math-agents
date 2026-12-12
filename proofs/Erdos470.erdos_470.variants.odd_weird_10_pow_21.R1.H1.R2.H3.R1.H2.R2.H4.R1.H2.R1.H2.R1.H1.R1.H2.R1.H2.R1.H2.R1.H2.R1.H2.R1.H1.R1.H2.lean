import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,7,true),(7,1,true),(13,2,true)] 21 4 (10^21) →     closes [(3,7,true),(7,1,true),(13,1,false)] 17 4 (10^21)

/-
For each of the 10 possible exponents of 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, by complementing a set summing to the excess.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 2187 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 3947 = 2187 + 80 * 22.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace Odd7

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
  | u, s, _, [] => s = 2 * (2187 * u) + D ∧ 2187 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (2187 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (2187 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (2187 * (u * T)) + D ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (2187 * (u * q ^ e * T)) + D := hW
        _ = 2 * (2187 * (u * (q ^ e * T))) + D := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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
    2 * (2187 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 2187 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (2187 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (2187 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (2187 * u) * (q - 1) ^ ys.length)
          = 2 * (2187 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 2187 * u * q ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 2187 * (u * T) := by ring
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
    have h2 : 27 ∣ 2 * (2187 * (u * T)) := ⟨162 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (2187 * (u * T)) :=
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
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (2187 * u))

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
  let m := 2187 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (2187 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (2187 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (2187 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (2187 * u)) :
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
    have heq' : s * sigmaPE q e = 2 * (2187 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 2187 * u * q ^ e < NB := by
      calc 2187 * u * q ^ e = 2187 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s)) = true then
        (s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (2187 * u * q ^ j * q ^ k') NB = true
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
        have : T ≤ 2187 * (u * q ^ j * T) := by
          have hp : 0 < 2187 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 2187 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 2187 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 2187 * u * q ^ j * q ^ k' ≤ 2187 * (u * q ^ e * T) := by
        calc 2187 * u * q ^ j * q ^ k' ≤ 2187 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 2187 * (u * q ^ e * T) := by ring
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

private def okL (x : ℕ) : Bool := Nat.blt (174960 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 174960 * x * x ≤ 174960 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (2187 * (u * q ^ e)) < s * sigmaPE q e ∧ 2187 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 2187 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (2187 * (u * T)) < s * W ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (2187 * (u * (q ^ e * T))) = 2 * (2187 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 3947 * u ≤ s) : 3947 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 3947 * (u * q ^ e) = (3947 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 3947 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 174960 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 80 * u ≤ q := by omega
      have h1 : 174960 * u * u ≤ 2187 * (u * T) := by
        calc 174960 * u * u = 2187 * u * (80 * u) := by ring
          _ ≤ 2187 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 2187 * (u * T) := by ring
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
    have e1 : 2 * (2187 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (2187 * u) * (t - 1) ^ ys.length * T
          = 2 * (2187 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 2187 * u * t ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ htT
      _ = 2187 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 2187 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    2187 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 2187 * u - 19) / 22 < q := by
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
      (if Nat.blt (s * se) (2 * (2187 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 3947 * u ≤ s)
    (hnext : ∀ u' s', 3947 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 3947 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  3947 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 3947 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 3947 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 2187 * u)
    (hs : ∑ d ∈ (2187 * u).divisors, d = s) :
    ∑ d ∈ (2187 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 2187 * (u * q ^ e) = 2187 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 2187 * u) : ¬ q ∣ 2187 * (u * p ^ k) := by
  rw [show 2187 * (u * p ^ k) = 2187 * u * p ^ k by ring]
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
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (2187 * u0).divisors, d = S0)
    (hcov0 : Cov (2187 * u0)) (h2457 : 2457 ∣ 2187 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 2187 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 2187 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 2187 * u0 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 2187 * u0 ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 2187 * (u0 * q1 ^ e1) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 2187 * u0) (by omega)
  have hP1 := propsum (N := 2187 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 2187 * u := fun u => ⟨729 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (2187 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 2187 * u0 * q1 ^ e1 = 2187 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 2187 * (u0 * q1 ^ e1) * q2 ^ e2 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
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
  let s := 3280 * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 3280 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 3947 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    2187 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 2187 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 1723452367 7537530606720 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 73 1793 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 1793 3513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 3513 5233 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 5233 6953 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 6953 8673 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 8673 9525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 9525 10281 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 10281 11029 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 11029 11801 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 11801 12537 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 12537 13285 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 13285 14031 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 14031 14791 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1723452367 7537530606720 14791 15531 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1723452367 7537530606720 15531 NB (by decide +kernel) rfl (by decide))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 24957751 109090018560 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 24957751 109090018560 75 1543 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24957751 109090018560 1543 2075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24957751 109090018560 2075 2569 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24957751 109090018560 2569 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 1821915823 7965045544320 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 1821915823 7965045544320 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1821915823 7965045544320 1795 2859 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1821915823 7965045544320 2859 3847 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1821915823 7965045544320 3847 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 27009073 117935155200 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 27009073 117935155200 81 909 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27009073 117935155200 909 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 168563624593 736151238758400 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 168563624593 736151238758400 81 1155 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 168563624593 736151238758400 1155 NB (by decide +kernel) rfl (by decide)))

private theorem near5 : Good 2 2355259543 10279522965120 85 NB :=
  (chkN_sound [] sk_nil 2 2355259543 10279522965120 85 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 2708086927 11809731603840 91 NB :=
  (chkN_sound [] sk_nil 2 2708086927 11809731603840 91 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 3487589287 15188573800320 103 NB :=
  (chkN_sound [] sk_nil 2 3487589287 15188573800320 103 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 3627079183 15792991470720 105 NB :=
  (chkN_sound [] sk_nil 2 3627079183 15792991470720 105 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 37265683 162160838400 111 NB :=
  (chkN_sound [] sk_nil 2 37265683 162160838400 111 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 5514295423 23965897726080 129 NB :=
  (chkN_sound [] sk_nil 2 5514295423 23965897726080 129 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 700315518721 3043670485401600 129 NB :=
  (chkN_sound [] sk_nil 2 700315518721 3043670485401600 129 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 44787197 194593006080 133 NB :=
  (chkN_sound [] sk_nil 2 44787197 194593006080 133 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 5867122807 25493157985920 133 NB :=
  (chkN_sound [] sk_nil 2 5867122807 25493157985920 133 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 768593087717 3339605170344960 133 NB :=
  (chkN_sound [] sk_nil 2 768593087717 3339605170344960 133 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 46838519 203438142720 139 NB :=
  (chkN_sound [] sk_nil 2 46838519 203438142720 139 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 879112163111 3818533938854400 139 NB :=
  (chkN_sound [] sk_nil 2 879112163111 3818533938854400 139 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 50941163 221128416000 151 NB :=
  (chkN_sound [] sk_nil 2 50941163 221128416000 151 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 51624937 224076794880 153 NB :=
  (chkN_sound [] sk_nil 2 51624937 224076794880 153 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 10232336023 44377524712320 175 NB :=
  (chkN_sound [] sk_nil 2 10232336023 44377524712320 175 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 1770194131979 7677313249420800 175 NB :=
  (chkN_sound [] sk_nil 2 1770194131979 7677313249420800 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 3 341887 1474189440 19 NB :=
  (good_split (chkN_sound [(2, 1723452367, 7537530606720, 73), (2, 24957751, 109090018560, 75), (2, 1821915823, 7965045544320, 75), (2, 27009073, 117935155200, 81), (2, 168563624593, 736151238758400, 81), (2, 2355259543, 10279522965120, 85), (2, 2708086927, 11809731603840, 91), (2, 3487589287, 15188573800320, 103), (2, 3627079183, 15792991470720, 105), (2, 37265683, 162160838400, 111)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 341887 1474189440 19 111 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5514295423, 23965897726080, 129), (2, 700315518721, 3043670485401600, 129), (2, 44787197, 194593006080, 133), (2, 5867122807, 25493157985920, 133), (2, 768593087717, 3339605170344960, 133), (2, 46838519, 203438142720, 139), (2, 879112163111, 3818533938854400, 139), (2, 50941163, 221128416000, 151), (2, 51624937, 224076794880, 153)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 sk_nil))))))))) 3 341887 1474189440 111 157 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10232336023, 44377524712320, 175), (2, 1770194131979, 7677313249420800, 175)] (sk_cons near19 (sk_cons near20 sk_nil)) 3 341887 1474189440 157 177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 341887 1474189440 177 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 2 7212790039 31533411521280 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 7212790039 31533411521280 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7212790039 31533411521280 1795 2691 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7212790039 31533411521280 2691 3441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7212790039 31533411521280 3441 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 2 7805622097 34090174617600 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 7805622097 34090174617600 81 1165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7805622097 34090174617600 1165 NB (by decide +kernel) rfl (by decide)))

private theorem near24 : Good 2 680670007927 2971384845106560 85 NB :=
  (chkN_sound [] sk_nil 2 680670007927 2971384845106560 85 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 782637121903 3413704860769920 91 NB :=
  (chkN_sound [] sk_nil 2 782637121903 3413704860769920 91 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 1007913303943 4390388363564160 103 NB :=
  (chkN_sound [] sk_nil 2 1007913303943 4390388363564160 103 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 1048225883887 4565100508479360 105 NB :=
  (chkN_sound [] sk_nil 2 1048225883887 4565100508479360 105 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 10769782387 46873990099200 111 NB :=
  (chkN_sound [] sk_nil 2 10769782387 46873990099200 111 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 11165003759 48578498830080 115 NB :=
  (chkN_sound [] sk_nil 2 11165003759 48578498830080 115 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 12548278561 54544279388160 129 NB :=
  (chkN_sound [] sk_nil 2 12548278561 54544279388160 129 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 1593631377247 6927549609479040 129 NB :=
  (chkN_sound [] sk_nil 2 1593631377247 6927549609479040 129 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 14919606793 64771331773440 153 NB :=
  (chkN_sound [] sk_nil 2 14919606793 64771331773440 153 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 15512438851 67328094869760 159 NB :=
  (chkN_sound [] sk_nil 2 15512438851 67328094869760 159 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 16105270909 69884857966080 165 NB :=
  (chkN_sound [] sk_nil 2 16105270909 69884857966080 165 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 2755582210927 11955850365575040 169 NB :=
  (chkN_sound [] sk_nil 2 2755582210927 11955850365575040 169 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 17093324339 74146129793280 175 NB :=
  (chkN_sound [] sk_nil 2 17093324339 74146129793280 175 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 2957145110647 12827706581420160 175 NB :=
  (chkN_sound [] sk_nil 2 2957145110647 12827706581420160 175 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 3236961842023 14037907780344960 183 NB :=
  (chkN_sound [] sk_nil 2 3236961842023 14037907780344960 183 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 3 98805343 426127182720 19 NB :=
  (good_split (chkN_sound [(2, 7212790039, 31533411521280, 75), (2, 7805622097, 34090174617600, 81), (2, 680670007927, 2971384845106560, 85), (2, 782637121903, 3413704860769920, 91), (2, 1007913303943, 4390388363564160, 103), (2, 1048225883887, 4565100508479360, 105), (2, 10769782387, 46873990099200, 111), (2, 11165003759, 48578498830080, 115), (2, 12548278561, 54544279388160, 129), (2, 1593631377247, 6927549609479040, 129)] (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 sk_nil)))))))))) 3 98805343 426127182720 19 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 14919606793, 64771331773440, 153), (2, 15512438851, 67328094869760, 159), (2, 16105270909, 69884857966080, 165), (2, 2755582210927, 11955850365575040, 169), (2, 17093324339, 74146129793280, 175), (2, 2957145110647, 12827706581420160, 175), (2, 3236961842023, 14037907780344960, 183)] (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 sk_nil))))))) 3 98805343 426127182720 129 191 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 98805343 426127182720 191 NB (by decide +kernel) rfl (by decide))))

private theorem near40 : Good 2 3226686086351 14039196015432960 115 NB :=
  (chkN_sound [] sk_nil 2 3226686086351 14039196015432960 115 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 3626452504129 15763307806801920 129 NB :=
  (chkN_sound [] sk_nil 2 3626452504129 15763307806801920 129 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 3911999945399 16994816229208320 139 NB :=
  (chkN_sound [] sk_nil 2 3911999945399 16994816229208320 139 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 4254656874923 18472626336096000 151 NB :=
  (chkN_sound [] sk_nil 2 4254656874923 18472626336096000 151 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 4311766363177 18718928020577280 153 NB :=
  (chkN_sound [] sk_nil 2 4311766363177 18718928020577280 153 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 4483094827939 19457833074021120 159 NB :=
  (chkN_sound [] sk_nil 2 4483094827939 19457833074021120 159 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 4654423292701 20196738127464960 165 NB :=
  (chkN_sound [] sk_nil 2 4654423292701 20196738127464960 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 3 28554744127 123150842240640 19 NB :=
  (good_split (chkN_sound [(2, 3226686086351, 14039196015432960, 115), (2, 3626452504129, 15763307806801920, 129), (2, 3911999945399, 16994816229208320, 139), (2, 4254656874923, 18472626336096000, 151), (2, 4311766363177, 18718928020577280, 153), (2, 4483094827939, 19457833074021120, 159), (2, 4654423292701, 20196738127464960, 165)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 sk_nil))))))) 3 28554744127 123150842240640 19 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28554744127 123150842240640 165 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 2 966511 4225689600 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 966511 4225689600 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 4225689600 1765 2665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 4225689600 2665 3175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 4225689600 3175 3703 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 966511 4225689600 3703 4219 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 966511 4225689600 4219 NB (by decide +kernel) rfl (by decide)))))))

private theorem near49 : Good 2 1056419 4609843200 49 NB :=
  (chkN_sound [] sk_nil 2 1056419 4609843200 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 2 49651693 216758668800 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 49651693 216758668800 49 895 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49651693 216758668800 895 NB (by decide +kernel) rfl (by decide)))

private theorem near51 : Good 2 109680589837 478824509222400 49 NB :=
  (chkN_sound [] sk_nil 2 109680589837 478824509222400 49 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 78242437 340071974400 61 NB :=
  (chkN_sound [] sk_nil 2 78242437 340071974400 61 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 4616303783 20064342528000 61 NB :=
  (chkN_sound [] sk_nil 2 4616303783 20064342528000 61 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 272361923197 1183796305190400 61 NB :=
  (chkN_sound [] sk_nil 2 272361923197 1183796305190400 61 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 1505959 6530611200 69 NB :=
  (chkN_sound [] sk_nil 2 1505959 6530611200 69 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 6760249951 29322444288000 69 NB :=
  (chkN_sound [] sk_nil 2 6760249951 29322444288000 69 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 452936746717 1964603863334400 69 NB :=
  (chkN_sound [] sk_nil 2 452936746717 1964603863334400 69 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 119779933 518895475200 75 NB :=
  (chkN_sound [] sk_nil 2 119779933 518895475200 75 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 638307262957 2765201094182400 75 NB :=
  (chkN_sound [] sk_nil 2 638307262957 2765201094182400 75 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 1775683 7683072000 81 NB :=
  (chkN_sound [] sk_nil 2 1775683 7683072000 81 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 11082037603 47957735424000 81 NB :=
  (chkN_sound [] sk_nil 2 11082037603 47957735424000 81 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 1066720681117 4613404399910400 85 NB :=
  (chkN_sound [] sk_nil 2 1066720681117 4613404399910400 85 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 178040317 769363622400 91 NB :=
  (chkN_sound [] sk_nil 2 178040317 769363622400 91 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 1410257350957 6094137896486400 91 NB :=
  (chkN_sound [] sk_nil 2 1410257350957 6094137896486400 91 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 211486093 913037068800 99 NB :=
  (chkN_sound [] sk_nil 2 211486093 913037068800 99 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 1989872649037 8590775192102400 99 NB :=
  (chkN_sound [] sk_nil 2 1989872649037 8590775192102400 99 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 2270177 9795916800 103 NB :=
  (chkN_sound [] sk_nil 2 2270177 9795916800 103 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 229287877 989483635200 103 NB :=
  (chkN_sound [] sk_nil 2 229287877 989483635200 103 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 23158075577 99937943193600 103 NB :=
  (chkN_sound [] sk_nil 2 23158075577 99937943193600 103 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 2338965633277 10093732358592000 103 NB :=
  (chkN_sound [] sk_nil 2 2338965633277 10093732358592000 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 3 22477 96038400 21 NB :=
  (good_split (chkN_sound [(2, 966511, 4225689600, 45), (2, 1056419, 4609843200, 49), (2, 49651693, 216758668800, 49), (2, 109680589837, 478824509222400, 49), (2, 78242437, 340071974400, 61), (2, 4616303783, 20064342528000, 61), (2, 272361923197, 1183796305190400, 61), (2, 1505959, 6530611200, 69), (2, 6760249951, 29322444288000, 69), (2, 452936746717, 1964603863334400, 69)] (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil)))))))))) 3 22477 96038400 21 69 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 119779933, 518895475200, 75), (2, 638307262957, 2765201094182400, 75), (2, 1775683, 7683072000, 81), (2, 11082037603, 47957735424000, 81), (2, 1066720681117, 4613404399910400, 85), (2, 178040317, 769363622400, 91), (2, 1410257350957, 6094137896486400, 91), (2, 211486093, 913037068800, 99), (2, 1989872649037, 8590775192102400, 99), (2, 2270177, 9795916800, 103), (2, 229287877, 989483635200, 103), (2, 23158075577, 99937943193600, 103), (2, 2338965633277, 10093732358592000, 103)] (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 sk_nil))))))))))))) 3 22477 96038400 69 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22477 96038400 103 NB (by decide +kernel) rfl (by decide))))

private theorem near72 : Good 2 28613221 124408143360 69 NB :=
  (chkN_sound [] sk_nil 2 28613221 124408143360 69 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 128444749069 558592563686400 69 NB :=
  (chkN_sound [] sk_nil 2 128444749069 558592563686400 69 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 2152824583 9354394661760 73 NB :=
  (chkN_sound [] sk_nil 2 2152824583 9354394661760 73 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 10852388722903 47155635216201600 73 NB :=
  (chkN_sound [] sk_nil 2 10852388722903 47155635216201600 73 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 31175599 135385332480 75 NB :=
  (chkN_sound [] sk_nil 2 31175599 135385332480 75 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 12127837996183 52677080844174720 75 NB :=
  (chkN_sound [] sk_nil 2 12127837996183 52677080844174720 75 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 33737977 146362521600 81 NB :=
  (chkN_sound [] sk_nil 2 33737977 146362521600 81 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 210558714457 913594859827200 81 NB :=
  (chkN_sound [] sk_nil 2 210558714457 913594859827200 81 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 16634138442103 72173995755880320 81 NB :=
  (chkN_sound [] sk_nil 2 16634138442103 72173995755880320 81 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 20267692941223 87885353818293120 85 NB :=
  (chkN_sound [] sk_nil 2 20267692941223 87885353818293120 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 3 427063 1829531520 21 NB :=
  (good_split (chkN_sound [(2, 28613221, 124408143360, 69), (2, 128444749069, 558592563686400, 69), (2, 2152824583, 9354394661760, 73), (2, 10852388722903, 47155635216201600, 73), (2, 31175599, 135385332480, 75), (2, 12127837996183, 52677080844174720, 75), (2, 33737977, 146362521600, 81), (2, 210558714457, 913594859827200, 81), (2, 16634138442103, 72173995755880320, 81), (2, 20267692941223, 87885353818293120, 85)] (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 sk_nil)))))))))) 3 427063 1829531520 21 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 427063 1829531520 85 NB (by decide +kernel) rfl (by decide)))

private theorem near83 : Good 2 28245519757 123106054732800 61 NB :=
  (chkN_sound [] sk_nil 2 28245519757 123106054732800 61 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 543651199 2364081254400 69 NB :=
  (chkN_sound [] sk_nil 2 543651199 2364081254400 69 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 2440450232311 10614724832256000 69 NB :=
  (chkN_sound [] sk_nil 2 2440450232311 10614724832256000 69 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 40903667077 177758050790400 73 NB :=
  (chkN_sound [] sk_nil 2 40903667077 177758050790400 73 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 592336381 2572676659200 75 NB :=
  (chkN_sound [] sk_nil 2 592336381 2572676659200 75 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 43240555813 187840162022400 75 NB :=
  (chkN_sound [] sk_nil 2 43240555813 187840162022400 75 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 641021563 2781272064000 81 NB :=
  (chkN_sound [] sk_nil 2 641021563 2781272064000 81 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 4000615574683 17360700223488000 81 NB :=
  (chkN_sound [] sk_nil 2 4000615574683 17360700223488000 81 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 64272554437 278509631308800 91 NB :=
  (chkN_sound [] sk_nil 2 64272554437 278509631308800 91 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 76346479573 330519418905600 99 NB :=
  (chkN_sound [] sk_nil 2 76346479573 330519418905600 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 3 8114197 34765900800 21 NB :=
  (good_split (chkN_sound [(2, 28245519757, 123106054732800, 61), (2, 543651199, 2364081254400, 69), (2, 2440450232311, 10614724832256000, 69), (2, 40903667077, 177758050790400, 73), (2, 592336381, 2572676659200, 75), (2, 43240555813, 187840162022400, 75), (2, 641021563, 2781272064000, 81), (2, 4000615574683, 17360700223488000, 81), (2, 64272554437, 278509631308800, 91), (2, 76346479573, 330519418905600, 99)] (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 sk_nil)))))))))) 3 8114197 34765900800 21 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8114197 34765900800 99 NB (by decide +kernel) rfl (by decide)))

private theorem near94 : Good 2 536664875383 2339032043521920 61 NB :=
  (chkN_sound [] sk_nil 2 536664875383 2339032043521920 61 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 777169674463 3377427517234560 73 NB :=
  (chkN_sound [] sk_nil 2 777169674463 3377427517234560 73 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 11254391239 48881211866880 75 NB :=
  (chkN_sound [] sk_nil 2 11254391239 48881211866880 75 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 821570560447 3568989023199360 75 NB :=
  (chkN_sound [] sk_nil 2 821570560447 3568989023199360 75 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 12179409697 52844553369600 81 NB :=
  (chkN_sound [] sk_nil 2 12179409697 52844553369600 81 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 1221178534303 5291721463048320 91 NB :=
  (chkN_sound [] sk_nil 2 1221178534303 5291721463048320 91 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 15571144043 67376805546240 103 NB :=
  (chkN_sound [] sk_nil 2 15571144043 67376805546240 103 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 1572685548343 6805717917087360 103 NB :=
  (chkN_sound [] sk_nil 2 1572685548343 6805717917087360 103 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 1635586803487 7076546253106560 105 NB :=
  (chkN_sound [] sk_nil 2 1635586803487 7076546253106560 105 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 16804501987 72661260883200 111 NB :=
  (chkN_sound [] sk_nil 2 16804501987 72661260883200 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 3 154169743 660556917120 21 NB :=
  (good_split (chkN_sound [(2, 536664875383, 2339032043521920, 61), (2, 777169674463, 3377427517234560, 73), (2, 11254391239, 48881211866880, 75), (2, 821570560447, 3568989023199360, 75), (2, 12179409697, 52844553369600, 81), (2, 1221178534303, 5291721463048320, 91), (2, 15571144043, 67376805546240, 103), (2, 1572685548343, 6805717917087360, 103), (2, 1635586803487, 7076546253106560, 105), (2, 16804501987, 72661260883200, 111)] (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 sk_nil)))))))))) 3 154169743 660556917120 21 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 154169743 660556917120 111 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 3 55655277223 238461143118720 21 NB :=
  (good_split (chkN_sound [] sk_nil 3 55655277223 238461143118720 21 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 55655277223 238461143118720 101 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 2 843479 3687874560 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 843479 3687874560 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 843479 3687874560 1753 2899 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 843479 3687874560 2899 3609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 843479 3687874560 3609 4359 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 843479 3687874560 4359 NB (by decide +kernel) rfl (by decide))))))

private theorem near107 : Good 2 50994046649 221989419463680 39 NB :=
  (chkN_sound [] sk_nil 2 50994046649 221989419463680 39 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 1169987 5070827520 45 NB :=
  (chkN_sound [] sk_nil 2 1169987 5070827520 45 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 2163305963 9381030912000 45 NB :=
  (chkN_sound [] sk_nil 2 2163305963 9381030912000 45 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 93022156409 403384444462080 45 NB :=
  (chkN_sound [] sk_nil 2 93022156409 403384444462080 45 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 132771240329 574589411066880 49 NB :=
  (chkN_sound [] sk_nil 2 132771240329 574589411066880 49 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 2149511 9219686400 81 NB :=
  (chkN_sound [] sk_nil 2 2149511 9219686400 81 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 13415098151 57549282508800 81 NB :=
  (chkN_sound [] sk_nil 2 13415098151 57549282508800 81 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 1059792753929 4546393433441280 81 NB :=
  (chkN_sound [] sk_nil 2 1059792753929 4546393433441280 81 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 187442801 803610915840 85 NB :=
  (chkN_sound [] sk_nil 2 187442801 803610915840 85 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1291293456089 5536085279892480 85 NB :=
  (chkN_sound [] sk_nil 2 1291293456089 5536085279892480 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 3 27209 115246080 25 NB :=
  (good_split (chkN_sound [(2, 843479, 3687874560, 33), (2, 50994046649, 221989419463680, 39), (2, 1169987, 5070827520, 45), (2, 2163305963, 9381030912000, 45), (2, 93022156409, 403384444462080, 45), (2, 132771240329, 574589411066880, 49)] (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 sk_nil)))))) 3 27209 115246080 25 51 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2149511, 9219686400, 81), (2, 13415098151, 57549282508800, 81), (2, 1059792753929, 4546393433441280, 81), (2, 187442801, 803610915840, 85), (2, 1291293456089, 5536085279892480, 85)] (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 sk_nil))))) 3 27209 115246080 51 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27209 115246080 85 NB (by decide +kernel) rfl (by decide))))

private theorem near118 : Good 2 532561757 2321056051200 39 NB :=
  (chkN_sound [] sk_nil 2 532561757 2321056051200 39 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 729077045333 3179846790144000 39 NB :=
  (chkN_sound [] sk_nil 2 729077045333 3179846790144000 39 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 964368587 4153468723200 69 NB :=
  (chkN_sound [] sk_nil 2 964368587 4153468723200 69 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 72557941001 312304199731200 73 NB :=
  (chkN_sound [] sk_nil 2 72557941001 312304199731200 73 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 1050729953 4519951257600 75 NB :=
  (chkN_sound [] sk_nil 2 1050729953 4519951257600 75 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 1137091319 4886433792000 81 NB :=
  (chkN_sound [] sk_nil 2 1137091319 4886433792000 81 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 99157241729 425913785395200 85 NB :=
  (chkN_sound [] sk_nil 2 99157241729 425913785395200 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 3 14393561 61080422400 25 NB :=
  (good_split (chkN_sound [(2, 532561757, 2321056051200, 39), (2, 729077045333, 3179846790144000, 39), (2, 964368587, 4153468723200, 69), (2, 72557941001, 312304199731200, 73), (2, 1050729953, 4519951257600, 75), (2, 1137091319, 4886433792000, 81), (2, 99157241729, 425913785395200, 85)] (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 sk_nil))))))) 3 14393561 61080422400 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 14393561 61080422400 89 NB (by decide +kernel) rfl (by decide)))

private theorem near126 : Good 2 12248920411 53384471650560 39 NB :=
  (chkN_sound [] sk_nil 2 12248920411 53384471650560 39 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 731293653727 3170756645139840 49 NB :=
  (chkN_sound [] sk_nil 2 731293653727 3170756645139840 49 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 1152391674343 4974589845121920 61 NB :=
  (chkN_sound [] sk_nil 2 1152391674343 4974589845121920 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near129 : Good 3 331051903 1404854517120 25 NB :=
  (good_split (chkN_sound [(2, 12248920411, 53384471650560, 39), (2, 731293653727, 3170756645139840, 49), (2, 1152391674343, 4974589845121920, 61)] (sk_cons near126 (sk_cons near127 (sk_cons near128 sk_nil))) 3 331051903 1404854517120 25 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 331051903 1404854517120 67 NB (by decide +kernel) rfl (by decide)))

private theorem near130 : Good 3 175126456687 743168154802560 25 NB :=
  (chkN_sound [] sk_nil 3 175126456687 743168154802560 25 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 64296841427 277486774329600 39 NB :=
  (chkN_sound [] sk_nil 2 64296841427 277486774329600 39 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 1475201 6338534400 45 NB :=
  (chkN_sound [] sk_nil 2 1475201 6338534400 45 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 2727646649 11726288640000 45 NB :=
  (chkN_sound [] sk_nil 2 2727646649 11726288640000 45 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 117288805907 504230555577600 45 NB :=
  (chkN_sound [] sk_nil 2 117288805907 504230555577600 45 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 75784163 325138003200 49 NB :=
  (chkN_sound [] sk_nil 2 75784163 325138003200 49 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 167407216067 718236763833600 49 NB :=
  (chkN_sound [] sk_nil 2 167407216067 718236763833600 49 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 270698731667 1158543055929600 55 NB :=
  (chkN_sound [] sk_nil 2 270698731667 1158543055929600 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 3 34307 144057600 31 NB :=
  (good_split (chkN_sound [(2, 64296841427, 277486774329600, 39), (2, 1475201, 6338534400, 45), (2, 2727646649, 11726288640000, 45), (2, 117288805907, 504230555577600, 45), (2, 75784163, 325138003200, 49), (2, 167407216067, 718236763833600, 49), (2, 270698731667, 1158543055929600, 55)] (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 sk_nil))))))) 3 34307 144057600 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34307 144057600 55 NB (by decide +kernel) rfl (by decide)))

private theorem near139 : Good 2 1933096529 8248161945600 69 NB :=
  (chkN_sound [] sk_nil 2 1933096529 8248161945600 69 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 145443874667 620189000409600 73 NB :=
  (chkN_sound [] sk_nil 2 145443874667 620189000409600 73 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 3 28852187 121296499200 31 NB :=
  (chkN_sound [(2, 1933096529, 8248161945600, 69), (2, 145443874667, 620189000409600, 73)] (sk_cons near139 (sk_cons near140 sk_nil)) 3 28852187 121296499200 31 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 66524574122461 286332906887808000 45 NB :=
  (chkN_sound [] sk_nil 2 66524574122461 286332906887808000 45 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 39325530881 168844957378560 49 NB :=
  (chkN_sound [] sk_nil 2 39325530881 168844957378560 49 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 1848299951407 7939230600071040 49 NB :=
  (chkN_sound [] sk_nil 2 1848299951407 7939230600071040 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 3 836713423 3517603278720 31 NB :=
  (good_split (chkN_sound [(2, 66524574122461, 286332906887808000, 45), (2, 39325530881, 168844957378560, 49), (2, 1848299951407, 7939230600071040, 49)] (sk_cons near142 (sk_cons near143 (sk_cons near144 sk_nil))) 3 836713423 3517603278720 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 836713423 3517603278720 55 NB (by decide +kernel) rfl (by decide)))

private theorem near146 : Good 2 2915760211 12508041216000 45 NB :=
  (chkN_sound [] sk_nil 2 2915760211 12508041216000 45 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 125377689073 537845925949440 45 NB :=
  (chkN_sound [] sk_nil 2 125377689073 537845925949440 45 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 1723631 7375749120 49 NB :=
  (chkN_sound [] sk_nil 2 1723631 7375749120 49 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 81010657 346813870080 49 NB :=
  (chkN_sound [] sk_nil 2 81010657 346813870080 49 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 289367609713 1235779259658240 55 NB :=
  (chkN_sound [] sk_nil 2 289367609713 1235779259658240 55 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 127658713 544115159040 61 NB :=
  (chkN_sound [] sk_nil 2 127658713 544115159040 61 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 7531864067 32102948044800 61 NB :=
  (chkN_sound [] sk_nil 2 7531864067 32102948044800 61 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 444379979953 1894074088304640 61 NB :=
  (chkN_sound [] sk_nil 2 444379979953 1894074088304640 61 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 2457091 10448977920 69 NB :=
  (chkN_sound [] sk_nil 2 2457091 10448977920 69 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 11029881499 46915910860800 69 NB :=
  (chkN_sound [] sk_nil 2 11029881499 46915910860800 69 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 739002060433 3143366181335040 69 NB :=
  (chkN_sound [] sk_nil 2 739002060433 3143366181335040 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 3 36673 153661440 33 NB :=
  (good_split (chkN_sound [(2, 2915760211, 12508041216000, 45), (2, 125377689073, 537845925949440, 45), (2, 1723631, 7375749120, 49), (2, 81010657, 346813870080, 49), (2, 289367609713, 1235779259658240, 55), (2, 127658713, 544115159040, 61), (2, 7531864067, 32102948044800, 61), (2, 444379979953, 1894074088304640, 61), (2, 2457091, 10448977920, 69), (2, 11029881499, 46915910860800, 69), (2, 739002060433, 3143366181335040, 69)] (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil))))))))))) 3 36673 153661440 33 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36673 153661440 69 NB (by decide +kernel) rfl (by decide)))

private theorem near158 : Good 3 1136863 4768306560 33 NB :=
  (chkN_sound [] sk_nil 3 1136863 4768306560 33 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 3 1092525343 4582496265600 33 NB :=
  (chkN_sound [] sk_nil 3 1092525343 4582496265600 33 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 3 43771 182472960 39 NB :=
  (chkN_sound [] sk_nil 3 43771 182472960 39 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 3 2613247 10837933440 49 NB :=
  (chkN_sound [] sk_nil 3 2613247 10837933440 49 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 3 5772662623 23941225461120 49 NB :=
  (chkN_sound [] sk_nil 3 5772662623 23941225461120 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 4 1183 4801920 17 NB :=
  (good_split (chkN_sound [(3, 341887, 1474189440, 19), (3, 98805343, 426127182720, 19), (3, 28554744127, 123150842240640, 19), (3, 22477, 96038400, 21), (3, 427063, 1829531520, 21), (3, 8114197, 34765900800, 21), (3, 154169743, 660556917120, 21), (3, 55655277223, 238461143118720, 21), (3, 27209, 115246080, 25), (3, 14393561, 61080422400, 25), (3, 331051903, 1404854517120, 25), (3, 175126456687, 743168154802560, 25)] (sk_cons near21 (sk_cons near39 (sk_cons near47 (sk_cons near71 (sk_cons near82 (sk_cons near93 (sk_cons near104 (sk_cons near105 (sk_cons near117 (sk_cons near125 (sk_cons near129 (sk_cons near130 sk_nil)))))))))))) 4 1183 4801920 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 34307, 144057600, 31), (3, 28852187, 121296499200, 31), (3, 836713423, 3517603278720, 31), (3, 36673, 153661440, 33), (3, 1136863, 4768306560, 33), (3, 1092525343, 4582496265600, 33), (3, 43771, 182472960, 39), (3, 2613247, 10837933440, 49), (3, 5772662623, 23941225461120, 49)] (sk_cons near138 (sk_cons near141 (sk_cons near145 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 sk_nil))))))))) 4 1183 4801920 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 2 11831080079 51748362097920 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 11831080079 51748362097920 61 1781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 11831080079 51748362097920 1781 3501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 11831080079 51748362097920 3501 5221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11831080079 51748362097920 5221 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near165 : Good 2 207324299 906071293440 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 207324299 906071293440 63 1471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 207324299 906071293440 1471 NB (by decide +kernel) rfl (by decide)))

private theorem near166 : Good 2 17133144119 74721653602560 73 NB :=
  (chkN_sound [] sk_nil 2 17133144119 74721653602560 73 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 248109407 1081439930880 75 NB :=
  (chkN_sound [] sk_nil 2 248109407 1081439930880 75 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 1675720738601 7297673566003200 81 NB :=
  (chkN_sound [] sk_nil 2 1675720738601 7297673566003200 81 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 23414050751 101903792405760 85 NB :=
  (chkN_sound [] sk_nil 2 23414050751 101903792405760 85 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 26921570039 117073179544320 91 NB :=
  (chkN_sound [] sk_nil 2 26921570039 117073179544320 91 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 34670740559 150568589295360 103 NB :=
  (chkN_sound [] sk_nil 2 34670740559 150568589295360 103 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 370464731 1607545843200 111 NB :=
  (chkN_sound [] sk_nil 2 370464731 1607545843200 111 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 431642393 1870598799360 129 NB :=
  (chkN_sound [] sk_nil 2 431642393 1870598799360 129 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 6961960156697 30172758633676800 129 NB :=
  (chkN_sound [] sk_nil 2 6961960156697 30172758633676800 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near175 : Good 3 3398759 14614053120 19 NB :=
  (good_split (chkN_sound [(2, 11831080079, 51748362097920, 61), (2, 207324299, 906071293440, 63), (2, 17133144119, 74721653602560, 73), (2, 248109407, 1081439930880, 75), (2, 1675720738601, 7297673566003200, 81), (2, 23414050751, 101903792405760, 85), (2, 26921570039, 117073179544320, 91), (2, 34670740559, 150568589295360, 103), (2, 370464731, 1607545843200, 111), (2, 431642393, 1870598799360, 129), (2, 6961960156697, 30172758633676800, 129)] (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 sk_nil))))))))))) 3 3398759 14614053120 19 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3398759 14614053120 129 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 2 4217859919 18444558821120 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 4217859919 18444558821120 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4217859919 18444558821120 1795 3515 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4217859919 18444558821120 3515 4635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4217859919 18444558821120 4635 5341 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4217859919 18444558821120 5341 6039 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4217859919 18444558821120 6039 6759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4217859919 18444558821120 6759 7471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4217859919 18444558821120 7471 8151 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4217859919 18444558821120 8151 NB (by decide +kernel) rfl (by decide))))))))))

private theorem near177 : Good 2 307903774087 1346702044736640 75 NB :=
  (chkN_sound [] sk_nil 2 307903774087 1346702044736640 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near178 : Good 2 4564533337 19940063590400 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 4564533337 19940063590400 81 1201 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4564533337 19940063590400 1201 NB (by decide +kernel) rfl (by decide)))

private theorem near179 : Good 2 398038862767 1738025792698240 85 NB :=
  (chkN_sound [] sk_nil 2 398038862767 1738025792698240 85 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 5142322367 22432571539200 91 NB :=
  (chkN_sound [] sk_nil 2 5142322367 22432571539200 91 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 457666690663 1996748117783680 91 NB :=
  (chkN_sound [] sk_nil 2 457666690663 1996748117783680 91 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 589402589503 2568030939648640 103 NB :=
  (chkN_sound [] sk_nil 2 589402589503 2568030939648640 103 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 6297900427 27417587436800 111 NB :=
  (chkN_sound [] sk_nil 2 6297900427 27417587436800 111 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 6529016039 28414590616320 115 NB :=
  (chkN_sound [] sk_nil 2 6529016039 28414590616320 115 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 7337920681 31904101744640 129 NB :=
  (chkN_sound [] sk_nil 2 7337920681 31904101744640 129 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 931915926487 4052070172364160 129 NB :=
  (chkN_sound [] sk_nil 2 931915926487 4052070172364160 129 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 8609056547 37387619232000 151 NB :=
  (chkN_sound [] sk_nil 2 8609056547 37387619232000 151 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 8724614353 37886120821760 153 NB :=
  (chkN_sound [] sk_nil 2 8724614353 37886120821760 153 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 9071287771 39381625591040 159 NB :=
  (chkN_sound [] sk_nil 2 9071287771 39381625591040 159 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 1424192180047 6183164468588160 159 NB :=
  (chkN_sound [] sk_nil 2 1424192180047 6183164468588160 159 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 9417961189 40877130360320 165 NB :=
  (chkN_sound [] sk_nil 2 9417961189 40877130360320 165 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 1611395825767 6993229551948160 169 NB :=
  (chkN_sound [] sk_nil 2 1611395825767 6993229551948160 169 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 9995750219 43369638309120 175 NB :=
  (chkN_sound [] sk_nil 2 9995750219 43369638309120 175 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 1729264787887 7503196678272640 175 NB :=
  (chkN_sound [] sk_nil 2 1729264787887 7503196678272640 175 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 10342423637 44865143078400 181 NB :=
  (chkN_sound [] sk_nil 2 10342423637 44865143078400 181 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 1892894641183 8211068935731840 183 NB :=
  (chkN_sound [] sk_nil 2 1892894641183 8211068935731840 183 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near197 : Good 3 57778903 249250794880 19 NB :=
  (good_split (chkN_sound [(2, 4217859919, 18444558821120, 75), (2, 307903774087, 1346702044736640, 75), (2, 4564533337, 19940063590400, 81), (2, 398038862767, 1738025792698240, 85), (2, 5142322367, 22432571539200, 91), (2, 457666690663, 1996748117783680, 91), (2, 589402589503, 2568030939648640, 103), (2, 6297900427, 27417587436800, 111), (2, 6529016039, 28414590616320, 115), (2, 7337920681, 31904101744640, 129), (2, 931915926487, 4052070172364160, 129)] (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 sk_nil))))))))))) 3 57778903 249250794880 19 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8609056547, 37387619232000, 151), (2, 8724614353, 37886120821760, 153), (2, 9071287771, 39381625591040, 159), (2, 1424192180047, 6183164468588160, 159), (2, 9417961189, 40877130360320, 165), (2, 1611395825767, 6993229551948160, 169), (2, 9995750219, 43369638309120, 175), (2, 1729264787887, 7503196678272640, 175), (2, 10342423637, 44865143078400, 181), (2, 1892894641183, 8211068935731840, 183)] (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 sk_nil)))))))))) 3 57778903 249250794880 129 183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 57778903 249250794880 183 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 2 71703618623 313617579955200 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 71703618623 313617579955200 75 1795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 71703618623 313617579955200 1795 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near199 : Good 2 77597066729 339046032384000 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 77597066729 339046032384000 81 1425 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 77597066729 339046032384000 1425 NB (by decide +kernel) rfl (by decide)))

private theorem near200 : Good 2 154211892107 669615913958400 159 NB :=
  (chkN_sound [] sk_nil 2 154211892107 669615913958400 159 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 160105340213 695044366387200 165 NB :=
  (chkN_sound [] sk_nil 2 160105340213 695044366387200 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near202 : Good 3 982241351 4238075404800 19 NB :=
  (good_split (chkN_sound [(2, 71703618623, 313617579955200, 75), (2, 77597066729, 339046032384000, 81), (2, 154211892107, 669615913958400, 159), (2, 160105340213, 695044366387200, 165)] (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 sk_nil)))) 3 982241351 4238075404800 19 189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 982241351 4238075404800 189 NB (by decide +kernel) rfl (by decide)))

private theorem near203 : Good 2 2187451488677 9510348378094080 133 NB :=
  (chkN_sound [] sk_nil 2 2187451488677 9510348378094080 133 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 2888771813291 12536368316578560 175 NB :=
  (chkN_sound [] sk_nil 2 2888771813291 12536368316578560 175 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 2988960431093 12968656879219200 181 NB :=
  (chkN_sound [] sk_nil 2 2988960431093 12968656879219200 181 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 3189337666697 13833234004500480 193 NB :=
  (chkN_sound [] sk_nil 2 3189337666697 13833234004500480 193 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 3222733872631 13977330192047360 195 NB :=
  (chkN_sound [] sk_nil 2 3222733872631 13977330192047360 195 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 3289526284499 14265522567141120 199 NB :=
  (chkN_sound [] sk_nil 2 3289526284499 14265522567141120 199 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 3322922490433 14409618754688000 201 NB :=
  (chkN_sound [] sk_nil 2 3322922490433 14409618754688000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near210 : Good 3 16698102967 72048093773440 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 16698102967 72048093773440 19 97 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2187451488677, 9510348378094080, 133)] (sk_cons near203 sk_nil) 3 16698102967 72048093773440 97 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 2888771813291, 12536368316578560, 175), (2, 2988960431093, 12968656879219200, 181), (2, 3189337666697, 13833234004500480, 193), (2, 3222733872631, 13977330192047360, 195), (2, 3289526284499, 14265522567141120, 199), (2, 3322922490433, 14409618754688000, 201)] (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 sk_nil)))))) 3 16698102967 72048093773440 137 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near211 : Good 2 178534811 779416166400 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 178534811 779416166400 49 885 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 178534811 779416166400 885 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near212 : Good 2 8391136117 36648797657600 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 8391136117 36648797657600 49 1145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8391136117 36648797657600 1145 NB (by decide +kernel) rfl (by decide)))

private theorem near213 : Good 2 780155339327 3392408864256000 61 NB :=
  (chkN_sound [] sk_nil 2 780155339327 3392408864256000 61 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 46029165020293 200152139228940800 61 NB :=
  (chkN_sound [] sk_nil 2 46029165020293 200152139228940800 61 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 231715393 1006745881600 63 NB :=
  (chkN_sound [] sk_nil 2 231715393 1006745881600 63 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 862212977353 3747108171315200 63 NB :=
  (chkN_sound [] sk_nil 2 862212977353 3747108171315200 63 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 52594991618533 228573614688064000 63 NB :=
  (chkN_sound [] sk_nil 2 52594991618533 228573614688064000 63 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 254507071 1104172902400 69 NB :=
  (chkN_sound [] sk_nil 2 254507071 1104172902400 69 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 1142482241719 4957736331776000 69 NB :=
  (chkN_sound [] sk_nil 2 1142482241719 4957736331776000 69 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 269701523 1169124249600 73 NB :=
  (chkN_sound [] sk_nil 2 269701523 1169124249600 73 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 19148808133 83024059558400 73 NB :=
  (chkN_sound [] sk_nil 2 19148808133 83024059558400 73 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 1359565377443 5894724466483200 73 NB :=
  (chkN_sound [] sk_nil 2 1359565377443 5894724466483200 73 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 338076557 1461405312000 91 NB :=
  (chkN_sound [] sk_nil 2 338076557 1461405312000 91 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 30088813573 130081310604800 91 NB :=
  (chkN_sound [] sk_nil 2 30088813573 130081310604800 91 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 2677904407997 11577252881664000 91 NB :=
  (chkN_sound [] sk_nil 2 2677904407997 11577252881664000 91 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 35741149717 154373114457600 99 NB :=
  (chkN_sound [] sk_nil 2 35741149717 154373114457600 99 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 383659913 1656259353600 103 NB :=
  (chkN_sound [] sk_nil 2 383659913 1656259353600 103 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 38749651213 167298432550400 103 NB :=
  (chkN_sound [] sk_nil 2 38749651213 167298432550400 103 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 3913714772513 16897157925427200 103 NB :=
  (chkN_sound [] sk_nil 2 3913714772513 16897157925427200 103 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 40299485317 173955945638400 105 NB :=
  (chkN_sound [] sk_nil 2 40299485317 173955945638400 105 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 414048817 1786162048000 111 NB :=
  (chkN_sound [] sk_nil 2 414048817 1786162048000 111 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 7781014292779 33525287370752000 129 NB :=
  (chkN_sound [] sk_nil 2 7781014292779 33525287370752000 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near233 : Good 3 3798613 16237836800 21 NB :=
  (good_split (chkN_sound [(2, 178534811, 779416166400, 49), (2, 8391136117, 36648797657600, 49), (2, 780155339327, 3392408864256000, 61), (2, 46029165020293, 200152139228940800, 61), (2, 231715393, 1006745881600, 63), (2, 862212977353, 3747108171315200, 63), (2, 52594991618533, 228573614688064000, 63), (2, 254507071, 1104172902400, 69), (2, 1142482241719, 4957736331776000, 69), (2, 269701523, 1169124249600, 73), (2, 19148808133, 83024059558400, 73), (2, 1359565377443, 5894724466483200, 73)] (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 sk_nil)))))))))))) 3 3798613 16237836800 21 73 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 338076557, 1461405312000, 91), (2, 30088813573, 130081310604800, 91), (2, 2677904407997, 11577252881664000, 91), (2, 35741149717, 154373114457600, 99), (2, 383659913, 1656259353600, 103), (2, 38749651213, 167298432550400, 103), (2, 3913714772513, 16897157925427200, 103), (2, 40299485317, 173955945638400, 105), (2, 414048817, 1786162048000, 111), (2, 7781014292779, 33525287370752000, 129)] (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 sk_nil)))))))))) 3 3798613 16237836800 73 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3798613 16237836800 129 NB (by decide +kernel) rfl (by decide))))

private theorem near234 : Good 2 251236465207 1095340331072640 61 NB :=
  (chkN_sound [] sk_nil 2 251236465207 1095340331072640 61 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 4402592467 19178509044480 63 NB :=
  (chkN_sound [] sk_nil 2 4402592467 19178509044480 63 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 4835634349 21034493790720 69 NB :=
  (chkN_sound [] sk_nil 2 4835634349 21034493790720 69 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 5268676231 22890478536960 75 NB :=
  (chkN_sound [] sk_nil 2 5268676231 22890478536960 75 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 384613364863 1671314263989120 75 NB :=
  (chkN_sound [] sk_nil 2 384613364863 1671314263989120 75 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 5701718113 24746463283200 81 NB :=
  (chkN_sound [] sk_nil 2 5701718113 24746463283200 81 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 571687457887 2478048967021440 91 NB :=
  (chkN_sound [] sk_nil 2 571687457887 2478048967021440 91 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 679081844623 2940807830417280 99 NB :=
  (chkN_sound [] sk_nil 2 679081844623 2940807830417280 99 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 7289538347 31551740686080 103 NB :=
  (chkN_sound [] sk_nil 2 7289538347 31551740686080 103 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 736243373047 3187035140085120 103 NB :=
  (chkN_sound [] sk_nil 2 736243373047 3187035140085120 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near244 : Good 3 72173647 309330791040 21 NB :=
  (good_split (chkN_sound [(2, 251236465207, 1095340331072640, 61), (2, 4402592467, 19178509044480, 63), (2, 4835634349, 21034493790720, 69), (2, 5268676231, 22890478536960, 75), (2, 384613364863, 1671314263989120, 75), (2, 5701718113, 24746463283200, 81), (2, 571687457887, 2478048967021440, 91), (2, 679081844623, 2940807830417280, 99), (2, 7289538347, 31551740686080, 103), (2, 736243373047, 3187035140085120, 103)] (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 sk_nil)))))))))) 3 72173647 309330791040 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 72173647 309330791040 103 NB (by decide +kernel) rfl (by decide)))

private theorem near245 : Good 2 80906658287 352685815296000 61 NB :=
  (chkN_sound [] sk_nil 2 80906658287 352685815296000 61 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 97362249803 423222978355200 73 NB :=
  (chkN_sound [] sk_nil 2 97362249803 423222978355200 73 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 6912719736013 30054709560140800 73 NB :=
  (chkN_sound [] sk_nil 2 6912719736013 30054709560140800 73 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 100104848389 434979172198400 75 NB :=
  (chkN_sound [] sk_nil 2 100104848389 434979172198400 75 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 7307653932397 31759357667404800 75 NB :=
  (chkN_sound [] sk_nil 2 7307653932397 31759357667404800 75 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 108332644147 470247753728000 81 NB :=
  (chkN_sound [] sk_nil 2 108332644147 470247753728000 81 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 122045637077 529028722944000 91 NB :=
  (chkN_sound [] sk_nil 2 122045637077 529028722944000 91 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 10862061699853 47089434438937600 91 NB :=
  (chkN_sound [] sk_nil 2 10862061699853 47089434438937600 91 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 12902555047837 55883067433651200 99 NB :=
  (chkN_sound [] sk_nil 2 12902555047837 55883067433651200 99 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 138501228593 599565886003200 103 NB :=
  (chkN_sound [] sk_nil 2 138501228593 599565886003200 103 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 13988624087893 60562032583244800 103 NB :=
  (chkN_sound [] sk_nil 2 13988624087893 60562032583244800 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near256 : Good 3 1371299293 5878096921600 21 NB :=
  (good_split (chkN_sound [(2, 80906658287, 352685815296000, 61), (2, 97362249803, 423222978355200, 73), (2, 6912719736013, 30054709560140800, 73), (2, 100104848389, 434979172198400, 75), (2, 7307653932397, 31759357667404800, 75), (2, 108332644147, 470247753728000, 81), (2, 122045637077, 529028722944000, 91), (2, 10862061699853, 47089434438937600, 91), (2, 12902555047837, 55883067433651200, 99), (2, 138501228593, 599565886003200, 103), (2, 13988624087893, 60562032583244800, 103)] (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 sk_nil))))))))))) 3 1371299293 5878096921600 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1371299293 5878096921600 103 NB (by decide +kernel) rfl (by decide)))

private theorem near257 : Good 2 1745663999989 7594556431352320 69 NB :=
  (chkN_sound [] sk_nil 2 1745663999989 7594556431352320 69 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 1849882746257 8041295044961280 73 NB :=
  (chkN_sound [] sk_nil 2 1849882746257 8041295044961280 73 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 1901992119391 8264664351765760 75 NB :=
  (chkN_sound [] sk_nil 2 1901992119391 8264664351765760 75 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 2058320238793 8934772272179200 81 NB :=
  (chkN_sound [] sk_nil 2 2058320238793 8934772272179200 81 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 2318867104463 10051618806201600 91 NB :=
  (chkN_sound [] sk_nil 2 2318867104463 10051618806201600 91 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 2631523343267 11391834647028480 103 NB :=
  (chkN_sound [] sk_nil 2 2631523343267 11391834647028480 103 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 2839960835803 12285311874246400 111 NB :=
  (chkN_sound [] sk_nil 2 2839960835803 12285311874246400 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 3 26054686567 111684653402240 21 NB :=
  (good_split (chkN_sound [(2, 1745663999989, 7594556431352320, 69), (2, 1849882746257, 8041295044961280, 73), (2, 1901992119391, 8264664351765760, 75), (2, 2058320238793, 8934772272179200, 81), (2, 2318867104463, 10051618806201600, 91), (2, 2631523343267, 11391834647028480, 103), (2, 2839960835803, 12285311874246400, 111)] (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil))))))) 3 26054686567 111684653402240 21 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 26054686567 111684653402240 125 NB (by decide +kernel) rfl (by decide)))

private theorem near265 : Good 2 170137877 740445358080 39 NB :=
  (chkN_sound [] sk_nil 2 170137877 740445358080 39 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 8502295529 36885870074880 45 NB :=
  (chkN_sound [] sk_nil 2 8502295529 36885870074880 45 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 365598707747 1586111898624000 45 NB :=
  (chkN_sound [] sk_nil 2 365598707747 1586111898624000 45 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 216121087 935299399680 49 NB :=
  (chkN_sound [] sk_nil 2 216121087 935299399680 49 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 10157691089 43978557189120 49 NB :=
  (chkN_sound [] sk_nil 2 10157691089 43978557189120 49 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 22438339615601 97149568130165760 49 NB :=
  (chkN_sound [] sk_nil 2 22438339615601 97149568130165760 49 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 36282964482401 156705926529039360 55 NB :=
  (chkN_sound [] sk_nil 2 36282964482401 156705926529039360 55 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 23180136161 99628871470080 73 NB :=
  (chkN_sound [] sk_nil 2 23180136161 99628871470080 73 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 335677433 1441919907840 75 NB :=
  (chkN_sound [] sk_nil 2 335677433 1441919907840 75 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 363267359 1558832332800 81 NB :=
  (chkN_sound [] sk_nil 2 363267359 1558832332800 81 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 2267151587519 9730231421337600 81 NB :=
  (chkN_sound [] sk_nil 2 2267151587519 9730231421337600 81 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 31677833369 135871723207680 85 NB :=
  (chkN_sound [] sk_nil 2 31677833369 135871723207680 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near277 : Good 3 4598321 19485404160 25 NB :=
  (good_split (chkN_sound [(2, 170137877, 740445358080, 39), (2, 8502295529, 36885870074880, 45), (2, 365598707747, 1586111898624000, 45), (2, 216121087, 935299399680, 49), (2, 10157691089, 43978557189120, 49), (2, 22438339615601, 97149568130165760, 49), (2, 36282964482401, 156705926529039360, 55)] (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 sk_nil))))))) 3 4598321 19485404160 25 57 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 23180136161, 99628871470080, 73), (2, 335677433, 1441919907840, 75), (2, 363267359, 1558832332800, 81), (2, 2267151587519, 9730231421337600, 81), (2, 31677833369, 135871723207680, 85)] (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 sk_nil))))) 3 4598321 19485404160 57 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4598321 19485404160 87 NB (by decide +kernel) rfl (by decide))))

private theorem near278 : Good 2 90002936933 392436039782400 39 NB :=
  (chkN_sound [] sk_nil 2 90002936933 392436039782400 39 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 143518196731 619635852288000 61 NB :=
  (chkN_sound [] sk_nil 2 143518196731 619635852288000 61 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 8467573607129 36568842549196800 61 NB :=
  (chkN_sound [] sk_nil 2 8467573607129 36568842549196800 61 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 148383220349 640290380697600 63 NB :=
  (chkN_sound [] sk_nil 2 148383220349 640290380697600 63 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 162978291203 702253965926400 69 NB :=
  (chkN_sound [] sk_nil 2 162978291203 702253965926400 69 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 177573362057 764217551155200 75 NB :=
  (chkN_sound [] sk_nil 2 177573362057 764217551155200 75 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 12962855430161 55798208498534400 75 NB :=
  (chkN_sound [] sk_nil 2 12962855430161 55798208498534400 75 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 192168432911 826181136384000 81 NB :=
  (chkN_sound [] sk_nil 2 192168432911 826181136384000 81 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 16757573852201 72012013300070400 85 NB :=
  (chkN_sound [] sk_nil 2 16757573852201 72012013300070400 85 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 19267926039089 82731713544652800 91 NB :=
  (chkN_sound [] sk_nil 2 19267926039089 82731713544652800 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near288 : Good 3 2432511809 10327264204800 25 NB :=
  (good_split (chkN_sound [(2, 90002936933, 392436039782400, 39), (2, 143518196731, 619635852288000, 61), (2, 8467573607129, 36568842549196800, 61), (2, 148383220349, 640290380697600, 63), (2, 162978291203, 702253965926400, 69), (2, 177573362057, 764217551155200, 75), (2, 12962855430161, 55798208498534400, 75), (2, 192168432911, 826181136384000, 81), (2, 16757573852201, 72012013300070400, 85), (2, 19267926039089, 82731713544652800, 91)] (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 sk_nil)))))))))) 3 2432511809 10327264204800 25 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2432511809 10327264204800 91 NB (by decide +kernel) rfl (by decide)))

private theorem near289 : Good 2 3412814068027 14726729093338880 63 NB :=
  (chkN_sound [] sk_nil 2 3412814068027 14726729093338880 63 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 3748500697669 16151896424952320 69 NB :=
  (chkN_sound [] sk_nil 2 3748500697669 16151896424952320 69 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 3972291784097 17102007979361280 73 NB :=
  (chkN_sound [] sk_nil 2 3972291784097 17102007979361280 73 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 4084187327311 17577063756565760 75 NB :=
  (chkN_sound [] sk_nil 2 4084187327311 17577063756565760 75 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 4419873956953 19002231088179200 81 NB :=
  (chkN_sound [] sk_nil 2 4419873956953 19002231088179200 81 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 4979351673023 21377509974201600 91 NB :=
  (chkN_sound [] sk_nil 2 4979351673023 21377509974201600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 3 55947771607 237527888602240 25 NB :=
  (good_split (chkN_sound [(2, 3412814068027, 14726729093338880, 63), (2, 3748500697669, 16151896424952320, 69), (2, 3972291784097, 17102007979361280, 73), (2, 4084187327311, 17577063756565760, 75), (2, 4419873956953, 19002231088179200, 81), (2, 4979351673023, 21377509974201600, 91)] (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 sk_nil)))))) 3 55947771607 237527888602240 25 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 55947771607 237527888602240 95 NB (by decide +kernel) rfl (by decide)))

private theorem near296 : Good 2 214521671 925556697600 39 NB :=
  (chkN_sound [] sk_nil 2 214521671 925556697600 39 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 10866166201163 46916493358099200 39 NB :=
  (chkN_sound [] sk_nil 2 10866166201163 46916493358099200 39 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 249308969 1071697228800 45 NB :=
  (chkN_sound [] sk_nil 2 249308969 1071697228800 45 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 10720285667 46107337593600 45 NB :=
  (chkN_sound [] sk_nil 2 10720285667 46107337593600 45 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 460972283681 1982639873280000 45 NB :=
  (chkN_sound [] sk_nil 2 460972283681 1982639873280000 45 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 19821808198283 85253538907795200 45 NB :=
  (chkN_sound [] sk_nil 2 19821808198283 85253538907795200 45 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 272500501 1169124249600 49 NB :=
  (chkN_sound [] sk_nil 2 272500501 1169124249600 49 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 12807523547 54973196486400 49 NB :=
  (chkN_sound [] sk_nil 2 12807523547 54973196486400 49 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 28291819515323 121436960162707200 49 NB :=
  (chkN_sound [] sk_nil 2 28291819515323 121436960162707200 49 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 45748085651723 195882408161299200 55 NB :=
  (chkN_sound [] sk_nil 2 45748085651723 195882408161299200 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near306 : Good 3 5797883 24356755200 31 NB :=
  (good_split (chkN_sound [(2, 214521671, 925556697600, 39), (2, 10866166201163, 46916493358099200, 39), (2, 249308969, 1071697228800, 45), (2, 10720285667, 46107337593600, 45), (2, 460972283681, 1982639873280000, 45), (2, 19821808198283, 85253538907795200, 45), (2, 272500501, 1169124249600, 49), (2, 12807523547, 54973196486400, 49), (2, 28291819515323, 121436960162707200, 49), (2, 45748085651723, 195882408161299200, 55)] (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 sk_nil)))))))))) 3 5797883 24356755200 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5797883 24356755200 55 NB (by decide +kernel) rfl (by decide)))

private theorem near307 : Good 2 10771127303027 46287431441548800 49 NB :=
  (chkN_sound [] sk_nil 2 10771127303027 46287431441548800 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near308 : Good 3 4876019603 20508387878400 31 NB :=
  (good_split (chkN_sound [(2, 10771127303027, 46287431441548800, 49)] (sk_cons near307 sk_nil) 3 4876019603 20508387878400 31 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4876019603 20508387878400 51 NB (by decide +kernel) rfl (by decide)))

private theorem near309 : Good 3 141404568487 594744060365440 31 NB :=
  (chkN_sound [] sk_nil 3 141404568487 594744060365440 31 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 21188829453337 90937108168314880 45 NB :=
  (chkN_sound [] sk_nil 2 21188829453337 90937108168314880 45 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 291293639 1247065866240 49 NB :=
  (chkN_sound [] sk_nil 2 291293639 1247065866240 49 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 13690801033 58638076252160 49 NB :=
  (chkN_sound [] sk_nil 2 13690801033 58638076252160 49 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 48903126041497 208941235372052480 55 NB :=
  (chkN_sound [] sk_nil 2 48903126041497 208941235372052480 55 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 365666483 1558832332800 61 NB :=
  (chkN_sound [] sk_nil 2 365666483 1558832332800 61 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 21574322497 91997088174080 61 NB :=
  (chkN_sound [] sk_nil 2 21574322497 91997088174080 61 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 1272885027323 5427854182809600 61 NB :=
  (chkN_sound [] sk_nil 2 1272885027323 5427854182809600 61 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 75100216612057 320243422766305280 61 NB :=
  (chkN_sound [] sk_nil 2 75100216612057 320243422766305280 61 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 85812881061817 365717783500902400 63 NB :=
  (chkN_sound [] sk_nil 2 85812881061817 365717783500902400 63 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 415248379 1766676643840 69 NB :=
  (chkN_sound [] sk_nil 2 415248379 1766676643840 69 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 1864049973331 7932378130841600 69 NB :=
  (chkN_sound [] sk_nil 2 1864049973331 7932378130841600 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near321 : Good 3 6197737 25980538880 33 NB :=
  (good_split (chkN_sound [(2, 21188829453337, 90937108168314880, 45), (2, 291293639, 1247065866240, 49), (2, 13690801033, 58638076252160, 49), (2, 48903126041497, 208941235372052480, 55), (2, 365666483, 1558832332800, 61), (2, 21574322497, 91997088174080, 61), (2, 1272885027323, 5427854182809600, 61), (2, 75100216612057, 320243422766305280, 61), (2, 85812881061817, 365717783500902400, 63), (2, 415248379, 1766676643840, 69), (2, 1864049973331, 7932378130841600, 69)] (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 sk_nil))))))))))) 3 6197737 25980538880 33 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6197737 25980538880 69 NB (by decide +kernel) rfl (by decide)))

private theorem near322 : Good 2 968526558727 4122144557074560 73 NB :=
  (chkN_sound [] sk_nil 2 968526558727 4122144557074560 73 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 3 192129847 806208597120 33 NB :=
  (chkN_sound [(2, 968526558727, 4122144557074560, 73)] (sk_cons near322 sk_nil) 3 192129847 806208597120 33 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 3 7397299 30851889920 39 NB :=
  (chkN_sound [] sk_nil 3 7397299 30851889920 39 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 3 369665023 1536911253120 45 NB :=
  (chkN_sound [] sk_nil 3 369665023 1536911253120 45 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 3 15895595989 66087995776000 45 NB :=
  (chkN_sound [] sk_nil 3 15895595989 66087995776000 45 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 3 975579983287 4047898672090240 49 NB :=
  (chkN_sound [] sk_nil 3 975579983287 4047898672090240 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near328 : Good 4 199927 811891840 17 NB :=
  (good_split (chkN_sound [(3, 3398759, 14614053120, 19), (3, 57778903, 249250794880, 19), (3, 982241351, 4238075404800, 19), (3, 16698102967, 72048093773440, 19), (3, 3798613, 16237836800, 21), (3, 72173647, 309330791040, 21), (3, 1371299293, 5878096921600, 21), (3, 26054686567, 111684653402240, 21), (3, 4598321, 19485404160, 25), (3, 2432511809, 10327264204800, 25), (3, 55947771607, 237527888602240, 25)] (sk_cons near175 (sk_cons near197 (sk_cons near202 (sk_cons near210 (sk_cons near233 (sk_cons near244 (sk_cons near256 (sk_cons near264 (sk_cons near277 (sk_cons near288 (sk_cons near295 sk_nil))))))))))) 4 199927 811891840 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 5797883, 24356755200, 31), (3, 4876019603, 20508387878400, 31), (3, 141404568487, 594744060365440, 31), (3, 6197737, 25980538880, 33), (3, 192129847, 806208597120, 33), (3, 7397299, 30851889920, 39), (3, 369665023, 1536911253120, 45), (3, 15895595989, 66087995776000, 45), (3, 975579983287, 4047898672090240, 49)] (sk_cons near306 (sk_cons near308 (sk_cons near309 (sk_cons near321 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 sk_nil))))))))) 4 199927 811891840 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near329 : Good 2 35037806531 153126458565120 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 35037806531 153126458565120 63 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35037806531 153126458565120 1515 NB (by decide +kernel) rfl (by decide)))

private theorem near330 : Good 2 45376831409 197582527180800 81 NB :=
  (chkN_sound [] sk_nil 2 45376831409 197582527180800 81 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 3956974576919 17221787025396480 85 NB :=
  (chkN_sound [] sk_nil 2 3956974576919 17221787025396480 85 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 4549745336591 19785420315567360 91 NB :=
  (chkN_sound [] sk_nil 2 4549745336591 19785420315567360 91 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 5859355154471 25446159719297280 103 NB :=
  (chkN_sound [] sk_nil 2 5859355154471 25446159719297280 103 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 62608539539 271675974873600 111 NB :=
  (chkN_sound [] sk_nil 2 62608539539 271675974873600 111 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 72947564417 316132043489280 129 NB :=
  (chkN_sound [] sk_nil 2 72947564417 316132043489280 129 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 9857111440631 42709933031719680 133 NB :=
  (chkN_sound [] sk_nil 2 9857111440631 42709933031719680 133 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 86732930921 375406801643520 153 NB :=
  (chkN_sound [] sk_nil 2 86732930921 375406801643520 153 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 93625614173 405044180720640 165 NB :=
  (chkN_sound [] sk_nil 2 93625614173 405044180720640 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near339 : Good 3 574390271 2469781589760 19 NB :=
  (good_split (chkN_sound [(2, 35037806531, 153126458565120, 63), (2, 45376831409, 197582527180800, 81), (2, 3956974576919, 17221787025396480, 85), (2, 4549745336591, 19785420315567360, 91), (2, 5859355154471, 25446159719297280, 103), (2, 62608539539, 271675974873600, 111), (2, 72947564417, 316132043489280, 129), (2, 9857111440631, 42709933031719680, 133), (2, 86732930921, 375406801643520, 153), (2, 93625614173, 405044180720640, 165)] (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 sk_nil)))))))))) 3 574390271 2469781589760 19 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 574390271 2469781589760 165 NB (by decide +kernel) rfl (by decide)))

private theorem near340 : Good 2 869052480023 3791114740281600 91 NB :=
  (chkN_sound [] sk_nil 2 869052480023 3791114740281600 91 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 1064345172163 4633584682566400 111 NB :=
  (chkN_sound [] sk_nil 2 1064345172163 4633584682566400 111 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 1103403710591 4802078671023360 115 NB :=
  (chkN_sound [] sk_nil 2 1103403710591 4802078671023360 115 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 1240108595089 5391807630622720 129 NB :=
  (chkN_sound [] sk_nil 2 1240108595089 5391807630622720 129 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 1279167133517 5560301619079680 133 NB :=
  (chkN_sound [] sk_nil 2 1279167133517 5560301619079680 133 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 1337754941159 5813042601765120 139 NB :=
  (chkN_sound [] sk_nil 2 1337754941159 5813042601765120 139 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 1454930556443 6318524567136000 151 NB :=
  (chkN_sound [] sk_nil 2 1454930556443 6318524567136000 151 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 1474459825657 6402771561364480 153 NB :=
  (chkN_sound [] sk_nil 2 1474459825657 6402771561364480 153 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 1533047633299 6655512544049920 159 NB :=
  (chkN_sound [] sk_nil 2 1533047633299 6655512544049920 159 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 1591635440941 6908253526735360 165 NB :=
  (chkN_sound [] sk_nil 2 1591635440941 6908253526735360 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near350 : Good 3 9764634607 42123497114240 19 NB :=
  (good_split (chkN_sound [(2, 869052480023, 3791114740281600, 91), (2, 1064345172163, 4633584682566400, 111), (2, 1103403710591, 4802078671023360, 115), (2, 1240108595089, 5391807630622720, 129), (2, 1279167133517, 5560301619079680, 133), (2, 1337754941159, 5813042601765120, 139), (2, 1454930556443, 6318524567136000, 151), (2, 1474459825657, 6402771561364480, 153), (2, 1533047633299, 6655512544049920, 159), (2, 1591635440941, 6908253526735360, 165)] (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 sk_nil)))))))))) 3 9764634607 42123497114240 19 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9764634607 42123497114240 165 NB (by decide +kernel) rfl (by decide)))

private theorem near351 : Good 2 30172383059 131721684787200 49 NB :=
  (chkN_sound [] sk_nil 2 30172383059 131721684787200 49 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 39159901417 170140509516800 63 NB :=
  (chkN_sound [] sk_nil 2 39159901417 170140509516800 63 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 43011694999 186605720115200 69 NB :=
  (chkN_sound [] sk_nil 2 43011694999 186605720115200 69 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 45579557387 197582527180800 73 NB :=
  (chkN_sound [] sk_nil 2 45579557387 197582527180800 73 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 3236148574477 14031103631603200 73 NB :=
  (chkN_sound [] sk_nil 2 3236148574477 14031103631603200 73 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 46863488581 203070930713600 75 NB :=
  (chkN_sound [] sk_nil 2 46863488581 203070930713600 75 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 3421034666413 14826922143859200 75 NB :=
  (chkN_sound [] sk_nil 2 3421034666413 14826922143859200 75 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 50715282163 219536141312000 81 NB :=
  (chkN_sound [] sk_nil 2 50715282163 219536141312000 81 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 57134938133 246978158976000 91 NB :=
  (chkN_sound [] sk_nil 2 57134938133 246978158976000 91 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 5085009493837 21983800350630400 91 NB :=
  (chkN_sound [] sk_nil 2 5085009493837 21983800350630400 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near361 : Good 3 641965597 2744201766400 21 NB :=
  (good_split (chkN_sound [(2, 30172383059, 131721684787200, 49), (2, 39159901417, 170140509516800, 63), (2, 43011694999, 186605720115200, 69), (2, 45579557387, 197582527180800, 73), (2, 3236148574477, 14031103631603200, 73), (2, 46863488581, 203070930713600, 75), (2, 3421034666413, 14826922143859200, 75), (2, 50715282163, 219536141312000, 81), (2, 57134938133, 246978158976000, 91), (2, 5085009493837, 21983800350630400, 91)] (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 sk_nil)))))))))) 3 641965597 2744201766400 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 641965597 2744201766400 91 NB (by decide +kernel) rfl (by decide)))

private theorem near362 : Good 2 817222204981 3554838968194560 69 NB :=
  (chkN_sound [] sk_nil 2 817222204981 3554838968194560 69 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 890406283039 3868501230094080 75 NB :=
  (chkN_sound [] sk_nil 2 890406283039 3868501230094080 75 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 963590361097 4182163491993600 81 NB :=
  (chkN_sound [] sk_nil 2 963590361097 4182163491993600 81 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 1231931980643 5332258452291840 103 NB :=
  (chkN_sound [] sk_nil 2 1231931980643 5332258452291840 103 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 1329510751387 5750474801491200 111 NB :=
  (chkN_sound [] sk_nil 2 1329510751387 5750474801491200 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near367 : Good 3 12197346343 52277043649920 21 NB :=
  (good_split (chkN_sound [(2, 817222204981, 3554838968194560, 69), (2, 890406283039, 3868501230094080, 75), (2, 963590361097, 4182163491993600, 81), (2, 1231931980643, 5332258452291840, 103), (2, 1329510751387, 5750474801491200, 111)] (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 sk_nil))))) 3 12197346343 52277043649920 21 145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12197346343 52277043649920 145 NB (by decide +kernel) rfl (by decide)))

private theorem near368 : Good 3 231749580517 993401039436800 21 NB :=
  (chkN_sound [] sk_nil 3 231749580517 993401039436800 21 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 36524463703 158066021744640 49 NB :=
  (chkN_sound [] sk_nil 2 36524463703 158066021744640 49 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 1716649794041 7432396064117760 49 NB :=
  (chkN_sound [] sk_nil 2 1716649794041 7432396064117760 49 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 45849858691 197582527180800 61 NB :=
  (chkN_sound [] sk_nil 2 45849858691 197582527180800 61 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 2705141662769 11660662145786880 61 NB :=
  (chkN_sound [] sk_nil 2 2705141662769 11660662145786880 61 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 47404091189 204168611420160 63 NB :=
  (chkN_sound [] sk_nil 2 47404091189 204168611420160 63 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 52066788683 223926864138240 69 NB :=
  (chkN_sound [] sk_nil 2 52066788683 223926864138240 69 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 56729486177 243685116856320 75 NB :=
  (chkN_sound [] sk_nil 2 56729486177 243685116856320 75 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 4141252490921 17792306572631040 75 NB :=
  (chkN_sound [] sk_nil 2 4141252490921 17792306572631040 75 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 61392183671 263443369574400 81 NB :=
  (chkN_sound [] sk_nil 2 61392183671 263443369574400 81 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 5353553839361 22962382700528640 85 NB :=
  (chkN_sound [] sk_nil 2 5353553839361 22962382700528640 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near379 : Good 3 777116249 3293042119680 25 NB :=
  (good_split (chkN_sound [(2, 36524463703, 158066021744640, 49), (2, 1716649794041, 7432396064117760, 49), (2, 45849858691, 197582527180800, 61), (2, 2705141662769, 11660662145786880, 61), (2, 47404091189, 204168611420160, 63), (2, 52066788683, 223926864138240, 69), (2, 56729486177, 243685116856320, 75), (2, 4141252490921, 17792306572631040, 75), (2, 61392183671, 263443369574400, 81), (2, 5353553839361, 22962382700528640, 85)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 sk_nil)))))))))) 3 777116249 3293042119680 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 777116249 3293042119680 85 NB (by decide +kernel) rfl (by decide)))

private theorem near380 : Good 3 411094495721 1745312323430400 25 NB :=
  (chkN_sound [] sk_nil 3 411094495721 1745312323430400 25 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 46052584669 197582527180800 49 NB :=
  (chkN_sound [] sk_nil 2 46052584669 197582527180800 49 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 2164471479443 9290495080147200 49 NB :=
  (chkN_sound [] sk_nil 2 2164471479443 9290495080147200 49 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 57810691393 246978158976000 61 NB :=
  (chkN_sound [] sk_nil 2 57810691393 246978158976000 61 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 3410830792187 14575827682233600 61 NB :=
  (chkN_sound [] sk_nil 2 3410830792187 14575827682233600 61 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 59770375847 255210764275200 63 NB :=
  (chkN_sound [] sk_nil 2 59770375847 255210764275200 63 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 65649429209 279908580172800 69 NB :=
  (chkN_sound [] sk_nil 2 65649429209 279908580172800 69 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 3 979842227 4116302649600 31 NB :=
  (chkN_sound [(2, 46052584669, 197582527180800, 49), (2, 2164471479443, 9290495080147200, 49), (2, 57810691393, 246978158976000, 61), (2, 3410830792187, 14575827682233600, 61), (2, 59770375847, 255210764275200, 63), (2, 65649429209, 279908580172800, 69)] (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 sk_nil)))))) 3 979842227 4116302649600 31 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 3 1047417553 4390722826240 33 NB :=
  (chkN_sound [] sk_nil 3 1047417553 4390722826240 33 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 3 32469944143 136249617701760 33 NB :=
  (chkN_sound [] sk_nil 3 32469944143 136249617701760 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near390 : Good 4 33787663 137210088320 17 NB :=
  (good_split (chkN_sound [(3, 574390271, 2469781589760, 19), (3, 9764634607, 42123497114240, 19), (3, 641965597, 2744201766400, 21), (3, 12197346343, 52277043649920, 21), (3, 231749580517, 993401039436800, 21), (3, 777116249, 3293042119680, 25), (3, 411094495721, 1745312323430400, 25), (3, 979842227, 4116302649600, 31), (3, 1047417553, 4390722826240, 33), (3, 32469944143, 136249617701760, 33)] (sk_cons near339 (sk_cons near350 (sk_cons near361 (sk_cons near367 (sk_cons near368 (sk_cons near379 (sk_cons near380 (sk_cons near387 (sk_cons near388 (sk_cons near389 sk_nil)))))))))) 4 33787663 137210088320 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 33787663 137210088320 33 NB (by decide +kernel) rfl (by decide)))

private theorem near391 : Good 4 5710115047 23188505293440 17 NB :=
  (chkN_sound [] sk_nil 4 5710115047 23188505293440 17 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 4 965009442943 3918857394958720 17 NB :=
  (chkN_sound [] sk_nil 4 965009442943 3918857394958720 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem seed1 {b : ℕ} (hb : 1 ≤ b)
    (h : 2187 * (7 ^ 1 * 13 ^ b) * 17 ^ 4 < NB) : Seed 1 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 1 * 13 ^ 11) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 91) (s := 367360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1183) (s := 4801920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near163 (by decide +kernel)
  · exact seed_of_checks (u := 15379) (s := 62451200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 199927) (s := 811891840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near328 (by decide +kernel)
  · exact seed_of_checks (u := 2599051) (s := 10554620160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 33787663) (s := 137210088320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near390 (by decide +kernel)
  · exact seed_of_checks (u := 439239619) (s := 1783731174400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 5710115047) (s := 23188505293440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near391 (by decide +kernel)
  · exact seed_of_checks (u := 74231495611) (s := 301450568840960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 965009442943) (s := 3918857394958720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near392 (by decide +kernel)

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 2187 * (7 ^ a * 13 ^ b) := by
  rw [show 2187 * (7 ^ a * 13 ^ b) = 3 ^ 7 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma7 (a b : ℕ) :
    ∑ d ∈ (2187 * (7 ^ a * 13 ^ b)).divisors, d = 3280 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 2187 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 2187) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (2187 : ℕ) = 3 ^ 7 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haeq : a = 1)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have h2457 : 2457 ∣ 2187 * (7 ^ a * 13 ^ b) :=
    (base_dvd ha hb).trans ⟨81, by ring⟩
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by decide)) (Nat.Coprime.pow_left b (by decide))
  have hcov : Cov (2187 * (7 ^ a * 13 ^ b)) := by
    rw [Nat.mul_comm 2187]
    exact cov3 ha hb 4
  have small : 2187 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 2187 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      2187 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  subst a
  obtain ⟨hg, hl⟩ := seed1 hb small
  exact core_gen hu0 (sigma7 1 b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd7

open Odd7

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro _ xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, haeq⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 7 := (he3_eq rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 2187 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ha hb (haeq rfl).symm hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

