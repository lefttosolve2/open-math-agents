import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,3,true),(7,4,true),(13,2,true)] 21 4 (10^21) →     closes [(3,3,true),(7,4,true),(13,1,false)] 17 4 (10^21)

/-
For each of the 10 possible exponents of 13, check two finite trees.
The first rules out the exceptional small excess values 2, 5, 6, 15 and 18.
The second verifies that the interval of sums of distinct proper divisors can
be lifted through the four remaining prime powers. Thus every admissible
abundant number is pseudoperfect, by complementing a set summing to the excess.

The interval argument and both search verifiers are adapted from the S105
proof by @adammcarter in PR #242664. Here the 3-part is 27 and the near-perfect test
retains the modulus 27. The new lift cutoff uses 49 = 27 + 1 * 22.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace Odd3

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
  | u, s, _, [] => s = 2 * (27 * u) + D ∧ 27 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (27 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  Nat.Coprime u 90 → s < 2 * (27 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (27 * (u * T)) + D ∧ 27 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (27 * (u * q ^ e * T)) + D := hW
        _ = 2 * (27 * (u * (q ^ e * T))) + D := by ring
    · calc 27 * (u * (q ^ e * T)) = 27 * (u * q ^ e * T) := by ring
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
    2 * (27 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 27 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (27 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (27 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (27 * u) * (q - 1) ^ ys.length)
          = 2 * (27 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 27 * u * q ^ ys.length ≤ 27 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 27 * (u * T) := by ring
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
    have h2 : 27 ∣ 2 * (27 * (u * T)) := ⟨2 * (u * T), by ring⟩
    have h3 : 27 ∣ D := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd hD0 h3
    omega
  · set g := Nat.gcd s u
    have hgs : g ∣ s * W := Dvd.dvd.mul_right (Nat.gcd_dvd_left s u) W
    rw [hW] at hgs
    have hgu : g ∣ 2 * (27 * (u * T)) :=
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
  !(Nat.beq (s % 27) 0) && Nat.beq (Nat.gcd s u) 1 && Nat.blt s (2 * (27 * u))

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
  let m := 27 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  lastD u s lo 2 && lastD u s lo 5 && lastD u s lo 6 && lastD u s lo 15 && lastD u s lo 18

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (27 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (27 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (27 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {u s : ℕ} (h1 : s % 27 ≠ 0) (h2 : Nat.gcd s u = 1) (h3 : s < 2 * (27 * u)) :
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
    have heq' : s * sigmaPE q e = 2 * (27 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 27 * u * q ^ e < NB := by
      calc 27 * u * q ^ e = 27 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (27 * u) - s) - 1) / (2 * (27 * u) - s)) = true then
        (s - D + (2 * (27 * u) - s) - 1) / (2 * (27 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (27 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (27 * u * q ^ j * q ^ k') NB = true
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
        have : T ≤ 27 * (u * q ^ j * T) := by
          have hp : 0 < 27 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 27 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 27 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hq17 hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 27 * u * q ^ j * q ^ k' ≤ 27 * (u * q ^ e * T) := by
        calc 27 * u * q ^ j * q ^ k' ≤ 27 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 27 * (u * q ^ e * T) := by ring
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

private def okL (x : ℕ) : Bool := Nat.blt (27 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 27 * x * x ≤ 27 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (27 * (u * q ^ e)) < s * sigmaPE q e ∧ 27 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (27 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 27 * u + 22 * q + 19 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (27 * (u * T)) < s * W ∧ 27 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (27 * (u * (q ^ e * T))) = 2 * (27 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 27 * (u * (q ^ e * T)) = 27 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 49 * u ≤ s) : 49 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 49 * (u * q ^ e) = (49 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 49 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 27 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 1 * u ≤ q := by omega
      have h1 : 27 * u * u ≤ 27 * (u * T) := by
        calc 27 * u * u = 27 * u * (1 * u) := by ring
          _ ≤ 27 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 27 * (u * T) := by ring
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
    have e1 : 2 * (27 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (27 * u) * (t - 1) ^ ys.length * T
          = 2 * (27 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 27 * u * t ^ ys.length ≤ 27 * u * T := Nat.mul_le_mul_left _ htT
      _ = 27 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 27 * u - 19) / 22 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    27 * u + 22 * q + 19 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 27 * u - 19) / 22 < q := by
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
      (if Nat.blt (s * se) (2 * (27 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 49 * u ≤ s)
    (hnext : ∀ u' s', 49 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (27 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 49 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  49 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 49 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 49 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 27 * u)
    (hs : ∑ d ∈ (27 * u).divisors, d = s) :
    ∑ d ∈ (27 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 27 * (u * q ^ e) = 27 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 27 * u) : ¬ q ∣ 27 * (u * p ^ k) := by
  rw [show 27 * (u * p ^ k) = 27 * u * p ^ k by ring]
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
    (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (27 * u0).divisors, d = S0)
    (hcov0 : Cov (27 * u0)) (h2457 : 2457 ∣ 27 * u0)
    (nd0 : ∀ q, q.Prime → 17 ≤ q → ¬ q ∣ 27 * u0) (hcop : Nat.Coprime u0 90)
    (hroot : Good 4 u0 S0 17 NB) (hlift : LG 4 u0 S0 17)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 27 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 27 * u0 ∣ 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 27 * u0 ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 27 * (u0 * q1 ^ e1) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 27 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 27 * u0) (by omega)
  have hP1 := propsum (N := 27 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot hcop hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨h17, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 19
  · simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hDs
    obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2457 hdvd1) (by omega) _ hsm
      ⟨by omega, hDs.1, hDs.2.1, hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2⟩
    exact finish T hT hs
  have hcs : CSol u0 S0 17 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨h17, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 27 * u := fun u => ⟨9 * u, by ring⟩
  have L1 : 22 * q1 + 19 ≤ ∑ d ∈ (27 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 h17 (nd0 q1 hq1 h17) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 27 * u0 * q1 ^ e1 = 27 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 22 * q2 + 19 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 27 * (u0 * q1 ^ e1) * q2 ^ e2 = 27 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 22 * q3 + 19 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 22 * q4 + 19 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs


/- Lift the exponent of 7 without losing the central interval.
   The divisors of 9 have subset sums in every residue class modulo 7. -/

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


/- A seed records the two checks for a given 7-exponent and 13-exponent. -/
private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 13 ^ b
  let s := 40 * sigmaPE 7 a * sigmaPE 13 b
  Good 4 u s 17 NB ∧ LG 4 u s 17

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 13 ^ b = u)
    (hs : 40 * sigmaPE 7 a * sigmaPE 13 b = s) (hinv : 49 * u ≤ s)
    (hg : Good 4 u s 17 NB) (hl : lchk [] 4 u s 17 0 = true) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s 17 0 hl rfl le_rfl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    27 * (7 ^ i * 13 ^ j) * 17 ^ 4 ≤ 27 * (7 ^ a * 13 ^ b) * 17 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))


/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 20287232693 1095246347760 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 20287232693 1095246347760 175 1895 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 20287232693 1095246347760 1895 3615 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 20287232693 1095246347760 3615 4807 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 20287232693 1095246347760 4807 5759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 20287232693 1095246347760 5759 6735 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 20287232693 1095246347760 6735 7699 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 20287232693 1095246347760 7699 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 3509691255889 189483912681720 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 3509691255889 189483912681720 175 1895 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3509691255889 189483912681720 1895 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 3841792082401 207360347323320 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 3841792082401 207360347323320 183 1903 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3841792082401 207360347323320 1903 2987 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3841792082401 207360347323320 2987 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 22398043031 1208547694080 193 NB :=
  (good_split (chkN_sound [] sk_nil 2 22398043031 1208547694080 193 1613 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 22398043031 1208547694080 1613 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 22632577513 1221136732560 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 22632577513 1221136732560 195 1495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 22632577513 1221136732560 1495 2239 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 22632577513 1221136732560 2239 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near5 : Good 2 4551024355969 245530311994680 199 NB :=
  (good_split (chkN_sound [] sk_nil 2 4551024355969 245530311994680 199 1453 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4551024355969 245530311994680 1453 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 23336180959 1258903848000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 23336180959 1258903848000 201 1333 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23336180959 1258903848000 1333 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near7 : Good 2 4643900010841 250528160271240 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 4643900010841 250528160271240 201 1525 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4643900010841 250528160271240 1525 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near8 : Good 2 24743387851 1334438078880 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 24743387851 1334438078880 213 1125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24743387851 1334438078880 1125 NB (by decide +kernel) rfl (by decide)))

private theorem near9 : Good 2 5831582627689 314430119595720 225 NB :=
  (chkN_sound [] sk_nil 2 5831582627689 314430119595720 225 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 2 26619663707 1435150386720 229 NB :=
  (good_split (chkN_sound [] sk_nil 2 26619663707 1435150386720 229 1215 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26619663707 1435150386720 1215 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near11 : Good 2 6042663661489 325785432304680 229 NB :=
  (good_split (chkN_sound [] sk_nil 2 6042663661489 325785432304680 229 1205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6042663661489 325785432304680 1205 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near12 : Good 2 26854198189 1447739425200 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 26854198189 1447739425200 231 979 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26854198189 1447739425200 979 NB (by decide +kernel) rfl (by decide)))

private theorem near13 : Good 2 6149611385281 331538622890040 231 NB :=
  (chkN_sound [] sk_nil 2 6149611385281 331538622890040 231 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 28026870599 1510684617600 241 NB :=
  (chkN_sound [] sk_nil 2 28026870599 1510684617600 241 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 6698422073161 361059918125640 241 NB :=
  (chkN_sound [] sk_nil 2 6698422073161 361059918125640 241 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near16 : Good 2 28261405081 1523273656080 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 28261405081 1523273656080 243 913 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28261405081 1523273656080 913 NB (by decide +kernel) rfl (by decide)))

private theorem near17 : Good 2 6810998624521 367115245634520 243 NB :=
  (chkN_sound [] sk_nil 2 6810998624521 367115245634520 243 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 7387953450241 398147225487720 253 NB :=
  (chkN_sound [] sk_nil 2 7387953450241 398147225487720 253 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 30137680937 1623985963920 259 NB :=
  (chkN_sound [] sk_nil 2 30137680937 1623985963920 259 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 7745384000809 417370687246680 259 NB :=
  (chkN_sound [] sk_nil 2 7745384000809 417370687246680 259 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 30841284383 1661753079360 265 NB :=
  (chkN_sound [] sk_nil 2 30841284383 1661753079360 265 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 8612223446281 463987896738120 273 NB :=
  (chkN_sound [] sk_nil 2 8612223446281 463987896738120 273 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 32483025757 1749876348720 279 NB :=
  (chkN_sound [] sk_nil 2 32483025757 1749876348720 279 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 32952094721 1775054425680 283 NB :=
  (chkN_sound [] sk_nil 2 32952094721 1775054425680 283 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 9259538616601 498796588135320 283 NB :=
  (chkN_sound [] sk_nil 2 9259538616601 498796588135320 283 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 33186629203 1787643464160 285 NB :=
  (chkN_sound [] sk_nil 2 33186629203 1787643464160 285 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 9391816064449 505909394876520 285 NB :=
  (chkN_sound [] sk_nil 2 9391816064449 505909394876520 285 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 33890232649 1825410579600 291 NB :=
  (chkN_sound [] sk_nil 2 33890232649 1825410579600 291 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 10067275372609 542228770891320 295 NB :=
  (chkN_sound [] sk_nil 2 10067275372609 542228770891320 295 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 11342204816761 610776085414920 313 NB :=
  (chkN_sound [] sk_nil 2 11342204816761 610776085414920 313 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 36704646433 1976479041360 315 NB :=
  (chkN_sound [] sk_nil 2 36704646433 1976479041360 315 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 37173715397 2001657118320 319 NB :=
  (chkN_sound [] sk_nil 2 37173715397 2001657118320 319 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 38815456771 2089780387680 333 NB :=
  (chkN_sound [] sk_nil 2 38815456771 2089780387680 333 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 13317923293129 716989803070680 339 NB :=
  (chkN_sound [] sk_nil 2 13317923293129 716989803070680 339 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 40691732627 2190492695520 349 NB :=
  (chkN_sound [] sk_nil 2 40691732627 2190492695520 349 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 14283267221041 768881819685240 351 NB :=
  (chkN_sound [] sk_nil 2 14283267221041 768881819685240 351 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 41395336073 2228259810960 355 NB :=
  (chkN_sound [] sk_nil 2 41395336073 2228259810960 355 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 14612553633769 786582007788120 355 NB :=
  (chkN_sound [] sk_nil 2 14612553633769 786582007788120 355 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 42333474001 2278615964880 363 NB :=
  (chkN_sound [] sk_nil 2 42333474001 2278615964880 363 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 43037077447 2316383080320 369 NB :=
  (chkN_sound [] sk_nil 2 43037077447 2316383080320 369 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 17201814315049 925753828184520 385 NB :=
  (chkN_sound [] sk_nil 2 17201814315049 925753828184520 385 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 17927933071321 964779847472520 393 NB :=
  (chkN_sound [] sk_nil 2 17927933071321 964779847472520 393 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 46555094677 2505218657520 399 NB :=
  (chkN_sound [] sk_nil 2 46555094677 2505218657520 399 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 18482372586769 994578101554680 399 NB :=
  (chkN_sound [] sk_nil 2 18482372586769 994578101554680 399 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 47024163641 2530396734480 403 NB :=
  (chkN_sound [] sk_nil 2 47024163641 2530396734480 403 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 47962301569 2580752888400 411 NB :=
  (chkN_sound [] sk_nil 2 47962301569 2580752888400 411 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 19616581341721 1055534225874840 411 NB :=
  (chkN_sound [] sk_nil 2 19616581341721 1055534225874840 411 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 49369508461 2656287119280 423 NB :=
  (chkN_sound [] sk_nil 2 49369508461 2656287119280 423 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 20784563062081 1118303171736120 423 NB :=
  (chkN_sound [] sk_nil 2 20784563062081 1118303171736120 423 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 21986317747849 1182884939138520 435 NB :=
  (chkN_sound [] sk_nil 2 21986317747849 1182884939138520 435 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 24921751324561 1340625591292920 463 NB :=
  (chkN_sound [] sk_nil 2 24921751324561 1340625591292920 463 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 54294732583 2920656927360 465 NB :=
  (chkN_sound [] sk_nil 2 54294732583 2920656927360 465 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 25138461185929 1352270451886920 465 NB :=
  (chkN_sound [] sk_nil 2 25138461185929 1352270451886920 465 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 25574695322449 1375711241536680 469 NB :=
  (chkN_sound [] sk_nil 2 25574695322449 1375711241536680 469 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 56171008439 3021369235200 481 NB :=
  (chkN_sound [] sk_nil 2 56171008439 3021369235200 481 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 26905913042281 1447242158180040 481 NB :=
  (chkN_sound [] sk_nil 2 26905913042281 1447242158180040 481 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 57109146367 3071725389120 489 NB :=
  (chkN_sound [] sk_nil 2 57109146367 3071725389120 489 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 57578215331 3096903466080 493 NB :=
  (chkN_sound [] sk_nil 2 57578215331 3096903466080 493 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 28270903727521 1520585896364520 493 NB :=
  (chkN_sound [] sk_nil 2 28270903727521 1520585896364520 493 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 28501685657809 1532986099267320 495 NB :=
  (chkN_sound [] sk_nil 2 28501685657809 1532986099267320 495 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 3 117267241 6294519240 19 NB :=
  (good_split (chkN_sound [(2, 20287232693, 1095246347760, 175), (2, 3509691255889, 189483912681720, 175), (2, 3841792082401, 207360347323320, 183), (2, 22398043031, 1208547694080, 193), (2, 22632577513, 1221136732560, 195), (2, 4551024355969, 245530311994680, 199), (2, 23336180959, 1258903848000, 201), (2, 4643900010841, 250528160271240, 201), (2, 24743387851, 1334438078880, 213), (2, 5831582627689, 314430119595720, 225)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 117267241 6294519240 19 225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 26619663707, 1435150386720, 229), (2, 6042663661489, 325785432304680, 229), (2, 26854198189, 1447739425200, 231), (2, 6149611385281, 331538622890040, 231), (2, 28026870599, 1510684617600, 241), (2, 6698422073161, 361059918125640, 241), (2, 28261405081, 1523273656080, 243), (2, 6810998624521, 367115245634520, 243), (2, 7387953450241, 398147225487720, 253), (2, 30137680937, 1623985963920, 259), (2, 7745384000809, 417370687246680, 259)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil))))))))))) 3 117267241 6294519240 225 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 30841284383, 1661753079360, 265), (2, 8612223446281, 463987896738120, 273), (2, 32483025757, 1749876348720, 279), (2, 32952094721, 1775054425680, 283), (2, 9259538616601, 498796588135320, 283), (2, 33186629203, 1787643464160, 285), (2, 9391816064449, 505909394876520, 285), (2, 33890232649, 1825410579600, 291), (2, 10067275372609, 542228770891320, 295), (2, 11342204816761, 610776085414920, 313)] (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 sk_nil)))))))))) 3 117267241 6294519240 259 313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 36704646433, 1976479041360, 315), (2, 37173715397, 2001657118320, 319), (2, 38815456771, 2089780387680, 333), (2, 13317923293129, 716989803070680, 339), (2, 40691732627, 2190492695520, 349), (2, 14283267221041, 768881819685240, 351), (2, 41395336073, 2228259810960, 355), (2, 14612553633769, 786582007788120, 355), (2, 42333474001, 2278615964880, 363), (2, 43037077447, 2316383080320, 369)] (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 sk_nil)))))))))) 3 117267241 6294519240 313 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 17201814315049, 925753828184520, 385), (2, 17927933071321, 964779847472520, 393), (2, 46555094677, 2505218657520, 399), (2, 18482372586769, 994578101554680, 399), (2, 47024163641, 2530396734480, 403), (2, 47962301569, 2580752888400, 411), (2, 19616581341721, 1055534225874840, 411), (2, 49369508461, 2656287119280, 423), (2, 20784563062081, 1118303171736120, 423), (2, 21986317747849, 1182884939138520, 435)] (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 sk_nil)))))))))) 3 117267241 6294519240 369 435 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 24921751324561, 1340625591292920, 463), (2, 54294732583, 2920656927360, 465), (2, 25138461185929, 1352270451886920, 465), (2, 25574695322449, 1375711241536680, 469), (2, 56171008439, 3021369235200, 481), (2, 26905913042281, 1447242158180040, 481), (2, 57109146367, 3071725389120, 489), (2, 57578215331, 3096903466080, 493), (2, 28270903727521, 1520585896364520, 493), (2, 28501685657809, 1532986099267320, 495)] (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 sk_nil)))))))))) 3 117267241 6294519240 435 495 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 117267241 6294519240 495 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near62 : Good 2 5863010248277 316590410900880 175 NB :=
  (good_split (chkN_sound [] sk_nil 2 5863010248277 316590410900880 175 1895 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5863010248277 316590410900880 1895 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near63 : Good 2 6473034435959 349341143063040 193 NB :=
  (good_split (chkN_sound [] sk_nil 2 6473034435959 349341143063040 193 1841 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6473034435959 349341143063040 1841 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 2 6540814901257 352980113303280 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 6540814901257 352980113303280 195 1723 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6540814901257 352980113303280 1723 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 2 6744156297151 363897024024000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 6744156297151 363897024024000 201 1525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6744156297151 363897024024000 1525 2271 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6744156297151 363897024024000 2271 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 2 7150839088939 385730845465440 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 7150839088939 385730845465440 213 1371 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7150839088939 385730845465440 1371 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near67 : Good 2 7693082811323 414842607387360 229 NB :=
  (good_split (chkN_sound [] sk_nil 2 7693082811323 414842607387360 229 1421 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7693082811323 414842607387360 1421 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near68 : Good 2 7760863276621 418481577627600 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 7760863276621 418481577627600 231 1267 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7760863276621 418481577627600 1267 NB (by decide +kernel) rfl (by decide)))

private theorem near69 : Good 2 8099765603111 436676428828800 241 NB :=
  (chkN_sound [] sk_nil 2 8099765603111 436676428828800 241 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 2 8167546068409 440315399069040 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 8167546068409 440315399069040 243 1183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8167546068409 440315399069040 1183 NB (by decide +kernel) rfl (by decide)))

private theorem near71 : Good 2 8709789790793 469427160990960 259 NB :=
  (chkN_sound [] sk_nil 2 8709789790793 469427160990960 259 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 8913131186687 480344071711680 265 NB :=
  (chkN_sound [] sk_nil 2 8913131186687 480344071711680 265 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 9387594443773 505816863393360 279 NB :=
  (chkN_sound [] sk_nil 2 9387594443773 505816863393360 279 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 9523155374369 513094803873840 283 NB :=
  (chkN_sound [] sk_nil 2 9523155374369 513094803873840 283 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 9590935839667 516733774114080 285 NB :=
  (chkN_sound [] sk_nil 2 9590935839667 516733774114080 285 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 9794277235561 527650684834800 291 NB :=
  (chkN_sound [] sk_nil 2 9794277235561 527650684834800 291 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 10607642819137 571318327717680 315 NB :=
  (chkN_sound [] sk_nil 2 10607642819137 571318327717680 315 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 11217667006819 604069059879840 333 NB :=
  (chkN_sound [] sk_nil 2 11217667006819 604069059879840 333 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 11963252125097 644097732522480 355 NB :=
  (chkN_sound [] sk_nil 2 11963252125097 644097732522480 355 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 12234373986289 658653613483440 363 NB :=
  (chkN_sound [] sk_nil 2 12234373986289 658653613483440 363 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 12437715382183 669570524204160 369 NB :=
  (chkN_sound [] sk_nil 2 12437715382183 669570524204160 369 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 13589983292249 731433018288240 403 NB :=
  (chkN_sound [] sk_nil 2 13589983292249 731433018288240 403 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 13861105153441 745988899249200 411 NB :=
  (chkN_sound [] sk_nil 2 13861105153441 745988899249200 411 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 14267787945229 767822720690640 423 NB :=
  (chkN_sound [] sk_nil 2 14267787945229 767822720690640 423 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 14810031667613 796934482612560 439 NB :=
  (chkN_sound [] sk_nil 2 14810031667613 796934482612560 439 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 14877812132911 800573452852800 441 NB :=
  (chkN_sound [] sk_nil 2 14877812132911 800573452852800 441 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 15013373063507 807851393333280 445 NB :=
  (chkN_sound [] sk_nil 2 15013373063507 807851393333280 445 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 15487836320593 833324185014960 459 NB :=
  (chkN_sound [] sk_nil 2 15487836320593 833324185014960 459 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 15691177716487 844241095735680 465 NB :=
  (chkN_sound [] sk_nil 2 15691177716487 844241095735680 465 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 16504543300063 887908738618560 489 NB :=
  (chkN_sound [] sk_nil 2 16504543300063 887908738618560 489 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 16640104230659 895186679099040 493 NB :=
  (chkN_sound [] sk_nil 2 16640104230659 895186679099040 493 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 3 33890232649 1819485120120 19 NB :=
  (good_split (chkN_sound [(2, 5863010248277, 316590410900880, 175), (2, 6473034435959, 349341143063040, 193), (2, 6540814901257, 352980113303280, 195), (2, 6744156297151, 363897024024000, 201), (2, 7150839088939, 385730845465440, 213), (2, 7693082811323, 414842607387360, 229), (2, 7760863276621, 418481577627600, 231), (2, 8099765603111, 436676428828800, 241), (2, 8167546068409, 440315399069040, 243), (2, 8709789790793, 469427160990960, 259)] (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 sk_nil)))))))))) 3 33890232649 1819485120120 19 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8913131186687, 480344071711680, 265), (2, 9387594443773, 505816863393360, 279), (2, 9523155374369, 513094803873840, 283), (2, 9590935839667, 516733774114080, 285), (2, 9794277235561, 527650684834800, 291), (2, 10607642819137, 571318327717680, 315), (2, 11217667006819, 604069059879840, 333), (2, 11963252125097, 644097732522480, 355), (2, 12234373986289, 658653613483440, 363), (2, 12437715382183, 669570524204160, 369)] (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 sk_nil)))))))))) 3 33890232649 1819485120120 259 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 13589983292249, 731433018288240, 403), (2, 13861105153441, 745988899249200, 411), (2, 14267787945229, 767822720690640, 423), (2, 14810031667613, 796934482612560, 439), (2, 14877812132911, 800573452852800, 441), (2, 15013373063507, 807851393333280, 445), (2, 15487836320593, 833324185014960, 459), (2, 15691177716487, 844241095735680, 465), (2, 16504543300063, 887908738618560, 489), (2, 16640104230659, 895186679099040, 493)] (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 sk_nil)))))))))) 3 33890232649 1819485120120 369 493 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 33890232649 1819485120120 493 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 2 516543937 27884515200 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 516543937 27884515200 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 516543937 27884515200 1789 3255 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 516543937 27884515200 3255 3769 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 516543937 27884515200 3769 4373 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 516543937 27884515200 4373 5157 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 516543937 27884515200 5157 5911 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 516543937 27884515200 5911 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near94 : Good 2 2318765733193 125201473248000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 2318765733193 125201473248000 69 1789 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2318765733193 125201473248000 1789 3509 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2318765733193 125201473248000 3509 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near95 : Good 2 38864149051 2096669503200 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 38864149051 2096669503200 73 1371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 38864149051 2096669503200 1371 2085 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 38864149051 2096669503200 2085 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 2 562801603 30344913600 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 562801603 30344913600 75 985 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 562801603 30344913600 985 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near97 : Good 2 41084517019 2215588759200 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 41084517019 2215588759200 75 1251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41084517019 2215588759200 1251 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 2 609059269 32805312000 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 609059269 32805312000 81 763 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 609059269 32805312000 763 NB (by decide +kernel) rfl (by decide)))

private theorem near99 : Good 2 3801138897829 204770757504000 81 NB :=
  (chkN_sound [] sk_nil 2 3801138897829 204770757504000 81 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 61067828731 3285041930400 91 NB :=
  (chkN_sound [] sk_nil 2 61067828731 3285041930400 91 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 483718271378251 26020854036674400 91 NB :=
  (chkN_sound [] sk_nil 2 483718271378251 26020854036674400 91 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 72539729899 3898501264800 99 NB :=
  (chkN_sound [] sk_nil 2 72539729899 3898501264800 99 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 682526318619691 36681038587010400 99 NB :=
  (chkN_sound [] sk_nil 2 682526318619691 36681038587010400 99 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 7943219922911 426716736105600 103 NB :=
  (chkN_sound [] sk_nil 2 7943219922911 426716736105600 103 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 81791263099 4393041343200 105 NB :=
  (chkN_sound [] sk_nil 2 81791263099 4393041343200 105 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 1010572733745211 54258428205746400 109 NB :=
  (chkN_sound [] sk_nil 2 1010572733745211 54258428205746400 109 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 840347599 45107304000 111 NB :=
  (chkN_sound [] sk_nil 2 840347599 45107304000 111 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 1088274510785371 58420183898018400 111 NB :=
  (chkN_sound [] sk_nil 2 1088274510785371 58420183898018400 111 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 1257031727886571 67457210818562400 115 NB :=
  (chkN_sound [] sk_nil 2 1257031727886571 67457210818562400 115 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 979120597 52488499200 129 NB :=
  (chkN_sound [] sk_nil 2 979120597 52488499200 129 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 124348315819 6666449464800 129 NB :=
  (chkN_sound [] sk_nil 2 124348315819 6666449464800 129 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 15792236109013 846639492096000 129 NB :=
  (chkN_sound [] sk_nil 2 15792236109013 846639492096000 129 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 1009959041 54128764800 133 NB :=
  (chkN_sound [] sk_nil 2 1009959041 54128764800 133 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 132304634371 7091278255200 133 NB :=
  (chkN_sound [] sk_nil 2 132304634371 7091278255200 133 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 17331907102601 928957861497600 133 NB :=
  (chkN_sound [] sk_nil 2 17331907102601 928957861497600 133 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 1256666593 67250889600 165 NB :=
  (chkN_sound [] sk_nil 2 1256666593 67250889600 165 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 215013341179 11505232984800 169 NB :=
  (chkN_sound [] sk_nil 2 215013341179 11505232984800 169 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 1333762703 71351553600 175 NB :=
  (chkN_sound [] sk_nil 2 1333762703 71351553600 175 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 230740947619 12344228839200 175 NB :=
  (chkN_sound [] sk_nil 2 230740947619 12344228839200 175 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 39918183938087 2135551999248000 175 NB :=
  (chkN_sound [] sk_nil 2 39918183938087 2135551999248000 175 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 252574565971 13508817415200 183 NB :=
  (chkN_sound [] sk_nil 2 252574565971 13508817415200 183 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 1472535701 78732748800 193 NB :=
  (chkN_sound [] sk_nil 2 1472535701 78732748800 193 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 53719574908181 2872328141721600 193 NB :=
  (chkN_sound [] sk_nil 2 53719574908181 2872328141721600 193 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 1487954923 79552881600 195 NB :=
  (chkN_sound [] sk_nil 2 1487954923 79552881600 195 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 55424832926827 2963344839600000 195 NB :=
  (chkN_sound [] sk_nil 2 55424832926827 2963344839600000 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near126 : Good 3 7709611 410066400 21 NB :=
  (good_split (chkN_sound [(2, 516543937, 27884515200, 69), (2, 2318765733193, 125201473248000, 69), (2, 38864149051, 2096669503200, 73), (2, 562801603, 30344913600, 75), (2, 41084517019, 2215588759200, 75), (2, 609059269, 32805312000, 81), (2, 3801138897829, 204770757504000, 81), (2, 61067828731, 3285041930400, 91), (2, 483718271378251, 26020854036674400, 91), (2, 72539729899, 3898501264800, 99), (2, 682526318619691, 36681038587010400, 99)] (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 sk_nil))))))))))) 3 7709611 410066400 21 99 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 7943219922911, 426716736105600, 103), (2, 81791263099, 4393041343200, 105), (2, 1010572733745211, 54258428205746400, 109), (2, 840347599, 45107304000, 111), (2, 1088274510785371, 58420183898018400, 111), (2, 1257031727886571, 67457210818562400, 115), (2, 979120597, 52488499200, 129), (2, 124348315819, 6666449464800, 129), (2, 15792236109013, 846639492096000, 129), (2, 1009959041, 54128764800, 133), (2, 132304634371, 7091278255200, 133), (2, 17331907102601, 928957861497600, 133)] (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 sk_nil)))))))))))) 3 7709611 410066400 99 133 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1256666593, 67250889600, 165), (2, 215013341179, 11505232984800, 169), (2, 1333762703, 71351553600, 175), (2, 230740947619, 12344228839200, 175), (2, 39918183938087, 2135551999248000, 175), (2, 252574565971, 13508817415200, 183), (2, 1472535701, 78732748800, 193), (2, 53719574908181, 2872328141721600, 193), (2, 1487954923, 79552881600, 195), (2, 55424832926827, 2963344839600000, 195)] (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 sk_nil)))))))))) 3 7709611 410066400 133 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7709611 410066400 195 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 2 1160288745889 62580048774120 91 NB :=
  (good_split (chkN_sound [] sk_nil 2 1160288745889 62580048774120 91 1371 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1160288745889 62580048774120 1371 NB (by decide +kernel) rfl (by decide)))

private theorem near128 : Good 2 1494269094409 80484613970760 103 NB :=
  (chkN_sound [] sk_nil 2 1494269094409 80484613970760 103 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 15966604381 859294141200 111 NB :=
  (chkN_sound [] sk_nil 2 15966604381 859294141200 111 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 4085253482401 219174688360440 169 NB :=
  (chkN_sound [] sk_nil 2 4085253482401 219174688360440 169 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 4384078004761 235157559386760 175 NB :=
  (chkN_sound [] sk_nil 2 4384078004761 235157559386760 175 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 28271143537 1515482394480 195 NB :=
  (chkN_sound [] sk_nil 2 28271143537 1515482394480 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 3 146482609 7811764920 21 NB :=
  (good_split (chkN_sound [(2, 1160288745889, 62580048774120, 91), (2, 1494269094409, 80484613970760, 103), (2, 15966604381, 859294141200, 111), (2, 4085253482401, 219174688360440, 169), (2, 4384078004761, 235157559386760, 175), (2, 28271143537, 1515482394480, 195)] (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 sk_nil)))))) 3 146482609 7811764920 21 197 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 146482609 7811764920 197 NB (by decide +kernel) rfl (by decide)))

private theorem near134 : Good 2 22045486171891 1189185178804800 91 NB :=
  (chkN_sound [] sk_nil 2 22045486171891 1189185178804800 91 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 26186842493539 1411257457857600 99 NB :=
  (chkN_sound [] sk_nil 2 26186842493539 1411257457857600 99 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 281100126671 15141291753600 103 NB :=
  (chkN_sound [] sk_nil 2 281100126671 15141291753600 103 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 28391112793771 1529418911150400 103 NB :=
  (chkN_sound [] sk_nil 2 28391112793771 1529418911150400 103 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 29526645978739 1590280966238400 105 NB :=
  (chkN_sound [] sk_nil 2 29526645978739 1590280966238400 105 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 303365483239 16328844048000 111 NB :=
  (chkN_sound [] sk_nil 2 303365483239 16328844048000 111 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 353462535517 19000836710400 129 NB :=
  (chkN_sound [] sk_nil 2 353462535517 19000836710400 129 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 47761973007931 2567042728382400 133 NB :=
  (chkN_sound [] sk_nil 2 47761973007931 2567042728382400 133 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 414692266079 22266605520000 151 NB :=
  (chkN_sound [] sk_nil 2 414692266079 22266605520000 151 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 436957622647 23454157814400 159 NB :=
  (chkN_sound [] sk_nil 2 436957622647 23454157814400 159 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 68602346755579 3682451220897600 159 NB :=
  (chkN_sound [] sk_nil 2 68602346755579 3682451220897600 159 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 537151727203 28798143139200 195 NB :=
  (chkN_sound [] sk_nil 2 537151727203 28798143139200 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 3 2783169571 148444036800 21 NB :=
  (good_split (chkN_sound [(2, 22045486171891, 1189185178804800, 91), (2, 26186842493539, 1411257457857600, 99), (2, 281100126671, 15141291753600, 103), (2, 28391112793771, 1529418911150400, 103), (2, 29526645978739, 1590280966238400, 105), (2, 303365483239, 16328844048000, 111), (2, 353462535517, 19000836710400, 129), (2, 47761973007931, 2567042728382400, 133), (2, 414692266079, 22266605520000, 151), (2, 436957622647, 23454157814400, 159), (2, 68602346755579, 3682451220897600, 159)] (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 sk_nil))))))))))) 3 2783169571 148444036800 21 159 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 537151727203, 28798143139200, 195)] (sk_cons near145 sk_nil) 3 2783169571 148444036800 159 197 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2783169571 148444036800 197 NB (by decide +kernel) rfl (by decide))))

private theorem near147 : Good 2 5340902406749 287686634657040 103 NB :=
  (chkN_sound [] sk_nil 2 5340902406749 287686634657040 103 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 5763944181541 310250292277200 111 NB :=
  (chkN_sound [] sk_nil 2 5763944181541 310250292277200 111 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 6927309062219 372300350732640 133 NB :=
  (chkN_sound [] sk_nil 2 6927309062219 372300350732640 133 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 7244590393313 389223093947760 139 NB :=
  (chkN_sound [] sk_nil 2 7244590393313 389223093947760 139 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 7879153055501 423068580378000 151 NB :=
  (chkN_sound [] sk_nil 2 7879153055501 423068580378000 151 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 8302194830293 445632237998160 159 NB :=
  (chkN_sound [] sk_nil 2 8302194830293 445632237998160 159 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 8619476161387 462554981213280 165 NB :=
  (chkN_sound [] sk_nil 2 8619476161387 462554981213280 165 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 9148278379877 490759553238480 175 NB :=
  (chkN_sound [] sk_nil 2 9148278379877 490759553238480 175 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 10100122373159 541527782883840 193 NB :=
  (chkN_sound [] sk_nil 2 10100122373159 541527782883840 193 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 10205882816857 547168697288880 195 NB :=
  (chkN_sound [] sk_nil 2 10205882816857 547168697288880 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 3 52880221849 2820457202520 21 NB :=
  (good_split (chkN_sound [(2, 5340902406749, 287686634657040, 103), (2, 5763944181541, 310250292277200, 111), (2, 6927309062219, 372300350732640, 133), (2, 7244590393313, 389223093947760, 139), (2, 7879153055501, 423068580378000, 151), (2, 8302194830293, 445632237998160, 159), (2, 8619476161387, 462554981213280, 165), (2, 9148278379877, 490759553238480, 175), (2, 10100122373159, 541527782883840, 193), (2, 10205882816857, 547168697288880, 195)] (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil)))))))))) 3 52880221849 2820457202520 21 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 52880221849 2820457202520 195 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 2 401305541 21651505920 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 401305541 21651505920 45 1383 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 401305541 21651505920 1383 2101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 401305541 21651505920 2101 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 2 742013945309 40055285952000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 742013945309 40055285952000 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 742013945309 40055285952000 1765 3257 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 742013945309 40055285952000 3257 4221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 742013945309 40055285952000 4221 5209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 742013945309 40055285952000 5209 NB (by decide +kernel) rfl (by decide))))))

private theorem near160 : Good 2 31906599648287 1722377788015680 45 NB :=
  (chkN_sound [] sk_nil 2 31906599648287 1722377788015680 45 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 20615905583 1110623837760 49 NB :=
  (chkN_sound [] sk_nil 2 20615905583 1110623837760 49 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 45540535432847 2453391677436480 49 NB :=
  (chkN_sound [] sk_nil 2 45540535432847 2453391677436480 49 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 625290029 33461418240 69 NB :=
  (chkN_sound [] sk_nil 2 625290029 33461418240 69 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 188064104992127 10066198941218880 69 NB :=
  (chkN_sound [] sk_nil 2 188064104992127 10066198941218880 69 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 47046075167 2516003403840 73 NB :=
  (chkN_sound [] sk_nil 2 47046075167 2516003403840 73 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 237159264916847 12683208588494400 73 NB :=
  (chkN_sound [] sk_nil 2 237159264916847 12683208588494400 73 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 681286151 36413896320 75 NB :=
  (chkN_sound [] sk_nil 2 681286151 36413896320 75 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 265031894603567 14168283411228480 75 NB :=
  (chkN_sound [] sk_nil 2 265031894603567 14168283411228480 75 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 1017262883 54128764800 111 NB :=
  (chkN_sound [] sk_nil 2 1017262883 54128764800 111 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 1521669986389007 80948652982274880 115 NB :=
  (chkN_sound [] sk_nil 2 1521669986389007 80948652982274880 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 3 9332687 492079680 25 NB :=
  (good_split (chkN_sound [(2, 401305541, 21651505920, 45), (2, 742013945309, 40055285952000, 45), (2, 31906599648287, 1722377788015680, 45), (2, 20615905583, 1110623837760, 49), (2, 45540535432847, 2453391677436480, 49), (2, 625290029, 33461418240, 69), (2, 188064104992127, 10066198941218880, 69), (2, 47046075167, 2516003403840, 73), (2, 237159264916847, 12683208588494400, 73), (2, 681286151, 36413896320, 75), (2, 265031894603567, 14168283411228480, 75)] (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 sk_nil))))))))))) 3 9332687 492079680 25 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1017262883, 54128764800, 111), (2, 1521669986389007, 80948652982274880, 115)] (sk_cons near169 (sk_cons near170 sk_nil)) 3 9332687 492079680 75 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9332687 492079680 115 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 10905814053407 588630634012800 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 10905814053407 588630634012800 49 1769 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10905814053407 588630634012800 1769 NB (by decide +kernel) rfl (by decide)))

private theorem near173 : Good 2 390022322417 20864178432000 81 NB :=
  (chkN_sound [] sk_nil 2 390022322417 20864178432000 81 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 34010933913047 1818573952579200 85 NB :=
  (chkN_sound [] sk_nil 2 34010933913047 1818573952579200 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near175 : Good 3 4936991423 260802230400 25 NB :=
  (good_split (chkN_sound [(2, 10905814053407, 588630634012800, 49), (2, 390022322417, 20864178432000, 81), (2, 34010933913047, 1818573952579200, 85)] (sk_cons near172 (sk_cons near173 (sk_cons near174 sk_nil))) 3 4936991423 260802230400 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4936991423 260802230400 85 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 2 5336887728263 287926646520960 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 5336887728263 287926646520960 49 1457 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5336887728263 287926646520960 1457 NB (by decide +kernel) rfl (by decide)))

private theorem near177 : Good 2 572409596556889 30670186326284760 73 NB :=
  (chkN_sound [] sk_nil 2 572409596556889 30670186326284760 73 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 8289208599217 443886913386480 75 NB :=
  (chkN_sound [] sk_nil 2 8289208599217 443886913386480 75 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 605112227742841 32409743149015560 75 NB :=
  (chkN_sound [] sk_nil 2 605112227742841 32409743149015560 75 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 8970513415591 479877744201600 81 NB :=
  (chkN_sound [] sk_nil 2 8970513415591 479877744201600 81 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 782251480000081 41827343878971960 85 NB :=
  (chkN_sound [] sk_nil 2 782251480000081 41827343878971960 85 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 899435908416409 48053757609987720 91 NB :=
  (chkN_sound [] sk_nil 2 899435908416409 48053757609987720 91 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 1068399502877161 57027471426557640 99 NB :=
  (chkN_sound [] sk_nil 2 1068399502877161 57027471426557640 99 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 11468631075629 611844123857040 103 NB :=
  (chkN_sound [] sk_nil 2 11468631075629 611844123857040 103 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 1158331738638529 61802254981363560 103 NB :=
  (chkN_sound [] sk_nil 2 1158331738638529 61802254981363560 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near186 : Good 3 113550802729 5998471802520 25 NB :=
  (good_split (chkN_sound [(2, 5336887728263, 287926646520960, 49), (2, 572409596556889, 30670186326284760, 73), (2, 8289208599217, 443886913386480, 75), (2, 605112227742841, 32409743149015560, 75), (2, 8970513415591, 479877744201600, 81), (2, 782251480000081, 41827343878971960, 85), (2, 899435908416409, 48053757609987720, 91), (2, 1068399502877161, 57027471426557640, 99), (2, 11468631075629, 611844123857040, 103), (2, 1158331738638529, 61802254981363560, 103)] (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 sk_nil)))))))))) 3 113550802729 5998471802520 25 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 113550802729 5998471802520 103 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near187 : Good 2 364786331 19683187200 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 364786331 19683187200 33 1489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 364786331 19683187200 1489 2203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 364786331 19683187200 2203 NB (by decide +kernel) rfl (by decide))))

private theorem near188 : Good 2 22053816609461 1184817766611600 39 NB :=
  (chkN_sound [] sk_nil 2 22053816609461 1184817766611600 39 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 33251580241061 1781577556938000 43 NB :=
  (chkN_sound [] sk_nil 2 33251580241061 1781577556938000 43 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 505993943 27064382400 45 NB :=
  (chkN_sound [] sk_nil 2 505993943 27064382400 45 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 935582800607 50069107440000 45 NB :=
  (chkN_sound [] sk_nil 2 935582800607 50069107440000 45 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 40230060426101 2152972235019600 45 NB :=
  (chkN_sound [] sk_nil 2 40230060426101 2152972235019600 45 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 25993967909 1388279797200 49 NB :=
  (chkN_sound [] sk_nil 2 25993967909 1388279797200 49 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 57420675110981 3066739596795600 49 NB :=
  (chkN_sound [] sk_nil 2 57420675110981 3066739596795600 49 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 92849664961781 4946766920211600 55 NB :=
  (chkN_sound [] sk_nil 2 92849664961781 4946766920211600 55 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 40961974781 2178067683600 61 NB :=
  (chkN_sound [] sk_nil 2 40961974781 2178067683600 61 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 142588634212661 7581890512587600 61 NB :=
  (chkN_sound [] sk_nil 2 142588634212661 7581890512587600 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 3 11767301 615099600 31 NB :=
  (good_split (chkN_sound [(2, 364786331, 19683187200, 33), (2, 22053816609461, 1184817766611600, 39), (2, 33251580241061, 1781577556938000, 43), (2, 505993943, 27064382400, 45), (2, 935582800607, 50069107440000, 45), (2, 40230060426101, 2152972235019600, 45), (2, 25993967909, 1388279797200, 49), (2, 57420675110981, 3066739596795600, 49), (2, 92849664961781, 4946766920211600, 55), (2, 40961974781, 2178067683600, 61), (2, 142588634212661, 7581890512587600, 61)] (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 sk_nil))))))))))) 3 11767301 615099600 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11767301 615099600 61 NB (by decide +kernel) rfl (by decide)))

private theorem near199 : Good 2 786825135310487 42158188464480000 45 NB :=
  (chkN_sound [] sk_nil 2 786825135310487 42158188464480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 21860927011469 1168931589242400 49 NB :=
  (chkN_sound [] sk_nil 2 21860927011469 1168931589242400 49 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 34449020790821 1833932989591200 61 NB :=
  (chkN_sound [] sk_nil 2 34449020790821 1833932989591200 61 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 663052109447 35218142697600 69 NB :=
  (chkN_sound [] sk_nil 2 663052109447 35218142697600 69 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 2976440919307583 158129460712224000 69 NB :=
  (chkN_sound [] sk_nil 2 2976440919307583 158129460712224000 69 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 49887249010781 2648093582541600 73 NB :=
  (chkN_sound [] sk_nil 2 49887249010781 2648093582541600 73 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 722429910293 38325625876800 75 NB :=
  (chkN_sound [] sk_nil 2 722429910293 38325625876800 75 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 781807711139 41433109056000 81 NB :=
  (chkN_sound [] sk_nil 2 781807711139 41433109056000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 3 9896300141 517913863200 31 NB :=
  (good_split (chkN_sound [(2, 786825135310487, 42158188464480000, 45), (2, 21860927011469, 1168931589242400, 49), (2, 34449020790821, 1833932989591200, 61), (2, 663052109447, 35218142697600, 69), (2, 2976440919307583, 158129460712224000, 69), (2, 49887249010781, 2648093582541600, 73), (2, 722429910293, 38325625876800, 75), (2, 781807711139, 41433109056000, 81)] (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil)))))))) 3 9896300141 517913863200 31 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9896300141 517913863200 87 NB (by decide +kernel) rfl (by decide)))

private theorem near208 : Good 2 530649509860561 28431956160875160 45 NB :=
  (chkN_sound [] sk_nil 2 530649509860561 28431956160875160 45 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 13488657092183 720937081733760 49 NB :=
  (chkN_sound [] sk_nil 2 13488657092183 720937081733760 49 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 633966883332601 33899062364022840 49 NB :=
  (chkN_sound [] sk_nil 2 633966883332601 33899062364022840 49 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 999021602933809 53184129300400920 61 NB :=
  (chkN_sound [] sk_nil 2 999021602933809 53184129300400920 61 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 19228511173963 1021327532456160 69 NB :=
  (chkN_sound [] sk_nil 2 19228511173963 1021327532456160 69 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 1446730221312649 76794818727181560 73 NB :=
  (chkN_sound [] sk_nil 2 1446730221312649 76794818727181560 73 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 20950467398497 1111444667672880 75 NB :=
  (chkN_sound [] sk_nil 2 20950467398497 1111444667672880 75 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 1529384120090281 81150480262656360 75 NB :=
  (chkN_sound [] sk_nil 2 1529384120090281 81150480262656360 75 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 22672423623031 1201561802889600 81 NB :=
  (chkN_sound [] sk_nil 2 22672423623031 1201561802889600 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 3 286992704089 15019522536120 31 NB :=
  (good_split (chkN_sound [(2, 530649509860561, 28431956160875160, 45), (2, 13488657092183, 720937081733760, 49), (2, 633966883332601, 33899062364022840, 49), (2, 999021602933809, 53184129300400920, 61), (2, 19228511173963, 1021327532456160, 69), (2, 1446730221312649, 76794818727181560, 73), (2, 20950467398497, 1111444667672880, 75), (2, 1529384120090281, 81150480262656360, 75), (2, 22672423623031, 1201561802889600, 81)] (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil))))))))) 3 286992704089 15019522536120 31 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 286992704089 15019522536120 85 NB (by decide +kernel) rfl (by decide)))

private theorem near218 : Good 2 23574769479079 1263805617719040 39 NB :=
  (chkN_sound [] sk_nil 2 23574769479079 1263805617719040 39 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 21145028359 1130471051520 43 NB :=
  (chkN_sound [] sk_nil 2 21145028359 1130471051520 43 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 540890077 28868674560 45 NB :=
  (chkN_sound [] sk_nil 2 540890077 28868674560 45 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 23258273311 1242009112320 45 NB :=
  (chkN_sound [] sk_nil 2 23258273311 1242009112320 45 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 1000105752373 53407047936000 45 NB :=
  (chkN_sound [] sk_nil 2 1000105752373 53407047936000 45 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 43004547352039 2296503717354240 45 NB :=
  (chkN_sound [] sk_nil 2 43004547352039 2296503717354240 45 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 591205433 31493099520 49 NB :=
  (chkN_sound [] sk_nil 2 591205433 31493099520 49 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 27786655351 1480831783680 49 NB :=
  (chkN_sound [] sk_nil 2 27786655351 1480831783680 49 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 67032633031 3544942014720 75 NB :=
  (chkN_sound [] sk_nil 2 67032633031 3544942014720 75 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 357216901422199 18891044548304640 75 NB :=
  (chkN_sound [] sk_nil 2 357216901422199 18891044548304640 75 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 993728281 52488499200 81 NB :=
  (chkN_sound [] sk_nil 2 993728281 52488499200 81 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 6201858201721 327633212006400 81 NB :=
  (chkN_sound [] sk_nil 2 6201858201721 327633212006400 81 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 86655621871 4575028811520 85 NB :=
  (chkN_sound [] sk_nil 2 86655621871 4575028811520 85 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 596970579069319 31517428595485440 85 NB :=
  (chkN_sound [] sk_nil 2 596970579069319 31517428595485440 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near232 : Good 3 12578839 656106240 33 NB :=
  (good_split (chkN_sound [(2, 23574769479079, 1263805617719040, 39), (2, 21145028359, 1130471051520, 43), (2, 540890077, 28868674560, 45), (2, 23258273311, 1242009112320, 45), (2, 1000105752373, 53407047936000, 45), (2, 43004547352039, 2296503717354240, 45), (2, 591205433, 31493099520, 49), (2, 27786655351, 1480831783680, 49)] (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 sk_nil)))))))) 3 12578839 656106240 33 53 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 67032633031, 3544942014720, 75), (2, 357216901422199, 18891044548304640, 75), (2, 993728281, 52488499200, 81), (2, 6201858201721, 327633212006400, 81), (2, 86655621871, 4575028811520, 85), (2, 596970579069319, 31517428595485440, 85)] (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 sk_nil)))))) 3 12578839 656106240 53 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12578839 656106240 85 NB (by decide +kernel) rfl (by decide))))

private theorem near233 : Good 2 16767592387 895831057440 45 NB :=
  (chkN_sound [] sk_nil 2 16767592387 895831057440 45 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 31003278323563 1657287456264000 45 NB :=
  (chkN_sound [] sk_nil 2 31003278323563 1657287456264000 45 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 1333140967913209 71263380979148760 45 NB :=
  (chkN_sound [] sk_nil 2 1333140967913209 71263380979148760 45 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 861386315881 45952061287320 49 NB :=
  (chkN_sound [] sk_nil 2 861386315881 45952061287320 49 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 3076845794078329 163737985059003960 55 NB :=
  (chkN_sound [] sk_nil 2 3076845794078329 163737985059003960 55 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 1357395095329 72094040327160 61 NB :=
  (chkN_sound [] sk_nil 2 1357395095329 72094040327160 61 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 4725092326840249 250960575966649560 61 NB :=
  (chkN_sound [] sk_nil 2 4725092326840249 250960575966649560 61 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 26126248603 1384466179680 69 NB :=
  (chkN_sound [] sk_nil 2 26126248603 1384466179680 69 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 117280729978867 6216253146763200 69 NB :=
  (chkN_sound [] sk_nil 2 117280729978867 6216253146763200 69 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 1965707749369 104099640833880 73 NB :=
  (chkN_sound [] sk_nil 2 1965707749369 104099640833880 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near243 : Good 3 389944009 20359796760 33 NB :=
  (good_split (chkN_sound [(2, 16767592387, 895831057440, 45), (2, 31003278323563, 1657287456264000, 45), (2, 1333140967913209, 71263380979148760, 45), (2, 861386315881, 45952061287320, 49), (2, 3076845794078329, 163737985059003960, 55), (2, 1357395095329, 72094040327160, 61), (2, 4725092326840249, 250960575966649560, 61), (2, 26126248603, 1384466179680, 69), (2, 117280729978867, 6216253146763200, 69), (2, 1965707749369, 104099640833880, 73)] (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 sk_nil)))))))))) 3 389944009 20359796760 33 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 389944009 20359796760 73 NB (by decide +kernel) rfl (by decide)))

private theorem near244 : Good 2 827792249561641 44161411728898200 49 NB :=
  (chkN_sound [] sk_nil 2 827792249561641 44161411728898200 49 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 22109435366291 1173985247556000 61 NB :=
  (chkN_sound [] sk_nil 2 22109435366291 1173985247556000 61 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 1304456686611169 69284696026596600 61 NB :=
  (chkN_sound [] sk_nil 2 1304456686611169 69284696026596600 61 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 25107324907483 1330516613896800 69 NB :=
  (chkN_sound [] sk_nil 2 25107324907483 1330516613896800 69 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 27355742063377 1447915138652400 75 NB :=
  (chkN_sound [] sk_nil 2 27355742063377 1447915138652400 75 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 1996969170626521 105717371542417800 75 NB :=
  (chkN_sound [] sk_nil 2 1996969170626521 105717371542417800 75 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 29604159219271 1565313663408000 81 NB :=
  (chkN_sound [] sk_nil 2 29604159219271 1565313663408000 81 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 3 374736192649 19566420792600 33 NB :=
  (chkN_sound [(2, 827792249561641, 44161411728898200, 49), (2, 22109435366291, 1173985247556000, 61), (2, 1304456686611169, 69284696026596600, 61), (2, 25107324907483, 1330516613896800, 69), (2, 27355742063377, 1447915138652400, 75), (2, 1996969170626521, 105717371542417800, 75), (2, 29604159219271, 1565313663408000, 81)] (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 sk_nil))))))) 3 374736192649 19566420792600 33 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 73260861348493 3884536822607760 49 NB :=
  (chkN_sound [] sk_nil 2 73260861348493 3884536822607760 49 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 118463365640893 6265904765601360 55 NB :=
  (chkN_sound [] sk_nil 2 118463365640893 6265904765601360 55 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 885793727 46747569600 61 NB :=
  (chkN_sound [] sk_nil 2 885793727 46747569600 61 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 52261829893 2758885732560 61 NB :=
  (chkN_sound [] sk_nil 2 52261829893 2758885732560 61 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 3083447963687 162775037347200 61 NB :=
  (chkN_sound [] sk_nil 2 3083447963687 162775037347200 61 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 181923429857533 9603727982610960 61 NB :=
  (chkN_sound [] sk_nil 2 181923429857533 9603727982610960 61 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 1005901351 52980578880 69 NB :=
  (chkN_sound [] sk_nil 2 1005901351 52980578880 69 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 4515491164639 237882799171200 69 NB :=
  (chkN_sound [] sk_nil 2 4515491164639 237882799171200 69 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 302537908030813 15938148323596560 69 NB :=
  (chkN_sound [] sk_nil 2 302537908030813 15938148323596560 69 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 75682816573 3983672056080 73 NB :=
  (chkN_sound [] sk_nil 2 75682816573 3983672056080 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near262 : Good 3 15013453 779126160 39 NB :=
  (good_split (chkN_sound [(2, 73260861348493, 3884536822607760, 49), (2, 118463365640893, 6265904765601360, 55), (2, 885793727, 46747569600, 61), (2, 52261829893, 2758885732560, 61), (2, 3083447963687, 162775037347200, 61), (2, 181923429857533, 9603727982610960, 61), (2, 1005901351, 52980578880, 69), (2, 4515491164639, 237882799171200, 69), (2, 302537908030813, 15938148323596560, 69), (2, 75682816573, 3983672056080, 73)] (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 sk_nil)))))))))) 3 15013453 779126160 39 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15013453 779126160 73 NB (by decide +kernel) rfl (by decide)))

private theorem near263 : Good 3 20553417157 1067402839200 39 NB :=
  (chkN_sound [] sk_nil 3 20553417157 1067402839200 39 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 682097689 35327220360 43 NB :=
  (chkN_sound [] sk_nil 3 682097689 35327220360 43 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 3 17448067 902146080 45 NB :=
  (chkN_sound [] sk_nil 3 17448067 902146080 45 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 3 750266881 38812784760 45 NB :=
  (chkN_sound [] sk_nil 3 750266881 38812784760 45 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 3 32261475883 1668970248000 45 NB :=
  (chkN_sound [] sk_nil 3 32261475883 1668970248000 45 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 3 1387243462969 71765741167320 45 NB :=
  (chkN_sound [] sk_nil 3 1387243462969 71765741167320 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near269 : Good 4 405769 20503320 17 NB :=
  (good_split (chkN_sound [(3, 117267241, 6294519240, 19), (3, 33890232649, 1819485120120, 19), (3, 7709611, 410066400, 21), (3, 146482609, 7811764920, 21), (3, 2783169571, 148444036800, 21), (3, 52880221849, 2820457202520, 21), (3, 9332687, 492079680, 25), (3, 4936991423, 260802230400, 25), (3, 113550802729, 5998471802520, 25), (3, 11767301, 615099600, 31), (3, 9896300141, 517913863200, 31), (3, 286992704089, 15019522536120, 31)] (sk_cons near61 (sk_cons near92 (sk_cons near126 (sk_cons near133 (sk_cons near146 (sk_cons near157 (sk_cons near171 (sk_cons near175 (sk_cons near186 (sk_cons near198 (sk_cons near207 (sk_cons near217 sk_nil)))))))))))) 4 405769 20503320 17 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 12578839, 656106240, 33), (3, 389944009, 20359796760, 33), (3, 374736192649, 19566420792600, 33), (3, 15013453, 779126160, 39), (3, 20553417157, 1067402839200, 39), (3, 682097689, 35327220360, 43), (3, 17448067, 902146080, 45), (3, 750266881, 38812784760, 45), (3, 32261475883, 1668970248000, 45), (3, 1387243462969, 71765741167320, 45)] (sk_cons near232 (sk_cons near243 (sk_cons near251 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 sk_nil)))))))))) 4 405769 20503320 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 405769 20503320 45 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near270 : Good 2 148053340799 7987114690560 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 148053340799 7987114690560 129 1473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 148053340799 7987114690560 1473 NB (by decide +kernel) rfl (by decide)))

private theorem near271 : Good 2 20005853397257 1079071674561360 133 NB :=
  (chkN_sound [] sk_nil 2 20005853397257 1079071674561360 133 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 176031924887 9484698695040 153 NB :=
  (chkN_sound [] sk_nil 2 176031924887 9484698695040 153 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 183026570909 9859094696160 159 NB :=
  (chkN_sound [] sk_nil 2 183026570909 9859094696160 159 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 190021216931 10233490697280 165 NB :=
  (chkN_sound [] sk_nil 2 190021216931 10233490697280 165 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 34890460132073 1878407136952560 175 NB :=
  (chkN_sound [] sk_nil 2 34890460132073 1878407136952560 175 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 224994447041 12105470702880 195 NB :=
  (chkN_sound [] sk_nil 2 224994447041 12105470702880 195 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 231989093063 12479866704000 201 NB :=
  (chkN_sound [] sk_nil 2 231989093063 12479866704000 201 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 245978385107 13228658706240 213 NB :=
  (chkN_sound [] sk_nil 2 245978385107 13228658706240 213 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 60071185811273 3229602304994640 229 NB :=
  (chkN_sound [] sk_nil 2 60071185811273 3229602304994640 229 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 76998229184513 4137512607710640 259 NB :=
  (chkN_sound [] sk_nil 2 76998229184513 4137512607710640 259 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 322919491349 17347014718560 279 NB :=
  (chkN_sound [] sk_nil 2 322919491349 17347014718560 279 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 92050707423857 4944710386125360 283 NB :=
  (chkN_sound [] sk_nil 2 92050707423857 4944710386125360 283 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 329914137371 17721410719680 285 NB :=
  (chkN_sound [] sk_nil 2 329914137371 17721410719680 285 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 336908783393 18095806720800 291 NB :=
  (chkN_sound [] sk_nil 2 336908783393 18095806720800 291 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 112754859648977 6054794529446160 313 NB :=
  (chkN_sound [] sk_nil 2 112754859648977 6054794529446160 313 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 364887367481 19593390725280 315 NB :=
  (chkN_sound [] sk_nil 2 364887367481 19593390725280 315 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near287 : Good 3 1165774337 62399333520 19 NB :=
  (good_split (chkN_sound [(2, 148053340799, 7987114690560, 129), (2, 20005853397257, 1079071674561360, 133), (2, 176031924887, 9484698695040, 153), (2, 183026570909, 9859094696160, 159), (2, 190021216931, 10233490697280, 165), (2, 34890460132073, 1878407136952560, 175), (2, 224994447041, 12105470702880, 195), (2, 231989093063, 12479866704000, 201), (2, 245978385107, 13228658706240, 213), (2, 60071185811273, 3229602304994640, 229)] (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 sk_nil)))))))))) 3 1165774337 62399333520 19 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 76998229184513, 4137512607710640, 259), (2, 322919491349, 17347014718560, 279), (2, 92050707423857, 4944710386125360, 283), (2, 329914137371, 17721410719680, 285), (2, 336908783393, 18095806720800, 291), (2, 112754859648977, 6054794529446160, 313), (2, 364887367481, 19593390725280, 315)] (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 sk_nil))))))) 3 1165774337 62399333520 229 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1165774337 62399333520 315 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near288 : Good 2 3785269272239 204337017500160 193 NB :=
  (good_split (chkN_sound [] sk_nil 2 3785269272239 204337017500160 193 1913 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3785269272239 204337017500160 1913 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near289 : Good 2 3824905599697 206465528099120 195 NB :=
  (good_split (chkN_sound [] sk_nil 2 3824905599697 206465528099120 195 1915 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3824905599697 206465528099120 1915 3001 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3824905599697 206465528099120 3001 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near290 : Good 2 3904178254613 210722549297040 199 NB :=
  (good_split (chkN_sound [] sk_nil 2 3904178254613 210722549297040 199 1919 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3904178254613 210722549297040 1919 2931 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3904178254613 210722549297040 2931 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near291 : Good 2 3943814582071 212851059896000 201 NB :=
  (good_split (chkN_sound [] sk_nil 2 3943814582071 212851059896000 201 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3943814582071 212851059896000 1879 2555 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3943814582071 212851059896000 2555 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 2 4181632546819 225622123489760 213 NB :=
  (good_split (chkN_sound [] sk_nil 2 4181632546819 225622123489760 213 1501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4181632546819 225622123489760 1501 2177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4181632546819 225622123489760 2177 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 2 4498723166483 242650208281440 229 NB :=
  (good_split (chkN_sound [] sk_nil 2 4498723166483 242650208281440 229 1335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4498723166483 242650208281440 1335 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 2 4538359493941 244778718880400 231 NB :=
  (good_split (chkN_sound [] sk_nil 2 4538359493941 244778718880400 231 1303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4538359493941 244778718880400 1303 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 2 4736541131231 255421271875200 241 NB :=
  (good_split (chkN_sound [] sk_nil 2 4736541131231 255421271875200 241 1251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4736541131231 255421271875200 1251 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near296 : Good 2 4776177458689 257549782474160 243 NB :=
  (good_split (chkN_sound [] sk_nil 2 4776177458689 257549782474160 243 1203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4776177458689 257549782474160 1203 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near297 : Good 2 5093268078353 274577867265840 259 NB :=
  (good_split (chkN_sound [] sk_nil 2 5093268078353 274577867265840 259 1183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5093268078353 274577867265840 1183 NB (by decide +kernel) rfl (by decide)))

private theorem near298 : Good 2 5212177060727 280963399062720 265 NB :=
  (chkN_sound [] sk_nil 2 5212177060727 280963399062720 265 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 5489631352933 295862973255440 279 NB :=
  (chkN_sound [] sk_nil 2 5489631352933 295862973255440 279 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 5568904007849 300119994453360 283 NB :=
  (chkN_sound [] sk_nil 2 5568904007849 300119994453360 283 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 5608540335307 302248505052320 285 NB :=
  (chkN_sound [] sk_nil 2 5608540335307 302248505052320 285 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 5727449317681 308634036849200 291 NB :=
  (chkN_sound [] sk_nil 2 5727449317681 308634036849200 291 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 6203085247177 334176164036720 315 NB :=
  (chkN_sound [] sk_nil 2 6203085247177 334176164036720 315 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 6282357902093 338433185234640 319 NB :=
  (chkN_sound [] sk_nil 2 6282357902093 338433185234640 319 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 6559812194299 353332759427360 333 NB :=
  (chkN_sound [] sk_nil 2 6559812194299 353332759427360 333 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 6876902813963 370360844219040 349 NB :=
  (chkN_sound [] sk_nil 2 6876902813963 370360844219040 349 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 6995811796337 376746376015920 355 NB :=
  (chkN_sound [] sk_nil 2 6995811796337 376746376015920 355 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 7273266088543 391645950208640 369 NB :=
  (chkN_sound [] sk_nil 2 7273266088543 391645950208640 369 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 7511084053291 404417013802400 381 NB :=
  (chkN_sound [] sk_nil 2 7511084053291 404417013802400 381 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 7590356708207 408674035000320 385 NB :=
  (chkN_sound [] sk_nil 2 7590356708207 408674035000320 385 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 7867811000413 423573609193040 399 NB :=
  (chkN_sound [] sk_nil 2 7867811000413 423573609193040 399 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 7947083655329 427830630390960 403 NB :=
  (chkN_sound [] sk_nil 2 7947083655329 427830630390960 403 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 8105628965161 436344672786800 411 NB :=
  (chkN_sound [] sk_nil 2 8105628965161 436344672786800 411 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 8343446929909 449115736380560 423 NB :=
  (chkN_sound [] sk_nil 2 8343446929909 449115736380560 423 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 8660537549573 466143821172240 439 NB :=
  (chkN_sound [] sk_nil 2 8660537549573 466143821172240 439 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 8700173877031 468272331771200 441 NB :=
  (chkN_sound [] sk_nil 2 8700173877031 468272331771200 441 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 8779446531947 472529352969120 445 NB :=
  (chkN_sound [] sk_nil 2 8779446531947 472529352969120 445 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 9889263700771 532127649740000 501 NB :=
  (chkN_sound [] sk_nil 2 9889263700771 532127649740000 501 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 10364899630267 557669776927520 525 NB :=
  (chkN_sound [] sk_nil 2 10364899630267 557669776927520 525 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 10444172285183 561926798125440 529 NB :=
  (chkN_sound [] sk_nil 2 10444172285183 561926798125440 529 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near321 : Good 3 19818163729 1064255299480 19 NB :=
  (good_split (chkN_sound [(2, 3785269272239, 204337017500160, 193), (2, 3824905599697, 206465528099120, 195), (2, 3904178254613, 210722549297040, 199), (2, 3943814582071, 212851059896000, 201), (2, 4181632546819, 225622123489760, 213), (2, 4498723166483, 242650208281440, 229), (2, 4538359493941, 244778718880400, 231), (2, 4736541131231, 255421271875200, 241), (2, 4776177458689, 257549782474160, 243), (2, 5093268078353, 274577867265840, 259)] (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil)))))))))) 3 19818163729 1064255299480 19 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 5212177060727, 280963399062720, 265), (2, 5489631352933, 295862973255440, 279), (2, 5568904007849, 300119994453360, 283), (2, 5608540335307, 302248505052320, 285), (2, 5727449317681, 308634036849200, 291), (2, 6203085247177, 334176164036720, 315), (2, 6282357902093, 338433185234640, 319), (2, 6559812194299, 353332759427360, 333), (2, 6876902813963, 370360844219040, 349), (2, 6995811796337, 376746376015920, 355)] (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 sk_nil)))))))))) 3 19818163729 1064255299480 259 355 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 7273266088543, 391645950208640, 369), (2, 7511084053291, 404417013802400, 381), (2, 7590356708207, 408674035000320, 385), (2, 7867811000413, 423573609193040, 399), (2, 7947083655329, 427830630390960, 403), (2, 8105628965161, 436344672786800, 411), (2, 8343446929909, 449115736380560, 423), (2, 8660537549573, 466143821172240, 439), (2, 8700173877031, 468272331771200, 441), (2, 8779446531947, 472529352969120, 445)] (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 sk_nil)))))))))) 3 19818163729 1064255299480 355 445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 9889263700771, 532127649740000, 501), (2, 10364899630267, 557669776927520, 525), (2, 10444172285183, 561926798125440, 529)] (sk_cons near318 (sk_cons near319 (sk_cons near320 sk_nil))) 3 19818163729 1064255299480 445 535 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 19818163729 1064255299480 535 NB (by decide +kernel) rfl (by decide))))))

private theorem near322 : Good 2 71087753295923 3836311024809600 213 NB :=
  (chkN_sound [] sk_nil 2 71087753295923 3836311024809600 213 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 77152111396997 4162035545784000 231 NB :=
  (chkN_sound [] sk_nil 2 77152111396997 4162035545784000 231 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 81195016797713 4379185226433600 243 NB :=
  (chkN_sound [] sk_nil 2 81195016797713 4379185226433600 243 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 93323732999861 5030634268382400 279 NB :=
  (chkN_sound [] sk_nil 2 93323732999861 5030634268382400 279 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 95345185700219 5139209108707200 285 NB :=
  (chkN_sound [] sk_nil 2 95345185700219 5139209108707200 285 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 97366638400577 5247783949032000 291 NB :=
  (chkN_sound [] sk_nil 2 97366638400577 5247783949032000 291 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 105452449202009 5682083310331200 315 NB :=
  (chkN_sound [] sk_nil 2 105452449202009 5682083310331200 315 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 111516807303083 6007807831305600 333 NB :=
  (chkN_sound [] sk_nil 2 111516807303083 6007807831305600 333 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 121624070804873 6550682032929600 363 NB :=
  (chkN_sound [] sk_nil 2 121624070804873 6550682032929600 363 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 123645523505231 6659256873254400 369 NB :=
  (chkN_sound [] sk_nil 2 123645523505231 6659256873254400 369 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 3 336908783393 18095806720800 19 NB :=
  (good_split (chkN_sound [(2, 71087753295923, 3836311024809600, 213), (2, 77152111396997, 4162035545784000, 231), (2, 81195016797713, 4379185226433600, 243), (2, 93323732999861, 5030634268382400, 279), (2, 95345185700219, 5139209108707200, 285), (2, 97366638400577, 5247783949032000, 291), (2, 105452449202009, 5682083310331200, 315), (2, 111516807303083, 6007807831305600, 333), (2, 121624070804873, 6550682032929600, 363), (2, 123645523505231, 6659256873254400, 369)] (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 sk_nil)))))))))) 3 336908783393 18095806720800 19 369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 336908783393 18095806720800 369 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near333 : Good 2 92507622389 4991946681600 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 92507622389 4991946681600 73 1623 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 92507622389 4991946681600 1623 2575 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 92507622389 4991946681600 2575 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 2 6568041189619 354497546986400 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 6568041189619 354497546986400 73 1793 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6568041189619 354497546986400 1793 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 2 95113470907 5130611867200 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 95113470907 5130611867200 75 1273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 95113470907 5130611867200 1273 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near336 : Good 2 6943283376211 374603998898400 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 6943283376211 374603998898400 75 1411 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6943283376211 374603998898400 1411 2139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6943283376211 374603998898400 2139 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near337 : Good 2 102931016461 5546607424000 81 NB :=
  (good_split (chkN_sound [] sk_nil 2 102931016461 5546607424000 81 901 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 102931016461 5546607424000 901 NB (by decide +kernel) rfl (by decide)))

private theorem near338 : Good 2 10320463055539 555423400920800 91 NB :=
  (chkN_sound [] sk_nil 2 10320463055539 555423400920800 91 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 12259214352931 659144959749600 99 NB :=
  (chkN_sound [] sk_nil 2 12259214352931 659144959749600 99 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 131595350159 7071924465600 103 NB :=
  (chkN_sound [] sk_nil 2 131595350159 7071924465600 103 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 13291130366059 714333703618400 103 NB :=
  (chkN_sound [] sk_nil 2 13291130366059 714333703618400 103 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 13822723463731 742760066666400 105 NB :=
  (chkN_sound [] sk_nil 2 13822723463731 742760066666400 105 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 170683077929 9151902249600 133 NB :=
  (chkN_sound [] sk_nil 2 170683077929 9151902249600 133 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 22359483208699 1198968527290400 133 NB :=
  (chkN_sound [] sk_nil 2 22359483208699 1198968527290400 133 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 178500623483 9567897806400 139 NB :=
  (chkN_sound [] sk_nil 2 178500623483 9567897806400 139 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 194135714591 10399888920000 151 NB :=
  (chkN_sound [] sk_nil 2 194135714591 10399888920000 151 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 204559108663 10954549662400 159 NB :=
  (chkN_sound [] sk_nil 2 204559108663 10954549662400 159 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 32115780060091 1719933629589600 159 NB :=
  (chkN_sound [] sk_nil 2 32115780060091 1719933629589600 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near349 : Good 3 1302924259 69332592800 21 NB :=
  (good_split (chkN_sound [(2, 92507622389, 4991946681600, 73), (2, 6568041189619, 354497546986400, 73), (2, 95113470907, 5130611867200, 75), (2, 6943283376211, 374603998898400, 75), (2, 102931016461, 5546607424000, 81), (2, 10320463055539, 555423400920800, 91), (2, 12259214352931, 659144959749600, 99), (2, 131595350159, 7071924465600, 103), (2, 13291130366059, 714333703618400, 103), (2, 13822723463731, 742760066666400, 105)] (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 sk_nil)))))))))) 3 1302924259 69332592800 21 105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 170683077929, 9151902249600, 133), (2, 22359483208699, 1198968527290400, 133), (2, 178500623483, 9567897806400, 139), (2, 194135714591, 10399888920000, 151), (2, 204559108663, 10954549662400, 159), (2, 32115780060091, 1719933629589600, 159)] (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 sk_nil)))))) 3 1302924259 69332592800 105 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1302924259 69332592800 159 NB (by decide +kernel) rfl (by decide))))

private theorem near350 : Good 2 2500311653021 134720161069680 103 NB :=
  (chkN_sound [] sk_nil 2 2500311653021 134720161069680 103 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 2698356140389 145286448212400 111 NB :=
  (chkN_sound [] sk_nil 2 2698356140389 145286448212400 111 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 3242978480651 174343737854880 133 NB :=
  (chkN_sound [] sk_nil 2 3242978480651 174343737854880 133 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 3391511846177 182268453211920 139 NB :=
  (chkN_sound [] sk_nil 2 3391511846177 182268453211920 139 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 3688578577229 198117883926000 151 NB :=
  (chkN_sound [] sk_nil 2 3688578577229 198117883926000 151 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 3886623064597 208684171068720 159 NB :=
  (chkN_sound [] sk_nil 2 3886623064597 208684171068720 159 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 610199821141729 32764735643681880 159 NB :=
  (chkN_sound [] sk_nil 2 610199821141729 32764735643681880 159 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 4035156430123 216608886425760 165 NB :=
  (chkN_sound [] sk_nil 2 4035156430123 216608886425760 165 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 690407838525769 37057289795411880 169 NB :=
  (chkN_sound [] sk_nil 2 690407838525769 37057289795411880 169 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 4282712039333 229816745354160 175 NB :=
  (chkN_sound [] sk_nil 2 4282712039333 229816745354160 175 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 740909182804609 39759617732162520 175 NB :=
  (chkN_sound [] sk_nil 2 740909182804609 39759617732162520 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near361 : Good 3 24755560921 1320785892840 21 NB :=
  (good_split (chkN_sound [(2, 2500311653021, 134720161069680, 103), (2, 2698356140389, 145286448212400, 111), (2, 3242978480651, 174343737854880, 133), (2, 3391511846177, 182268453211920, 139), (2, 3688578577229, 198117883926000, 151), (2, 3886623064597, 208684171068720, 159), (2, 610199821141729, 32764735643681880, 159), (2, 4035156430123, 216608886425760, 165), (2, 690407838525769, 37057289795411880, 169), (2, 4282712039333, 229816745354160, 175), (2, 740909182804609, 39759617732162520, 175)] (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 sk_nil))))))))))) 3 24755560921 1320785892840 21 175 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24755560921 1320785892840 175 NB (by decide +kernel) rfl (by decide)))

private theorem near362 : Good 2 47505921407399 2560036656547200 103 NB :=
  (chkN_sound [] sk_nil 2 47505921407399 2560036656547200 103 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 51268766667391 2760823845296000 111 NB :=
  (chkN_sound [] sk_nil 2 51268766667391 2760823845296000 111 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 61616591132369 3312988614355200 133 NB :=
  (chkN_sound [] sk_nil 2 61616591132369 3312988614355200 133 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 64438725077363 3463579005916800 139 NB :=
  (chkN_sound [] sk_nil 2 64438725077363 3463579005916800 139 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 70082992967351 3764759789040000 151 NB :=
  (chkN_sound [] sk_nil 2 70082992967351 3764759789040000 151 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 89837930582309 4818892529971200 193 NB :=
  (chkN_sound [] sk_nil 2 89837930582309 4818892529971200 193 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 90778641897307 4869089327158400 195 NB :=
  (chkN_sound [] sk_nil 2 90778641897307 4869089327158400 195 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 93600775842301 5019679718720000 201 NB :=
  (chkN_sound [] sk_nil 2 93600775842301 5019679718720000 201 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 99245043732289 5320860501843200 213 NB :=
  (chkN_sound [] sk_nil 2 99245043732289 5320860501843200 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near371 : Good 3 470355657499 25098398593600 21 NB :=
  (good_split (chkN_sound [(2, 47505921407399, 2560036656547200, 103), (2, 51268766667391, 2760823845296000, 111), (2, 61616591132369, 3312988614355200, 133), (2, 64438725077363, 3463579005916800, 139), (2, 70082992967351, 3764759789040000, 151)] (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 sk_nil))))) 3 470355657499 25098398593600 21 157 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 89837930582309, 4818892529971200, 193), (2, 90778641897307, 4869089327158400, 195), (2, 93600775842301, 5019679718720000, 201), (2, 99245043732289, 5320860501843200, 213)] (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 sk_nil)))) 3 470355657499 25098398593600 157 223 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 470355657499 25098398593600 223 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near372 : Good 2 67820636429 3660760899840 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 67820636429 3660760899840 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 67820636429 3660760899840 1765 2833 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 67820636429 3660760899840 2833 3573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 67820636429 3660760899840 3573 4297 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 67820636429 3660760899840 4297 NB (by decide +kernel) rfl (by decide))))))

private theorem near373 : Good 2 74129532841 3993557345280 49 NB :=
  (chkN_sound [] sk_nil 2 74129532841 3993557345280 49 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 3484088043527 187780394339520 49 NB :=
  (chkN_sound [] sk_nil 2 3484088043527 187780394339520 49 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 96210670283 5158344904320 63 NB :=
  (chkN_sound [] sk_nil 2 96210670283 5158344904320 63 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 357999904123043 19199359733879040 63 NB :=
  (chkN_sound [] sk_nil 2 357999904123043 19199359733879040 63 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 105674014901 5657539572480 69 NB :=
  (chkN_sound [] sk_nil 2 105674014901 5657539572480 69 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 474370652890589 25402352680435200 69 NB :=
  (chkN_sound [] sk_nil 2 474370652890589 25402352680435200 69 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 7950786703223 425397056383680 73 NB :=
  (chkN_sound [] sk_nil 2 7950786703223 425397056383680 73 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 115137359519 6156734240640 75 NB :=
  (chkN_sound [] sk_nil 2 115137359519 6156734240640 75 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 124600704137 6655928908800 81 NB :=
  (chkN_sound [] sk_nil 2 124600704137 6655928908800 81 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 777632994519017 41546308248729600 81 NB :=
  (chkN_sound [] sk_nil 2 777632994519017 41546308248729600 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near383 : Good 3 1577224103 83199111360 25 NB :=
  (good_split (chkN_sound [(2, 67820636429, 3660760899840, 45), (2, 74129532841, 3993557345280, 49), (2, 3484088043527, 187780394339520, 49), (2, 96210670283, 5158344904320, 63), (2, 357999904123043, 19199359733879040, 63), (2, 105674014901, 5657539572480, 69), (2, 474370652890589, 25402352680435200, 69), (2, 7950786703223, 425397056383680, 73), (2, 115137359519, 6156734240640, 75), (2, 124600704137, 6655928908800, 81), (2, 777632994519017, 41546308248729600, 81)] (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 sk_nil))))))))))) 3 1577224103 83199111360 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1577224103 83199111360 81 NB (by decide +kernel) rfl (by decide)))

private theorem near384 : Good 2 39214522872889 2116585392998400 49 NB :=
  (chkN_sound [] sk_nil 2 39214522872889 2116585392998400 49 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 55901553882629 2998495973414400 69 NB :=
  (chkN_sound [] sk_nil 2 55901553882629 2998495973414400 69 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 65913772488473 3527642321664000 81 NB :=
  (chkN_sound [] sk_nil 2 65913772488473 3527642321664000 81 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 84269506599187 4497743960121600 103 NB :=
  (chkN_sound [] sk_nil 2 84269506599187 4497743960121600 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near388 : Good 3 834351550487 44095529020800 25 NB :=
  (good_split (chkN_sound [(2, 39214522872889, 2116585392998400, 49), (2, 55901553882629, 2998495973414400, 69), (2, 65913772488473, 3527642321664000, 81), (2, 84269506599187, 4497743960121600, 103)] (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 sk_nil)))) 3 834351550487 44095529020800 25 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 834351550487 44095529020800 109 NB (by decide +kernel) rfl (by decide)))

private theorem near389 : Good 3 19190085661201 1014200634108040 25 NB :=
  (chkN_sound [] sk_nil 3 19190085661201 1014200634108040 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near390 : Good 2 61648889939 3327964454400 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 61648889939 3327964454400 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61648889939 3327964454400 1753 3261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61648889939 3327964454400 3261 3985 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61648889939 3327964454400 3985 4709 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61648889939 3327964454400 4709 5445 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 61648889939 3327964454400 5445 6145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 61648889939 3327964454400 6145 NB (by decide +kernel) rfl (by decide))))))))

private theorem near391 : Good 2 3342960773789 179190086091600 43 NB :=
  (chkN_sound [] sk_nil 2 3342960773789 179190086091600 43 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 85512976367 4575951124800 45 NB :=
  (chkN_sound [] sk_nil 2 85512976367 4575951124800 45 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 3677057983781 196869897255600 45 NB :=
  (chkN_sound [] sk_nil 2 3677057983781 196869897255600 45 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 158113493302583 8465509580880000 45 NB :=
  (chkN_sound [] sk_nil 2 158113493302583 8465509580880000 45 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 93467671843 4991946681600 49 NB :=
  (chkN_sound [] sk_nil 2 93467671843 4991946681600 49 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 4392980576621 234725492924400 49 NB :=
  (chkN_sound [] sk_nil 2 4392980576621 234725492924400 49 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 117331758271 6239933352000 61 NB :=
  (chkN_sound [] sk_nil 2 117331758271 6239933352000 61 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 6922573737989 368260066657200 61 NB :=
  (chkN_sound [] sk_nil 2 6922573737989 368260066657200 61 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 408431850541351 21727447931664000 61 NB :=
  (chkN_sound [] sk_nil 2 408431850541351 21727447931664000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 3 1988673869 103998889200 31 NB :=
  (good_split (chkN_sound [(2, 61648889939, 3327964454400, 33), (2, 3342960773789, 179190086091600, 43), (2, 85512976367, 4575951124800, 45), (2, 3677057983781, 196869897255600, 45), (2, 158113493302583, 8465509580880000, 45), (2, 93467671843, 4991946681600, 49), (2, 4392980576621, 234725492924400, 49), (2, 117331758271, 6239933352000, 61), (2, 6922573737989, 368260066657200, 61), (2, 408431850541351, 21727447931664000, 61)] (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 sk_nil)))))))))) 3 1988673869 103998889200 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1988673869 103998889200 61 NB (by decide +kernel) rfl (by decide)))

private theorem near401 : Good 2 102020958153569 5429158011796800 63 NB :=
  (chkN_sound [] sk_nil 2 102020958153569 5429158011796800 63 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 112055806496543 5954560400035200 69 NB :=
  (chkN_sound [] sk_nil 2 112055806496543 5954560400035200 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near403 : Good 3 1672474723829 87567064706400 31 NB :=
  (good_split (chkN_sound [(2, 102020958153569, 5429158011796800, 63), (2, 112055806496543, 5954560400035200, 69)] (sk_cons near401 (sk_cons near402 sk_nil)) 3 1672474723829 87567064706400 31 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1672474723829 87567064706400 69 NB (by decide +kernel) rfl (by decide)))

private theorem near404 : Good 3 48501766991041 2539448343115240 31 NB :=
  (chkN_sound [] sk_nil 3 48501766991041 2539448343115240 31 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 91410423013 4881014533120 45 NB :=
  (chkN_sound [] sk_nil 2 91410423013 4881014533120 45 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 3930648189559 209994557072640 45 NB :=
  (chkN_sound [] sk_nil 2 3930648189559 209994557072640 45 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 169017872151037 9029876886272000 45 NB :=
  (chkN_sound [] sk_nil 2 169017872151037 9029876886272000 45 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 99913718177 5324743127040 49 NB :=
  (chkN_sound [] sk_nil 2 99913718177 5324743127040 49 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 4695944754319 250373859119360 49 NB :=
  (chkN_sound [] sk_nil 2 4695944754319 250373859119360 49 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 125423603669 6655928908800 61 NB :=
  (chkN_sound [] sk_nil 2 125423603669 6655928908800 61 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 7399992616471 392810737767680 61 NB :=
  (chkN_sound [] sk_nil 2 7399992616471 392810737767680 61 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 436599564371789 23175944460441600 61 NB :=
  (chkN_sound [] sk_nil 2 436599564371789 23175944460441600 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 3 2125823791 110932148480 33 NB :=
  (good_split (chkN_sound [(2, 91410423013, 4881014533120, 45), (2, 3930648189559, 209994557072640, 45), (2, 169017872151037, 9029876886272000, 45), (2, 99913718177, 5324743127040, 49), (2, 4695944754319, 250373859119360, 49), (2, 125423603669, 6655928908800, 61), (2, 7399992616471, 392810737767680, 61), (2, 436599564371789, 23175944460441600, 61)] (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil)))))))) 3 2125823791 110932148480 33 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2125823791 110932148480 67 NB (by decide +kernel) rfl (by decide)))

private theorem near414 : Good 2 5239554036682147 280208367127128000 45 NB :=
  (chkN_sound [] sk_nil 2 5239554036682147 280208367127128000 45 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 3097325263487 165233435160960 49 NB :=
  (chkN_sound [] sk_nil 2 3097325263487 165233435160960 49 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 145574287383889 7769413815797640 49 NB :=
  (chkN_sound [] sk_nil 2 145574287383889 7769413815797640 49 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 3888131713739 206541793951200 61 NB :=
  (chkN_sound [] sk_nil 2 3888131713739 206541793951200 61 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 229399771110601 12189408206353320 61 NB :=
  (chkN_sound [] sk_nil 2 229399771110601 12189408206353320 61 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 4415336013907 234080699811360 69 NB :=
  (chkN_sound [] sk_nil 2 4415336013907 234080699811360 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 3 65900537521 3442363232520 33 NB :=
  (good_split (chkN_sound [(2, 5239554036682147, 280208367127128000, 45), (2, 3097325263487, 165233435160960, 49), (2, 145574287383889, 7769413815797640, 49), (2, 3888131713739, 206541793951200, 61), (2, 229399771110601, 12189408206353320, 61), (2, 4415336013907, 234080699811360, 69)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 sk_nil)))))) 3 65900537521 3442363232520 33 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 65900537521 3442363232520 71 NB (by decide +kernel) rfl (by decide)))

private theorem near421 : Good 2 154773686977 8167379431840 63 NB :=
  (chkN_sound [] sk_nil 2 154773686977 8167379431840 63 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 169997328319 8957770989760 69 NB :=
  (chkN_sound [] sk_nil 2 169997328319 8957770989760 69 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 763118006823991 40220391744022400 69 NB :=
  (chkN_sound [] sk_nil 2 763118006823991 40220391744022400 69 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 180146422547 9484698695040 73 NB :=
  (chkN_sound [] sk_nil 2 180146422547 9484698695040 73 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 12790396000837 673545339274160 73 NB :=
  (chkN_sound [] sk_nil 2 12790396000837 673545339274160 73 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 908118116059427 47821850820391680 73 NB :=
  (chkN_sound [] sk_nil 2 908118116059427 47821850820391680 73 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 3 2537273557 131731926320 39 NB :=
  (chkN_sound [(2, 154773686977, 8167379431840, 63), (2, 169997328319, 8957770989760, 69), (2, 763118006823991, 40220391744022400, 69), (2, 180146422547, 9484698695040, 73), (2, 12790396000837, 673545339274160, 73), (2, 908118116059427, 47821850820391680, 73)] (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 sk_nil)))))) 3 2537273557 131731926320 39 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 3 115274509441 5973002869720 43 NB :=
  (chkN_sound [] sk_nil 3 115274509441 5973002869720 43 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 3 2948723323 152531704160 45 NB :=
  (chkN_sound [] sk_nil 3 2948723323 152531704160 45 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 3 126795102889 6562329908520 45 NB :=
  (chkN_sound [] sk_nil 3 126795102889 6562329908520 45 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 3 5452189424227 282183652696000 45 NB :=
  (chkN_sound [] sk_nil 3 5452189424227 282183652696000 45 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 3 3223023167 166398222720 49 NB :=
  (chkN_sound [] sk_nil 3 3223023167 166398222720 49 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 3 151482088849 7824183097480 49 NB :=
  (chkN_sound [] sk_nil 3 151482088849 7824183097480 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near434 : Good 4 68574961 3466629640 17 NB :=
  (good_split (chkN_sound [(3, 1165774337, 62399333520, 19), (3, 19818163729, 1064255299480, 19), (3, 336908783393, 18095806720800, 19), (3, 1302924259, 69332592800, 21), (3, 24755560921, 1320785892840, 21), (3, 470355657499, 25098398593600, 21), (3, 1577224103, 83199111360, 25), (3, 834351550487, 44095529020800, 25), (3, 19190085661201, 1014200634108040, 25), (3, 1988673869, 103998889200, 31), (3, 1672474723829, 87567064706400, 31), (3, 48501766991041, 2539448343115240, 31)] (sk_cons near287 (sk_cons near321 (sk_cons near332 (sk_cons near349 (sk_cons near361 (sk_cons near371 (sk_cons near383 (sk_cons near388 (sk_cons near389 (sk_cons near400 (sk_cons near403 (sk_cons near404 sk_nil)))))))))))) 4 68574961 3466629640 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 2125823791, 110932148480, 33), (3, 65900537521, 3442363232520, 33), (3, 2537273557, 131731926320, 39), (3, 115274509441, 5973002869720, 43), (3, 2948723323, 152531704160, 45), (3, 126795102889, 6562329908520, 45), (3, 5452189424227, 282183652696000, 45), (3, 3223023167, 166398222720, 49), (3, 151482088849, 7824183097480, 49)] (sk_cons near413 (sk_cons near420 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 sk_nil))))))))) 4 68574961 3466629640 31 NB (by decide +kernel) rfl (by decide)))

private theorem near435 : Good 2 25021014595031 1349825996666880 129 NB :=
  (chkN_sound [] sk_nil 2 25021014595031 1349825996666880 129 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 29749395305903 1602918371041920 153 NB :=
  (chkN_sound [] sk_nil 2 29749395305903 1602918371041920 153 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 30931490483621 1666191464635680 159 NB :=
  (chkN_sound [] sk_nil 2 30931490483621 1666191464635680 159 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 32113585661339 1729464558229440 165 NB :=
  (chkN_sound [] sk_nil 2 32113585661339 1729464558229440 165 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 41570347083083 2235649306979520 213 NB :=
  (chkN_sound [] sk_nil 2 41570347083083 2235649306979520 213 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 47480822971673 2552014774948320 243 NB :=
  (chkN_sound [] sk_nil 2 47480822971673 2552014774948320 243 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near441 : Good 3 197015862953 10545515598960 19 NB :=
  (good_split (chkN_sound [(2, 25021014595031, 1349825996666880, 129), (2, 29749395305903, 1602918371041920, 153), (2, 30931490483621, 1666191464635680, 159), (2, 32113585661339, 1729464558229440, 165), (2, 41570347083083, 2235649306979520, 213), (2, 47480822971673, 2552014774948320, 243)] (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 sk_nil)))))) 3 197015862953 10545515598960 19 249 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 197015862953 10545515598960 249 NB (by decide +kernel) rfl (by decide)))

private theorem near442 : Good 2 15633788183741 843641247916800 73 NB :=
  (chkN_sound [] sk_nil 2 15633788183741 843641247916800 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near443 : Good 2 16074176583283 867075727025600 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 16074176583283 867075727025600 75 1273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 16074176583283 867075727025600 1273 NB (by decide +kernel) rfl (by decide)))

private theorem near444 : Good 2 17395341781909 937379164352000 81 NB :=
  (chkN_sound [] sk_nil 2 17395341781909 937379164352000 81 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 24001167775039 1288896350984000 111 NB :=
  (chkN_sound [] sk_nil 2 24001167775039 1288896350984000 111 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 38093596560383 2038799682465600 175 NB :=
  (chkN_sound [] sk_nil 2 38093596560383 2038799682465600 175 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 39414761759009 2109103119792000 181 NB :=
  (chkN_sound [] sk_nil 2 39414761759009 2109103119792000 181 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 42057092156261 2249709994444800 193 NB :=
  (chkN_sound [] sk_nil 2 42057092156261 2249709994444800 193 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 42497480555803 2273144473553600 195 NB :=
  (chkN_sound [] sk_nil 2 42497480555803 2273144473553600 195 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near450 : Good 3 220194199771 11717239554400 21 NB :=
  (good_split (chkN_sound [(2, 15633788183741, 843641247916800, 73), (2, 16074176583283, 867075727025600, 75), (2, 17395341781909, 937379164352000, 81), (2, 24001167775039, 1288896350984000, 111)] (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 sk_nil)))) 3 220194199771 11717239554400 21 113 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 38093596560383, 2038799682465600, 175), (2, 39414761759009, 2109103119792000, 181), (2, 42057092156261, 2249709994444800, 193), (2, 42497480555803, 2273144473553600, 195)] (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 sk_nil)))) 3 220194199771 11717239554400 113 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 220194199771 11717239554400 195 NB (by decide +kernel) rfl (by decide))))

private theorem near451 : Good 3 4183689795649 223213413511320 21 NB :=
  (chkN_sound [] sk_nil 3 4183689795649 223213413511320 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near452 : Good 2 11461687556501 618670248472320 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 11461687556501 618670248472320 45 1765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11461687556501 618670248472320 1765 NB (by decide +kernel) rfl (by decide)))

private theorem near453 : Good 2 12527891050129 674912998333440 49 NB :=
  (chkN_sound [] sk_nil 2 12527891050129 674912998333440 49 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 1343682952844687 71892295009976640 73 NB :=
  (chkN_sound [] sk_nil 2 1343682952844687 71892295009976640 73 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 19458213758711 1040490872430720 75 NB :=
  (chkN_sound [] sk_nil 2 19458213758711 1040490872430720 75 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 21057518999153 1124854997222400 81 NB :=
  (chkN_sound [] sk_nil 2 21057518999153 1124854997222400 81 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 1836268966900823 98045173695397440 85 NB :=
  (chkN_sound [] sk_nil 2 1836268966900823 98045173695397440 85 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 2111349468256847 112640167284358080 91 NB :=
  (chkN_sound [] sk_nil 2 2111349468256847 112640167284358080 91 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 2507977167886463 133674955732416960 99 NB :=
  (chkN_sound [] sk_nil 2 2507977167886463 133674955732416960 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near460 : Good 3 266550873407 14060687465280 25 NB :=
  (good_split (chkN_sound [(2, 11461687556501, 618670248472320, 45), (2, 12527891050129, 674912998333440, 49), (2, 1343682952844687, 71892295009976640, 73), (2, 19458213758711, 1040490872430720, 75), (2, 21057518999153, 1124854997222400, 81), (2, 1836268966900823, 98045173695397440, 85), (2, 2111349468256847, 112640167284358080, 91), (2, 2507977167886463, 133674955732416960, 99)] (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 sk_nil)))))))) 3 266550873407 14060687465280 25 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266550873407 14060687465280 99 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near461 : Good 2 10418662399691 562427498611200 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 10418662399691 562427498611200 33 1753 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10418662399691 562427498611200 1753 NB (by decide +kernel) rfl (by decide)))

private theorem near462 : Good 2 15796036541467 843641247916800 49 NB :=
  (chkN_sound [] sk_nil 2 15796036541467 843641247916800 49 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 742413717448949 39668714511421200 49 NB :=
  (chkN_sound [] sk_nil 2 742413717448949 39668714511421200 49 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 19829067147799 1054551559896000 61 NB :=
  (chkN_sound [] sk_nil 2 19829067147799 1054551559896000 61 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 1169914961720141 62236117893195600 61 NB :=
  (chkN_sound [] sk_nil 2 1169914961720141 62236117893195600 61 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 20501238915521 1089703278559200 63 NB :=
  (chkN_sound [] sk_nil 2 20501238915521 1089703278559200 63 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 22517754218687 1195158434548800 69 NB :=
  (chkN_sound [] sk_nil 2 22517754218687 1195158434548800 69 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 2 24534269521853 1300613590538400 75 NB :=
  (chkN_sound [] sk_nil 2 24534269521853 1300613590538400 75 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 1791001675095269 94962367968634800 75 NB :=
  (chkN_sound [] sk_nil 2 1791001675095269 94962367968634800 75 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 26550784825019 1406068746528000 81 NB :=
  (chkN_sound [] sk_nil 2 26550784825019 1406068746528000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near471 : Good 3 336085883861 17575859331600 31 NB :=
  (good_split (chkN_sound [(2, 10418662399691, 562427498611200, 33), (2, 15796036541467, 843641247916800, 49), (2, 742413717448949, 39668714511421200, 49), (2, 19829067147799, 1054551559896000, 61), (2, 1169914961720141, 62236117893195600, 61), (2, 20501238915521, 1089703278559200, 63), (2, 22517754218687, 1195158434548800, 69), (2, 24534269521853, 1300613590538400, 75), (2, 1791001675095269, 94962367968634800, 75), (2, 26550784825019, 1406068746528000, 81)] (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 sk_nil)))))))))) 3 336085883861 17575859331600 31 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 336085883861 17575859331600 81 NB (by decide +kernel) rfl (by decide)))

private theorem near472 : Good 2 793614663479911 42313295478849280 49 NB :=
  (chkN_sound [] sk_nil 2 793614663479911 42313295478849280 49 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 21196589020061 1124854997222400 61 NB :=
  (chkN_sound [] sk_nil 2 21196589020061 1124854997222400 61 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 1250598752183599 66385192419408640 61 NB :=
  (chkN_sound [] sk_nil 2 1250598752183599 66385192419408640 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near475 : Good 3 359264220679 18747583287040 33 NB :=
  (good_split (chkN_sound [(2, 793614663479911, 42313295478849280, 49), (2, 21196589020061, 1124854997222400, 61), (2, 1250598752183599, 66385192419408640, 61)] (sk_cons near472 (sk_cons near473 (sk_cons near474 sk_nil))) 3 359264220679 18747583287040 33 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359264220679 18747583287040 67 NB (by decide +kernel) rfl (by decide)))

private theorem near476 : Good 3 11137190841049 581760943875960 33 NB :=
  (chkN_sound [] sk_nil 3 11137190841049 581760943875960 33 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 3 428799231133 22262755153360 39 NB :=
  (chkN_sound [] sk_nil 3 428799231133 22262755153360 39 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 3 498334241587 25777927019680 45 NB :=
  (chkN_sound [] sk_nil 3 498334241587 25777927019680 45 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 4 11589168409 585861977720 17 NB :=
  (chkN_sound [(3, 197015862953, 10545515598960, 19), (3, 220194199771, 11717239554400, 21), (3, 4183689795649, 223213413511320, 21), (3, 266550873407, 14060687465280, 25), (3, 336085883861, 17575859331600, 31), (3, 359264220679, 18747583287040, 33), (3, 11137190841049, 581760943875960, 33), (3, 428799231133, 22262755153360, 39), (3, 498334241587, 25777927019680, 45)] (sk_cons near441 (sk_cons near450 (sk_cons near451 (sk_cons near460 (sk_cons near471 (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 sk_nil))))))))) 4 11589168409 585861977720 17 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 4 1958569461121 99010675803240 17 NB :=
  (chkN_sound [] sk_nil 4 1958569461121 99010675803240 17 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 4 330998238929449 16732804212316120 17 NB :=
  (chkN_sound [] sk_nil 4 330998238929449 16732804212316120 17 NB (by decide +kernel) rfl (by decide))

private theorem seed4 {b : ℕ} (hb : 1 ≤ b)
    (h : 27 * (7 ^ 4 * 13 ^ b) * 17 ^ 4 < NB) : Seed 4 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 4 * 13 ^ 11) * 17 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 31213) (s := 1568560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 405769) (s := 20503320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near269 (by decide +kernel)
  · exact seed_of_checks (u := 5274997) (s := 266655200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 68574961) (s := 3466629640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near434 (by decide +kernel)
  · exact seed_of_checks (u := 891474493) (s := 45066297360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 11589168409) (s := 585861977720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near479 (by decide +kernel)
  · exact seed_of_checks (u := 150659189317) (s := 7616205822400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1958569461121) (s := 99010675803240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near480 (by decide +kernel)
  · exact seed_of_checks (u := 25461402994573) (s := 1287138785554160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 330998238929449) (s := 16732804212316120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near481 (by decide +kernel)

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) :
    ¬ q ∣ 27 * (7 ^ a * 13 ^ b) := by
  rw [show 27 * (7 ^ a * 13 ^ b) = 3 ^ 3 * 7 ^ a * 13 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma3 (a b : ℕ) :
    ∑ d ∈ (27 * (7 ^ a * 13 ^ b)).divisors, d = 40 * sigmaPE 7 a * sigmaPE 13 b := by
  have hn : ¬ 13 ∣ 27 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 13).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 13 ∣ 27) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    sig27]

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (haeq : a = 4)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h17 : 17 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * 13 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 13) (by decide) hb)
  have h2457 : 2457 ∣ 27 * (7 ^ a * 13 ^ b) :=
    base_dvd ha hb
  have hcop : Nat.Coprime (7 ^ a * 13 ^ b) 90 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left a (by decide)) (Nat.Coprime.pow_left b (by decide))
  have hcov : Cov (27 * (7 ^ a * 13 ^ b)) := by
    rw [haeq, show 27 * (7 ^ 4 * 13 ^ b) = 27 * 13 ^ b * 7 ^ 4 by ring]
    exact cov7 hb 3
  have small : 27 * (7 ^ a * 13 ^ b) * 17 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 27 * (7 ^ a * 13 ^ b) * 17 ^ 4 =
      27 * (7 ^ a * 13 ^ b * 17 * 17 * 17 * 17) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h17.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  subst a
  obtain ⟨hg, hl⟩ := seed4 hb small
  exact core_gen hu0 (sigma3 4 b) hcov h2457 (fun q hq h => nd_zero hq h) hcop hg hl
    hq1 hq2 hq3 hq4 h17 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Odd3

open Odd3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro _ xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', b⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, haeq⟩
  rcases h13 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 3 := (he3_eq rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h17, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 27 * (7 ^ a * 13 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact core ((by decide : 1 ≤ 4).trans ha) hb (haeq rfl).symm hq1 hq2 hq3 hq4 (by omega) h12 h23 h34 he1 he2 he3 he4 hn hW hdef

