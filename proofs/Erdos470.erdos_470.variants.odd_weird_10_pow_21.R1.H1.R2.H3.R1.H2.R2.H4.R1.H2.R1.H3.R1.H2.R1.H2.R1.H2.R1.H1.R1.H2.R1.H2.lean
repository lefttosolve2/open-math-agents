import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-
Apply the four hypotheses when the exponent of 3 is at least four, or
when it is three and the exponent of 7 is one, three or four. Otherwise
7/6 and 29,31,37,41,43 force the first free prime p below 29. At 1323·p
lift coverage with margin 46 through p, then through 7 by residues from
1,3,9. The size bound leaves 159 pairs of exponents to check for the four
remaining lifts and the ten small exceptional excesses.

Adapted from S105 by @adammcarter, PR #242664, with first-prime splitting,
common exceptional excesses and a gcd divisibility filter.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace FivePrimes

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

private def Ds : List ℕ := [2, 5, 6, 14, 15, 18, 23, 26, 42, 45]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (27 * u) + D ∧ 27 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (27 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (27 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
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

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (27 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (27 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (27 * (u * T)) := by
    rw [show 2 * (27 * (u * T)) = 2 * (27 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (27 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (27 * u))) 0) && Nat.blt s (2 * (27 * u))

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
  Ds.all (lastD u s lo)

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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (27 * u)) ∣ D)
    (hlt : s < 2 * (27 * u)) : okB u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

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
    have hD' : lastD u s lo D = true := List.all_eq_true.mp h D hD
    have hD0 := Ds_pos hD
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
    (hq : q.Prime) (hu : 0 < u)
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
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 27 * (u * q ^ j * T) := by
          have hp : 0 < 27 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 27 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 27 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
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
      have hD0 := Ds_pos hD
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
  rw [okB_of hD (sol_filter hsol) hdef] at h
  cases h

/- ### Coverage of proper divisors -/

private def Cov (N : ℕ) : Prop :=
  ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 92 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 46 ≤ t → t + 46 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 46 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 46 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 46 ≤ x := by
        have h0 : p * 46 = 46 * p := Nat.mul_comm p 46
        have : p * 46 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 46 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 92) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 46 ≤ t → t < 46 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 92 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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
    (hM : 0 < M) (hcov : Cov M) (hbig : 50 * q + 46 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq17 hnd h3 hM hcov hbig k
    refine cov_lift hq hnd hM (4 * q) ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨T, hT, hs⟩ := hcov (c + q * 3) (by omega) (by omega)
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


private lemma sig1323 : ∑ d ∈ Nat.divisors 1323, d = 2280 := by
  rw [show (1323 : ℕ) = 3 ^ 3 * 7 ^ 2 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 1323 % d = 0 ∧ d < 1323) {N : ℕ}
    (hN : 1323 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (1323 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 1323 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp [Ds] at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9, 27}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9, 27}, small_sub (by decide) hN hN0, by decide⟩

private lemma sub1323 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 1323) : R ⊆ Nat.divisors 1323 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [7497, 3213, 2499, 1323, 1071, 833, 459, 441, 357, 189, 153, 147, 119, 63, 51, 49, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (22491 % d) 0 && Nat.blt d 22491) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 18503 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 18503 → ∃ T ⊆ (22491 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (22491 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (22491 : ℕ).properDivisors, d = 18549 := by
  have h := propsum (N := 1323 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1323,
    show sigmaPE 17 1 = 18 by rfl, show 1323 * 17 ^ 1 = 22491 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2280 * 18 = 18549 + 22491))

private lemma cov_base17 : Cov 22491 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 1323, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1323 (by decide), by decide⟩
  · exact ⟨{1}, sub1323 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub1323 (by decide), by decide⟩
  · exact ⟨{3}, sub1323 (by decide), by decide⟩
  · exact ⟨{21}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 3, 189}, sub1323 (by decide), by decide⟩
  · exact ⟨{7}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub1323 (by decide), by decide⟩
  · exact ⟨{9}, sub1323 (by decide), by decide⟩
  · exact ⟨{27}, sub1323 (by decide), by decide⟩
  · exact ⟨{147}, sub1323 (by decide), by decide⟩
  · exact ⟨{63}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub1323 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub1323 (by decide), by decide⟩
  · exact ⟨{49}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub1323 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (1323 * 17 ^ (k + 1))
  | 0 => by
    rw [show 1323 * 17 ^ (0 + 1) = 22491 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 22491) (N := 1323 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig1323]
      omega

private def baseL19 : List ℕ := [8379, 3591, 2793, 1323, 1197, 931, 513, 441, 399, 189, 171, 147, 133, 63, 57, 49, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (25137 % d) 0 && Nat.blt d 25137) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 20417 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 20417 → ∃ T ⊆ (25137 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (25137 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (25137 : ℕ).properDivisors, d = 20463 := by
  have h := propsum (N := 1323 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1323,
    show sigmaPE 19 1 = 20 by rfl, show 1323 * 19 ^ 1 = 25137 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2280 * 20 = 20463 + 25137))

private lemma cov_base19 : Cov 25137 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 1323, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1323 (by decide), by decide⟩
  · exact ⟨{1}, sub1323 (by decide), by decide⟩
  · exact ⟨{21}, sub1323 (by decide), by decide⟩
  · exact ⟨{3}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub1323 (by decide), by decide⟩
  · exact ⟨{3, 21}, sub1323 (by decide), by decide⟩
  · exact ⟨{63}, sub1323 (by decide), by decide⟩
  · exact ⟨{7}, sub1323 (by decide), by decide⟩
  · exact ⟨{27}, sub1323 (by decide), by decide⟩
  · exact ⟨{9}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub1323 (by decide), by decide⟩
  · exact ⟨{49}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub1323 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub1323 (by decide), by decide⟩
  · exact ⟨{147}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 147}, sub1323 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub1323 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub1323 (by decide), by decide⟩
  · exact ⟨{7, 49}, sub1323 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (1323 * 19 ^ (k + 1))
  | 0 => by
    rw [show 1323 * 19 ^ (0 + 1) = 25137 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 25137) (N := 1323 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig1323]
      omega

private def baseL23 : List ℕ := [10143, 4347, 3381, 1449, 1323, 1127, 621, 483, 441, 207, 189, 161, 147, 69, 63, 49, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (30429 % d) 0 && Nat.blt d 30429) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 24245 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 24245 → ∃ T ⊆ (30429 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (30429 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (30429 : ℕ).properDivisors, d = 24291 := by
  have h := propsum (N := 1323 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1323,
    show sigmaPE 23 1 = 24 by rfl, show 1323 * 23 ^ 1 = 30429 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2280 * 24 = 24291 + 30429))

private lemma cov_base23 : Cov 30429 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 1323, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1323 (by decide), by decide⟩
  · exact ⟨{1}, sub1323 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub1323 (by decide), by decide⟩
  · exact ⟨{3}, sub1323 (by decide), by decide⟩
  · exact ⟨{27}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub1323 (by decide), by decide⟩
  · exact ⟨{3, 49}, sub1323 (by decide), by decide⟩
  · exact ⟨{7}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub1323 (by decide), by decide⟩
  · exact ⟨{9}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub1323 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub1323 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub1323 (by decide), by decide⟩
  · exact ⟨{9, 27}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub1323 (by decide), by decide⟩
  · exact ⟨{21, 63}, sub1323 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub1323 (by decide), by decide⟩
  · exact ⟨{63}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 9, 147}, sub1323 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub1323 (by decide), by decide⟩
  · exact ⟨{21}, sub1323 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub1323 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (1323 * 23 ^ (k + 1))
  | 0 => by
    rw [show 1323 * 23 ^ (0 + 1) = 30429 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 30429) (N := 1323 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig1323]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (9 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 9 * x * x ≤ 9 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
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
  | u, s, (q, e) :: ys => 27 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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

private lemma invBound {u s q e : ℕ} (h : 48 * u ≤ s) : 48 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 48 * (u * q ^ e) = (48 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 48 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 9 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have hu12 : 12 ≤ u := by
        by_contra! hu
        have : 9 * u * u ≤ 9 * 11 * 11 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
        exact (by decide : ¬ NB ≤ 9 * 11 * 11) (hNB.trans this)
      have huq : u ≤ 3 * q := by omega
      have h1 : 9 * u * u ≤ 27 * (u * T) := by
        calc 9 * u * u ≤ 9 * u * (3 * T) :=
                Nat.mul_le_mul_left _ (huq.trans (Nat.mul_le_mul_left 3 hqT))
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

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 27 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    27 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 27 * u - 46) / 50 < q := by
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
    (hq : q.Prime) (hinv : 48 * u ≤ s)
    (hnext : ∀ u' s', 48 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (27 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 48 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  48 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 48 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 48 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma core_gen {lo u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (27 * u0).divisors, d = S0)
    (hcov0 : Cov (27 * u0)) (h1323 : 1323 ∣ 27 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 27 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 hlo) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 91 * 19 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans (hlo19.trans hlo) g1)
  have hb2 : 91 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 91 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 91 * 19 * 21 * 23 * 25 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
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
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h1323 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 27 * u := fun u => ⟨9 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (27 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 27 * u0 * q1 ^ e1 = 27 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 27 * (u0 * q1 ^ e1) * q2 ^ e2 = 27 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem near0 : Good 2 300793560263 16031407867200 33 NB :=
  (chkN_sound [] sk_nil 2 300793560263 16031407867200 33 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 289062611412743 15406183497948480 33 NB :=
  (chkN_sound [] sk_nil 2 289062611412743 15406183497948480 33 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 12051011 638363520 39 NB :=
  (chkN_sound [] sk_nil 2 12051011 638363520 39 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 16497834059 874558022400 39 NB :=
  (chkN_sound [] sk_nil 2 16497834059 874558022400 39 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 610419860183 32358663627840 39 NB :=
  (chkN_sound [] sk_nil 2 610419860183 32358663627840 39 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 835664788590527 44299011144876480 39 NB :=
  (chkN_sound [] sk_nil 2 835664788590527 44299011144876480 39 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 547506743 28944745920 43 NB :=
  (chkN_sound [] sk_nil 2 547506743 28944745920 43 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 920358834983 48656823451200 43 NB :=
  (chkN_sound [] sk_nil 2 920358834983 48656823451200 43 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 14005229 739157760 45 NB :=
  (chkN_sound [] sk_nil 2 14005229 739157760 45 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 25895668421 1367441856000 45 NB :=
  (chkN_sound [] sk_nil 2 25895668421 1367441856000 45 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 1113513742103 58800016607040 45 NB :=
  (chkN_sound [] sk_nil 2 1113513742103 58800016607040 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near11 : Good 3 325703 16799040 25 NB :=
  (good_split (chkN_sound [(2, 300793560263, 16031407867200, 33), (2, 289062611412743, 15406183497948480, 33), (2, 12051011, 638363520, 39), (2, 16497834059, 874558022400, 39), (2, 610419860183, 32358663627840, 39), (2, 835664788590527, 44299011144876480, 39), (2, 547506743, 28944745920, 43), (2, 920358834983, 48656823451200, 43), (2, 14005229, 739157760, 45), (2, 25895668421, 1367441856000, 45), (2, 1113513742103, 58800016607040, 45)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 sk_nil))))))))))) 3 325703 16799040 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 325703 16799040 45 NB (by decide +kernel) rfl (by decide)))

private theorem near12 : Good 2 6918251886049 369390356273400 33 NB :=
  (chkN_sound [] sk_nil 2 6918251886049 369390356273400 33 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 277173253 14708959440 39 NB :=
  (chkN_sound [] sk_nil 2 277173253 14708959440 39 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 14039656784209 745597541091480 39 NB :=
  (chkN_sound [] sk_nil 2 14039656784209 745597541091480 39 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 12592655089 666935187240 43 NB :=
  (chkN_sound [] sk_nil 2 12592655089 666935187240 43 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 21168253204609 1121134307021400 43 NB :=
  (chkN_sound [] sk_nil 2 21168253204609 1121134307021400 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near17 : Good 3 7491169 387077880 25 NB :=
  (good_split (chkN_sound [(2, 6918251886049, 369390356273400, 33), (2, 277173253, 14708959440, 39), (2, 14039656784209, 745597541091480, 39), (2, 12592655089, 666935187240, 43), (2, 21168253204609, 1121134307021400, 43)] (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 sk_nil))))) 3 7491169 387077880 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7491169 387077880 43 NB (by decide +kernel) rfl (by decide)))

private theorem near18 : Good 2 6374984819 338332665600 39 NB :=
  (chkN_sound [] sk_nil 2 6374984819 338332665600 39 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 322912106036807 17150091722755200 39 NB :=
  (chkN_sound [] sk_nil 2 322912106036807 17150091722755200 39 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 289631067047 15340715337600 43 NB :=
  (chkN_sound [] sk_nil 2 289631067047 15340715337600 43 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 486869823706007 25788116429136000 43 NB :=
  (chkN_sound [] sk_nil 2 486869823706007 25788116429136000 43 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 7408766141 391753612800 45 NB :=
  (chkN_sound [] sk_nil 2 7408766141 391753612800 45 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 13698808594709 724744183680000 45 NB :=
  (chkN_sound [] sk_nil 2 13698808594709 724744183680000 45 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 589048769572487 31164008801731200 45 NB :=
  (chkN_sound [] sk_nil 2 589048769572487 31164008801731200 45 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 380603823383 20095179638400 49 NB :=
  (chkN_sound [] sk_nil 2 380603823383 20095179638400 49 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 840753845853047 44390679188803200 49 NB :=
  (chkN_sound [] sk_nil 2 840753845853047 44390679188803200 49 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 599765463647 31527262339200 61 NB :=
  (chkN_sound [] sk_nil 2 599765463647 31527262339200 61 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 2087783578955207 109746934412227200 61 NB :=
  (chkN_sound [] sk_nil 2 2087783578955207 109746934412227200 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near29 : Good 3 172296887 8903491200 25 NB :=
  (good_split (chkN_sound [(2, 6374984819, 338332665600, 39), (2, 322912106036807, 17150091722755200, 39), (2, 289631067047, 15340715337600, 43), (2, 486869823706007, 25788116429136000, 43), (2, 7408766141, 391753612800, 45), (2, 13698808594709, 724744183680000, 45), (2, 589048769572487, 31164008801731200, 45), (2, 380603823383, 20095179638400, 49), (2, 840753845853047, 44390679188803200, 49), (2, 599765463647, 31527262339200, 61), (2, 2087783578955207, 109746934412227200, 61)] (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 sk_nil))))))))))) 3 172296887 8903491200 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 172296887 8903491200 61 NB (by decide +kernel) rfl (by decide)))

private theorem near30 : Good 2 122847680431 6552991921920 33 NB :=
  (chkN_sound [] sk_nil 2 122847680431 6552991921920 33 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 118056620894191 6303978228887040 33 NB :=
  (chkN_sound [] sk_nil 2 118056620894191 6303978228887040 33 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 146624650837 7781677907280 39 NB :=
  (chkN_sound [] sk_nil 2 146624650837 7781677907280 39 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 200729146995853 10660898732973600 39 NB :=
  (chkN_sound [] sk_nil 2 200729146995853 10660898732973600 39 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 6661514542081 352837658795880 43 NB :=
  (chkN_sound [] sk_nil 2 6661514542081 352837658795880 43 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 170401621243 9010363892640 45 NB :=
  (chkN_sound [] sk_nil 2 170401621243 9010363892640 45 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 7327269713449 387650428381080 45 NB :=
  (chkN_sound [] sk_nil 2 7327269713449 387650428381080 45 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 315072597678307 16669173201384000 45 NB :=
  (chkN_sound [] sk_nil 2 315072597678307 16669173201384000 45 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 13548121700167201 716774652440509560 45 NB :=
  (chkN_sound [] sk_nil 2 13548121700167201 716774652440509560 45 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 186252934847 9829487882880 49 NB :=
  (chkN_sound [] sk_nil 2 186252934847 9829487882880 49 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 8753887937809 462190711492920 49 NB :=
  (chkN_sound [] sk_nil 2 8753887937809 462190711492920 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near41 : Good 3 3962828401 204780997560 25 NB :=
  (good_split (chkN_sound [(2, 122847680431, 6552991921920, 33), (2, 118056620894191, 6303978228887040, 33), (2, 146624650837, 7781677907280, 39), (2, 200729146995853, 10660898732973600, 39), (2, 6661514542081, 352837658795880, 43), (2, 170401621243, 9010363892640, 45), (2, 7327269713449, 387650428381080, 45), (2, 315072597678307, 16669173201384000, 45), (2, 13548121700167201, 716774652440509560, 45), (2, 186252934847, 9829487882880, 49), (2, 8753887937809, 462190711492920, 49)] (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 sk_nil))))))))))) 3 3962828401 204780997560 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3962828401 204780997560 49 NB (by decide +kernel) rfl (by decide)))

private theorem near42 : Good 3 2096336224129 108329164508280 25 NB :=
  (chkN_sound [] sk_nil 3 2096336224129 108329164508280 25 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 17658767 923947200 45 NB :=
  (chkN_sound [] sk_nil 2 17658767 923947200 45 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 32651060183 1709302320000 45 NB :=
  (chkN_sound [] sk_nil 2 32651060183 1709302320000 45 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 1403995587869 73500020758800 45 NB :=
  (chkN_sound [] sk_nil 2 1403995587869 73500020758800 45 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 907167821 47394291600 49 NB :=
  (chkN_sound [] sk_nil 2 907167821 47394291600 49 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 2003933716589 104694998086800 49 NB :=
  (chkN_sound [] sk_nil 2 2003933716589 104694998086800 49 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 3 410669 20998800 31 NB :=
  (chkN_sound [(2, 17658767, 923947200, 45), (2, 32651060183, 1709302320000, 45), (2, 1403995587869, 73500020758800, 45), (2, 907167821, 47394291600, 49), (2, 2003933716589, 104694998086800, 49)] (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 sk_nil))))) 3 410669 20998800 31 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 20019703081 1050453070680 43 NB :=
  (chkN_sound [] sk_nil 2 20019703081 1050453070680 43 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 33653120879161 1765837217749800 43 NB :=
  (chkN_sound [] sk_nil 2 33653120879161 1765837217749800 43 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 512104243 26825267040 45 NB :=
  (chkN_sound [] sk_nil 2 512104243 26825267040 45 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 22020482449 1154096147880 45 NB :=
  (chkN_sound [] sk_nil 2 22020482449 1154096147880 45 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 946880745307 49626744024000 45 NB :=
  (chkN_sound [] sk_nil 2 946880745307 49626744024000 45 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 40715872048201 2133950602697160 45 NB :=
  (chkN_sound [] sk_nil 2 40715872048201 2133950602697160 45 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 1750782498072643 91759876525643040 45 NB :=
  (chkN_sound [] sk_nil 2 1750782498072643 91759876525643040 45 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 559741847 29263927680 49 NB :=
  (chkN_sound [] sk_nil 2 559741847 29263927680 49 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 26307866809 1376014266120 49 NB :=
  (chkN_sound [] sk_nil 2 26307866809 1376014266120 49 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 58114077781081 3039644777786760 49 NB :=
  (chkN_sound [] sk_nil 2 58114077781081 3039644777786760 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near59 : Good 3 11909401 609665160 31 NB :=
  (good_split (chkN_sound [(2, 20019703081, 1050453070680, 43), (2, 33653120879161, 1765837217749800, 43), (2, 512104243, 26825267040, 45), (2, 22020482449, 1154096147880, 45), (2, 946880745307, 49626744024000, 45), (2, 40715872048201, 2133950602697160, 45), (2, 1750782498072643, 91759876525643040, 45), (2, 559741847, 29263927680, 49), (2, 26307866809, 1376014266120, 49), (2, 58114077781081, 3039644777786760, 49)] (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 sk_nil)))))))))) 3 11909401 609665160 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11909401 609665160 49 NB (by decide +kernel) rfl (by decide)))

private theorem near60 : Good 3 345372629 17680989600 31 NB :=
  (chkN_sound [] sk_nil 3 345372629 17680989600 31 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 3 10015806241 512749398360 31 NB :=
  (chkN_sound [] sk_nil 3 10015806241 512749398360 31 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 3 438991 22398720 33 NB :=
  (chkN_sound [] sk_nil 3 438991 22398720 33 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 3 421870351 21547568640 33 NB :=
  (chkN_sound [] sk_nil 3 421870351 21547568640 33 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 3 13077980881 667975327800 33 NB :=
  (chkN_sound [] sk_nil 3 13077980881 667975327800 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 4 14161 699960 19 NB :=
  (good_split (chkN_sound [(3, 325703, 16799040, 25), (3, 7491169, 387077880, 25), (3, 172296887, 8903491200, 25), (3, 3962828401, 204780997560, 25), (3, 2096336224129, 108329164508280, 25), (3, 410669, 20998800, 31), (3, 11909401, 609665160, 31), (3, 345372629, 17680989600, 31), (3, 10015806241, 512749398360, 31), (3, 438991, 22398720, 33), (3, 421870351, 21547568640, 33), (3, 13077980881, 667975327800, 33)] (sk_cons near11 (sk_cons near17 (sk_cons near29 (sk_cons near41 (sk_cons near42 (sk_cons near48 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 sk_nil)))))))))))) 4 14161 699960 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 14161 699960 33 NB (by decide +kernel) rfl (by decide)))

private theorem near66 : Good 2 4767874043051 252798545491200 39 NB :=
  (chkN_sound [] sk_nil 2 4767874043051 252798545491200 39 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 176411339592887 9353551039081920 39 NB :=
  (chkN_sound [] sk_nil 2 176411339592887 9353551039081920 39 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 158229448727 8366728656960 43 NB :=
  (chkN_sound [] sk_nil 2 158229448727 8366728656960 43 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 265983703310087 14064674820465600 43 NB :=
  (chkN_sound [] sk_nil 2 265983703310087 14064674820465600 43 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 4047511181 213659930880 45 NB :=
  (chkN_sound [] sk_nil 2 4047511181 213659930880 45 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 7483848173669 395270872128000 45 NB :=
  (chkN_sound [] sk_nil 2 7483848173669 395270872128000 45 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 321805471467767 16996652357411520 45 NB :=
  (chkN_sound [] sk_nil 2 321805471467767 16996652357411520 45 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 207929120903 10959783272640 49 NB :=
  (chkN_sound [] sk_nil 2 207929120903 10959783272640 49 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 459315428074727 24210394332822720 49 NB :=
  (chkN_sound [] sk_nil 2 459315428074727 24210394332822720 49 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 742716513278327 39052281431401920 55 NB :=
  (chkN_sound [] sk_nil 2 742716513278327 39052281431401920 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 3 94128167 4855907520 25 NB :=
  (good_split (chkN_sound [(2, 4767874043051, 252798545491200, 39), (2, 176411339592887, 9353551039081920, 39), (2, 158229448727, 8366728656960, 43), (2, 265983703310087, 14064674820465600, 43), (2, 4047511181, 213659930880, 45), (2, 7483848173669, 395270872128000, 45), (2, 321805471467767, 16996652357411520, 45), (2, 207929120903, 10959783272640, 49), (2, 459315428074727, 24210394332822720, 49), (2, 742716513278327, 39052281431401920, 55)] (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 sk_nil)))))))))) 3 94128167 4855907520 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 94128167 4855907520 55 NB (by decide +kernel) rfl (by decide)))

private theorem near77 : Good 2 3639277320721 192783372804120 43 NB :=
  (chkN_sound [] sk_nil 2 3639277320721 192783372804120 43 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 93092757163 4923080907360 45 NB :=
  (chkN_sound [] sk_nil 2 93092757163 4923080907360 45 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 172128507994387 9107699678616000 45 NB :=
  (chkN_sound [] sk_nil 2 172128507994387 9107699678616000 45 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 4782369780769 252531672907080 49 NB :=
  (chkN_sound [] sk_nil 2 4782369780769 252531672907080 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 2164947841 111888202440 25 NB :=
  (good_split (chkN_sound [(2, 3639277320721, 192783372804120, 43), (2, 93092757163, 4923080907360, 45), (2, 172128507994387, 9107699678616000, 45), (2, 4782369780769, 252531672907080, 49)] (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 sk_nil)))) 3 2164947841 111888202440 25 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2164947841 111888202440 57 NB (by decide +kernel) rfl (by decide)))

private theorem near82 : Good 3 49793800343 2573630985600 25 NB :=
  (chkN_sound [] sk_nil 3 49793800343 2573630985600 25 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 53827098170783 2841298319917440 49 NB :=
  (chkN_sound [] sk_nil 2 53827098170783 2841298319917440 49 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 2529873614026801 133600214751117960 49 NB :=
  (chkN_sound [] sk_nil 2 2529873614026801 133600214751117960 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near85 : Good 3 1145257407889 59193714998280 25 NB :=
  (good_split (chkN_sound [(2, 53827098170783, 2841298319917440, 49), (2, 2529873614026801, 133600214751117960, 49)] (sk_cons near83 (sk_cons near84 sk_nil)) 3 1145257407889 59193714998280 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1145257407889 59193714998280 49 NB (by decide +kernel) rfl (by decide)))

private theorem near86 : Good 3 118683341 6069884400 31 NB :=
  (chkN_sound [] sk_nil 3 118683341 6069884400 31 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 9668063641201 504543561380040 55 NB :=
  (chkN_sound [] sk_nil 2 9668063641201 504543561380040 55 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 3 3441816889 176228977080 31 NB :=
  (chkN_sound [(2, 9668063641201, 504543561380040, 55)] (sk_cons near87 sk_nil) 3 3441816889 176228977080 31 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 3 126868399 6474543360 33 NB :=
  (chkN_sound [] sk_nil 3 126868399 6474543360 33 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 3 3932920369 200913173640 33 NB :=
  (chkN_sound [] sk_nil 3 3932920369 200913173640 33 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 3 3779536474609 193084034411400 33 NB :=
  (chkN_sound [] sk_nil 3 3779536474609 193084034411400 33 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 3 151423573 7688520240 39 NB :=
  (chkN_sound [] sk_nil 3 151423573 7688520240 39 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 3 207298871437 10533272728800 39 NB :=
  (chkN_sound [] sk_nil 3 207298871437 10533272728800 39 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 3 7670058243169 389731293295080 39 NB :=
  (chkN_sound [] sk_nil 3 7670058243169 389731293295080 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near95 : Good 4 4092529 202329480 19 NB :=
  (good_split (chkN_sound [(3, 94128167, 4855907520, 25), (3, 2164947841, 111888202440, 25), (3, 49793800343, 2573630985600, 25), (3, 1145257407889, 59193714998280, 25), (3, 118683341, 6069884400, 31), (3, 3441816889, 176228977080, 31), (3, 126868399, 6474543360, 33), (3, 3932920369, 200913173640, 33), (3, 3779536474609, 193084034411400, 33), (3, 151423573, 7688520240, 39), (3, 207298871437, 10533272728800, 39), (3, 7670058243169, 389731293295080, 39)] (sk_cons near76 (sk_cons near81 (sk_cons near82 (sk_cons near85 (sk_cons near86 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 sk_nil)))))))))))) 4 4092529 202329480 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4092529 202329480 39 NB (by decide +kernel) rfl (by decide)))

private theorem near96 : Good 3 27203040263 1403358258240 25 NB :=
  (chkN_sound [] sk_nil 3 27203040263 1403358258240 25 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 3 625669926049 32335713200280 25 NB :=
  (chkN_sound [] sk_nil 3 625669926049 32335713200280 25 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 3 994685080921 50930210121960 31 NB :=
  (chkN_sound [] sk_nil 3 994685080921 50930210121960 31 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 3 36664967311 1871144344320 33 NB :=
  (chkN_sound [] sk_nil 3 36664967311 1871144344320 33 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 3 35235033585871 1800040859235840 33 NB :=
  (chkN_sound [] sk_nil 3 35235033585871 1800040859235840 33 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 3 43761412597 2221983908880 39 NB :=
  (chkN_sound [] sk_nil 3 43761412597 2221983908880 39 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 3 1988187420961 100749428289480 43 NB :=
  (chkN_sound [] sk_nil 3 1988187420961 100749428289480 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near103 : Good 4 1182740881 58473260760 19 NB :=
  (good_split (chkN_sound [(3, 27203040263, 1403358258240, 25), (3, 625669926049, 32335713200280, 25), (3, 994685080921, 50930210121960, 31), (3, 36664967311, 1871144344320, 33), (3, 35235033585871, 1800040859235840, 33), (3, 43761412597, 2221983908880, 39), (3, 1988187420961, 100749428289480, 43)] (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 sk_nil))))))) 4 1182740881 58473260760 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1182740881 58473260760 43 NB (by decide +kernel) rfl (by decide)))

private theorem near104 : Good 4 341812114609 16898772400680 19 NB :=
  (chkN_sound [] sk_nil 4 341812114609 16898772400680 19 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 4 98783701122001 4883745223837560 19 NB :=
  (chkN_sound [] sk_nil 4 98783701122001 4883745223837560 19 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 4133496773 219597050880 39 NB :=
  (chkN_sound [] sk_nil 2 4133496773 219597050880 39 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 5658757082237 300847959705600 39 NB :=
  (chkN_sound [] sk_nil 2 5658757082237 300847959705600 39 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 209374012042769 11131380287976960 39 NB :=
  (chkN_sound [] sk_nil 2 209374012042769 11131380287976960 39 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 187794812849 9956992596480 43 NB :=
  (chkN_sound [] sk_nil 2 187794812849 9956992596480 43 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 315683080399169 16737947267212800 43 NB :=
  (chkN_sound [] sk_nil 2 315683080399169 16737947267212800 43 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 246780928961 13042909048320 49 NB :=
  (chkN_sound [] sk_nil 2 246780928961 13042909048320 49 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 545139072074849 28812063473487360 49 NB :=
  (chkN_sound [] sk_nil 2 545139072074849 28812063473487360 49 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 881493993268049 46474947740136960 55 NB :=
  (chkN_sound [] sk_nil 2 881493993268049 46474947740136960 55 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 388883845049 20462977820160 61 NB :=
  (chkN_sound [] sk_nil 2 388883845049 20462977820160 61 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 6814683869 358289925120 63 NB :=
  (chkN_sound [] sk_nil 2 6814683869 358289925120 63 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 25357438676549 1333555101296640 63 NB :=
  (chkN_sound [] sk_nil 2 25357438676549 1333555101296640 63 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 1546803759269489 81346866957964800 63 NB :=
  (chkN_sound [] sk_nil 2 1546803759269489 81346866957964800 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 3 111716129 5778869760 25 NB :=
  (good_split (chkN_sound [(2, 4133496773, 219597050880, 39), (2, 5658757082237, 300847959705600, 39), (2, 209374012042769, 11131380287976960, 39), (2, 187794812849, 9956992596480, 43), (2, 315683080399169, 16737947267212800, 43), (2, 246780928961, 13042909048320, 49), (2, 545139072074849, 28812063473487360, 49), (2, 881493993268049, 46474947740136960, 55), (2, 388883845049, 20462977820160, 61), (2, 6814683869, 358289925120, 63), (2, 25357438676549, 1333555101296640, 63), (2, 1546803759269489, 81346866957964800, 63)] (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 sk_nil)))))))))))) 3 111716129 5778869760 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 111716129 5778869760 63 NB (by decide +kernel) rfl (by decide)))

private theorem near119 : Good 2 130151412891451 6932038404883200 39 NB :=
  (chkN_sound [] sk_nil 2 130151412891451 6932038404883200 39 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 4319280695527 229425704410560 43 NB :=
  (chkN_sound [] sk_nil 2 4319280695527 229425704410560 43 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 5675961366103 300530362655040 49 NB :=
  (chkN_sound [] sk_nil 2 5675961366103 300530362655040 49 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 8944328436127 471501113939520 61 NB :=
  (chkN_sound [] sk_nil 2 8944328436127 471501113939520 61 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 156737728987 8255597024640 63 NB :=
  (chkN_sound [] sk_nil 2 156737728987 8255597024640 63 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 583221089560627 30727332125710080 63 NB :=
  (chkN_sound [] sk_nil 2 583221089560627 30727332125710080 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 3 2569470967 133154790720 25 NB :=
  (good_split (chkN_sound [(2, 130151412891451, 6932038404883200, 39), (2, 4319280695527, 229425704410560, 43), (2, 5675961366103, 300530362655040, 49), (2, 8944328436127, 471501113939520, 61), (2, 156737728987, 8255597024640, 63), (2, 583221089560627, 30727332125710080, 63)] (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 sk_nil)))))) 3 2569470967 133154790720 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2569470967 133154790720 69 NB (by decide +kernel) rfl (by decide)))

private theorem near126 : Good 3 59097832241 3062800972800 25 NB :=
  (chkN_sound [] sk_nil 3 59097832241 3062800972800 25 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 3818133647594287 201683070628912320 55 NB :=
  (chkN_sound [] sk_nil 2 3818133647594287 201683070628912320 55 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 80195758351037 4226679789638400 61 NB :=
  (chkN_sound [] sk_nil 2 80195758351037 4226679789638400 61 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 4731549742711183 249444552251826240 61 NB :=
  (chkN_sound [] sk_nil 2 4731549742711183 249444552251826240 61 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 82914258634123 4367569115959680 63 NB :=
  (chkN_sound [] sk_nil 2 82914258634123 4367569115959680 63 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 5057769776681503 266492160736701120 63 NB :=
  (chkN_sound [] sk_nil 2 5057769776681503 266492160736701120 63 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 3 1359250141543 70444663160640 25 NB :=
  (chkN_sound [(2, 3818133647594287, 201683070628912320, 55), (2, 80195758351037, 4226679789638400, 61), (2, 4731549742711183, 249444552251826240, 61), (2, 82914258634123, 4367569115959680, 63), (2, 5057769776681503, 266492160736701120, 63)] (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 sk_nil))))) 3 1359250141543 70444663160640 25 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 3 140859467 7223587200 31 NB :=
  (chkN_sound [] sk_nil 3 140859467 7223587200 31 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 3 4084924543 209724815040 31 NB :=
  (chkN_sound [] sk_nil 3 4084924543 209724815040 31 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 3 150573913 7705159680 33 NB :=
  (chkN_sound [] sk_nil 3 150573913 7705159680 33 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 3 4485747442183 229783512763200 33 NB :=
  (chkN_sound [] sk_nil 3 4485747442183 229783512763200 33 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 3 179717251 9149877120 39 NB :=
  (chkN_sound [] sk_nil 3 179717251 9149877120 39 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 3 246032916619 12535331654400 39 NB :=
  (chkN_sound [] sk_nil 3 246032916619 12535331654400 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 4 4857223 240786240 19 NB :=
  (good_split (chkN_sound [(3, 111716129, 5778869760, 25), (3, 2569470967, 133154790720, 25), (3, 59097832241, 3062800972800, 25), (3, 1359250141543, 70444663160640, 25), (3, 140859467, 7223587200, 31), (3, 4084924543, 209724815040, 31), (3, 150573913, 7705159680, 33), (3, 4485747442183, 229783512763200, 33), (3, 179717251, 9149877120, 39), (3, 246032916619, 12535331654400, 39)] (sk_cons near118 (sk_cons near125 (sk_cons near126 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 sk_nil)))))))))) 4 4857223 240786240 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4857223 240786240 39 NB (by decide +kernel) rfl (by decide)))

private theorem near140 : Good 3 32285961281 1670432186880 25 NB :=
  (chkN_sound [] sk_nil 3 32285961281 1670432186880 25 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 3 742577109463 38489541639360 25 NB :=
  (chkN_sound [] sk_nil 3 742577109463 38489541639360 25 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 3 1180543192927 60622768115520 31 NB :=
  (chkN_sound [] sk_nil 3 1180543192927 60622768115520 31 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 3 43515860857 2227242915840 33 NB :=
  (chkN_sound [] sk_nil 3 43515860857 2227242915840 33 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 3 51938285539 2644850962560 39 NB :=
  (chkN_sound [] sk_nil 3 51938285539 2644850962560 39 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 3 2359682648407 119923110749760 43 NB :=
  (chkN_sound [] sk_nil 3 2359682648407 119923110749760 43 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 4 1403737447 69601341120 19 NB :=
  (chkN_sound [(3, 32285961281, 1670432186880, 25), (3, 742577109463, 38489541639360, 25), (3, 1180543192927, 60622768115520, 31), (3, 43515860857, 2227242915840, 33), (3, 51938285539, 2644850962560, 39), (3, 2359682648407, 119923110749760, 43)] (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 sk_nil)))))) 4 1403737447 69601341120 19 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 4 405680122183 20114801701440 19 NB :=
  (chkN_sound [] sk_nil 4 405680122183 20114801701440 19 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 4 117241555310887 5813177705833920 19 NB :=
  (chkN_sound [] sk_nil 4 117241555310887 5813177705833920 19 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 35094377047667 1886184595944000 33 NB :=
  (chkN_sound [] sk_nil 2 35094377047667 1886184595944000 33 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 63879053987 3405510878400 43 NB :=
  (chkN_sound [] sk_nil 2 63879053987 3405510878400 43 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 1634026961 86966035200 45 NB :=
  (chkN_sound [] sk_nil 2 1634026961 86966035200 45 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 3021315850889 160887165120000 45 NB :=
  (chkN_sound [] sk_nil 2 3021315850889 160887165120000 45 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 129916581588227 6918150076660800 45 NB :=
  (chkN_sound [] sk_nil 2 129916581588227 6918150076660800 45 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 83943385043 4460962305600 49 NB :=
  (chkN_sound [] sk_nil 2 83943385043 4460962305600 49 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 185430937559987 9854360605108800 49 NB :=
  (chkN_sound [] sk_nil 2 185430937559987 9854360605108800 49 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 299843225331587 15895456240276800 55 NB :=
  (chkN_sound [] sk_nil 2 299843225331587 15895456240276800 55 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 132280182587 6998789332800 61 NB :=
  (chkN_sound [] sk_nil 2 132280182587 6998789332800 61 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 460467315585347 24362904257524800 61 NB :=
  (chkN_sound [] sk_nil 2 460467315585347 24362904257524800 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 3 38000627 1976500800 21 NB :=
  (good_split (chkN_sound [(2, 35094377047667, 1886184595944000, 33), (2, 63879053987, 3405510878400, 43), (2, 1634026961, 86966035200, 45), (2, 3021315850889, 160887165120000, 45), (2, 129916581588227, 6918150076660800, 45), (2, 83943385043, 4460962305600, 49), (2, 185430937559987, 9854360605108800, 49), (2, 299843225331587, 15895456240276800, 55), (2, 132280182587, 6998789332800, 61), (2, 460467315585347, 24362904257524800, 61)] (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 sk_nil)))))))))) 3 38000627 1976500800 21 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38000627 1976500800 61 NB (by decide +kernel) rfl (by decide)))

private theorem near160 : Good 2 425265016757 22895785267200 33 NB :=
  (chkN_sound [] sk_nil 2 425265016757 22895785267200 33 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 1083739881413 57239463168000 81 NB :=
  (chkN_sound [] sk_nil 2 1083739881413 57239463168000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 3 13718226347 715493289600 21 NB :=
  (good_split (chkN_sound [(2, 425265016757, 22895785267200, 33), (2, 1083739881413, 57239463168000, 81)] (sk_cons near160 (sk_cons near161 sk_nil)) 3 13718226347 715493289600 21 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13718226347 715493289600 85 NB (by decide +kernel) rfl (by decide)))

private theorem near163 : Good 2 8080035318383 435023082478080 33 NB :=
  (chkN_sound [] sk_nil 2 8080035318383 435023082478080 33 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 3 260646300593 13594471327440 21 NB :=
  (chkN_sound [(2, 8080035318383, 435023082478080, 33)] (sk_cons near163 sk_nil) 3 260646300593 13594471327440 21 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 3 62001023 3162401280 33 NB :=
  (chkN_sound [] sk_nil 3 62001023 3162401280 33 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 3 3362055473 170275543920 43 NB :=
  (chkN_sound [] sk_nil 3 3362055473 170275543920 43 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 3 5651615250113 286237339981200 43 NB :=
  (chkN_sound [] sk_nil 3 5651615250113 286237339981200 43 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 4 2000033 98825040 19 NB :=
  (chkN_sound [(3, 38000627, 1976500800, 21), (3, 13718226347, 715493289600, 21), (3, 260646300593, 13594471327440, 21), (3, 62001023, 3162401280, 33), (3, 3362055473, 170275543920, 43), (3, 5651615250113, 286237339981200, 43)] (sk_cons near159 (sk_cons near162 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 sk_nil)))))) 4 2000033 98825040 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 2 20026330429 1078730214400 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 20026330429 1078730214400 33 721 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 20026330429 1078730214400 721 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 2 620816243299 33474346965600 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 620816243299 33474346965600 33 1111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 620816243299 33474346965600 1111 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 2 19245303542269 1037738466252800 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 19245303542269 1037738466252800 33 1083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 19245303542269 1037738466252800 1083 NB (by decide +kernel) rfl (by decide)))

private theorem near172 : Good 2 1085943917779 58082879981600 43 NB :=
  (chkN_sound [] sk_nil 2 1085943917779 58082879981600 43 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 27778458337 1483254044800 45 NB :=
  (chkN_sound [] sk_nil 2 27778458337 1483254044800 45 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 1194473708491 63813634245600 45 NB :=
  (chkN_sound [] sk_nil 2 1194473708491 63813634245600 45 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 51362369465113 2744019982880000 45 NB :=
  (chkN_sound [] sk_nil 2 51362369465113 2744019982880000 45 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 2248763103979 119368240287200 61 NB :=
  (chkN_sound [] sk_nil 2 2248763103979 119368240287200 61 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 7827944364950899 415522867058895200 61 NB :=
  (chkN_sound [] sk_nil 2 7827944364950899 415522867058895200 61 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 39406650199 2090039790400 63 NB :=
  (chkN_sound [] sk_nil 2 39406650199 2090039790400 63 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 2403805662139 127526137533600 63 NB :=
  (chkN_sound [] sk_nil 2 2403805662139 127526137533600 63 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 146632145390479 7779128099868800 63 NB :=
  (chkN_sound [] sk_nil 2 146632145390479 7779128099868800 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 3 646010659 33710319200 21 NB :=
  (good_split (chkN_sound [(2, 20026330429, 1078730214400, 33), (2, 620816243299, 33474346965600, 33), (2, 19245303542269, 1037738466252800, 33), (2, 1085943917779, 58082879981600, 43), (2, 27778458337, 1483254044800, 45), (2, 1194473708491, 63813634245600, 45), (2, 51362369465113, 2744019982880000, 45)] (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 sk_nil))))))) 3 646010659 33710319200 21 47 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2248763103979, 119368240287200, 61), (2, 7827944364950899, 415522867058895200, 61), (2, 39406650199, 2090039790400, 63), (2, 2403805662139, 127526137533600, 63), (2, 146632145390479, 7779128099868800, 63)] (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 sk_nil))))) 3 646010659 33710319200 47 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 646010659 33710319200 67 NB (by decide +kernel) rfl (by decide))))

private theorem near182 : Good 2 576887518487 30824715876480 49 NB :=
  (chkN_sound [] sk_nil 2 576887518487 30824715876480 49 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 27113713368889 1449403827775320 49 NB :=
  (chkN_sound [] sk_nil 2 27113713368889 1449403827775320 49 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 34478234881489 1838565865715880 55 NB :=
  (chkN_sound [] sk_nil 2 34478234881489 1838565865715880 55 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 724177948739 38530894845600 61 NB :=
  (chkN_sound [] sk_nil 2 724177948739 38530894845600 61 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 42726498975601 2273964977471160 61 NB :=
  (chkN_sound [] sk_nil 2 42726498975601 2273964977471160 61 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 748726353781 39815258007120 63 NB :=
  (chkN_sound [] sk_nil 2 748726353781 39815258007120 63 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 45672307580641 2429372920015080 63 NB :=
  (chkN_sound [] sk_nil 2 45672307580641 2429372920015080 63 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 2786010762419101 148192390302500640 63 NB :=
  (chkN_sound [] sk_nil 2 2786010762419101 148192390302500640 63 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 61874254908361 3283474422425880 73 NB :=
  (chkN_sound [] sk_nil 2 61874254908361 3283474422425880 73 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 896016784033 47521436976240 75 NB :=
  (chkN_sound [] sk_nil 2 896016784033 47521436976240 75 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 65409225234409 3469707080846280 75 NB :=
  (chkN_sound [] sk_nil 2 65409225234409 3469707080846280 75 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 4774873442111857 253289259083359200 75 NB :=
  (chkN_sound [] sk_nil 2 4774873442111857 253289259083359200 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 3 12274202521 642181580760 21 NB :=
  (good_split (chkN_sound [(2, 576887518487, 30824715876480, 49), (2, 27113713368889, 1449403827775320, 49), (2, 34478234881489, 1838565865715880, 55), (2, 724177948739, 38530894845600, 61), (2, 42726498975601, 2273964977471160, 61), (2, 748726353781, 39815258007120, 63), (2, 45672307580641, 2429372920015080, 63), (2, 2786010762419101, 148192390302500640, 63), (2, 61874254908361, 3283474422425880, 73), (2, 896016784033, 47521436976240, 75), (2, 65409225234409, 3469707080846280, 75), (2, 4774873442111857, 253289259083359200, 75)] (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 sk_nil)))))))))))) 3 12274202521 642181580760 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12274202521 642181580760 75 NB (by decide +kernel) rfl (by decide)))

private theorem near195 : Good 2 431205008765251 23100535596907200 45 NB :=
  (chkN_sound [] sk_nil 2 431205008765251 23100535596907200 45 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 10960862851253 585750506419200 49 NB :=
  (chkN_sound [] sk_nil 2 10960862851253 585750506419200 49 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 515160554008891 27542476937252800 49 NB :=
  (chkN_sound [] sk_nil 2 515160554008891 27542476937252800 49 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 655086462748291 34937577080795200 55 NB :=
  (chkN_sound [] sk_nil 2 655086462748291 34937577080795200 55 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 13759381026041 732188133024000 61 NB :=
  (chkN_sound [] sk_nil 2 13759381026041 732188133024000 61 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 811803480536419 43211302983966400 61 NB :=
  (chkN_sound [] sk_nil 2 811803480536419 43211302983966400 61 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 14225800721839 756594404124800 63 NB :=
  (chkN_sound [] sk_nil 2 14225800721839 756594404124800 63 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 867773844032179 46164461787163200 63 NB :=
  (chkN_sound [] sk_nil 2 867773844032179 46164461787163200 63 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 16557899200829 878625759628800 73 NB :=
  (chkN_sound [] sk_nil 2 16557899200829 878625759628800 73 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 1175610843258859 62394632069195200 73 NB :=
  (chkN_sound [] sk_nil 2 1175610843258859 62394632069195200 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near205 : Good 3 233209847899 12203135550400 21 NB :=
  (good_split (chkN_sound [(2, 431205008765251, 23100535596907200, 45), (2, 10960862851253, 585750506419200, 49), (2, 515160554008891, 27542476937252800, 49), (2, 655086462748291, 34937577080795200, 55), (2, 13759381026041, 732188133024000, 61), (2, 811803480536419, 43211302983966400, 61), (2, 14225800721839, 756594404124800, 63), (2, 867773844032179, 46164461787163200, 63), (2, 16557899200829, 878625759628800, 73), (2, 1175610843258859, 62394632069195200, 73)] (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 sk_nil)))))))))) 3 233209847899 12203135550400 21 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 233209847899 12203135550400 73 NB (by decide +kernel) rfl (by decide)))

private theorem near206 : Good 2 350047981696399 18548900877884800 81 NB :=
  (chkN_sound [] sk_nil 2 350047981696399 18548900877884800 81 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 367771930136723 19476345921779040 85 NB :=
  (chkN_sound [] sk_nil 2 367771930136723 19476345921779040 85 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 3 4430987110081 231861260973560 21 NB :=
  (chkN_sound [(2, 350047981696399, 18548900877884800, 81), (2, 367771930136723, 19476345921779040, 85)] (sk_cons near206 (sk_cons near207 sk_nil)) 3 4430987110081 231861260973560 21 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 28934477411 1537190555520 39 NB :=
  (chkN_sound [] sk_nil 2 28934477411 1537190555520 39 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 39611299575659 2105951061062400 39 NB :=
  (chkN_sound [] sk_nil 2 39611299575659 2105951061062400 39 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 1314563689943 69699455977920 43 NB :=
  (chkN_sound [] sk_nil 2 1314563689943 69699455977920 43 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 2209781562794183 117166484498971200 43 NB :=
  (chkN_sound [] sk_nil 2 2209781562794183 117166484498971200 43 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 33626554829 1779904853760 45 NB :=
  (chkN_sound [] sk_nil 2 33626554829 1779904853760 45 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 1445941857647 76576361094720 45 NB :=
  (chkN_sound [] sk_nil 2 1445941857647 76576361094720 45 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 62175499878821 3292823979456000 45 NB :=
  (chkN_sound [] sk_nil 2 62175499878821 3292823979456000 45 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 2673546494789303 141591471568991040 45 NB :=
  (chkN_sound [] sk_nil 2 2673546494789303 141591471568991040 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 3 782012903 40452383040 25 NB :=
  (good_split (chkN_sound [(2, 28934477411, 1537190555520, 39), (2, 39611299575659, 2105951061062400, 39), (2, 1314563689943, 69699455977920, 43), (2, 2209781562794183, 117166484498971200, 43), (2, 33626554829, 1779904853760, 45), (2, 1445941857647, 76576361094720, 45), (2, 62175499878821, 3292823979456000, 45), (2, 2673546494789303, 141591471568991040, 45)] (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil)))))))) 3 782012903 40452383040 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 782012903 40452383040 45 NB (by decide +kernel) rfl (by decide)))

private theorem near218 : Good 2 30234964868689 1605991631491240 43 NB :=
  (chkN_sound [] sk_nil 2 30234964868689 1605991631491240 43 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 773410761067 41011974338720 45 NB :=
  (chkN_sound [] sk_nil 2 773410761067 41011974338720 45 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 33256662725881 1764446986890840 45 NB :=
  (chkN_sound [] sk_nil 2 33256662725881 1764446986890840 45 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 1430036497212883 75872152526632000 45 NB :=
  (chkN_sound [] sk_nil 2 1430036497212883 75872152526632000 45 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 845355948143 44740335642240 49 NB :=
  (chkN_sound [] sk_nil 2 845355948143 44740335642240 49 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 39731729562721 2103727865511160 49 NB :=
  (chkN_sound [] sk_nil 2 39731729562721 2103727865511160 49 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 62610299052889 3300531843941080 61 NB :=
  (chkN_sound [] sk_nil 2 62610299052889 3300531843941080 61 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 3694007644120451 194732310882849600 61 NB :=
  (chkN_sound [] sk_nil 2 3694007644120451 194732310882849600 61 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 1097164102909 57789600204560 63 NB :=
  (chkN_sound [] sk_nil 2 1097164102909 57789600204560 63 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 66927010277449 3526097702804040 63 NB :=
  (chkN_sound [] sk_nil 2 66927010277449 3526097702804040 63 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 4082547626924389 215092891961372320 63 NB :=
  (chkN_sound [] sk_nil 2 4082547626924389 215092891961372320 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near229 : Good 3 17986296769 932090325880 25 NB :=
  (good_split (chkN_sound [(2, 30234964868689, 1605991631491240, 43), (2, 773410761067, 41011974338720, 45), (2, 33256662725881, 1764446986890840, 45), (2, 1430036497212883, 75872152526632000, 45), (2, 845355948143, 44740335642240, 49), (2, 39731729562721, 2103727865511160, 49), (2, 62610299052889, 3300531843941080, 61), (2, 3694007644120451, 194732310882849600, 61), (2, 1097164102909, 57789600204560, 63), (2, 66927010277449, 3526097702804040, 63), (2, 4082547626924389, 215092891961372320, 63)] (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 sk_nil))))))))))) 3 17986296769 932090325880 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17986296769 932090325880 63 NB (by decide +kernel) rfl (by decide)))

private theorem near230 : Good 2 19443186807289 1029108624537600 49 NB :=
  (chkN_sound [] sk_nil 2 19443186807289 1029108624537600 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near231 : Good 3 413684825687 21439763011200 25 NB :=
  (good_split (chkN_sound [(2, 19443186807289, 1029108624537600, 49)] (sk_cons near230 sk_nil) 3 413684825687 21439763011200 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 413684825687 21439763011200 55 NB (by decide +kernel) rfl (by decide)))

private theorem near232 : Good 3 9514750990801 493116234773560 25 NB :=
  (chkN_sound [] sk_nil 3 9514750990801 493116234773560 25 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 3 1054017391 53936510720 33 NB :=
  (chkN_sound [] sk_nil 3 1054017391 53936510720 33 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 3 1258020757 64049606480 39 NB :=
  (chkN_sound [] sk_nil 3 1258020757 64049606480 39 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 3 63722525404321 3246676237987160 39 NB :=
  (chkN_sound [] sk_nil 3 63722525404321 3246676237987160 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near236 : Good 4 34000561 1685515960 19 NB :=
  (good_split (chkN_sound [(3, 646010659, 33710319200, 21), (3, 12274202521, 642181580760, 21), (3, 233209847899, 12203135550400, 21), (3, 4430987110081, 231861260973560, 21), (3, 782012903, 40452383040, 25), (3, 17986296769, 932090325880, 25), (3, 413684825687, 21439763011200, 25), (3, 9514750990801, 493116234773560, 25), (3, 1054017391, 53936510720, 33), (3, 1258020757, 64049606480, 39), (3, 63722525404321, 3246676237987160, 39)] (sk_cons near181 (sk_cons near194 (sk_cons near205 (sk_cons near208 (sk_cons near217 (sk_cons near229 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 sk_nil))))))))))) 4 34000561 1685515960 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 34000561 1685515960 39 NB (by decide +kernel) rfl (by decide)))

private theorem near237 : Good 2 340447617293 18341927424000 33 NB :=
  (chkN_sound [] sk_nil 2 340447617293 18341927424000 33 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 55361175444323 2930696091216000 73 NB :=
  (chkN_sound [] sk_nil 2 55361175444323 2930696091216000 73 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 801699227819 42415707168000 75 NB :=
  (chkN_sound [] sk_nil 2 801699227819 42415707168000 75 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 4272255185047451 226075719205440000 75 NB :=
  (chkN_sound [] sk_nil 2 4272255185047451 226075719205440000 75 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 867592315037 45854818560000 81 NB :=
  (chkN_sound [] sk_nil 2 867592315037 45854818560000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 10982181203 573185232000 21 NB :=
  (good_split (chkN_sound [(2, 340447617293, 18341927424000, 33), (2, 55361175444323, 2930696091216000, 73), (2, 801699227819, 42415707168000, 75), (2, 4272255185047451, 226075719205440000, 75), (2, 867592315037, 45854818560000, 81)] (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil))))) 3 10982181203 573185232000 21 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10982181203 573185232000 87 NB (by decide +kernel) rfl (by decide)))

private theorem near243 : Good 4 578009537 28659261600 19 NB :=
  (chkN_sound [(3, 10982181203, 573185232000, 21)] (sk_cons near242 sk_nil) 4 578009537 28659261600 19 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 5787609493981 311816279987200 33 NB :=
  (chkN_sound [] sk_nil 2 5787609493981 311816279987200 33 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 8027974459393 428747384982400 45 NB :=
  (chkN_sound [] sk_nil 2 8027974459393 428747384982400 45 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 345202901753899 18445881812992800 45 NB :=
  (chkN_sound [] sk_nil 2 345202901753899 18445881812992800 45 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 8774762781197 467724419980800 49 NB :=
  (chkN_sound [] sk_nil 2 8774762781197 467724419980800 49 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 412413850716259 21992791997847200 49 NB :=
  (chkN_sound [] sk_nil 2 412413850716259 21992791997847200 49 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 11015127746609 584655524976000 61 NB :=
  (chkN_sound [] sk_nil 2 11015127746609 584655524976000 61 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 649892537049931 34504420232333600 61 NB :=
  (chkN_sound [] sk_nil 2 649892537049931 34504420232333600 61 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 11388521907511 604144042475200 63 NB :=
  (chkN_sound [] sk_nil 2 11388521907511 604144042475200 63 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 694699836358171 36862530849736800 63 NB :=
  (chkN_sound [] sk_nil 2 694699836358171 36862530849736800 63 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 13255492712021 701586629971200 73 NB :=
  (chkN_sound [] sk_nil 2 13255492712021 701586629971200 73 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 941139982553491 49822394986704800 73 NB :=
  (chkN_sound [] sk_nil 2 941139982553491 49822394986704800 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near255 : Good 3 186697080451 9744258749600 21 NB :=
  (good_split (chkN_sound [(2, 5787609493981, 311816279987200, 33), (2, 8027974459393, 428747384982400, 45), (2, 345202901753899, 18445881812992800, 45), (2, 8774762781197, 467724419980800, 49), (2, 412413850716259, 21992791997847200, 49), (2, 11015127746609, 584655524976000, 61), (2, 649892537049931, 34504420232333600, 61), (2, 11388521907511, 604144042475200, 63), (2, 694699836358171, 36862530849736800, 63), (2, 13255492712021, 701586629971200, 73), (2, 941139982553491, 49822394986704800, 73)] (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 sk_nil))))))))))) 3 186697080451 9744258749600 21 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 186697080451 9744258749600 73 NB (by decide +kernel) rfl (by decide)))

private theorem near256 : Good 3 3547244528569 185628129179880 21 NB :=
  (chkN_sound [] sk_nil 3 3547244528569 185628129179880 21 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 634838856668303 33477375360125760 55 NB :=
  (chkN_sound [] sk_nil 2 634838856668303 33477375360125760 55 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 13334102009053 701586629971200 61 NB :=
  (chkN_sound [] sk_nil 2 13334102009053 701586629971200 61 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 786712018534127 41405304278800320 61 NB :=
  (chkN_sound [] sk_nil 2 786712018534127 41405304278800320 61 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 13786105466987 724972850970240 63 NB :=
  (chkN_sound [] sk_nil 2 13786105466987 724972850970240 63 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 840952433486207 44235037019684160 63 NB :=
  (chkN_sound [] sk_nil 2 840952433486207 44235037019684160 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near262 : Good 3 226001728967 11693110499520 25 NB :=
  (good_split (chkN_sound [(2, 634838856668303, 33477375360125760, 55), (2, 13334102009053, 701586629971200, 61), (2, 786712018534127, 41405304278800320, 61), (2, 13786105466987, 724972850970240, 63), (2, 840952433486207, 44235037019684160, 63)] (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 sk_nil))))) 3 226001728967 11693110499520 25 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 226001728967 11693110499520 65 NB (by decide +kernel) rfl (by decide)))

private theorem near263 : Good 3 5198039766241 269428754426440 25 NB :=
  (chkN_sound [] sk_nil 3 5198039766241 269428754426440 25 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 9442941805969 483802446917640 33 NB :=
  (chkN_sound [] sk_nil 3 9442941805969 483802446917640 33 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 3 363567998773 18514091624240 39 NB :=
  (chkN_sound [] sk_nil 3 363567998773 18514091624240 39 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 3 402872647289 20462943374160 43 NB :=
  (chkN_sound [] sk_nil 3 402872647289 20462943374160 43 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 3 16517778538849 839467891278040 43 NB :=
  (chkN_sound [] sk_nil 3 16517778538849 839467891278040 43 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 3 18168573776521 922294090649640 45 NB :=
  (chkN_sound [] sk_nil 3 18168573776521 922294090649640 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near269 : Good 4 9826162129 487212937480 19 NB :=
  (good_split (chkN_sound [(3, 186697080451, 9744258749600, 21), (3, 3547244528569, 185628129179880, 21), (3, 226001728967, 11693110499520, 25), (3, 5198039766241, 269428754426440, 25), (3, 9442941805969, 483802446917640, 33), (3, 363567998773, 18514091624240, 39), (3, 402872647289, 20462943374160, 43), (3, 16517778538849, 839467891278040, 43), (3, 18168573776521, 922294090649640, 45)] (sk_cons near255 (sk_cons near256 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 sk_nil))))))))) 4 9826162129 487212937480 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9826162129 487212937480 45 NB (by decide +kernel) rfl (by decide)))

private theorem near270 : Good 3 53955456250339 2816092755135200 21 NB :=
  (chkN_sound [] sk_nil 3 53955456250339 2816092755135200 21 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 4 2839760855281 140804637756760 19 NB :=
  (chkN_sound [(3, 53955456250339, 2816092755135200, 21)] (sk_cons near270 sk_nil) 4 2839760855281 140804637756760 19 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 4 48275934539777 2393678847355200 19 NB :=
  (chkN_sound [] sk_nil 4 48275934539777 2393678847355200 19 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 223709691149 12050737920000 31 NB :=
  (chkN_sound [] sk_nil 2 223709691149 12050737920000 31 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 245660639333669 13203305913600000 33 NB :=
  (chkN_sound [] sk_nil 2 245660639333669 13203305913600000 33 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 498535051692629 26650269169920000 39 NB :=
  (chkN_sound [] sk_nil 2 498535051692629 26650269169920000 39 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 447153377909 23838600960000 43 NB :=
  (chkN_sound [] sk_nil 2 447153377909 23838600960000 43 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 751664828265029 40073269305600000 43 NB :=
  (chkN_sound [] sk_nil 2 751664828265029 40073269305600000 43 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 11438188727 608762880000 45 NB :=
  (chkN_sound [] sk_nil 2 11438188727 608762880000 45 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 21149210956223 1126211328000000 45 NB :=
  (chkN_sound [] sk_nil 2 21149210956223 1126211328000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 909416071117589 48427100939520000 45 NB :=
  (chkN_sound [] sk_nil 2 909416071117589 48427100939520000 45 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 587603695301 31226768640000 49 NB :=
  (chkN_sound [] sk_nil 2 587603695301 31226768640000 49 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 1298016562919909 68980596030720000 49 NB :=
  (chkN_sound [] sk_nil 2 1298016562919909 68980596030720000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near283 : Good 3 266004389 13835520000 21 NB :=
  (good_split (chkN_sound [(2, 223709691149, 12050737920000, 31), (2, 245660639333669, 13203305913600000, 33), (2, 498535051692629, 26650269169920000, 39), (2, 447153377909, 23838600960000, 43), (2, 751664828265029, 40073269305600000, 43), (2, 11438188727, 608762880000, 45), (2, 21149210956223, 1126211328000000, 45), (2, 909416071117589, 48427100939520000, 45), (2, 587603695301, 31226768640000, 49), (2, 1298016562919909, 68980596030720000, 49)] (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 sk_nil)))))))))) 3 266004389 13835520000 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266004389 13835520000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near284 : Good 2 2976855117299 160270663680000 33 NB :=
  (chkN_sound [] sk_nil 2 2976855117299 160270663680000 33 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 3 96027584429 5008458240000 21 NB :=
  (chkN_sound [(2, 2976855117299, 160270663680000, 33)] (sk_cons near284 sk_nil) 3 96027584429 5008458240000 21 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 56560247228681 3045164746752000 33 NB :=
  (chkN_sound [] sk_nil 2 56560247228681 3045164746752000 33 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 3 1824524104151 95161398336000 21 NB :=
  (chkN_sound [(2, 56560247228681, 3045164746752000, 33)] (sk_cons near286 sk_nil) 3 1824524104151 95161398336000 21 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 3 434007161 22136832000 33 NB :=
  (chkN_sound [] sk_nil 3 434007161 22136832000 33 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 3 417080881721 21295632384000 33 NB :=
  (chkN_sound [] sk_nil 3 417080881721 21295632384000 33 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 3 518008547 26287488000 39 NB :=
  (chkN_sound [] sk_nil 3 518008547 26287488000 39 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 3 709153700843 36013858560000 39 NB :=
  (chkN_sound [] sk_nil 3 709153700843 36013858560000 39 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 3 26238686931191 1332513458496000 39 NB :=
  (chkN_sound [] sk_nil 3 26238686931191 1332513458496000 39 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 3 23534388311 1191930048000 43 NB :=
  (chkN_sound [] sk_nil 3 23534388311 1191930048000 43 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 3 39561306750791 2003663465280000 43 NB :=
  (chkN_sound [] sk_nil 3 39561306750791 2003663465280000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 4 14000231 691776000 19 NB :=
  (good_split (chkN_sound [(3, 266004389, 13835520000, 21), (3, 96027584429, 5008458240000, 21), (3, 1824524104151, 95161398336000, 21), (3, 434007161, 22136832000, 33), (3, 417080881721, 21295632384000, 33), (3, 518008547, 26287488000, 39), (3, 709153700843, 36013858560000, 39), (3, 26238686931191, 1332513458496000, 39), (3, 23534388311, 1191930048000, 43), (3, 39561306750791, 2003663465280000, 43)] (sk_cons near283 (sk_cons near285 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 sk_nil)))))))))) 4 14000231 691776000 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 14000231 691776000 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near296 : Good 2 131140163777 7079174400000 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 131140163777 7079174400000 31 1751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 131140163777 7079174400000 1751 3165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 131140163777 7079174400000 3165 3849 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 131140163777 7079174400000 3849 4537 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 131140163777 7079174400000 4537 5229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 131140163777 7079174400000 5229 5911 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 131140163777 7079174400000 5911 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near297 : Good 2 140184313003 7551119360000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 140184313003 7551119360000 33 753 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 140184313003 7551119360000 753 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 2 4345713703093 234320672640000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 4345713703093 234320672640000 33 1105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4345713703093 234320672640000 1105 NB (by decide +kernel) rfl (by decide)))

private theorem near299 : Good 2 7601607424453 406580583040000 43 NB :=
  (chkN_sound [] sk_nil 2 7601607424453 406580583040000 43 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 194449208359 10382789120000 45 NB :=
  (chkN_sound [] sk_nil 2 194449208359 10382789120000 45 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 8361315959437 446695904640000 45 NB :=
  (chkN_sound [] sk_nil 2 8361315959437 446695904640000 45 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 359536586255791 19208159872000000 45 NB :=
  (chkN_sound [] sk_nil 2 359536586255791 19208159872000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 212537506811 11326679040000 49 NB :=
  (chkN_sound [] sk_nil 2 212537506811 11326679040000 49 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 9989262820117 532589887360000 49 NB :=
  (chkN_sound [] sk_nil 2 9989262820117 532589887360000 49 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 12702507587917 675589210240000 55 NB :=
  (chkN_sound [] sk_nil 2 12702507587917 675589210240000 55 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 1759163899725421 93072265561600000 75 NB :=
  (chkN_sound [] sk_nil 2 1759163899725421 93072265561600000 75 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 357243894427 18877798400000 81 NB :=
  (chkN_sound [] sk_nil 2 357243894427 18877798400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 2229559145118907 117835217612800000 81 NB :=
  (chkN_sound [] sk_nil 2 2229559145118907 117835217612800000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near309 : Good 3 4522074613 235972480000 21 NB :=
  (good_split (chkN_sound [(2, 131140163777, 7079174400000, 31), (2, 140184313003, 7551119360000, 33), (2, 4345713703093, 234320672640000, 33), (2, 7601607424453, 406580583040000, 43), (2, 194449208359, 10382789120000, 45), (2, 8361315959437, 446695904640000, 45), (2, 359536586255791, 19208159872000000, 45), (2, 212537506811, 11326679040000, 49), (2, 9989262820117, 532589887360000, 49), (2, 12702507587917, 675589210240000, 55)] (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 sk_nil)))))))))) 3 4522074613 235972480000 21 55 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1759163899725421, 93072265561600000, 75), (2, 357243894427, 18877798400000, 81), (2, 2229559145118907, 117835217612800000, 81)] (sk_cons near306 (sk_cons near307 (sk_cons near308 sk_nil))) 3 4522074613 235972480000 55 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4522074613 235972480000 81 NB (by decide +kernel) rfl (by decide))))

private theorem near310 : Good 2 189795993582223 10145837354208000 49 NB :=
  (chkN_sound [] sk_nil 2 189795993582223 10145837354208000 49 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 5069245641173 269716544640000 61 NB :=
  (chkN_sound [] sk_nil 2 5069245641173 269716544640000 61 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 299085492829207 15917771409504000 61 NB :=
  (chkN_sound [] sk_nil 2 299085492829207 15917771409504000 61 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 5241084476467 278707096128000 63 NB :=
  (chkN_sound [] sk_nil 2 5241084476467 278707096128000 63 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 319706153064487 17005628139552000 63 NB :=
  (chkN_sound [] sk_nil 2 319706153064487 17005628139552000 63 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 433119784358527 22984344879072000 73 NB :=
  (chkN_sound [] sk_nil 2 433119784358527 22984344879072000 73 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 6272117488231 332650405056000 75 NB :=
  (chkN_sound [] sk_nil 2 6272117488231 332650405056000 75 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 457864576640863 24287974844832000 75 NB :=
  (chkN_sound [] sk_nil 2 457864576640863 24287974844832000 75 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 6787633994113 359622059520000 81 NB :=
  (chkN_sound [] sk_nil 2 6787633994113 359622059520000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near319 : Good 3 85919417647 4495275744000 21 NB :=
  (good_split (chkN_sound [(2, 189795993582223, 10145837354208000, 49), (2, 5069245641173, 269716544640000, 61), (2, 299085492829207, 15917771409504000, 61), (2, 5241084476467, 278707096128000, 63), (2, 319706153064487, 17005628139552000, 63), (2, 433119784358527, 22984344879072000, 73), (2, 6272117488231, 332650405056000, 75), (2, 457864576640863, 24287974844832000, 75), (2, 6787633994113, 359622059520000, 81)] (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 sk_nil))))))))) 3 85919417647 4495275744000 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 85919417647 4495275744000 81 NB (by decide +kernel) rfl (by decide)))

private theorem near320 : Good 2 99580605052873 5296166341120000 63 NB :=
  (chkN_sound [] sk_nil 2 99580605052873 5296166341120000 63 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 119170232276389 6321230794240000 75 NB :=
  (chkN_sound [] sk_nil 2 119170232276389 6321230794240000 75 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 128965045888147 6833763020800000 81 NB :=
  (chkN_sound [] sk_nil 2 128965045888147 6833763020800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 135494921629319 7175451171840000 85 NB :=
  (chkN_sound [] sk_nil 2 135494921629319 7175451171840000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near324 : Good 3 1632468935293 85422037760000 21 NB :=
  (good_split (chkN_sound [(2, 99580605052873, 5296166341120000, 63), (2, 119170232276389, 6321230794240000, 75), (2, 128965045888147, 6833763020800000, 81), (2, 135494921629319, 7175451171840000, 85)] (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 sk_nil)))) 3 1632468935293 85422037760000 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1632468935293 85422037760000 91 NB (by decide +kernel) rfl (by decide)))

private theorem near325 : Good 3 31016909770567 1623030516064000 21 NB :=
  (chkN_sound [] sk_nil 3 31016909770567 1623030516064000 21 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 169696799951 9061343232000 33 NB :=
  (chkN_sound [] sk_nil 2 169696799951 9061343232000 33 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 163078624752911 8717012189184000 33 NB :=
  (chkN_sound [] sk_nil 2 163078624752911 8717012189184000 33 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 202541341877 10760345088000 39 NB :=
  (chkN_sound [] sk_nil 2 202541341877 10760345088000 39 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 277279097029613 14741672770560000 39 NB :=
  (chkN_sound [] sk_nil 2 277279097029613 14741672770560000 39 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 9201945829601 487896699648000 43 NB :=
  (chkN_sound [] sk_nil 2 9201945829601 487896699648000 43 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 235385883803 12459346944000 45 NB :=
  (chkN_sound [] sk_nil 2 235385883803 12459346944000 45 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 10121593003529 536035085568000 45 NB :=
  (chkN_sound [] sk_nil 2 10121593003529 536035085568000 45 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 435228499151747 23049791846400000 45 NB :=
  (chkN_sound [] sk_nil 2 435228499151747 23049791846400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 257282245087 13592014848000 49 NB :=
  (chkN_sound [] sk_nil 2 257282245087 13592014848000 49 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 12092265519089 639107864832000 49 NB :=
  (chkN_sound [] sk_nil 2 12092265519089 639107864832000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near336 : Good 3 5474090321 283166976000 25 NB :=
  (good_split (chkN_sound [(2, 169696799951, 9061343232000, 33), (2, 163078624752911, 8717012189184000, 33), (2, 202541341877, 10760345088000, 39), (2, 277279097029613, 14741672770560000, 39), (2, 9201945829601, 487896699648000, 43), (2, 235385883803, 12459346944000, 45), (2, 10121593003529, 536035085568000, 45), (2, 435228499151747, 23049791846400000, 45), (2, 257282245087, 13592014848000, 49), (2, 12092265519089, 639107864832000, 49)] (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 sk_nil)))))))))) 3 5474090321 283166976000 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5474090321 283166976000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near337 : Good 2 3750808369316953 200854489192448000 33 NB :=
  (chkN_sound [] sk_nil 2 3750808369316953 200854489192448000 33 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 4658450863171 247936284736000 39 NB :=
  (chkN_sound [] sk_nil 2 4658450863171 247936284736000 39 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 6377419231681099 339672710088320000 39 NB :=
  (chkN_sound [] sk_nil 2 6377419231681099 339672710088320000 39 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 211644754080823 11241953121056000 43 NB :=
  (chkN_sound [] sk_nil 2 211644754080823 11241953121056000 43 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 5413875327469 287084119168000 45 NB :=
  (chkN_sound [] sk_nil 2 5413875327469 287084119168000 45 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 232796639081167 12351141763296000 45 NB :=
  (chkN_sound [] sk_nil 2 232796639081167 12351141763296000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near343 : Good 3 125904077383 6524639072000 25 NB :=
  (good_split (chkN_sound [(2, 3750808369316953, 200854489192448000, 33), (2, 4658450863171, 247936284736000, 39), (2, 6377419231681099, 339672710088320000, 39), (2, 211644754080823, 11241953121056000, 43), (2, 5413875327469, 287084119168000, 45), (2, 232796639081167, 12351141763296000, 45)] (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 sk_nil)))))) 3 125904077383 6524639072000 25 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 125904077383 6524639072000 47 NB (by decide +kernel) rfl (by decide)))

private theorem near344 : Good 3 2895793779809 150078497280000 25 NB :=
  (chkN_sound [] sk_nil 3 2895793779809 150078497280000 25 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 3 66603256935607 3451817236064000 25 NB :=
  (chkN_sound [] sk_nil 3 66603256935607 3451817236064000 25 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 3 6902113883 353958720000 31 NB :=
  (chkN_sound [] sk_nil 3 6902113883 353958720000 31 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 3 200161302607 10276601504000 31 NB :=
  (chkN_sound [] sk_nil 3 200161302607 10276601504000 31 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 3 7378121737 377555968000 33 NB :=
  (chkN_sound [] sk_nil 3 7378121737 377555968000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near349 : Good 4 238003927 11798624000 19 NB :=
  (good_split (chkN_sound [(3, 4522074613, 235972480000, 21), (3, 85919417647, 4495275744000, 21), (3, 1632468935293, 85422037760000, 21), (3, 31016909770567, 1623030516064000, 21), (3, 5474090321, 283166976000, 25), (3, 125904077383, 6524639072000, 25), (3, 2895793779809, 150078497280000, 25), (3, 66603256935607, 3451817236064000, 25), (3, 6902113883, 353958720000, 31), (3, 200161302607, 10276601504000, 31)] (sk_cons near309 (sk_cons near319 (sk_cons near324 (sk_cons near325 (sk_cons near336 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 sk_nil)))))))))) 4 238003927 11798624000 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 7378121737, 377555968000, 33)] (sk_cons near348 sk_nil) 4 238003927 11798624000 31 NB (by decide +kernel) rfl (by decide)))

private theorem near350 : Good 2 2383133321051 128393625600000 33 NB :=
  (chkN_sound [] sk_nil 2 2383133321051 128393625600000 33 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 3 76875268421 4012300800000 21 NB :=
  (chkN_sound [(2, 2383133321051, 128393625600000, 33)] (sk_cons near350 sk_nil) 3 76875268421 4012300800000 21 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 4 4046066759 200615040000 19 NB :=
  (chkN_sound [(3, 76875268421, 4012300800000, 21)] (sk_cons near351 sk_nil) 4 4046066759 200615040000 19 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 37899507331553 2046296467200000 31 NB :=
  (chkN_sound [] sk_nil 2 37899507331553 2046296467200000 31 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 40513266457867 2182716231680000 33 NB :=
  (chkN_sound [] sk_nil 2 40513266457867 2182716231680000 33 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 79719653352577 4229012698880000 63 NB :=
  (chkN_sound [] sk_nil 2 79719653352577 4229012698880000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near356 : Good 3 1306879563157 68209882240000 21 NB :=
  (good_split (chkN_sound [(2, 37899507331553, 2046296467200000, 31), (2, 40513266457867, 2182716231680000, 33), (2, 79719653352577, 4229012698880000, 63)] (sk_cons near353 (sk_cons near354 (sk_cons near355 sk_nil))) 3 1306879563157 68209882240000 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1306879563157 68209882240000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near357 : Good 2 3494664735016721 184739645058816000 49 NB :=
  (chkN_sound [] sk_nil 2 3494664735016721 184739645058816000 49 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 4443871996678121 234341871423744000 55 NB :=
  (chkN_sound [] sk_nil 2 4443871996678121 234341871423744000 55 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 93338714063371 4911111521280000 61 NB :=
  (chkN_sound [] sk_nil 2 93338714063371 4911111521280000 61 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 5506984129738889 289837431614208000 61 NB :=
  (chkN_sound [] sk_nil 2 5506984129738889 289837431614208000 61 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 5886667034403449 309645581416704000 63 NB :=
  (chkN_sound [] sk_nil 2 5886667034403449 309645581416704000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near362 : Good 3 1582012102769 81851858688000 25 NB :=
  (good_split (chkN_sound [(2, 3494664735016721, 184739645058816000, 49), (2, 4443871996678121, 234341871423744000, 55), (2, 93338714063371, 4911111521280000, 61), (2, 5506984129738889, 289837431614208000, 61), (2, 5886667034403449, 309645581416704000, 63)] (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 sk_nil))))) 3 1582012102769 81851858688000 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1582012102769 81851858688000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near363 : Good 3 36386278363687 1886003243936000 25 NB :=
  (chkN_sound [] sk_nil 3 36386278363687 1886003243936000 25 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 3 1994710912187 102314823360000 31 NB :=
  (chkN_sound [] sk_nil 3 1994710912187 102314823360000 31 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 3 2132277181993 109135811584000 33 NB :=
  (chkN_sound [] sk_nil 3 2132277181993 109135811584000 33 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 3 2544975991411 129598776256000 39 NB :=
  (chkN_sound [] sk_nil 3 2544975991411 129598776256000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near367 : Good 4 68783134903 3410494112000 19 NB :=
  (good_split (chkN_sound [(3, 1306879563157, 68209882240000, 21), (3, 1582012102769, 81851858688000, 25), (3, 36386278363687, 1886003243936000, 25), (3, 1994710912187, 102314823360000, 31), (3, 2132277181993, 109135811584000, 33), (3, 2544975991411, 129598776256000, 39)] (sk_cons near356 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 sk_nil)))))) 4 68783134903 3410494112000 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 68783134903 3410494112000 43 NB (by decide +kernel) rfl (by decide)))

private theorem near368 : Good 4 19878325986967 985633490144000 19 NB :=
  (chkN_sound [] sk_nil 4 19878325986967 985633490144000 19 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 4 1666027489 82590380280 19 NB :=
  (chkN_sound [] sk_nil 4 1666027489 82590380280 19 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 4 481481944321 23873462333640 19 NB :=
  (chkN_sound [] sk_nil 4 481481944321 23873462333640 19 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 4 139148281908769 6899435456854680 19 NB :=
  (chkN_sound [] sk_nil 4 139148281908769 6899435456854680 19 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 10961774866301 590486258419200 31 NB :=
  (chkN_sound [] sk_nil 2 10961774866301 590486258419200 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near373 : Good 3 13034215061 677940595200 21 NB :=
  (good_split (chkN_sound [(2, 10961774866301, 590486258419200, 31)] (sk_cons near372 sk_nil) 3 13034215061 677940595200 21 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13034215061 677940595200 57 NB (by decide +kernel) rfl (by decide)))

private theorem near374 : Good 3 4705351637021 245414495462400 21 NB :=
  (chkN_sound [] sk_nil 3 4705351637021 245414495462400 21 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 4 686011319 33897029760 19 NB :=
  (chkN_sound [(3, 13034215061, 677940595200, 21), (3, 4705351637021, 245414495462400, 21)] (sk_cons near373 (sk_cons near374 sk_nil)) 4 686011319 33897029760 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near376 : Good 2 6425868025073 346879604544000 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 6425868025073 346879604544000 31 1751 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6425868025073 346879604544000 1751 NB (by decide +kernel) rfl (by decide)))

private theorem near377 : Good 2 6869031337147 370004911513600 33 NB :=
  (chkN_sound [] sk_nil 2 6869031337147 370004911513600 33 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 9528011209591 508756753331200 45 NB :=
  (chkN_sound [] sk_nil 2 9528011209591 508756753331200 45 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 10414337833739 555007367270400 49 NB :=
  (chkN_sound [] sk_nil 2 10414337833739 555007367270400 49 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 489473878185733 26096908915193600 49 NB :=
  (chkN_sound [] sk_nil 2 489473878185733 26096908915193600 49 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 622422871807933 33103876926982400 55 NB :=
  (chkN_sound [] sk_nil 2 622422871807933 33103876926982400 55 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 13073317706183 693759209088000 61 NB :=
  (chkN_sound [] sk_nil 2 13073317706183 693759209088000 61 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 771325744664797 40943355989676800 61 NB :=
  (chkN_sound [] sk_nil 2 771325744664797 40943355989676800 61 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 13516481018257 716884516057600 63 NB :=
  (chkN_sound [] sk_nil 2 13516481018257 716884516057600 63 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 824505342113677 43741518132998400 63 NB :=
  (chkN_sound [] sk_nil 2 824505342113677 43741518132998400 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near386 : Good 3 221581656037 11562653484800 21 NB :=
  (good_split (chkN_sound [(2, 6425868025073, 346879604544000, 31), (2, 6869031337147, 370004911513600, 33), (2, 9528011209591, 508756753331200, 45), (2, 10414337833739, 555007367270400, 49), (2, 489473878185733, 26096908915193600, 49), (2, 622422871807933, 33103876926982400, 55), (2, 13073317706183, 693759209088000, 61), (2, 771325744664797, 40943355989676800, 61), (2, 13516481018257, 716884516057600, 63), (2, 824505342113677, 43741518132998400, 63)] (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 sk_nil)))))))))) 3 221581656037 11562653484800 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 221581656037 11562653484800 63 NB (by decide +kernel) rfl (by decide)))

private theorem near387 : Good 3 4210051464703 220268548885440 21 NB :=
  (chkN_sound [] sk_nil 3 4210051464703 220268548885440 21 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 13586675754451037 722342088502425600 39 NB :=
  (chkN_sound [] sk_nil 2 13586675754451037 722342088502425600 39 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 450895345650449 23906942345172480 43 NB :=
  (chkN_sound [] sk_nil 2 450895345650449 23906942345172480 43 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 11533908306347 610508103997440 45 NB :=
  (chkN_sound [] sk_nil 2 11533908306347 610508103997440 45 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 495958057172921 26265723656071680 45 NB :=
  (chkN_sound [] sk_nil 2 495958057172921 26265723656071680 45 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 12606830009263 666008840724480 49 NB :=
  (chkN_sound [] sk_nil 2 12606830009263 666008840724480 49 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 592521010435361 31316290698232320 49 NB :=
  (chkN_sound [] sk_nil 2 592521010435361 31316290698232320 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near394 : Good 3 268230425729 13875184181760 25 NB :=
  (good_split (chkN_sound [(2, 13586675754451037, 722342088502425600, 39), (2, 450895345650449, 23906942345172480, 43), (2, 11533908306347, 610508103997440, 45), (2, 495958057172921, 26265723656071680, 45), (2, 12606830009263, 666008840724480, 49), (2, 592521010435361, 31316290698232320, 49)] (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 sk_nil)))))) 3 268230425729 13875184181760 25 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 268230425729 13875184181760 51 NB (by decide +kernel) rfl (by decide)))

private theorem near395 : Good 3 6169299791767 319707368854720 25 NB :=
  (chkN_sound [] sk_nil 3 6169299791767 319707368854720 25 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 3 338203580267 17343980227200 31 NB :=
  (chkN_sound [] sk_nil 3 338203580267 17343980227200 31 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 3 361527965113 18500245575680 33 NB :=
  (chkN_sound [] sk_nil 3 361527965113 18500245575680 33 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 3 11207366918503 574085745520320 33 NB :=
  (chkN_sound [] sk_nil 3 11207366918503 574085745520320 33 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 431501119651 21969041621120 39 NB :=
  (chkN_sound [] sk_nil 3 431501119651 21969041621120 39 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 3 19604145463063 996122597715520 43 NB :=
  (chkN_sound [] sk_nil 3 19604145463063 996122597715520 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 4 11662192423 578132674240 19 NB :=
  (good_split (chkN_sound [(3, 221581656037, 11562653484800, 21), (3, 4210051464703, 220268548885440, 21), (3, 268230425729, 13875184181760, 25), (3, 6169299791767, 319707368854720, 25), (3, 338203580267, 17343980227200, 31), (3, 361527965113, 18500245575680, 33), (3, 11207366918503, 574085745520320, 33), (3, 431501119651, 21969041621120, 39), (3, 19604145463063, 996122597715520, 43)] (sk_cons near386 (sk_cons near387 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 sk_nil))))))))) 4 11662192423 578132674240 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 11662192423 578132674240 45 NB (by decide +kernel) rfl (by decide)))

private theorem near402 : Good 3 3766888152629 196602772608000 21 NB :=
  (chkN_sound [] sk_nil 3 3766888152629 196602772608000 21 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 4 198257271191 9830138630400 19 NB :=
  (chkN_sound [(3, 3766888152629, 196602772608000, 21)] (sk_cons near402 sk_nil) 4 198257271191 9830138630400 19 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 3 97740834697163 5013427196553600 31 NB :=
  (chkN_sound [] sk_nil 3 97740834697163 5013427196553600 31 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 3 104481581917657 5347655676323840 33 NB :=
  (chkN_sound [] sk_nil 3 104481581917657 5347655676323840 33 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 4 3370373610247 167114239885120 19 NB :=
  (chkN_sound [(3, 97740834697163, 5013427196553600, 31), (3, 104481581917657, 5347655676323840, 33)] (sk_cons near404 (sk_cons near405 sk_nil)) 4 3370373610247 167114239885120 19 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 76732424064107 4133403821476800 31 NB :=
  (chkN_sound [] sk_nil 2 76732424064107 4133403821476800 31 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 3 91239505427 4745584180800 21 NB :=
  (chkN_sound [(2, 76732424064107, 4133403821476800, 31)] (sk_cons near407 sk_nil) 3 91239505427 4745584180800 21 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 4 4802079233 237279209040 19 NB :=
  (chkN_sound [(3, 91239505427, 4745584180800, 21)] (sk_cons near408 sk_nil) 4 4802079233 237279209040 19 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 44981076175511 2428157239176000 31 NB :=
  (chkN_sound [] sk_nil 2 44981076175511 2428157239176000 31 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 48083219360029 2590034388454400 33 NB :=
  (chkN_sound [] sk_nil 2 48083219360029 2590034388454400 33 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 5771537394795739 306190627860093600 63 NB :=
  (chkN_sound [] sk_nil 2 5771537394795739 306190627860093600 63 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 110126083050389 5827577374022400 73 NB :=
  (chkN_sound [] sk_nil 2 110126083050389 5827577374022400 73 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 113228226234907 5989454523300800 75 NB :=
  (chkN_sound [] sk_nil 2 113228226234907 5989454523300800 75 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 122534655788461 6475085971136000 81 NB :=
  (chkN_sound [] sk_nil 2 122534655788461 6475085971136000 81 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 3 1551071592259 80938574639200 21 NB :=
  (chkN_sound [(2, 44981076175511, 2428157239176000, 31), (2, 48083219360029, 2590034388454400, 33), (2, 5771537394795739, 306190627860093600, 63), (2, 110126083050389, 5827577374022400, 73), (2, 113228226234907, 5989454523300800, 75), (2, 122534655788461, 6475085971136000, 81)] (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 sk_nil)))))) 3 1551071592259 80938574639200 21 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 5274214861109327 278072567030435520 55 NB :=
  (chkN_sound [] sk_nil 2 5274214861109327 278072567030435520 55 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 6535970783738543 343924191356888640 61 NB :=
  (chkN_sound [] sk_nil 2 6535970783738543 343924191356888640 61 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 114534391786283 6021829953156480 63 NB :=
  (chkN_sound [] sk_nil 2 114534391786283 6021829953156480 63 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 6986597898963263 367428753432112320 63 NB :=
  (chkN_sound [] sk_nil 2 6986597898963263 367428753432112320 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 3 1877612980103 97126289567040 25 NB :=
  (good_split (chkN_sound [(2, 5274214861109327, 278072567030435520, 55), (2, 6535970783738543, 343924191356888640, 61), (2, 114534391786283, 6021829953156480, 63), (2, 6986597898963263, 367428753432112320, 63)] (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 sk_nil)))) 3 1877612980103 97126289567040 25 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1877612980103 97126289567040 67 NB (by decide +kernel) rfl (by decide)))

private theorem near422 : Good 3 43185098542369 2237951588773880 25 NB :=
  (chkN_sound [] sk_nil 3 43185098542369 2237951588773880 25 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 3 68655326794201 3524874925537160 31 NB :=
  (chkN_sound [] sk_nil 3 68655326794201 3524874925537160 31 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 3 2530695755791 129501719422720 33 NB :=
  (chkN_sound [] sk_nil 3 2530695755791 129501719422720 33 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 3 78451568429521 4018600230836280 33 NB :=
  (chkN_sound [] sk_nil 3 78451568429521 4018600230836280 33 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 3 3020507837557 153783291814480 39 NB :=
  (chkN_sound [] sk_nil 3 3020507837557 153783291814480 39 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 3 3347049225401 169971006742320 43 NB :=
  (chkN_sound [] sk_nil 3 3347049225401 169971006742320 43 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 3 137229018241441 6972858205167080 43 NB :=
  (chkN_sound [] sk_nil 3 137229018241441 6972858205167080 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 4 81635346961 4046928731960 19 NB :=
  (good_split (chkN_sound [(3, 1551071592259, 80938574639200, 21), (3, 1877612980103, 97126289567040, 25), (3, 43185098542369, 2237951588773880, 25), (3, 68655326794201, 3524874925537160, 31), (3, 2530695755791, 129501719422720, 33), (3, 78451568429521, 4018600230836280, 33), (3, 3020507837557, 153783291814480, 39), (3, 3347049225401, 169971006742320, 43), (3, 137229018241441, 6972858205167080, 43)] (sk_cons near416 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 sk_nil))))))))) 4 81635346961 4046928731960 19 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 81635346961 4046928731960 47 NB (by decide +kernel) rfl (by decide)))

private theorem near430 : Good 4 1387800898337 68810970621600 19 NB :=
  (chkN_sound [] sk_nil 4 1387800898337 68810970621600 19 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 4 23592615271729 1169799682745480 19 NB :=
  (chkN_sound [] sk_nil 4 23592615271729 1169799682745480 19 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 4 571447428727 28328501136000 19 NB :=
  (chkN_sound [] sk_nil 4 571447428727 28328501136000 19 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 4 165148306902103 8188597782768000 19 NB :=
  (chkN_sound [] sk_nil 4 165148306902103 8188597782768000 19 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 4 235301882417 11626681248720 19 NB :=
  (chkN_sound [] sk_nil 4 235301882417 11626681248720 19 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 3 124004092033759 6345584254856960 33 NB :=
  (chkN_sound [] sk_nil 3 124004092033759 6345584254856960 33 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 3 148004884040293 7535381302642640 39 NB :=
  (chkN_sound [] sk_nil 3 148004884040293 7535381302642640 39 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 4 4000132001089 198299507964280 19 NB :=
  (chkN_sound [(3, 124004092033759, 6345584254856960, 33), (3, 148004884040293, 7535381302642640, 39)] (sk_cons near435 (sk_cons near436 sk_nil)) 4 4000132001089 198299507964280 19 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 4 68002244018513 3371737562128800 19 NB :=
  (chkN_sound [] sk_nil 4 68002244018513 3371737562128800 19 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 4 1647113176919 81386768741760 19 NB :=
  (chkN_sound [] sk_nil 4 1647113176919 81386768741760 19 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 4 28000924007623 1388096555762240 19 NB :=
  (chkN_sound [] sk_nil 4 28000924007623 1388096555762240 19 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 4 196006468053361 9716675890347960 19 NB :=
  (chkN_sound [] sk_nil 4 196006468053361 9716675890347960 19 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 145279756723493 7632995732832000 43 NB :=
  (chkN_sound [] sk_nil 2 145279756723493 7632995732832000 43 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 2210742359 115954713600 45 NB :=
  (chkN_sound [] sk_nil 2 2210742359 115954713600 45 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 4087662621791 214516220160000 45 NB :=
  (chkN_sound [] sk_nil 2 4087662621791 214516220160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 175769492737013 9224200102214400 45 NB :=
  (chkN_sound [] sk_nil 2 175769492737013 9224200102214400 45 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 7558088187691559 396640607030553600 45 NB :=
  (chkN_sound [] sk_nil 2 7558088187691559 396640607030553600 45 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 2416392811 126496051200 49 NB :=
  (chkN_sound [] sk_nil 2 2416392811 126496051200 49 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 113570462117 5947949740800 49 NB :=
  (chkN_sound [] sk_nil 2 113570462117 5947949740800 49 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 5337811719499 279556273152000 49 NB :=
  (chkN_sound [] sk_nil 2 5337811719499 279556273152000 49 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 250877150816453 13139147473478400 49 NB :=
  (chkN_sound [] sk_nil 2 250877150816453 13139147473478400 49 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 405670246036853 21193941653702400 55 NB :=
  (chkN_sound [] sk_nil 2 405670246036853 21193941653702400 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near452 : Good 3 51412613 2635334400 25 NB :=
  (good_split (chkN_sound [(2, 145279756723493, 7632995732832000, 43), (2, 2210742359, 115954713600, 45), (2, 4087662621791, 214516220160000, 45), (2, 175769492737013, 9224200102214400, 45), (2, 7558088187691559, 396640607030553600, 45), (2, 2416392811, 126496051200, 49), (2, 113570462117, 5947949740800, 49), (2, 5337811719499, 279556273152000, 49), (2, 250877150816453, 13139147473478400, 49), (2, 405670246036853, 21193941653702400, 55)] (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 sk_nil)))))))))) 3 51412613 2635334400 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51412613 2635334400 55 NB (by decide +kernel) rfl (by decide)))

private theorem near453 : Good 2 2186424193051 114947686442400 45 NB :=
  (chkN_sound [] sk_nil 2 2186424193051 114947686442400 45 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 94016240301193 4942811239520000 45 NB :=
  (chkN_sound [] sk_nil 2 94016240301193 4942811239520000 45 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 55577034653 2914679846400 49 NB :=
  (chkN_sound [] sk_nil 2 55577034653 2914679846400 49 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 2612120628691 137050675277600 49 NB :=
  (chkN_sound [] sk_nil 2 2612120628691 137050675277600 49 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 122769669548477 6441442460544000 49 NB :=
  (chkN_sound [] sk_nil 2 122769669548477 6441442460544000 49 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 5770174468778419 302747856368064800 49 NB :=
  (chkN_sound [] sk_nil 2 5770174468778419 302747856368064800 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near459 : Good 3 1182490099 60722496800 25 NB :=
  (good_split (chkN_sound [(2, 2186424193051, 114947686442400, 45), (2, 94016240301193, 4942811239520000, 45), (2, 55577034653, 2914679846400, 49), (2, 2612120628691, 137050675277600, 49), (2, 122769669548477, 6441442460544000, 49), (2, 5770174468778419, 302747856368064800, 49)] (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 sk_nil)))))) 3 1182490099 60722496800 25 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1182490099 60722496800 51 NB (by decide +kernel) rfl (by decide)))

private theorem near460 : Good 3 27197272277 1396727232000 25 NB :=
  (chkN_sound [] sk_nil 3 27197272277 1396727232000 25 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 3 625537262371 32124836141600 25 NB :=
  (chkN_sound [] sk_nil 3 625537262371 32124836141600 25 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 4 2235331 109805600 21 NB :=
  (chkN_sound [(3, 51412613, 2635334400, 25), (3, 1182490099, 60722496800, 25), (3, 27197272277, 1396727232000, 25), (3, 625537262371, 32124836141600, 25)] (sk_cons near452 (sk_cons near459 (sk_cons near460 (sk_cons near461 sk_nil)))) 4 2235331 109805600 21 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 3 976839647 50203120320 25 NB :=
  (chkN_sound [] sk_nil 3 976839647 50203120320 25 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 3 11885207985049 611978128497480 25 NB :=
  (chkN_sound [] sk_nil 3 11885207985049 611978128497480 25 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 3 1316609959 66937493760 33 NB :=
  (chkN_sound [] sk_nil 3 1316609959 66937493760 33 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 3 79598033463529 4029262692746280 39 NB :=
  (chkN_sound [] sk_nil 3 79598033463529 4029262692746280 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near467 : Good 4 42471289 2091796680 21 NB :=
  (good_split (chkN_sound [(3, 976839647, 50203120320, 25), (3, 11885207985049, 611978128497480, 25), (3, 1316609959, 66937493760, 33), (3, 79598033463529, 4029262692746280, 39)] (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 sk_nil)))) 4 42471289 2091796680 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 42471289 2091796680 43 NB (by decide +kernel) rfl (by decide)))

private theorem near468 : Good 3 18559953293 953991052800 25 NB :=
  (chkN_sound [] sk_nil 3 18559953293 953991052800 25 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 3 426878925739 21981543841600 25 NB :=
  (chkN_sound [] sk_nil 3 426878925739 21981543841600 25 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 4 806954491 39749627200 21 NB :=
  (chkN_sound [(3, 18559953293, 953991052800, 25), (3, 426878925739, 21981543841600, 25)] (sk_cons near468 (sk_cons near469 sk_nil)) 4 806954491 39749627200 21 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 3 352639112567 18125961769920 25 NB :=
  (chkN_sound [] sk_nil 3 352639112567 18125961769920 25 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 4 15332135329 755248407080 21 NB :=
  (chkN_sound [(3, 352639112567, 18125961769920, 25)] (sk_cons near471 sk_nil) 4 15332135329 755248407080 21 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 4 5534900853769 272644784761480 21 NB :=
  (chkN_sound [] sk_nil 4 5534900853769 272644784761480 21 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 4 105163116221611 5180250915958400 21 NB :=
  (chkN_sound [] sk_nil 4 105163116221611 5180250915958400 21 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 10721432077181 567883530240000 33 NB :=
  (chkN_sound [] sk_nil 2 10721432077181 567883530240000 33 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 332364394392611 17604407884800000 33 NB :=
  (chkN_sound [] sk_nil 2 332364394392611 17604407884800000 33 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 674488599348851 35533692226560000 39 NB :=
  (chkN_sound [] sk_nil 2 674488599348851 35533692226560000 39 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 604972217171 31784801280000 43 NB :=
  (chkN_sound [] sk_nil 2 604972217171 31784801280000 43 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 1016958297064451 53431025740800000 43 NB :=
  (chkN_sound [] sk_nil 2 1016958297064451 53431025740800000 43 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 15475196513 811683840000 45 NB :=
  (chkN_sound [] sk_nil 2 15475196513 811683840000 45 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 665433450059 34920852480000 45 NB :=
  (chkN_sound [] sk_nil 2 665433450059 34920852480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 28613638352537 1501615104000000 45 NB :=
  (chkN_sound [] sk_nil 2 28613638352537 1501615104000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 16914749677 885473280000 49 NB :=
  (chkN_sound [] sk_nil 2 16914749677 885473280000 49 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 794993234819 41635691520000 49 NB :=
  (chkN_sound [] sk_nil 2 794993234819 41635691520000 49 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 37364682036493 1956895948800000 49 NB :=
  (chkN_sound [] sk_nil 2 37364682036493 1956895948800000 49 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 1756140055715171 91974128040960000 49 NB :=
  (chkN_sound [] sk_nil 2 1756140055715171 91974128040960000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near487 : Good 3 359888291 18447360000 25 NB :=
  (good_split (chkN_sound [(2, 10721432077181, 567883530240000, 33), (2, 332364394392611, 17604407884800000, 33), (2, 674488599348851, 35533692226560000, 39), (2, 604972217171, 31784801280000, 43), (2, 1016958297064451, 53431025740800000, 43), (2, 15475196513, 811683840000, 45), (2, 665433450059, 34920852480000, 45), (2, 28613638352537, 1501615104000000, 45), (2, 16914749677, 885473280000, 49), (2, 794993234819, 41635691520000, 49), (2, 37364682036493, 1956895948800000, 49), (2, 1756140055715171, 91974128040960000, 49)] (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 sk_nil)))))))))))) 3 359888291 18447360000 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359888291 18447360000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near488 : Good 2 355929519799 18702548480000 45 NB :=
  (chkN_sound [] sk_nil 2 355929519799 18702548480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 15304969351357 804634642560000 45 NB :=
  (chkN_sound [] sk_nil 2 15304969351357 804634642560000 45 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 658113682108351 34599714688000000 45 NB :=
  (chkN_sound [] sk_nil 2 658113682108351 34599714688000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 389039242571 20402780160000 49 NB :=
  (chkN_sound [] sk_nil 2 389039242571 20402780160000 49 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 18284844400837 959355725440000 49 NB :=
  (chkN_sound [] sk_nil 2 18284844400837 959355725440000 49 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 859387686839339 45090144153600000 49 NB :=
  (chkN_sound [] sk_nil 2 859387686839339 45090144153600000 49 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 3 8277430693 425057920000 25 NB :=
  (chkN_sound [(2, 355929519799, 18702548480000, 45), (2, 15304969351357, 804634642560000, 45), (2, 658113682108351, 34599714688000000, 45), (2, 389039242571, 20402780160000, 49), (2, 18284844400837, 959355725440000, 49), (2, 859387686839339, 45090144153600000, 49)] (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 sk_nil)))))) 3 8277430693 425057920000 25 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 3 190380905939 9777100800000 25 NB :=
  (chkN_sound [] sk_nil 3 190380905939 9777100800000 25 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 3 4378760836597 224874087040000 25 NB :=
  (chkN_sound [] sk_nil 3 4378760836597 224874087040000 25 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 3 453772193 23059200000 31 NB :=
  (chkN_sound [] sk_nil 3 453772193 23059200000 31 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 3 13159393597 669485440000 31 NB :=
  (chkN_sound [] sk_nil 3 13159393597 669485440000 31 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 3 21421176973 1081476480000 39 NB :=
  (chkN_sound [] sk_nil 3 21421176973 1081476480000 39 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 3 29325591276037 1480570509440000 39 NB :=
  (chkN_sound [] sk_nil 3 29325591276037 1480570509440000 39 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 3 641539997 32282880000 43 NB :=
  (chkN_sound [] sk_nil 3 641539997 32282880000 43 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 3 26303139877 1324366720000 43 NB :=
  (chkN_sound [] sk_nil 3 26303139877 1324366720000 43 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 3 1078428734957 54299804160000 43 NB :=
  (chkN_sound [] sk_nil 3 1078428734957 54299804160000 43 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 3 44215578133237 2226292739200000 43 NB :=
  (chkN_sound [] sk_nil 3 44215578133237 2226292739200000 43 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 4 15647317 768640000 21 NB :=
  (chkN_sound [(3, 359888291, 18447360000, 25), (3, 8277430693, 425057920000, 25), (3, 190380905939, 9777100800000, 25), (3, 4378760836597, 224874087040000, 25), (3, 453772193, 23059200000, 31), (3, 13159393597, 669485440000, 31), (3, 21421176973, 1081476480000, 39), (3, 29325591276037, 1480570509440000, 39), (3, 641539997, 32282880000, 43), (3, 26303139877, 1324366720000, 43), (3, 1078428734957, 54299804160000, 43), (3, 44215578133237, 2226292739200000, 43)] (sk_cons near487 (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 (sk_cons near503 (sk_cons near504 sk_nil)))))))))))) 4 15647317 768640000 21 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 3 6837877529 351422208000 25 NB :=
  (chkN_sound [] sk_nil 3 6837877529 351422208000 25 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 3 83196455895343 4283851358112000 25 NB :=
  (chkN_sound [] sk_nil 3 83196455895343 4283851358112000 25 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 3 8621671667 439277760000 31 NB :=
  (chkN_sound [] sk_nil 3 8621671667 439277760000 31 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 3 250028478343 12753697632000 31 NB :=
  (chkN_sound [] sk_nil 3 250028478343 12753697632000 31 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 3 9216269713 468562944000 33 NB :=
  (chkN_sound [] sk_nil 3 9216269713 468562944000 33 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 3 285704361103 14540093856000 33 NB :=
  (chkN_sound [] sk_nil 3 285704361103 14540093856000 33 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 3 8856835194193 450757552128000 33 NB :=
  (chkN_sound [] sk_nil 3 8856835194193 450757552128000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near513 : Good 4 297299023 14642592000 21 NB :=
  (good_split (chkN_sound [(3, 6837877529, 351422208000, 25), (3, 83196455895343, 4283851358112000, 25), (3, 8621671667, 439277760000, 31), (3, 250028478343, 12753697632000, 31), (3, 9216269713, 468562944000, 33), (3, 285704361103, 14540093856000, 33), (3, 8856835194193, 450757552128000, 33)] (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 (sk_cons near512 sk_nil))))))) 4 297299023 14642592000 21 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 297299023 14642592000 41 NB (by decide +kernel) rfl (by decide)))

private theorem near514 : Good 2 7665260710009 400676659200000 61 NB :=
  (chkN_sound [] sk_nil 2 7665260710009 400676659200000 61 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 452250381890531 23646600837120000 61 NB :=
  (chkN_sound [] sk_nil 2 452250381890531 23646600837120000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 3 129919673051 6677944320000 25 NB :=
  (good_split (chkN_sound [(2, 7665260710009, 400676659200000, 61), (2, 452250381890531, 23646600837120000, 61)] (sk_cons near514 (sk_cons near515 sk_nil)) 3 129919673051 6677944320000 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 129919673051 6677944320000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near517 : Good 3 2988152480173 153870967040000 25 NB :=
  (chkN_sound [] sk_nil 3 2988152480173 153870967040000 25 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 3 4750541088517 242353729280000 31 NB :=
  (chkN_sound [] sk_nil 3 4750541088517 242353729280000 31 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 3 175109124547 8903925760000 33 NB :=
  (chkN_sound [] sk_nil 3 175109124547 8903925760000 33 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 3 7733044887253 391494485760000 39 NB :=
  (chkN_sound [] sk_nil 3 7733044887253 391494485760000 39 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 4 5648681437 278247680000 21 NB :=
  (chkN_sound [(3, 129919673051, 6677944320000, 25), (3, 2988152480173, 153870967040000, 25), (3, 4750541088517, 242353729280000, 31), (3, 175109124547, 8903925760000, 33), (3, 7733044887253, 391494485760000, 39)] (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 sk_nil))))) 4 5648681437 278247680000 21 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 3 2468473787969 126881864448000 25 NB :=
  (chkN_sound [] sk_nil 3 2468473787969 126881864448000 25 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 4 107324947303 5286744352000 21 NB :=
  (chkN_sound [(3, 2468473787969, 126881864448000, 25)] (sk_cons near522 sk_nil) 4 107324947303 5286744352000 21 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 4 38744305976383 1908515479712000 21 NB :=
  (chkN_sound [] sk_nil 4 38744305976383 1908515479712000 21 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 32606239052891 1711122062284800 45 NB :=
  (chkN_sound [] sk_nil 2 32606239052891 1711122062284800 45 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 1402068279274313 73579152599040000 45 NB :=
  (chkN_sound [] sk_nil 2 1402068279274313 73579152599040000 45 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 38954668506131 2040149231155200 49 NB :=
  (chkN_sound [] sk_nil 2 38954668506131 2040149231155200 49 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 1830869419788157 95887917785088000 49 NB :=
  (chkN_sound [] sk_nil 2 1830869419788157 95887917785088000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near529 : Good 3 17634526259 903920793600 25 NB :=
  (good_split (chkN_sound [(2, 32606239052891, 1711122062284800, 45), (2, 1402068279274313, 73579152599040000, 45), (2, 38954668506131, 2040149231155200, 49), (2, 1830869419788157, 95887917785088000, 49)] (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 sk_nil)))) 3 17634526259 903920793600 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17634526259 903920793600 49 NB (by decide +kernel) rfl (by decide)))

private theorem near530 : Good 3 405594103957 20827841619200 25 NB :=
  (chkN_sound [] sk_nil 3 405594103957 20827841619200 25 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 3 644810286253 32804792134400 31 NB :=
  (chkN_sound [] sk_nil 3 644810286253 32804792134400 31 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 3 542285450738773 27589960086022400 31 NB :=
  (chkN_sound [] sk_nil 3 542285450738773 27589960086022400 31 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 3 23768274523 1205227724800 33 NB :=
  (chkN_sound [] sk_nil 3 23768274523 1205227724800 33 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 3 736816510213 37399722835200 33 NB :=
  (chkN_sound [] sk_nil 3 736816510213 37399722835200 33 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 3 22841311816603 1159429071257600 33 NB :=
  (chkN_sound [] sk_nil 3 22841311816603 1159429071257600 33 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 3 708080666314693 35942338872352000 33 NB :=
  (chkN_sound [] sk_nil 3 708080666314693 35942338872352000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near537 : Good 4 766718533 37663366400 21 NB :=
  (good_split (chkN_sound [(3, 17634526259, 903920793600, 25), (3, 405594103957, 20827841619200, 25), (3, 644810286253, 32804792134400, 31), (3, 542285450738773, 27589960086022400, 31), (3, 23768274523, 1205227724800, 33), (3, 736816510213, 37399722835200, 33), (3, 22841311816603, 1159429071257600, 33), (3, 708080666314693, 35942338872352000, 33)] (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 sk_nil)))))))) 4 766718533 37663366400 21 37 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 766718533 37663366400 37 NB (by decide +kernel) rfl (by decide)))

private theorem near538 : Good 3 355290467725403 18123724901779200 31 NB :=
  (chkN_sound [] sk_nil 3 355290467725403 18123724901779200 31 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 3 451597215937 22959588157440 33 NB :=
  (chkN_sound [] sk_nil 3 451597215937 22959588157440 33 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 3 433984924515457 22087123807457280 33 NB :=
  (chkN_sound [] sk_nil 3 433984924515457 22087123807457280 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near541 : Good 4 14567652127 717487129920 21 NB :=
  (good_split (chkN_sound [(3, 355290467725403, 18123724901779200, 31), (3, 451597215937, 22959588157440, 33), (3, 433984924515457, 22087123807457280, 33)] (sk_cons near538 (sk_cons near539 (sk_cons near540 sk_nil))) 4 14567652127 717487129920 21 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 14567652127 717487129920 41 NB (by decide +kernel) rfl (by decide)))

private theorem near542 : Good 3 8580347102803 436292436377600 33 NB :=
  (chkN_sound [] sk_nil 3 8580347102803 436292436377600 33 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 3 378919199475397 19183233061977600 39 NB :=
  (chkN_sound [] sk_nil 3 378919199475397 19183233061977600 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near544 : Good 4 276785390413 13634138636800 21 NB :=
  (good_split (chkN_sound [(3, 8580347102803, 436292436377600, 33), (3, 378919199475397, 19183233061977600, 39)] (sk_cons near542 (sk_cons near543 sk_nil)) 4 276785390413 13634138636800 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 276785390413 13634138636800 43 NB (by decide +kernel) rfl (by decide)))

private theorem near545 : Good 4 5258922417847 259050517267520 21 NB :=
  (chkN_sound [] sk_nil 4 5258922417847 259050517267520 21 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 3 123441683813 6327445574400 25 NB :=
  (chkN_sound [] sk_nil 3 123441683813 6327445574400 25 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 3 2839158727699 145794891776800 25 NB :=
  (chkN_sound [] sk_nil 3 2839158727699 145794891776800 25 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 3 166377921661 8436594099200 33 NB :=
  (chkN_sound [] sk_nil 3 166377921661 8436594099200 33 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 3 5157715571491 261798060640800 33 NB :=
  (chkN_sound [] sk_nil 3 5157715571491 261798060640800 33 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 3 159889182716221 8116003523430400 33 NB :=
  (chkN_sound [] sk_nil 3 159889182716221 8116003523430400 33 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 3 7347463701739 370946496799200 39 NB :=
  (chkN_sound [] sk_nil 3 7347463701739 370946496799200 39 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 4 5367029731 263643565600 21 NB :=
  (chkN_sound [(3, 123441683813, 6327445574400, 25), (3, 2839158727699, 145794891776800, 25), (3, 166377921661, 8436594099200, 33), (3, 5157715571491, 261798060640800, 33), (3, 159889182716221, 8116003523430400, 33), (3, 7347463701739, 370946496799200, 39)] (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 sk_nil)))))) 4 5367029731 263643565600 21 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 4 101973564889 5022409924680 21 NB :=
  (chkN_sound [] sk_nil 4 101973564889 5022409924680 21 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 4 1937497732891 95438970747200 21 NB :=
  (chkN_sound [] sk_nil 4 1937497732891 95438970747200 21 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 4 36812456924929 1813353626375080 21 NB :=
  (chkN_sound [] sk_nil 4 36812456924929 1813353626375080 21 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 3 252728063003059 12828104977754400 33 NB :=
  (chkN_sound [] sk_nil 3 252728063003059 12828104977754400 33 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 3 360025721385211 18176378352165600 39 NB :=
  (chkN_sound [] sk_nil 3 360025721385211 18176378352165600 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near558 : Good 4 262984456819 12918534720800 21 NB :=
  (good_split (chkN_sound [(3, 252728063003059, 12828104977754400, 33), (3, 360025721385211, 18176378352165600, 39)] (sk_cons near556 (sk_cons near557 sk_nil)) 4 262984456819 12918534720800 21 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 262984456819 12918534720800 41 NB (by decide +kernel) rfl (by decide)))

private theorem near559 : Good 4 4996704679561 246098086431240 21 NB :=
  (chkN_sound [] sk_nil 4 4996704679561 246098086431240 21 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 4 94937388911659 4676509568929600 21 NB :=
  (chkN_sound [] sk_nil 4 94937388911659 4676509568929600 21 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 4 1840891197733 90429743046400 21 NB :=
  (chkN_sound [] sk_nil 4 1840891197733 90429743046400 21 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 4 34976932756927 1722686605033920 21 NB :=
  (chkN_sound [] sk_nil 4 34976932756927 1722686605033920 21 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 4 90203668688917 4431057409280000 21 NB :=
  (chkN_sound [] sk_nil 4 90203668688917 4431057409280000 21 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 4 1127 54720 25 NB :=
  (chkN_sound [] sk_nil 4 1127 54720 25 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 4 25921 1260840 25 NB :=
  (chkN_sound [] sk_nil 4 25921 1260840 25 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 4 596183 29001600 25 NB :=
  (chkN_sound [] sk_nil 4 596183 29001600 25 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 4 13712209 667039080 25 NB :=
  (chkN_sound [] sk_nil 4 13712209 667039080 25 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 4 7253758561 352863728040 25 NB :=
  (chkN_sound [] sk_nil 4 7253758561 352863728040 25 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 4 166836446903 8115865747200 25 NB :=
  (chkN_sound [] sk_nil 4 166836446903 8115865747200 25 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 4 3837238278769 186664912187880 25 NB :=
  (chkN_sound [] sk_nil 4 3837238278769 186664912187880 25 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 4 88256480411687 4293292980323520 25 NB :=
  (chkN_sound [] sk_nil 4 88256480411687 4293292980323520 25 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 4 386561 18823680 25 NB :=
  (chkN_sound [] sk_nil 4 386561 18823680 25 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 4 8890903 433728960 25 NB :=
  (chkN_sound [] sk_nil 4 8890903 433728960 25 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 4 204490769 9976550400 25 NB :=
  (chkN_sound [] sk_nil 4 204490769 9976550400 25 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 4 4703287687 229461443520 25 NB :=
  (chkN_sound [] sk_nil 4 4703287687 229461443520 25 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 4 2488039186423 121385122445760 25 NB :=
  (chkN_sound [] sk_nil 4 2488039186423 121385122445760 25 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 4 57224901287729 2791857817036800 25 NB :=
  (chkN_sound [] sk_nil 4 57224901287729 2791857817036800 25 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 4 2705927 131766720 25 NB :=
  (chkN_sound [] sk_nil 4 2705927 131766720 25 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 4 62236321 3036124840 25 NB :=
  (chkN_sound [] sk_nil 4 62236321 3036124840 25 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 4 1431435383 69836361600 25 NB :=
  (chkN_sound [] sk_nil 4 1431435383 69836361600 25 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 4 32923013809 1606241807080 25 NB :=
  (chkN_sound [] sk_nil 4 32923013809 1606241807080 25 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 4 17416274304961 849702047712040 25 NB :=
  (chkN_sound [] sk_nil 4 17416274304961 849702047712040 25 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 4 18941489 922368000 25 NB :=
  (chkN_sound [] sk_nil 4 18941489 922368000 25 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 4 435654247 21252896000 25 NB :=
  (chkN_sound [] sk_nil 4 435654247 21252896000 25 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 4 10020047681 488855040000 25 NB :=
  (chkN_sound [] sk_nil 4 10020047681 488855040000 25 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 4 230461096663 11243704352000 25 NB :=
  (chkN_sound [] sk_nil 4 230461096663 11243704352000 25 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 4 1613227676641 78705942166440 25 NB :=
  (chkN_sound [] sk_nil 4 1613227676641 78705942166440 25 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 4 928132961 45196039680 25 NB :=
  (chkN_sound [] sk_nil 4 928132961 45196039680 25 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 4 21347058103 1041392080960 25 NB :=
  (chkN_sound [] sk_nil 4 21347058103 1041392080960 25 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 4 490982336369 23953901030400 25 NB :=
  (chkN_sound [] sk_nil 4 490982336369 23953901030400 25 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 4 11292593736487 550941606867520 25 NB :=
  (chkN_sound [] sk_nil 4 11292593736487 550941606867520 25 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 4 6496930727 316372278720 25 NB :=
  (chkN_sound [] sk_nil 4 6496930727 316372278720 25 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 4 149429406721 7289744588840 25 NB :=
  (chkN_sound [] sk_nil 4 149429406721 7289744588840 25 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 4 3436876354583 167677307721600 25 NB :=
  (chkN_sound [] sk_nil 4 3436876354583 167677307721600 25 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 4 79048156155409 3856591259775080 25 NB :=
  (chkN_sound [] sk_nil 4 79048156155409 3856591259775080 25 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 4 45478515089 2214605952000 25 NB :=
  (chkN_sound [] sk_nil 4 45478515089 2214605952000 25 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 4 1046005847047 51028212144000 25 NB :=
  (chkN_sound [] sk_nil 4 1046005847047 51028212144000 25 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 4 24058134482081 1173741154560000 25 NB :=
  (chkN_sound [] sk_nil 4 24058134482081 1173741154560000 25 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 4 318349605623 15502241664960 25 NB :=
  (chkN_sound [] sk_nil 4 318349605623 15502241664960 25 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 4 7322040929329 357197485030120 25 NB :=
  (chkN_sound [] sk_nil 4 7322040929329 357197485030120 25 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 4 2228447239361 108515691655680 25 NB :=
  (chkN_sound [] sk_nil 4 2228447239361 108515691655680 25 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 4 51254286505303 2500382395232960 25 NB :=
  (chkN_sound [] sk_nil 4 51254286505303 2500382395232960 25 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 4 15599130675527 759609841590720 25 NB :=
  (chkN_sound [] sk_nil 4 15599130675527 759609841590720 25 NB (by decide +kernel) rfl (by decide))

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

private lemma covSeven {m : ℕ} (hm : 0 < m) (h9 : 9 ∣ m) (h45 : 45 ≤ m) (hnd : ¬ 7 ∣ m)
    (hcov : Cov (m * 7 ^ 2)) : ∀ j, Cov (m * 7 ^ (2 + j))
  | 0 => hcov
  | j + 1 => by
    have ih := covSeven hm h9 h45 hnd hcov j
    have hd : m ∣ m * 7 ^ (2 + j) := dvd_mul_right _ _
    have h3 : 3 ∣ m * 7 ^ (2 + j) := (dvd_trans (by decide : 3 ∣ 9) h9).trans hd
    have hund : 7 ^ 2 ≤ 7 ^ (2 + j) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
    have hlow : 45 * 49 ≤ m * 7 ^ (2 + j) := Nat.mul_le_mul h45 hund
    have hbig := three_le_prop h3 (by positivity)
    refine cov_lift (k := 2+j) (by decide) hnd hm 13 ih (residues7 hm h9) ?_ ?_
    · intro t ht ht'
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ _)))
        (by positivity)), hs⟩
    · have hu := propsum_mono hd (by positivity)
      have hs := propsum hm
      have hv := Nat.le_of_dvd (by positivity) hd
      omega

private def Seed (p a b : ℕ) : Prop :=
  let u := 7 ^ a * p ^ b
  let s := 40 * sigmaPE 7 a * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p a b u s : ℕ} (hu : 7 ^ a * p ^ b = u)
    (hs : 40 * sigmaPE 7 a * sigmaPE p b = s) (hinv : 48 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j p : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    27 * (7 ^ i * p ^ j) * (p+2) ^ 4 ≤ 27 * (7 ^ a * p ^ b) * (p+2) ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb)))

private lemma seeds17 {a b : ℕ} (ha : 2 ≤ a) (hne : a ≠ 3) (hn4 : a ≠ 4) (hb : 1 ≤ b)
    (h : 27 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  have hmax : a ≤ 15 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 16 * 17 ^ 1) * (17+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 17) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 10 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 2 * 17 ^ 11) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 833) (s := 41040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14161) (s := 699960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near65 (by decide +kernel)
    · exact seed_of_checks (u := 240737) (s := 11901600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4092529) (s := 202329480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near95 (by decide +kernel)
    · exact seed_of_checks (u := 69572993) (s := 3439603440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1182740881) (s := 58473260760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near103 (by decide +kernel)
    · exact seed_of_checks (u := 20106594977) (s := 994045435200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 341812114609) (s := 16898772400680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near104 (by decide +kernel)
    · exact seed_of_checks (u := 5810805948353) (s := 287279130813840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 98783701122001) (s := 4883745223837560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near105 (by decide +kernel)
  · exact (hne rfl).elim
  · exact (hn4 rfl).elim
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 5 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 285719) (s := 14117760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4857223) (s := 240786240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near139 (by decide +kernel)
    · exact seed_of_checks (u := 82572791) (s := 4094150400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1403737447) (s := 69601341120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near146 (by decide +kernel)
    · exact seed_of_checks (u := 23863536599) (s := 1183223583360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 405680122183) (s := 20114801701440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near147 (by decide +kernel)
    · exact seed_of_checks (u := 6896562077111) (s := 341951629708800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 117241555310887) (s := 5813177705833920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near148 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 6 * 17 ^ 8) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2000033) (s := 98825040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near168 (by decide +kernel)
    · exact seed_of_checks (u := 34000561) (s := 1685515960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near236 (by decide +kernel)
    · exact seed_of_checks (u := 578009537) (s := 28659261600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near243 (by decide +kernel)
    · exact seed_of_checks (u := 9826162129) (s := 487212937480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near269 (by decide +kernel)
    · exact seed_of_checks (u := 167044756193) (s := 8282625427440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2839760855281) (s := 140804637756760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near271 (by decide +kernel)
    · exact seed_of_checks (u := 48275934539777) (s := 2393678847355200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near272 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 7 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 14000231) (s := 691776000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near295 (by decide +kernel)
    · exact seed_of_checks (u := 238003927) (s := 11798624000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near349 (by decide +kernel)
    · exact seed_of_checks (u := 4046066759) (s := 200615040000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near352 (by decide +kernel)
    · exact seed_of_checks (u := 68783134903) (s := 3410494112000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near367 (by decide +kernel)
    · exact seed_of_checks (u := 1169313293351) (s := 57978438336000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 19878325986967) (s := 985633490144000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near368 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 8 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 98001617) (s := 4842432720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1666027489) (s := 82590380280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near369 (by decide +kernel)
    · exact seed_of_checks (u := 28322467313) (s := 1404305488800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 481481944321) (s := 23873462333640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near370 (by decide +kernel)
    · exact seed_of_checks (u := 8185193053457) (s := 405849128695920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 139148281908769) (s := 6899435456854680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near371 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 9 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 686011319) (s := 33897029760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near375 (by decide +kernel)
    · exact seed_of_checks (u := 11662192423) (s := 578132674240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near401 (by decide +kernel)
    · exact seed_of_checks (u := 198257271191) (s := 9830138630400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near403 (by decide +kernel)
    · exact seed_of_checks (u := 3370373610247) (s := 167114239885120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near406 (by decide +kernel)
    · exact seed_of_checks (u := 57296351374199) (s := 2840943961215360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 10 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 4802079233) (s := 237279209040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near409 (by decide +kernel)
    · exact seed_of_checks (u := 81635346961) (s := 4046928731960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near429 (by decide +kernel)
    · exact seed_of_checks (u := 1387800898337) (s := 68810970621600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near430 (by decide +kernel)
    · exact seed_of_checks (u := 23592615271729) (s := 1169799682745480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near431 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 11 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 33614554631) (s := 1660954464000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 571447428727) (s := 28328501136000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near432 (by decide +kernel)
    · exact seed_of_checks (u := 9714606288359) (s := 481676794560000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 165148306902103) (s := 8188597782768000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near433 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 12 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 235301882417) (s := 11626681248720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near434 (by decide +kernel)
    · exact seed_of_checks (u := 4000132001089) (s := 198299507964280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near437 (by decide +kernel)
    · exact seed_of_checks (u := 68002244018513) (s := 3371737562128800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near438 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 13 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1647113176919) (s := 81386768741760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near439 (by decide +kernel)
    · exact seed_of_checks (u := 28000924007623) (s := 1388096555762240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near440 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 14 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 11529792238433) (s := 569707381193040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 196006468053361) (s := 9716675890347960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near441 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 15 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 80708545669031) (s := 3987951668352000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 2 ≤ a) (hne : a ≠ 3) (hn4 : a ≠ 4) (hb : 1 ≤ b)
    (h : 27 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  have hmax : a ≤ 15 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 16 * 19 ^ 1) * (19+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 19) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 9 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 2 * 19 ^ 10) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 931) (s := 45600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 17689) (s := 868680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 336091) (s := 16507200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6385729) (s := 313639080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 121328851) (s := 5959144800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2305248169) (s := 113223753480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 43799715211) (s := 2151251318400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 832194589009) (s := 40873775051880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 15811697191171) (s := 776601725988000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact (hne rfl).elim
  · exact (hn4 rfl).elim
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 5 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 319333) (s := 15686400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6067327) (s := 298825920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 115279213) (s := 5678476800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2190305047) (s := 107891843520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 41615795893) (s := 2049945811200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 790700121967) (s := 38948971197120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 15023302317373) (s := 740030453529600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 6 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2235331) (s := 109805600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near462 (by decide +kernel)
    · exact seed_of_checks (u := 42471289) (s := 2091796680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near467 (by decide +kernel)
    · exact seed_of_checks (u := 806954491) (s := 39749627200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near470 (by decide +kernel)
    · exact seed_of_checks (u := 15332135329) (s := 755248407080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near472 (by decide +kernel)
    · exact seed_of_checks (u := 291310571251) (s := 14349725224800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 5534900853769) (s := 272644784761480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near473 (by decide +kernel)
    · exact seed_of_checks (u := 105163116221611) (s := 5180250915958400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near474 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 7 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15647317) (s := 768640000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near505 (by decide +kernel)
    · exact seed_of_checks (u := 297299023) (s := 14642592000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near513 (by decide +kernel)
    · exact seed_of_checks (u := 5648681437) (s := 278247680000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near521 (by decide +kernel)
    · exact seed_of_checks (u := 107324947303) (s := 5286744352000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near523 (by decide +kernel)
    · exact seed_of_checks (u := 2039173998757) (s := 100448181120000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 38744305976383) (s := 1908515479712000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near524 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 8 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 109531219) (s := 5380480800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2081093161) (s := 102498159240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 39540770059) (s := 1947734049600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 751274631121) (s := 37007215966440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14274217991299) (s := 703137372386400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 9 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 766718533) (s := 37663366400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near537 (by decide +kernel)
    · exact seed_of_checks (u := 14567652127) (s := 717487129920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near541 (by decide +kernel)
    · exact seed_of_checks (u := 276785390413) (s := 13634138636800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near544 (by decide +kernel)
    · exact seed_of_checks (u := 5258922417847) (s := 259050517267520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near545 (by decide +kernel)
    · exact seed_of_checks (u := 99919525939093) (s := 4921961711251200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 10 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5367029731) (s := 263643565600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near552 (by decide +kernel)
    · exact seed_of_checks (u := 101973564889) (s := 5022409924680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near553 (by decide +kernel)
    · exact seed_of_checks (u := 1937497732891) (s := 95438970747200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near554 (by decide +kernel)
    · exact seed_of_checks (u := 36812456924929) (s := 1813353626375080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near555 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 11 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 37569208117) (s := 1845504960000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 713814954223) (s := 35156869488000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 13562484130237) (s := 668072795520000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 12 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 262984456819) (s := 12918534720800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near558 (by decide +kernel)
    · exact seed_of_checks (u := 4996704679561) (s := 246098086431240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near559 (by decide +kernel)
    · exact seed_of_checks (u := 94937388911659) (s := 4676509568929600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near560 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 13 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1840891197733) (s := 90429743046400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near561 (by decide +kernel)
    · exact seed_of_checks (u := 34976932756927) (s := 1722686605033920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near562 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 14 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 12886238384131) (s := 633008201325600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 15 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 90203668688917) (s := 4431057409280000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near563 (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 2 ≤ a) (hne : a ≠ 3) (hn4 : a ≠ 4) (hb : 1 ≤ b)
    (h : 27 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  have hmax : a ≤ 14 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 15 * 23 ^ 1) * (23+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 23) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 9 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 2 * 23 ^ 10) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1127) (s := 54720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near564 (by decide +kernel)
    · exact seed_of_checks (u := 25921) (s := 1260840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near565 (by decide +kernel)
    · exact seed_of_checks (u := 596183) (s := 29001600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near566 (by decide +kernel)
    · exact seed_of_checks (u := 13712209) (s := 667039080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near567 (by decide +kernel)
    · exact seed_of_checks (u := 315380807) (s := 15341901120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 7253758561) (s := 352863728040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near568 (by decide +kernel)
    · exact seed_of_checks (u := 166836446903) (s := 8115865747200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near569 (by decide +kernel)
    · exact seed_of_checks (u := 3837238278769) (s := 186664912187880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near570 (by decide +kernel)
    · exact seed_of_checks (u := 88256480411687) (s := 4293292980323520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near571 (by decide +kernel)
  · exact (hne rfl).elim
  · exact (hn4 rfl).elim
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 5 * 23 ^ 8) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 386561) (s := 18823680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near572 (by decide +kernel)
    · exact seed_of_checks (u := 8890903) (s := 433728960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near573 (by decide +kernel)
    · exact seed_of_checks (u := 204490769) (s := 9976550400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near574 (by decide +kernel)
    · exact seed_of_checks (u := 4703287687) (s := 229461443520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near575 (by decide +kernel)
    · exact seed_of_checks (u := 108175616801) (s := 5277613985280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2488039186423) (s := 121385122445760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near576 (by decide +kernel)
    · exact seed_of_checks (u := 57224901287729) (s := 2791857817036800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near577 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 6 * 23 ^ 7) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2705927) (s := 131766720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near578 (by decide +kernel)
    · exact seed_of_checks (u := 62236321) (s := 3036124840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near579 (by decide +kernel)
    · exact seed_of_checks (u := 1431435383) (s := 69836361600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near580 (by decide +kernel)
    · exact seed_of_checks (u := 32923013809) (s := 1606241807080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near581 (by decide +kernel)
    · exact seed_of_checks (u := 757229317607) (s := 36943567053120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 17416274304961) (s := 849702047712040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near582 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 7 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 18941489) (s := 922368000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near583 (by decide +kernel)
    · exact seed_of_checks (u := 435654247) (s := 21252896000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near584 (by decide +kernel)
    · exact seed_of_checks (u := 10020047681) (s := 488855040000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near585 (by decide +kernel)
    · exact seed_of_checks (u := 230461096663) (s := 11243704352000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near586 (by decide +kernel)
    · exact seed_of_checks (u := 5300605223249) (s := 258605238528000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 8 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 132590423) (s := 6456576960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3049579729) (s := 148770294120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 70140333767) (s := 3421985788800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1613227676641) (s := 78705942166440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near587 (by decide +kernel)
    · exact seed_of_checks (u := 37104236562743) (s := 1810236938852160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 9 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 928132961) (s := 45196039680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near588 (by decide +kernel)
    · exact seed_of_checks (u := 21347058103) (s := 1041392080960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near589 (by decide +kernel)
    · exact seed_of_checks (u := 490982336369) (s := 23953901030400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near590 (by decide +kernel)
    · exact seed_of_checks (u := 11292593736487) (s := 550941606867520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near591 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 10 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6496930727) (s := 316372278720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near592 (by decide +kernel)
    · exact seed_of_checks (u := 149429406721) (s := 7289744588840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near593 (by decide +kernel)
    · exact seed_of_checks (u := 3436876354583) (s := 167677307721600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near594 (by decide +kernel)
    · exact seed_of_checks (u := 79048156155409) (s := 3856591259775080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near595 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 11 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45478515089) (s := 2214605952000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near596 (by decide +kernel)
    · exact seed_of_checks (u := 1046005847047) (s := 51028212144000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near597 (by decide +kernel)
    · exact seed_of_checks (u := 24058134482081) (s := 1173741154560000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near598 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 12 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 318349605623) (s := 15502241664960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near599 (by decide +kernel)
    · exact seed_of_checks (u := 7322040929329) (s := 357197485030120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near600 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 13 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2228447239361) (s := 108515691655680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near601 (by decide +kernel)
    · exact seed_of_checks (u := 51254286505303) (s := 2500382395232960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near602 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (7 ^ 14 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15599130675527) (s := 759609841590720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near603 (by decide +kernel)

private lemma sig37 (a : ℕ) : ∑ d ∈ (27 * 7 ^ a).divisors, d = 40 * sigmaPE 7 a := by
  rw [sig_mul_pow (by decide) (by decide), show (27 : ℕ) = 3 ^ 3 by decide,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd250 {a : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 27 * 7 ^ a := by
  rw [show 27 * 7 ^ a = 3 ^ 3 * 7 ^ a by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (1323 * p ^ (k+1)))
    (seeds : ∀ {a b}, 2 ≤ a → a ≠ 3 → a ≠ 4 → 1 ≤ b → 27 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha2 : 2 ≤ a) (hne : a ≠ 3) (hn4 : a ≠ 4)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h49 : 7 ^ 2 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha2
    exact le_trans (by decide : 91 ≤ 7 ^ 2 * 17) (Nat.mul_le_mul h49 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 1323 ∣ 27 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 27 (dvd_mul_of_dvd_left (pow_dvd_pow 7 ha2) _)
  have hcov : Cov (27 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (27 * p ^ b * 7 ^ 2) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 27 * p ^ (j + 1) * 7 ^ 2 = 1323 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 27 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 27) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h45 : 45 ≤ 27 * p ^ b := by
      have : 17 ≤ p ^ b := hp17.trans (pow_ge_self hp.pos hb)
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 2 + j := ⟨a-2, by omega⟩
    rw [show 27 * (7 ^ (2+j) * p ^ b) = 27 * p ^ b * 7 ^ (2+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 27) _) h45 hnd hstart j
  have hsig : ∑ d ∈ (27 * (7 ^ a * p ^ b)).divisors, d = 40 * sigmaPE 7 a * sigmaPE p b :=
    sig_step hp (nd250 p hp hp17) (sig37 a)
  have small : 27 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 27 * (7 ^ a * p ^ b) * (p+2) ^ 4 =
      27 * (7 ^ a * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds ha2 hne hn4 hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound29 {a q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h29 : 29 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (27 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h31 : 31 ≤ q1 := by omega
  have h37 : 37 ≤ q2 := prime_gap hp2 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q3 := prime_gap hp3 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q4 := by omega
  have s0 := sig37 a
  have s1 := sig_step (e := e0) hp0 (nd250 q0 hp0 (by omega)) s0
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 29) h29 e0).le
  have s2 := sig_step (e := e1) hp1 (nd_step hp1 hp0 (by omega) (nd250 q1 hp1 (by omega))) s1
  have b1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 31) h31 e1).le
  have s3 := sig_step (e := e2) hp2 (nd_step hp2 hp1 (by omega) (nd_step hp2 hp0 (by omega) (nd250 q2 hp2 (by omega)))) s2
  have b2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 37) h37 e2).le
  have s4 := sig_step (e := e3) hp3 (nd_step hp3 hp2 (by omega) (nd_step hp3 hp1 (by omega) (nd_step hp3 hp0 (by omega) (nd250 q3 hp3 (by omega))))) s3
  have b3 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 41) h41 e3).le
  have s5 := sig_step (e := e4) hp4 (nd_step hp4 hp3 (by omega) (nd_step hp4 hp2 (by omega) (nd_step hp4 hp1 (by omega) (nd_step hp4 hp0 (by omega) (nd250 q4 hp4 (by omega)))))) s4
  have b4 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) h43 e4).le
  have b7 := (sigmaPE_mul_sub_lt (by decide : 1 ≤ 7) a).le
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 40 b7) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (40 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 304819200 ≤ (2 * (27 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 304819200 := by
    calc (40 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 304819200 =
          (40 * (sigmaPE 7 a * (7 - 1))) * ((sigmaPE q0 e0 * (29 - 1)) * (sigmaPE q1 e1 * (31 - 1)) * (sigmaPE q2 e2 * (37 - 1)) * (sigmaPE q3 e3 * (41 - 1)) * (sigmaPE q4 e4 * (43 - 1))) := by norm_num; ring
      _ ≤ (40 * (7 * 7 ^ a)) * ((q0 ^ e0 * 29) * (q1 ^ e1 * 31) * (q2 ^ e2 * 37) * (q3 ^ e3 * 41) * (q4 ^ e4 * 43)) := hprod
      _ = (40 * 7 * 58642669) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (54 * 304819200) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (27 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 304819200 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 27 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro atFour atThree atOne higher xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨hp3, rfl, he3, _⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  change 3 ≤ e3 at he3
  change 1 ≤ a at ha
  by_cases he4 : 4 ≤ e3
  · exact higher [(3,e3),(7,a)] ys
      ⟨.cons ⟨hp3, rfl, he4, by simp⟩ (.cons ⟨hp7, rfl, ha, by simp⟩ .nil), hys, hlen⟩ hpair
  have h : e3 = 3 := by omega
  subst e3
  by_cases h4 : a = 4
  · subst a
    exact atFour [(3,3),(7,4)] ys
      ⟨.cons ⟨hp3, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩ .nil), hys, hlen⟩ hpair
  by_cases h3 : a = 3
  · subst a
    exact atThree [(3,3),(7,3)] ys
      ⟨.cons ⟨hp3, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩ .nil), hys, hlen⟩ hpair
  by_cases h1 : a = 1
  · subst a
    exact atOne [(3,3),(7,1)] ys
      ⟨.cons ⟨hp3, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩ .nil), hys, hlen⟩ hpair
  have ha2 : 2 ≤ a := by omega
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 27 * (7 ^ a * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp29 : 29 ≤ p
  · exact FivePrimes.bound29 hp hq1 hq2 hq3 hq4 hp29 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 ∨ p = 23 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 ha2 h3 h4 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 ha2 h3 h4 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 ha2 h3 h4 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
