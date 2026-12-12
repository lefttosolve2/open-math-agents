import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-
Use both hypotheses at a = 4 to cover p ≥ 19 and p^b = 17². In the
other cases the estimates from 7/6 and 31,37,41,43,47 force p < 31.
Lift margin 46 from 3969·p through p, then 7 by residues from 1,3,9.
Check the four remaining lifts and the ten small exceptional excesses
on the 156 exponent pairs left by the size bound.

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

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (81 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (81 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (81 * (u * T)) := by
    rw [show 2 * (81 * (u * T)) = 2 * (81 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (81 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (81 * u))) 0) && Nat.blt s (2 * (81 * u))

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
  Ds.all (lastD u s lo)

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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (81 * u)) ∣ D)
    (hlt : s < 2 * (81 * u)) : okB u s = true := by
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
        have hok := okB_of hD (sol_filter hsol) hdef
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


private lemma sig3969 : ∑ d ∈ Nat.divisors 3969, d = 6897 := by
  rw [show (3969 : ℕ) = 3 ^ 4 * 7 ^ 2 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 3969 % d = 0 ∧ d < 3969) {N : ℕ}
    (hN : 3969 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (3969 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 3969 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sub3969 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 3969) : R ⊆ Nat.divisors 3969 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [22491, 9639, 7497, 3969, 3213, 2499, 1377, 1323, 1071, 833, 567, 459, 441, 357, 189, 153, 147, 119, 81, 63, 51, 49, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (67473 % d) 0 && Nat.blt d 67473) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 56627 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 56627 → ∃ T ⊆ (67473 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (67473 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (67473 : ℕ).properDivisors, d = 56673 := by
  have h := propsum (N := 3969 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig3969,
    show sigmaPE 17 1 = 18 by rfl, show 3969 * 17 ^ 1 = 67473 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 6897 * 18 = 56673 + 67473))

private lemma cov_base17 : Cov 67473 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 3969, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub3969 (by decide), by decide⟩
  · exact ⟨{1}, sub3969 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub3969 (by decide), by decide⟩
  · exact ⟨{3}, sub3969 (by decide), by decide⟩
  · exact ⟨{21}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub3969 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub3969 (by decide), by decide⟩
  · exact ⟨{7}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub3969 (by decide), by decide⟩
  · exact ⟨{9}, sub3969 (by decide), by decide⟩
  · exact ⟨{27}, sub3969 (by decide), by decide⟩
  · exact ⟨{147}, sub3969 (by decide), by decide⟩
  · exact ⟨{63}, sub3969 (by decide), by decide⟩
  · exact ⟨{81}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub3969 (by decide), by decide⟩
  · exact ⟨{49}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub3969 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (3969 * 17 ^ (k + 1))
  | 0 => by
    rw [show 3969 * 17 ^ (0 + 1) = 67473 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 67473) (N := 3969 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig3969]
      omega

private def baseL19 : List ℕ := [25137, 10773, 8379, 3969, 3591, 2793, 1539, 1323, 1197, 931, 567, 513, 441, 399, 189, 171, 147, 133, 81, 63, 57, 49, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (75411 % d) 0 && Nat.blt d 75411) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 62483 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 62483 → ∃ T ⊆ (75411 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (75411 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (75411 : ℕ).properDivisors, d = 62529 := by
  have h := propsum (N := 3969 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig3969,
    show sigmaPE 19 1 = 20 by rfl, show 3969 * 19 ^ 1 = 75411 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 6897 * 20 = 62529 + 75411))

private lemma cov_base19 : Cov 75411 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 3969, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub3969 (by decide), by decide⟩
  · exact ⟨{1}, sub3969 (by decide), by decide⟩
  · exact ⟨{21}, sub3969 (by decide), by decide⟩
  · exact ⟨{3}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub3969 (by decide), by decide⟩
  · exact ⟨{81}, sub3969 (by decide), by decide⟩
  · exact ⟨{63}, sub3969 (by decide), by decide⟩
  · exact ⟨{7}, sub3969 (by decide), by decide⟩
  · exact ⟨{27}, sub3969 (by decide), by decide⟩
  · exact ⟨{9}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub3969 (by decide), by decide⟩
  · exact ⟨{49}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub3969 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub3969 (by decide), by decide⟩
  · exact ⟨{147}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 147}, sub3969 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub3969 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub3969 (by decide), by decide⟩
  · exact ⟨{7, 49}, sub3969 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (3969 * 19 ^ (k + 1))
  | 0 => by
    rw [show 3969 * 19 ^ (0 + 1) = 75411 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 75411) (N := 3969 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig3969]
      omega

private def baseL23 : List ℕ := [30429, 13041, 10143, 4347, 3969, 3381, 1863, 1449, 1323, 1127, 621, 567, 483, 441, 207, 189, 161, 147, 81, 69, 63, 49, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (91287 % d) 0 && Nat.blt d 91287) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 74195 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 74195 → ∃ T ⊆ (91287 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (91287 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (91287 : ℕ).properDivisors, d = 74241 := by
  have h := propsum (N := 3969 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig3969,
    show sigmaPE 23 1 = 24 by rfl, show 3969 * 23 ^ 1 = 91287 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 6897 * 24 = 74241 + 91287))

private lemma cov_base23 : Cov 91287 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 3969, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub3969 (by decide), by decide⟩
  · exact ⟨{1}, sub3969 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub3969 (by decide), by decide⟩
  · exact ⟨{3}, sub3969 (by decide), by decide⟩
  · exact ⟨{27}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub3969 (by decide), by decide⟩
  · exact ⟨{3, 49}, sub3969 (by decide), by decide⟩
  · exact ⟨{7}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub3969 (by decide), by decide⟩
  · exact ⟨{9}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub3969 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub3969 (by decide), by decide⟩
  · exact ⟨{81}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub3969 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub3969 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub3969 (by decide), by decide⟩
  · exact ⟨{63}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub3969 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub3969 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub3969 (by decide), by decide⟩
  · exact ⟨{21}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub3969 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (3969 * 23 ^ (k + 1))
  | 0 => by
    rw [show 3969 * 23 ^ (0 + 1) = 91287 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 91287) (N := 3969 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig3969]
      omega

private def baseL29 : List ℕ := [38367, 16443, 12789, 5481, 4263, 3969, 2349, 1827, 1421, 1323, 783, 609, 567, 441, 261, 203, 189, 147, 87, 81, 63, 49, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (115101 % d) 0 && Nat.blt d 115101) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 91763 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 91763 → ∃ T ⊆ (115101 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (115101 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (115101 : ℕ).properDivisors, d = 91809 := by
  have h := propsum (N := 3969 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig3969,
    show sigmaPE 29 1 = 30 by rfl, show 3969 * 29 ^ 1 = 115101 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 6897 * 30 = 91809 + 115101))

private lemma cov_base29 : Cov 115101 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 3969, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub3969 (by decide), by decide⟩
  · exact ⟨{1}, sub3969 (by decide), by decide⟩
  · exact ⟨{147}, sub3969 (by decide), by decide⟩
  · exact ⟨{3}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub3969 (by decide), by decide⟩
  · exact ⟨{63}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub3969 (by decide), by decide⟩
  · exact ⟨{7}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub3969 (by decide), by decide⟩
  · exact ⟨{9}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub3969 (by decide), by decide⟩
  · exact ⟨{9, 147}, sub3969 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub3969 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub3969 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub3969 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub3969 (by decide), by decide⟩
  · exact ⟨{27, 49}, sub3969 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub3969 (by decide), by decide⟩
  · exact ⟨{49}, sub3969 (by decide), by decide⟩
  · exact ⟨{21}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub3969 (by decide), by decide⟩
  · exact ⟨{81}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub3969 (by decide), by decide⟩
  · exact ⟨{49, 63}, sub3969 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub3969 (by decide), by decide⟩
  · exact ⟨{27}, sub3969 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub3969 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (3969 * 29 ^ (k + 1))
  | 0 => by
    rw [show 3969 * 29 ^ (0 + 1) = 115101 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 115101) (N := 3969 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig3969]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (81 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 81 * x * x ≤ 81 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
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
  | u, s, (q, e) :: ys => 81 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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

private lemma invBound {u s q e : ℕ} (h : 143 * u ≤ s) : 143 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 143 * (u * q ^ e) = (143 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 143 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 81 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 1 * u ≤ q := by omega
      have h1 : 81 * u * u ≤ 81 * (u * T) := by
        calc 81 * u * u = 81 * u * (1 * u) := by ring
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

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 81 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    81 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 81 * u - 46) / 50 < q := by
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
    (hq : q.Prime) (hinv : 143 * u ≤ s)
    (hnext : ∀ u' s', 143 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (81 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 143 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  143 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 143 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 143 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma core_gen {lo u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (81 * u0).divisors, d = S0)
    (hcov0 : Cov (81 * u0)) (h3969 : 3969 ∣ 81 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 81 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h3969 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 81 * u := fun u => ⟨27 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (81 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 81 * u0 * q1 ^ e1 = 81 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (81 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 81 * (u0 * q1 ^ e1) * q2 ^ e2 = 81 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (81 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs




/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem near0 : Good 2 1453454961203 235021229114760 39 NB :=
  (chkN_sound [] sk_nil 2 1453454961203 235021229114760 39 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 33347489 5368508640 45 NB :=
  (chkN_sound [] sk_nil 2 33347489 5368508640 45 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 61659507161 9931740984000 45 NB :=
  (chkN_sound [] sk_nil 2 61659507161 9931740984000 45 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 2651358807923 427064984323560 45 NB :=
  (chkN_sound [] sk_nil 2 2651358807923 427064984323560 45 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 1713130307 275380090920 49 NB :=
  (chkN_sound [] sk_nil 2 1713130307 275380090920 49 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 6119249496563 981243930074760 55 NB :=
  (chkN_sound [] sk_nil 2 6119249496563 981243930074760 55 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 2699595563 432042933960 61 NB :=
  (chkN_sound [] sk_nil 2 2699595563 432042933960 61 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 9397292154803 1503948773808360 61 NB :=
  (chkN_sound [] sk_nil 2 9397292154803 1503948773808360 61 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 47306903 7564716720 63 NB :=
  (chkN_sound [] sk_nil 2 47306903 7564716720 63 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 176028986063 28155875631840 63 NB :=
  (chkN_sound [] sk_nil 2 176028986063 28155875631840 63 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 10737768149843 1717508535553800 63 NB :=
  (chkN_sound [] sk_nil 2 10737768149843 1717508535553800 63 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 68656493588963 10914112300889160 99 NB :=
  (chkN_sound [] sk_nil 2 68656493588963 10914112300889160 99 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 7911110123 1257085102680 103 NB :=
  (chkN_sound [] sk_nil 2 7911110123 1257085102680 103 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 80701234364723 12823537577617800 103 NB :=
  (chkN_sound [] sk_nil 2 80701234364723 12823537577617800 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 3 775523 122011560 21 NB :=
  (good_split (chkN_sound [(2, 1453454961203, 235021229114760, 39), (2, 33347489, 5368508640, 45), (2, 61659507161, 9931740984000, 45), (2, 2651358807923, 427064984323560, 45), (2, 1713130307, 275380090920, 49), (2, 6119249496563, 981243930074760, 55), (2, 2699595563, 432042933960, 61), (2, 9397292154803, 1503948773808360, 61), (2, 47306903, 7564716720, 63), (2, 176028986063, 28155875631840, 63), (2, 10737768149843, 1717508535553800, 63)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 sk_nil))))))))))) 3 775523 122011560 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 68656493588963, 10914112300889160, 99), (2, 7911110123, 1257085102680, 103), (2, 80701234364723, 12823537577617800, 103)] (sk_cons near11 (sk_cons near12 (sk_cons near13 sk_nil))) 3 775523 122011560 63 NB (by decide +kernel) rfl (by decide)))

private theorem near15 : Good 2 470619152843 76101782272560 43 NB :=
  (chkN_sound [] sk_nil 2 470619152843 76101782272560 43 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 12038443529 1943400127680 45 NB :=
  (chkN_sound [] sk_nil 2 12038443529 1943400127680 45 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 22259082085121 3595290236208000 45 NB :=
  (chkN_sound [] sk_nil 2 22259082085121 3595290236208000 45 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 1411297530923 225831928473360 73 NB :=
  (chkN_sound [] sk_nil 2 1411297530923 225831928473360 73 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 20437357619 3268445669280 75 NB :=
  (chkN_sound [] sk_nil 2 20437357619 3268445669280 75 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 108910678751651 17420815417262400 75 NB :=
  (chkN_sound [] sk_nil 2 108910678751651 17420815417262400 75 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 22117140437 3533454777600 81 NB :=
  (chkN_sound [] sk_nil 2 22117140437 3533454777600 81 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 138033073467317 22055824721779200 81 NB :=
  (chkN_sound [] sk_nil 2 138033073467317 22055824721779200 81 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 2217593283563 353831327791920 91 NB :=
  (chkN_sound [] sk_nil 2 2217593283563 353831327791920 91 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 2855910754403 455064807170160 103 NB :=
  (chkN_sound [] sk_nil 2 2855910754403 455064807170160 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 3 279963803 44168184720 21 NB :=
  (good_split (chkN_sound [(2, 470619152843, 76101782272560, 43), (2, 12038443529, 1943400127680, 45), (2, 22259082085121, 3595290236208000, 45), (2, 1411297530923, 225831928473360, 73), (2, 20437357619, 3268445669280, 75), (2, 108910678751651, 17420815417262400, 75), (2, 22117140437, 3533454777600, 81), (2, 138033073467317, 22055824721779200, 81), (2, 2217593283563, 353831327791920, 91), (2, 2855910754403, 455064807170160, 103)] (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 sk_nil)))))))))) 3 279963803 44168184720 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 279963803 44168184720 103 NB (by decide +kernel) rfl (by decide)))

private theorem near26 : Good 2 8941763904017 1445944374474534 43 NB :=
  (chkN_sound [] sk_nil 2 8941763904017 1445944374474534 43 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 324478047677 52030499835996 63 NB :=
  (chkN_sound [] sk_nil 2 324478047677 52030499835996 63 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 1207382815406117 193657520389577112 63 NB :=
  (chkN_sound [] sk_nil 2 1207382815406117 193657520389577112 63 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 26814653087537 4290837833249154 73 NB :=
  (chkN_sound [] sk_nil 2 26814653087537 4290837833249154 73 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 388309794761 62100919159092 75 NB :=
  (chkN_sound [] sk_nil 2 388309794761 62100919159092 75 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 420225668303 67136128820640 81 NB :=
  (chkN_sound [] sk_nil 2 420225668303 67136128820640 81 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 42134272387697 6722844099776838 91 NB :=
  (chkN_sound [] sk_nil 2 42134272387697 6722844099776838 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 3 5319312257 839201610258 21 NB :=
  (good_split (chkN_sound [(2, 8941763904017, 1445944374474534, 43), (2, 324478047677, 52030499835996, 63), (2, 1207382815406117, 193657520389577112, 63), (2, 26814653087537, 4290837833249154, 73), (2, 388309794761, 62100919159092, 75), (2, 420225668303, 67136128820640, 81), (2, 42134272387697, 6722844099776838, 91)] (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 sk_nil))))))) 3 5319312257 839201610258 21 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5319312257 839201610258 95 NB (by decide +kernel) rfl (by decide)))

private theorem near34 : Good 3 1920271724777 302951903314698 21 NB :=
  (chkN_sound [] sk_nil 3 1920271724777 302951903314698 21 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 9606129151577 1554553135424718 31 NB :=
  (chkN_sound [] sk_nil 2 9606129151577 1554553135424718 31 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 491157614171 78530812811352 45 NB :=
  (chkN_sound [] sk_nil 2 491157614171 78530812811352 45 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 25231794644273 4028273738982306 49 NB :=
  (chkN_sound [] sk_nil 2 25231794644273 4028273738982306 49 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 39760922207657 6319945640113578 61 NB :=
  (chkN_sound [] sk_nil 2 39760922207657 6319945640113578 61 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 696758475917 110657054415996 63 NB :=
  (chkN_sound [] sk_nil 2 696758475917 110657054415996 63 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 833825717081 132074548819092 75 NB :=
  (chkN_sound [] sk_nil 2 833825717081 132074548819092 75 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 902359337663 142783296020640 81 NB :=
  (chkN_sound [] sk_nil 2 902359337663 142783296020640 81 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 3 11422270097 1784791200258 25 NB :=
  (chkN_sound [(2, 9606129151577, 1554553135424718, 31), (2, 491157614171, 78530812811352, 45), (2, 25231794644273, 4028273738982306, 49), (2, 39760922207657, 6319945640113578, 61), (2, 696758475917, 110657054415996, 63), (2, 833825717081, 132074548819092, 75), (2, 902359337663, 142783296020640, 81)] (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 sk_nil))))))) 3 11422270097 1784791200258 25 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 1476065171 233798551272 45 NB :=
  (chkN_sound [] sk_nil 2 1476065171 233798551272 45 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 2729244501179 432527319853200 45 NB :=
  (chkN_sound [] sk_nil 2 2729244501179 432527319853200 45 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 117357513550697 18598680067291038 45 NB :=
  (chkN_sound [] sk_nil 2 117357513550697 18598680067291038 45 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 75828557273 11992802959566 49 NB :=
  (chkN_sound [] sk_nil 2 75828557273 11992802959566 49 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 167505283016057 26492356790646318 49 NB :=
  (chkN_sound [] sk_nil 2 167505283016057 26492356790646318 49 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 119492624657 18815469773958 61 NB :=
  (chkN_sound [] sk_nil 2 119492624657 18815469773958 61 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 415953826431017 65496969099354078 61 NB :=
  (chkN_sound [] sk_nil 2 415953826431017 65496969099354078 61 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 7791598804157 1226188383766632 63 NB :=
  (chkN_sound [] sk_nil 2 7791598804157 1226188383766632 63 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 475287527053577 74797496723367990 63 NB :=
  (chkN_sound [] sk_nil 2 475287527053577 74797496723367990 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 3 34327097 5313603438 31 NB :=
  (good_split (chkN_sound [(2, 1476065171, 233798551272, 45), (2, 2729244501179, 432527319853200, 45), (2, 117357513550697, 18598680067291038, 45), (2, 75828557273, 11992802959566, 49), (2, 167505283016057, 26492356790646318, 49), (2, 119492624657, 18815469773958, 61), (2, 415953826431017, 65496969099354078, 61), (2, 7791598804157, 1226188383766632, 63), (2, 475287527053577, 74797496723367990, 63)] (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 sk_nil))))))))) 3 34327097 5313603438 31 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34327097 5313603438 65 NB (by decide +kernel) rfl (by decide)))

private theorem near53 : Good 3 28869088577 4468923508698 31 NB :=
  (chkN_sound [] sk_nil 3 28869088577 4468923508698 31 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 3 1265327 195218496 33 NB :=
  (chkN_sound [] sk_nil 3 1265327 195218496 33 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 3 37695356657 5821812088290 33 NB :=
  (chkN_sound [] sk_nil 3 37695356657 5821812088290 33 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 3 1510229 231821964 39 NB :=
  (chkN_sound [] sk_nil 3 1510229 231821964 39 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 3 104725254836153 16087203364727286 39 NB :=
  (chkN_sound [] sk_nil 3 104725254836153 16087203364727286 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 4 40817 6100578 19 NB :=
  (good_split (chkN_sound [(3, 775523, 122011560, 21), (3, 279963803, 44168184720, 21), (3, 5319312257, 839201610258, 21), (3, 1920271724777, 302951903314698, 21), (3, 11422270097, 1784791200258, 25), (3, 34327097, 5313603438, 31), (3, 28869088577, 4468923508698, 31), (3, 1265327, 195218496, 33), (3, 37695356657, 5821812088290, 33), (3, 1510229, 231821964, 39), (3, 104725254836153, 16087203364727286, 39)] (sk_cons near14 (sk_cons near25 (sk_cons near33 (sk_cons near34 (sk_cons near42 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil))))))))))) 4 40817 6100578 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 40817 6100578 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near59 : Good 2 376756053107 60965516185200 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 376756053107 60965516185200 43 1367 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 376756053107 60965516185200 1367 NB (by decide +kernel) rfl (by decide)))

private theorem near60 : Good 2 9637424321 1556867505600 45 NB :=
  (chkN_sound [] sk_nil 2 9637424321 1556867505600 45 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 17819597569529 2880204885360000 45 NB :=
  (chkN_sound [] sk_nil 2 17819597569529 2880204885360000 45 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 50872376972207 8165203933233600 63 NB :=
  (chkN_sound [] sk_nil 2 50872376972207 8165203933233600 63 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 1129819907027 180915080821200 73 NB :=
  (chkN_sound [] sk_nil 2 1129819907027 180915080821200 73 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 16361208731 2618368077600 75 NB :=
  (chkN_sound [] sk_nil 2 16361208731 2618368077600 75 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 87188881327499 13955901853608000 75 NB :=
  (chkN_sound [] sk_nil 2 87188881327499 13955901853608000 75 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 17705965613 2830668192000 81 NB :=
  (chkN_sound [] sk_nil 2 17705965613 2830668192000 81 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 1775303210387 283456036076400 91 NB :=
  (chkN_sound [] sk_nil 2 1775303210387 283456036076400 91 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 2286310825547 364554679777200 103 NB :=
  (chkN_sound [] sk_nil 2 2286310825547 364554679777200 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 3 224126147 35383352400 21 NB :=
  (good_split (chkN_sound [(2, 376756053107, 60965516185200, 43), (2, 9637424321, 1556867505600, 45), (2, 17819597569529, 2880204885360000, 45), (2, 50872376972207, 8165203933233600, 63), (2, 1129819907027, 180915080821200, 73), (2, 16361208731, 2618368077600, 75), (2, 87188881327499, 13955901853608000, 75), (2, 17705965613, 2830668192000, 81), (2, 1775303210387, 283456036076400, 91), (2, 2286310825547, 364554679777200, 103)] (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 sk_nil)))))))))) 3 224126147 35383352400 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 224126147 35383352400 103 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 2 3479110179881 563586037027200 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 3479110179881 563586037027200 45 1765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3479110179881 563586037027200 1765 NB (by decide +kernel) rfl (by decide)))

private theorem near71 : Good 3 80909539067 12808773568800 21 NB :=
  (chkN_sound [(2, 3479110179881, 563586037027200, 45)] (sk_cons near70 sk_nil) 3 80909539067 12808773568800 21 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 3 1537281242273 243368466974820 21 NB :=
  (chkN_sound [] sk_nil 3 1537281242273 243368466974820 21 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 3 3301036058033 517589448074820 25 NB :=
  (chkN_sound [] sk_nil 3 3301036058033 517589448074820 25 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 3 365679503 56613363840 33 NB :=
  (chkN_sound [] sk_nil 3 365679503 56613363840 33 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 4 11796113 1769167620 19 NB :=
  (chkN_sound [(3, 224126147, 35383352400, 21), (3, 80909539067, 12808773568800, 21), (3, 1537281242273, 243368466974820, 21), (3, 3301036058033, 517589448074820, 25), (3, 365679503, 56613363840, 33)] (sk_cons near69 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 sk_nil))))) 4 11796113 1769167620 19 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 156215924459 25263998307240 43 NB :=
  (chkN_sound [] sk_nil 2 156215924459 25263998307240 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near77 : Good 2 6404852902819 1036425454366060 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 6404852902819 1036425454366060 43 1209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6404852902819 1036425454366060 1209 NB (by decide +kernel) rfl (by decide)))

private theorem near78 : Good 2 163836213457 26467045845680 45 NB :=
  (chkN_sound [] sk_nil 2 163836213457 26467045845680 45 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 7044957178651 1138684495133460 45 NB :=
  (chkN_sound [] sk_nil 2 7044957178651 1138684495133460 45 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 179076791453 28873140922560 49 NB :=
  (chkN_sound [] sk_nil 2 179076791453 28873140922560 49 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 224798525441 36091426153200 61 NB :=
  (chkN_sound [] sk_nil 2 224798525441 36091426153200 61 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 13263113001019 2129995666808020 61 NB :=
  (chkN_sound [] sk_nil 2 13263113001019 2129995666808020 61 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 232418814439 37294473691640 63 NB :=
  (chkN_sound [] sk_nil 2 232418814439 37294473691640 63 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 14177547680779 2275564418959260 63 NB :=
  (chkN_sound [] sk_nil 2 14177547680779 2275564418959260 63 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 864830408527519 138810031080284080 63 NB :=
  (chkN_sound [] sk_nil 2 864830408527519 138810031080284080 63 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 339102860411 54137139229800 91 NB :=
  (chkN_sound [] sk_nil 2 339102860411 54137139229800 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near87 : Good 3 3810144499 601523769220 21 NB :=
  (good_split (chkN_sound [(2, 156215924459, 25263998307240, 43), (2, 6404852902819, 1036425454366060, 43), (2, 163836213457, 26467045845680, 45), (2, 7044957178651, 1138684495133460, 45), (2, 179076791453, 28873140922560, 49), (2, 224798525441, 36091426153200, 61), (2, 13263113001019, 2129995666808020, 61), (2, 232418814439, 37294473691640, 63), (2, 14177547680779, 2275564418959260, 63), (2, 864830408527519, 138810031080284080, 63)] (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 sk_nil)))))))))) 3 3810144499 601523769220 21 63 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 339102860411, 54137139229800, 91)] (sk_cons near86 sk_nil) 3 3810144499 601523769220 63 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3810144499 601523769220 95 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 2 3112888055683 504197223360204 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 3112888055683 504197223360204 45 1765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3112888055683 504197223360204 1765 NB (by decide +kernel) rfl (by decide)))

private theorem near89 : Good 2 3402459037607 550033334574768 49 NB :=
  (chkN_sound [] sk_nil 2 3402459037607 550033334574768 49 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 269373405934801 43349502181173903 63 NB :=
  (chkN_sound [] sk_nil 2 269373405934801 43349502181173903 63 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 364931829969721 58590009160016433 73 NB :=
  (chkN_sound [] sk_nil 2 364931829969721 58590009160016433 73 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 5284670420113 847968057469434 75 NB :=
  (chkN_sound [] sk_nil 2 5284670420113 847968057469434 75 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 5719026892999 916722224291280 81 NB :=
  (chkN_sound [] sk_nil 2 5719026892999 916722224291280 81 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 573422936955001 91798271734968051 91 NB :=
  (chkN_sound [] sk_nil 2 573422936955001 91798271734968051 91 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 681143342230729 108940977329214987 99 NB :=
  (chkN_sound [] sk_nil 2 681143342230729 108940977329214987 99 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 738478396651681 118062363460913223 103 NB :=
  (chkN_sound [] sk_nil 2 738478396651681 118062363460913223 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near97 : Good 3 72392745481 11459027803641 21 NB :=
  (good_split (chkN_sound [(2, 3112888055683, 504197223360204, 45), (2, 3402459037607, 550033334574768, 49), (2, 269373405934801, 43349502181173903, 63), (2, 364931829969721, 58590009160016433, 73), (2, 5284670420113, 847968057469434, 75), (2, 5719026892999, 916722224291280, 81), (2, 573422936955001, 91798271734968051, 91), (2, 681143342230729, 108940977329214987, 99), (2, 738478396651681, 118062363460913223, 103)] (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 sk_nil))))))))) 3 72392745481 11459027803641 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 72392745481 11459027803641 103 NB (by decide +kernel) rfl (by decide)))

private theorem near98 : Good 2 83903192012479 13500599476373680 63 NB :=
  (chkN_sound [] sk_nil 2 83903192012479 13500599476373680 63 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 100408737982147 16113618729865360 75 NB :=
  (chkN_sound [] sk_nil 2 100408737982147 16113618729865360 75 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 108661510966981 17420128356611200 81 NB :=
  (chkN_sound [] sk_nil 2 108661510966981 17420128356611200 81 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 114163359623537 18291134774441760 85 NB :=
  (chkN_sound [] sk_nil 2 114163359623537 18291134774441760 85 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 122416132608371 19597644401187600 91 NB :=
  (chkN_sound [] sk_nil 2 122416132608371 19597644401187600 91 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 141672602906317 22646166863594560 105 NB :=
  (chkN_sound [] sk_nil 2 141672602906317 22646166863594560 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 3 1375462164139 217751604457640 21 NB :=
  (good_split (chkN_sound [(2, 83903192012479, 13500599476373680, 63), (2, 100408737982147, 16113618729865360, 75), (2, 108661510966981, 17420128356611200, 81), (2, 114163359623537, 18291134774441760, 85), (2, 122416132608371, 19597644401187600, 91), (2, 141672602906317, 22646166863594560, 105)] (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 sk_nil)))))) 3 1375462164139 217751604457640 21 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1375462164139 217751604457640 115 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 2 133756125307 21654855691920 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 133756125307 21654855691920 31 1671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 133756125307 21654855691920 1671 2635 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 133756125307 21654855691920 2635 NB (by decide +kernel) rfl (by decide))))

private theorem near106 : Good 2 142980685673 23098512738048 33 NB :=
  (chkN_sound [] sk_nil 2 142980685673 23098512738048 33 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 4432401255863 716775723402552 33 NB :=
  (chkN_sound [] sk_nil 2 4432401255863 716775723402552 33 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 198328047869 31760455014816 45 NB :=
  (chkN_sound [] sk_nil 2 198328047869 31760455014816 45 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 8528106058367 1366421394160152 45 NB :=
  (chkN_sound [] sk_nil 2 8528106058367 1366421394160152 45 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 366708560509781 58756841777409600 45 NB :=
  (chkN_sound [] sk_nil 2 366708560509781 58756841777409600 45 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 216777168601 34647769107072 49 NB :=
  (chkN_sound [] sk_nil 2 216777168601 34647769107072 49 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 10188526924247 1629166976555448 49 NB :=
  (chkN_sound [] sk_nil 2 10188526924247 1629166976555448 49 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 12955895034047 2066595061532232 55 NB :=
  (chkN_sound [] sk_nil 2 12955895034047 2066595061532232 55 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 272124530797 43309711383840 61 NB :=
  (chkN_sound [] sk_nil 2 272124530797 43309711383840 61 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 16055347317023 2555994800169624 61 NB :=
  (chkN_sound [] sk_nil 2 16055347317023 2555994800169624 61 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 947265491704357 150804415038530880 61 NB :=
  (chkN_sound [] sk_nil 2 947265491704357 150804415038530880 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 3 4612280183 721828523064 25 NB :=
  (good_split (chkN_sound [(2, 133756125307, 21654855691920, 31), (2, 142980685673, 23098512738048, 33), (2, 4432401255863, 716775723402552, 33), (2, 198328047869, 31760455014816, 45), (2, 8528106058367, 1366421394160152, 45), (2, 366708560509781, 58756841777409600, 45), (2, 216777168601, 34647769107072, 49), (2, 10188526924247, 1629166976555448, 49), (2, 12955895034047, 2066595061532232, 55), (2, 272124530797, 43309711383840, 61), (2, 16055347317023, 2555994800169624, 61), (2, 947265491704357, 150804415038530880, 61)] (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 sk_nil)))))))))))) 3 4612280183 721828523064 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4612280183 721828523064 61 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 2 3288555770479 532228231005856 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 3288555770479 532228231005856 33 1321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3288555770479 532228231005856 1321 NB (by decide +kernel) rfl (by decide)))

private theorem near119 : Good 2 4985874877823 798342346508784 49 NB :=
  (chkN_sound [] sk_nil 2 4985874877823 798342346508784 49 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 234336119257681 37538722418131781 49 NB :=
  (chkN_sound [] sk_nil 2 234336119257681 37538722418131781 49 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 369272988291529 58894380187241753 61 NB :=
  (chkN_sound [] sk_nil 2 369272988291529 58894380187241753 61 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 6471029096749 1031192197573846 63 NB :=
  (chkN_sound [] sk_nil 2 6471029096749 1031192197573846 63 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 394732774901689 62919356184223539 63 NB :=
  (chkN_sound [] sk_nil 2 394732774901689 62919356184223539 63 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 534761601257569 85040092035404429 73 NB :=
  (chkN_sound [] sk_nil 2 534761601257569 85040092035404429 73 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 7744018427257 1230777784201042 75 NB :=
  (chkN_sound [] sk_nil 2 7744018427257 1230777784201042 75 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 565313345189761 89863410378894999 75 NB :=
  (chkN_sound [] sk_nil 2 565313345189761 89863410378894999 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 3 106082444209 16632132218933 25 NB :=
  (good_split (chkN_sound [(2, 3288555770479, 532228231005856, 33), (2, 4985874877823, 798342346508784, 49), (2, 234336119257681, 37538722418131781, 49), (2, 369272988291529, 58894380187241753, 61), (2, 6471029096749, 1031192197573846, 63), (2, 394732774901689, 62919356184223539, 63), (2, 534761601257569, 85040092035404429, 73), (2, 7744018427257, 1230777784201042, 75), (2, 565313345189761, 89863410378894999, 75)] (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil))))))))) 3 106082444209 16632132218933 25 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 106082444209 16632132218933 77 NB (by decide +kernel) rfl (by decide)))

private theorem near128 : Good 2 148833669225227 23719285267883040 63 NB :=
  (chkN_sound [] sk_nil 2 148833669225227 23719285267883040 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near129 : Good 3 2439896216807 382569117223920 25 NB :=
  (good_split (chkN_sound [(2, 148833669225227, 23719285267883040, 63)] (sk_cons near128 sk_nil) 3 2439896216807 382569117223920 25 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2439896216807 382569117223920 83 NB (by decide +kernel) rfl (by decide)))

private theorem near130 : Good 2 250065799487 39700568768520 45 NB :=
  (chkN_sound [] sk_nil 2 250065799487 39700568768520 45 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 10752829377941 1708026742700190 45 NB :=
  (chkN_sound [] sk_nil 2 10752829377941 1708026742700190 45 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 462371663251463 73446052221762000 45 NB :=
  (chkN_sound [] sk_nil 2 462371663251463 73446052221762000 45 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 273327734323 43309711383840 49 NB :=
  (chkN_sound [] sk_nil 2 273327734323 43309711383840 49 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 12846403513181 2036458720694310 49 NB :=
  (chkN_sound [] sk_nil 2 12846403513181 2036458720694310 49 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 16335693738581 2583243826915290 55 NB :=
  (chkN_sound [] sk_nil 2 16335693738581 2583243826915290 55 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 343113538831 54137139229800 61 NB :=
  (chkN_sound [] sk_nil 2 343113538831 54137139229800 61 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 20243698791029 3194993500212030 61 NB :=
  (chkN_sound [] sk_nil 2 20243698791029 3194993500212030 61 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 1194378228670711 188505518798163600 61 NB :=
  (chkN_sound [] sk_nil 2 1194378228670711 188505518798163600 61 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 354744506249 55941710537460 63 NB :=
  (chkN_sound [] sk_nil 2 354744506249 55941710537460 63 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 21639414881189 3413346628438890 63 NB :=
  (chkN_sound [] sk_nil 2 21639414881189 3413346628438890 63 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 1320004307752529 208215046620426120 63 NB :=
  (chkN_sound [] sk_nil 2 1320004307752529 208215046620426120 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near142 : Good 3 5815483709 902285653830 31 NB :=
  (good_split (chkN_sound [(2, 250065799487, 39700568768520, 45), (2, 10752829377941, 1708026742700190, 45), (2, 462371663251463, 73446052221762000, 45), (2, 273327734323, 43309711383840, 49), (2, 12846403513181, 2036458720694310, 49), (2, 16335693738581, 2583243826915290, 55), (2, 343113538831, 54137139229800, 61), (2, 20243698791029, 3194993500212030, 61), (2, 1194378228670711, 188505518798163600, 61), (2, 354744506249, 55941710537460, 63), (2, 21639414881189, 3413346628438890, 63), (2, 1320004307752529, 208215046620426120, 63)] (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 sk_nil)))))))))))) 3 5815483709 902285653830 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5815483709 902285653830 63 NB (by decide +kernel) rfl (by decide)))

private theorem near143 : Good 2 7251908185123 1152639846579364 45 NB :=
  (chkN_sound [] sk_nil 2 7251908185123 1152639846579364 45 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 311832051960289 49589709763062183 45 NB :=
  (chkN_sound [] sk_nil 2 311832051960289 49589709763062183 45 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 7926504295367 1257425287177488 49 NB :=
  (chkN_sound [] sk_nil 2 7926504295367 1257425287177488 49 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 372545701882249 59125184857491467 49 NB :=
  (chkN_sound [] sk_nil 2 372545701882249 59125184857491467 49 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 473735118418849 75000179108107253 55 NB :=
  (chkN_sound [] sk_nil 2 473735118418849 75000179108107253 55 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 9950292626099 1571781608971860 61 NB :=
  (chkN_sound [] sk_nil 2 9950292626099 1571781608971860 61 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 587067264939841 92761311289489271 61 NB :=
  (chkN_sound [] sk_nil 2 587067264939841 92761311289489271 61 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 10287590681221 1624174329270922 63 NB :=
  (chkN_sound [] sk_nil 2 10287590681221 1624174329270922 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 3 168649027561 26196360149531 31 NB :=
  (good_split (chkN_sound [(2, 7251908185123, 1152639846579364, 45), (2, 311832051960289, 49589709763062183, 45), (2, 7926504295367, 1257425287177488, 49), (2, 372545701882249, 59125184857491467, 49), (2, 473735118418849, 75000179108107253, 55), (2, 9950292626099, 1571781608971860, 61), (2, 587067264939841, 92761311289489271, 61), (2, 10287590681221, 1624174329270922, 63)] (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 sk_nil)))))))) 3 168649027561 26196360149531 31 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 168649027561 26196360149531 65 NB (by decide +kernel) rfl (by decide)))

private theorem near152 : Good 2 292177922897 46197025476096 49 NB :=
  (chkN_sound [] sk_nil 2 292177922897 46197025476096 49 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 13732362376159 2172222635407264 49 NB :=
  (chkN_sound [] sk_nil 2 13732362376159 2172222635407264 49 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 17462293306759 2755460082042976 55 NB :=
  (chkN_sound [] sk_nil 2 17462293306759 2755460082042976 55 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 366776541509 57746281845120 61 NB :=
  (chkN_sound [] sk_nil 2 366776541509 57746281845120 61 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 21639815949031 3407993066892832 61 NB :=
  (chkN_sound [] sk_nil 2 21639815949031 3407993066892832 61 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 23131788321271 3640903070334816 63 NB :=
  (chkN_sound [] sk_nil 2 23131788321271 3640903070334816 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 3 6216551551 962438030752 33 NB :=
  (good_split (chkN_sound [(2, 292177922897, 46197025476096, 49), (2, 13732362376159, 2172222635407264, 49), (2, 17462293306759, 2755460082042976, 55), (2, 366776541509, 57746281845120, 61), (2, 21639815949031, 3407993066892832, 61), (2, 23131788321271, 3640903070334816, 63)] (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 sk_nil)))))) 3 6216551551 962438030752 33 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6216551551 962438030752 65 NB (by decide +kernel) rfl (by decide)))

private theorem near159 : Good 3 192713098081 29865655141773 33 NB :=
  (chkN_sound [] sk_nil 3 192713098081 29865655141773 33 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 3 13820998369241 2124702257638884 43 NB :=
  (chkN_sound [] sk_nil 3 13820998369241 2124702257638884 43 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 3 8622958603 1323352292284 45 NB :=
  (chkN_sound [] sk_nil 3 8622958603 1323352292284 45 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 3 370787219929 56934224756673 45 NB :=
  (chkN_sound [] sk_nil 3 370787219929 56934224756673 45 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 3 15943850456947 2448201740725400 45 NB :=
  (chkN_sound [] sk_nil 3 15943850456947 2448201740725400 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 4 200533921 30076188461 19 NB :=
  (good_split (chkN_sound [(3, 3810144499, 601523769220, 21), (3, 72392745481, 11459027803641, 21), (3, 1375462164139, 217751604457640, 21), (3, 4612280183, 721828523064, 25), (3, 106082444209, 16632132218933, 25), (3, 2439896216807, 382569117223920, 25), (3, 5815483709, 902285653830, 31), (3, 168649027561, 26196360149531, 31), (3, 6216551551, 962438030752, 33), (3, 192713098081, 29865655141773, 33)] (sk_cons near87 (sk_cons near97 (sk_cons near104 (sk_cons near117 (sk_cons near127 (sk_cons near129 (sk_cons near142 (sk_cons near151 (sk_cons near158 (sk_cons near159 sk_nil)))))))))) 4 200533921 30076188461 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 13820998369241, 2124702257638884, 43), (3, 8622958603, 1323352292284, 45), (3, 370787219929, 56934224756673, 45), (3, 15943850456947, 2448201740725400, 45)] (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 sk_nil)))) 4 200533921 30076188461 33 NB (by decide +kernel) rfl (by decide)))

private theorem near165 : Good 2 51753192729917 8344343583174720 49 NB :=
  (chkN_sound [] sk_nil 2 51753192729917 8344343583174720 49 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 67169037372871 10778110461600680 63 NB :=
  (chkN_sound [] sk_nil 2 67169037372871 10778110461600680 63 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 78180354974981 12516515374762080 73 NB :=
  (chkN_sound [] sk_nil 2 78180354974981 12516515374762080 73 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 80382618495403 12864196357394360 75 NB :=
  (chkN_sound [] sk_nil 2 80382618495403 12864196357394360 75 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 86989409056669 13907239305291200 81 NB :=
  (chkN_sound [] sk_nil 2 86989409056669 13907239305291200 81 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 91393936097513 14602601270555760 85 NB :=
  (chkN_sound [] sk_nil 2 91393936097513 14602601270555760 85 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 98000726658779 15645644218452600 91 NB :=
  (chkN_sound [] sk_nil 2 98000726658779 15645644218452600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 3 1101131760211 173840491316140 21 NB :=
  (good_split (chkN_sound [(2, 51753192729917, 8344343583174720, 49), (2, 67169037372871, 10778110461600680, 63), (2, 78180354974981, 12516515374762080, 73), (2, 80382618495403, 12864196357394360, 75), (2, 86989409056669, 13907239305291200, 81), (2, 91393936097513, 14602601270555760, 85), (2, 98000726658779, 15645644218452600, 91)] (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 sk_nil))))))) 3 1101131760211 173840491316140 21 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1101131760211 173840491316140 93 NB (by decide +kernel) rfl (by decide)))

private theorem near173 : Good 2 49319111996819 7927126404015984 39 NB :=
  (chkN_sound [] sk_nil 2 49319111996819 7927126404015984 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 3 1332948972887 208608589579368 25 NB :=
  (good_split (chkN_sound [(2, 49319111996819, 7927126404015984, 39)] (sk_cons near173 sk_nil) 3 1332948972887 208608589579368 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1332948972887 208608589579368 45 NB (by decide +kernel) rfl (by decide)))

private theorem near175 : Good 3 1680674791901 260760736974210 31 NB :=
  (chkN_sound [] sk_nil 3 1680674791901 260760736974210 31 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 3 55694085345409 8631180393846351 33 NB :=
  (chkN_sound [] sk_nil 3 55694085345409 8631180393846351 33 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 3 2144309217253 330296933500666 39 NB :=
  (chkN_sound [] sk_nil 3 2144309217253 330296933500666 39 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 3 2376126429929 365065031763894 43 NB :=
  (chkN_sound [] sk_nil 3 2376126429929 365065031763894 43 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 3 97421183627089 14976358326885461 43 NB :=
  (chkN_sound [] sk_nil 3 97421183627089 14976358326885461 43 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 2492035036267 382449080895508 45 NB :=
  (chkN_sound [] sk_nil 3 2492035036267 382449080895508 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 4 57954303169 8692024565807 19 NB :=
  (good_split (chkN_sound [(3, 1101131760211, 173840491316140, 21), (3, 1332948972887, 208608589579368, 25), (3, 1680674791901, 260760736974210, 31), (3, 55694085345409, 8631180393846351, 33), (3, 2144309217253, 330296933500666, 39), (3, 2376126429929, 365065031763894, 43), (3, 97421183627089, 14976358326885461, 43), (3, 2492035036267, 382449080895508, 45)] (sk_cons near172 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 sk_nil)))))))) 4 57954303169 8692024565807 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 57954303169 8692024565807 45 NB (by decide +kernel) rfl (by decide)))

private theorem near182 : Good 4 985223153873 147764417957640 19 NB :=
  (chkN_sound [] sk_nil 4 985223153873 147764417957640 19 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 4 16748793615841 2511995105618801 19 NB :=
  (chkN_sound [] sk_nil 4 16748793615841 2511995105618801 19 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 3463199999 559394592768 33 NB :=
  (chkN_sound [] sk_nil 2 3463199999 559394592768 33 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 3328135199039 538137598242816 33 NB :=
  (chkN_sound [] sk_nil 2 3328135199039 538137598242816 33 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 315683080399169 50632290483318720 43 NB :=
  (chkN_sound [] sk_nil 2 315683080399169 50632290483318720 43 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 246780928961 39454799871168 49 NB :=
  (chkN_sound [] sk_nil 2 246780928961 39454799871168 49 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 545139072074849 87156492007299264 49 NB :=
  (chkN_sound [] sk_nil 2 545139072074849 87156492007299264 49 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 881493993268049 140586716913914304 55 NB :=
  (chkN_sound [] sk_nil 2 881493993268049 140586716913914304 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 3 111716129 17481081024 25 NB :=
  (good_split (chkN_sound [(2, 3463199999, 559394592768, 33), (2, 3328135199039, 538137598242816, 33), (2, 315683080399169, 50632290483318720, 43), (2, 246780928961, 39454799871168, 49), (2, 545139072074849, 87156492007299264, 49), (2, 881493993268049, 140586716913914304, 55)] (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 sk_nil)))))) 3 111716129 17481081024 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 111716129 17481081024 55 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near191 : Good 2 79653599977 12889383741696 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 79653599977 12889383741696 33 1381 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 79653599977 12889383741696 1381 NB (by decide +kernel) rfl (by decide)))

private theorem near192 : Good 2 5675961366103 909104347031496 49 NB :=
  (chkN_sound [] sk_nil 2 5675961366103 909104347031496 49 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 8944328436127 1426290869667048 61 NB :=
  (chkN_sound [] sk_nil 2 8944328436127 1426290869667048 61 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 156737728987 24973180999536 63 NB :=
  (chkN_sound [] sk_nil 2 156737728987 24973180999536 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near195 : Good 3 2569470967 402793241928 25 NB :=
  (good_split (chkN_sound [(2, 79653599977, 12889383741696, 33), (2, 5675961366103, 909104347031496, 49), (2, 8944328436127, 1426290869667048, 61), (2, 156737728987, 24973180999536, 63)] (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 sk_nil)))) 3 2569470967 402793241928 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2569470967 402793241928 63 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near196 : Good 2 1832032799471 296479134167040 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 1832032799471 296479134167040 33 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1832032799471 296479134167040 1413 NB (by decide +kernel) rfl (by decide)))

private theorem near197 : Good 3 59097832241 9264972942720 25 NB :=
  (chkN_sound [(2, 1832032799471, 296479134167040, 33)] (sk_cons near196 sk_nil) 3 59097832241 9264972942720 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 3 1359250141543 213095106060936 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 1359250141543 213095106060936 25 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1359250141543 213095106060936 87 NB (by decide +kernel) rfl (by decide)))

private theorem near199 : Good 2 398035188329387 63290363104148400 43 NB :=
  (chkN_sound [] sk_nil 2 398035188329387 63290363104148400 43 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 311158562603 49318499838960 49 NB :=
  (chkN_sound [] sk_nil 2 311158562603 49318499838960 49 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 687349264790027 108945615009124080 49 NB :=
  (chkN_sound [] sk_nil 2 687349264790027 108945615009124080 49 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 1111448948033627 175733396142392880 55 NB :=
  (chkN_sound [] sk_nil 2 1111448948033627 175733396142392880 55 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 490331804627 77375634882480 61 NB :=
  (chkN_sound [] sk_nil 2 490331804627 77375634882480 61 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 8592427487 1354783779360 63 NB :=
  (chkN_sound [] sk_nil 2 8592427487 1354783779360 63 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 31972422679127 5042505226777920 63 NB :=
  (chkN_sound [] sk_nil 2 31972422679127 5042505226777920 63 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 1950317783426747 307592840684804400 63 NB :=
  (chkN_sound [] sk_nil 2 1950317783426747 307592840684804400 63 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 3 140859467 21851351280 31 NB :=
  (chkN_sound [(2, 398035188329387, 63290363104148400, 43), (2, 311158562603, 49318499838960, 49), (2, 687349264790027, 108945615009124080, 49), (2, 1111448948033627, 175733396142392880, 55), (2, 490331804627, 77375634882480, 61), (2, 8592427487, 1354783779360, 63), (2, 31972422679127, 5042505226777920, 63), (2, 1950317783426747, 307592840684804400, 63)] (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil)))))))) 3 140859467 21851351280 31 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 6866758156783 1093101465349608 43 NB :=
  (chkN_sound [] sk_nil 2 6866758156783 1093101465349608 43 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 191991453521 30452043143808 49 NB :=
  (chkN_sound [] sk_nil 2 191991453521 30452043143808 49 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 9023598315487 1431880445324472 49 NB :=
  (chkN_sound [] sk_nil 2 9023598315487 1431880445324472 49 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 11474553041287 1816337490015048 55 NB :=
  (chkN_sound [] sk_nil 2 11474553041287 1816337490015048 55 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 241010548037 38065053929760 61 NB :=
  (chkN_sound [] sk_nil 2 241010548037 38065053929760 61 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 14219622334183 2246472599421336 61 NB :=
  (chkN_sound [] sk_nil 2 14219622334183 2246472599421336 61 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 249180397123 39333889060752 63 NB :=
  (chkN_sound [] sk_nil 2 249180397123 39333889060752 63 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 15200004224503 2400001650271368 63 NB :=
  (chkN_sound [] sk_nil 2 15200004224503 2400001650271368 63 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 927200257694683 146400735084118944 63 NB :=
  (chkN_sound [] sk_nil 2 927200257694683 146400735084118944 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 3 4084924543 634417565496 31 NB :=
  (good_split (chkN_sound [(2, 6866758156783, 1093101465349608, 43), (2, 191991453521, 30452043143808, 49), (2, 9023598315487, 1431880445324472, 49), (2, 11474553041287, 1816337490015048, 55), (2, 241010548037, 38065053929760, 61), (2, 14219622334183, 2246472599421336, 61), (2, 249180397123, 39333889060752, 63), (2, 15200004224503, 2400001650271368, 63), (2, 927200257694683, 146400735084118944, 63)] (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 sk_nil))))))))) 3 4084924543 634417565496 31 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4084924543 634417565496 67 NB (by decide +kernel) rfl (by decide)))

private theorem near218 : Good 3 150573913 23308108032 33 NB :=
  (chkN_sound [] sk_nil 3 150573913 23308108032 33 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 3 4667791303 723279727368 33 NB :=
  (chkN_sound [] sk_nil 3 4667791303 723279727368 33 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 3 144701530393 22422399926784 33 NB :=
  (chkN_sound [] sk_nil 3 144701530393 22422399926784 33 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 3 4485747442183 695095126108680 33 NB :=
  (chkN_sound [] sk_nil 3 4485747442183 695095126108680 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near222 : Good 4 4857223 728378376 19 NB :=
  (good_split (chkN_sound [(3, 111716129, 17481081024, 25), (3, 2569470967, 402793241928, 25), (3, 59097832241, 9264972942720, 25), (3, 1359250141543, 213095106060936, 25), (3, 140859467, 21851351280, 31), (3, 4084924543, 634417565496, 31), (3, 150573913, 23308108032, 33), (3, 4667791303, 723279727368, 33), (3, 144701530393, 22422399926784, 33), (3, 4485747442183, 695095126108680, 33)] (sk_cons near190 (sk_cons near195 (sk_cons near197 (sk_cons near198 (sk_cons near207 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 sk_nil)))))))))) 4 4857223 728378376 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4857223 728378376 33 NB (by decide +kernel) rfl (by decide)))

private theorem near223 : Good 2 1000864799711 161697835689984 33 NB :=
  (chkN_sound [] sk_nil 2 1000864799711 161697835689984 33 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 3 32285961281 5053057365312 25 NB :=
  (chkN_sound [(2, 1000864799711, 161697835689984, 33)] (sk_cons near223 sk_nil) 3 32285961281 5053057365312 25 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 3 742577109463 116430863459064 25 NB :=
  (chkN_sound [] sk_nil 3 742577109463 116430863459064 25 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 3 40708385963 6316321706640 31 NB :=
  (chkN_sound [] sk_nil 3 40708385963 6316321706640 31 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 3 1180543192927 183383873549448 31 NB :=
  (chkN_sound [] sk_nil 3 1180543192927 183383873549448 31 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 3 51938285539 8000674161744 39 NB :=
  (chkN_sound [] sk_nil 3 51938285539 8000674161744 39 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 3 2359682648407 362767410018024 43 NB :=
  (chkN_sound [] sk_nil 3 2359682648407 362767410018024 43 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 4 1403737447 210544056888 19 NB :=
  (chkN_sound [(3, 32285961281, 5053057365312, 25), (3, 742577109463, 116430863459064, 25), (3, 40708385963, 6316321706640, 31), (3, 1180543192927, 183383873549448, 31), (3, 51938285539, 8000674161744, 39), (3, 2359682648407, 362767410018024, 43)] (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil)))))) 4 1403737447 210544056888 19 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 4 405680122183 60847275146856 19 NB :=
  (chkN_sound [] sk_nil 4 405680122183 60847275146856 19 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 1634026961 263072256480 45 NB :=
  (chkN_sound [] sk_nil 2 1634026961 263072256480 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 3021315850889 486683674488000 45 NB :=
  (chkN_sound [] sk_nil 2 3021315850889 486683674488000 45 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 129916581588227 20927403981898920 45 NB :=
  (chkN_sound [] sk_nil 2 129916581588227 20927403981898920 45 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 83943385043 13494410974440 49 NB :=
  (chkN_sound [] sk_nil 2 83943385043 13494410974440 49 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 185430937559987 29809440830454120 49 NB :=
  (chkN_sound [] sk_nil 2 185430937559987 29809440830454120 49 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 132280182587 21171337731720 61 NB :=
  (chkN_sound [] sk_nil 2 132280182587 21171337731720 61 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 460467315585347 73697785379012520 61 NB :=
  (chkN_sound [] sk_nil 2 460467315585347 73697785379012520 61 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 2318038247 370692725040 63 NB :=
  (chkN_sound [] sk_nil 2 2318038247 370692725040 63 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 8625420317087 1379718322598880 63 NB :=
  (chkN_sound [] sk_nil 2 8625420317087 1379718322598880 63 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 526150639342307 84162823657446600 63 NB :=
  (chkN_sound [] sk_nil 2 526150639342307 84162823657446600 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 38000627 5978914920 21 NB :=
  (good_split (chkN_sound [(2, 1634026961, 263072256480, 45), (2, 3021315850889, 486683674488000, 45), (2, 129916581588227, 20927403981898920, 45), (2, 83943385043, 13494410974440, 49), (2, 185430937559987, 29809440830454120, 49), (2, 132280182587, 21171337731720, 61), (2, 460467315585347, 73697785379012520, 61), (2, 2318038247, 370692725040, 63), (2, 8625420317087, 1379718322598880, 63), (2, 526150639342307, 84162823657446600, 63)] (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil)))))))))) 3 38000627 5978914920 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38000627 5978914920 63 NB (by decide +kernel) rfl (by decide)))

private theorem near243 : Good 2 30303562000523 4884976772747280 49 NB :=
  (chkN_sound [] sk_nil 2 30303562000523 4884976772747280 49 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 47753145913907 7664024258882640 61 NB :=
  (chkN_sound [] sk_nil 2 47753145913907 7664024258882640 61 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 836811807167 134190766464480 63 NB :=
  (chkN_sound [] sk_nil 2 836811807167 134190766464480 63 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 69153579015227 11066409498917520 73 NB :=
  (chkN_sound [] sk_nil 2 69153579015227 11066409498917520 73 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 1001430523331 160163172876960 75 NB :=
  (chkN_sound [] sk_nil 2 1001430523331 160163172876960 75 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 1083739881413 173149376083200 81 NB :=
  (chkN_sound [] sk_nil 2 1083739881413 173149376083200 81 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 108662070894587 17338745647531440 91 NB :=
  (chkN_sound [] sk_nil 2 108662070894587 17338745647531440 91 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 139939626965747 22299475272315120 103 NB :=
  (chkN_sound [] sk_nil 2 139939626965747 22299475272315120 103 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 1412977313741 225094188908160 105 NB :=
  (chkN_sound [] sk_nil 2 1412977313741 225094188908160 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 3 13718226347 2164367201040 21 NB :=
  (good_split (chkN_sound [(2, 30303562000523, 4884976772747280, 49), (2, 47753145913907, 7664024258882640, 61), (2, 836811807167, 134190766464480, 63), (2, 69153579015227, 11066409498917520, 73), (2, 1001430523331, 160163172876960, 75), (2, 1083739881413, 173149376083200, 81), (2, 108662070894587, 17338745647531440, 91), (2, 139939626965747, 22299475272315120, 103), (2, 1412977313741, 225094188908160, 105)] (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 sk_nil))))))))) 3 13718226347 2164367201040 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13718226347 2164367201040 105 NB (by decide +kernel) rfl (by decide)))

private theorem near253 : Good 3 260646300593 41123275765506 21 NB :=
  (chkN_sound [] sk_nil 3 260646300593 41123275765506 21 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 3 559691234753 87459866395506 25 NB :=
  (chkN_sound [] sk_nil 3 559691234753 87459866395506 25 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 3 62001023 9566263872 33 NB :=
  (chkN_sound [] sk_nil 3 62001023 9566263872 33 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 4 2000033 298945746 19 NB :=
  (chkN_sound [(3, 38000627, 5978914920, 21), (3, 13718226347, 2164367201040, 21), (3, 260646300593, 41123275765506, 21), (3, 559691234753, 87459866395506, 25), (3, 62001023, 9566263872, 33)] (sk_cons near242 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 sk_nil))))) 4 2000033 298945746 19 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 26486437019 4282896054360 43 NB :=
  (chkN_sound [] sk_nil 2 26486437019 4282896054360 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near258 : Good 2 1085943917779 175700711944340 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 1085943917779 175700711944340 43 1153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1085943917779 175700711944340 1153 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near259 : Good 2 27778458337 4486843485520 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 27778458337 4486843485520 45 663 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27778458337 4486843485520 663 NB (by decide +kernel) rfl (by decide)))

private theorem near260 : Good 2 1194473708491 193036243592940 45 NB :=
  (chkN_sound [] sk_nil 2 1194473708491 193036243592940 45 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 30362500973 4894738347840 49 NB :=
  (chkN_sound [] sk_nil 2 30362500973 4894738347840 49 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 1427037545731 230154676064060 49 NB :=
  (chkN_sound [] sk_nil 2 1427037545731 230154676064060 49 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 38114628881 6118422934800 61 NB :=
  (chkN_sound [] sk_nil 2 38114628881 6118422934800 61 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 2248763103979 361088926868780 61 NB :=
  (chkN_sound [] sk_nil 2 2248763103979 361088926868780 61 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 132677023134761 21304348658973600 61 NB :=
  (chkN_sound [] sk_nil 2 132677023134761 21304348658973600 61 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 39406650199 6322370365960 63 NB :=
  (chkN_sound [] sk_nil 2 39406650199 6322370365960 63 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 2403805662139 385766566039140 63 NB :=
  (chkN_sound [] sk_nil 2 2403805662139 385766566039140 63 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 146632145390479 23531862502103120 63 NB :=
  (chkN_sound [] sk_nil 2 146632145390479 23531862502103120 63 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 251309128532203 40220472899063600 75 NB :=
  (chkN_sound [] sk_nil 2 251309128532203 40220472899063600 75 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 51034842061 8157897246400 81 NB :=
  (chkN_sound [] sk_nil 2 51034842061 8157897246400 81 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 318508449302701 50921594612028800 81 NB :=
  (chkN_sound [] sk_nil 2 318508449302701 50921594612028800 81 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 369380496677633 59018307629080800 85 NB :=
  (chkN_sound [] sk_nil 2 369380496677633 59018307629080800 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 3 646010659 101973715580 21 NB :=
  (good_split (chkN_sound [(2, 26486437019, 4282896054360, 43), (2, 1085943917779, 175700711944340, 43), (2, 27778458337, 4486843485520, 45), (2, 1194473708491, 193036243592940, 45), (2, 30362500973, 4894738347840, 49), (2, 1427037545731, 230154676064060, 49), (2, 38114628881, 6118422934800, 61), (2, 2248763103979, 361088926868780, 61), (2, 132677023134761, 21304348658973600, 61), (2, 39406650199, 6322370365960, 63), (2, 2403805662139, 385766566039140, 63), (2, 146632145390479, 23531862502103120, 63)] (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 sk_nil)))))))))))) 3 646010659 101973715580 21 63 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 251309128532203, 40220472899063600, 75), (2, 51034842061, 8157897246400, 81), (2, 318508449302701, 50921594612028800, 81), (2, 369380496677633, 59018307629080800, 85)] (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 sk_nil)))) 3 646010659 101973715580 63 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 646010659 101973715580 87 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near274 : Good 2 527790708403 85474368399156 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 527790708403 85474368399156 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 527790708403 85474368399156 1765 3255 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 527790708403 85474368399156 3255 3933 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 527790708403 85474368399156 3933 4635 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 527790708403 85474368399156 4635 NB (by decide +kernel) rfl (by decide))))))

private theorem near275 : Good 2 576887518487 93244765526352 49 NB :=
  (chkN_sound [] sk_nil 2 576887518487 93244765526352 49 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 724177948739 116555956907940 61 NB :=
  (chkN_sound [] sk_nil 2 724177948739 116555956907940 61 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 42726498975601 6878744056850259 61 NB :=
  (chkN_sound [] sk_nil 2 42726498975601 6878744056850259 61 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 748726353781 120441155471538 63 NB :=
  (chkN_sound [] sk_nil 2 748726353781 120441155471538 63 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 45672307580641 7348853083045617 63 NB :=
  (chkN_sound [] sk_nil 2 45672307580641 7348853083045617 63 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 61874254908361 9932510127838287 73 NB :=
  (chkN_sound [] sk_nil 2 61874254908361 9932510127838287 73 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 896016784033 143752346853126 75 NB :=
  (chkN_sound [] sk_nil 2 896016784033 143752346853126 75 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 969661999159 155407942543920 81 NB :=
  (chkN_sound [] sk_nil 2 969661999159 155407942543920 81 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 97223958168841 15562162846491789 91 NB :=
  (chkN_sound [] sk_nil 2 97223958168841 15562162846491789 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near284 : Good 3 12274202521 1942599281799 21 NB :=
  (good_split (chkN_sound [(2, 527790708403, 85474368399156, 45), (2, 576887518487, 93244765526352, 49), (2, 724177948739, 116555956907940, 61), (2, 42726498975601, 6878744056850259, 61), (2, 748726353781, 120441155471538, 63), (2, 45672307580641, 7348853083045617, 63), (2, 61874254908361, 9932510127838287, 73), (2, 896016784033, 143752346853126, 75), (2, 969661999159, 155407942543920, 81), (2, 97223958168841, 15562162846491789, 91)] (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 sk_nil)))))))))) 3 12274202521 1942599281799 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12274202521 1942599281799 91 NB (by decide +kernel) rfl (by decide)))

private theorem near285 : Good 2 10028023459657 1624237341758240 45 NB :=
  (chkN_sound [] sk_nil 2 10028023459657 1624237341758240 45 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 10960862851253 1771895281918080 49 NB :=
  (chkN_sound [] sk_nil 2 10960862851253 1771895281918080 49 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 17024318896627 2731671892957040 75 NB :=
  (chkN_sound [] sk_nil 2 17024318896627 2731671892957040 75 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 18423577984021 2953158803196800 81 NB :=
  (chkN_sound [] sk_nil 2 18423577984021 2953158803196800 81 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 19356417375617 3100816743356640 85 NB :=
  (chkN_sound [] sk_nil 2 19356417375617 3100816743356640 85 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 20755676463011 3322303653596400 91 NB :=
  (chkN_sound [] sk_nil 2 20755676463011 3322303653596400 91 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 24020614333597 3839106444155840 105 NB :=
  (chkN_sound [] sk_nil 2 24020614333597 3839106444155840 105 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 25419873420991 4060593354395600 111 NB :=
  (chkN_sound [] sk_nil 2 25419873420991 4060593354395600 111 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 3 233209847899 36914485039960 21 NB :=
  (chkN_sound [(2, 10028023459657, 1624237341758240, 45), (2, 10960862851253, 1771895281918080, 49), (2, 17024318896627, 2731671892957040, 75), (2, 18423577984021, 2953158803196800, 81), (2, 19356417375617, 3100816743356640, 85), (2, 20755676463011, 3322303653596400, 91), (2, 24020614333597, 3839106444155840, 105), (2, 25419873420991, 4060593354395600, 111)] (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 sk_nil)))))))) 3 233209847899 36914485039960 21 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 350047981696399 56110425155601520 81 NB :=
  (chkN_sound [] sk_nil 2 350047981696399 56110425155601520 81 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 394357852797209 63124228300051710 91 NB :=
  (chkN_sound [] sk_nil 2 394357852797209 63124228300051710 91 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 456391672338343 72943552702281976 105 NB :=
  (chkN_sound [] sk_nil 2 456391672338343 72943552702281976 105 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 482977594998829 77151834588952090 111 NB :=
  (chkN_sound [] sk_nil 2 482977594998829 77151834588952090 111 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 3 4430987110081 701380314445019 21 NB :=
  (chkN_sound [(2, 350047981696399, 56110425155601520, 81), (2, 394357852797209, 63124228300051710, 91), (2, 456391672338343, 72943552702281976, 105), (2, 482977594998829, 77151834588952090, 111)] (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil)))) 3 4430987110081 701380314445019 21 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 24242399993 3915790678272 33 NB :=
  (chkN_sound [] sk_nil 2 24242399993 3915790678272 33 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 751514399783 121511879485128 33 NB :=
  (chkN_sound [] sk_nil 2 751514399783 121511879485128 33 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 23296946393273 3766990632497664 33 NB :=
  (chkN_sound [] sk_nil 2 23296946393273 3766990632497664 33 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 1314563689943 210840854333208 43 NB :=
  (chkN_sound [] sk_nil 2 1314563689943 210840854333208 43 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 33626554829 5384212182624 45 NB :=
  (chkN_sound [] sk_nil 2 33626554829 5384212182624 45 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 62175499878821 9960792537854400 45 NB :=
  (chkN_sound [] sk_nil 2 62175499878821 9960792537854400 45 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 36754606441 5873686017408 49 NB :=
  (chkN_sound [] sk_nil 2 36754606441 5873686017408 49 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 1727466502727 276185611276872 49 NB :=
  (chkN_sound [] sk_nil 2 1727466502727 276185611276872 49 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 2196674244527 350340897246648 55 NB :=
  (chkN_sound [] sk_nil 2 2196674244527 350340897246648 55 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 46138761277 7342107521760 61 NB :=
  (chkN_sound [] sk_nil 2 46138761277 7342107521760 61 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 2722186915343 433306712242536 61 NB :=
  (chkN_sound [] sk_nil 2 2722186915343 433306712242536 61 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 160609028005237 25565218390768320 61 NB :=
  (chkN_sound [] sk_nil 2 160609028005237 25565218390768320 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near311 : Good 3 782012903 122368458696 25 NB :=
  (good_split (chkN_sound [(2, 24242399993, 3915790678272, 33), (2, 751514399783, 121511879485128, 33), (2, 23296946393273, 3766990632497664, 33), (2, 1314563689943, 210840854333208, 43), (2, 33626554829, 5384212182624, 45), (2, 62175499878821, 9960792537854400, 45), (2, 36754606441, 5873686017408, 49), (2, 1727466502727, 276185611276872, 49), (2, 2196674244527, 350340897246648, 55), (2, 46138761277, 7342107521760, 61), (2, 2722186915343, 433306712242536, 61), (2, 160609028005237, 25565218390768320, 61)] (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 sk_nil)))))))))))) 3 782012903 122368458696 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 782012903 122368458696 61 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near312 : Good 2 557575199839 90226343545184 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 557575199839 90226343545184 33 1273 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 557575199839 90226343545184 1273 NB (by decide +kernel) rfl (by decide)))

private theorem near313 : Good 2 30234964868689 4858124685261001 43 NB :=
  (chkN_sound [] sk_nil 2 30234964868689 4858124685261001 43 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 773410761067 124061222374628 45 NB :=
  (chkN_sound [] sk_nil 2 773410761067 124061222374628 45 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 33256662725881 5337452135344791 45 NB :=
  (chkN_sound [] sk_nil 2 33256662725881 5337452135344791 45 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 1430036497212883 229513261393061800 45 NB :=
  (chkN_sound [] sk_nil 2 1430036497212883 229513261393061800 45 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 845355948143 135339515317776 49 NB :=
  (chkN_sound [] sk_nil 2 845355948143 135339515317776 49 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 39731729562721 6363776793171259 49 NB :=
  (chkN_sound [] sk_nil 2 39731729562721 6363776793171259 49 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 1061191509371 169174394147220 61 NB :=
  (chkN_sound [] sk_nil 2 1061191509371 169174394147220 61 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 62610299052889 9984108827921767 61 NB :=
  (chkN_sound [] sk_nil 2 62610299052889 9984108827921767 61 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 1097164102909 174813540618794 63 NB :=
  (chkN_sound [] sk_nil 2 1097164102909 174813540618794 63 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 66927010277449 10666445550982221 63 NB :=
  (chkN_sound [] sk_nil 2 66927010277449 10666445550982221 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near323 : Good 3 17986296769 2819573235787 25 NB :=
  (good_split (chkN_sound [(2, 557575199839, 90226343545184, 33), (2, 30234964868689, 4858124685261001, 43), (2, 773410761067, 124061222374628, 45), (2, 33256662725881, 5337452135344791, 45), (2, 1430036497212883, 229513261393061800, 45), (2, 845355948143, 135339515317776, 49), (2, 39731729562721, 6363776793171259, 49), (2, 1061191509371, 169174394147220, 61), (2, 62610299052889, 9984108827921767, 61), (2, 1097164102909, 174813540618794, 63), (2, 66927010277449, 10666445550982221, 63)] (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 sk_nil))))))))))) 3 17986296769 2819573235787 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17986296769 2819573235787 63 NB (by decide +kernel) rfl (by decide)))

private theorem near324 : Good 2 12824229596297 2075369059484160 33 NB :=
  (chkN_sound [] sk_nil 2 12824229596297 2075369059484160 33 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 1440036878216447 229652557488544080 61 NB :=
  (chkN_sound [] sk_nil 2 1440036878216447 229652557488544080 61 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 25234774366907 4021027552750560 63 NB :=
  (chkN_sound [] sk_nil 2 25234774366907 4021027552750560 63 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 1539321236381327 245347536000893040 63 NB :=
  (chkN_sound [] sk_nil 2 1539321236381327 245347536000893040 63 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 2085385206288167 331605062535703440 73 NB :=
  (chkN_sound [] sk_nil 2 2085385206288167 331605062535703440 73 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 30198992275151 4799290950057120 75 NB :=
  (chkN_sound [] sk_nil 2 30198992275151 4799290950057120 75 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 32681101229273 5188422648710400 81 NB :=
  (chkN_sound [] sk_nil 2 32681101229273 5188422648710400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near331 : Good 3 413684825687 64855283108880 25 NB :=
  (good_split (chkN_sound [(2, 12824229596297, 2075369059484160, 33), (2, 1440036878216447, 229652557488544080, 61), (2, 25234774366907, 4021027552750560, 63), (2, 1539321236381327, 245347536000893040, 63), (2, 2085385206288167, 331605062535703440, 73), (2, 30198992275151, 4799290950057120, 75), (2, 32681101229273, 5188422648710400, 81)] (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 sk_nil))))))) 3 413684825687 64855283108880 25 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 413684825687 64855283108880 83 NB (by decide +kernel) rfl (by decide)))

private theorem near332 : Good 3 9514750990801 1491676610190019 25 NB :=
  (chkN_sound [] sk_nil 3 9514750990801 1491676610190019 25 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 83801760706237 13281056717139200 45 NB :=
  (chkN_sound [] sk_nil 2 83801760706237 13281056717139200 45 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 49538817377 7831581356544 49 NB :=
  (chkN_sound [] sk_nil 2 49538817377 7831581356544 49 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 2328324416719 368247481702496 49 NB :=
  (chkN_sound [] sk_nil 2 2328324416719 368247481702496 49 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 2960734851319 467121196328864 55 NB :=
  (chkN_sound [] sk_nil 2 2960734851319 467121196328864 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near337 : Good 3 1054017391 163157944928 33 NB :=
  (good_split (chkN_sound [(2, 83801760706237, 13281056717139200, 45), (2, 49538817377, 7831581356544, 49), (2, 2328324416719, 368247481702496, 49), (2, 2960734851319, 467121196328864, 55)] (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 sk_nil)))) 3 1054017391 163157944928 33 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1054017391 163157944928 55 NB (by decide +kernel) rfl (by decide)))

private theorem near338 : Good 3 32674539121 5062994978547 33 NB :=
  (chkN_sound [] sk_nil 3 32674539121 5062994978547 33 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 3 1258020757 193750059602 39 NB :=
  (chkN_sound [] sk_nil 3 1258020757 193750059602 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near340 : Good 4 34000561 5098685779 19 NB :=
  (good_split (chkN_sound [(3, 646010659, 101973715580, 21), (3, 12274202521, 1942599281799, 21), (3, 233209847899, 36914485039960, 21), (3, 4430987110081, 701380314445019, 21), (3, 782012903, 122368458696, 25), (3, 17986296769, 2819573235787, 25), (3, 413684825687, 64855283108880, 25), (3, 9514750990801, 1491676610190019, 25), (3, 1054017391, 163157944928, 33), (3, 32674539121, 5062994978547, 33)] (sk_cons near273 (sk_cons near284 (sk_cons near293 (sk_cons near298 (sk_cons near311 (sk_cons near323 (sk_cons near331 (sk_cons near332 (sk_cons near337 (sk_cons near338 sk_nil)))))))))) 4 34000561 5098685779 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 1258020757, 193750059602, 39)] (sk_cons near339 sk_nil) 4 34000561 5098685779 33 NB (by decide +kernel) rfl (by decide)))

private theorem near341 : Good 2 472233791729 76290954379200 45 NB :=
  (chkN_sound [] sk_nil 2 472233791729 76290954379200 45 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 38228972767643 6139687942198800 61 NB :=
  (chkN_sound [] sk_nil 2 38228972767643 6139687942198800 61 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 669913053383 107500890261600 63 NB :=
  (chkN_sound [] sk_nil 2 669913053383 107500890261600 63 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 801699227819 128307514183200 75 NB :=
  (chkN_sound [] sk_nil 2 801699227819 128307514183200 75 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 867592315037 138710826144000 81 NB :=
  (chkN_sound [] sk_nil 2 867592315037 138710826144000 81 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 86989857308963 13890155352994800 91 NB :=
  (chkN_sound [] sk_nil 2 86989857308963 13890155352994800 91 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 112029230451803 17864220522020400 103 NB :=
  (chkN_sound [] sk_nil 2 112029230451803 17864220522020400 103 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 1131164663909 180324073987200 105 NB :=
  (chkN_sound [] sk_nil 2 1131164663909 180324073987200 105 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 1197057751127 190727385948000 111 NB :=
  (chkN_sound [] sk_nil 2 1197057751127 190727385948000 111 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 140231471781107 22337644665164400 115 NB :=
  (chkN_sound [] sk_nil 2 140231471781107 22337644665164400 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near351 : Good 3 10982181203 1733885326800 21 NB :=
  (good_split (chkN_sound [(2, 472233791729, 76290954379200, 45), (2, 38228972767643, 6139687942198800, 61), (2, 669913053383, 107500890261600, 63), (2, 801699227819, 128307514183200, 75), (2, 867592315037, 138710826144000, 81), (2, 86989857308963, 13890155352994800, 91), (2, 112029230451803, 17864220522020400, 103), (2, 1131164663909, 180324073987200, 105), (2, 1197057751127, 190727385948000, 111), (2, 140231471781107, 22337644665164400, 115)] (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 sk_nil)))))))))) 3 10982181203 1733885326800 21 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10982181203 1733885326800 115 NB (by decide +kernel) rfl (by decide)))

private theorem near352 : Good 3 21386352869 3294382120920 39 NB :=
  (chkN_sound [] sk_nil 3 21386352869 3294382120920 39 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 3 29277917077661 4513303505660400 39 NB :=
  (chkN_sound [] sk_nil 3 29277917077661 4513303505660400 39 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 3 971634031697 149374220903820 43 NB :=
  (chkN_sound [] sk_nil 3 971634031697 149374220903820 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near355 : Good 4 578009537 86694266340 19 NB :=
  (good_split (chkN_sound [(3, 10982181203, 1733885326800, 21), (3, 21386352869, 3294382120920, 39), (3, 29277917077661, 4513303505660400, 39), (3, 971634031697, 149374220903820, 43)] (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 sk_nil)))) 4 578009537 86694266340 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 578009537 86694266340 43 NB (by decide +kernel) rfl (by decide)))

private theorem near356 : Good 2 7654580298491 1238008074136680 43 NB :=
  (chkN_sound [] sk_nil 2 7654580298491 1238008074136680 43 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 8027974459393 1296960839571760 45 NB :=
  (chkN_sound [] sk_nil 2 8027974459393 1296960839571760 45 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 11388521907511 1827535728487480 63 NB :=
  (chkN_sound [] sk_nil 2 11388521907511 1827535728487480 63 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 694699836358171 111509155820453820 63 NB :=
  (chkN_sound [] sk_nil 2 694699836358171 111509155820453820 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near360 : Good 3 186697080451 29476382717540 21 NB :=
  (good_split (chkN_sound [(2, 7654580298491, 1238008074136680, 43), (2, 8027974459393, 1296960839571760, 45), (2, 11388521907511, 1827535728487480, 63), (2, 694699836358171, 111509155820453820, 63)] (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 sk_nil)))) 3 186697080451 29476382717540 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 186697080451 29476382717540 63 NB (by decide +kernel) rfl (by decide)))

private theorem near361 : Good 2 386649653614021 61767759984605070 111 NB :=
  (chkN_sound [] sk_nil 2 386649653614021 61767759984605070 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near362 : Good 3 3547244528569 561525090769137 21 NB :=
  (good_split (chkN_sound [(2, 386649653614021, 61767759984605070, 111)] (sk_cons near361 sk_nil) 3 3547244528569 561525090769137 21 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3547244528569 561525090769137 111 NB (by decide +kernel) rfl (by decide)))

private theorem near363 : Good 2 7006053597977 1131893096353536 33 NB :=
  (chkN_sound [] sk_nil 2 7006053597977 1131893096353536 33 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 499237819288103 79833834952185336 49 NB :=
  (chkN_sound [] sk_nil 2 499237819288103 79833834952185336 49 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 634838856668303 101269060464380424 55 NB :=
  (chkN_sound [] sk_nil 2 634838856668303 101269060464380424 55 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 13334102009053 2122299555662880 61 NB :=
  (chkN_sound [] sk_nil 2 13334102009053 2122299555662880 61 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 786712018534127 125251045443370968 61 NB :=
  (chkN_sound [] sk_nil 2 786712018534127 125251045443370968 61 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 13786105466987 2193042874184976 63 NB :=
  (chkN_sound [] sk_nil 2 13786105466987 2193042874184976 63 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 840952433486207 133810986984544584 63 NB :=
  (chkN_sound [] sk_nil 2 840952433486207 133810986984544584 63 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 16498126214591 2617502785317552 75 NB :=
  (chkN_sound [] sk_nil 2 16498126214591 2617502785317552 75 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 1204363213665143 191113074987442344 75 NB :=
  (chkN_sound [] sk_nil 2 1204363213665143 191113074987442344 75 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 17854136588393 2829732740883840 81 NB :=
  (chkN_sound [] sk_nil 2 17854136588393 2829732740883840 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near373 : Good 3 226001728967 35371659261048 25 NB :=
  (good_split (chkN_sound [(2, 7006053597977, 1131893096353536, 33), (2, 499237819288103, 79833834952185336, 49), (2, 634838856668303, 101269060464380424, 55), (2, 13334102009053, 2122299555662880, 61), (2, 786712018534127, 125251045443370968, 61), (2, 13786105466987, 2193042874184976, 63), (2, 840952433486207, 133810986984544584, 63), (2, 16498126214591, 2617502785317552, 75), (2, 1204363213665143, 191113074987442344, 75), (2, 17854136588393, 2829732740883840, 81)] (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 sk_nil)))))))))) 3 226001728967 35371659261048 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 226001728967 35371659261048 81 NB (by decide +kernel) rfl (by decide)))

private theorem near374 : Good 3 5198039766241 815021982139981 25 NB :=
  (chkN_sound [] sk_nil 3 5198039766241 815021982139981 25 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 3 304611025999 47162212348064 33 NB :=
  (chkN_sound [] sk_nil 3 304611025999 47162212348064 33 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 4 9826162129 1473819135877 19 NB :=
  (chkN_sound [(3, 186697080451, 29476382717540, 21), (3, 3547244528569, 561525090769137, 21), (3, 226001728967, 35371659261048, 25), (3, 5198039766241, 815021982139981, 25), (3, 304611025999, 47162212348064, 33)] (sk_cons near360 (sk_cons near362 (sk_cons near373 (sk_cons near374 (sk_cons near375 sk_nil))))) 4 9826162129 1473819135877 19 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 4 2839760855281 425934029214199 19 NB :=
  (chkN_sound [] sk_nil 4 2839760855281 425934029214199 19 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 4 48275934539777 7240878513249480 19 NB :=
  (chkN_sound [] sk_nil 4 48275934539777 7240878513249480 19 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 21149210956223 3406789267200000 45 NB :=
  (chkN_sound [] sk_nil 2 21149210956223 3406789267200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 587603695301 94460975136000 49 NB :=
  (chkN_sound [] sk_nil 2 587603695301 94460975136000 49 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 925961278109 148199518368000 61 NB :=
  (chkN_sound [] sk_nil 2 925961278109 148199518368000 61 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 16226267729 2594851776000 63 NB :=
  (chkN_sound [] sk_nil 2 16226267729 2594851776000 63 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 1340928124949 213991566624000 73 NB :=
  (chkN_sound [] sk_nil 2 1340928124949 213991566624000 73 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 19418320397 3097081152000 75 NB :=
  (chkN_sound [] sk_nil 2 19418320397 3097081152000 75 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 103480229395613 16507442540160000 75 NB :=
  (chkN_sound [] sk_nil 2 103480229395613 16507442540160000 75 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 21014346731 3348195840000 81 NB :=
  (chkN_sound [] sk_nil 2 21014346731 3348195840000 81 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 131150537948171 20899438433280000 81 NB :=
  (chkN_sound [] sk_nil 2 131150537948171 20899438433280000 81 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 2107020765269 335279960928000 91 NB :=
  (chkN_sound [] sk_nil 2 2107020765269 335279960928000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near389 : Good 3 266004389 41852448000 21 NB :=
  (good_split (chkN_sound [(2, 21149210956223, 3406789267200000, 45), (2, 587603695301, 94460975136000, 49), (2, 925961278109, 148199518368000, 61), (2, 16226267729, 2594851776000, 63), (2, 1340928124949, 213991566624000, 73), (2, 19418320397, 3097081152000, 75), (2, 103480229395613, 16507442540160000, 75), (2, 21014346731, 3348195840000, 81), (2, 131150537948171, 20899438433280000, 81), (2, 2107020765269, 335279960928000, 91)] (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 sk_nil)))))))))) 3 266004389 41852448000 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266004389 41852448000 91 NB (by decide +kernel) rfl (by decide)))

private theorem near390 : Good 2 484075053106589 77464947117888000 73 NB :=
  (chkN_sound [] sk_nil 2 484075053106589 77464947117888000 73 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 7010013663317 1121143377024000 75 NB :=
  (chkN_sound [] sk_nil 2 7010013663317 1121143377024000 75 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 7586179169891 1212046894080000 81 NB :=
  (chkN_sound [] sk_nil 2 7586179169891 1212046894080000 81 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 760634496262109 121371345855936000 91 NB :=
  (chkN_sound [] sk_nil 2 760634496262109 121371345855936000 91 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 979577388760229 156096489371328000 103 NB :=
  (chkN_sound [] sk_nil 2 979577388760229 156096489371328000 103 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 9890841196187 1575660962304000 105 NB :=
  (chkN_sound [] sk_nil 2 9890841196187 1575660962304000 105 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 10467006702761 1666564479360000 111 NB :=
  (chkN_sound [] sk_nil 2 10467006702761 1666564479360000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 3 96027584429 15150586176000 21 NB :=
  (good_split (chkN_sound [(2, 484075053106589, 77464947117888000, 73), (2, 7010013663317, 1121143377024000, 75), (2, 7586179169891, 1212046894080000, 81), (2, 760634496262109, 121371345855936000, 91), (2, 979577388760229, 156096489371328000, 103), (2, 9890841196187, 1575660962304000, 105), (2, 10467006702761, 1666564479360000, 111)] (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 sk_nil))))))) 3 96027584429 15150586176000 21 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 96027584429 15150586176000 113 NB (by decide +kernel) rfl (by decide)))

private theorem near398 : Good 3 1824524104151 287863229966400 21 NB :=
  (chkN_sound [] sk_nil 3 1824524104151 287863229966400 21 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 3917838643271 612219701966400 25 NB :=
  (chkN_sound [] sk_nil 3 3917838643271 612219701966400 25 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 3 11774194271 1822674110400 31 NB :=
  (chkN_sound [] sk_nil 3 11774194271 1822674110400 31 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 434007161 66963916800 33 NB :=
  (chkN_sound [] sk_nil 3 434007161 66963916800 33 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 4 14000231 2092622400 19 NB :=
  (chkN_sound [(3, 266004389, 41852448000, 21), (3, 96027584429, 15150586176000, 21), (3, 1824524104151, 287863229966400, 21), (3, 3917838643271, 612219701966400, 25), (3, 11774194271, 1822674110400, 31), (3, 434007161, 66963916800, 33)] (sk_cons near389 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 sk_nil)))))) 4 14000231 2092622400 19 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 185405059133 29980303584000 43 NB :=
  (chkN_sound [] sk_nil 2 185405059133 29980303584000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near404 : Good 2 7601607424453 1229906263696000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 7601607424453 1229906263696000 43 1131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7601607424453 1229906263696000 1131 NB (by decide +kernel) rfl (by decide)))

private theorem near405 : Good 2 194449208359 31407937088000 45 NB :=
  (chkN_sound [] sk_nil 2 194449208359 31407937088000 45 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 8361315959437 1351255111536000 45 NB :=
  (chkN_sound [] sk_nil 2 8361315959437 1351255111536000 45 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 212537506811 34263204096000 49 NB :=
  (chkN_sound [] sk_nil 2 212537506811 34263204096000 49 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 266802402167 42829005120000 61 NB :=
  (chkN_sound [] sk_nil 2 266802402167 42829005120000 61 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 15741341727853 2527625118832000 61 NB :=
  (chkN_sound [] sk_nil 2 15741341727853 2527625118832000 61 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 275846551393 44256638624000 63 NB :=
  (chkN_sound [] sk_nil 2 275846551393 44256638624000 63 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 16826639634973 2700368772816000 63 NB :=
  (chkN_sound [] sk_nil 2 16826639634973 2700368772816000 63 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 321067297523 51394806144000 73 NB :=
  (chkN_sound [] sk_nil 2 321067297523 51394806144000 73 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 22795778124133 3649745052976000 73 NB :=
  (chkN_sound [] sk_nil 2 22795778124133 3649745052976000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 3 4522074613 713816752000 21 NB :=
  (good_split (chkN_sound [(2, 185405059133, 29980303584000, 43), (2, 7601607424453, 1229906263696000, 43), (2, 194449208359, 31407937088000, 45), (2, 8361315959437, 1351255111536000, 45), (2, 212537506811, 34263204096000, 49), (2, 266802402167, 42829005120000, 61), (2, 15741341727853, 2527625118832000, 61), (2, 275846551393, 44256638624000, 63), (2, 16826639634973, 2700368772816000, 63), (2, 321067297523, 51394806144000, 73), (2, 22795778124133, 3649745052976000, 73)] (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 sk_nil))))))))))) 3 4522074613 713816752000 21 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4522074613 713816752000 73 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near415 : Good 2 3694534958821 598321201526400 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 3694534958821 598321201526400 45 1765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3694534958821 598321201526400 1765 NB (by decide +kernel) rfl (by decide)))

private theorem near416 : Good 2 4038212629409 652714038028800 49 NB :=
  (chkN_sound [] sk_nil 2 4038212629409 652714038028800 49 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 433119784358527 69527643259192800 73 NB :=
  (chkN_sound [] sk_nil 2 433119784358527 69527643259192800 73 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 6272117488231 1006267475294400 75 NB :=
  (chkN_sound [] sk_nil 2 6272117488231 1006267475294400 75 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 457864576640863 73471123905616800 75 NB :=
  (chkN_sound [] sk_nil 2 457864576640863 73471123905616800 75 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 6787633994113 1087856730048000 81 NB :=
  (chkN_sound [] sk_nil 2 6787633994113 1087856730048000 81 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 680567707181887 108935253305181600 91 NB :=
  (chkN_sound [] sk_nil 2 680567707181887 108935253305181600 91 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 876463979417047 140102348621056800 103 NB :=
  (chkN_sound [] sk_nil 2 876463979417047 140102348621056800 103 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 8849700017641 1414213749062400 105 NB :=
  (chkN_sound [] sk_nil 2 8849700017641 1414213749062400 105 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 911519101817023 145677614362552800 105 NB :=
  (chkN_sound [] sk_nil 2 911519101817023 145677614362552800 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near425 : Good 3 85919417647 13598209125600 21 NB :=
  (good_split (chkN_sound [(2, 3694534958821, 598321201526400, 45), (2, 4038212629409, 652714038028800, 49), (2, 433119784358527, 69527643259192800, 73), (2, 6272117488231, 1006267475294400, 75), (2, 457864576640863, 73471123905616800, 75), (2, 6787633994113, 1087856730048000, 81), (2, 680567707181887, 108935253305181600, 91), (2, 876463979417047, 140102348621056800, 103), (2, 8849700017641, 1414213749062400, 105), (2, 911519101817023, 145677614362552800, 105)] (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 sk_nil)))))))))) 3 85919417647 13598209125600 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 85919417647 13598209125600 105 NB (by decide +kernel) rfl (by decide)))

private theorem near426 : Good 2 99580605052873 16020903181888000 63 NB :=
  (chkN_sound [] sk_nil 2 99580605052873 16020903181888000 63 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 119170232276389 19121723152576000 75 NB :=
  (chkN_sound [] sk_nil 2 119170232276389 19121723152576000 75 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 128965045888147 20672133137920000 81 NB :=
  (chkN_sound [] sk_nil 2 128965045888147 20672133137920000 81 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 145289735241077 23256149780160000 91 NB :=
  (chkN_sound [] sk_nil 2 145289735241077 23256149780160000 91 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 168144300335179 26873773079296000 105 NB :=
  (chkN_sound [] sk_nil 2 168144300335179 26873773079296000 105 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 177939113946937 28424183064640000 111 NB :=
  (chkN_sound [] sk_nil 2 177939113946937 28424183064640000 111 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 3 1632468935293 258401664224000 21 NB :=
  (chkN_sound [(2, 99580605052873, 16020903181888000, 63), (2, 119170232276389, 19121723152576000, 75), (2, 128965045888147, 20672133137920000, 81), (2, 145289735241077, 23256149780160000, 91), (2, 168144300335179, 26873773079296000, 105), (2, 177939113946937, 28424183064640000, 111)] (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 sk_nil)))))) 3 1632468935293 258401664224000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near433 : Good 2 158748619309 25697403072000 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 158748619309 25697403072000 31 1535 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 158748619309 25697403072000 1535 2475 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 158748619309 25697403072000 2475 NB (by decide +kernel) rfl (by decide))))

private theorem near434 : Good 2 169696799951 27410563276800 33 NB :=
  (chkN_sound [] sk_nil 2 169696799951 27410563276800 33 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 5260600798481 850584041683200 33 NB :=
  (chkN_sound [] sk_nil 2 5260600798481 850584041683200 33 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 235385883803 37689524505600 45 NB :=
  (chkN_sound [] sk_nil 2 235385883803 37689524505600 45 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 10121593003529 1621506133843200 45 NB :=
  (chkN_sound [] sk_nil 2 10121593003529 1621506133843200 45 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 435228499151747 69725620335360000 45 NB :=
  (chkN_sound [] sk_nil 2 435228499151747 69725620335360000 45 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 257282245087 41115844915200 49 NB :=
  (chkN_sound [] sk_nil 2 257282245087 41115844915200 49 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 12092265519089 1933301291116800 49 NB :=
  (chkN_sound [] sk_nil 2 12092265519089 1933301291116800 49 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 15376719711689 2452388833171200 55 NB :=
  (chkN_sound [] sk_nil 2 15376719711689 2452388833171200 55 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 322971328939 51394806144000 61 NB :=
  (chkN_sound [] sk_nil 2 322971328939 51394806144000 61 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 19055308407401 3033150142598400 61 NB :=
  (chkN_sound [] sk_nil 2 19055308407401 3033150142598400 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near444 : Good 3 5474090321 856580102400 25 NB :=
  (good_split (chkN_sound [(2, 158748619309, 25697403072000, 31), (2, 169696799951, 27410563276800, 33), (2, 5260600798481, 850584041683200, 33), (2, 235385883803, 37689524505600, 45), (2, 10121593003529, 1621506133843200, 45), (2, 435228499151747, 69725620335360000, 45), (2, 257282245087, 41115844915200, 49), (2, 12092265519089, 1933301291116800, 49), (2, 15376719711689, 2452388833171200, 55), (2, 322971328939, 51394806144000, 61), (2, 19055308407401, 3033150142598400, 61)] (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 sk_nil))))))))))) 3 5474090321 856580102400 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5474090321 856580102400 61 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near445 : Good 2 3903026398873 631585062169600 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 3903026398873 631585062169600 33 1261 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3903026398873 631585062169600 1261 NB (by decide +kernel) rfl (by decide)))

private theorem near446 : Good 2 232796639081167 37362203833970400 45 NB :=
  (chkN_sound [] sk_nil 2 232796639081167 37362203833970400 45 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 5917491637001 947377593254400 49 NB :=
  (chkN_sound [] sk_nil 2 5917491637001 947377593254400 49 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 278122106939047 44546483916149600 49 NB :=
  (chkN_sound [] sk_nil 2 278122106939047 44546483916149600 49 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 7428340565597 1184221991568000 61 NB :=
  (chkN_sound [] sk_nil 2 7428340565597 1184221991568000 61 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 7680148720363 1223696057953600 63 NB :=
  (chkN_sound [] sk_nil 2 7680148720363 1223696057953600 63 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 468489071942143 74665196568362400 63 NB :=
  (chkN_sound [] sk_nil 2 468489071942143 74665196568362400 63 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 634682454087703 100915450714786400 73 NB :=
  (chkN_sound [] sk_nil 2 634682454087703 100915450714786400 73 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 9190997648959 1460540456267200 75 NB :=
  (chkN_sound [] sk_nil 2 9190997648959 1460540456267200 75 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 670942828374007 106639190340698400 75 NB :=
  (chkN_sound [] sk_nil 2 670942828374007 106639190340698400 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near455 : Good 3 125904077383 19737033192800 25 NB :=
  (good_split (chkN_sound [(2, 3903026398873, 631585062169600, 33), (2, 232796639081167, 37362203833970400, 45), (2, 5917491637001, 947377593254400, 49), (2, 278122106939047, 44546483916149600, 49), (2, 7428340565597, 1184221991568000, 61), (2, 7680148720363, 1223696057953600, 63), (2, 468489071942143, 74665196568362400, 63), (2, 634682454087703, 100915450714786400, 73), (2, 9190997648959, 1460540456267200, 75), (2, 670942828374007, 106639190340698400, 75)] (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 sk_nil)))))))))) 3 125904077383 19737033192800 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 125904077383 19737033192800 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near456 : Good 3 2895793779809 453987454272000 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 2895793779809 453987454272000 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2895793779809 453987454272000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near457 : Good 2 296790896969 47111905632000 45 NB :=
  (chkN_sound [] sk_nil 2 296790896969 47111905632000 45 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 12762008569667 2026882667304000 45 NB :=
  (chkN_sound [] sk_nil 2 12762008569667 2026882667304000 45 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 548766368495681 87157025419200000 45 NB :=
  (chkN_sound [] sk_nil 2 548766368495681 87157025419200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 324399352501 51394806144000 49 NB :=
  (chkN_sound [] sk_nil 2 324399352501 51394806144000 49 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 15246769567547 2416626613896000 49 NB :=
  (chkN_sound [] sk_nil 2 15246769567547 2416626613896000 49 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 19388037897347 3065486041464000 55 NB :=
  (chkN_sound [] sk_nil 2 19388037897347 3065486041464000 55 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 407224719097 64243507680000 61 NB :=
  (chkN_sound [] sk_nil 2 407224719097 64243507680000 61 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 24026258426723 3791437678248000 61 NB :=
  (chkN_sound [] sk_nil 2 24026258426723 3791437678248000 61 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 421028946863 66384957936000 63 NB :=
  (chkN_sound [] sk_nil 2 421028946863 66384957936000 63 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 25682765758643 4050553159224000 63 NB :=
  (chkN_sound [] sk_nil 2 25682765758643 4050553159224000 63 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 1566648711277223 247084813437792000 63 NB :=
  (chkN_sound [] sk_nil 2 1566648711277223 247084813437792000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near468 : Good 3 6902113883 1070725128000 31 NB :=
  (good_split (chkN_sound [(2, 296790896969, 47111905632000, 45), (2, 12762008569667, 2026882667304000, 45), (2, 548766368495681, 87157025419200000, 45), (2, 324399352501, 51394806144000, 49), (2, 15246769567547, 2416626613896000, 49), (2, 19388037897347, 3065486041464000, 55), (2, 407224719097, 64243507680000, 61), (2, 24026258426723, 3791437678248000, 61), (2, 421028946863, 66384957936000, 63), (2, 25682765758643, 4050553159224000, 63), (2, 1566648711277223, 247084813437792000, 63)] (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 sk_nil))))))))))) 3 6902113883 1070725128000 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6902113883 1070725128000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near469 : Good 2 8606936012101 1367815660182400 45 NB :=
  (chkN_sound [] sk_nil 2 8606936012101 1367815660182400 45 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 370098248520343 58847160107392800 45 NB :=
  (chkN_sound [] sk_nil 2 370098248520343 58847160107392800 45 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 9407581222529 1492162538380800 49 NB :=
  (chkN_sound [] sk_nil 2 9407581222529 1492162538380800 49 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 442156317458863 70162726023447200 49 NB :=
  (chkN_sound [] sk_nil 2 442156317458863 70162726023447200 49 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 562253099023063 89001278070504800 55 NB :=
  (chkN_sound [] sk_nil 2 562253099023063 89001278070504800 55 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 11809516853813 1865203172976000 61 NB :=
  (chkN_sound [] sk_nil 2 11809516853813 1865203172976000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near475 : Good 3 200161302607 31086719549600 31 NB :=
  (good_split (chkN_sound [(2, 8606936012101, 1367815660182400, 45), (2, 370098248520343, 58847160107392800, 45), (2, 9407581222529, 1492162538380800, 49), (2, 442156317458863, 70162726023447200, 49), (2, 562253099023063, 89001278070504800, 55), (2, 11809516853813, 1865203172976000, 61)] (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 sk_nil)))))) 3 200161302607 31086719549600 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 200161302607 31086719549600 61 NB (by decide +kernel) rfl (by decide)))

private theorem near476 : Good 2 346771721639 54821126553600 49 NB :=
  (chkN_sound [] sk_nil 2 346771721639 54821126553600 49 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 16298270917033 2577735054822400 49 NB :=
  (chkN_sound [] sk_nil 2 16298270917033 2577735054822400 49 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 20725143959233 3269851777561600 55 NB :=
  (chkN_sound [] sk_nil 2 20725143959233 3269851777561600 55 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 3 7378121737 1142106803200 33 NB :=
  (chkN_sound [(2, 346771721639, 54821126553600, 49), (2, 16298270917033, 2577735054822400, 49), (2, 20725143959233, 3269851777561600, 55)] (sk_cons near476 (sk_cons near477 (sk_cons near478 sk_nil))) 3 7378121737 1142106803200 33 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 3 228721773847 35441001736800 33 NB :=
  (chkN_sound [] sk_nil 3 228721773847 35441001736800 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near481 : Good 4 238003927 35690837600 19 NB :=
  (good_split (chkN_sound [(3, 4522074613, 713816752000, 21), (3, 85919417647, 13598209125600, 21), (3, 1632468935293, 258401664224000, 21), (3, 5474090321, 856580102400, 25), (3, 125904077383, 19737033192800, 25), (3, 2895793779809, 453987454272000, 25), (3, 6902113883, 1070725128000, 31), (3, 200161302607, 31086719549600, 31), (3, 7378121737, 1142106803200, 33), (3, 228721773847, 35441001736800, 33)] (sk_cons near414 (sk_cons near425 (sk_cons near432 (sk_cons near444 (sk_cons near455 (sk_cons near456 (sk_cons near468 (sk_cons near475 (sk_cons near479 (sk_cons near480 sk_nil)))))))))) 4 238003927 35690837600 19 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 4 238003927 35690837600 33 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 238003927 35690837600 43 NB (by decide +kernel) rfl (by decide))))

private theorem near482 : Good 2 3305636542103 534037236480000 45 NB :=
  (chkN_sound [] sk_nil 2 3305636542103 534037236480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 7918152647363 1262269831680000 105 NB :=
  (chkN_sound [] sk_nil 2 7918152647363 1262269831680000 105 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 8379404257889 1335093091200000 111 NB :=
  (chkN_sound [] sk_nil 2 8379404257889 1335093091200000 111 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 3 76875268421 12137209920000 21 NB :=
  (chkN_sound [(2, 3305636542103, 534037236480000, 45), (2, 7918152647363, 1262269831680000, 105), (2, 8379404257889, 1335093091200000, 111)] (sk_cons near482 (sk_cons near483 (sk_cons near484 sk_nil))) 3 76875268421 12137209920000 21 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 4 4046066759 606860496000 19 NB :=
  (chkN_sound [(3, 76875268421, 12137209920000, 21)] (sk_cons near485 sk_nil) 4 4046066759 606860496000 19 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 61423339468379 9904074901248000 49 NB :=
  (chkN_sound [] sk_nil 2 61423339468379 9904074901248000 49 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 79719653352577 12792763414112000 63 NB :=
  (chkN_sound [] sk_nil 2 79719653352577 12792763414112000 63 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 95402208110461 15268782139424000 75 NB :=
  (chkN_sound [] sk_nil 2 95402208110461 15268782139424000 75 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 103243485489403 16506791502080000 81 NB :=
  (chkN_sound [] sk_nil 2 103243485489403 16506791502080000 81 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 108471003742031 17332131077184000 85 NB :=
  (chkN_sound [] sk_nil 2 108471003742031 17332131077184000 85 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 116312281120973 18570140439840000 91 NB :=
  (chkN_sound [] sk_nil 2 116312281120973 18570140439840000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near493 : Good 3 1306879563157 206334893776000 21 NB :=
  (good_split (chkN_sound [(2, 61423339468379, 9904074901248000, 49), (2, 79719653352577, 12792763414112000, 63), (2, 95402208110461, 15268782139424000, 75), (2, 103243485489403, 16506791502080000, 81), (2, 108471003742031, 17332131077184000, 85), (2, 116312281120973, 18570140439840000, 91)] (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 sk_nil)))))) 3 1306879563157 206334893776000 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1306879563157 206334893776000 103 NB (by decide +kernel) rfl (by decide)))

private theorem near494 : Good 2 68026520419067 10894482391372800 45 NB :=
  (chkN_sound [] sk_nil 2 68026520419067 10894482391372800 45 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 74354568830143 11884889881497600 49 NB :=
  (chkN_sound [] sk_nil 2 74354568830143 11884889881497600 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near496 : Good 3 1582012102769 247601872531200 25 NB :=
  (good_split (chkN_sound [(2, 68026520419067, 10894482391372800, 45), (2, 74354568830143, 11884889881497600, 49)] (sk_cons near494 (sk_cons near495 sk_nil)) 3 1582012102769 247601872531200 25 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1582012102769 247601872531200 57 NB (by decide +kernel) rfl (by decide)))

private theorem near497 : Good 3 2132277181993 330135830041600 33 NB :=
  (chkN_sound [] sk_nil 3 2132277181993 330135830041600 33 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 3 66100592641783 10244527475978400 33 NB :=
  (chkN_sound [] sk_nil 3 66100592641783 10244527475978400 33 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 3 2544975991411 392036298174400 39 NB :=
  (chkN_sound [] sk_nil 3 2544975991411 392036298174400 39 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 3 2820108531023 433303276929600 43 NB :=
  (chkN_sound [] sk_nil 3 2820108531023 433303276929600 43 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 3 2957674800829 453936766307200 45 NB :=
  (chkN_sound [] sk_nil 3 2957674800829 453936766307200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near502 : Good 4 68783134903 10316744688800 19 NB :=
  (good_split (chkN_sound [(3, 1306879563157, 206334893776000, 21), (3, 1582012102769, 247601872531200, 25), (3, 2132277181993, 330135830041600, 33), (3, 66100592641783, 10244527475978400, 33), (3, 2544975991411, 392036298174400, 39), (3, 2820108531023, 433303276929600, 43), (3, 2957674800829, 453936766307200, 45)] (sk_cons near493 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 sk_nil))))))) 4 68783134903 10316744688800 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 68783134903 10316744688800 49 NB (by decide +kernel) rfl (by decide)))

private theorem near503 : Good 4 19878325986967 2981541307685600 19 NB :=
  (chkN_sound [] sk_nil 4 19878325986967 2981541307685600 19 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 4 1666027489 249835900347 19 NB :=
  (chkN_sound [] sk_nil 4 1666027489 249835900347 19 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 4 481481944321 72217223559261 19 NB :=
  (chkN_sound [] sk_nil 4 481481944321 72217223559261 19 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 795087118721 127147758629760 63 NB :=
  (chkN_sound [] sk_nil 2 795087118721 127147758629760 63 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 951497699453 151757002235520 75 NB :=
  (chkN_sound [] sk_nil 2 951497699453 151757002235520 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near508 : Good 3 13034215061 2050770300480 21 NB :=
  (good_split (chkN_sound [(2, 795087118721, 127147758629760, 63), (2, 951497699453, 151757002235520, 75)] (sk_cons near506 (sk_cons near507 sk_nil)) 3 13034215061 2050770300480 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13034215061 2050770300480 75 NB (by decide +kernel) rfl (by decide)))

private theorem near509 : Good 3 21266350889 3281232480768 33 NB :=
  (chkN_sound [] sk_nil 3 21266350889 3281232480768 33 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 3 25382418803 3896463570912 39 NB :=
  (chkN_sound [] sk_nil 3 25382418803 3896463570912 39 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 3 1153185027239 176673861386352 43 NB :=
  (chkN_sound [] sk_nil 3 1153185027239 176673861386352 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near512 : Good 4 686011319 102538515024 19 NB :=
  (good_split (chkN_sound [(3, 13034215061, 2050770300480, 21), (3, 21266350889, 3281232480768, 33), (3, 25382418803, 3896463570912, 39), (3, 1153185027239, 176673861386352, 43)] (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 sk_nil)))) 4 686011319 102538515024 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 686011319 102538515024 49 NB (by decide +kernel) rfl (by decide)))

private theorem near513 : Good 2 9084847897517 1469035125243840 43 NB :=
  (chkN_sound [] sk_nil 2 9084847897517 1469035125243840 43 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 9528011209591 1538989178826880 45 NB :=
  (chkN_sound [] sk_nil 2 9528011209591 1538989178826880 45 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 13516481018257 2168575661074240 63 NB :=
  (chkN_sound [] sk_nil 2 13516481018257 2168575661074240 63 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 15732297578627 2518345928989440 73 NB :=
  (chkN_sound [] sk_nil 2 15732297578627 2518345928989440 73 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 16175460890701 2588299982572480 75 NB :=
  (chkN_sound [] sk_nil 2 16175460890701 2588299982572480 75 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 1180808645021173 188980875754582560 75 NB :=
  (chkN_sound [] sk_nil 2 1180808645021173 188980875754582560 75 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 17504950826923 2798162143321600 81 NB :=
  (chkN_sound [] sk_nil 2 17504950826923 2798162143321600 81 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 18391277451071 2938070250487680 85 NB :=
  (chkN_sound [] sk_nil 2 18391277451071 2938070250487680 85 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 19720767387293 3147932411236800 91 NB :=
  (chkN_sound [] sk_nil 2 19720767387293 3147932411236800 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near522 : Good 3 221581656037 34977026791520 21 NB :=
  (good_split (chkN_sound [(2, 9084847897517, 1469035125243840, 43), (2, 9528011209591, 1538989178826880, 45), (2, 13516481018257, 2168575661074240, 63), (2, 15732297578627, 2518345928989440, 73), (2, 16175460890701, 2588299982572480, 75), (2, 1180808645021173, 188980875754582560, 75), (2, 17504950826923, 2798162143321600, 81), (2, 18391277451071, 2938070250487680, 85), (2, 19720767387293, 3147932411236800, 91)] (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 sk_nil))))))))) 3 221581656037 34977026791520 21 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 221581656037 34977026791520 101 NB (by decide +kernel) rfl (by decide)))

private theorem near523 : Good 3 4210051464703 666312360378456 21 NB :=
  (chkN_sound [] sk_nil 3 4210051464703 666312360378456 21 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 7778682346141 1259172964494720 31 NB :=
  (chkN_sound [] sk_nil 2 7778682346141 1259172964494720 31 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 8315143197599 1343117828794368 33 NB :=
  (chkN_sound [] sk_nil 2 8315143197599 1343117828794368 33 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 753459265872761 120167073244946112 55 NB :=
  (chkN_sound [] sk_nil 2 753459265872761 120167073244946112 55 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 15825595118011 2518345928989440 61 NB :=
  (chkN_sound [] sk_nil 2 15825595118011 2518345928989440 61 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 933710111962649 148624382242526784 61 NB :=
  (chkN_sound [] sk_nil 2 933710111962649 148624382242526784 61 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 16362055969469 2602290793289088 63 NB :=
  (chkN_sound [] sk_nil 2 16362055969469 2602290793289088 63 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 998085414137609 158781710822784192 63 NB :=
  (chkN_sound [] sk_nil 2 998085414137609 158781710822784192 63 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 1352149576099889 214605045582050112 73 NB :=
  (chkN_sound [] sk_nil 2 1352149576099889 214605045582050112 73 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 19580821078217 3105959979086976 75 NB :=
  (chkN_sound [] sk_nil 2 19580821078217 3105959979086976 75 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 1429399938709841 226777050905499072 75 NB :=
  (chkN_sound [] sk_nil 2 1429399938709841 226777050905499072 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near534 : Good 3 268230425729 41972432149824 25 NB :=
  (good_split (chkN_sound [(2, 7778682346141, 1259172964494720, 31), (2, 8315143197599, 1343117828794368, 33), (2, 753459265872761, 120167073244946112, 55), (2, 15825595118011, 2518345928989440, 61), (2, 933710111962649, 148624382242526784, 61), (2, 16362055969469, 2602290793289088, 63), (2, 998085414137609, 158781710822784192, 63), (2, 1352149576099889, 214605045582050112, 73), (2, 19580821078217, 3105959979086976, 75), (2, 1429399938709841, 226777050905499072, 75)] (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 (sk_cons near533 sk_nil)))))))))) 3 268230425729 41972432149824 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 268230425729 41972432149824 75 NB (by decide +kernel) rfl (by decide)))

private theorem near535 : Good 3 6169299791767 967114790785528 25 NB :=
  (chkN_sound [] sk_nil 3 6169299791767 967114790785528 25 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 3 338203580267 52465540187280 31 NB :=
  (chkN_sound [] sk_nil 3 338203580267 52465540187280 31 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 3 9807903827743 1523249516770696 31 NB :=
  (chkN_sound [] sk_nil 3 9807903827743 1523249516770696 31 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 3 361527965113 55963242866432 33 NB :=
  (chkN_sound [] sk_nil 3 361527965113 55963242866432 33 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 4 11662192423 1748851339576 19 NB :=
  (chkN_sound [(3, 221581656037, 34977026791520, 21), (3, 4210051464703, 666312360378456, 21), (3, 268230425729, 41972432149824, 25), (3, 6169299791767, 967114790785528, 25), (3, 338203580267, 52465540187280, 31), (3, 9807903827743, 1523249516770696, 31), (3, 361527965113, 55963242866432, 33)] (sk_cons near522 (sk_cons near523 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 sk_nil))))))) 4 11662192423 1748851339576 19 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 3 3766888152629 594723387139200 21 NB :=
  (chkN_sound [] sk_nil 3 3766888152629 594723387139200 21 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 4 198257271191 29736169356960 19 NB :=
  (chkN_sound [(3, 3766888152629, 594723387139200, 21)] (sk_cons near540 sk_nil) 4 198257271191 29736169356960 19 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 4 3370373610247 505520575652488 19 NB :=
  (chkN_sound [] sk_nil 4 3370373610247 505520575652488 19 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 7207920928733 1148431371753600 81 NB :=
  (chkN_sound [] sk_nil 2 7207920928733 1148431371753600 81 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 3 91239505427 14355392146920 21 NB :=
  (chkN_sound [(2, 7207920928733, 1148431371753600, 81)] (sk_cons near543 sk_nil) 3 91239505427 14355392146920 21 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 4 4802079233 717769607346 19 NB :=
  (chkN_sound [(3, 91239505427, 14355392146920, 21)] (sk_cons near544 sk_nil) 4 4802079233 717769607346 19 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 91513223943281 14690351297014800 61 NB :=
  (chkN_sound [] sk_nil 2 91513223943281 14690351297014800 61 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 94615367127799 15180029673581960 63 NB :=
  (chkN_sound [] sk_nil 2 94615367127799 15180029673581960 63 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 110126083050389 17628421556417760 73 NB :=
  (chkN_sound [] sk_nil 2 110126083050389 17628421556417760 73 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 113228226234907 18118099932984920 75 NB :=
  (chkN_sound [] sk_nil 2 113228226234907 18118099932984920 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near550 : Good 3 1551071592259 244839188283580 21 NB :=
  (good_split (chkN_sound [(2, 91513223943281, 14690351297014800, 61), (2, 94615367127799, 15180029673581960, 63), (2, 110126083050389, 17628421556417760, 73), (2, 113228226234907, 18118099932984920, 75)] (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 sk_nil)))) 3 1551071592259 244839188283580 21 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1551071592259 244839188283580 79 NB (by decide +kernel) rfl (by decide)))

private theorem near551 : Good 2 80737358144429 12927509141373024 45 NB :=
  (chkN_sound [] sk_nil 2 80737358144429 12927509141373024 45 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 88247810064841 14102737245134208 49 NB :=
  (chkN_sound [] sk_nil 2 88247810064841 14102737245134208 49 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 114534391786283 18216035608298352 63 NB :=
  (chkN_sound [] sk_nil 2 114534391786283 18216035608298352 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near554 : Good 3 1877612980103 293807025940296 25 NB :=
  (good_split (chkN_sound [(2, 80737358144429, 12927509141373024, 45), (2, 88247810064841, 14102737245134208, 49), (2, 114534391786283, 18216035608298352, 63)] (sk_cons near551 (sk_cons near552 (sk_cons near553 sk_nil))) 3 1877612980103 293807025940296 25 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1877612980103 293807025940296 71 NB (by decide +kernel) rfl (by decide)))

private theorem near555 : Good 3 2530695755791 391742701253728 33 NB :=
  (chkN_sound [] sk_nil 3 2530695755791 391742701253728 33 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 3 3020507837557 465194457738802 39 NB :=
  (chkN_sound [] sk_nil 3 3020507837557 465194457738802 39 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 4 81635346961 12241959414179 19 NB :=
  (chkN_sound [(3, 1551071592259, 244839188283580, 21), (3, 1877612980103, 293807025940296, 25), (3, 2530695755791, 391742701253728, 33), (3, 3020507837557, 465194457738802, 39)] (sk_cons near550 (sk_cons near554 (sk_cons near555 (sk_cons near556 sk_nil)))) 4 81635346961 12241959414179 19 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 4 1387800898337 208153186130340 19 NB :=
  (chkN_sound [] sk_nil 4 1387800898337 208153186130340 19 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 4 23592615271729 3538644040305077 19 NB :=
  (chkN_sound [] sk_nil 4 23592615271729 3538644040305077 19 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 4 571447428727 85693715936400 19 NB :=
  (chkN_sound [] sk_nil 4 571447428727 85693715936400 19 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 4 235301882417 35170710777378 19 NB :=
  (chkN_sound [] sk_nil 4 235301882417 35170710777378 19 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 4 4000132001089 599856011591947 19 NB :=
  (chkN_sound [] sk_nil 4 4000132001089 599856011591947 19 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 4 68002244018513 10199506125439620 19 NB :=
  (chkN_sound [] sk_nil 4 68002244018513 10199506125439620 19 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 4 1647113176919 246194975443824 19 NB :=
  (chkN_sound [] sk_nil 4 1647113176919 246194975443824 19 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 4 28000924007623 4198992081180776 19 NB :=
  (chkN_sound [] sk_nil 4 28000924007623 4198992081180776 19 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 86424602453 13735560542880 43 NB :=
  (chkN_sound [] sk_nil 2 86424602453 13735560542880 43 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 145279756723493 23089812091816800 43 NB :=
  (chkN_sound [] sk_nil 2 145279756723493 23089812091816800 43 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 2210742359 350763008640 45 NB :=
  (chkN_sound [] sk_nil 2 2210742359 350763008640 45 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 95061921437 15090781258080 45 NB :=
  (chkN_sound [] sk_nil 2 95061921437 15090781258080 45 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 4087662621791 648911565984000 45 NB :=
  (chkN_sound [] sk_nil 2 4087662621791 648911565984000 45 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 175769492737013 27903205309198560 45 NB :=
  (chkN_sound [] sk_nil 2 175769492737013 27903205309198560 45 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 2416392811 382650554880 49 NB :=
  (chkN_sound [] sk_nil 2 2416392811 382650554880 49 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 113570462117 17992547965920 49 NB :=
  (chkN_sound [] sk_nil 2 113570462117 17992547965920 49 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 5337811719499 845657726284800 49 NB :=
  (chkN_sound [] sk_nil 2 5337811719499 845657726284800 49 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 250877150816453 39745921107272160 49 NB :=
  (chkN_sound [] sk_nil 2 250877150816453 39745921107272160 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near576 : Good 3 51412613 7971886560 25 NB :=
  (good_split (chkN_sound [(2, 86424602453, 13735560542880, 43), (2, 145279756723493, 23089812091816800, 43), (2, 2210742359, 350763008640, 45), (2, 95061921437, 15090781258080, 45), (2, 4087662621791, 648911565984000, 45), (2, 175769492737013, 27903205309198560, 45), (2, 2416392811, 382650554880, 49), (2, 113570462117, 17992547965920, 49), (2, 5337811719499, 845657726284800, 49), (2, 250877150816453, 39745921107272160, 49)] (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 (sk_cons near575 sk_nil)))))))))) 3 51412613 7971886560 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51412613 7971886560 49 NB (by decide +kernel) rfl (by decide)))

private theorem near577 : Good 2 50847074257 8082164324080 45 NB :=
  (chkN_sound [] sk_nil 2 50847074257 8082164324080 45 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 94016240301193 14952003999548000 45 NB :=
  (chkN_sound [] sk_nil 2 94016240301193 14952003999548000 45 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 55577034653 8816906535360 49 NB :=
  (chkN_sound [] sk_nil 2 55577034653 8816906535360 49 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 2612120628691 414578292714740 49 NB :=
  (chkN_sound [] sk_nil 2 2612120628691 414578292714740 49 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 122769669548477 19485363443145600 49 NB :=
  (chkN_sound [] sk_nil 2 122769669548477 19485363443145600 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near582 : Good 3 1182490099 183685552820 25 NB :=
  (good_split (chkN_sound [(2, 50847074257, 8082164324080, 45), (2, 94016240301193, 14952003999548000, 45), (2, 55577034653, 8816906535360, 49), (2, 2612120628691, 414578292714740, 49), (2, 122769669548477, 19485363443145600, 49)] (sk_cons near577 (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 sk_nil))))) 3 1182490099 183685552820 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1182490099 183685552820 55 NB (by decide +kernel) rfl (by decide)))

private theorem near583 : Good 2 60078774459893 9536050421937600 49 NB :=
  (chkN_sound [] sk_nil 2 60078774459893 9536050421937600 49 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 1604639064343 253505992608000 61 NB :=
  (chkN_sound [] sk_nil 2 1604639064343 253505992608000 61 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 94673704796237 14961078663748800 61 NB :=
  (chkN_sound [] sk_nil 2 94673704796237 14961078663748800 61 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 1659033608897 261956192361600 63 NB :=
  (chkN_sound [] sk_nil 2 1659033608897 261956192361600 63 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 101201050142717 15983552833934400 63 NB :=
  (chkN_sound [] sk_nil 2 101201050142717 15983552833934400 63 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 1822217242559 287306791622400 69 NB :=
  (chkN_sound [] sk_nil 2 1822217242559 287306791622400 69 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 3 27197272277 4225099876800 25 NB :=
  (chkN_sound [(2, 60078774459893, 9536050421937600, 49), (2, 1604639064343, 253505992608000, 61), (2, 94673704796237, 14961078663748800, 61), (2, 1659033608897, 261956192361600, 63), (2, 101201050142717, 15983552833934400, 63), (2, 1822217242559, 287306791622400, 69)] (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 sk_nil)))))) 3 27197272277 4225099876800 25 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 1757134170000139 278219552767037420 55 NB :=
  (chkN_sound [] sk_nil 2 1757134170000139 278219552767037420 55 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 36906698479889 5830657759700400 61 NB :=
  (chkN_sound [] sk_nil 2 36906698479889 5830657759700400 61 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 2177495210313451 344105985451651940 61 NB :=
  (chkN_sound [] sk_nil 2 2177495210313451 344105985451651940 61 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 38157773004631 6025013018357080 63 NB :=
  (chkN_sound [] sk_nil 2 38157773004631 6025013018357080 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near594 : Good 3 625537262371 97177629328340 25 NB :=
  (good_split (chkN_sound [(2, 1757134170000139, 278219552767037420, 55), (2, 36906698479889, 5830657759700400, 61), (2, 2177495210313451, 344105985451651940, 61), (2, 38157773004631, 6025013018357080, 63)] (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 sk_nil)))) 3 625537262371 97177629328340 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 625537262371 97177629328340 63 NB (by decide +kernel) rfl (by decide)))

private theorem near595 : Good 3 69295261 10629182080 33 NB :=
  (chkN_sound [] sk_nil 3 69295261 10629182080 33 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 4 2235331 332161940 21 NB :=
  (chkN_sound [(3, 51412613, 7971886560, 25), (3, 1182490099, 183685552820, 25), (3, 27197272277, 4225099876800, 25), (3, 625537262371, 97177629328340, 25), (3, 69295261, 10629182080, 33)] (sk_cons near576 (sk_cons near582 (sk_cons near589 (sk_cons near594 (sk_cons near595 sk_nil))))) 4 2235331 332161940 21 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 59587218467 9415595216016 63 NB :=
  (chkN_sound [] sk_nil 2 59587218467 9415595216016 63 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 65448256349 10326781849824 69 NB :=
  (chkN_sound [] sk_nil 2 65448256349 10326781849824 69 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 4924248660527 776482876443384 73 NB :=
  (chkN_sound [] sk_nil 2 4924248660527 776482876443384 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near600 : Good 3 976839647 151864438968 25 NB :=
  (good_split (chkN_sound [(2, 59587218467, 9415595216016, 63), (2, 65448256349, 10326781849824, 69), (2, 4924248660527, 776482876443384, 73)] (sk_cons near597 (sk_cons near598 (sk_cons near599 sk_nil))) 3 976839647 151864438968 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 976839647 151864438968 73 NB (by decide +kernel) rfl (by decide)))

private theorem near601 : Good 3 22467311881 3499209781221 25 NB :=
  (chkN_sound [] sk_nil 3 22467311881 3499209781221 25 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 3 516748173263 80488152653040 25 NB :=
  (chkN_sound [] sk_nil 3 516748173263 80488152653040 25 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 3 40814908729 6283391162301 33 NB :=
  (chkN_sound [] sk_nil 3 40814908729 6283391162301 33 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 3 1265262170599 194791453716288 33 NB :=
  (chkN_sound [] sk_nil 3 1265262170599 194791453716288 33 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 3 79598033463529 12188519645557497 39 NB :=
  (chkN_sound [] sk_nil 3 79598033463529 12188519645557497 39 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 3 71394236809 10902601180911 43 NB :=
  (chkN_sound [] sk_nil 3 71394236809 10902601180911 43 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 3 3376764774523 515073555499800 45 NB :=
  (chkN_sound [] sk_nil 3 3376764774523 515073555499800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near608 : Good 4 42471289 6327684957 21 NB :=
  (good_split (chkN_sound [(3, 976839647, 151864438968, 25), (3, 22467311881, 3499209781221, 25), (3, 516748173263, 80488152653040, 25), (3, 40814908729, 6283391162301, 33), (3, 1265262170599, 194791453716288, 33), (3, 79598033463529, 12188519645557497, 39), (3, 71394236809, 10902601180911, 43), (3, 3376764774523, 515073555499800, 45)] (sk_cons near600 (sk_cons near601 (sk_cons near602 (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 sk_nil)))))))) 4 42471289 6327684957 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 42471289 6327684957 45 NB (by decide +kernel) rfl (by decide)))

private theorem near609 : Good 2 872317804771 138519500866560 49 NB :=
  (chkN_sound [] sk_nil 2 872317804771 138519500866560 49 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 40998936824237 6513302363663040 49 NB :=
  (chkN_sound [] sk_nil 2 40998936824237 6513302363663040 49 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 1926950030739139 306128096915097600 49 NB :=
  (chkN_sound [] sk_nil 2 1926950030739139 306128096915097600 49 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 52134908800037 8262111062103360 55 NB :=
  (chkN_sound [] sk_nil 2 52134908800037 8262111062103360 55 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 2 1095037244287 173149376083200 61 NB :=
  (chkN_sound [] sk_nil 2 1095037244287 173149376083200 61 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 2 64607197412933 10218699011843520 61 NB :=
  (chkN_sound [] sk_nil 2 64607197412933 10218699011843520 61 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 2 1132157150873 178921021952640 63 NB :=
  (chkN_sound [] sk_nil 2 1132157150873 178921021952640 63 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 2 69061586203253 10917068162045760 63 NB :=
  (chkN_sound [] sk_nil 2 69061586203253 10917068162045760 63 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 2 1243516870631 196235959560960 69 NB :=
  (chkN_sound [] sk_nil 2 1243516870631 196235959560960 69 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 2 93560724550013 14755212665223360 73 NB :=
  (chkN_sound [] sk_nil 2 93560724550013 14755212665223360 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near619 : Good 3 18559953293 2885822934720 25 NB :=
  (good_split (chkN_sound [(2, 872317804771, 138519500866560, 49), (2, 40998936824237, 6513302363663040, 49), (2, 1926950030739139, 306128096915097600, 49), (2, 52134908800037, 8262111062103360, 55), (2, 1095037244287, 173149376083200, 61), (2, 64607197412933, 10218699011843520, 61), (2, 1132157150873, 178921021952640, 63), (2, 69061586203253, 10917068162045760, 63), (2, 1243516870631, 196235959560960, 69), (2, 93560724550013, 14755212665223360, 73)] (sk_cons near609 (sk_cons near610 (sk_cons near611 (sk_cons near612 (sk_cons near613 (sk_cons near614 (sk_cons near615 (sk_cons near616 (sk_cons near617 (sk_cons near618 sk_nil)))))))))) 3 18559953293 2885822934720 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 18559953293 2885822934720 73 NB (by decide +kernel) rfl (by decide)))

private theorem near620 : Good 3 426878925739 66494170120840 25 NB :=
  (chkN_sound [] sk_nil 3 426878925739 66494170120840 25 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 3 25015589221 3847763912960 33 NB :=
  (chkN_sound [] sk_nil 3 25015589221 3847763912960 33 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 3 55616110474211 8494419808348320 43 NB :=
  (chkN_sound [] sk_nil 3 55616110474211 8494419808348320 43 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 3 34699043113 5290675380320 45 NB :=
  (chkN_sound [] sk_nil 3 34699043113 5290675380320 45 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 3 64158530715937 9787749453592000 45 NB :=
  (chkN_sound [] sk_nil 3 64158530715937 9787749453592000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near625 : Good 4 806954491 120242622280 21 NB :=
  (good_split (chkN_sound [(3, 18559953293, 2885822934720, 25), (3, 426878925739, 66494170120840, 25), (3, 25015589221, 3847763912960, 33), (3, 55616110474211, 8494419808348320, 43), (3, 34699043113, 5290675380320, 45), (3, 64158530715937, 9787749453592000, 45)] (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 (sk_cons near623 (sk_cons near624 sk_nil)))))) 4 806954491 120242622280 21 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 806954491 120242622280 47 NB (by decide +kernel) rfl (by decide)))

private theorem near626 : Good 2 1312170137861807 207425802961212264 63 NB :=
  (chkN_sound [] sk_nil 2 1312170137861807 207425802961212264 63 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 2 23626820541989 3728510336072544 69 NB :=
  (chkN_sound [] sk_nil 2 23626820541989 3728510336072544 69 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 3 352639112567 54831034354008 25 NB :=
  (chkN_sound [(2, 1312170137861807, 207425802961212264, 63), (2, 23626820541989, 3728510336072544, 69)] (sk_cons near626 (sk_cons near627 sk_nil)) 3 352639112567 54831034354008 25 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 4 15332135329 2284626431417 21 NB :=
  (chkN_sound [(3, 352639112567, 54831034354008, 25)] (sk_cons near628 sk_nil) 4 15332135329 2284626431417 21 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 4 5534900853769 824750473903477 21 NB :=
  (chkN_sound [] sk_nil 4 5534900853769 824750473903477 21 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 11156537021 1785704448000 33 NB :=
  (chkN_sound [] sk_nil 2 11156537021 1785704448000 33 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 345852647651 55412641152000 33 NB :=
  (chkN_sound [] sk_nil 2 345852647651 55412641152000 33 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 2 10721432077181 1717847678976000 33 NB :=
  (chkN_sound [] sk_nil 2 10721432077181 1717847678976000 33 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 2 332364394392611 53253333851520000 33 NB :=
  (chkN_sound [] sk_nil 2 332364394392611 53253333851520000 33 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 2 604972217171 96149023872000 43 NB :=
  (chkN_sound [] sk_nil 2 604972217171 96149023872000 43 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 2 1016958297064451 161628852865920000 43 NB :=
  (chkN_sound [] sk_nil 2 1016958297064451 161628852865920000 43 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 15475196513 2455343616000 45 NB :=
  (chkN_sound [] sk_nil 2 15475196513 2455343616000 45 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 2 665433450059 105635578752000 45 NB :=
  (chkN_sound [] sk_nil 2 665433450059 105635578752000 45 NB (by decide +kernel) rfl (by decide))

private theorem near639 : Good 2 28613638352537 4542385689600000 45 NB :=
  (chkN_sound [] sk_nil 2 28613638352537 4542385689600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 2 1230386449159091 195322640456064000 45 NB :=
  (chkN_sound [] sk_nil 2 1230386449159091 195322640456064000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near641 : Good 3 359888291 55803264000 25 NB :=
  (good_split (chkN_sound [(2, 11156537021, 1785704448000, 33), (2, 345852647651, 55412641152000, 33), (2, 10721432077181, 1717847678976000, 33), (2, 332364394392611, 53253333851520000, 33), (2, 604972217171, 96149023872000, 43), (2, 1016958297064451, 161628852865920000, 43), (2, 15475196513, 2455343616000, 45), (2, 665433450059, 105635578752000, 45), (2, 28613638352537, 4542385689600000, 45), (2, 1230386449159091, 195322640456064000, 45)] (sk_cons near631 (sk_cons near632 (sk_cons near633 (sk_cons near634 (sk_cons near635 (sk_cons near636 (sk_cons near637 (sk_cons near638 (sk_cons near639 (sk_cons near640 sk_nil)))))))))) 3 359888291 55803264000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359888291 55803264000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near642 : Good 2 7954610895973 1276799606544000 33 NB :=
  (chkN_sound [] sk_nil 2 7954610895973 1276799606544000 33 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 2 246592937775163 39582073603072000 33 NB :=
  (chkN_sound [] sk_nil 2 246592937775163 39582073603072000 33 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 2 13914360994933 2215433758384000 43 NB :=
  (chkN_sound [] sk_nil 2 13914360994933 2215433758384000 43 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 2 355929519799 56575209152000 45 NB :=
  (chkN_sound [] sk_nil 2 355929519799 56575209152000 45 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 2 658113682108351 104664136931200000 45 NB :=
  (chkN_sound [] sk_nil 2 658113682108351 104664136931200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 2 389039242571 61718409984000 49 NB :=
  (chkN_sound [] sk_nil 2 389039242571 61718409984000 49 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 2 18284844400837 2902051069456000 49 NB :=
  (chkN_sound [] sk_nil 2 18284844400837 2902051069456000 49 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 859387686839339 136397686064640000 49 NB :=
  (chkN_sound [] sk_nil 2 859387686839339 136397686064640000 49 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 488368410887 77148012480000 61 NB :=
  (chkN_sound [] sk_nil 2 488368410887 77148012480000 61 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 28813736242333 4553018536528000 61 NB :=
  (chkN_sound [] sk_nil 2 28813736242333 4553018536528000 61 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 1700010438297647 268629379455360000 61 NB :=
  (chkN_sound [] sk_nil 2 1700010438297647 268629379455360000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near653 : Good 3 8277430693 1285800208000 25 NB :=
  (good_split (chkN_sound [(2, 7954610895973, 1276799606544000, 33), (2, 246592937775163, 39582073603072000, 33), (2, 13914360994933, 2215433758384000, 43), (2, 355929519799, 56575209152000, 45), (2, 658113682108351, 104664136931200000, 45), (2, 389039242571, 61718409984000, 49), (2, 18284844400837, 2902051069456000, 49), (2, 859387686839339, 136397686064640000, 49), (2, 488368410887, 77148012480000, 61), (2, 28813736242333, 4553018536528000, 61), (2, 1700010438297647, 268629379455360000, 61)] (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 (sk_cons near646 (sk_cons near647 (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 (sk_cons near652 sk_nil))))))))))) 3 8277430693 1285800208000 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8277430693 1285800208000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near654 : Good 2 8186378955377 1301332116480000 45 NB :=
  (chkN_sound [] sk_nil 2 8186378955377 1301332116480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 352014295081211 55986856738560000 45 NB :=
  (chkN_sound [] sk_nil 2 352014295081211 55986856738560000 45 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 8947902579133 1419635036160000 49 NB :=
  (chkN_sound [] sk_nil 2 8947902579133 1419635036160000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near657 : Good 3 190380905939 29575729920000 25 NB :=
  (good_split (chkN_sound [(2, 8186378955377, 1301332116480000, 45), (2, 352014295081211, 55986856738560000, 45), (2, 8947902579133, 1419635036160000, 49)] (sk_cons near654 (sk_cons near655 (sk_cons near656 sk_nil))) 3 190380905939 29575729920000 25 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 190380905939 29575729920000 57 NB (by decide +kernel) rfl (by decide)))

private theorem near658 : Good 3 4378760836597 680244113296000 25 NB :=
  (chkN_sound [] sk_nil 3 4378760836597 680244113296000 25 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 2 21327293071 3348195840000 49 NB :=
  (chkN_sound [] sk_nil 2 21327293071 3348195840000 49 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 1002382774337 157434958560000 49 NB :=
  (chkN_sound [] sk_nil 2 1002382774337 157434958560000 49 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 47111990393839 7399512806400000 49 NB :=
  (chkN_sound [] sk_nil 2 47111990393839 7399512806400000 49 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 2 2214263548510433 347777171654880000 49 NB :=
  (chkN_sound [] sk_nil 2 2214263548510433 347777171654880000 49 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 2 1274646090137 199705931040000 55 NB :=
  (chkN_sound [] sk_nil 2 1274646090137 199705931040000 55 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 3 453772193 69754080000 31 NB :=
  (chkN_sound [(2, 21327293071, 3348195840000, 49), (2, 1002382774337, 157434958560000, 49), (2, 47111990393839, 7399512806400000, 49), (2, 2214263548510433, 347777171654880000, 49), (2, 1274646090137, 199705931040000, 55)] (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 (sk_cons near663 sk_nil))))) 3 453772193 69754080000 31 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 36964736613973 5798128864528000 55 NB :=
  (chkN_sound [] sk_nil 2 36964736613973 5798128864528000 55 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 3 13159393597 2025193456000 31 NB :=
  (chkN_sound [(2, 36964736613973, 5798128864528000, 55)] (sk_cons near665 sk_nil) 3 13159393597 2025193456000 31 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 3 485066827 74404352000 33 NB :=
  (chkN_sound [] sk_nil 3 485066827 74404352000 33 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 3 466149220747 71576986624000 33 NB :=
  (chkN_sound [] sk_nil 3 466149220747 71576986624000 33 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 3 14450625843157 2218888910480000 33 NB :=
  (chkN_sound [] sk_nil 3 14450625843157 2218888910480000 33 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 3 21421176973 3271466352000 39 NB :=
  (chkN_sound [] sk_nil 3 21421176973 3271466352000 39 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 3 29325591276037 4478725791056000 39 NB :=
  (chkN_sound [] sk_nil 3 29325591276037 4478725791056000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near672 : Good 4 15647317 2325136000 21 NB :=
  (good_split (chkN_sound [(3, 359888291, 55803264000, 25), (3, 8277430693, 1285800208000, 25), (3, 190380905939, 29575729920000, 25), (3, 4378760836597, 680244113296000, 25), (3, 453772193, 69754080000, 31), (3, 13159393597, 2025193456000, 31), (3, 485066827, 74404352000, 33), (3, 466149220747, 71576986624000, 33), (3, 14450625843157, 2218888910480000, 33), (3, 21421176973, 3271466352000, 39), (3, 29325591276037, 4478725791056000, 39)] (sk_cons near641 (sk_cons near653 (sk_cons near657 (sk_cons near658 (sk_cons near664 (sk_cons near666 (sk_cons near667 (sk_cons near668 (sk_cons near669 (sk_cons near670 (sk_cons near671 sk_nil))))))))))) 4 15647317 2325136000 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 15647317 2325136000 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near673 : Good 3 6837877529 1063052179200 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 6837877529 1063052179200 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6837877529 1063052179200 49 NB (by decide +kernel) rfl (by decide)))

private theorem near674 : Good 3 157271183167 24494493962400 25 NB :=
  (chkN_sound [] sk_nil 3 157271183167 24494493962400 25 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 3 250028478343 38579935336800 31 NB :=
  (chkN_sound [] sk_nil 3 250028478343 38579935336800 31 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 3 7250825871947 1118862418608000 31 NB :=
  (chkN_sound [] sk_nil 3 7250825871947 1118862418608000 31 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 3 9216269713 1417402905600 33 NB :=
  (chkN_sound [] sk_nil 3 9216269713 1417402905600 33 NB (by decide +kernel) rfl (by decide))

private theorem near678 : Good 3 285704361103 43983783914400 33 NB :=
  (chkN_sound [] sk_nil 3 285704361103 43983783914400 33 NB (by decide +kernel) rfl (by decide))

private theorem near679 : Good 3 8856835194193 1363541595187200 33 NB :=
  (chkN_sound [] sk_nil 3 8856835194193 1363541595187200 33 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 3 499759657663 76318287698400 43 NB :=
  (chkN_sound [] sk_nil 3 499759657663 76318287698400 43 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 4 297299023 44293840800 21 NB :=
  (chkN_sound [(3, 6837877529, 1063052179200, 25), (3, 157271183167, 24494493962400, 25), (3, 250028478343, 38579935336800, 31), (3, 7250825871947, 1118862418608000, 31), (3, 9216269713, 1417402905600, 33), (3, 285704361103, 43983783914400, 33), (3, 8856835194193, 1363541595187200, 33), (3, 499759657663, 76318287698400, 43)] (sk_cons near673 (sk_cons near674 (sk_cons near675 (sk_cons near676 (sk_cons near677 (sk_cons near678 (sk_cons near679 (sk_cons near680 sk_nil)))))))) 4 297299023 44293840800 21 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 2 218394970398731 34805946641664000 43 NB :=
  (chkN_sound [] sk_nil 2 218394970398731 34805946641664000 43 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 2 5586545941193 888834388992000 45 NB :=
  (chkN_sound [] sk_nil 2 5586545941193 888834388992000 45 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 2 240221475471299 38240079508224000 45 NB :=
  (chkN_sound [] sk_nil 2 240221475471299 38240079508224000 45 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 2 6106224633397 969637515264000 49 NB :=
  (chkN_sound [] sk_nil 2 6106224633397 969637515264000 49 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 2 286992557769659 45593163998976000 49 NB :=
  (chkN_sound [] sk_nil 2 286992557769659 45593163998976000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near687 : Good 3 129919673051 20200781568000 25 NB :=
  (good_split (chkN_sound [(2, 218394970398731, 34805946641664000, 43), (2, 5586545941193, 888834388992000, 45), (2, 240221475471299, 38240079508224000, 45), (2, 6106224633397, 969637515264000, 49), (2, 286992557769659, 45593163998976000, 49)] (sk_cons near682 (sk_cons near683 (sk_cons near684 (sk_cons near685 (sk_cons near686 sk_nil))))) 3 129919673051 20200781568000 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 129919673051 20200781568000 55 NB (by decide +kernel) rfl (by decide)))

private theorem near688 : Good 3 2988152480173 465459675296000 25 NB :=
  (chkN_sound [] sk_nil 3 2988152480173 465459675296000 25 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 3 163811761673 25250976960000 31 NB :=
  (chkN_sound [] sk_nil 3 163811761673 25250976960000 31 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 4 5648681437 841699232000 21 NB :=
  (chkN_sound [(3, 129919673051, 20200781568000, 25), (3, 2988152480173, 465459675296000, 25), (3, 163811761673, 25250976960000, 31)] (sk_cons near687 (sk_cons near688 (sk_cons near689 sk_nil))) 4 5648681437 841699232000 21 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 3 2468473787969 383817639955200 25 NB :=
  (chkN_sound [] sk_nil 3 2468473787969 383817639955200 25 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 4 107324947303 15992401664800 21 NB :=
  (chkN_sound [(3, 2468473787969, 383817639955200, 25)] (sk_cons near691 sk_nil) 4 107324947303 15992401664800 21 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 4 38744305976383 5773259326128800 21 NB :=
  (chkN_sound [] sk_nil 4 38744305976383 5773259326128800 21 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 29643638641379 4711302970302720 43 NB :=
  (chkN_sound [] sk_nil 2 29643638641379 4711302970302720 43 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 2 758284629137 120311857628160 45 NB :=
  (chkN_sound [] sk_nil 2 758284629137 120311857628160 45 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 2 32606239052891 5176144238411520 45 NB :=
  (chkN_sound [] sk_nil 2 32606239052891 5176144238411520 45 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 2 1402068279274313 222576936612096000 45 NB :=
  (chkN_sound [] sk_nil 2 1402068279274313 222576936612096000 45 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 2 828822734173 131249299230720 49 NB :=
  (chkN_sound [] sk_nil 2 828822734173 131249299230720 49 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 2 38954668506131 6171451424244480 49 NB :=
  (chkN_sound [] sk_nil 2 38954668506131 6171451424244480 49 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 2 49535384261531 7828473827032320 55 NB :=
  (chkN_sound [] sk_nil 2 49535384261531 7828473827032320 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near701 : Good 3 17634526259 2734360400640 25 NB :=
  (good_split (chkN_sound [(2, 29643638641379, 4711302970302720, 43), (2, 758284629137, 120311857628160, 45), (2, 32606239052891, 5176144238411520, 45), (2, 1402068279274313, 222576936612096000, 45), (2, 828822734173, 131249299230720, 49), (2, 38954668506131, 6171451424244480, 49), (2, 49535384261531, 7828473827032320, 55)] (sk_cons near694 (sk_cons near695 (sk_cons near696 (sk_cons near697 (sk_cons near698 (sk_cons near699 (sk_cons near700 sk_nil))))))) 3 17634526259 2734360400640 25 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17634526259 2734360400640 59 NB (by decide +kernel) rfl (by decide)))

private theorem near702 : Good 2 23930052133463 3780253253884800 61 NB :=
  (chkN_sound [] sk_nil 2 23930052133463 3780253253884800 61 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 2 1411873075874317 223097946200101280 61 NB :=
  (chkN_sound [] sk_nil 2 1411873075874317 223097946200101280 61 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 2 24741240341377 3906261695680960 63 NB :=
  (chkN_sound [] sk_nil 2 24741240341377 3906261695680960 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near705 : Good 3 405594103957 63004220898080 25 NB :=
  (good_split (chkN_sound [(2, 23930052133463, 3780253253884800, 61), (2, 1411873075874317, 223097946200101280, 61), (2, 24741240341377, 3906261695680960, 63)] (sk_cons near702 (sk_cons near703 (sk_cons near704 sk_nil))) 3 405594103957 63004220898080 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 405594103957 63004220898080 63 NB (by decide +kernel) rfl (by decide)))

private theorem near706 : Good 3 9328664391011 1449211012339200 25 NB :=
  (chkN_sound [] sk_nil 3 9328664391011 1449211012339200 25 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 3 22234837457 3417950500800 31 NB :=
  (chkN_sound [] sk_nil 3 22234837457 3417950500800 31 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 3 644810286253 99234496206560 31 NB :=
  (chkN_sound [] sk_nil 3 644810286253 99234496206560 31 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 4 766718533 113931683360 21 NB :=
  (chkN_sound [(3, 17634526259, 2734360400640, 25), (3, 405594103957, 63004220898080, 25), (3, 9328664391011, 1449211012339200, 25), (3, 22234837457, 3417950500800, 31), (3, 644810286253, 99234496206560, 31)] (sk_cons near701 (sk_cons near705 (sk_cons near706 (sk_cons near707 (sk_cons near708 sk_nil))))) 4 766718533 113931683360 21 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 3 335055998921 52089565632192 25 NB :=
  (chkN_sound [] sk_nil 3 335055998921 52089565632192 25 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 3 13999513694047 2155205778031944 33 NB :=
  (chkN_sound [] sk_nil 3 13999513694047 2155205778031944 33 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 3 24488223225487 3739596732677784 43 NB :=
  (chkN_sound [] sk_nil 3 24488223225487 3739596732677784 43 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 3 626409041461 95497536992352 45 NB :=
  (chkN_sound [] sk_nil 3 626409041461 95497536992352 45 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 3 26935588782823 4108564489239144 45 NB :=
  (chkN_sound [] sk_nil 3 26935588782823 4108564489239144 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near715 : Good 4 14567652127 2170398568008 21 NB :=
  (good_split (chkN_sound [(3, 335055998921, 52089565632192, 25), (3, 13999513694047, 2155205778031944, 33), (3, 24488223225487, 3739596732677784, 43), (3, 626409041461, 95497536992352, 45), (3, 26935588782823, 4108564489239144, 45)] (sk_cons near710 (sk_cons near711 (sk_cons near712 (sk_cons near713 (sk_cons near714 sk_nil))))) 4 14567652127 2170398568008 21 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 14567652127 2170398568008 47 NB (by decide +kernel) rfl (by decide)))

private theorem near716 : Good 3 6366063979499 989838465031680 25 NB :=
  (chkN_sound [] sk_nil 3 6366063979499 989838465031680 25 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 4 276785390413 41243269376320 21 NB :=
  (chkN_sound [(3, 6366063979499, 989838465031680, 25)] (sk_cons near716 sk_nil) 4 276785390413 41243269376320 21 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 4 5258922417847 783627814734248 21 NB :=
  (chkN_sound [] sk_nil 4 5258922417847 783627814734248 21 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 2 5801759139211 918745097402880 49 NB :=
  (chkN_sound [] sk_nil 2 5801759139211 918745097402880 49 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 2 272682679542917 43200160100797920 49 NB :=
  (chkN_sound [] sk_nil 2 272682679542917 43200160100797920 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near721 : Good 3 123441683813 19140522862560 25 NB :=
  (good_split (chkN_sound [(2, 5801759139211, 918745097402880, 49), (2, 272682679542917, 43200160100797920, 49)] (sk_cons near719 (sk_cons near720 sk_nil)) 3 123441683813 19140522862560 25 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 123441683813 19140522862560 53 NB (by decide +kernel) rfl (by decide)))

private theorem near722 : Good 3 2839158727699 441029547624820 25 NB :=
  (chkN_sound [] sk_nil 3 2839158727699 441029547624820 25 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 3 166377921661 25520697150080 33 NB :=
  (chkN_sound [] sk_nil 3 166377921661 25520697150080 33 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 4 5367029731 797521785940 21 NB :=
  (chkN_sound [(3, 123441683813, 19140522862560, 25), (3, 2839158727699, 441029547624820, 25), (3, 166377921661, 25520697150080, 33)] (sk_cons near721 (sk_cons near722 (sk_cons near723 sk_nil))) 4 5367029731 797521785940 21 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 4 101973564889 15192790022157 21 NB :=
  (chkN_sound [] sk_nil 4 101973564889 15192790022157 21 NB (by decide +kernel) rfl (by decide))

private theorem near726 : Good 4 1937497732891 288702886510280 21 NB :=
  (chkN_sound [] sk_nil 4 1937497732891 288702886510280 21 NB (by decide +kernel) rfl (by decide))

private theorem near727 : Good 4 36812456924929 5485394719784617 21 NB :=
  (chkN_sound [] sk_nil 4 36812456924929 5485394719784617 21 NB (by decide +kernel) rfl (by decide))

private theorem near728 : Good 3 6048642506837 937885620730080 25 NB :=
  (chkN_sound [] sk_nil 3 6048642506837 937885620730080 25 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 4 262984456819 39078567530420 21 NB :=
  (chkN_sound [(3, 6048642506837, 937885620730080, 25)] (sk_cons near728 sk_nil) 4 262984456819 39078567530420 21 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 4 4996704679561 744446711454501 21 NB :=
  (chkN_sound [] sk_nil 4 4996704679561 744446711454501 21 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 4 1840891197733 273549972715360 21 NB :=
  (chkN_sound [] sk_nil 4 1840891197733 273549972715360 21 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 4 34976932756927 5211126980227608 21 NB :=
  (chkN_sound [] sk_nil 4 34976932756927 5211126980227608 21 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 4 386561 56941632 25 NB :=
  (chkN_sound [] sk_nil 4 386561 56941632 25 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 4 8890903 1312030104 25 NB :=
  (chkN_sound [] sk_nil 4 8890903 1312030104 25 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 4 204490769 30179064960 25 NB :=
  (chkN_sound [] sk_nil 4 204490769 30179064960 25 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 4 4703287687 694120866648 25 NB :=
  (chkN_sound [] sk_nil 4 4703287687 694120866648 25 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 4 2488039186423 367189995398424 25 NB :=
  (chkN_sound [] sk_nil 4 2488039186423 367189995398424 25 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 4 2705927 398594328 25 NB :=
  (chkN_sound [] sk_nil 4 2705927 398594328 25 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 4 62236321 9184277641 25 NB :=
  (chkN_sound [] sk_nil 4 62236321 9184277641 25 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 4 1431435383 211254993840 25 NB :=
  (chkN_sound [] sk_nil 4 1431435383 211254993840 25 NB (by decide +kernel) rfl (by decide))

private theorem near741 : Good 4 32923013809 4858881466417 25 NB :=
  (chkN_sound [] sk_nil 4 32923013809 4858881466417 25 NB (by decide +kernel) rfl (by decide))

private theorem near742 : Good 4 17416274304961 2570348694328921 25 NB :=
  (chkN_sound [] sk_nil 4 17416274304961 2570348694328921 25 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 3 461963975221 70479522432000 31 NB :=
  (chkN_sound [] sk_nil 3 461963975221 70479522432000 31 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 3 13396955281409 2043908940691200 31 NB :=
  (chkN_sound [] sk_nil 3 13396955281409 2043908940691200 31 NB (by decide +kernel) rfl (by decide))

private theorem near745 : Good 3 587186159 89285222400 33 NB :=
  (chkN_sound [] sk_nil 3 587186159 89285222400 33 NB (by decide +kernel) rfl (by decide))

private theorem near746 : Good 3 18202770929 2770632057600 33 NB :=
  (chkN_sound [] sk_nil 3 18202770929 2770632057600 33 NB (by decide +kernel) rfl (by decide))

private theorem near747 : Good 3 17492862862769 2662666692576000 33 NB :=
  (chkN_sound [] sk_nil 3 17492862862769 2662666692576000 33 NB (by decide +kernel) rfl (by decide))

private theorem near748 : Good 3 700835093 106026201600 39 NB :=
  (chkN_sound [] sk_nil 3 700835093 106026201600 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near749 : Good 4 18941489 2790163200 25 NB :=
  (good_split (chkN_sound [(3, 461963975221, 70479522432000, 31), (3, 13396955281409, 2043908940691200, 31), (3, 587186159, 89285222400, 33), (3, 18202770929, 2770632057600, 33), (3, 17492862862769, 2662666692576000, 33), (3, 700835093, 106026201600, 39)] (sk_cons near743 (sk_cons near744 (sk_cons near745 (sk_cons near746 (sk_cons near747 (sk_cons near748 sk_nil)))))) 4 18941489 2790163200 25 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 18941489 2790163200 41 NB (by decide +kernel) rfl (by decide)))

private theorem near750 : Good 3 22067194573291 3346937941424000 39 NB :=
  (chkN_sound [] sk_nil 3 22067194573291 3346937941424000 39 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 4 435654247 64290010400 25 NB :=
  (chkN_sound [(3, 22067194573291, 3346937941424000, 39)] (sk_cons near750 sk_nil) 4 435654247 64290010400 25 NB (by decide +kernel) rfl (by decide))

private theorem near752 : Good 4 10020047681 1478786496000 25 NB :=
  (chkN_sound [] sk_nil 4 10020047681 1478786496000 25 NB (by decide +kernel) rfl (by decide))

private theorem near753 : Good 4 230461096663 34012205664800 25 NB :=
  (chkN_sound [] sk_nil 4 230461096663 34012205664800 25 NB (by decide +kernel) rfl (by decide))

private theorem near754 : Good 4 1613227676641 238085475053481 25 NB :=
  (chkN_sound [] sk_nil 4 1613227676641 238085475053481 25 NB (by decide +kernel) rfl (by decide))

private theorem near755 : Good 4 928132961 136718020032 25 NB :=
  (chkN_sound [] sk_nil 4 928132961 136718020032 25 NB (by decide +kernel) rfl (by decide))

private theorem near756 : Good 4 21347058103 3150211044904 25 NB :=
  (chkN_sound [] sk_nil 4 21347058103 3150211044904 25 NB (by decide +kernel) rfl (by decide))

private theorem near757 : Good 4 490982336369 72460550616960 25 NB :=
  (chkN_sound [] sk_nil 4 490982336369 72460550616960 25 NB (by decide +kernel) rfl (by decide))

private theorem near758 : Good 4 11292593736487 1666598360774248 25 NB :=
  (chkN_sound [] sk_nil 4 11292593736487 1666598360774248 25 NB (by decide +kernel) rfl (by decide))

private theorem near759 : Good 4 6496930727 957026143128 25 NB :=
  (chkN_sound [] sk_nil 4 6496930727 957026143128 25 NB (by decide +kernel) rfl (by decide))

private theorem near760 : Good 4 149429406721 22051477381241 25 NB :=
  (chkN_sound [] sk_nil 4 149429406721 22051477381241 25 NB (by decide +kernel) rfl (by decide))

private theorem near761 : Good 4 3436876354583 507223855857840 25 NB :=
  (chkN_sound [] sk_nil 4 3436876354583 507223855857840 25 NB (by decide +kernel) rfl (by decide))

private theorem near762 : Good 4 45478515089 6699183004800 25 NB :=
  (chkN_sound [] sk_nil 4 45478515089 6699183004800 25 NB (by decide +kernel) rfl (by decide))

private theorem near763 : Good 4 1046005847047 154360341735600 25 NB :=
  (chkN_sound [] sk_nil 4 1046005847047 154360341735600 25 NB (by decide +kernel) rfl (by decide))

private theorem near764 : Good 4 24058134482081 3550566992544000 25 NB :=
  (chkN_sound [] sk_nil 4 24058134482081 3550566992544000 25 NB (by decide +kernel) rfl (by decide))

private theorem near765 : Good 4 318349605623 46894281036504 25 NB :=
  (chkN_sound [] sk_nil 4 318349605623 46894281036504 25 NB (by decide +kernel) rfl (by decide))

private theorem near766 : Good 4 7322040929329 1080522392216113 25 NB :=
  (chkN_sound [] sk_nil 4 7322040929329 1080522392216113 25 NB (by decide +kernel) rfl (by decide))

private theorem near767 : Good 4 2228447239361 328259967258432 25 NB :=
  (chkN_sound [] sk_nil 4 2228447239361 328259967258432 25 NB (by decide +kernel) rfl (by decide))

private theorem near768 : Good 4 15599130675527 2297819770811928 25 NB :=
  (chkN_sound [] sk_nil 4 15599130675527 2297819770811928 25 NB (by decide +kernel) rfl (by decide))

private theorem near769 : Good 4 487403 71177040 31 NB :=
  (chkN_sound [] sk_nil 4 487403 71177040 31 NB (by decide +kernel) rfl (by decide))

private theorem near770 : Good 4 14134687 2066506728 31 NB :=
  (chkN_sound [] sk_nil 4 14134687 2066506728 31 NB (by decide +kernel) rfl (by decide))

private theorem near771 : Good 4 409905923 59931067680 31 NB :=
  (chkN_sound [] sk_nil 4 409905923 59931067680 31 NB (by decide +kernel) rfl (by decide))

private theorem near772 : Good 4 11887271767 1738003335288 31 NB :=
  (chkN_sound [] sk_nil 4 11887271767 1738003335288 31 NB (by decide +kernel) rfl (by decide))

private theorem near773 : Good 4 9997195556047 1461660876154248 31 NB :=
  (chkN_sound [] sk_nil 4 9997195556047 1461660876154248 31 NB (by decide +kernel) rfl (by decide))

private theorem near774 : Good 4 23882747 3487704000 31 NB :=
  (chkN_sound [] sk_nil 4 23882747 3487704000 31 NB (by decide +kernel) rfl (by decide))

private theorem near775 : Good 4 692599663 101259672800 31 NB :=
  (chkN_sound [] sk_nil 4 692599663 101259672800 31 NB (by decide +kernel) rfl (by decide))

private theorem near776 : Good 4 20085390227 2936646768000 31 NB :=
  (chkN_sound [] sk_nil 4 20085390227 2936646768000 31 NB (by decide +kernel) rfl (by decide))

private theorem near777 : Good 4 582476316583 85162872528800 31 NB :=
  (chkN_sound [] sk_nil 4 582476316583 85162872528800 31 NB (by decide +kernel) rfl (by decide))

private theorem near778 : Good 4 4848197641 708817814991 31 NB :=
  (chkN_sound [] sk_nil 4 4848197641 708817814991 31 NB (by decide +kernel) rfl (by decide))

private theorem near779 : Good 4 4077334216081 596140196339061 31 NB :=
  (chkN_sound [] sk_nil 4 4077334216081 596140196339061 31 NB (by decide +kernel) rfl (by decide))

private theorem near780 : Good 4 1170254603 170897525040 31 NB :=
  (chkN_sound [] sk_nil 4 1170254603 170897525040 31 NB (by decide +kernel) rfl (by decide))

private theorem near781 : Good 4 33937383487 4961724810328 31 NB :=
  (chkN_sound [] sk_nil 4 33937383487 4961724810328 31 NB (by decide +kernel) rfl (by decide))

private theorem near782 : Good 4 984184121123 143895716083680 31 NB :=
  (chkN_sound [] sk_nil 4 984184121123 143895716083680 31 NB (by decide +kernel) rfl (by decide))

private theorem near783 : Good 4 8191782221 1196282678910 31 NB :=
  (chkN_sound [] sk_nil 4 8191782221 1196282678910 31 NB (by decide +kernel) rfl (by decide))

private theorem near784 : Good 4 237561684409 34732073777687 31 NB :=
  (chkN_sound [] sk_nil 4 237561684409 34732073777687 31 NB (by decide +kernel) rfl (by decide))

private theorem near785 : Good 4 6889288847861 1007270015642220 31 NB :=
  (chkN_sound [] sk_nil 4 6889288847861 1007270015642220 31 NB (by decide +kernel) rfl (by decide))

private theorem near786 : Good 4 57342475547 8373978756000 31 NB :=
  (chkN_sound [] sk_nil 4 57342475547 8373978756000 31 NB (by decide +kernel) rfl (by decide))

private theorem near787 : Good 4 1662931790863 243124516549200 31 NB :=
  (chkN_sound [] sk_nil 4 1662931790863 243124516549200 31 NB (by decide +kernel) rfl (by decide))

private theorem near788 : Good 4 401397328829 58617851295630 31 NB :=
  (chkN_sound [] sk_nil 4 401397328829 58617851295630 31 NB (by decide +kernel) rfl (by decide))

private theorem near789 : Good 4 11640522536041 1701871615949791 31 NB :=
  (chkN_sound [] sk_nil 4 11640522536041 1701871615949791 31 NB (by decide +kernel) rfl (by decide))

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
  let s := 121 * sigmaPE 7 a * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p a b u s : ℕ} (hu : 7 ^ a * p ^ b = u)
    (hs : 121 * sigmaPE 7 a * sigmaPE p b = s) (hinv : 143 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j p : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    81 * (7 ^ i * p ^ j) * (p+2) ^ 4 ≤ 81 * (7 ^ a * p ^ b) * (p+2) ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb)))

private lemma seeds17 {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (h17 : ¬ (a = 4 ∧ 17 = 17 ∧ b = 2)) (h19 : ¬ (a = 4 ∧ 19 ≤ 17))
    (h : 81 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  have hmax : a ≤ 15 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 16 * 17 ^ 1) * (17+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 17) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 4 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 40817) (s := 6100578) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near58 (by decide +kernel)
    · exact (h17 ⟨rfl,rfl,rfl⟩).elim
    · exact seed_of_checks (u := 11796113) (s := 1769167620) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near75 (by decide +kernel)
    · exact seed_of_checks (u := 200533921) (s := 30076188461) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near164 (by decide +kernel)
    · exact seed_of_checks (u := 3409076657) (s := 511295542758) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 57954303169) (s := 8692024565807) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near181 (by decide +kernel)
    · exact seed_of_checks (u := 985223153873) (s := 147764417957640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near182 (by decide +kernel)
    · exact seed_of_checks (u := 16748793615841) (s := 2511995105618801) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near183 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 5 * 17 ^ 8) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 285719) (s := 42706224) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4857223) (s := 728378376) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near222 (by decide +kernel)
    · exact seed_of_checks (u := 82572791) (s := 12384804960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1403737447) (s := 210544056888) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near230 (by decide +kernel)
    · exact seed_of_checks (u := 23863536599) (s := 3579251339664) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 405680122183) (s := 60847275146856) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near231 (by decide +kernel)
    · exact seed_of_checks (u := 6896562077111) (s := 1034403679869120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 6 * 17 ^ 8) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2000033) (s := 298945746) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near256 (by decide +kernel)
    · exact seed_of_checks (u := 34000561) (s := 5098685779) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near340 (by decide +kernel)
    · exact seed_of_checks (u := 578009537) (s := 86694266340) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near355 (by decide +kernel)
    · exact seed_of_checks (u := 9826162129) (s := 1473819135877) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near376 (by decide +kernel)
    · exact seed_of_checks (u := 167044756193) (s := 25054941918006) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2839760855281) (s := 425934029214199) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near377 (by decide +kernel)
    · exact seed_of_checks (u := 48275934539777) (s := 7240878513249480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near378 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 7 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 14000231) (s := 2092622400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near402 (by decide +kernel)
    · exact seed_of_checks (u := 238003927) (s := 35690837600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near481 (by decide +kernel)
    · exact seed_of_checks (u := 4046066759) (s := 606860496000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near486 (by decide +kernel)
    · exact seed_of_checks (u := 68783134903) (s := 10316744688800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near502 (by decide +kernel)
    · exact seed_of_checks (u := 1169313293351) (s := 175384775966400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 19878325986967) (s := 2981541307685600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near503 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 8 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 98001617) (s := 14648358978) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1666027489) (s := 249835900347) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near504 (by decide +kernel)
    · exact seed_of_checks (u := 28322467313) (s := 4248024103620) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 481481944321) (s := 72217223559261) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near505 (by decide +kernel)
    · exact seed_of_checks (u := 8185193053457) (s := 1227693614305158) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 9 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 686011319) (s := 102538515024) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near512 (by decide +kernel)
    · exact seed_of_checks (u := 11662192423) (s := 1748851339576) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near539 (by decide +kernel)
    · exact seed_of_checks (u := 198257271191) (s := 29736169356960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near541 (by decide +kernel)
    · exact seed_of_checks (u := 3370373610247) (s := 505520575652488) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near542 (by decide +kernel)
    · exact seed_of_checks (u := 57296351374199) (s := 8593855482676464) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 10 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 4802079233) (s := 717769607346) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near545 (by decide +kernel)
    · exact seed_of_checks (u := 81635346961) (s := 12241959414179) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near557 (by decide +kernel)
    · exact seed_of_checks (u := 1387800898337) (s := 208153186130340) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near558 (by decide +kernel)
    · exact seed_of_checks (u := 23592615271729) (s := 3538644040305077) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near559 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 11 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 33614554631) (s := 5024387253600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 571447428727) (s := 85693715936400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near560 (by decide +kernel)
    · exact seed_of_checks (u := 9714606288359) (s := 1457072303544000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 12 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 235301882417) (s := 35170710777378) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near561 (by decide +kernel)
    · exact seed_of_checks (u := 4000132001089) (s := 599856011591947) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near562 (by decide +kernel)
    · exact seed_of_checks (u := 68002244018513) (s := 10199506125439620) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near563 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 13 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1647113176919) (s := 246194975443824) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near564 (by decide +kernel)
    · exact seed_of_checks (u := 28000924007623) (s := 4198992081180776) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near565 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 14 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 11529792238433) (s := 1723364828108946) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 15 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 80708545669031) (s := 12063553796764800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (h17 : ¬ (a = 4 ∧ 19 = 17 ∧ b = 2)) (h19 : ¬ (a = 4 ∧ 19 ≤ 19))
    (h : 81 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  have hmax : a ≤ 14 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 15 * 19 ^ 1) * (19+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 19) hbig hb) h)
  interval_cases a
  · exact (h19 ⟨rfl,by decide⟩).elim
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 5 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 319333) (s := 47451360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6067327) (s := 903948408) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 115279213) (s := 17177392320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2190305047) (s := 326372826648) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 41615795893) (s := 6201086078880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 790700121967) (s := 117820637871288) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 15023302317373) (s := 2238592121927040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 6 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2235331) (s := 332161940) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near596 (by decide +kernel)
    · exact seed_of_checks (u := 42471289) (s := 6327684957) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near608 (by decide +kernel)
    · exact seed_of_checks (u := 806954491) (s := 120242622280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near625 (by decide +kernel)
    · exact seed_of_checks (u := 15332135329) (s := 2284626431417) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near629 (by decide +kernel)
    · exact seed_of_checks (u := 291310571251) (s := 43407918805020) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 5534900853769) (s := 824750473903477) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near630 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 7 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15647317) (s := 2325136000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near672 (by decide +kernel)
    · exact seed_of_checks (u := 297299023) (s := 44293840800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near681 (by decide +kernel)
    · exact seed_of_checks (u := 5648681437) (s := 841699232000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near690 (by decide +kernel)
    · exact seed_of_checks (u := 107324947303) (s := 15992401664800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near692 (by decide +kernel)
    · exact seed_of_checks (u := 2039173998757) (s := 303855747888000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 38744305976383) (s := 5773259326128800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near693 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 8 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 109531219) (s := 16275954420) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2081093161) (s := 310056931701) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 39540770059) (s := 5891895500040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 751274631121) (s := 111946828298481) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14274217991299) (s := 2126990551468860) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 9 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 766718533) (s := 113931683360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near709 (by decide +kernel)
    · exact seed_of_checks (u := 14567652127) (s := 2170398568008) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near715 (by decide +kernel)
    · exact seed_of_checks (u := 276785390413) (s := 41243269376320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near717 (by decide +kernel)
    · exact seed_of_checks (u := 5258922417847) (s := 783627814734248) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near718 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 10 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5367029731) (s := 797521785940) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near724 (by decide +kernel)
    · exact seed_of_checks (u := 101973564889) (s := 15192790022157) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near725 (by decide +kernel)
    · exact seed_of_checks (u := 1937497732891) (s := 288702886510280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near726 (by decide +kernel)
    · exact seed_of_checks (u := 36812456924929) (s := 5485394719784617) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near727 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 11 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 37569208117) (s := 5582652504000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 713814954223) (s := 106349530201200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 13562484130237) (s := 2020920206448000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 12 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 262984456819) (s := 39078567530420) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near729 (by decide +kernel)
    · exact seed_of_checks (u := 4996704679561) (s := 744446711454501) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near730 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 13 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1840891197733) (s := 273549972715360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near731 (by decide +kernel)
    · exact seed_of_checks (u := 34976932756927) (s := 5211126980227608) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near732 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 14 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 12886238384131) (s := 1914849809009940) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (h17 : ¬ (a = 4 ∧ 23 = 17 ∧ b = 2)) (h19 : ¬ (a = 4 ∧ 19 ≤ 23))
    (h : 81 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  have hmax : a ≤ 14 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 15 * 23 ^ 1) * (23+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 23) hbig hb) h)
  interval_cases a
  · exact (h19 ⟨rfl,by decide⟩).elim
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 5 * 23 ^ 7) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 386561) (s := 56941632) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near733 (by decide +kernel)
    · exact seed_of_checks (u := 8890903) (s := 1312030104) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near734 (by decide +kernel)
    · exact seed_of_checks (u := 204490769) (s := 30179064960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near735 (by decide +kernel)
    · exact seed_of_checks (u := 4703287687) (s := 694120866648) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near736 (by decide +kernel)
    · exact seed_of_checks (u := 108175616801) (s := 15964782305472) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2488039186423) (s := 367189995398424) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near737 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 6 * 23 ^ 7) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2705927) (s := 398594328) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near738 (by decide +kernel)
    · exact seed_of_checks (u := 62236321) (s := 9184277641) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near739 (by decide +kernel)
    · exact seed_of_checks (u := 1431435383) (s := 211254993840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near740 (by decide +kernel)
    · exact seed_of_checks (u := 32923013809) (s := 4858881466417) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near741 (by decide +kernel)
    · exact seed_of_checks (u := 757229317607) (s := 111754290335688) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 17416274304961) (s := 2570348694328921) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near742 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 7 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 18941489) (s := 2790163200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near749 (by decide +kernel)
    · exact seed_of_checks (u := 435654247) (s := 64290010400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near751 (by decide +kernel)
    · exact seed_of_checks (u := 10020047681) (s := 1478786496000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near752 (by decide +kernel)
    · exact seed_of_checks (u := 230461096663) (s := 34012205664800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near753 (by decide +kernel)
    · exact seed_of_checks (u := 5300605223249) (s := 782280846547200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 8 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 132590423) (s := 19531145304) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3049579729) (s := 450030139713) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 70140333767) (s := 10351507011120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1613227676641) (s := 238085475053481) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near754 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 9 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 928132961) (s := 136718020032) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near755 (by decide +kernel)
    · exact seed_of_checks (u := 21347058103) (s := 3150211044904) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near756 (by decide +kernel)
    · exact seed_of_checks (u := 490982336369) (s := 72460550616960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near757 (by decide +kernel)
    · exact seed_of_checks (u := 11292593736487) (s := 1666598360774248) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near758 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 10 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6496930727) (s := 957026143128) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near759 (by decide +kernel)
    · exact seed_of_checks (u := 149429406721) (s := 22051477381241) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near760 (by decide +kernel)
    · exact seed_of_checks (u := 3436876354583) (s := 507223855857840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near761 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 11 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45478515089) (s := 6699183004800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near762 (by decide +kernel)
    · exact seed_of_checks (u := 1046005847047) (s := 154360341735600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near763 (by decide +kernel)
    · exact seed_of_checks (u := 24058134482081) (s := 3550566992544000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near764 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 12 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 318349605623) (s := 46894281036504) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near765 (by decide +kernel)
    · exact seed_of_checks (u := 7322040929329) (s := 1080522392216113) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near766 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 13 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2228447239361) (s := 328259967258432) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near767 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 14 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15599130675527) (s := 2297819770811928) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near768 (by decide +kernel)

private lemma seeds29 {a b : ℕ} (ha : 4 ≤ a) (hb : 1 ≤ b)
    (h17 : ¬ (a = 4 ∧ 29 = 17 ∧ b = 2)) (h19 : ¬ (a = 4 ∧ 19 ≤ 29))
    (h : 81 * (7 ^ a * 29 ^ b) * (29+2) ^ 4 < NB) : Seed 29 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 14 * 29 ^ 1) * (29+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 29) hbig hb) h)
  interval_cases a
  · exact (h19 ⟨rfl,by decide⟩).elim
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 5 * 29 ^ 7) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 487403) (s := 71177040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near769 (by decide +kernel)
    · exact seed_of_checks (u := 14134687) (s := 2066506728) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near770 (by decide +kernel)
    · exact seed_of_checks (u := 409905923) (s := 59931067680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near771 (by decide +kernel)
    · exact seed_of_checks (u := 11887271767) (s := 1738003335288) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near772 (by decide +kernel)
    · exact seed_of_checks (u := 344730881243) (s := 50402099095920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 9997195556047) (s := 1461660876154248) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near773 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 6 * 29 ^ 6) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 3411821) (s := 498242910) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 98942809) (s := 14465652487) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2869341461) (s := 419520530220) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 83210902369) (s := 12166111984477) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2413116168701) (s := 352817264157930) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 7 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 23882747) (s := 3487704000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near774 (by decide +kernel)
    · exact seed_of_checks (u := 692599663) (s := 101259672800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near775 (by decide +kernel)
    · exact seed_of_checks (u := 20085390227) (s := 2936646768000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near776 (by decide +kernel)
    · exact seed_of_checks (u := 582476316583) (s := 85162872528800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near777 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 8 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 167179229) (s := 24413931630) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4848197641) (s := 708817814991) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near778 (by decide +kernel)
    · exact seed_of_checks (u := 140597731589) (s := 20556530432460) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4077334216081) (s := 596140196339061) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near779 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 9 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1170254603) (s := 170897525040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near780 (by decide +kernel)
    · exact seed_of_checks (u := 33937383487) (s := 4961724810328) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near781 (by decide +kernel)
    · exact seed_of_checks (u := 984184121123) (s := 143895716083680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near782 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 10 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 8191782221) (s := 1196282678910) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near783 (by decide +kernel)
    · exact seed_of_checks (u := 237561684409) (s := 34732073777687) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near784 (by decide +kernel)
    · exact seed_of_checks (u := 6889288847861) (s := 1007270015642220) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near785 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 11 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 57342475547) (s := 8373978756000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near786 (by decide +kernel)
    · exact seed_of_checks (u := 1662931790863) (s := 243124516549200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near787 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 12 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 401397328829) (s := 58617851295630) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near788 (by decide +kernel)
    · exact seed_of_checks (u := 11640522536041) (s := 1701871615949791) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near789 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 13 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2809781301803) (s := 410324959073040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma sig37 (a : ℕ) : ∑ d ∈ (81 * 7 ^ a).divisors, d = 121 * sigmaPE 7 a := by
  rw [sig_mul_pow (by decide) (by decide), show (81 : ℕ) = 3 ^ 4 by decide,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd250 {a : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 81 * 7 ^ a := by
  rw [show 81 * 7 ^ a = 3 ^ 4 * 7 ^ a by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (3969 * p ^ (k+1)))
    (seeds : ∀ {a b}, 4 ≤ a → 1 ≤ b →
      ¬ (a = 4 ∧ p = 17 ∧ b = 2) → ¬ (a = 4 ∧ 19 ≤ p) → 81 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha : 4 ≤ a)
    (h17 : ¬ (a = 4 ∧ p = 17 ∧ b = 2)) (h19 : ¬ (a = 4 ∧ 19 ≤ p))
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 81 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (81 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (81 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have ha2 : 2 ≤ a := by omega
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h49 : 7 ^ 2 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha2
    exact le_trans (by decide : 91 ≤ 7 ^ 2 * 17) (Nat.mul_le_mul h49 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 3969 ∣ 81 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 81 (dvd_mul_of_dvd_left (pow_dvd_pow 7 ha2) _)
  have hcov : Cov (81 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (81 * p ^ b * 7 ^ 2) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 81 * p ^ (j + 1) * 7 ^ 2 = 3969 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 81 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 81) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h45 : 45 ≤ 81 * p ^ b := by
      have : 0 < p ^ b := by positivity
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 2 + j := ⟨a-2, by omega⟩
    rw [show 81 * (7 ^ (2+j) * p ^ b) = 81 * p ^ b * 7 ^ (2+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 81) _) h45 hnd hstart j
  have hsig : ∑ d ∈ (81 * (7 ^ a * p ^ b)).divisors, d = 121 * sigmaPE 7 a * sigmaPE p b :=
    sig_step hp (nd250 p hp hp17) (sig37 a)
  have small : 81 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 81 * (7 ^ a * p ^ b) * (p+2) ^ 4 =
      81 * (7 ^ a * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds ha hb h17 h19 small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound31 {a q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h31 : 31 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (81 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h37 : 37 ≤ q1 := prime_gap hp1 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q2 := prime_gap hp2 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q3 := by omega
  have h47 : 47 ≤ q4 := prime_gap hp4 (a := 45) (by omega) (by decide)
  have s0 := sig37 a
  have s1 := sig_step (e := e0) hp0 (nd250 q0 hp0 (by omega)) s0
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 31) h31 e0).le
  have s2 := sig_step (e := e1) hp1 (nd_step hp1 hp0 (by omega) (nd250 q1 hp1 (by omega))) s1
  have b1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 37) h37 e1).le
  have s3 := sig_step (e := e2) hp2 (nd_step hp2 hp1 (by omega) (nd_step hp2 hp0 (by omega) (nd250 q2 hp2 (by omega)))) s2
  have b2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 41) h41 e2).le
  have s4 := sig_step (e := e3) hp3 (nd_step hp3 hp2 (by omega) (nd_step hp3 hp1 (by omega) (nd_step hp3 hp0 (by omega) (nd250 q3 hp3 (by omega))))) s3
  have b3 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) h43 e3).le
  have s5 := sig_step (e := e4) hp4 (nd_step hp4 hp3 (by omega) (nd_step hp4 hp2 (by omega) (nd_step hp4 hp1 (by omega) (nd_step hp4 hp0 (by omega) (nd250 q4 hp4 (by omega)))))) s4
  have b4 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 47) h47 e4).le
  have b7 := (sigmaPE_mul_sub_lt (by decide : 1 ≤ 7) a).le
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 121 b7) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (121 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 ≤ (2 * (81 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by
    calc (121 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 =
          (121 * (sigmaPE 7 a * (7 - 1))) * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ (121 * (7 * 7 ^ a)) * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (121 * 7 * 95041567) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (162 * 500774400) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (81 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 81 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro at17 at19 xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  have he3 : e3 = 4 := (he3_eq rfl).symm
  subst e3
  change 4 ≤ a at ha
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, h2, hp, hodd, hb, rest⟩
  by_cases h17 : a = 4 ∧ p = 17 ∧ b = 2
  · rcases h17 with ⟨rfl, rfl, rfl⟩
    exact at17 [(3,4),(7,4),(17,2)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)]
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
         (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩
           (.cons ⟨hp, rfl, le_rfl, fun _ => rfl⟩ .nil)), rest, rfl⟩ hpair hn hW hdef
  by_cases h19 : a = 4 ∧ 19 ≤ p
  · rcases h19 with ⟨rfl, h19⟩
    exact at19 [(3,4),(7,4)] [(p,b),(q1,e1),(q2,e2),(q3,e3),(q4,e4)]
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
         (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩ .nil),
         ⟨h19,h2,hp,hodd,hb,rest⟩, rfl⟩ hpair hn hW hdef
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 81 * (7 ^ a * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp31 : 31 ≤ p
  · exact FivePrimes.bound31 hp hq1 hq2 hq3 hq4 hp31 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 ha h17 h19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 ha h17 h19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 ha h17 h19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 ha h17 h19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
