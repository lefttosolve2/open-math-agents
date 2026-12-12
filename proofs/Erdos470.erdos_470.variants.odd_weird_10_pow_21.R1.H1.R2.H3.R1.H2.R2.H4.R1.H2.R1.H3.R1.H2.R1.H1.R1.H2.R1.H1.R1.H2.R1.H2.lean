import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
Use the hypotheses for a ≥ 4, and for a = 3 with p = 17 or p^b = 19.
The estimates from 7/6 and 31,37,41,43,47 imply p < 31. At 3969·p lift
coverage with margin 46 through p, then through 7 using residues from
1,3,9. Check the remaining four lifts and ten small differences on the
55 exponent pairs left by the size bound.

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
private theorem near0 : Good 2 273916223 44261690616 31 NB :=
  (chkN_sound [] sk_nil 2 273916223 44261690616 31 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 230363543543 37225606320936 31 NB :=
  (chkN_sound [] sk_nil 2 230363543543 37225606320936 31 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 300793560263 48495008798280 33 NB :=
  (chkN_sound [] sk_nil 2 300793560263 48495008798280 33 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 12051011 1931049648 39 NB :=
  (chkN_sound [] sk_nil 2 12051011 1931049648 39 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 16497834059 2645538017760 39 NB :=
  (chkN_sound [] sk_nil 2 16497834059 2645538017760 39 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 610419860183 97884957474216 39 NB :=
  (chkN_sound [] sk_nil 2 610419860183 97884957474216 39 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 835664788590527 134004508713251352 39 NB :=
  (chkN_sound [] sk_nil 2 835664788590527 134004508713251352 39 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 547506743 87557856408 43 NB :=
  (chkN_sound [] sk_nil 2 547506743 87557856408 43 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 920358834983 147186890939880 43 NB :=
  (chkN_sound [] sk_nil 2 920358834983 147186890939880 43 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 1547123201606423 247421165804256312 43 NB :=
  (chkN_sound [] sk_nil 2 1547123201606423 247421165804256312 43 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 1133772143 179943336936 61 NB :=
  (chkN_sound [] sk_nil 2 1133772143 179943336936 61 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 3946660829783 626385804899976 61 NB :=
  (chkN_sound [] sk_nil 2 3946660829783 626385804899976 61 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 19867883 3150659952 63 NB :=
  (chkN_sound [] sk_nil 2 19867883 3150659952 63 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 73928392643 11726756341344 63 NB :=
  (chkN_sound [] sk_nil 2 73928392643 11726756341344 63 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 4509631951223 715332187639080 63 NB :=
  (chkN_sound [] sk_nil 2 4509631951223 715332187639080 63 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 6563280563063 1039536926115336 69 NB :=
  (chkN_sound [] sk_nil 2 6563280563063 1039536926115336 69 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 1641868823 259827811848 73 NB :=
  (chkN_sound [] sk_nil 2 1641868823 259827811848 73 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 8276660736743 1309795658356680 73 NB :=
  (chkN_sound [] sk_nil 2 8276660736743 1309795658356680 73 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 23776319 3760465104 75 NB :=
  (chkN_sound [] sk_nil 2 23776319 3760465104 75 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 126704003951 20043279004320 75 NB :=
  (chkN_sound [] sk_nil 2 126704003951 20043279004320 75 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 9249392288423 1463159418132456 75 NB :=
  (chkN_sound [] sk_nil 2 9249392288423 1463159418132456 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 3 325703 50817096 25 NB :=
  (good_split (chkN_sound [(2, 273916223, 44261690616, 31), (2, 230363543543, 37225606320936, 31), (2, 300793560263, 48495008798280, 33), (2, 12051011, 1931049648, 39), (2, 16497834059, 2645538017760, 39), (2, 610419860183, 97884957474216, 39), (2, 835664788590527, 134004508713251352, 39), (2, 547506743, 87557856408, 43), (2, 920358834983, 147186890939880, 43), (2, 1547123201606423, 247421165804256312, 43)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 325703 50817096 25 43 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1133772143, 179943336936, 61), (2, 3946660829783, 626385804899976, 61), (2, 19867883, 3150659952, 63), (2, 73928392643, 11726756341344, 63), (2, 4509631951223, 715332187639080, 63), (2, 6563280563063, 1039536926115336, 69), (2, 1641868823, 259827811848, 73), (2, 8276660736743, 1309795658356680, 73), (2, 23776319, 3760465104, 75), (2, 126704003951, 20043279004320, 75), (2, 9249392288423, 1463159418132456, 75)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil))))))))))) 3 325703 50817096 43 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 325703 50817096 75 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 2 6300073129 1019863121277 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 6300073129 1019863121277 31 1571 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6300073129 1019863121277 1571 2547 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6300073129 1019863121277 2547 NB (by decide +kernel) rfl (by decide))))

private theorem near23 : Good 2 5298361501489 857740012311567 31 NB :=
  (chkN_sound [] sk_nil 2 5298361501489 857740012311567 31 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 232226239 37469138784 33 NB :=
  (chkN_sound [] sk_nil 2 232226239 37469138784 33 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 223169415679 36045311510208 33 NB :=
  (chkN_sound [] sk_nil 2 223169415679 36045311510208 33 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 6918251886049 1117405827727035 33 NB :=
  (chkN_sound [] sk_nil 2 6918251886049 1117405827727035 33 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 322120267 51520065828 45 NB :=
  (chkN_sound [] sk_nil 2 322120267 51520065828 45 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 595600373683 95312121781800 45 NB :=
  (chkN_sound [] sk_nil 2 595600373683 95312121781800 45 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 25610816068369 4098422407527987 45 NB :=
  (chkN_sound [] sk_nil 2 25610816068369 4098422407527987 45 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 16547992321 2642745194859 49 NB :=
  (chkN_sound [] sk_nil 2 16547992321 2642745194859 49 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 36554515037089 5837880339151707 49 NB :=
  (chkN_sound [] sk_nil 2 36554515037089 5837880339151707 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 3 7491169 1170910587 25 NB :=
  (good_split (chkN_sound [(2, 6300073129, 1019863121277, 31), (2, 5298361501489, 857740012311567, 31), (2, 232226239, 37469138784, 33), (2, 223169415679, 36045311510208, 33), (2, 6918251886049, 1117405827727035, 33), (2, 322120267, 51520065828, 45), (2, 595600373683, 95312121781800, 45), (2, 25610816068369, 4098422407527987, 45), (2, 16547992321, 2642745194859, 49), (2, 36554515037089, 5837880339151707, 49)] (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 sk_nil)))))))))) 3 7491169 1170910587 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7491169 1170910587 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 2 144901681967 23458696026480 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 144901681967 23458696026480 31 1655 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 144901681967 23458696026480 1655 2643 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 144901681967 23458696026480 2643 NB (by decide +kernel) rfl (by decide))))

private theorem near34 : Good 2 5132896560617 829107346129920 33 NB :=
  (chkN_sound [] sk_nil 2 5132896560617 829107346129920 33 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 6374984819 1023456313440 39 NB :=
  (chkN_sound [] sk_nil 2 6374984819 1023456313440 39 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 322912106036807 51879027461334480 39 NB :=
  (chkN_sound [] sk_nil 2 322912106036807 51879027461334480 39 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 289631067047 46405663896240 43 NB :=
  (chkN_sound [] sk_nil 2 289631067047 46405663896240 43 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 486869823706007 78009052198136400 43 NB :=
  (chkN_sound [] sk_nil 2 486869823706007 78009052198136400 43 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 7408766141 1185054678720 45 NB :=
  (chkN_sound [] sk_nil 2 7408766141 1185054678720 45 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 13698808594709 2192351155632000 45 NB :=
  (chkN_sound [] sk_nil 2 13698808594709 2192351155632000 45 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 589048769572487 94271126625236880 45 NB :=
  (chkN_sound [] sk_nil 2 589048769572487 94271126625236880 45 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 380603823383 60787918406160 49 NB :=
  (chkN_sound [] sk_nil 2 380603823383 60787918406160 49 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 840753845853047 134281804546129680 49 NB :=
  (chkN_sound [] sk_nil 2 840753845853047 134281804546129680 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 3 172296887 26933060880 25 NB :=
  (good_split (chkN_sound [(2, 144901681967, 23458696026480, 31), (2, 5132896560617, 829107346129920, 33), (2, 6374984819, 1023456313440, 39), (2, 322912106036807, 51879027461334480, 39), (2, 289631067047, 46405663896240, 43), (2, 486869823706007, 78009052198136400, 43), (2, 7408766141, 1185054678720, 45), (2, 13698808594709, 2192351155632000, 45), (2, 589048769572487, 94271126625236880, 45), (2, 380603823383, 60787918406160, 49), (2, 840753845853047, 134281804546129680, 49)] (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 sk_nil))))))))))) 3 172296887 26933060880 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 172296887 26933060880 49 NB (by decide +kernel) rfl (by decide)))

private theorem near45 : Good 2 114922023629 18583875528570 31 NB :=
  (chkN_sound [] sk_nil 2 114922023629 18583875528570 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near46 : Good 2 3332738685241 539551852846149 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 3332738685241 539551852846149 31 1629 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3332738685241 539551852846149 1629 NB (by decide +kernel) rfl (by decide)))

private theorem near47 : Good 2 122847680431 19822800563808 33 NB :=
  (chkN_sound [] sk_nil 2 122847680431 19822800563808 33 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 3808278093361 615126279995667 33 NB :=
  (chkN_sound [] sk_nil 2 3808278093361 615126279995667 33 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 6661514542081 1067333917857537 43 NB :=
  (chkN_sound [] sk_nil 2 6661514542081 1067333917857537 43 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 170401621243 27256350775236 45 NB :=
  (chkN_sound [] sk_nil 2 170401621243 27256350775236 45 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 7327269713449 1172642545852767 45 NB :=
  (chkN_sound [] sk_nil 2 7327269713449 1172642545852767 45 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 315072597678307 50424248934186600 45 NB :=
  (chkN_sound [] sk_nil 2 315072597678307 50424248934186600 45 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 186252934847 29734200845712 49 NB :=
  (chkN_sound [] sk_nil 2 186252934847 29734200845712 49 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 8753887937809 1398126902266083 49 NB :=
  (chkN_sound [] sk_nil 2 8753887937809 1398126902266083 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near55 : Good 3 3962828401 619462517619 25 NB :=
  (good_split (chkN_sound [(2, 114922023629, 18583875528570, 31), (2, 3332738685241, 539551852846149, 31), (2, 122847680431, 19822800563808, 33), (2, 3808278093361, 615126279995667, 33), (2, 6661514542081, 1067333917857537, 43), (2, 170401621243, 27256350775236, 45), (2, 7327269713449, 1172642545852767, 45), (2, 315072597678307, 50424248934186600, 45), (2, 186252934847, 29734200845712, 49), (2, 8753887937809, 1398126902266083, 49)] (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 sk_nil)))))))))) 3 3962828401 619462517619 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3962828401 619462517619 49 NB (by decide +kernel) rfl (by decide)))

private theorem near56 : Good 2 153032544361417 24249483475178478 75 NB :=
  (chkN_sound [] sk_nil 2 153032544361417 24249483475178478 75 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 3 2096336224129 327695722637547 25 NB :=
  (chkN_sound [(2, 153032544361417, 24249483475178478, 75)] (sk_cons near56 sk_nil) 3 2096336224129 327695722637547 25 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 769659823709 122356196842770 39 NB :=
  (chkN_sound [] sk_nil 2 769659823709 122356196842770 39 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 690334589 109447320510 43 NB :=
  (chkN_sound [] sk_nil 2 690334589 109447320510 43 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 1160452444109 183983613674850 43 NB :=
  (chkN_sound [] sk_nil 2 1160452444109 183983613674850 43 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 1950720558547229 309276457255320390 43 NB :=
  (chkN_sound [] sk_nil 2 1950720558547229 309276457255320390 43 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 17658767 2794940280 45 NB :=
  (chkN_sound [] sk_nil 2 17658767 2794940280 45 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 32651060183 5170639518000 45 NB :=
  (chkN_sound [] sk_nil 2 32651060183 5170639518000 45 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 1403995587869 222337562795370 45 NB :=
  (chkN_sound [] sk_nil 2 1403995587869 222337562795370 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 3 410669 63521370 31 NB :=
  (good_split (chkN_sound [(2, 769659823709, 122356196842770, 39), (2, 690334589, 109447320510, 43), (2, 1160452444109, 183983613674850, 43), (2, 1950720558547229, 309276457255320390, 43), (2, 17658767, 2794940280, 45), (2, 32651060183, 5170639518000, 45), (2, 1403995587869, 222337562795370, 45)] (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 sk_nil))))))) 3 410669 63521370 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 410669 63521370 45 NB (by decide +kernel) rfl (by decide)))

private theorem near66 : Good 2 440647837 70081010142 39 NB :=
  (chkN_sound [] sk_nil 2 440647837 70081010142 39 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 603246888853 96010983894540 39 NB :=
  (chkN_sound [] sk_nil 2 603246888853 96010983894540 39 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 22320134887561 3552408248335089 39 NB :=
  (chkN_sound [] sk_nil 2 22320134887561 3552408248335089 39 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 20019703081 3177620538807 43 NB :=
  (chkN_sound [] sk_nil 2 20019703081 3177620538807 43 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 512104243 81146432796 45 NB :=
  (chkN_sound [] sk_nil 2 512104243 81146432796 45 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 22020482449 3491140847337 45 NB :=
  (chkN_sound [] sk_nil 2 22020482449 3491140847337 45 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 946880745307 150120900672600 45 NB :=
  (chkN_sound [] sk_nil 2 946880745307 150120900672600 45 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 40715872048201 6455200573158909 45 NB :=
  (chkN_sound [] sk_nil 2 40715872048201 6455200573158909 45 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 1750782498072643 277573626490070196 45 NB :=
  (chkN_sound [] sk_nil 2 1750782498072643 277573626490070196 45 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 559741847 88523381232 49 NB :=
  (chkN_sound [] sk_nil 2 559741847 88523381232 49 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 26307866809 4162443155013 49 NB :=
  (chkN_sound [] sk_nil 2 26307866809 4162443155013 49 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 58114077781081 9194925452804949 49 NB :=
  (chkN_sound [] sk_nil 2 58114077781081 9194925452804949 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near78 : Good 3 11909401 1844237109 31 NB :=
  (good_split (chkN_sound [(2, 440647837, 70081010142, 39), (2, 603246888853, 96010983894540, 39), (2, 22320134887561, 3552408248335089, 39), (2, 20019703081, 3177620538807, 43), (2, 512104243, 81146432796, 45), (2, 22020482449, 3491140847337, 45), (2, 946880745307, 150120900672600, 45), (2, 40715872048201, 6455200573158909, 45), (2, 1750782498072643, 277573626490070196, 45), (2, 559741847, 88523381232, 49), (2, 26307866809, 4162443155013, 49), (2, 58114077781081, 9194925452804949, 49)] (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 sk_nil)))))))))))) 3 11909401 1844237109 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11909401 1844237109 49 NB (by decide +kernel) rfl (by decide)))

private theorem near79 : Good 2 14851023047 2353339715760 45 NB :=
  (chkN_sound [] sk_nil 2 14851023047 2353339715760 45 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 1180760289397829 187208227873701540 45 NB :=
  (chkN_sound [] sk_nil 2 1180760289397829 187208227873701540 45 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 762928137461 120715630419780 49 NB :=
  (chkN_sound [] sk_nil 2 762928137461 120715630419780 49 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 1685308255651349 266663394876983940 49 NB :=
  (chkN_sound [] sk_nil 2 1685308255651349 266663394876983940 49 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 1202242121549 189390362125140 61 NB :=
  (chkN_sound [] sk_nil 2 1202242121549 189390362125140 61 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 3 345372629 53484993540 31 NB :=
  (chkN_sound [(2, 14851023047, 2353339715760, 45), (2, 1180760289397829, 187208227873701540, 45), (2, 762928137461, 120715630419780, 49), (2, 1685308255651349, 266663394876983940, 49), (2, 1202242121549, 189390362125140, 61)] (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 sk_nil))))) 3 345372629 53484993540 31 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 430679668363 68246944921716 45 NB :=
  (chkN_sound [] sk_nil 2 430679668363 68246944921716 45 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 796326706803187 126256848105174600 45 NB :=
  (chkN_sound [] sk_nil 2 796326706803187 126256848105174600 45 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 470742893327 74451212641872 49 NB :=
  (chkN_sound [] sk_nil 2 470742893327 74451212641872 49 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 22124915986369 3500758061098023 49 NB :=
  (chkN_sound [] sk_nil 2 22124915986369 3500758061098023 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near89 : Good 3 10015806241 1551066930039 31 NB :=
  (good_split (chkN_sound [(2, 430679668363, 68246944921716, 45), (2, 796326706803187, 126256848105174600, 45), (2, 470742893327, 74451212641872, 49), (2, 22124915986369, 3500758061098023, 49)] (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 sk_nil)))) 3 10015806241 1551066930039 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10015806241 1551066930039 55 NB (by decide +kernel) rfl (by decide)))

private theorem near90 : Good 2 811694359 128262350304 45 NB :=
  (chkN_sound [] sk_nil 2 811694359 128262350304 45 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 34902857437 5515348819200 45 NB :=
  (chkN_sound [] sk_nil 2 34902857437 5515348819200 45 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 1500822869791 237160066981728 45 NB :=
  (chkN_sound [] sk_nil 2 1500822869791 237160066981728 45 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 64535383401013 10197882947970432 45 NB :=
  (chkN_sound [] sk_nil 2 64535383401013 10197882947970432 45 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 20632577 3252294144 49 NB :=
  (chkN_sound [] sk_nil 2 20632577 3252294144 49 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 969731119 152925580896 49 NB :=
  (chkN_sound [] sk_nil 2 969731119 152925580896 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 3 438991 67756128 33 NB :=
  (good_split (chkN_sound [(2, 811694359, 128262350304, 45), (2, 34902857437, 5515348819200, 45), (2, 1500822869791, 237160066981728, 45), (2, 64535383401013, 10197882947970432, 45), (2, 20632577, 3252294144, 49), (2, 969731119, 152925580896, 49)] (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 sk_nil)))))) 3 438991 67756128 33 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 438991 67756128 49 NB (by decide +kernel) rfl (by decide)))

private theorem near97 : Good 3 13608721 2102557347 33 NB :=
  (chkN_sound [] sk_nil 3 13608721 2102557347 33 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 3 421870351 65181395136 33 NB :=
  (chkN_sound [] sk_nil 3 421870351 65181395136 33 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 3 13077980881 2020625366595 33 NB :=
  (chkN_sound [] sk_nil 3 13077980881 2020625366595 33 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 3 523957 80460402 39 NB :=
  (chkN_sound [] sk_nil 3 523957 80460402 39 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 3 67266226156801 10309215241844013 43 NB :=
  (chkN_sound [] sk_nil 3 67266226156801 10309215241844013 43 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 3 608923 93164676 45 NB :=
  (chkN_sound [] sk_nil 3 608923 93164676 45 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 3 26183689 4008198447 45 NB :=
  (chkN_sound [] sk_nil 3 26183689 4008198447 45 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 3 1125898627 172354650600 45 NB :=
  (chkN_sound [] sk_nil 3 1125898627 172354650600 45 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 3 48413640961 7411252093179 45 NB :=
  (chkN_sound [] sk_nil 3 48413640961 7411252093179 45 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 3 2081786561323 318683842124076 45 NB :=
  (chkN_sound [] sk_nil 3 2081786561323 318683842124076 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 4 14161 2117379 19 NB :=
  (good_split (chkN_sound [(3, 325703, 50817096, 25), (3, 7491169, 1170910587, 25), (3, 172296887, 26933060880, 25), (3, 3962828401, 619462517619, 25), (3, 2096336224129, 327695722637547, 25), (3, 410669, 63521370, 31), (3, 11909401, 1844237109, 31), (3, 345372629, 53484993540, 31), (3, 10015806241, 1551066930039, 31), (3, 438991, 67756128, 33), (3, 13608721, 2102557347, 33), (3, 421870351, 65181395136, 33), (3, 13077980881, 2020625366595, 33)] (sk_cons near21 (sk_cons near32 (sk_cons near44 (sk_cons near55 (sk_cons near57 (sk_cons near65 (sk_cons near78 (sk_cons near84 (sk_cons near89 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 sk_nil))))))))))))) 4 14161 2117379 19 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 523957, 80460402, 39), (3, 67266226156801, 10309215241844013, 43), (3, 608923, 93164676, 45), (3, 26183689, 4008198447, 45), (3, 1125898627, 172354650600, 45), (3, 48413640961, 7411252093179, 45), (3, 2081786561323, 318683842124076, 45)] (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 sk_nil))))))) 4 14161 2117379 33 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 14161 2117379 45 NB (by decide +kernel) rfl (by decide))))

private theorem near108 : Good 2 79161788447 12794223736008 31 NB :=
  (chkN_sound [] sk_nil 2 79161788447 12794223736008 31 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 86929338916007 14017900898267640 33 NB :=
  (chkN_sound [] sk_nil 2 86929338916007 14017900898267640 33 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 3482742179 558186569424 39 NB :=
  (chkN_sound [] sk_nil 2 3482742179 558186569424 39 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 4767874043051 764715600110880 39 NB :=
  (chkN_sound [] sk_nil 2 4767874043051 764715600110880 39 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 176411339592887 28294491893222808 39 NB :=
  (chkN_sound [] sk_nil 2 176411339592887 28294491893222808 39 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 158229448727 25309354187304 43 NB :=
  (chkN_sound [] sk_nil 2 158229448727 25309354187304 43 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 265983703310087 42545641331908440 43 NB :=
  (chkN_sound [] sk_nil 2 265983703310087 42545641331908440 43 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 4047511181 646321290912 45 NB :=
  (chkN_sound [] sk_nil 2 4047511181 646321290912 45 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 7483848173669 1195694388187200 45 NB :=
  (chkN_sound [] sk_nil 2 7483848173669 1195694388187200 45 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 321805471467767 51414873381169848 45 NB :=
  (chkN_sound [] sk_nil 2 321805471467767 51414873381169848 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 3 94128167 14689120248 25 NB :=
  (good_split (chkN_sound [(2, 79161788447, 12794223736008, 31), (2, 86929338916007, 14017900898267640, 33), (2, 3482742179, 558186569424, 39), (2, 4767874043051, 764715600110880, 39), (2, 176411339592887, 28294491893222808, 39), (2, 158229448727, 25309354187304, 43), (2, 265983703310087, 42545641331908440, 43), (2, 4047511181, 646321290912, 45), (2, 7483848173669, 1195694388187200, 45), (2, 321805471467767, 51414873381169848, 45)] (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 sk_nil)))))))))) 3 94128167 14689120248 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 94128167 14689120248 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near119 : Good 2 1820721134281 294800238583851 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 1820721134281 294800238583851 31 1751 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1820721134281 294800238583851 1751 NB (by decide +kernel) rfl (by decide)))

private theorem near120 : Good 2 80103070117 12861548870478 39 NB :=
  (chkN_sound [] sk_nil 2 80103070117 12861548870478 39 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 109661102990173 17620321952554860 39 NB :=
  (chkN_sound [] sk_nil 2 109661102990173 17620321952554860 39 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 93092757163 14892319744764 45 NB :=
  (chkN_sound [] sk_nil 2 93092757163 14892319744764 45 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 172128507994387 27550791527813400 45 NB :=
  (chkN_sound [] sk_nil 2 172128507994387 27550791527813400 45 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 4782369780769 763908310543917 49 NB :=
  (chkN_sound [] sk_nil 2 4782369780769 763908310543917 49 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 7536183434521 1198493277641121 61 NB :=
  (chkN_sound [] sk_nil 2 7536183434521 1198493277641121 61 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 132061818301 20984632367622 63 NB :=
  (chkN_sound [] sk_nil 2 132061818301 20984632367622 63 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 491402025898021 78104801672289084 63 NB :=
  (chkN_sound [] sk_nil 2 491402025898021 78104801672289084 63 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 10913502066481 1730555246704053 73 NB :=
  (chkN_sound [] sk_nil 2 10913502066481 1730555246704053 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near129 : Good 3 2164947841 338461812381 25 NB :=
  (good_split (chkN_sound [(2, 1820721134281, 294800238583851, 31), (2, 80103070117, 12861548870478, 39), (2, 109661102990173, 17620321952554860, 39), (2, 93092757163, 14892319744764, 45), (2, 172128507994387, 27550791527813400, 45), (2, 4782369780769, 763908310543917, 49), (2, 7536183434521, 1198493277641121, 61), (2, 132061818301, 20984632367622, 63), (2, 491402025898021, 78104801672289084, 63), (2, 10913502066481, 1730555246704053, 73)] (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 sk_nil)))))))))) 3 2164947841 338461812381 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2164947841 338461812381 73 NB (by decide +kernel) rfl (by decide)))

private theorem near130 : Good 2 83703378376583 13413957719271120 43 NB :=
  (chkN_sound [] sk_nil 2 83703378376583 13413957719271120 43 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 2141133414749 342550284183360 45 NB :=
  (chkN_sound [] sk_nil 2 2141133414749 342550284183360 45 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 109994504957687 17571272531860080 49 NB :=
  (chkN_sound [] sk_nil 2 109994504957687 17571272531860080 49 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 173332218993983 27567512643029040 61 NB :=
  (chkN_sound [] sk_nil 2 173332218993983 27567512643029040 61 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 3037421820923 482684491349280 63 NB :=
  (chkN_sound [] sk_nil 2 3037421820923 482684491349280 63 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 251010547529063 39805900068852720 73 NB :=
  (chkN_sound [] sk_nil 2 251010547529063 39805900068852720 73 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 3634947425039 576107296126560 75 NB :=
  (chkN_sound [] sk_nil 2 3634947425039 576107296126560 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near137 : Good 3 49793800343 7785233731440 25 NB :=
  (good_split (chkN_sound [(2, 83703378376583, 13413957719271120, 43), (2, 2141133414749, 342550284183360, 45), (2, 109994504957687, 17571272531860080, 49), (2, 173332218993983, 27567512643029040, 61), (2, 3037421820923, 482684491349280, 63), (2, 251010547529063, 39805900068852720, 73), (2, 3634947425039, 576107296126560, 75)] (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 sk_nil))))))) 3 49793800343 7785233731440 25 83 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 49793800343 7785233731440 83 NB (by decide +kernel) rfl (by decide)))

private theorem near138 : Good 2 35502979644559 5729951611833504 33 NB :=
  (chkN_sound [] sk_nil 2 35502979644559 5729951611833504 33 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 67570187065451 10743659272187820 61 NB :=
  (chkN_sound [] sk_nil 2 67570187065451 10743659272187820 61 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 83603790775897 13250513102364978 75 NB :=
  (chkN_sound [] sk_nil 2 83603790775897 13250513102364978 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near141 : Good 3 1145257407889 179060987869797 25 NB :=
  (good_split (chkN_sound [(2, 35502979644559, 5729951611833504, 33), (2, 67570187065451, 10743659272187820, 61), (2, 83603790775897, 13250513102364978, 75)] (sk_cons near138 (sk_cons near139 (sk_cons near140 sk_nil))) 3 1145257407889 179060987869797 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1145257407889 179060987869797 75 NB (by decide +kernel) rfl (by decide)))

private theorem near142 : Good 2 5103383663 807901613640 45 NB :=
  (chkN_sound [] sk_nil 2 5103383663 807901613640 45 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 405754724894141 64268591726462310 45 NB :=
  (chkN_sound [] sk_nil 2 405754724894141 64268591726462310 45 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 262171500269 41441680499670 49 NB :=
  (chkN_sound [] sk_nil 2 262171500269 41441680499670 49 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 579136844094221 91545553570985910 49 NB :=
  (chkN_sound [] sk_nil 2 579136844094221 91545553570985910 49 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 936468647177021 147666439162488510 55 NB :=
  (chkN_sound [] sk_nil 2 936468647177021 147666439162488510 55 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 413136710021 65017718497710 61 NB :=
  (chkN_sound [] sk_nil 2 413136710021 65017718497710 61 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 1438128887583101 226327779774547110 61 NB :=
  (chkN_sound [] sk_nil 2 1438128887583101 226327779774547110 61 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 7239683801 1138406819220 63 NB :=
  (chkN_sound [] sk_nil 2 7239683801 1138406819220 63 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 26938863423521 4237150181136840 63 NB :=
  (chkN_sound [] sk_nil 2 26938863423521 4237150181136840 63 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 1643270668834781 258466179410747550 63 NB :=
  (chkN_sound [] sk_nil 2 1643270668834781 258466179410747550 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near152 : Good 3 118683341 18361400310 31 NB :=
  (good_split (chkN_sound [(2, 5103383663, 807901613640, 45), (2, 405754724894141, 64268591726462310, 45), (2, 262171500269, 41441680499670, 49), (2, 579136844094221, 91545553570985910, 49), (2, 936468647177021, 147666439162488510, 55), (2, 413136710021, 65017718497710, 61), (2, 1438128887583101, 226327779774547110, 61), (2, 7239683801, 1138406819220, 63), (2, 26938863423521, 4237150181136840, 63), (2, 1643270668834781, 258466179410747550, 63)] (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 sk_nil)))))))))) 3 118683341 18361400310 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 118683341 18361400310 63 NB (by decide +kernel) rfl (by decide)))

private theorem near153 : Good 2 147998126227 23456076849348 45 NB :=
  (chkN_sound [] sk_nil 2 147998126227 23456076849348 45 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 6363919427761 1009144397177631 45 NB :=
  (chkN_sound [] sk_nil 2 6363919427761 1009144397177631 45 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 273648535393723 43393742171293800 45 NB :=
  (chkN_sound [] sk_nil 2 273648535393723 43393742171293800 45 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 161765393783 25588447472016 49 NB :=
  (chkN_sound [] sk_nil 2 161765393783 25588447472016 49 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 7602973507801 1203190123840419 49 NB :=
  (chkN_sound [] sk_nil 2 7602973507801 1203190123840419 49 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 203067196451 31985559340020 61 NB :=
  (chkN_sound [] sk_nil 2 203067196451 31985559340020 61 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 11980964590609 1887681093716847 61 NB :=
  (chkN_sound [] sk_nil 2 11980964590609 1887681093716847 61 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 706876910845931 111373717621949640 61 NB :=
  (chkN_sound [] sk_nil 2 706876910845931 111373717621949640 61 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 12807000643969 2016689516388261 63 NB :=
  (chkN_sound [] sk_nil 2 12807000643969 2016689516388261 63 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 781227039282109 123018593592339588 63 NB :=
  (chkN_sound [] sk_nil 2 781227039282109 123018593592339588 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 3 3441816889 533092655667 31 NB :=
  (good_split (chkN_sound [(2, 147998126227, 23456076849348, 45), (2, 6363919427761, 1009144397177631, 45), (2, 273648535393723, 43393742171293800, 45), (2, 161765393783, 25588447472016, 49), (2, 7602973507801, 1203190123840419, 49), (2, 203067196451, 31985559340020, 61), (2, 11980964590609, 1887681093716847, 61), (2, 706876910845931, 111373717621949640, 61), (2, 12807000643969, 2016689516388261, 63), (2, 781227039282109, 123018593592339588, 63)] (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 sk_nil)))))))))) 3 3441816889 533092655667 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3441816889 533092655667 63 NB (by decide +kernel) rfl (by decide)))

private theorem near164 : Good 2 280252293391 44204459199648 49 NB :=
  (chkN_sound [] sk_nil 2 280252293391 44204459199648 49 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 441628896919 69352233064224 61 NB :=
  (chkN_sound [] sk_nil 2 441628896919 69352233064224 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 3 126868399 19585493664 33 NB :=
  (good_split (chkN_sound [(2, 280252293391, 44204459199648, 49), (2, 441628896919, 69352233064224, 61)] (sk_cons near164 (sk_cons near165 sk_nil)) 3 126868399 19585493664 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 126868399 19585493664 61 NB (by decide +kernel) rfl (by decide)))

private theorem near167 : Good 3 3932920369 607762350261 33 NB :=
  (chkN_sound [] sk_nil 3 3932920369 607762350261 33 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 3 121920531439 18841244904768 33 NB :=
  (chkN_sound [] sk_nil 3 121920531439 18841244904768 33 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 3 3779536474609 584079204094485 33 NB :=
  (chkN_sound [] sk_nil 3 3779536474609 584079204094485 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 4 4092529 612046677 19 NB :=
  (good_split (chkN_sound [(3, 94128167, 14689120248, 25), (3, 2164947841, 338461812381, 25), (3, 49793800343, 7785233731440, 25), (3, 1145257407889, 179060987869797, 25), (3, 118683341, 18361400310, 31), (3, 3441816889, 533092655667, 31), (3, 126868399, 19585493664, 33), (3, 3932920369, 607762350261, 33), (3, 121920531439, 18841244904768, 33), (3, 3779536474609, 584079204094485, 33)] (sk_cons near118 (sk_cons near129 (sk_cons near137 (sk_cons near141 (sk_cons near152 (sk_cons near163 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 sk_nil)))))))))) 4 4092529 612046677 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4092529 612046677 33 NB (by decide +kernel) rfl (by decide)))

private theorem near171 : Good 2 22877756861183 3697533254854296 31 NB :=
  (chkN_sound [] sk_nil 2 22877756861183 3697533254854296 31 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 137130525965783 21705496592502888 73 NB :=
  (chkN_sound [] sk_nil 2 137130525965783 21705496592502888 73 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 1985821939199 314141746107024 75 NB :=
  (chkN_sound [] sk_nil 2 1985821939199 314141746107024 75 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 2149040180777 339612698494080 81 NB :=
  (chkN_sound [] sk_nil 2 2149040180777 339612698494080 81 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 3 27203040263 4245158731176 25 NB :=
  (chkN_sound [(2, 22877756861183, 3697533254854296, 31), (2, 137130525965783, 21705496592502888, 73), (2, 1985821939199, 314141746107024, 75), (2, 2149040180777, 339612698494080, 81)] (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 sk_nil)))) 3 27203040263 4245158731176 25 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 3 625669926049 97815532430847 25 NB :=
  (chkN_sound [] sk_nil 3 625669926049 97815532430847 25 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 3 34299485549 5306448413970 31 NB :=
  (chkN_sound [] sk_nil 3 34299485549 5306448413970 31 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 3 994685080921 154063885618929 31 NB :=
  (chkN_sound [] sk_nil 3 994685080921 154063885618929 31 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 3 36664967311 5660211641568 33 NB :=
  (chkN_sound [] sk_nil 3 36664967311 5660211641568 33 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 3 43761412597 6721501324362 39 NB :=
  (chkN_sound [] sk_nil 3 43761412597 6721501324362 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 4 1182740881 176881613799 19 NB :=
  (good_split (chkN_sound [(3, 27203040263, 4245158731176, 25), (3, 625669926049, 97815532430847, 25), (3, 34299485549, 5306448413970, 31), (3, 994685080921, 154063885618929, 31), (3, 36664967311, 5660211641568, 33), (3, 43761412597, 6721501324362, 39)] (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 sk_nil)))))) 4 1182740881 176881613799 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1182740881 176881613799 49 NB (by decide +kernel) rfl (by decide)))

private theorem near182 : Good 4 341812114609 51118786512057 19 NB :=
  (chkN_sound [] sk_nil 4 341812114609 51118786512057 19 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 84842652839 13624062566400 33 NB :=
  (chkN_sound [] sk_nil 2 84842652839 13624062566400 33 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 2527547470726649 405874887387235200 33 NB :=
  (chkN_sound [] sk_nil 2 2527547470726649 405874887387235200 33 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 5337477462569 852486857481600 39 NB :=
  (chkN_sound [] sk_nil 2 5337477462569 852486857481600 39 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 22471529663849 3559242531081600 55 NB :=
  (chkN_sound [] sk_nil 2 22471529663849 3559242531081600 55 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 9913640849 1567138953600 61 NB :=
  (chkN_sound [] sk_nil 2 9913640849 1567138953600 61 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 34509383795369 5455237251657600 61 NB :=
  (chkN_sound [] sk_nil 2 34509383795369 5455237251657600 61 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 173723669 27439315200 63 NB :=
  (chkN_sound [] sk_nil 2 173723669 27439315200 63 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 646425772349 102129131174400 63 NB :=
  (chkN_sound [] sk_nil 2 646425772349 102129131174400 63 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 39431972113289 6229877444208000 63 NB :=
  (chkN_sound [] sk_nil 2 39431972113289 6229877444208000 63 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 190811243 30094732800 69 NB :=
  (chkN_sound [] sk_nil 2 190811243 30094732800 69 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 57388961878409 9053398910793600 69 NB :=
  (chkN_sound [] sk_nil 2 57388961878409 9053398910793600 69 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 14356410089 2262858364800 73 NB :=
  (chkN_sound [] sk_nil 2 14356410089 2262858364800 73 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 72370663258649 11407100881968000 73 NB :=
  (chkN_sound [] sk_nil 2 72370663258649 11407100881968000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near196 : Good 3 2847929 442569600 25 NB :=
  (good_split (chkN_sound [(2, 84842652839, 13624062566400, 33), (2, 2527547470726649, 405874887387235200, 33), (2, 5337477462569, 852486857481600, 39)] (sk_cons near183 (sk_cons near184 (sk_cons near185 sk_nil))) 3 2847929 442569600 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 22471529663849, 3559242531081600, 55), (2, 9913640849, 1567138953600, 61), (2, 34509383795369, 5455237251657600, 61), (2, 173723669, 27439315200, 63), (2, 646425772349, 102129131174400, 63), (2, 39431972113289, 6229877444208000, 63), (2, 190811243, 30094732800, 69), (2, 57388961878409, 9053398910793600, 69), (2, 14356410089, 2262858364800, 73), (2, 72370663258649, 11407100881968000, 73)] (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 sk_nil)))))))))) 3 2847929 442569600 39 NB (by decide +kernel) rfl (by decide)))

private theorem near197 : Good 2 1951381015297 313921108300800 33 NB :=
  (chkN_sound [] sk_nil 2 1951381015297 313921108300800 33 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 60492811474207 9731564554866000 33 NB :=
  (chkN_sound [] sk_nil 2 60492811474207 9731564554866000 33 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 122761981639087 19642718007805200 39 NB :=
  (chkN_sound [] sk_nil 2 122761981639087 19642718007805200 39 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 110109478927 17570363487600 43 NB :=
  (chkN_sound [] sk_nil 2 110109478927 17570363487600 43 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 185094034076287 29536209319386000 43 NB :=
  (chkN_sound [] sk_nil 2 185094034076287 29536209319386000 43 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 2816601781 448691812800 45 NB :=
  (chkN_sound [] sk_nil 2 2816601781 448691812800 45 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 5207896693069 830079853680000 45 NB :=
  (chkN_sound [] sk_nil 2 5207896693069 830079853680000 45 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 223939557801967 35693443905781200 45 NB :=
  (chkN_sound [] sk_nil 2 223939557801967 35693443905781200 45 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 144694728703 23015850488400 49 NB :=
  (chkN_sound [] sk_nil 2 144694728703 23015850488400 49 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 319630655704927 50842503210853200 49 NB :=
  (chkN_sound [] sk_nil 2 319630655704927 50842503210853200 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 3 65502367 10197541200 25 NB :=
  (good_split (chkN_sound [(2, 1951381015297, 313921108300800, 33), (2, 60492811474207, 9731564554866000, 33), (2, 122761981639087, 19642718007805200, 39), (2, 110109478927, 17570363487600, 43), (2, 185094034076287, 29536209319386000, 43), (2, 2816601781, 448691812800, 45), (2, 5207896693069, 830079853680000, 45), (2, 223939557801967, 35693443905781200, 45), (2, 144694728703, 23015850488400, 49), (2, 319630655704927, 50842503210853200, 49)] (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil)))))))))) 3 65502367 10197541200 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 65502367 10197541200 49 NB (by decide +kernel) rfl (by decide)))

private theorem near208 : Good 2 64781840963 10320723072000 45 NB :=
  (chkN_sound [] sk_nil 2 64781840963 10320723072000 45 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 119781623940587 19093337683200000 45 NB :=
  (chkN_sound [] sk_nil 2 119781623940587 19093337683200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 3327978760169 529406181216000 49 NB :=
  (chkN_sound [] sk_nil 2 3327978760169 529406181216000 49 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 5244316009121 830583645408000 61 NB :=
  (chkN_sound [] sk_nil 2 5244316009121 830583645408000 61 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 91899820901 14542837056000 63 NB :=
  (chkN_sound [] sk_nil 2 91899820901 14542837056000 63 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 341959233572621 54128439522432000 63 NB :=
  (chkN_sound [] sk_nil 2 341959233572621 54128439522432000 63 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 100939147547 15950208384000 69 NB :=
  (chkN_sound [] sk_nil 2 100939147547 15950208384000 69 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 453115833338483 71616435644160000 69 NB :=
  (chkN_sound [] sk_nil 2 453115833338483 71616435644160000 69 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 7594540937081 1199314933344000 73 NB :=
  (chkN_sound [] sk_nil 2 7594540937081 1199314933344000 73 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 109978474193 17357579712000 75 NB :=
  (chkN_sound [] sk_nil 2 109978474193 17357579712000 75 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 586075288974497 92515899864960000 75 NB :=
  (chkN_sound [] sk_nil 2 586075288974497 92515899864960000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 3 1506554441 234561888000 25 NB :=
  (good_split (chkN_sound [(2, 64781840963, 10320723072000, 45), (2, 119781623940587, 19093337683200000, 45), (2, 3327978760169, 529406181216000, 49), (2, 5244316009121, 830583645408000, 61), (2, 91899820901, 14542837056000, 63), (2, 341959233572621, 54128439522432000, 63), (2, 100939147547, 15950208384000, 69), (2, 453115833338483, 71616435644160000, 69), (2, 7594540937081, 1199314933344000, 73), (2, 109978474193, 17357579712000, 75), (2, 586075288974497, 92515899864960000, 75)] (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 sk_nil))))))))))) 3 1506554441 234561888000 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1506554441 234561888000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near220 : Good 2 1074173316433 172638139660800 33 NB :=
  (chkN_sound [] sk_nil 2 1074173316433 172638139660800 33 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 58247914352383 9295484832361200 43 NB :=
  (chkN_sound [] sk_nil 2 58247914352383 9295484832361200 43 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 1489982342149 237377442033600 45 NB :=
  (chkN_sound [] sk_nil 2 1489982342149 237377442033600 45 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 64069240712407 10212624949309200 45 NB :=
  (chkN_sound [] sk_nil 2 64069240712407 10212624949309200 45 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 2754977350633501 439148267762160000 45 NB :=
  (chkN_sound [] sk_nil 2 2754977350633501 439148267762160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 1628585350721 258957209491200 49 NB :=
  (chkN_sound [] sk_nil 2 1628585350721 258957209491200 49 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 76543511483887 12176383787950800 49 NB :=
  (chkN_sound [] sk_nil 2 76543511483887 12176383787950800 49 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 3597545039742689 572295432975552000 49 NB :=
  (chkN_sound [] sk_nil 2 3597545039742689 572295432975552000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near228 : Good 3 34650752143 5394941864400 25 NB :=
  (good_split (chkN_sound [(2, 1074173316433, 172638139660800, 33), (2, 58247914352383, 9295484832361200, 43), (2, 1489982342149, 237377442033600, 45), (2, 64069240712407, 10212624949309200, 45), (2, 2754977350633501, 439148267762160000, 45), (2, 1628585350721, 258957209491200, 49), (2, 76543511483887, 12176383787950800, 49), (2, 3597545039742689, 572295432975552000, 49)] (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 sk_nil)))))))) 3 34650752143 5394941864400 25 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34650752143 5394941864400 53 NB (by decide +kernel) rfl (by decide)))

private theorem near229 : Good 2 12276459690467 1936353195612000 45 NB :=
  (chkN_sound [] sk_nil 2 12276459690467 1936353195612000 45 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 7932225203 1248599484000 49 NB :=
  (chkN_sound [] sk_nil 2 7932225203 1248599484000 49 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 17522285473427 2758182814332000 49 NB :=
  (chkN_sound [] sk_nil 2 17522285473427 2758182814332000 49 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 3 3590867 553212000 31 NB :=
  (chkN_sound [(2, 12276459690467, 1936353195612000, 45), (2, 7932225203, 1248599484000, 49), (2, 17522285473427, 2758182814332000, 49)] (sk_cons near229 (sk_cons near230 (sk_cons near231 sk_nil))) 3 3590867 553212000 31 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 4477811149 706709889600 45 NB :=
  (chkN_sound [] sk_nil 2 4477811149 706709889600 45 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 8279472814501 1307413295760000 45 NB :=
  (chkN_sound [] sk_nil 2 8279472814501 1307413295760000 45 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 4894351721 770956243200 49 NB :=
  (chkN_sound [] sk_nil 2 4894351721 770956243200 49 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 230034530887 36251005018800 49 NB :=
  (chkN_sound [] sk_nil 2 230034530887 36251005018800 49 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 10811622951689 1703813297472000 49 NB :=
  (chkN_sound [] sk_nil 2 10811622951689 1703813297472000 49 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 508146278729383 80079241042772400 49 NB :=
  (chkN_sound [] sk_nil 2 508146278729383 80079241042772400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near239 : Good 3 104135143 16061588400 31 NB :=
  (good_split (chkN_sound [(2, 4477811149, 706709889600, 45), (2, 8279472814501, 1307413295760000, 45), (2, 4894351721, 770956243200, 49), (2, 230034530887, 36251005018800, 49), (2, 10811622951689, 1703813297472000, 49), (2, 508146278729383, 80079241042772400, 49)] (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 sk_nil)))))) 3 104135143 16061588400 31 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 104135143 16061588400 51 NB (by decide +kernel) rfl (by decide)))

private theorem near240 : Good 3 3019919147 465804504000 31 NB :=
  (chkN_sound [] sk_nil 3 3019919147 465804504000 31 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 3 87577655263 13508349056400 31 NB :=
  (chkN_sound [] sk_nil 3 87577655263 13508349056400 31 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 3 3838513 590092800 33 NB :=
  (chkN_sound [] sk_nil 3 3838513 590092800 33 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 3 3688810993 567669273600 33 NB :=
  (chkN_sound [] sk_nil 3 3688810993 567669273600 33 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 3 114353140783 17597765922000 33 NB :=
  (chkN_sound [] sk_nil 3 114353140783 17597765922000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near245 : Good 4 123823 18440400 21 NB :=
  (good_split (chkN_sound [(3, 2847929, 442569600, 25), (3, 65502367, 10197541200, 25), (3, 1506554441, 234561888000, 25), (3, 34650752143, 5394941864400, 25), (3, 3590867, 553212000, 31), (3, 104135143, 16061588400, 31), (3, 3019919147, 465804504000, 31), (3, 87577655263, 13508349056400, 31), (3, 3838513, 590092800, 33), (3, 3688810993, 567669273600, 33), (3, 114353140783, 17597765922000, 33)] (sk_cons near196 (sk_cons near207 (sk_cons near219 (sk_cons near228 (sk_cons near232 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 sk_nil))))))))))) 4 123823 18440400 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 123823 18440400 33 NB (by decide +kernel) rfl (by decide)))

private theorem near246 : Good 2 38271435349931 6160658089344000 31 NB :=
  (chkN_sound [] sk_nil 2 38271435349931 6160658089344000 31 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 1677430181 269119488000 33 NB :=
  (chkN_sound [] sk_nil 2 1677430181 269119488000 33 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 52000335611 8351114112000 33 NB :=
  (chkN_sound [] sk_nil 2 52000335611 8351114112000 33 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 1612010403941 258892947456000 33 NB :=
  (chkN_sound [] sk_nil 2 1612010403941 258892947456000 33 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 49972322522171 8025689781120000 33 NB :=
  (chkN_sound [] sk_nil 2 49972322522171 8025689781120000 33 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 101412071788811 16199487790464000 39 NB :=
  (chkN_sound [] sk_nil 2 101412071788811 16199487790464000 39 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 90960004331 14490402432000 43 NB :=
  (chkN_sound [] sk_nil 2 90960004331 14490402432000 43 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 152903767280411 24358719707520000 43 NB :=
  (chkN_sound [] sk_nil 2 152903767280411 24358719707520000 43 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 2326757993 370039296000 45 NB :=
  (chkN_sound [] sk_nil 2 2326757993 370039296000 45 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 100050593699 15920099712000 45 NB :=
  (chkN_sound [] sk_nil 2 100050593699 15920099712000 45 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 4302175529057 684572697600000 45 NB :=
  (chkN_sound [] sk_nil 2 4302175529057 684572697600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 184993547749451 29436634406784000 45 NB :=
  (chkN_sound [] sk_nil 2 184993547749451 29436634406784000 45 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 201345732371 31814969472000 63 NB :=
  (chkN_sound [] sk_nil 2 201345732371 31814969472000 63 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 12282089674631 1940721547776000 63 NB :=
  (chkN_sound [] sk_nil 2 12282089674631 1940721547776000 63 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 749207470152491 118384022824320000 63 NB :=
  (chkN_sound [] sk_nil 2 749207470152491 118384022824320000 63 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 3625413617 571878912000 69 NB :=
  (chkN_sound [] sk_nil 2 3625413617 571878912000 69 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 16274481726713 2567736314880000 69 NB :=
  (chkN_sound [] sk_nil 2 16274481726713 2567736314880000 69 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 272771791691 43000248192000 73 NB :=
  (chkN_sound [] sk_nil 2 272771791691 43000248192000 73 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 1375042601914331 216764856654720000 73 NB :=
  (chkN_sound [] sk_nil 2 1375042601914331 216764856654720000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near265 : Good 3 54110651 8409984000 25 NB :=
  (good_split (chkN_sound [(2, 38271435349931, 6160658089344000, 31), (2, 1677430181, 269119488000, 33), (2, 52000335611, 8351114112000, 33), (2, 1612010403941, 258892947456000, 33), (2, 49972322522171, 8025689781120000, 33), (2, 101412071788811, 16199487790464000, 39), (2, 90960004331, 14490402432000, 43), (2, 152903767280411, 24358719707520000, 43), (2, 2326757993, 370039296000, 45), (2, 100050593699, 15920099712000, 45), (2, 4302175529057, 684572697600000, 45), (2, 184993547749451, 29436634406784000, 45)] (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 sk_nil)))))))))))) 3 54110651 8409984000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 201345732371, 31814969472000, 63), (2, 12282089674631, 1940721547776000, 63), (2, 749207470152491, 118384022824320000, 63), (2, 3625413617, 571878912000, 69), (2, 16274481726713, 2567736314880000, 69), (2, 272771791691, 43000248192000, 73), (2, 1375042601914331, 216764856654720000, 73)] (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 sk_nil))))))) 3 54110651 8409984000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near266 : Good 2 30353207346497 4894884012480000 31 NB :=
  (chkN_sound [] sk_nil 2 30353207346497 4894884012480000 31 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 38580894163 6200961536000 33 NB :=
  (chkN_sound [] sk_nil 2 38580894163 6200961536000 33 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 37076239290643 5965324997632000 33 NB :=
  (chkN_sound [] sk_nil 2 37076239290643 5965324997632000 33 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 1149363418009933 184925268706640000 33 NB :=
  (chkN_sound [] sk_nil 2 1149363418009933 184925268706640000 33 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 2332477651142653 373263197838608000 39 NB :=
  (chkN_sound [] sk_nil 2 2332477651142653 373263197838608000 39 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 4332261051013 686175149968000 61 NB :=
  (chkN_sound [] sk_nil 2 4332261051013 686175149968000 61 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 75917243353 12014362976000 63 NB :=
  (chkN_sound [] sk_nil 2 75917243353 12014362976000 63 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 4630951844533 733069921584000 63 NB :=
  (chkN_sound [] sk_nil 2 4630951844533 733069921584000 63 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 282488062516513 44717458996672000 63 NB :=
  (chkN_sound [] sk_nil 2 282488062516513 44717458996672000 63 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 83384513191 13177043264000 69 NB :=
  (chkN_sound [] sk_nil 2 83384513191 13177043264000 69 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 374313079714399 59164924255360000 69 NB :=
  (chkN_sound [] sk_nil 2 374313079714399 59164924255360000 69 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 6273751208893 990797385424000 73 NB :=
  (chkN_sound [] sk_nil 2 6273751208893 990797385424000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 3 1244544973 193780048000 25 NB :=
  (good_split (chkN_sound [(2, 30353207346497, 4894884012480000, 31), (2, 38580894163, 6200961536000, 33), (2, 37076239290643, 5965324997632000, 33), (2, 1149363418009933, 184925268706640000, 33), (2, 2332477651142653, 373263197838608000, 39)] (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 sk_nil))))) 3 1244544973 193780048000 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 4332261051013, 686175149968000, 61), (2, 75917243353, 12014362976000, 63), (2, 4630951844533, 733069921584000, 63), (2, 282488062516513, 44717458996672000, 63), (2, 83384513191, 13177043264000, 69), (2, 374313079714399, 59164924255360000, 69), (2, 6273751208893, 990797385424000, 73)] (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 sk_nil))))))) 3 1244544973 193780048000 39 NB (by decide +kernel) rfl (by decide)))

private theorem near279 : Good 2 887360565749 142633328640000 33 NB :=
  (chkN_sound [] sk_nil 2 887360565749 142633328640000 33 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 852753503684789 137213262151680000 33 NB :=
  (chkN_sound [] sk_nil 2 852753503684789 137213262151680000 33 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 48117842291099 7679913288960000 43 NB :=
  (chkN_sound [] sk_nil 2 48117842291099 7679913288960000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 3 28624534379 4457291520000 25 NB :=
  (good_split (chkN_sound [(2, 887360565749, 142633328640000, 33), (2, 852753503684789, 137213262151680000, 33), (2, 48117842291099, 7679913288960000, 43)] (sk_cons near279 (sk_cons near280 (sk_cons near281 sk_nil))) 3 28624534379 4457291520000 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28624534379 4457291520000 43 NB (by decide +kernel) rfl (by decide)))

private theorem near283 : Good 2 28309664500831 4510794436544000 45 NB :=
  (chkN_sound [] sk_nil 2 28309664500831 4510794436544000 45 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 1217315573535733 194066678826768000 45 NB :=
  (chkN_sound [] sk_nil 2 1217315573535733 194066678826768000 45 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 30943121663699 4920866658048000 49 NB :=
  (chkN_sound [] sk_nil 2 30943121663699 4920866658048000 49 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 1454326718193853 231383250983632000 49 NB :=
  (chkN_sound [] sk_nil 2 1454326718193853 231383250983632000 49 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 1849345292624053 293509192541488000 55 NB :=
  (chkN_sound [] sk_nil 2 1849345292624053 293509192541488000 55 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 38843493152303 6151083322560000 61 NB :=
  (chkN_sound [] sk_nil 2 38843493152303 6151083322560000 61 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 2291766095985877 363016434086416000 61 NB :=
  (chkN_sound [] sk_nil 2 2291766095985877 363016434086416000 61 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 40160221733737 6356119433312000 63 NB :=
  (chkN_sound [] sk_nil 2 40160221733737 6356119433312000 63 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 2449773525757957 387825803487408000 63 NB :=
  (chkN_sound [] sk_nil 2 2449773525757957 387825803487408000 63 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 44110407478039 6971227765568000 69 NB :=
  (chkN_sound [] sk_nil 2 44110407478039 6971227765568000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 3 658364290717 102518055376000 25 NB :=
  (good_split (chkN_sound [(2, 28309664500831, 4510794436544000, 45), (2, 1217315573535733, 194066678826768000, 45), (2, 30943121663699, 4920866658048000, 49), (2, 1454326718193853, 231383250983632000, 49), (2, 1849345292624053, 293509192541488000, 55), (2, 38843493152303, 6151083322560000, 61), (2, 2291766095985877, 363016434086416000, 61), (2, 40160221733737, 6356119433312000, 63), (2, 2449773525757957, 387825803487408000, 63), (2, 44110407478039, 6971227765568000, 69)] (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 sk_nil)))))))))) 3 658364290717 102518055376000 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 658364290717 102518055376000 69 NB (by decide +kernel) rfl (by decide)))

private theorem near294 : Good 2 2933738339 462549120000 45 NB :=
  (chkN_sound [] sk_nil 2 2933738339 462549120000 45 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 126150748577 19900124640000 45 NB :=
  (chkN_sound [] sk_nil 2 126150748577 19900124640000 45 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 5424482188811 855715872000000 45 NB :=
  (chkN_sound [] sk_nil 2 5424482188811 855715872000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 233252734118873 36795793008480000 45 NB :=
  (chkN_sound [] sk_nil 2 233252734118873 36795793008480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 3206644231 504599040000 49 NB :=
  (chkN_sound [] sk_nil 2 3206644231 504599040000 49 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 150712278857 23726667360000 49 NB :=
  (chkN_sound [] sk_nil 2 150712278857 23726667360000 49 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 7083477106279 1115163878400000 49 NB :=
  (chkN_sound [] sk_nil 2 7083477106279 1115163878400000 49 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 332923423995113 52412712797280000 49 NB :=
  (chkN_sound [] sk_nil 2 332923423995113 52412712797280000 49 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 191648162657 30097230240000 55 NB :=
  (chkN_sound [] sk_nil 2 191648162657 30097230240000 55 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 538339688903513 84543687418080000 55 NB :=
  (chkN_sound [] sk_nil 2 538339688903513 84543687418080000 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near304 : Good 3 68226473 10512480000 31 NB :=
  (good_split (chkN_sound [(2, 2933738339, 462549120000, 45), (2, 126150748577, 19900124640000, 45), (2, 5424482188811, 855715872000000, 45), (2, 233252734118873, 36795793008480000, 45), (2, 3206644231, 504599040000, 49), (2, 150712278857, 23726667360000, 49), (2, 7083477106279, 1115163878400000, 49), (2, 332923423995113, 52412712797280000, 49), (2, 191648162657, 30097230240000, 55), (2, 538339688903513, 84543687418080000, 55)] (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 sk_nil)))))))))) 3 68226473 10512480000 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 68226473 10512480000 55 NB (by decide +kernel) rfl (by decide)))

private theorem near305 : Good 2 85078411831 13429342784000 45 NB :=
  (chkN_sound [] sk_nil 2 85078411831 13429342784000 45 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 157309983475519 24844284150400000 45 NB :=
  (chkN_sound [] sk_nil 2 157309983475519 24844284150400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 92992682699 14650192128000 49 NB :=
  (chkN_sound [] sk_nil 2 92992682699 14650192128000 49 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 4370656086853 688864242352000 49 NB :=
  (chkN_sound [] sk_nil 2 4370656086853 688864242352000 49 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 205420836082091 32376924602880000 49 NB :=
  (chkN_sound [] sk_nil 2 205420836082091 32376924602880000 49 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 5557796717053 873822917968000 55 NB :=
  (chkN_sound [] sk_nil 2 5557796717053 873822917968000 55 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 116735495303 18312740160000 61 NB :=
  (chkN_sound [] sk_nil 2 116735495303 18312740160000 61 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 6887394222877 1080756881776000 61 NB :=
  (chkN_sound [] sk_nil 2 6887394222877 1080756881776000 61 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 406356259149743 63764961237120000 61 NB :=
  (chkN_sound [] sk_nil 2 406356259149743 63764961237120000 61 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 3 1978567717 305212336000 31 NB :=
  (chkN_sound [(2, 85078411831, 13429342784000, 45), (2, 157309983475519, 24844284150400000, 45), (2, 92992682699, 14650192128000, 49), (2, 4370656086853, 688864242352000, 49), (2, 205420836082091, 32376924602880000, 49), (2, 5557796717053, 873822917968000, 55), (2, 116735495303, 18312740160000, 61), (2, 6887394222877, 1080756881776000, 61), (2, 406356259149743, 63764961237120000, 61)] (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 sk_nil))))))))) 3 1978567717 305212336000 31 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 3 57378463793 8851508160000 31 NB :=
  (chkN_sound [] sk_nil 3 57378463793 8851508160000 31 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 3 1663975449997 256694087056000 31 NB :=
  (chkN_sound [] sk_nil 3 1663975449997 256694087056000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near317 : Good 3 72931747 11213312000 33 NB :=
  (good_split (chkN_sound [] sk_nil 3 72931747 11213312000 33 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 72931747 11213312000 57 NB (by decide +kernel) rfl (by decide)))

private theorem near318 : Good 3 2172709674877 334403740880000 33 NB :=
  (chkN_sound [] sk_nil 3 2172709674877 334403740880000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near319 : Good 4 2352637 350416000 21 NB :=
  (good_split (chkN_sound [(3, 54110651, 8409984000, 25), (3, 1244544973, 193780048000, 25), (3, 28624534379, 4457291520000, 25), (3, 658364290717, 102518055376000, 25), (3, 68226473, 10512480000, 31), (3, 1978567717, 305212336000, 31), (3, 57378463793, 8851508160000, 31), (3, 1663975449997, 256694087056000, 31), (3, 72931747, 11213312000, 33), (3, 2172709674877, 334403740880000, 33)] (sk_cons near265 (sk_cons near278 (sk_cons near282 (sk_cons near293 (sk_cons near304 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 sk_nil)))))))))) 4 2352637 350416000 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2352637 350416000 33 NB (by decide +kernel) rfl (by decide)))

private theorem near320 : Good 2 31871173439 5113307443200 33 NB :=
  (chkN_sound [] sk_nil 2 31871173439 5113307443200 33 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 988006376609 158672321596800 33 NB :=
  (chkN_sound [] sk_nil 2 988006376609 158672321596800 33 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 30628197674879 4919001760358400 33 NB :=
  (chkN_sound [] sk_nil 2 30628197674879 4919001760358400 33 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 1728240082289 275319647644800 43 NB :=
  (chkN_sound [] sk_nil 2 1728240082289 275319647644800 43 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 2905171578327809 462819038906928000 43 NB :=
  (chkN_sound [] sk_nil 2 2905171578327809 462819038906928000 43 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 44208401867 7030797734400 45 NB :=
  (chkN_sound [] sk_nil 2 44208401867 7030797734400 45 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 1900961280281 302484093436800 45 NB :=
  (chkN_sound [] sk_nil 2 1900961280281 302484093436800 45 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 81741335052083 13006975808640000 45 NB :=
  (chkN_sound [] sk_nil 2 81741335052083 13006975808640000 45 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 3514877407239569 559300119562377600 45 NB :=
  (chkN_sound [] sk_nil 2 3514877407239569 559300119562377600 45 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 48320811343 7669961164800 49 NB :=
  (chkN_sound [] sk_nil 2 48320811343 7669961164800 49 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 2271078133121 360647965603200 49 NB :=
  (chkN_sound [] sk_nil 2 2271078133121 360647965603200 49 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 106740672256687 16950614174208000 49 NB :=
  (chkN_sound [] sk_nil 2 106740672256687 16950614174208000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 3 1028102369 159790857600 25 NB :=
  (good_split (chkN_sound [(2, 31871173439, 5113307443200, 33), (2, 988006376609, 158672321596800, 33), (2, 30628197674879, 4919001760358400, 33), (2, 1728240082289, 275319647644800, 43), (2, 2905171578327809, 462819038906928000, 43), (2, 44208401867, 7030797734400, 45), (2, 1900961280281, 302484093436800, 45), (2, 81741335052083, 13006975808640000, 45), (2, 3514877407239569, 559300119562377600, 45), (2, 48320811343, 7669961164800, 49), (2, 2271078133121, 360647965603200, 49), (2, 106740672256687, 16950614174208000, 49)] (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 sk_nil)))))))))))) 3 1028102369 159790857600 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1028102369 159790857600 49 NB (by decide +kernel) rfl (by decide)))

private theorem near333 : Good 2 733036989097 117819125670400 33 NB :=
  (chkN_sound [] sk_nil 2 733036989097 117819125670400 33 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 704448546522217 113341998894924800 33 NB :=
  (chkN_sound [] sk_nil 2 704448546522217 113341998894924800 33 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 39749521892647 6343823547815600 43 NB :=
  (chkN_sound [] sk_nil 2 39749521892647 6343823547815600 43 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 1016793242941 162001297796800 45 NB :=
  (chkN_sound [] sk_nil 2 1016793242941 162001297796800 45 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 43722109446463 6969737652939600 45 NB :=
  (chkN_sound [] sk_nil 2 43722109446463 6969737652939600 45 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 1880050706197909 299702400924080000 45 NB :=
  (chkN_sound [] sk_nil 2 1880050706197909 299702400924080000 45 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 1111378660889 176728688505600 49 NB :=
  (chkN_sound [] sk_nil 2 1111378660889 176728688505600 49 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 52234797061783 8309930207440400 49 NB :=
  (chkN_sound [] sk_nil 2 52234797061783 8309930207440400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near341 : Good 3 23646354487 3681847677200 25 NB :=
  (good_split (chkN_sound [(2, 733036989097, 117819125670400, 33), (2, 704448546522217, 113341998894924800, 33), (2, 39749521892647, 6343823547815600, 43), (2, 1016793242941, 162001297796800, 45), (2, 43722109446463, 6969737652939600, 45), (2, 1880050706197909, 299702400924080000, 45), (2, 1111378660889, 176728688505600, 49), (2, 52234797061783, 8309930207440400, 49)] (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 sk_nil)))))))) 3 23646354487 3681847677200 25 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 23646354487 3681847677200 57 NB (by decide +kernel) rfl (by decide)))

private theorem near342 : Good 2 25561709200447 4065079417344000 49 NB :=
  (chkN_sound [] sk_nil 2 25561709200447 4065079417344000 49 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 32088103038859 5081349271680000 61 NB :=
  (chkN_sound [] sk_nil 2 32088103038859 5081349271680000 61 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 1893198079292681 299884296183648000 61 NB :=
  (chkN_sound [] sk_nil 2 1893198079292681 299884296183648000 61 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 33175835345261 5250727580736000 63 NB :=
  (chkN_sound [] sk_nil 2 33175835345261 5250727580736000 63 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 2023725956060921 320379071579424000 63 NB :=
  (chkN_sound [] sk_nil 2 2023725956060921 320379071579424000 63 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 36439032264467 5758862507904000 69 NB :=
  (chkN_sound [] sk_nil 2 36439032264467 5758862507904000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near348 : Good 3 543866153201 84689154528000 25 NB :=
  (good_split (chkN_sound [(2, 25561709200447, 4065079417344000, 49), (2, 32088103038859, 5081349271680000, 61), (2, 1893198079292681, 299884296183648000, 61), (2, 33175835345261, 5250727580736000, 63), (2, 2023725956060921, 320379071579424000, 63), (2, 36439032264467, 5758862507904000, 69)] (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 sk_nil)))))) 3 543866153201 84689154528000 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 543866153201 84689154528000 69 NB (by decide +kernel) rfl (by decide)))

private theorem near349 : Good 3 12508921523623 1947857212096400 25 NB :=
  (chkN_sound [] sk_nil 3 12508921523623 1947857212096400 25 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 60926240389 9587451456000 49 NB :=
  (chkN_sound [] sk_nil 2 60926240389 9587451456000 49 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 2863533298283 450809957004000 49 NB :=
  (chkN_sound [] sk_nil 2 2863533298283 450809957004000 49 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 134586065019301 21188267717760000 49 NB :=
  (chkN_sound [] sk_nil 2 134586065019301 21188267717760000 49 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 3641315090483 571851531636000 55 NB :=
  (chkN_sound [] sk_nil 2 3641315090483 571851531636000 55 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 4512430697747 707274283452000 61 NB :=
  (chkN_sound [] sk_nil 2 4512430697747 707274283452000 61 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 266233411167073 41729382462240000 61 NB :=
  (chkN_sound [] sk_nil 2 266233411167073 41729382462240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 3 1296302987 199738572000 31 NB :=
  (chkN_sound [(2, 60926240389, 9587451456000, 49), (2, 2863533298283, 450809957004000, 49), (2, 134586065019301, 21188267717760000, 49), (2, 3641315090483, 571851531636000, 55), (2, 4512430697747, 707274283452000, 61), (2, 266233411167073, 41729382462240000, 61)] (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 sk_nil)))))) 3 1296302987 199738572000 31 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 3 37592786623 5799076540400 31 NB :=
  (chkN_sound [] sk_nil 3 37592786623 5799076540400 31 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 3 1385703193 213054476800 33 NB :=
  (chkN_sound [] sk_nil 3 1385703193 213054476800 33 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 3 42956798983 6611346733200 33 NB :=
  (chkN_sound [] sk_nil 3 42956798983 6611346733200 33 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 3 1331660768473 204958406681600 33 NB :=
  (chkN_sound [] sk_nil 3 1331660768473 204958406681600 33 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 3 1832704223 279634000800 43 NB :=
  (chkN_sound [] sk_nil 3 1832704223 279634000800 43 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 3 75140873143 11471651985200 43 NB :=
  (chkN_sound [] sk_nil 3 75140873143 11471651985200 43 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 3 3080775798863 470344389345600 43 NB :=
  (chkN_sound [] sk_nil 3 3080775798863 470344389345600 43 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 3 126311807753383 19284126621122000 43 NB :=
  (chkN_sound [] sk_nil 3 126311807753383 19284126621122000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near365 : Good 4 44700103 6657952400 21 NB :=
  (good_split (chkN_sound [(3, 1028102369, 159790857600, 25), (3, 23646354487, 3681847677200, 25), (3, 543866153201, 84689154528000, 25), (3, 12508921523623, 1947857212096400, 25), (3, 1296302987, 199738572000, 31), (3, 37592786623, 5799076540400, 31), (3, 1385703193, 213054476800, 33), (3, 42956798983, 6611346733200, 33), (3, 1331660768473, 204958406681600, 33), (3, 1832704223, 279634000800, 43), (3, 75140873143, 11471651985200, 43), (3, 3080775798863, 470344389345600, 43), (3, 126311807753383, 19284126621122000, 43)] (sk_cons near332 (sk_cons near341 (sk_cons near348 (sk_cons near349 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 sk_nil))))))))))))) 4 44700103 6657952400 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 44700103 6657952400 43 NB (by decide +kernel) rfl (by decide)))

private theorem near366 : Good 2 17443812894823 2768857095628800 49 NB :=
  (chkN_sound [] sk_nil 2 17443812894823 2768857095628800 49 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 1042546179182081 165150788849692800 55 NB :=
  (chkN_sound [] sk_nil 2 1042546179182081 165150788849692800 55 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 21897552357331 3461071369536000 61 NB :=
  (chkN_sound [] sk_nil 2 21897552357331 3461071369536000 61 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 1291955589082529 204260895325449600 61 NB :=
  (chkN_sound [] sk_nil 2 1291955589082529 204260895325449600 61 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 22639842267749 3576440415187200 63 NB :=
  (chkN_sound [] sk_nil 2 22639842267749 3576440415187200 63 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 1381030378332689 218220549849244800 63 NB :=
  (chkN_sound [] sk_nil 2 1381030378332689 218220549849244800 63 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 24866711999003 3922547552140800 69 NB :=
  (chkN_sound [] sk_nil 2 24866711999003 3922547552140800 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near373 : Good 3 371144955209 57684522825600 25 NB :=
  (good_split (chkN_sound [(2, 17443812894823, 2768857095628800, 49), (2, 1042546179182081, 165150788849692800, 55), (2, 21897552357331, 3461071369536000, 61), (2, 1291955589082529, 204260895325449600, 61), (2, 22639842267749, 3576440415187200, 63), (2, 1381030378332689, 218220549849244800, 63), (2, 24866711999003, 3922547552140800, 69)] (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 sk_nil))))))) 3 371144955209 57684522825600 25 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 371144955209 57684522825600 71 NB (by decide +kernel) rfl (by decide)))

private theorem near374 : Good 3 8536333969807 1329147546773200 25 NB :=
  (chkN_sound [] sk_nil 3 8536333969807 1329147546773200 25 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 3 467965378307 72105653532000 31 NB :=
  (chkN_sound [] sk_nil 3 467965378307 72105653532000 31 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 4 16136737183 2403521784400 21 NB :=
  (chkN_sound [(3, 371144955209, 57684522825600, 25), (3, 8536333969807, 1329147546773200, 25), (3, 467965378307, 72105653532000, 31)] (sk_cons near373 (sk_cons near374 (sk_cons near375 sk_nil))) 4 16136737183 2403521784400 21 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 3 7051754148971 1096005934848000 25 NB :=
  (chkN_sound [] sk_nil 3 7051754148971 1096005934848000 25 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 4 306598006477 45666913952000 21 NB :=
  (chkN_sound [(3, 7051754148971, 1096005934848000, 25)] (sk_cons near377 sk_nil) 4 306598006477 45666913952000 21 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 4 5825362123063 867671365136400 21 NB :=
  (chkN_sound [] sk_nil 4 5825362123063 867671365136400 21 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 3 947807 144174888 31 NB :=
  (chkN_sound [] sk_nil 3 947807 144174888 31 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 4 1127 165528 25 NB :=
  (chkN_sound [(3, 947807, 144174888, 31)] (sk_cons near380 sk_nil) 4 1127 165528 25 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 3 23938587841 3639758396505 33 NB :=
  (chkN_sound [] sk_nil 3 23938587841 3639758396505 33 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 3 23004982915201 3497807941090617 33 NB :=
  (chkN_sound [] sk_nil 3 23004982915201 3497807941090617 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 4 25921 3814041 25 NB :=
  (good_split (chkN_sound [(3, 23938587841, 3639758396505, 33), (3, 23004982915201, 3497807941090617, 33)] (sk_cons near382 (sk_cons near383 sk_nil)) 4 25921 3814041 25 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 25921 3814041 35 NB (by decide +kernel) rfl (by decide)))

private theorem near385 : Good 4 596183 87729840 25 NB :=
  (chkN_sound [] sk_nil 4 596183 87729840 25 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 3 9698384893729 1478116260974397 31 NB :=
  (chkN_sound [] sk_nil 3 9698384893729 1478116260974397 31 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 3 425078479 64569382944 33 NB :=
  (chkN_sound [] sk_nil 3 425078479 64569382944 33 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 3 13177432849 2003668664481 33 NB :=
  (chkN_sound [] sk_nil 3 13177432849 2003668664481 33 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 3 408500418319 62115746392128 33 NB :=
  (chkN_sound [] sk_nil 3 408500418319 62115746392128 33 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 3 12663512967889 1925590155949185 33 NB :=
  (chkN_sound [] sk_nil 3 12663512967889 1925590155949185 33 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 3 694564522477 105046314877020 39 NB :=
  (chkN_sound [] sk_nil 3 694564522477 105046314877020 39 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 3 25698887331649 3886715668242957 39 NB :=
  (chkN_sound [] sk_nil 3 25698887331649 3886715668242957 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near393 : Good 4 13712209 2017793217 25 NB :=
  (good_split (chkN_sound [(3, 9698384893729, 1478116260974397, 31), (3, 425078479, 64569382944, 33), (3, 13177432849, 2003668664481, 33), (3, 408500418319, 62115746392128, 33), (3, 12663512967889, 1925590155949185, 33), (3, 694564522477, 105046314877020, 39), (3, 25698887331649, 3886715668242957, 39)] (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 sk_nil))))))) 4 13712209 2017793217 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 13712209 2017793217 39 NB (by decide +kernel) rfl (by decide)))

private theorem near394 : Good 4 7253758561 1067412777321 25 NB :=
  (chkN_sound [] sk_nil 4 7253758561 1067412777321 25 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 4 166836446903 24550493885280 25 NB :=
  (chkN_sound [] sk_nil 4 166836446903 24550493885280 25 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 4 3837238278769 564661359368337 25 NB :=
  (chkN_sound [] sk_nil 4 3837238278769 564661359368337 25 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 3 228781 34848000 31 NB :=
  (chkN_sound [] sk_nil 3 228781 34848000 31 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 527501038043 82356743040000 45 NB :=
  (chkN_sound [] sk_nil 2 527501038043 82356743040000 45 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 22682544635849 3541340962473600 45 NB :=
  (chkN_sound [] sk_nil 2 22682544635849 3541340962473600 45 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 311828503 48564172800 49 NB :=
  (chkN_sound [] sk_nil 2 311828503 48564172800 49 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 14655939641 2283527875200 49 NB :=
  (chkN_sound [] sk_nil 2 14655939641 2283527875200 49 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 688829163127 107326821888000 49 NB :=
  (chkN_sound [] sk_nil 2 688829163127 107326821888000 49 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 32374970666969 5044361640489600 49 NB :=
  (chkN_sound [] sk_nil 2 32374970666969 5044361640489600 49 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 3 6634649 1011753600 31 NB :=
  (chkN_sound [(2, 527501038043, 82356743040000, 45), (2, 22682544635849, 3541340962473600, 45), (2, 311828503, 48564172800, 49), (2, 14655939641, 2283527875200, 49), (2, 688829163127, 107326821888000, 49), (2, 32374970666969, 5044361640489600, 49)] (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 sk_nil)))))) 3 6634649 1011753600 31 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 3 5579739809 850919625600 31 NB :=
  (chkN_sound [] sk_nil 3 5579739809 850919625600 31 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 3 244559 37171200 33 NB :=
  (chkN_sound [] sk_nil 3 244559 37171200 33 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 3 7285657169 1108520688000 33 NB :=
  (chkN_sound [] sk_nil 3 7285657169 1108520688000 33 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 3 7001516539409 1065288418339200 33 NB :=
  (chkN_sound [] sk_nil 3 7001516539409 1065288418339200 33 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 3 291893 44140800 39 NB :=
  (chkN_sound [] sk_nil 3 291893 44140800 39 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 3 399601517 60472896000 39 NB :=
  (chkN_sound [] sk_nil 3 399601517 60472896000 39 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 3 14785256129 2237498313600 39 NB :=
  (chkN_sound [] sk_nil 3 14785256129 2237498313600 39 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 3 20241015640601 3063135235459200 39 NB :=
  (chkN_sound [] sk_nil 3 20241015640601 3063135235459200 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 4 7889 1161600 25 NB :=
  (good_split (chkN_sound [(3, 228781, 34848000, 31), (3, 6634649, 1011753600, 31), (3, 5579739809, 850919625600, 31), (3, 244559, 37171200, 33), (3, 7285657169, 1108520688000, 33), (3, 7001516539409, 1065288418339200, 33), (3, 291893, 44140800, 39), (3, 399601517, 60472896000, 39), (3, 14785256129, 2237498313600, 39), (3, 20241015640601, 3063135235459200, 39)] (sk_cons near397 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil)))))))))) 4 7889 1161600 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 7889 1161600 39 NB (by decide +kernel) rfl (by decide)))

private theorem near414 : Good 3 5261963 802956000 31 NB :=
  (chkN_sound [] sk_nil 3 5261963 802956000 31 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 3 152596927 23312489200 31 NB :=
  (chkN_sound [] sk_nil 3 152596927 23312489200 31 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 3 5624857 856486400 33 NB :=
  (chkN_sound [] sk_nil 3 5624857 856486400 33 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 3 167570114887 25542164186000 33 NB :=
  (chkN_sound [] sk_nil 3 167570114887 25542164186000 33 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 3 161034880406407 24546020639232400 33 NB :=
  (chkN_sound [] sk_nil 3 161034880406407 24546020639232400 33 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 3 6713539 1017077600 39 NB :=
  (chkN_sound [] sk_nil 3 6713539 1017077600 39 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 3 9190834891 1393396312000 39 NB :=
  (chkN_sound [] sk_nil 3 9190834891 1393396312000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 4 181447 26765200 25 NB :=
  (good_split (chkN_sound [(3, 5261963, 802956000, 31), (3, 152596927, 23312489200, 31), (3, 5624857, 856486400, 33), (3, 167570114887, 25542164186000, 33), (3, 161034880406407, 24546020639232400, 33), (3, 6713539, 1017077600, 39), (3, 9190834891, 1393396312000, 39)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 sk_nil))))))) 4 181447 26765200 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 181447 26765200 39 NB (by decide +kernel) rfl (by decide)))

private theorem near422 : Good 3 121025149 18469440000 31 NB :=
  (chkN_sound [] sk_nil 3 121025149 18469440000 31 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 3 3509729321 536229408000 31 NB :=
  (chkN_sound [] sk_nil 3 3509729321 536229408000 31 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 3 154411397 23394624000 39 NB :=
  (chkN_sound [] sk_nil 3 154411397 23394624000 39 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 3 7015285361 1060761504000 43 NB :=
  (chkN_sound [] sk_nil 3 7015285361 1060761504000 43 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 3 11792694691841 1783165945440000 43 NB :=
  (chkN_sound [] sk_nil 3 11792694691841 1783165945440000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near427 : Good 4 4173281 615648000 25 NB :=
  (good_split (chkN_sound [(3, 121025149, 18469440000, 31), (3, 3509729321, 536229408000, 31), (3, 154411397, 23394624000, 39), (3, 7015285361, 1060761504000, 43), (3, 11792694691841, 1783165945440000, 43)] (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 sk_nil))))) 4 4173281 615648000 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4173281 615648000 43 NB (by decide +kernel) rfl (by decide)))

private theorem near428 : Good 3 2783578427 424798572000 31 NB :=
  (chkN_sound [] sk_nil 3 2783578427 424798572000 31 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 3 80723774383 12333318540400 31 NB :=
  (chkN_sound [] sk_nil 3 80723774383 12333318540400 31 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 3 88644590775223 13512913375082000 33 NB :=
  (chkN_sound [] sk_nil 3 88644590775223 13512913375082000 33 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 3 3551462131 538078191200 39 NB :=
  (chkN_sound [] sk_nil 3 3551462131 538078191200 39 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 3 4861951657339 737167121944000 39 NB :=
  (chkN_sound [] sk_nil 3 4861951657339 737167121944000 39 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 3 6615414095423 1000315677345600 43 NB :=
  (chkN_sound [] sk_nil 3 6615414095423 1000315677345600 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near434 : Good 4 95985463 14159952400 25 NB :=
  (good_split (chkN_sound [(3, 2783578427, 424798572000, 31), (3, 80723774383, 12333318540400, 31), (3, 88644590775223, 13512913375082000, 33), (3, 3551462131, 538078191200, 39), (3, 4861951657339, 737167121944000, 39), (3, 6615414095423, 1000315677345600, 43)] (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 sk_nil)))))) 4 95985463 14159952400 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 95985463 14159952400 43 NB (by decide +kernel) rfl (by decide)))

private theorem near435 : Good 4 50776309927 7490615981200 25 NB :=
  (chkN_sound [] sk_nil 4 50776309927 7490615981200 25 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 4 1167855128321 172284167616000 25 NB :=
  (chkN_sound [] sk_nil 4 1167855128321 172284167616000 25 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 4 26860667951383 3962535855216400 25 NB :=
  (chkN_sound [] sk_nil 4 26860667951383 3962535855216400 25 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 4 1421 206910 31 NB :=
  (chkN_sound [] sk_nil 4 1421 206910 31 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 4 41209 6007287 31 NB :=
  (chkN_sound [] sk_nil 4 41209 6007287 31 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 4 1195061 174218220 31 NB :=
  (chkN_sound [] sk_nil 4 1195061 174218220 31 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 4 34656769 5052335277 31 NB :=
  (chkN_sound [] sk_nil 4 34656769 5052335277 31 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 4 29146342729 4249014174867 31 NB :=
  (chkN_sound [] sk_nil 4 29146342729 4249014174867 31 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 4 845243939141 123221411078040 31 NB :=
  (chkN_sound [] sk_nil 4 845243939141 123221411078040 31 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 4 9947 1452000 31 NB :=
  (chkN_sound [] sk_nil 4 9947 1452000 31 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 4 288463 42156400 31 NB :=
  (chkN_sound [] sk_nil 4 288463 42156400 31 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 4 8365427 1222584000 31 NB :=
  (chkN_sound [] sk_nil 4 8365427 1222584000 31 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 4 242597383 35454984400 31 NB :=
  (chkN_sound [] sk_nil 4 242597383 35454984400 31 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 4 7035324107 1028194596000 31 NB :=
  (chkN_sound [] sk_nil 4 7035324107 1028194596000 31 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 4 204024399103 29817643332400 31 NB :=
  (chkN_sound [] sk_nil 4 204024399103 29817643332400 31 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 4 5916707573987 864711656688000 31 NB :=
  (chkN_sound [] sk_nil 4 5916707573987 864711656688000 31 NB (by decide +kernel) rfl (by decide))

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

private lemma seeds17 {a b : ℕ} (ha : 2 ≤ a) (hmax : a ≤ 3) (hb : 1 ≤ b)
    (h17 : ¬ (a = 3 ∧ 17 = 17)) (h19 : ¬ (a = 3 ∧ 17 = 19 ∧ b = 1))
    (h : 81 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  interval_cases a
  · have hmaxb : b ≤ 9 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 2 * 17 ^ 10) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 833) (s := 124146) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14161) (s := 2117379) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near107 (by decide +kernel)
    · exact seed_of_checks (u := 240737) (s := 36002340) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4092529) (s := 612046677) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near170 (by decide +kernel)
    · exact seed_of_checks (u := 69572993) (s := 10404800406) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1182740881) (s := 176881613799) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near181 (by decide +kernel)
    · exact seed_of_checks (u := 20106594977) (s := 3006987441480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 341812114609) (s := 51118786512057) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near182 (by decide +kernel)
    · exact seed_of_checks (u := 5810805948353) (s := 869019370711866) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact (h17 ⟨rfl,rfl⟩).elim

private lemma seeds19 {a b : ℕ} (ha : 2 ≤ a) (hmax : a ≤ 3) (hb : 1 ≤ b)
    (h17 : ¬ (a = 3 ∧ 19 = 17)) (h19 : ¬ (a = 3 ∧ 19 = 19 ∧ b = 1))
    (h : 81 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  interval_cases a
  · have hmaxb : b ≤ 9 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 2 * 19 ^ 10) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 931) (s := 137940) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 17689) (s := 2627757) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 336091) (s := 49934280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6385729) (s := 948758217) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 121328851) (s := 18026413020) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2305248169) (s := 342501854277) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 43799715211) (s := 6507535238160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 832194589009) (s := 123643169531937) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 15811697191171) (s := 2349220221113700) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 3 * 19 ^ 9) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact (h19 ⟨rfl,rfl,rfl⟩).elim
    · exact seed_of_checks (u := 123823) (s := 18440400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near245 (by decide +kernel)
    · exact seed_of_checks (u := 2352637) (s := 350416000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near319 (by decide +kernel)
    · exact seed_of_checks (u := 44700103) (s := 6657952400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near365 (by decide +kernel)
    · exact seed_of_checks (u := 849301957) (s := 126501144000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 16136737183) (s := 2403521784400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near376 (by decide +kernel)
    · exact seed_of_checks (u := 306598006477) (s := 45666913952000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near378 (by decide +kernel)
    · exact seed_of_checks (u := 5825362123063) (s := 867671365136400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near379 (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 2 ≤ a) (hmax : a ≤ 3) (hb : 1 ≤ b)
    (h17 : ¬ (a = 3 ∧ 23 = 17)) (h19 : ¬ (a = 3 ∧ 23 = 19 ∧ b = 1))
    (h : 81 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 2 * 23 ^ 9) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1127) (s := 165528) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near381 (by decide +kernel)
    · exact seed_of_checks (u := 25921) (s := 3814041) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near384 (by decide +kernel)
    · exact seed_of_checks (u := 596183) (s := 87729840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near385 (by decide +kernel)
    · exact seed_of_checks (u := 13712209) (s := 2017793217) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near393 (by decide +kernel)
    · exact seed_of_checks (u := 315380807) (s := 46409250888) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 7253758561) (s := 1067412777321) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near394 (by decide +kernel)
    · exact seed_of_checks (u := 166836446903) (s := 24550493885280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near395 (by decide +kernel)
    · exact seed_of_checks (u := 3837238278769) (s := 564661359368337) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near396 (by decide +kernel)
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 3 * 23 ^ 9) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 7889) (s := 1161600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near413 (by decide +kernel)
    · exact seed_of_checks (u := 181447) (s := 26765200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near421 (by decide +kernel)
    · exact seed_of_checks (u := 4173281) (s := 615648000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near427 (by decide +kernel)
    · exact seed_of_checks (u := 95985463) (s := 14159952400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near434 (by decide +kernel)
    · exact seed_of_checks (u := 2207665649) (s := 325678953600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 50776309927) (s := 7490615981200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near435 (by decide +kernel)
    · exact seed_of_checks (u := 1167855128321) (s := 172284167616000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near436 (by decide +kernel)
    · exact seed_of_checks (u := 26860667951383) (s := 3962535855216400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near437 (by decide +kernel)

private lemma seeds29 {a b : ℕ} (ha : 2 ≤ a) (hmax : a ≤ 3) (hb : 1 ≤ b)
    (h17 : ¬ (a = 3 ∧ 29 = 17)) (h19 : ¬ (a = 3 ∧ 29 = 19 ∧ b = 1))
    (h : 81 * (7 ^ a * 29 ^ b) * (29+2) ^ 4 < NB) : Seed 29 a b := by
  interval_cases a
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 2 * 29 ^ 8) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1421) (s := 206910) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near438 (by decide +kernel)
    · exact seed_of_checks (u := 41209) (s := 6007287) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near439 (by decide +kernel)
    · exact seed_of_checks (u := 1195061) (s := 174218220) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near440 (by decide +kernel)
    · exact seed_of_checks (u := 34656769) (s := 5052335277) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near441 (by decide +kernel)
    · exact seed_of_checks (u := 1005046301) (s := 146517729930) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 29146342729) (s := 4249014174867) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near442 (by decide +kernel)
    · exact seed_of_checks (u := 845243939141) (s := 123221411078040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near443 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 ^ 3 * 29 ^ 8) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 9947) (s := 1452000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near444 (by decide +kernel)
    · exact seed_of_checks (u := 288463) (s := 42156400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near445 (by decide +kernel)
    · exact seed_of_checks (u := 8365427) (s := 1222584000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near446 (by decide +kernel)
    · exact seed_of_checks (u := 242597383) (s := 35454984400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near447 (by decide +kernel)
    · exact seed_of_checks (u := 7035324107) (s := 1028194596000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near448 (by decide +kernel)
    · exact seed_of_checks (u := 204024399103) (s := 29817643332400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near449 (by decide +kernel)
    · exact seed_of_checks (u := 5916707573987) (s := 864711656688000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near450 (by decide +kernel)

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
    (seeds : ∀ {a b}, 2 ≤ a → a ≤ 3 → 1 ≤ b →
      ¬ (a = 3 ∧ p = 17) → ¬ (a = 3 ∧ p = 19 ∧ b = 1) → 81 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha2 : 2 ≤ a) (hmax : a ≤ 3)
    (h17 : ¬ (a = 3 ∧ p = 17)) (h19 : ¬ (a = 3 ∧ p = 19 ∧ b = 1))
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 81 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (81 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (81 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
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
  obtain ⟨hg,hl⟩ := seeds ha2 hmax hb h17 h19 small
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro at19 at17 large xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  have he3 : e3 = 4 := (he3_eq rfl).symm
  subst e3
  change 2 ≤ a at ha
  by_cases hlarge : 4 ≤ a
  · exact large [(3,4),(7,a)] ys
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp7, rfl, hlarge, by simp⟩ .nil), hys, hlen⟩ hpair
  have hmax : a ≤ 3 := by omega
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  by_cases h17 : a = 3 ∧ p = 17
  · rcases h17 with ⟨rfl, rfl⟩
    exact at17 [(3,4),(7,3),(17,b)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)]
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
         (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩
           (.cons ⟨hp, rfl, hb, by simp⟩ .nil)), rest, rfl⟩ hpair hn hW hdef
  by_cases h19 : a = 3 ∧ p = 19 ∧ b = 1
  · rcases h19 with ⟨rfl, rfl, rfl⟩
    exact at19 [(3,4),(7,3),(19,1)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)]
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
         (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩
           (.cons ⟨hp, rfl, le_rfl, fun _ => rfl⟩ .nil)), rest, rfl⟩ hpair hn hW hdef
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
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 ha hmax h17 h19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 ha hmax h17 h19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 ha hmax h17 h19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 ha hmax h17 h19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
