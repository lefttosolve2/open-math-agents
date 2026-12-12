import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-
Use the two supplied closures at exponent a ≥ 3 of 7 and at a = 1 with
first prime 17. In the remaining cases the geometric upper bound gives
p < 29 at a = 1, p < 31 at a = 2. Check the resulting 48 first powers.
The common divisor 5103 represents all but ten positive excesses below 46.
Lift coverage from 46 for each first power, and rule out the ten small
excesses by divisibility and exact last-prime windows.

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
  | u, s, _, [] => s = 2 * (729 * u) + D ∧ 729 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (729 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (729 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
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

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (729 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (729 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (729 * (u * T)) := by
    rw [show 2 * (729 * (u * T)) = 2 * (729 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (729 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (729 * u))) 0) && Nat.blt s (2 * (729 * u))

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
  Ds.all (lastD u s lo)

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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (729 * u)) ∣ D)
    (hlt : s < 2 * (729 * u)) : okB u s = true := by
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
    (hq : q.Prime) (hu : 0 < u)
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
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 729 * (u * q ^ j * T) := by
          have hp : 0 < 729 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 729 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 729 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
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


private lemma sig5103 : ∑ d ∈ Nat.divisors 5103, d = 8744 := by
  rw [show (5103 : ℕ) = 3 ^ 6 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 5103 % d = 0 ∧ d < 5103) {N : ℕ}
    (hN : 5103 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (5103 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 5103 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (8019 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 8019 * x * x ≤ 8019 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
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
  | u, s, (q, e) :: ys => 729 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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

private lemma invBound {u s q e : ℕ} (h : 1291 * u ≤ s) : 1291 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 1291 * (u * q ^ e) = (1291 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 1291 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 8019 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 11 * u ≤ q := by omega
      have h1 : 8019 * u * u ≤ 729 * (u * T) := by
        calc 8019 * u * u = 729 * u * (11 * u) := by ring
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

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 729 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    729 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 729 * u - 46) / 50 < q := by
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
    (hq : q.Prime) (hinv : 1291 * u ≤ s)
    (hnext : ∀ u' s', 1291 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (729 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 1291 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  1291 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 1291 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 1291 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma core_gen {lo u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (729 * u0).divisors, d = S0)
    (hcov0 : Cov (729 * u0)) (h5103 : 5103 ∣ 729 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 729 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h5103 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 729 * u := fun u => ⟨243 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (729 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 729 * u0 * q1 ^ e1 = 729 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 729 * (u0 * q1 ^ e1) * q2 ^ e2 = 729 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (729 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



namespace Seven

private lemma sub5103 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 5103) : R ⊆ Nat.divisors 5103 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL19 : List ℕ := [32319, 13851, 10773, 5103, 4617, 3591, 1701, 1539, 1197, 729, 567, 513, 399, 243, 189, 171, 133, 81, 63, 57, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (96957 % d) 0 && Nat.blt d 96957) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 77877 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 77877 → ∃ T ⊆ (96957 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (96957 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (96957 : ℕ).properDivisors, d = 77923 := by
  have h := propsum (N := 5103 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig5103,
    show sigmaPE 19 1 = 20 by rfl, show 5103 * 19 ^ 1 = 96957 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 8744 * 20 = 77923 + 96957))

private lemma cov_base19 : Cov 96957 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 5103, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub5103 (by decide), by decide⟩
  · exact ⟨{1}, sub5103 (by decide), by decide⟩
  · exact ⟨{21}, sub5103 (by decide), by decide⟩
  · exact ⟨{3}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub5103 (by decide), by decide⟩
  · exact ⟨{81}, sub5103 (by decide), by decide⟩
  · exact ⟨{63}, sub5103 (by decide), by decide⟩
  · exact ⟨{7}, sub5103 (by decide), by decide⟩
  · exact ⟨{27}, sub5103 (by decide), by decide⟩
  · exact ⟨{9}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub5103 (by decide), by decide⟩
  · exact ⟨{3, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub5103 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub5103 (by decide), by decide⟩
  · exact ⟨{9, 81}, sub5103 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub5103 (by decide), by decide⟩
  · exact ⟨{9, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{189}, sub5103 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (5103 * 19 ^ (k + 1))
  | 0 => by
    rw [show 5103 * 19 ^ (0 + 1) = 96957 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 96957) (N := 5103 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig5103]
      omega

private def baseL23 : List ℕ := [39123, 16767, 13041, 5589, 5103, 4347, 1863, 1701, 1449, 729, 621, 567, 483, 243, 207, 189, 161, 81, 69, 63, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (117369 % d) 0 && Nat.blt d 117369) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 92441 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 92441 → ∃ T ⊆ (117369 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (117369 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (117369 : ℕ).properDivisors, d = 92487 := by
  have h := propsum (N := 5103 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig5103,
    show sigmaPE 23 1 = 24 by rfl, show 5103 * 23 ^ 1 = 117369 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 8744 * 24 = 92487 + 117369))

private lemma cov_base23 : Cov 117369 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 5103, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub5103 (by decide), by decide⟩
  · exact ⟨{1}, sub5103 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{3}, sub5103 (by decide), by decide⟩
  · exact ⟨{27}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 189}, sub5103 (by decide), by decide⟩
  · exact ⟨{7}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub5103 (by decide), by decide⟩
  · exact ⟨{9}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub5103 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{81}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub5103 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub5103 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub5103 (by decide), by decide⟩
  · exact ⟨{63}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub5103 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub5103 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub5103 (by decide), by decide⟩
  · exact ⟨{21}, sub5103 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub5103 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (5103 * 23 ^ (k + 1))
  | 0 => by
    rw [show 5103 * 23 ^ (0 + 1) = 117369 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 117369) (N := 5103 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig5103]
      omega

/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem near0 : Good 2 94829 134307840 33 NB :=
  (chkN_sound [] sk_nil 2 94829 134307840 33 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 2939699 4167740160 33 NB :=
  (chkN_sound [] sk_nil 2 2939699 4167740160 33 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 91130669 129204142080 33 NB :=
  (chkN_sound [] sk_nil 2 91130669 129204142080 33 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 2825050739 4005332601600 33 NB :=
  (chkN_sound [] sk_nil 2 2825050739 4005332601600 33 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 2714873760179 3849124764445440 33 NB :=
  (chkN_sound [] sk_nil 2 2714873760179 3849124764445440 33 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 84161086565549 119322867702005760 33 NB :=
  (chkN_sound [] sk_nil 2 84161086565549 119322867702005760 33 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 5733058499 8084580683520 39 NB :=
  (chkN_sound [] sk_nil 2 5733058499 8084580683520 39 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 7848557085131 11067791115229440 39 NB :=
  (chkN_sound [] sk_nil 2 7848557085131 11067791115229440 39 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 5142179 7231637760 43 NB :=
  (chkN_sound [] sk_nil 2 5142179 7231637760 43 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 8644002899 12156559353600 43 NB :=
  (chkN_sound [] sk_nil 2 8644002899 12156559353600 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 3 3059 4197120 25 NB :=
  (good_split (chkN_sound [(2, 94829, 134307840, 33), (2, 2939699, 4167740160, 33), (2, 91130669, 129204142080, 33), (2, 2825050739, 4005332601600, 33), (2, 2714873760179, 3849124764445440, 33), (2, 84161086565549, 119322867702005760, 33), (2, 5733058499, 8084580683520, 39), (2, 7848557085131, 11067791115229440, 39), (2, 5142179, 7231637760, 43), (2, 8644002899, 12156559353600, 43)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 3059 4197120 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3059 4197120 43 NB (by decide +kernel) rfl (by decide)))

private theorem near11 : Good 2 2181067 3094676480 33 NB :=
  (chkN_sound [] sk_nil 2 2181067 3094676480 33 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 2096005387 2977078773760 33 NB :=
  (chkN_sound [] sk_nil 2 2096005387 2977078773760 33 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 64976166997 92289538695200 33 NB :=
  (chkN_sound [] sk_nil 2 64976166997 92289538695200 33 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 62442096484117 88690249780763680 33 NB :=
  (chkN_sound [] sk_nil 2 62442096484117 88690249780763680 33 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 96318733 136069056480 39 NB :=
  (chkN_sound [] sk_nil 2 96318733 136069056480 39 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 131860345477 186282213249440 39 NB :=
  (chkN_sound [] sk_nil 2 131860345477 186282213249440 39 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 180516812958013 255020353613411680 39 NB :=
  (chkN_sound [] sk_nil 2 180516812958013 255020353613411680 39 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 2884637 4061762880 43 NB :=
  (chkN_sound [] sk_nil 2 2884637 4061762880 43 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 118270117 166628986720 43 NB :=
  (chkN_sound [] sk_nil 2 118270117 166628986720 43 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 4849074797 6831885164160 43 NB :=
  (chkN_sound [] sk_nil 2 4849074797 6831885164160 43 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 198812066677 280107388439200 43 NB :=
  (chkN_sound [] sk_nil 2 198812066677 280107388439200 43 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 334203084084037 470860524028058080 43 NB :=
  (chkN_sound [] sk_nil 2 334203084084037 470860524028058080 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 3 70357 96708640 25 NB :=
  (good_split (chkN_sound [(2, 2181067, 3094676480, 33), (2, 2096005387, 2977078773760, 33), (2, 64976166997, 92289538695200, 33), (2, 62442096484117, 88690249780763680, 33), (2, 96318733, 136069056480, 39), (2, 131860345477, 186282213249440, 39), (2, 180516812958013, 255020353613411680, 39), (2, 2884637, 4061762880, 43), (2, 118270117, 166628986720, 43), (2, 4849074797, 6831885164160, 43), (2, 198812066677, 280107388439200, 43), (2, 334203084084037, 470860524028058080, 43)] (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 sk_nil)))))))))))) 3 70357 96708640 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 70357 96708640 43 NB (by decide +kernel) rfl (by decide)))

private theorem near24 : Good 2 48208123901 68478195302400 33 NB :=
  (chkN_sound [] sk_nil 2 48208123901 68478195302400 33 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 1494451840931 2122826278848000 33 NB :=
  (chkN_sound [] sk_nil 2 1494451840931 2122826278848000 33 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 3032787945971 4284827762265600 39 NB :=
  (chkN_sound [] sk_nil 2 3032787945971 4284827762265600 39 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 2720212691 3832768012800 43 NB :=
  (chkN_sound [] sk_nil 2 2720212691 3832768012800 43 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 4572677533571 6442976457408000 43 NB :=
  (chkN_sound [] sk_nil 2 4572677533571 6442976457408000 43 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 2992072139 4210928524800 45 NB :=
  (chkN_sound [] sk_nil 2 2992072139 4210928524800 45 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 128659101977 181072151040000 45 NB :=
  (chkN_sound [] sk_nil 2 128659101977 181072151040000 45 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 5532341385011 7786104719193600 45 NB :=
  (chkN_sound [] sk_nil 2 5532341385011 7786104719193600 45 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 3574628099 5020636915200 49 NB :=
  (chkN_sound [] sk_nil 2 3574628099 5020636915200 49 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 168007520653 235972159488000 49 NB :=
  (chkN_sound [] sk_nil 2 168007520653 235972159488000 49 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 7896353470691 11090693720409600 49 NB :=
  (chkN_sound [] sk_nil 2 7896353470691 11090693720409600 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 3 1618211 2224473600 25 NB :=
  (good_split (chkN_sound [(2, 48208123901, 68478195302400, 33), (2, 1494451840931, 2122826278848000, 33), (2, 3032787945971, 4284827762265600, 39), (2, 2720212691, 3832768012800, 43), (2, 4572677533571, 6442976457408000, 43), (2, 2992072139, 4210928524800, 45), (2, 128659101977, 181072151040000, 45), (2, 5532341385011, 7786104719193600, 45), (2, 3574628099, 5020636915200, 49), (2, 168007520653, 235972159488000, 49), (2, 7896353470691, 11090693720409600, 49)] (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 sk_nil))))))))))) 3 1618211 2224473600 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1618211 2224473600 49 NB (by decide +kernel) rfl (by decide)))

private theorem near36 : Good 2 35767317733 50804926206240 33 NB :=
  (chkN_sound [] sk_nil 2 35767317733 50804926206240 33 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 34372392341413 48825171302362400 33 NB :=
  (chkN_sound [] sk_nil 2 34372392341413 48825171302362400 33 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 50952609757 71986436225760 39 NB :=
  (chkN_sound [] sk_nil 2 50952609757 71986436225760 39 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 69754122757333 98551375389637280 39 NB :=
  (chkN_sound [] sk_nil 2 69754122757333 98551375389637280 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 3 37218853 51163067680 25 NB :=
  (good_split (chkN_sound [(2, 35767317733, 50804926206240, 33), (2, 34372392341413, 48825171302362400, 33), (2, 50952609757, 71986436225760, 39), (2, 69754122757333, 98551375389637280, 39)] (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 sk_nil)))) 3 37218853 51163067680 25 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 37218853 51163067680 41 NB (by decide +kernel) rfl (by decide)))

private theorem near41 : Good 3 3857 5246400 31 NB :=
  (chkN_sound [] sk_nil 3 3857 5246400 31 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 3 111853 152320480 31 NB :=
  (chkN_sound [] sk_nil 3 111853 152320480 31 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 3 3243737 4417468800 31 NB :=
  (chkN_sound [] sk_nil 3 3243737 4417468800 31 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 3 94068373 128106770080 31 NB :=
  (chkN_sound [] sk_nil 3 94068373 128106770080 31 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 3 4123 5596160 33 NB :=
  (chkN_sound [] sk_nil 3 4123 5596160 33 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 3 3962203 5383505920 33 NB :=
  (chkN_sound [] sk_nil 3 3962203 5383505920 33 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 3 122828293 166888858400 33 NB :=
  (chkN_sound [] sk_nil 3 122828293 166888858400 33 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 3 118037989573 160380198518560 33 NB :=
  (chkN_sound [] sk_nil 3 118037989573 160380198518560 33 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 3 3659177676763 4971786154250240 33 NB :=
  (chkN_sound [] sk_nil 3 3659177676763 4971786154250240 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 4 133 174880 21 NB :=
  (good_split (chkN_sound [(3, 3059, 4197120, 25), (3, 70357, 96708640, 25), (3, 1618211, 2224473600, 25), (3, 37218853, 51163067680, 25), (3, 3857, 5246400, 31), (3, 111853, 152320480, 31), (3, 3243737, 4417468800, 31), (3, 94068373, 128106770080, 31), (3, 4123, 5596160, 33), (3, 3962203, 5383505920, 33), (3, 122828293, 166888858400, 33), (3, 118037989573, 160380198518560, 33), (3, 3659177676763, 4971786154250240, 33)] (sk_cons near10 (sk_cons near23 (sk_cons near35 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil))))))))))))) 4 133 174880 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 133 174880 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 3 58121 79955136 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 58121 79955136 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 58121 79955136 49 NB (by decide +kernel) rfl (by decide)))

private theorem near52 : Good 3 1336783 1842299592 25 NB :=
  (chkN_sound [] sk_nil 3 1336783 1842299592 25 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 3 30746009 42376222080 25 NB :=
  (chkN_sound [] sk_nil 3 30746009 42376222080 25 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 3 707158207 974656439304 25 NB :=
  (chkN_sound [] sk_nil 3 707158207 974656439304 25 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 3 2125207 2901705144 31 NB :=
  (chkN_sound [] sk_nil 3 2125207 2901705144 31 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 3 1787299087 2440433970024 31 NB :=
  (chkN_sound [] sk_nil 3 1787299087 2440433970024 31 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 3 2428447 3308143752 33 NB :=
  (chkN_sound [] sk_nil 3 2428447 3308143752 33 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 3 75281857 102555787776 33 NB :=
  (chkN_sound [] sk_nil 3 75281857 102555787776 33 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 3 2333737567 3179232752520 33 NB :=
  (chkN_sound [] sk_nil 3 2333737567 3179232752520 33 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 3 4736004847 6417135917544 39 NB :=
  (chkN_sound [] sk_nil 3 4736004847 6417135917544 39 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 3 6483590635543 8785059197713368 39 NB :=
  (chkN_sound [] sk_nil 3 6483590635543 8785059197713368 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near62 : Good 4 2527 3331464 21 NB :=
  (good_split (chkN_sound [(3, 58121, 79955136, 25), (3, 1336783, 1842299592, 25), (3, 30746009, 42376222080, 25), (3, 707158207, 974656439304, 25), (3, 2125207, 2901705144, 31), (3, 1787299087, 2440433970024, 31), (3, 2428447, 3308143752, 33), (3, 75281857, 102555787776, 33), (3, 2333737567, 3179232752520, 33), (3, 4736004847, 6417135917544, 39), (3, 6483590635543, 8785059197713368, 39)] (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 sk_nil))))))))))) 4 2527 3331464 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2527 3331464 39 NB (by decide +kernel) rfl (by decide)))

private theorem near63 : Good 2 32898171509 46771899432960 33 NB :=
  (chkN_sound [] sk_nil 2 32898171509 46771899432960 33 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 1019843316779 1449930401779200 33 NB :=
  (chkN_sound [] sk_nil 2 1019843316779 1449930401779200 33 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 2069634118139 2926618207434240 39 NB :=
  (chkN_sound [] sk_nil 2 2069634118139 2926618207434240 39 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 1856326619 2617852869120 43 NB :=
  (chkN_sound [] sk_nil 2 1856326619 2617852869120 43 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 3120485046539 4400674486003200 43 NB :=
  (chkN_sound [] sk_nil 2 3120485046539 4400674486003200 43 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 47484857 66851727360 45 NB :=
  (chkN_sound [] sk_nil 2 47484857 66851727360 45 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 2041848851 2876143633920 45 NB :=
  (chkN_sound [] sk_nil 2 2041848851 2876143633920 45 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 87799500593 123675695616000 45 NB :=
  (chkN_sound [] sk_nil 2 87799500593 123675695616000 45 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 3775378525499 5318056430845440 45 NB :=
  (chkN_sound [] sk_nil 2 3775378525499 5318056430845440 45 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 2439396491 3429189742080 49 NB :=
  (chkN_sound [] sk_nil 2 2439396491 3429189742080 49 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 114651635077 161173437235200 49 NB :=
  (chkN_sound [] sk_nil 2 114651635077 161173437235200 49 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 5388626848619 7575153069411840 49 NB :=
  (chkN_sound [] sk_nil 2 5388626848619 7575153069411840 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 3 1104299 1519357440 25 NB :=
  (good_split (chkN_sound [(2, 32898171509, 46771899432960, 33), (2, 1019843316779, 1449930401779200, 33), (2, 2069634118139, 2926618207434240, 39), (2, 1856326619, 2617852869120, 43), (2, 3120485046539, 4400674486003200, 43), (2, 47484857, 66851727360, 45), (2, 2041848851, 2876143633920, 45), (2, 87799500593, 123675695616000, 45), (2, 3775378525499, 5318056430845440, 45), (2, 2439396491, 3429189742080, 49), (2, 114651635077, 161173437235200, 49), (2, 5388626848619, 7575153069411840, 49)] (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 sk_nil)))))))))))) 3 1104299 1519357440 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1104299 1519357440 49 NB (by decide +kernel) rfl (by decide)))

private theorem near76 : Good 2 34771062613 49256998445760 39 NB :=
  (chkN_sound [] sk_nil 2 34771062613 49256998445760 39 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 1041353957 1470358162560 43 NB :=
  (chkN_sound [] sk_nil 2 1041353957 1470358162560 43 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 42695512237 60319693192640 43 NB :=
  (chkN_sound [] sk_nil 2 42695512237 60319693192640 43 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 1750516001717 2473142429425920 43 NB :=
  (chkN_sound [] sk_nil 2 1750516001717 2473142429425920 43 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 71771156070397 101398874614990400 43 NB :=
  (chkN_sound [] sk_nil 2 71771156070397 101398874614990400 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 25398877 35008527680 25 NB :=
  (good_split (chkN_sound [(2, 34771062613, 49256998445760, 39), (2, 1041353957, 1470358162560, 43), (2, 42695512237, 60319693192640, 43), (2, 1750516001717, 2473142429425920, 43), (2, 71771156070397, 101398874614990400, 43)] (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 sk_nil))))) 3 25398877 35008527680 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 25398877 35008527680 43 NB (by decide +kernel) rfl (by decide)))

private theorem near82 : Good 3 584174171 805259443200 25 NB :=
  (chkN_sound [] sk_nil 3 584174171 805259443200 25 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 3 13436005933 18521030500160 25 NB :=
  (chkN_sound [] sk_nil 3 13436005933 18521030500160 25 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 3 40378933 55140013760 31 NB :=
  (chkN_sound [] sk_nil 3 40378933 55140013760 31 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 3 33958682653 46374650768960 31 NB :=
  (chkN_sound [] sk_nil 3 33958682653 46374650768960 31 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 3 1488403 2025809920 33 NB :=
  (chkN_sound [] sk_nil 3 1488403 2025809920 33 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 3 46140493 62863414080 33 NB :=
  (chkN_sound [] sk_nil 3 46140493 62863414080 33 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 3 1430355283 1948829143040 33 NB :=
  (chkN_sound [] sk_nil 3 1430355283 1948829143040 33 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 3 65729797 89072329920 39 NB :=
  (chkN_sound [] sk_nil 3 65729797 89072329920 39 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 3 89984092093 121942425309760 39 NB :=
  (chkN_sound [] sk_nil 3 89984092093 121942425309760 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 4 48013 63306560 21 NB :=
  (good_split (chkN_sound [(3, 1104299, 1519357440, 25), (3, 25398877, 35008527680, 25), (3, 584174171, 805259443200, 25), (3, 13436005933, 18521030500160, 25), (3, 40378933, 55140013760, 31), (3, 33958682653, 46374650768960, 31), (3, 1488403, 2025809920, 33), (3, 46140493, 62863414080, 33), (3, 1430355283, 1948829143040, 33), (3, 65729797, 89072329920, 39), (3, 89984092093, 121942425309760, 39)] (sk_cons near75 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 sk_nil))))))))))) 4 48013 63306560 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 48013 63306560 39 NB (by decide +kernel) rfl (by decide)))

private theorem near92 : Good 2 19377023018801 27548877900434880 33 NB :=
  (chkN_sound [] sk_nil 2 19377023018801 27548877900434880 33 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 35270205761 49739566095168 43 NB :=
  (chkN_sound [] sk_nil 2 35270205761 49739566095168 43 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 59289215884241 83613423062028480 43 NB :=
  (chkN_sound [] sk_nil 2 59289215884241 83613423062028480 43 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 902212283 1270192053504 45 NB :=
  (chkN_sound [] sk_nil 2 902212283 1270192053504 45 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 1668190511267 2349855298982400 45 NB :=
  (chkN_sound [] sk_nil 2 1668190511267 2349855298982400 45 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 71732191984481 101043806724244416 45 NB :=
  (chkN_sound [] sk_nil 2 71732191984481 101043806724244416 45 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 986139007 1385664058368 49 NB :=
  (chkN_sound [] sk_nil 2 986139007 1385664058368 49 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 46348533329 65155078744512 49 NB :=
  (chkN_sound [] sk_nil 2 46348533329 65155078744512 49 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 2178381066463 3062317568993280 49 NB :=
  (chkN_sound [] sk_nil 2 2178381066463 3062317568993280 49 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 102383910123761 143928954610685376 49 NB :=
  (chkN_sound [] sk_nil 2 102383910123761 143928954610685376 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 3 20981681 28868001216 25 NB :=
  (good_split (chkN_sound [(2, 19377023018801, 27548877900434880, 33), (2, 35270205761, 49739566095168, 43), (2, 59289215884241, 83613423062028480, 43), (2, 902212283, 1270192053504, 45), (2, 1668190511267, 2349855298982400, 45), (2, 71732191984481, 101043806724244416, 45), (2, 986139007, 1385664058368, 49), (2, 46348533329, 65155078744512, 49), (2, 2178381066463, 3062317568993280, 49), (2, 102383910123761, 143928954610685376, 49)] (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 sk_nil)))))))))) 3 20981681 28868001216 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20981681 28868001216 49 NB (by decide +kernel) rfl (by decide)))

private theorem near103 : Good 2 38368381759141 54144582514052800 45 NB :=
  (chkN_sound [] sk_nil 2 38368381759141 54144582514052800 45 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 22681197161 31928009344896 49 NB :=
  (chkN_sound [] sk_nil 2 22681197161 31928009344896 49 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 1066016266567 1501281606071464 49 NB :=
  (chkN_sound [] sk_nil 2 1066016266567 1501281606071464 49 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 3 482578663 665166861352 25 NB :=
  (chkN_sound [(2, 38368381759141, 54144582514052800, 45), (2, 22681197161, 31928009344896, 49), (2, 1066016266567, 1501281606071464, 49)] (sk_cons near103 (sk_cons near104 (sk_cons near105 sk_nil))) 3 482578663 665166861352 25 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 3 11099309249 15300040644480 25 NB :=
  (chkN_sound [] sk_nil 3 11099309249 15300040644480 25 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 3 767199727 1047667877464 31 NB :=
  (chkN_sound [] sk_nil 3 767199727 1047667877464 31 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 3 645214970407 881124769948744 31 NB :=
  (chkN_sound [] sk_nil 3 645214970407 881124769948744 31 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 3 18711234141803 25552619531346960 31 NB :=
  (chkN_sound [] sk_nil 3 18711234141803 25552619531346960 31 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 3 28279657 38490668288 33 NB :=
  (chkN_sound [] sk_nil 3 28279657 38490668288 33 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 3 876669367 1194413550312 33 NB :=
  (chkN_sound [] sk_nil 3 876669367 1194413550312 33 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 3 27176750377 37028022893056 33 NB :=
  (chkN_sound [] sk_nil 3 27176750377 37028022893056 33 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 3 842479261687 1147869912518120 33 NB :=
  (chkN_sound [] sk_nil 3 842479261687 1147869912518120 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 4 912247 1202833384 21 NB :=
  (good_split (chkN_sound [(3, 20981681, 28868001216, 25), (3, 482578663, 665166861352, 25), (3, 11099309249, 15300040644480, 25), (3, 767199727, 1047667877464, 31), (3, 645214970407, 881124769948744, 31), (3, 18711234141803, 25552619531346960, 31), (3, 28279657, 38490668288, 33), (3, 876669367, 1194413550312, 33), (3, 27176750377, 37028022893056, 33), (3, 842479261687, 1147869912518120, 33)] (sk_cons near102 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 sk_nil)))))))))) 4 912247 1202833384 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 912247 1202833384 33 NB (by decide +kernel) rfl (by decide)))

private theorem near116 : Good 4 17332693 22853843040 21 NB :=
  (chkN_sound [] sk_nil 4 17332693 22853843040 21 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 3 7574386841 10421352636096 25 NB :=
  (chkN_sound [] sk_nil 3 7574386841 10421352636096 25 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 3 174210897343 240125333656712 25 NB :=
  (chkN_sound [] sk_nil 3 174210897343 240125333656712 25 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 4 329321167 434223026504 21 NB :=
  (chkN_sound [(3, 7574386841, 10421352636096, 25), (3, 174210897343, 240125333656712, 25)] (sk_cons near117 (sk_cons near118 sk_nil)) 4 329321167 434223026504 21 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 4 6257102173 8250237512320 21 NB :=
  (chkN_sound [] sk_nil 4 6257102173 8250237512320 21 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 4 118884941287 156754512742824 21 NB :=
  (chkN_sound [] sk_nil 4 118884941287 156754512742824 21 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 4 2258813884453 2978335742122400 21 NB :=
  (chkN_sound [] sk_nil 4 2258813884453 2978335742122400 21 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 4 161 209856 25 NB :=
  (chkN_sound [] sk_nil 4 161 209856 25 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 3 3419798263 4614476934760 33 NB :=
  (chkN_sound [] sk_nil 3 3419798263 4614476934760 33 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 3 106013746153 143048789812992 33 NB :=
  (chkN_sound [] sk_nil 3 106013746153 143048789812992 33 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 3 3286426130743 4434512489038184 33 NB :=
  (chkN_sound [] sk_nil 3 3286426130743 4434512489038184 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 4 3703 4835432 25 NB :=
  (good_split (chkN_sound [(3, 3419798263, 4614476934760, 33), (3, 106013746153, 143048789812992, 33), (3, 3286426130743, 4434512489038184, 33)] (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil))) 4 3703 4835432 25 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3703 4835432 35 NB (by decide +kernel) rfl (by decide)))

private theorem near128 : Good 4 85169 111223680 25 NB :=
  (chkN_sound [] sk_nil 4 85169 111223680 25 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 4 1958887 2558153384 25 NB :=
  (chkN_sound [] sk_nil 4 1958887 2558153384 25 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 4 1036251223 1353263349992 25 NB :=
  (chkN_sound [] sk_nil 4 1036251223 1353263349992 25 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 4 23833778129 31125057058560 25 NB :=
  (chkN_sound [] sk_nil 4 23833778129 31125057058560 25 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 4 548176896967 715876312355624 25 NB :=
  (chkN_sound [] sk_nil 4 548176896967 715876312355624 25 NB (by decide +kernel) rfl (by decide))

private def Seed (p b : ℕ) : Prop :=
  let u := 7 * p ^ b
  let s := 8744 * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p b u s : ℕ} (hu : 7 * p ^ b = u)
    (hs : 8744 * sigmaPE p b = s) (hinv : 1291 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds19 {b : ℕ} (hb : 1 ≤ b) (h : 729 * (7 * 19 ^ b) * 21 ^ 4 < NB) : Seed 19 b := by
  have hb' : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 * 19 ^ 10) * 21 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 133) (s := 174880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near50 (by decide +kernel)
  · exact seed_of_checks (u := 2527) (s := 3331464) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near62 (by decide +kernel)
  · exact seed_of_checks (u := 48013) (s := 63306560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near91 (by decide +kernel)
  · exact seed_of_checks (u := 912247) (s := 1202833384) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near115 (by decide +kernel)
  · exact seed_of_checks (u := 17332693) (s := 22853843040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near116 (by decide +kernel)
  · exact seed_of_checks (u := 329321167) (s := 434223026504) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near119 (by decide +kernel)
  · exact seed_of_checks (u := 6257102173) (s := 8250237512320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near120 (by decide +kernel)
  · exact seed_of_checks (u := 118884941287) (s := 156754512742824) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near121 (by decide +kernel)
  · exact seed_of_checks (u := 2258813884453) (s := 2978335742122400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near122 (by decide +kernel)

private lemma seeds23 {b : ℕ} (hb : 1 ≤ b) (h : 729 * (7 * 23 ^ b) * 25 ^ 4 < NB) : Seed 23 b := by
  have hb' : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 * 23 ^ 9) * 25 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 161) (s := 209856) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near123 (by decide +kernel)
  · exact seed_of_checks (u := 3703) (s := 4835432) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near127 (by decide +kernel)
  · exact seed_of_checks (u := 85169) (s := 111223680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near128 (by decide +kernel)
  · exact seed_of_checks (u := 1958887) (s := 2558153384) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near129 (by decide +kernel)
  · exact seed_of_checks (u := 45054401) (s := 58837536576) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1036251223) (s := 1353263349992) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near130 (by decide +kernel)
  · exact seed_of_checks (u := 23833778129) (s := 31125057058560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near131 (by decide +kernel)
  · exact seed_of_checks (u := 548176896967) (s := 715876312355624) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near132 (by decide +kernel)

private lemma nd250 (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 729 * 7 := by
  rw [show 729 * 7 = 3 ^ 6 * 7 ^ 1 by decide]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (5103 * p ^ (k+1)))
    (seeds : ∀ {b}, 1 ≤ b → 729 * (7 * p ^ b) * (p+2) ^ 4 < NB → Seed p b)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * ((7 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * ((7 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * ((7 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 * p ^ b := by
    have h := pow_ge_self (q := p) hp.pos hb
    omega
  have hbase : 5103 ∣ 729 * (7 * p ^ b) := ⟨p ^ b, by ring⟩
  have hcov : Cov (729 * (7 * p ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact hcov_p j
  have hsig : ∑ d ∈ (729 * (7 * p ^ b)).divisors, d = 8744 * sigmaPE p b := by
    rw [show 729 * (7 * p ^ b) = 5103 * p ^ b by ring, sig_mul_pow hp (nd250 p hp hp17), sig5103]
  have small : 729 * (7 * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 729 * (7 * p ^ b) * (p+2) ^ 4 =
      729 * (7 * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound29 {q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h29 : 29 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (729 * (7 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h31 : 31 ≤ q1 := by omega
  have h37 : 37 ≤ q2 := prime_gap hp2 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q3 := prime_gap hp3 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q4 := by omega
  have s0 : ∑ d ∈ (729 * 7).divisors, d = 8744 := sig5103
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
  have hprod := Nat.mul_le_mul_left 8744 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (8744 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 50803200 ≤ (2 * (729 * (7 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 50803200 := by
    calc (8744 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 50803200 =
          8744 * ((sigmaPE q0 e0 * (29 - 1)) * (sigmaPE q1 e1 * (31 - 1)) * (sigmaPE q2 e2 * (37 - 1)) * (sigmaPE q3 e3 * (41 - 1)) * (sigmaPE q4 e4 * (43 - 1))) := by norm_num; ring
      _ ≤ 8744 * ((q0 ^ e0 * 29) * (q1 ^ e1 * 31) * (q2 ^ e2 * 37) * (q3 ^ e3 * 41) * (q4 ^ e4 * 43)) := hprod
      _ = (8744 * 58642669) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (10206 * 50803200) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (729 * (7 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 50803200 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 729 * (7 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end Seven


namespace FortyNine

private lemma sig35721 : ∑ d ∈ Nat.divisors 35721, d = 62301 := by
  rw [show (35721 : ℕ) = 3 ^ 6 * 7 ^ 2 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma sub35721 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 35721) : R ⊆ Nat.divisors 35721 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [202419, 86751, 67473, 35721, 28917, 22491, 12393, 11907, 9639, 7497, 5103, 4131, 3969, 3213, 2499, 1701, 1377, 1323, 1071, 833, 729, 567, 459, 441, 357, 243, 189, 153, 147, 119, 81, 63, 51, 49, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (607257 % d) 0 && Nat.blt d 607257) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 514115 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 514115 → ∃ T ⊆ (607257 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (607257 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (607257 : ℕ).properDivisors, d = 514161 := by
  have h := propsum (N := 35721 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig35721,
    show sigmaPE 17 1 = 18 by rfl, show 35721 * 17 ^ 1 = 607257 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 62301 * 18 = 514161 + 607257))

private lemma cov_base17 : Cov 607257 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 35721, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub35721 (by decide), by decide⟩
  · exact ⟨{1}, sub35721 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub35721 (by decide), by decide⟩
  · exact ⟨{3}, sub35721 (by decide), by decide⟩
  · exact ⟨{21}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub35721 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub35721 (by decide), by decide⟩
  · exact ⟨{7}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub35721 (by decide), by decide⟩
  · exact ⟨{9}, sub35721 (by decide), by decide⟩
  · exact ⟨{27}, sub35721 (by decide), by decide⟩
  · exact ⟨{147}, sub35721 (by decide), by decide⟩
  · exact ⟨{63}, sub35721 (by decide), by decide⟩
  · exact ⟨{81}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub35721 (by decide), by decide⟩
  · exact ⟨{49}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub35721 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (35721 * 17 ^ (k + 1))
  | 0 => by
    rw [show 35721 * 17 ^ (0 + 1) = 607257 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 607257) (N := 35721 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig35721]
      omega

private def baseL19 : List ℕ := [226233, 96957, 75411, 35721, 32319, 25137, 13851, 11907, 10773, 8379, 5103, 4617, 3969, 3591, 2793, 1701, 1539, 1323, 1197, 931, 729, 567, 513, 441, 399, 243, 189, 171, 147, 133, 81, 63, 57, 49, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (678699 % d) 0 && Nat.blt d 678699) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 567275 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 567275 → ∃ T ⊆ (678699 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (678699 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (678699 : ℕ).properDivisors, d = 567321 := by
  have h := propsum (N := 35721 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig35721,
    show sigmaPE 19 1 = 20 by rfl, show 35721 * 19 ^ 1 = 678699 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 62301 * 20 = 567321 + 678699))

private lemma cov_base19 : Cov 678699 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 35721, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub35721 (by decide), by decide⟩
  · exact ⟨{1}, sub35721 (by decide), by decide⟩
  · exact ⟨{21}, sub35721 (by decide), by decide⟩
  · exact ⟨{3}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub35721 (by decide), by decide⟩
  · exact ⟨{81}, sub35721 (by decide), by decide⟩
  · exact ⟨{63}, sub35721 (by decide), by decide⟩
  · exact ⟨{7}, sub35721 (by decide), by decide⟩
  · exact ⟨{27}, sub35721 (by decide), by decide⟩
  · exact ⟨{9}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub35721 (by decide), by decide⟩
  · exact ⟨{49}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub35721 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub35721 (by decide), by decide⟩
  · exact ⟨{147}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 147}, sub35721 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub35721 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub35721 (by decide), by decide⟩
  · exact ⟨{7, 49}, sub35721 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (35721 * 19 ^ (k + 1))
  | 0 => by
    rw [show 35721 * 19 ^ (0 + 1) = 678699 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 678699) (N := 35721 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig35721]
      omega

private def baseL23 : List ℕ := [273861, 117369, 91287, 39123, 35721, 30429, 16767, 13041, 11907, 10143, 5589, 5103, 4347, 3969, 3381, 1863, 1701, 1449, 1323, 1127, 729, 621, 567, 483, 441, 243, 207, 189, 161, 147, 81, 69, 63, 49, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (821583 % d) 0 && Nat.blt d 821583) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 673595 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 673595 → ∃ T ⊆ (821583 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (821583 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (821583 : ℕ).properDivisors, d = 673641 := by
  have h := propsum (N := 35721 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig35721,
    show sigmaPE 23 1 = 24 by rfl, show 35721 * 23 ^ 1 = 821583 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 62301 * 24 = 673641 + 821583))

private lemma cov_base23 : Cov 821583 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 35721, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub35721 (by decide), by decide⟩
  · exact ⟨{1}, sub35721 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub35721 (by decide), by decide⟩
  · exact ⟨{3}, sub35721 (by decide), by decide⟩
  · exact ⟨{27}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub35721 (by decide), by decide⟩
  · exact ⟨{3, 49}, sub35721 (by decide), by decide⟩
  · exact ⟨{7}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub35721 (by decide), by decide⟩
  · exact ⟨{9}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub35721 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub35721 (by decide), by decide⟩
  · exact ⟨{81}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub35721 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub35721 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub35721 (by decide), by decide⟩
  · exact ⟨{63}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub35721 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub35721 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub35721 (by decide), by decide⟩
  · exact ⟨{21}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub35721 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (35721 * 23 ^ (k + 1))
  | 0 => by
    rw [show 35721 * 23 ^ (0 + 1) = 821583 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 821583) (N := 35721 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig35721]
      omega

private def baseL29 : List ℕ := [345303, 147987, 115101, 49329, 38367, 35721, 21141, 16443, 12789, 11907, 7047, 5481, 5103, 4263, 3969, 2349, 1827, 1701, 1421, 1323, 783, 729, 609, 567, 441, 261, 243, 203, 189, 147, 87, 81, 63, 49, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (1035909 % d) 0 && Nat.blt d 1035909) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 833075 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 833075 → ∃ T ⊆ (1035909 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (1035909 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (1035909 : ℕ).properDivisors, d = 833121 := by
  have h := propsum (N := 35721 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig35721,
    show sigmaPE 29 1 = 30 by rfl, show 35721 * 29 ^ 1 = 1035909 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 62301 * 30 = 833121 + 1035909))

private lemma cov_base29 : Cov 1035909 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 35721, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub35721 (by decide), by decide⟩
  · exact ⟨{1}, sub35721 (by decide), by decide⟩
  · exact ⟨{147}, sub35721 (by decide), by decide⟩
  · exact ⟨{3}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub35721 (by decide), by decide⟩
  · exact ⟨{63}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub35721 (by decide), by decide⟩
  · exact ⟨{7}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub35721 (by decide), by decide⟩
  · exact ⟨{9}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub35721 (by decide), by decide⟩
  · exact ⟨{9, 147}, sub35721 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub35721 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub35721 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub35721 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub35721 (by decide), by decide⟩
  · exact ⟨{27, 49}, sub35721 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub35721 (by decide), by decide⟩
  · exact ⟨{49}, sub35721 (by decide), by decide⟩
  · exact ⟨{21}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub35721 (by decide), by decide⟩
  · exact ⟨{81}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub35721 (by decide), by decide⟩
  · exact ⟨{49, 63}, sub35721 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub35721 (by decide), by decide⟩
  · exact ⟨{27}, sub35721 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub35721 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (35721 * 29 ^ (k + 1))
  | 0 => by
    rw [show 35721 * 29 ^ (0 + 1) = 1035909 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 1035909) (N := 35721 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig35721]
      omega

/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
private theorem near0 : Good 2 10096793 14689080576 33 NB :=
  (chkN_sound [] sk_nil 2 10096793 14689080576 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 9703018073 14130895514112 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 9703018073 14130895514112 33 1393 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9703018073 14130895514112 1393 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 300793560263 438058219971240 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 300793560263 438058219971240 33 1383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 300793560263 438058219971240 1383 NB (by decide +kernel) rfl (by decide)))

private theorem near3 : Good 2 547506743 790915182264 43 NB :=
  (chkN_sound [] sk_nil 2 547506743 790915182264 43 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 14005229 20197485792 45 NB :=
  (chkN_sound [] sk_nil 2 14005229 20197485792 45 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 25895668421 37365348715200 45 NB :=
  (chkN_sound [] sk_nil 2 25895668421 37365348715200 45 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 1113513742103 1606710453787368 45 NB :=
  (chkN_sound [] sk_nil 2 1113513742103 1606710453787368 45 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 719477927 1036039214376 49 NB :=
  (chkN_sound [] sk_nil 2 719477927 1036039214376 49 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 1589326740743 2288632658177448 49 NB :=
  (chkN_sound [] sk_nil 2 1589326740743 2288632658177448 49 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 160584281417 229223102388480 81 NB :=
  (chkN_sound [] sk_nil 2 160584281417 229223102388480 81 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 2243767967 3200842464264 85 NB :=
  (chkN_sound [] sk_nil 2 2243767967 3200842464264 85 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 15457317524663 22050642295151208 85 NB :=
  (chkN_sound [] sk_nil 2 15457317524663 22050642295151208 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near12 : Good 3 325703 459033768 25 NB :=
  (good_split (chkN_sound [(2, 10096793, 14689080576, 33), (2, 9703018073, 14130895514112, 33), (2, 300793560263, 438058219971240, 33), (2, 547506743, 790915182264, 43), (2, 14005229, 20197485792, 45), (2, 25895668421, 37365348715200, 45), (2, 1113513742103, 1606710453787368, 45), (2, 719477927, 1036039214376, 49), (2, 1589326740743, 2288632658177448, 49)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 sk_nil))))))))) 3 325703 459033768 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 160584281417, 229223102388480, 81), (2, 2243767967, 3200842464264, 85), (2, 15457317524663, 22050642295151208, 85)] (sk_cons near9 (sk_cons near10 (sk_cons near11 sk_nil))) 3 325703 459033768 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 2 232226239 338460898272 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 232226239 338460898272 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 338460898272 1753 3141 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 338460898272 3141 4101 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 338460898272 4101 5053 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 232226239 338460898272 5053 NB (by decide +kernel) rfl (by decide))))))

private theorem near14 : Good 2 12592655089 18224003991333 43 NB :=
  (chkN_sound [] sk_nil 2 12592655089 18224003991333 43 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 21168253204609 30634994939359755 43 NB :=
  (chkN_sound [] sk_nil 2 21168253204609 30634994939359755 43 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 322120267 465383735124 45 NB :=
  (chkN_sound [] sk_nil 2 322120267 465383735124 45 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 595600373683 860959909979400 45 NB :=
  (chkN_sound [] sk_nil 2 595600373683 860959909979400 45 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 25610816068369 37021286706017271 45 NB :=
  (chkN_sound [] sk_nil 2 25610816068369 37021286706017271 45 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 16547992321 23872070231247 49 NB :=
  (chkN_sound [] sk_nil 2 16547992321 23872070231247 49 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 59108926662289 85061791992560691 55 NB :=
  (chkN_sound [] sk_nil 2 59108926662289 85061791992560691 55 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 26076759289 37452813774411 61 NB :=
  (chkN_sound [] sk_nil 2 26076759289 37452813774411 61 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 90773199085009 130373879362908951 61 NB :=
  (chkN_sound [] sk_nil 2 90773199085009 130373879362908951 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 3 7491169 10576903071 25 NB :=
  (good_split (chkN_sound [(2, 232226239, 338460898272, 33), (2, 12592655089, 18224003991333, 43), (2, 21168253204609, 30634994939359755, 43), (2, 322120267, 465383735124, 45), (2, 595600373683, 860959909979400, 45), (2, 25610816068369, 37021286706017271, 45), (2, 16547992321, 23872070231247, 49), (2, 59108926662289, 85061791992560691, 55), (2, 26076759289, 37452813774411, 61), (2, 90773199085009, 130373879362908951, 61)] (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 sk_nil)))))))))) 3 7491169 10576903071 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7491169 10576903071 61 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 2 5341203497 7785212705280 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 5341203497 7785212705280 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5341203497 7785212705280 1753 3465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5341203497 7785212705280 3465 4441 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5341203497 7785212705280 4441 5415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5341203497 7785212705280 5415 6369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5341203497 7785212705280 6369 NB (by decide +kernel) rfl (by decide)))))))

private theorem near25 : Good 2 13698808594709 19803634819056000 45 NB :=
  (chkN_sound [] sk_nil 2 13698808594709 19803634819056000 45 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 380603823383 549100783619280 49 NB :=
  (chkN_sound [] sk_nil 2 380603823383 549100783619280 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near27 : Good 3 172296887 243287897040 25 NB :=
  (good_split (chkN_sound [(2, 5341203497, 7785212705280, 33), (2, 13698808594709, 19803634819056000, 45), (2, 380603823383, 549100783619280, 49)] (sk_cons near24 (sk_cons near25 (sk_cons near26 sk_nil))) 3 172296887 243287897040 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 172296887 243287897040 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 2 122847680431 179060504266464 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 122847680431 179060504266464 33 1753 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 122847680431 179060504266464 1753 NB (by decide +kernel) rfl (by decide)))

private theorem near29 : Good 2 7327269713449 10592547955513011 45 NB :=
  (chkN_sound [] sk_nil 2 7327269713449 10592547955513011 45 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 186252934847 268590756399696 49 NB :=
  (chkN_sound [] sk_nil 2 186252934847 268590756399696 49 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 8753887937809 12629361191544039 49 NB :=
  (chkN_sound [] sk_nil 2 8753887937809 12629361191544039 49 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 11131584978409 16020319491090201 55 NB :=
  (chkN_sound [] sk_nil 2 11131584978409 16020319491090201 55 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 233806875659 335738445499620 61 NB :=
  (chkN_sound [] sk_nil 2 233806875659 335738445499620 61 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 13794605663881 19814163925235907 61 NB :=
  (chkN_sound [] sk_nil 2 13794605663881 19814163925235907 61 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 241732532461 346929727016274 63 NB :=
  (chkN_sound [] sk_nil 2 241732532461 346929727016274 63 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 14745684480121 21168308988751041 63 NB :=
  (chkN_sound [] sk_nil 2 14745684480121 21168308988751041 63 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 19976617969441 28610511197325951 73 NB :=
  (chkN_sound [] sk_nil 2 19976617969441 28610511197325951 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near38 : Good 3 3962828401 5595640758327 25 NB :=
  (good_split (chkN_sound [(2, 122847680431, 179060504266464, 33), (2, 7327269713449, 10592547955513011, 45), (2, 186252934847, 268590756399696, 49), (2, 8753887937809, 12629361191544039, 49), (2, 11131584978409, 16020319491090201, 55), (2, 233806875659, 335738445499620, 61), (2, 13794605663881, 19814163925235907, 61), (2, 241732532461, 346929727016274, 63), (2, 14745684480121, 21168308988751041, 63), (2, 19976617969441, 28610511197325951, 73)] (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 sk_nil)))))))))) 3 3962828401 5595640758327 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3962828401 5595640758327 73 NB (by decide +kernel) rfl (by decide)))

private theorem near39 : Good 2 769659823709 1105250604538410 39 NB :=
  (chkN_sound [] sk_nil 2 769659823709 1105250604538410 39 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 690334589 988643977830 43 NB :=
  (chkN_sound [] sk_nil 2 690334589 988643977830 43 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 1160452444109 1661934626005050 43 NB :=
  (chkN_sound [] sk_nil 2 1160452444109 1661934626005050 43 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 17658767 25246857240 45 NB :=
  (chkN_sound [] sk_nil 2 17658767 25246857240 45 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 32651060183 46706685894000 45 NB :=
  (chkN_sound [] sk_nil 2 32651060183 46706685894000 45 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 1403995587869 2008388067234210 45 NB :=
  (chkN_sound [] sk_nil 2 1403995587869 2008388067234210 45 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 907167821 1295049017970 49 NB :=
  (chkN_sound [] sk_nil 2 907167821 1295049017970 49 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 2003933716589 2860790822721810 49 NB :=
  (chkN_sound [] sk_nil 2 2003933716589 2860790822721810 49 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 3240375941789 4614563760898410 55 NB :=
  (chkN_sound [] sk_nil 2 3240375941789 4614563760898410 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 3 410669 573792210 31 NB :=
  (good_split (chkN_sound [(2, 769659823709, 1105250604538410, 39), (2, 690334589, 988643977830, 43), (2, 1160452444109, 1661934626005050, 43), (2, 17658767, 25246857240, 45), (2, 32651060183, 46706685894000, 45), (2, 1403995587869, 2008388067234210, 45), (2, 907167821, 1295049017970, 49), (2, 2003933716589, 2860790822721810, 49), (2, 3240375941789, 4614563760898410, 55)] (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 sk_nil))))))))) 3 410669 573792210 31 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 410669 573792210 57 NB (by decide +kernel) rfl (by decide)))

private theorem near49 : Good 2 10998581920921 15897862899789585 33 NB :=
  (chkN_sound [] sk_nil 2 10998581920921 15897862899789585 33 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 440647837 633045818886 39 NB :=
  (chkN_sound [] sk_nil 2 440647837 633045818886 39 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 603246888853 867272771873820 39 NB :=
  (chkN_sound [] sk_nil 2 603246888853 867272771873820 39 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 20019703081 28703630156331 43 NB :=
  (chkN_sound [] sk_nil 2 20019703081 28703630156331 43 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 33653120879161 48251501975013285 43 NB :=
  (chkN_sound [] sk_nil 2 33653120879161 48251501975013285 43 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 512104243 733000421868 45 NB :=
  (chkN_sound [] sk_nil 2 512104243 733000421868 45 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 22020482449 31535677240821 45 NB :=
  (chkN_sound [] sk_nil 2 22020482449 31535677240821 45 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 946880745307 1356050780455800 45 NB :=
  (chkN_sound [] sk_nil 2 946880745307 1356050780455800 45 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 40715872048201 58310200218699897 45 NB :=
  (chkN_sound [] sk_nil 2 40715872048201 58310200218699897 45 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 559741847 799636823856 49 NB :=
  (chkN_sound [] sk_nil 2 559741847 799636823856 49 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 26307866809 37599589821729 49 NB :=
  (chkN_sound [] sk_nil 2 26307866809 37599589821729 49 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 58114077781081 83058293553023217 49 NB :=
  (chkN_sound [] sk_nil 2 58114077781081 83058293553023217 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 3 11909401 16659100497 31 NB :=
  (good_split (chkN_sound [(2, 10998581920921, 15897862899789585, 33), (2, 440647837, 633045818886, 39), (2, 603246888853, 867272771873820, 39), (2, 20019703081, 28703630156331, 43), (2, 33653120879161, 48251501975013285, 43), (2, 512104243, 733000421868, 45), (2, 22020482449, 31535677240821, 45), (2, 946880745307, 1356050780455800, 45), (2, 40715872048201, 58310200218699897, 45), (2, 559741847, 799636823856, 49), (2, 26307866809, 37599589821729, 49), (2, 58114077781081, 83058293553023217, 49)] (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 sk_nil)))))))))))) 3 11909401 16659100497 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11909401 16659100497 49 NB (by decide +kernel) rfl (by decide)))

private theorem near62 : Good 2 762928137461 1090431273130740 49 NB :=
  (chkN_sound [] sk_nil 2 762928137461 1090431273130740 49 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 21067730369 29954248530840 63 NB :=
  (chkN_sound [] sk_nil 2 21067730369 29954248530840 63 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 78393024703049 111489713031786480 63 NB :=
  (chkN_sound [] sk_nil 2 78393024703049 111489713031786480 63 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 3 345372629 483133040820 31 NB :=
  (chkN_sound [(2, 762928137461, 1090431273130740, 49), (2, 21067730369, 29954248530840, 63), (2, 78393024703049, 111489713031786480, 63)] (sk_cons near62 (sk_cons near63 (sk_cons near64 sk_nil))) 3 345372629 483133040820 31 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 470742893327 672522110888976 49 NB :=
  (chkN_sound [] sk_nil 2 470742893327 672522110888976 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near67 : Good 3 10015806241 14010877310187 31 NB :=
  (good_split (chkN_sound [(2, 470742893327, 672522110888976, 49)] (sk_cons near66 sk_nil) 3 10015806241 14010877310187 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10015806241 14010877310187 49 NB (by decide +kernel) rfl (by decide)))

private theorem near68 : Good 2 18876613 26929981056 45 NB :=
  (chkN_sound [] sk_nil 2 18876613 26929981056 45 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 34902857437 49820464953600 45 NB :=
  (chkN_sound [] sk_nil 2 34902857437 49820464953600 45 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 1500822869791 2142280605049824 45 NB :=
  (chkN_sound [] sk_nil 2 1500822869791 2142280605049824 45 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 20632577 29378161152 49 NB :=
  (chkN_sound [] sk_nil 2 20632577 29378161152 49 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 969731119 1381385619168 49 NB :=
  (chkN_sound [] sk_nil 2 969731119 1381385619168 49 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 1233125719 1752284903712 55 NB :=
  (chkN_sound [] sk_nil 2 1233125719 1752284903712 55 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 3463850144671 4922201344958304 55 NB :=
  (chkN_sound [] sk_nil 2 3463850144671 4922201344958304 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 3 438991 612045024 33 NB :=
  (good_split (chkN_sound [(2, 18876613, 26929981056, 45), (2, 34902857437, 49820464953600, 45), (2, 1500822869791, 2142280605049824, 45), (2, 20632577, 29378161152, 49), (2, 969731119, 1381385619168, 49), (2, 1233125719, 1752284903712, 55), (2, 3463850144671, 4922201344958304, 55)] (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 sk_nil))))))) 3 438991 612045024 33 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 438991 612045024 59 NB (by decide +kernel) rfl (by decide)))

private theorem near76 : Good 3 13608721 18992522151 33 NB :=
  (chkN_sound [] sk_nil 3 13608721 18992522151 33 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 3 421870351 588787313088 33 NB :=
  (chkN_sound [] sk_nil 3 421870351 588787313088 33 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 3 13077980881 18252425832135 33 NB :=
  (chkN_sound [] sk_nil 3 13077980881 18252425832135 33 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 3 523957 726803466 39 NB :=
  (chkN_sound [] sk_nil 3 523957 726803466 39 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 3 40015601521 55397820866835 43 NB :=
  (chkN_sound [] sk_nil 3 40015601521 55397820866835 43 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 3 608923 841561908 45 NB :=
  (chkN_sound [] sk_nil 3 608923 841561908 45 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 3 26183689 36206288451 45 NB :=
  (chkN_sound [] sk_nil 3 26183689 36206288451 45 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 3 1125898627 1556889529800 45 NB :=
  (chkN_sound [] sk_nil 3 1125898627 1556889529800 45 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 3 48413640961 66946268907807 45 NB :=
  (chkN_sound [] sk_nil 3 48413640961 66946268907807 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near85 : Good 4 14161 19126407 19 NB :=
  (good_split (chkN_sound [(3, 325703, 459033768, 25), (3, 7491169, 10576903071, 25), (3, 172296887, 243287897040, 25), (3, 3962828401, 5595640758327, 25), (3, 410669, 573792210, 31), (3, 11909401, 16659100497, 31), (3, 345372629, 483133040820, 31), (3, 10015806241, 14010877310187, 31), (3, 438991, 612045024, 33), (3, 13608721, 18992522151, 33), (3, 421870351, 588787313088, 33), (3, 13077980881, 18252425832135, 33)] (sk_cons near12 (sk_cons near23 (sk_cons near27 (sk_cons near38 (sk_cons near48 (sk_cons near61 (sk_cons near65 (sk_cons near67 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 sk_nil)))))))))))) 4 14161 19126407 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 523957, 726803466, 39), (3, 40015601521, 55397820866835, 43), (3, 608923, 841561908, 45), (3, 26183689, 36206288451, 45), (3, 1125898627, 1556889529800, 45), (3, 48413640961, 66946268907807, 45)] (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 sk_nil)))))) 4 14161 19126407 33 NB (by decide +kernel) rfl (by decide)))

private theorem near86 : Good 2 2917973177 4246005535488 33 NB :=
  (chkN_sound [] sk_nil 2 2917973177 4246005535488 33 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 158229448727 228620860551432 43 NB :=
  (chkN_sound [] sk_nil 2 158229448727 228620860551432 43 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 4047511181 5838257611296 45 NB :=
  (chkN_sound [] sk_nil 2 4047511181 5838257611296 45 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 7483848173669 10800776580897600 45 NB :=
  (chkN_sound [] sk_nil 2 7483848173669 10800776580897600 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near90 : Good 3 94128167 132687672984 25 NB :=
  (good_split (chkN_sound [(2, 2917973177, 4246005535488, 33), (2, 158229448727, 228620860551432, 43), (2, 4047511181, 5838257611296, 45), (2, 7483848173669, 10800776580897600, 45)] (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 sk_nil)))) 3 94128167 132687672984 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 94128167 132687672984 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 2 67113383071 97835044213536 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 67113383071 97835044213536 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 67113383071 97835044213536 1753 3473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 67113383071 97835044213536 3473 NB (by decide +kernel) rfl (by decide))))

private theorem near92 : Good 2 132061818301 189555398163726 63 NB :=
  (chkN_sound [] sk_nil 2 132061818301 189555398163726 63 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 10913502066481 15632205658244049 73 NB :=
  (chkN_sound [] sk_nil 2 10913502066481 15632205658244049 73 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 158041192393 226243539743802 75 NB :=
  (chkN_sound [] sk_nil 2 158041192393 226243539743802 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near95 : Good 3 2164947841 3057345131673 25 NB :=
  (good_split (chkN_sound [(2, 67113383071, 97835044213536, 33), (2, 132061818301, 189555398163726, 63), (2, 10913502066481, 15632205658244049, 73), (2, 158041192393, 226243539743802, 75)] (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 sk_nil)))) 3 2164947841 3057345131673 25 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2164947841 3057345131673 93 NB (by decide +kernel) rfl (by decide)))

private theorem near96 : Good 2 1543607810633 2250382933808640 33 NB :=
  (chkN_sound [] sk_nil 2 1543607810633 2250382933808640 33 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 3 49793800343 70324466681520 25 NB :=
  (chkN_sound [(2, 1543607810633, 2250382933808640, 33)] (sk_cons near96 sk_nil) 3 49793800343 70324466681520 25 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 3 1145257407889 1617468262328001 25 NB :=
  (chkN_sound [] sk_nil 3 1145257407889 1617468262328001 25 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 262171500269 374345097406110 49 NB :=
  (chkN_sound [] sk_nil 2 262171500269 374345097406110 49 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 413136710021 587308812545430 61 NB :=
  (chkN_sound [] sk_nil 2 413136710021 587308812545430 61 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 7239683801 10283294656260 63 NB :=
  (chkN_sound [] sk_nil 2 7239683801 10283294656260 63 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 26938863423521 38274422710599720 63 NB :=
  (chkN_sound [] sk_nil 2 26938863423521 38274422710599720 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near103 : Good 3 118683341 165859591230 31 NB :=
  (good_split (chkN_sound [(2, 262171500269, 374345097406110, 49), (2, 413136710021, 587308812545430, 61), (2, 7239683801, 10283294656260, 63), (2, 26938863423521, 38274422710599720, 63)] (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 sk_nil)))) 3 118683341 165859591230 31 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 118683341 165859591230 67 NB (by decide +kernel) rfl (by decide)))

private theorem near104 : Good 2 6363919427761 9115659719959923 45 NB :=
  (chkN_sound [] sk_nil 2 6363919427761 9115659719959923 45 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 273648535393723 391978183415075400 45 NB :=
  (chkN_sound [] sk_nil 2 273648535393723 391978183415075400 45 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 161765393783 231141926338128 49 NB :=
  (chkN_sound [] sk_nil 2 161765393783 231141926338128 49 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 7602973507801 10868485994690727 49 NB :=
  (chkN_sound [] sk_nil 2 7602973507801 10868485994690727 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near108 : Good 3 3441816889 4815456798711 31 NB :=
  (good_split (chkN_sound [(2, 6363919427761, 9115659719959923, 45), (2, 273648535393723, 391978183415075400, 45), (2, 161765393783, 231141926338128, 49), (2, 7602973507801, 10868485994690727, 49)] (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 sk_nil)))) 3 3441816889 4815456798711 31 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3441816889 4815456798711 51 NB (by decide +kernel) rfl (by decide)))

private theorem near109 : Good 3 126868399 176916897312 33 NB :=
  (chkN_sound [] sk_nil 3 126868399 176916897312 33 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 3 3932920369 5489952469713 33 NB :=
  (chkN_sound [] sk_nil 3 3932920369 5489952469713 33 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 3 121920531439 170194055214144 33 NB :=
  (chkN_sound [] sk_nil 3 121920531439 170194055214144 33 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 3 151423573 210088815558 39 NB :=
  (chkN_sound [] sk_nil 3 151423573 210088815558 39 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 3 207298871437 287821677314460 39 NB :=
  (chkN_sound [] sk_nil 3 207298871437 287821677314460 39 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 3 7670058243169 10649407589288061 39 NB :=
  (chkN_sound [] sk_nil 3 7670058243169 10649407589288061 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 4 4092529 5528653041 19 NB :=
  (good_split (chkN_sound [(3, 94128167, 132687672984, 25), (3, 2164947841, 3057345131673, 25), (3, 49793800343, 70324466681520, 25), (3, 1145257407889, 1617468262328001, 25), (3, 118683341, 165859591230, 31), (3, 3441816889, 4815456798711, 31), (3, 126868399, 176916897312, 33), (3, 3932920369, 5489952469713, 33), (3, 121920531439, 170194055214144, 33), (3, 151423573, 210088815558, 39), (3, 207298871437, 287821677314460, 39), (3, 7670058243169, 10649407589288061, 39)] (sk_cons near90 (sk_cons near95 (sk_cons near97 (sk_cons near98 (sk_cons near103 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 sk_nil)))))))))))) 4 4092529 5528653041 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4092529 5528653041 39 NB (by decide +kernel) rfl (by decide)))

private theorem near116 : Good 2 843294248153 1227096461005056 33 NB :=
  (chkN_sound [] sk_nil 2 843294248153 1227096461005056 33 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 3 27203040263 38346764406408 25 NB :=
  (chkN_sound [(2, 843294248153, 1227096461005056, 33)] (sk_cons near116 sk_nil) 3 27203040263 38346764406408 25 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 3 625669926049 883573363197651 25 NB :=
  (chkN_sound [] sk_nil 3 625669926049 883573363197651 25 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 3 34299485549 47933455508010 31 NB :=
  (chkN_sound [] sk_nil 3 34299485549 47933455508010 31 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 3 994685080921 1391667991582557 31 NB :=
  (chkN_sound [] sk_nil 3 994685080921 1391667991582557 31 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 3 36664967311 51129019208544 33 NB :=
  (chkN_sound [] sk_nil 3 36664967311 51129019208544 33 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 4 1182740881 1597781850267 19 NB :=
  (chkN_sound [(3, 27203040263, 38346764406408, 25), (3, 625669926049, 883573363197651, 25), (3, 34299485549, 47933455508010, 31), (3, 994685080921, 1391667991582557, 31), (3, 36664967311, 51129019208544, 33)] (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 sk_nil))))) 4 1182740881 1597781850267 19 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 4 341812114609 461758955848581 19 NB :=
  (chkN_sound [] sk_nil 4 341812114609 461758955848581 19 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 3 947807 1302340104 31 NB :=
  (chkN_sound [] sk_nil 3 947807 1302340104 31 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 4 1127 1495224 25 NB :=
  (chkN_sound [(3, 947807, 1302340104, 31)] (sk_cons near124 sk_nil) 4 1127 1495224 25 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 3 21799561 30008086563 31 NB :=
  (chkN_sound [] sk_nil 3 21799561 30008086563 31 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 4 25921 34452453 25 NB :=
  (chkN_sound [(3, 21799561, 30008086563, 31)] (sk_cons near126 sk_nil) 4 25921 34452453 25 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 4 596183 792468720 25 NB :=
  (chkN_sound [] sk_nil 4 596183 792468720 25 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 3 9698384893729 13351909696239801 31 NB :=
  (chkN_sound [] sk_nil 3 9698384893729 13351909696239801 31 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 3 425078479 583258971552 33 NB :=
  (chkN_sound [] sk_nil 3 425078479 583258971552 33 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 3 408500418319 561095130633024 33 NB :=
  (chkN_sound [] sk_nil 3 408500418319 561095130633024 33 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 3 12663512967889 17393967276466605 33 NB :=
  (chkN_sound [] sk_nil 3 12663512967889 17393967276466605 33 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 3 507351733 692620028718 39 NB :=
  (chkN_sound [] sk_nil 3 507351733 692620028718 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near134 : Good 4 13712209 18226842861 25 NB :=
  (good_split (chkN_sound [(3, 9698384893729, 13351909696239801, 31), (3, 425078479, 583258971552, 33), (3, 408500418319, 561095130633024, 33), (3, 12663512967889, 17393967276466605, 33), (3, 507351733, 692620028718, 39)] (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 sk_nil))))) 4 13712209 18226842861 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 13712209 18226842861 43 NB (by decide +kernel) rfl (by decide)))

private theorem near135 : Good 4 7253758561 9642001368693 25 NB :=
  (chkN_sound [] sk_nil 4 7253758561 9642001368693 25 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 4 166836446903 221766031542240 25 NB :=
  (chkN_sound [] sk_nil 4 166836446903 221766031542240 25 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 4 1421 1869030 31 NB :=
  (chkN_sound [] sk_nil 4 1421 1869030 31 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 4 41209 54264171 31 NB :=
  (chkN_sound [] sk_nil 4 41209 54264171 31 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 4 1195061 1573723260 31 NB :=
  (chkN_sound [] sk_nil 4 1195061 1573723260 31 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 4 34656769 45638036841 31 NB :=
  (chkN_sound [] sk_nil 4 34656769 45638036841 31 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 4 29146342729 38381590852311 31 NB :=
  (chkN_sound [] sk_nil 4 29146342729 38381590852311 31 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 4 845243939141 1113066134779320 31 NB :=
  (chkN_sound [] sk_nil 4 845243939141 1113066134779320 31 NB (by decide +kernel) rfl (by decide))

private def Seed (p b : ℕ) : Prop :=
  let u := 49 * p ^ b
  let s := 62301 * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p b u s : ℕ} (hu : 49 * p ^ b = u)
    (hs : 62301 * sigmaPE p b = s) (hinv : 1291 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds17 {b : ℕ} (hb : 1 ≤ b) (h : 729 * (49 * 17 ^ b) * 19 ^ 4 < NB) : Seed 17 b := by
  have hb' : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (49 * 17 ^ 10) * 19 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 833) (s := 1121418) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 14161) (s := 19126407) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near85 (by decide +kernel)
  · exact seed_of_checks (u := 240737) (s := 325211220) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 4092529) (s := 5528653041) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near115 (by decide +kernel)
  · exact seed_of_checks (u := 69572993) (s := 93987163998) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1182740881) (s := 1597781850267) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near122 (by decide +kernel)
  · exact seed_of_checks (u := 20106594977) (s := 27162291516840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 341812114609) (s := 461758955848581) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near123 (by decide +kernel)
  · exact seed_of_checks (u := 5810805948353) (s := 7849902249488178) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds19 {b : ℕ} (hb : 1 ≤ b) (h : 729 * (49 * 19 ^ b) * 21 ^ 4 < NB) : Seed 19 b := by
  have hb' : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (49 * 19 ^ 9) * 21 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 931) (s := 1246020) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 17689) (s := 23736681) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 336091) (s := 451059240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 6385729) (s := 8570187861) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 121328851) (s := 162833631660) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 2305248169) (s := 3093839063841) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 43799715211) (s := 58782942275280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 832194589009) (s := 1116875903292621) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds23 {b : ℕ} (hb : 1 ≤ b) (h : 729 * (49 * 23 ^ b) * 25 ^ 4 < NB) : Seed 23 b := by
  have hb' : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (49 * 23 ^ 8) * 25 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 1127) (s := 1495224) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near125 (by decide +kernel)
  · exact seed_of_checks (u := 25921) (s := 34452453) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near127 (by decide +kernel)
  · exact seed_of_checks (u := 596183) (s := 792468720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near128 (by decide +kernel)
  · exact seed_of_checks (u := 13712209) (s := 18226842861) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near134 (by decide +kernel)
  · exact seed_of_checks (u := 315380807) (s := 419217448104) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 7253758561) (s := 9642001368693) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near135 (by decide +kernel)
  · exact seed_of_checks (u := 166836446903) (s := 221766031542240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near136 (by decide +kernel)

private lemma seeds29 {b : ℕ} (hb : 1 ≤ b) (h : 729 * (49 * 29 ^ b) * 31 ^ 4 < NB) : Seed 29 b := by
  have hb' : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (49 * 29 ^ 8) * 31 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 1421) (s := 1869030) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near137 (by decide +kernel)
  · exact seed_of_checks (u := 41209) (s := 54264171) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near138 (by decide +kernel)
  · exact seed_of_checks (u := 1195061) (s := 1573723260) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near139 (by decide +kernel)
  · exact seed_of_checks (u := 34656769) (s := 45638036841) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near140 (by decide +kernel)
  · exact seed_of_checks (u := 1005046301) (s := 1323503130690) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 29146342729) (s := 38381590852311) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near141 (by decide +kernel)
  · exact seed_of_checks (u := 845243939141) (s := 1113066134779320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near142 (by decide +kernel)

private lemma nd250 (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 729 * 49 := by
  rw [show 729 * 49 = 3 ^ 6 * 7 ^ 2 by decide]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (35721 * p ^ (k+1)))
    (seeds : ∀ {b}, 1 ≤ b → 729 * (49 * p ^ b) * (p+2) ^ 4 < NB → Seed p b)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * ((49 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * ((49 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * ((49 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 49 * p ^ b := by
    have h := pow_ge_self (q := p) hp.pos hb
    omega
  have hbase : 35721 ∣ 729 * (49 * p ^ b) := ⟨p ^ b, by ring⟩
  have hcov : Cov (729 * (49 * p ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact hcov_p j
  have hsig : ∑ d ∈ (729 * (49 * p ^ b)).divisors, d = 62301 * sigmaPE p b := by
    rw [show 729 * (49 * p ^ b) = 35721 * p ^ b by ring, sig_mul_pow hp (nd250 p hp hp17), sig35721]
  have small : 729 * (49 * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 729 * (49 * p ^ b) * (p+2) ^ 4 =
      729 * (49 * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov (dvd_trans (by decide : 5103 ∣ 35721) hbase)
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound31 {q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h31 : 31 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (729 * (49 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h37 : 37 ≤ q1 := prime_gap hp1 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q2 := prime_gap hp2 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q3 := by omega
  have h47 : 47 ≤ q4 := prime_gap hp4 (a := 45) (by omega) (by decide)
  have s0 : ∑ d ∈ (729 * 49).divisors, d = 62301 := sig35721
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
  have hprod := Nat.mul_le_mul_left 62301 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (62301 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 83462400 ≤ (2 * (729 * (49 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 83462400 := by
    calc (62301 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 83462400 =
          62301 * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ 62301 * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (62301 * 95041567) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (71442 * 83462400) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (729 * (49 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 83462400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 729 * (49 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FortyNine

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro first17 large xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  have he3 : e3 = 6 := (he3_eq rfl).symm
  subst e3
  change 1 ≤ a at ha
  by_cases hlarge : 3 ≤ a
  · exact large [(3,6),(7,a)] ys
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp7, rfl, hlarge, by simp⟩ .nil), hys, hlen⟩ hpair
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  by_cases low : a = 1 ∧ p = 17
  · rcases low with ⟨rfl, rfl⟩
    exact first17 [(3,6),(7,1),(17,b)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)]
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
         (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
           (.cons ⟨hp, rfl, hb, by simp⟩ .nil)), rest, rfl⟩ hpair hn hW hdef
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have ha' : a = 1 ∨ a = 2 := by omega
  rcases ha' with rfl | rfl
  · have hpne : p ≠ 17 := fun h => low ⟨rfl, h⟩
    have hn_eq : n = 729 * (7 * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
      dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring
    rw [hn_eq] at hn hW hdef
    by_cases hp29 : 29 ≤ p
    · exact FivePrimes.Seven.bound29 hp hq1 hq2 hq3 hq4 hp29 h01 h12 h23 h34 hW
    have hcases : p = 19 ∨ p = 23 := by
      interval_cases p <;> first | contradiction | decide | norm_num at hp
    rcases hcases with rfl | rfl
    · exact FivePrimes.Seven.core hp hp17 FivePrimes.Seven.cov19 FivePrimes.Seven.seeds19 hb
        hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
    · exact FivePrimes.Seven.core hp hp17 FivePrimes.Seven.cov23 FivePrimes.Seven.seeds23 hb
        hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · have hn_eq : n = 729 * (49 * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
      dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring
    rw [hn_eq] at hn hW hdef
    by_cases hp31 : 31 ≤ p
    · exact FivePrimes.FortyNine.bound31 hp hq1 hq2 hq3 hq4 hp31 h01 h12 h23 h34 hW
    have hcases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
      interval_cases p <;> first | decide | norm_num at hp
    rcases hcases with rfl | rfl | rfl | rfl
    · exact FivePrimes.FortyNine.core hp hp17 FivePrimes.FortyNine.cov17 FivePrimes.FortyNine.seeds17 hb
        hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
    · exact FivePrimes.FortyNine.core hp hp17 FivePrimes.FortyNine.cov19 FivePrimes.FortyNine.seeds19 hb
        hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
    · exact FivePrimes.FortyNine.core hp hp17 FivePrimes.FortyNine.cov23 FivePrimes.FortyNine.seeds23 hb
        hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
    · exact FivePrimes.FortyNine.core hp hp17 FivePrimes.FortyNine.cov29 FivePrimes.FortyNine.seeds29 hb
        hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
