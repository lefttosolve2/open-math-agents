import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-
The first free prime is ≤23, by the geometric upper bound for 29,31,37,41,43.
For 17, 19 and 23, prove interval coverage with margin
46 by lifting from the first power. Check its four later lifts, and separately
exclude the ten exceptional excesses of 64827 below 46. The size constraint
leaves 23 first prime powers. All checks are reduced by the kernel.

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


private lemma sig64827 : ∑ d ∈ Nat.divisors 64827, d = 112040 := by
  rw [show (64827 : ℕ) = 3 ^ 3 * 7 ^ 4 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 64827 % d = 0 ∧ d < 64827) {N : ℕ}
    (hN : 64827 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (64827 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 64827 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sub64827 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 64827) : R ⊆ Nat.divisors 64827 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [367353, 157437, 122451, 64827, 52479, 40817, 22491, 21609, 17493, 9261, 7497, 7203, 5831, 3213, 3087, 2499, 2401, 1323, 1071, 1029, 833, 459, 441, 357, 343, 189, 153, 147, 119, 63, 51, 49, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (1102059 % d) 0 && Nat.blt d 1102059) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 914615 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 914615 → ∃ T ⊆ (1102059 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (1102059 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (1102059 : ℕ).properDivisors, d = 914661 := by
  have h := propsum (N := 64827 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig64827,
    show sigmaPE 17 1 = 18 by rfl, show 64827 * 17 ^ 1 = 1102059 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 112040 * 18 = 914661 + 1102059))

private lemma cov_base17 : Cov 1102059 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 64827, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub64827 (by decide), by decide⟩
  · exact ⟨{1}, sub64827 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub64827 (by decide), by decide⟩
  · exact ⟨{3}, sub64827 (by decide), by decide⟩
  · exact ⟨{21}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 3, 189}, sub64827 (by decide), by decide⟩
  · exact ⟨{7}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub64827 (by decide), by decide⟩
  · exact ⟨{9}, sub64827 (by decide), by decide⟩
  · exact ⟨{27}, sub64827 (by decide), by decide⟩
  · exact ⟨{147}, sub64827 (by decide), by decide⟩
  · exact ⟨{63}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub64827 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub64827 (by decide), by decide⟩
  · exact ⟨{49}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub64827 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (64827 * 17 ^ (k + 1))
  | 0 => by
    rw [show 64827 * 17 ^ (0 + 1) = 1102059 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 1102059) (N := 64827 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig64827]
      omega

private def baseL19 : List ℕ := [410571, 175959, 136857, 64827, 58653, 45619, 25137, 21609, 19551, 9261, 8379, 7203, 6517, 3591, 3087, 2793, 2401, 1323, 1197, 1029, 931, 513, 441, 399, 343, 189, 171, 147, 133, 63, 57, 49, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (1231713 % d) 0 && Nat.blt d 1231713) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 1009041 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 1009041 → ∃ T ⊆ (1231713 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (1231713 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (1231713 : ℕ).properDivisors, d = 1009087 := by
  have h := propsum (N := 64827 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig64827,
    show sigmaPE 19 1 = 20 by rfl, show 64827 * 19 ^ 1 = 1231713 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 112040 * 20 = 1009087 + 1231713))

private lemma cov_base19 : Cov 1231713 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 64827, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub64827 (by decide), by decide⟩
  · exact ⟨{1}, sub64827 (by decide), by decide⟩
  · exact ⟨{21}, sub64827 (by decide), by decide⟩
  · exact ⟨{3}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub64827 (by decide), by decide⟩
  · exact ⟨{3, 21}, sub64827 (by decide), by decide⟩
  · exact ⟨{63}, sub64827 (by decide), by decide⟩
  · exact ⟨{7}, sub64827 (by decide), by decide⟩
  · exact ⟨{27}, sub64827 (by decide), by decide⟩
  · exact ⟨{9}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub64827 (by decide), by decide⟩
  · exact ⟨{49}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub64827 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub64827 (by decide), by decide⟩
  · exact ⟨{147}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 147}, sub64827 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub64827 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub64827 (by decide), by decide⟩
  · exact ⟨{7, 49}, sub64827 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (64827 * 19 ^ (k + 1))
  | 0 => by
    rw [show 64827 * 19 ^ (0 + 1) = 1231713 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 1231713) (N := 64827 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig64827]
      omega

private def baseL23 : List ℕ := [497007, 213003, 165669, 71001, 64827, 55223, 30429, 23667, 21609, 10143, 9261, 7889, 7203, 4347, 3381, 3087, 2401, 1449, 1323, 1127, 1029, 621, 483, 441, 343, 207, 189, 161, 147, 69, 63, 49, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (1491021 % d) 0 && Nat.blt d 1491021) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 1197893 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 1197893 → ∃ T ⊆ (1491021 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (1491021 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (1491021 : ℕ).properDivisors, d = 1197939 := by
  have h := propsum (N := 64827 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig64827,
    show sigmaPE 23 1 = 24 by rfl, show 64827 * 23 ^ 1 = 1491021 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 112040 * 24 = 1197939 + 1491021))

private lemma cov_base23 : Cov 1491021 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 64827, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub64827 (by decide), by decide⟩
  · exact ⟨{1}, sub64827 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub64827 (by decide), by decide⟩
  · exact ⟨{3}, sub64827 (by decide), by decide⟩
  · exact ⟨{27}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub64827 (by decide), by decide⟩
  · exact ⟨{3, 49}, sub64827 (by decide), by decide⟩
  · exact ⟨{7}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub64827 (by decide), by decide⟩
  · exact ⟨{9}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub64827 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub64827 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub64827 (by decide), by decide⟩
  · exact ⟨{9, 27}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub64827 (by decide), by decide⟩
  · exact ⟨{21, 63}, sub64827 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub64827 (by decide), by decide⟩
  · exact ⟨{63}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 9, 147}, sub64827 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub64827 (by decide), by decide⟩
  · exact ⟨{21}, sub64827 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub64827 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (64827 * 23 ^ (k + 1))
  | 0 => by
    rw [show 64827 * 23 ^ (0 + 1) = 1491021 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 1491021) (N := 64827 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig64827]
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
    (hcov0 : Cov (27 * u0)) (h64827 : 64827 ∣ 27 * u0)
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
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h64827 hdvd1) (by omega) _ hsm (by omega) hDs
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
private theorem near0 : Good 2 652214843 35131262400 31 NB :=
  (chkN_sound [] sk_nil 2 652214843 35131262400 31 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 548512682963 29546601710400 31 NB :=
  (chkN_sound [] sk_nil 2 548512682963 29546601710400 31 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 24041213 1290700800 33 NB :=
  (chkN_sound [] sk_nil 2 24041213 1290700800 33 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 1453454961203 77692968302400 39 NB :=
  (chkN_sound [] sk_nil 2 1453454961203 77692968302400 39 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 1303654163 69496171200 43 NB :=
  (chkN_sound [] sk_nil 2 1303654163 69496171200 43 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 2191442648003 116824757832000 43 NB :=
  (chkN_sound [] sk_nil 2 2191442648003 116824757832000 43 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 3683815091293043 196382419609636800 43 NB :=
  (chkN_sound [] sk_nil 2 3683815091293043 196382419609636800 43 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 33347489 1774713600 45 NB :=
  (chkN_sound [] sk_nil 2 33347489 1774713600 45 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 61659507161 3283220160000 45 NB :=
  (chkN_sound [] sk_nil 2 61659507161 3283220160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 2651358807923 141178507214400 45 NB :=
  (chkN_sound [] sk_nil 2 2651358807923 141178507214400 45 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 301691630891 15908694048000 75 NB :=
  (chkN_sound [] sk_nil 2 301691630891 15908694048000 75 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 382363084397 20141385984000 81 NB :=
  (chkN_sound [] sk_nil 2 382363084397 20141385984000 81 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 30206683667363 1591169533070400 81 NB :=
  (chkN_sound [] sk_nil 2 30206683667363 1591169533070400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 3 775523 40334400 21 NB :=
  (good_split (chkN_sound [(2, 652214843, 35131262400, 31), (2, 548512682963, 29546601710400, 31), (2, 24041213, 1290700800, 33), (2, 1453454961203, 77692968302400, 39), (2, 1303654163, 69496171200, 43), (2, 2191442648003, 116824757832000, 43), (2, 3683815091293043, 196382419609636800, 43), (2, 33347489, 1774713600, 45), (2, 61659507161, 3283220160000, 45), (2, 2651358807923, 141178507214400, 45)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 775523 40334400 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 301691630891, 15908694048000, 75), (2, 382363084397, 20141385984000, 81), (2, 30206683667363, 1591169533070400, 81)] (sk_cons near10 (sk_cons near11 (sk_cons near12 sk_nil))) 3 775523 40334400 45 NB (by decide +kernel) rfl (by decide)))

private theorem near14 : Good 2 8678877893 467233689600 33 NB :=
  (chkN_sound [] sk_nil 2 8678877893 467233689600 33 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 8340401655173 449478809395200 33 NB :=
  (chkN_sound [] sk_nil 2 8340401655173 449478809395200 33 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 957140529660203 51106619611612800 45 NB :=
  (chkN_sound [] sk_nil 2 957140529660203 51106619611612800 45 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 618440040827 32954576169600 49 NB :=
  (chkN_sound [] sk_nil 2 618440040827 32954576169600 49 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 1366134050186843 72797359609180800 49 NB :=
  (chkN_sound [] sk_nil 2 1366134050186843 72797359609180800 49 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 2209049068259243 117424893450268800 55 NB :=
  (chkN_sound [] sk_nil 2 2209049068259243 117424893450268800 55 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 974553998243 51702327964800 61 NB :=
  (chkN_sound [] sk_nil 2 974553998243 51702327964800 61 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 3392422467883883 179976679708636800 61 NB :=
  (chkN_sound [] sk_nil 2 3392422467883883 179976679708636800 61 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 17077791983 905265273600 63 NB :=
  (chkN_sound [] sk_nil 2 17077791983 905265273600 63 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 63546463968743 3369397348339200 63 NB :=
  (chkN_sound [] sk_nil 2 63546463968743 3369397348339200 63 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 3876334302093323 205533252849744000 63 NB :=
  (chkN_sound [] sk_nil 2 3876334302093323 205533252849744000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 3 279963803 14601052800 21 NB :=
  (good_split (chkN_sound [(2, 8678877893, 467233689600, 33), (2, 8340401655173, 449478809395200, 33), (2, 957140529660203, 51106619611612800, 45), (2, 618440040827, 32954576169600, 49), (2, 1366134050186843, 72797359609180800, 49), (2, 2209049068259243, 117424893450268800, 55), (2, 974553998243, 51702327964800, 61), (2, 3392422467883883, 179976679708636800, 61), (2, 17077791983, 905265273600, 63), (2, 63546463968743, 3369397348339200, 63), (2, 3876334302093323, 205533252849744000, 63)] (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 sk_nil))))))))))) 3 279963803 14601052800 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 279963803 14601052800 63 NB (by decide +kernel) rfl (by decide)))

private theorem near26 : Good 2 164898679967 8877504637440 33 NB :=
  (chkN_sound [] sk_nil 2 164898679967 8877504637440 33 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 324478047677 17200165235040 63 NB :=
  (chkN_sound [] sk_nil 2 324478047677 17200165235040 63 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 1207382815406117 64019015004818880 63 NB :=
  (chkN_sound [] sk_nil 2 1207382815406117 64019015004818880 63 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 26814653087537 1418458787850960 73 NB :=
  (chkN_sound [] sk_nil 2 26814653087537 1418458787850960 73 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 388309794761 20529229474080 75 NB :=
  (chkN_sound [] sk_nil 2 388309794761 20529229474080 75 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 420225668303 22193761593600 81 NB :=
  (chkN_sound [] sk_nil 2 420225668303 22193761593600 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 3 5319312257 277422019920 21 NB :=
  (good_split (chkN_sound [(2, 164898679967, 8877504637440, 33), (2, 324478047677, 17200165235040, 63), (2, 1207382815406117, 64019015004818880, 63), (2, 26814653087537, 1418458787850960, 73), (2, 388309794761, 20529229474080, 75), (2, 420225668303, 22193761593600, 81)] (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 sk_nil)))))) 3 5319312257 277422019920 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5319312257 277422019920 81 NB (by decide +kernel) rfl (by decide)))

private theorem near33 : Good 2 59528423468087 3204780464816640 33 NB :=
  (chkN_sound [] sk_nil 2 59528423468087 3204780464816640 33 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 3 1920271724777 100149389525520 21 NB :=
  (chkN_sound [(2, 59528423468087, 3204780464816640, 33)] (sk_cons near33 sk_nil) 3 1920271724777 100149389525520 21 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 25231794644273 1331660740159440 49 NB :=
  (chkN_sound [] sk_nil 2 25231794644273 1331660740159440 49 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 2592638288887157 136153902987218880 63 NB :=
  (chkN_sound [] sk_nil 2 2592638288887157 136153902987218880 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near37 : Good 3 11422270097 590013619920 25 NB :=
  (good_split (chkN_sound [(2, 25231794644273, 1331660740159440, 49), (2, 2592638288887157, 136153902987218880, 63)] (sk_cons near35 (sk_cons near36 sk_nil)) 3 11422270097 590013619920 25 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11422270097 590013619920 67 NB (by decide +kernel) rfl (by decide)))

private theorem near38 : Good 3 34327097 1756563120 31 NB :=
  (chkN_sound [] sk_nil 3 34327097 1756563120 31 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 3 1265327 64535040 33 NB :=
  (chkN_sound [] sk_nil 3 1265327 64535040 33 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 3 36225237747377 1849507970930640 33 NB :=
  (chkN_sound [] sk_nil 3 36225237747377 1849507970930640 33 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 3 1510229 76635360 39 NB :=
  (chkN_sound [] sk_nil 3 1510229 76635360 39 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 3 2067503501 104990443200 39 NB :=
  (chkN_sound [] sk_nil 3 2067503501 104990443200 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near43 : Good 4 40817 2016720 19 NB :=
  (good_split (chkN_sound [(3, 775523, 40334400, 21), (3, 279963803, 14601052800, 21), (3, 5319312257, 277422019920, 21), (3, 1920271724777, 100149389525520, 21), (3, 11422270097, 590013619920, 25), (3, 34327097, 1756563120, 31), (3, 1265327, 64535040, 33), (3, 36225237747377, 1849507970930640, 33), (3, 1510229, 76635360, 39), (3, 2067503501, 104990443200, 39)] (sk_cons near13 (sk_cons near25 (sk_cons near32 (sk_cons near34 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 sk_nil)))))))))) 4 40817 2016720 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 40817 2016720 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 2 382332839 20637768000 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 382332839 20637768000 31 1751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382332839 20637768000 1751 2739 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382332839 20637768000 2739 3153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382332839 20637768000 3153 3561 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382332839 20637768000 3561 3975 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382332839 20637768000 3975 4387 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 382332839 20637768000 4387 4945 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 382332839 20637768000 4945 NB (by decide +kernel) rfl (by decide)))))))))

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 2 408700621 22013619200 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 408700621 22013619200 33 649 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 408700621 22013619200 649 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near46 : Good 2 12669719251 683110120800 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 12669719251 683110120800 33 921 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 12669719251 683110120800 921 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 2 392761296781 21177101670400 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 392761296781 21177101670400 33 1057 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 392761296781 21177101670400 1057 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 2 12175600200211 656490839708000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 12175600200211 656490839708000 33 1051 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 12175600200211 656490839708000 1051 NB (by decide +kernel) rfl (by decide)))

private theorem near49 : Good 2 22162120771 1185295808800 43 NB :=
  (chkN_sound [] sk_nil 2 22162120771 1185295808800 43 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 908646951611 48597816086400 43 NB :=
  (chkN_sound [] sk_nil 2 908646951611 48597816086400 43 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 37254525016051 1992511147468000 43 NB :=
  (chkN_sound [] sk_nil 2 37254525016051 1992511147468000 43 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 566907313 30268726400 45 NB :=
  (chkN_sound [] sk_nil 2 566907313 30268726400 45 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 24377014459 1302243160800 45 NB :=
  (chkN_sound [] sk_nil 2 24377014459 1302243160800 45 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 1048211621737 55997143840000 45 NB :=
  (chkN_sound [] sk_nil 2 1048211621737 55997143840000 45 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 45073099734691 2407877873045600 45 NB :=
  (chkN_sound [] sk_nil 2 45073099734691 2407877873045600 45 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 104027241441571 5532449706757600 55 NB :=
  (chkN_sound [] sk_nil 2 104027241441571 5532449706757600 55 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 777849569 41275536000 61 NB :=
  (chkN_sound [] sk_nil 2 777849569 41275536000 61 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 45893124571 2435944549600 61 NB :=
  (chkN_sound [] sk_nil 2 45893124571 2435944549600 61 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 2707694349689 143721416352000 61 NB :=
  (chkN_sound [] sk_nil 2 2707694349689 143721416352000 61 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 159753966631651 8479564252693600 61 NB :=
  (chkN_sound [] sk_nil 2 159753966631651 8479564252693600 61 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 804217351 42651387200 63 NB :=
  (chkN_sound [] sk_nil 2 804217351 42651387200 63 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 49057258411 2602422544800 63 NB :=
  (chkN_sound [] sk_nil 2 49057258411 2602422544800 63 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 2992492763071 158748463158400 63 NB :=
  (chkN_sound [] sk_nil 2 2992492763071 158748463158400 63 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 182542058547331 9683656940588000 63 NB :=
  (chkN_sound [] sk_nil 2 182542058547331 9683656940588000 63 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 265670182791811 14072509448789600 69 NB :=
  (chkN_sound [] sk_nil 2 265670182791811 14072509448789600 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 3 13183891 687925600 21 NB :=
  (good_split (chkN_sound [(2, 382332839, 20637768000, 31), (2, 408700621, 22013619200, 33), (2, 12669719251, 683110120800, 33), (2, 392761296781, 21177101670400, 33), (2, 12175600200211, 656490839708000, 33), (2, 22162120771, 1185295808800, 43), (2, 908646951611, 48597816086400, 43), (2, 37254525016051, 1992511147468000, 43), (2, 566907313, 30268726400, 45), (2, 24377014459, 1302243160800, 45), (2, 1048211621737, 55997143840000, 45), (2, 45073099734691, 2407877873045600, 45)] (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 sk_nil)))))))))))) 3 13183891 687925600 21 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 104027241441571, 5532449706757600, 55), (2, 777849569, 41275536000, 61), (2, 45893124571, 2435944549600, 61), (2, 2707694349689, 143721416352000, 61), (2, 159753966631651, 8479564252693600, 61), (2, 804217351, 42651387200, 63), (2, 49057258411, 2602422544800, 63), (2, 2992492763071, 158748463158400, 63), (2, 182542058547331, 9683656940588000, 63), (2, 265670182791811, 14072509448789600, 69)] (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 sk_nil)))))))))) 3 13183891 687925600 45 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13183891 687925600 69 NB (by decide +kernel) rfl (by decide))))

private theorem near67 : Good 2 10771238947 576619237920 45 NB :=
  (chkN_sound [] sk_nil 2 10771238947 576619237920 45 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 19916020813003 1066745590152000 45 NB :=
  (chkN_sound [] sk_nil 2 19916020813003 1066745590152000 45 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 856388894959129 45870073481518680 45 NB :=
  (chkN_sound [] sk_nil 2 856388894959129 45870073481518680 45 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 11773214663 629039168640 49 NB :=
  (chkN_sound [] sk_nil 2 11773214663 629039168640 49 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 553341089161 29577945908760 49 NB :=
  (chkN_sound [] sk_nil 2 553341089161 29577945908760 49 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 1222330465956649 65338311551619480 49 NB :=
  (chkN_sound [] sk_nil 2 1222330465956649 65338311551619480 49 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 703637446561 37519565412840 55 NB :=
  (chkN_sound [] sk_nil 2 703637446561 37519565412840 55 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 1976517587389849 105393166913732280 55 NB :=
  (chkN_sound [] sk_nil 2 1976517587389849 105393166913732280 55 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 14779141811 786298960800 61 NB :=
  (chkN_sound [] sk_nil 2 14779141811 786298960800 61 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 871969366849 46404743669880 61 NB :=
  (chkN_sound [] sk_nil 2 871969366849 46404743669880 61 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 51446192644091 2737892981505600 61 NB :=
  (chkN_sound [] sk_nil 2 51446192644091 2737892981505600 61 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 3035325366001369 161535699013813080 61 NB :=
  (chkN_sound [] sk_nil 2 3035325366001369 161535699013813080 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 3 250493929 13104982680 21 NB :=
  (good_split (chkN_sound [(2, 10771238947, 576619237920, 45), (2, 19916020813003, 1066745590152000, 45), (2, 856388894959129, 45870073481518680, 45), (2, 11773214663, 629039168640, 49), (2, 553341089161, 29577945908760, 49), (2, 1222330465956649, 65338311551619480, 49), (2, 703637446561, 37519565412840, 55), (2, 1976517587389849, 105393166913732280, 55), (2, 14779141811, 786298960800, 61), (2, 871969366849, 46404743669880, 61), (2, 51446192644091, 2737892981505600, 61), (2, 3035325366001369, 161535699013813080, 61)] (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 sk_nil)))))))))))) 3 250493929 13104982680 21 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 250493929 13104982680 61 NB (by decide +kernel) rfl (by decide)))

private theorem near80 : Good 2 328021549531571 17592409423276800 43 NB :=
  (chkN_sound [] sk_nil 2 328021549531571 17592409423276800 43 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 204653539993 10957278956800 45 NB :=
  (chkN_sound [] sk_nil 2 204653539993 10957278956800 45 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 8800102219699 471412024209600 45 NB :=
  (chkN_sound [] sk_nil 2 8800102219699 471412024209600 45 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 378404395447057 20270966070080000 45 NB :=
  (chkN_sound [] sk_nil 2 378404395447057 20270966070080000 45 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 223691078597 11953395225600 49 NB :=
  (chkN_sound [] sk_nil 2 223691078597 11953395225600 49 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 10513480694059 562058604670400 49 NB :=
  (chkN_sound [] sk_nil 2 10513480694059 562058604670400 49 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 13369111484659 712970219393600 55 NB :=
  (chkN_sound [] sk_nil 2 13369111484659 712970219393600 55 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 280803694409 14941744032000 61 NB :=
  (chkN_sound [] sk_nil 2 280803694409 14941744032000 61 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 16567417970131 881811926955200 61 NB :=
  (chkN_sound [] sk_nil 2 16567417970131 881811926955200 61 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 977477660237729 52027152719424000 61 NB :=
  (chkN_sound [] sk_nil 2 977477660237729 52027152719424000 61 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 375991387429 19922325376000 81 NB :=
  (chkN_sound [] sk_nil 2 375991387429 19922325376000 81 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 2346562248944389 124355154996992000 81 NB :=
  (chkN_sound [] sk_nil 2 2346562248944389 124355154996992000 81 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 395028926033 20918441644800 85 NB :=
  (chkN_sound [] sk_nil 2 395028926033 20918441644800 85 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 2721354271441337 144128062932672000 85 NB :=
  (chkN_sound [] sk_nil 2 2721354271441337 144128062932672000 85 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 423585233939 22412616048000 91 NB :=
  (chkN_sound [] sk_nil 2 423585233939 22412616048000 91 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 37699085820571 1994971857339200 91 NB :=
  (chkN_sound [] sk_nil 2 37699085820571 1994971857339200 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 3 4759384651 249029067200 21 NB :=
  (good_split (chkN_sound [(2, 328021549531571, 17592409423276800, 43), (2, 204653539993, 10957278956800, 45), (2, 8800102219699, 471412024209600, 45), (2, 378404395447057, 20270966070080000, 45), (2, 223691078597, 11953395225600, 49), (2, 10513480694059, 562058604670400, 49), (2, 13369111484659, 712970219393600, 55), (2, 280803694409, 14941744032000, 61), (2, 16567417970131, 881811926955200, 61), (2, 977477660237729, 52027152719424000, 61)] (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 sk_nil)))))))))) 3 4759384651 249029067200 21 61 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 375991387429, 19922325376000, 81), (2, 2346562248944389, 124355154996992000, 81), (2, 395028926033, 20918441644800, 85), (2, 2721354271441337, 144128062932672000, 85), (2, 423585233939, 22412616048000, 91), (2, 37699085820571, 1994971857339200, 91)] (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 sk_nil)))))) 3 4759384651 249029067200 61 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4759384651 249029067200 95 NB (by decide +kernel) rfl (by decide))))

private theorem near97 : Good 2 3888417259867 208189813615520 45 NB :=
  (chkN_sound [] sk_nil 2 3888417259867 208189813615520 45 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 167201942174281 8956893572140440 45 NB :=
  (chkN_sound [] sk_nil 2 167201942174281 8956893572140440 45 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 4250130493343 227116160307840 49 NB :=
  (chkN_sound [] sk_nil 2 4250130493343 227116160307840 49 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 199756133187121 10679191121141560 49 NB :=
  (chkN_sound [] sk_nil 2 199756133187121 10679191121141560 49 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 254013118208521 13546532645028040 55 NB :=
  (chkN_sound [] sk_nil 2 254013118208521 13546532645028040 55 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 5335270193771 283895200384800 61 NB :=
  (chkN_sound [] sk_nil 2 5335270193771 283895200384800 61 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 314780941432489 16754548409376280 61 NB :=
  (chkN_sound [] sk_nil 2 314780941432489 16754548409376280 61 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 5516126810509 293358373730960 63 NB :=
  (chkN_sound [] sk_nil 2 5516126810509 293358373730960 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 3 90428308369 4731586673080 21 NB :=
  (good_split (chkN_sound [(2, 3888417259867, 208189813615520, 45), (2, 167201942174281, 8956893572140440, 45), (2, 4250130493343, 227116160307840, 49), (2, 199756133187121, 10679191121141560, 49), (2, 254013118208521, 13546532645028040, 55), (2, 5335270193771, 283895200384800, 61), (2, 314780941432489, 16754548409376280, 61), (2, 5516126810509, 293358373730960, 63)] (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 sk_nil)))))))) 3 90428308369 4731586673080 21 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 90428308369 4731586673080 71 NB (by decide +kernel) rfl (by decide)))

private theorem near106 : Good 3 32644619321209 1708103476907480 21 NB :=
  (chkN_sound [] sk_nil 3 32644619321209 1708103476907480 21 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 11287813633607 604720448339520 31 NB :=
  (chkN_sound [] sk_nil 2 11287813633607 604720448339520 31 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 9493051265863487 508569921818857920 31 NB :=
  (chkN_sound [] sk_nil 2 9493051265863487 508569921818857920 31 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 494742857 26416343040 33 NB :=
  (chkN_sound [] sk_nil 2 494742857 26416343040 33 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 15337028567 819732144960 33 NB :=
  (chkN_sound [] sk_nil 2 15337028567 819732144960 33 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 475447885577 25412522004480 33 NB :=
  (chkN_sound [] sk_nil 2 475447885577 25412522004480 33 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 14738884452887 787789007649600 33 NB :=
  (chkN_sound [] sk_nil 2 14738884452887 787789007649600 33 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 686256221 36322471680 45 NB :=
  (chkN_sound [] sk_nil 2 686256221 36322471680 45 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 29509017503 1562691792960 45 NB :=
  (chkN_sound [] sk_nil 2 29509017503 1562691792960 45 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 1268887752629 67196572608000 45 NB :=
  (chkN_sound [] sk_nil 2 1268887752629 67196572608000 45 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 54562173363047 2889453447654720 45 NB :=
  (chkN_sound [] sk_nil 2 54562173363047 2889453447654720 45 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 750094009 39624514560 49 NB :=
  (chkN_sound [] sk_nil 2 750094009 39624514560 49 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 35254418423 1863177695040 49 NB :=
  (chkN_sound [] sk_nil 2 35254418423 1863177695040 49 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 77877010296407 4115799152857920 49 NB :=
  (chkN_sound [] sk_nil 2 77877010296407 4115799152857920 49 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 44830086623 2363437191360 55 NB :=
  (chkN_sound [] sk_nil 2 44830086623 2363437191360 55 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 125927713324007 6638939648109120 55 NB :=
  (chkN_sound [] sk_nil 2 125927713324007 6638939648109120 55 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 941607373 49530643200 61 NB :=
  (chkN_sound [] sk_nil 2 941607373 49530643200 61 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 55554835007 2923133459520 61 NB :=
  (chkN_sound [] sk_nil 2 55554835007 2923133459520 61 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 193386380659367 10175477103232320 61 NB :=
  (chkN_sound [] sk_nil 2 193386380659367 10175477103232320 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 3 15959447 825510720 25 NB :=
  (good_split (chkN_sound [(2, 11287813633607, 604720448339520, 31), (2, 9493051265863487, 508569921818857920, 31), (2, 494742857, 26416343040, 33), (2, 15337028567, 819732144960, 33), (2, 475447885577, 25412522004480, 33), (2, 14738884452887, 787789007649600, 33)] (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 sk_nil)))))) 3 15959447 825510720 25 35 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 686256221, 36322471680, 45), (2, 29509017503, 1562691792960, 45), (2, 1268887752629, 67196572608000, 45), (2, 54562173363047, 2889453447654720, 45), (2, 750094009, 39624514560, 49), (2, 35254418423, 1863177695040, 49), (2, 77877010296407, 4115799152857920, 49), (2, 44830086623, 2363437191360, 55), (2, 125927713324007, 6638939648109120, 55), (2, 941607373, 49530643200, 61), (2, 55554835007, 2923133459520, 61), (2, 193386380659367, 10175477103232320, 61)] (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 sk_nil)))))))))))) 3 15959447 825510720 35 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15959447 825510720 61 NB (by decide +kernel) rfl (by decide))))

private theorem near126 : Good 2 259619713572961 13933766997156440 31 NB :=
  (chkN_sound [] sk_nil 2 259619713572961 13933766997156440 31 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 11379085711 608676570880 33 NB :=
  (chkN_sound [] sk_nil 2 11379085711 608676570880 33 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 352751657041 18887994840120 33 NB :=
  (chkN_sound [] sk_nil 2 352751657041 18887994840120 33 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 10935301368271 585546861186560 33 NB :=
  (chkN_sound [] sk_nil 2 10935301368271 585546861186560 33 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 338994342416401 18151971717926200 33 NB :=
  (chkN_sound [] sk_nil 2 338994342416401 18151971717926200 33 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 13581489397 722803427920 39 NB :=
  (chkN_sound [] sk_nil 2 13581489397 722803427920 39 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 18593058984493 990240696250400 39 NB :=
  (chkN_sound [] sk_nil 2 18593058984493 990240696250400 39 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 687943182426241 36638924782407640 39 NB :=
  (chkN_sound [] sk_nil 2 687943182426241 36638924782407640 39 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 617040099361 32773429113320 43 NB :=
  (chkN_sound [] sk_nil 2 617040099361 32773429113320 43 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 1037244407025841 55092933227490200 43 NB :=
  (chkN_sound [] sk_nil 2 1037244407025841 55092933227490200 43 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 1277761205161 67353866796440 61 NB :=
  (chkN_sound [] sk_nil 2 1277761205161 67353866796440 61 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 4447886755165441 234459951586978040 61 NB :=
  (chkN_sound [] sk_nil 2 4447886755165441 234459951586978040 61 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 22391104141 1179310856080 63 NB :=
  (chkN_sound [] sk_nil 2 22391104141 1179310856080 63 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 1365857352601 71956983363720 63 NB :=
  (chkN_sound [] sk_nil 2 1365857352601 71956983363720 63 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 83317298508661 4389395006329760 63 NB :=
  (chkN_sound [] sk_nil 2 83317298508661 4389395006329760 63 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 5082355209028321 267753114407258200 63 NB :=
  (chkN_sound [] sk_nil 2 5082355209028321 267753114407258200 63 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 7396817194572001 389104886259032440 69 NB :=
  (chkN_sound [] sk_nil 2 7396817194572001 389104886259032440 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 3 367067281 19021142840 25 NB :=
  (good_split (chkN_sound [(2, 259619713572961, 13933766997156440, 31), (2, 11379085711, 608676570880, 33), (2, 352751657041, 18887994840120, 33), (2, 10935301368271, 585546861186560, 33), (2, 338994342416401, 18151971717926200, 33), (2, 13581489397, 722803427920, 39), (2, 18593058984493, 990240696250400, 39), (2, 687943182426241, 36638924782407640, 39), (2, 617040099361, 32773429113320, 43), (2, 1037244407025841, 55092933227490200, 43)] (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 sk_nil)))))))))) 3 367067281 19021142840 25 43 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1277761205161, 67353866796440, 61), (2, 4447886755165441, 234459951586978040, 61), (2, 22391104141, 1179310856080, 63), (2, 1365857352601, 71956983363720, 63), (2, 83317298508661, 4389395006329760, 63), (2, 5082355209028321, 267753114407258200, 63), (2, 7396817194572001, 389104886259032440, 69)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 sk_nil))))))) 3 367067281 19021142840 43 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 367067281 19021142840 69 NB (by decide +kernel) rfl (by decide))))

private theorem near144 : Good 2 261718971353 14000661811200 33 NB :=
  (chkN_sound [] sk_nil 2 261718971353 14000661811200 33 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 251511931470233 13468636662374400 33 NB :=
  (chkN_sound [] sk_nil 2 251511931470233 13468636662374400 33 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 7796869875577223 417528174054288000 33 NB :=
  (chkN_sound [] sk_nil 2 7796869875577223 417528174054288000 33 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 312374256131 16625785900800 39 NB :=
  (chkN_sound [] sk_nil 2 312374256131 16625785900800 39 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 427640356643339 22777326684096000 39 NB :=
  (chkN_sound [] sk_nil 2 427640356643339 22777326684096000 39 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 14191922285303 753848134396800 43 NB :=
  (chkN_sound [] sk_nil 2 14191922285303 753848134396800 43 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 363029540909 19250909990400 45 NB :=
  (chkN_sound [] sk_nil 2 363029540909 19250909990400 45 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 15610270259087 828226650268800 45 NB :=
  (chkN_sound [] sk_nil 2 15610270259087 828226650268800 45 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 671241621140741 35614183482240000 45 NB :=
  (chkN_sound [] sk_nil 2 671241621140741 35614183482240000 45 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 396799730761 21000992716800 49 NB :=
  (chkN_sound [] sk_nil 2 396799730761 21000992716800 49 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 18649587345767 987484178371200 49 NB :=
  (chkN_sound [] sk_nil 2 18649587345767 987484178371200 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 3 8442547463 437520681600 25 NB :=
  (good_split (chkN_sound [(2, 261718971353, 14000661811200, 33), (2, 251511931470233, 13468636662374400, 33), (2, 7796869875577223, 417528174054288000, 33), (2, 312374256131, 16625785900800, 39), (2, 427640356643339, 22777326684096000, 39), (2, 14191922285303, 753848134396800, 43), (2, 363029540909, 19250909990400, 45), (2, 15610270259087, 828226650268800, 45), (2, 671241621140741, 35614183482240000, 45), (2, 396799730761, 21000992716800, 49), (2, 18649587345767, 987484178371200, 49)] (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 sk_nil))))))))))) 3 8442547463 437520681600 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8442547463 437520681600 49 NB (by decide +kernel) rfl (by decide)))

private theorem near156 : Good 2 186605626574689 9992569002568440 33 NB :=
  (chkN_sound [] sk_nil 2 186605626574689 9992569002568440 33 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 5784774423815359 309779702089694720 33 NB :=
  (chkN_sound [] sk_nil 2 5784774423815359 309779702089694720 33 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 7184607891013 382394382777040 39 NB :=
  (chkN_sound [] sk_nil 2 7184607891013 382394382777040 39 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 265830491967481 14158655172823560 39 NB :=
  (chkN_sound [] sk_nil 2 265830491967481 14158655172823560 39 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 9835728202796797 523880304404544800 39 NB :=
  (chkN_sound [] sk_nil 2 9835728202796797 523880304404544800 39 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 7961322257609 422646423069360 43 NB :=
  (chkN_sound [] sk_nil 2 7961322257609 422646423069360 43 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 326414212561969 17338566355916840 43 NB :=
  (chkN_sound [] sk_nil 2 326414212561969 17338566355916840 43 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 13382982715040729 710891283602663520 43 NB :=
  (chkN_sound [] sk_nil 2 13382982715040729 710891283602663520 43 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 8349679440907 442772443215520 45 NB :=
  (chkN_sound [] sk_nil 2 8349679440907 442772443215520 45 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 359036215959001 19049278068340440 45 NB :=
  (chkN_sound [] sk_nil 2 359036215959001 19049278068340440 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 3 194178591649 10063010073080 25 NB :=
  (good_split (chkN_sound [(2, 186605626574689, 9992569002568440, 33), (2, 5784774423815359, 309779702089694720, 33), (2, 7184607891013, 382394382777040, 39), (2, 265830491967481, 14158655172823560, 39), (2, 9835728202796797, 523880304404544800, 39), (2, 7961322257609, 422646423069360, 43), (2, 326414212561969, 17338566355916840, 43), (2, 13382982715040729, 710891283602663520, 43), (2, 8349679440907, 442772443215520, 45), (2, 359036215959001, 19049278068340440, 45)] (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 sk_nil)))))))))) 3 194178591649 10063010073080 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 194178591649 10063010073080 45 NB (by decide +kernel) rfl (by decide)))

private theorem near167 : Good 2 37713331361741 1987645105736400 39 NB :=
  (chkN_sound [] sk_nil 2 37713331361741 1987645105736400 39 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 33826394861 1777943713200 43 NB :=
  (chkN_sound [] sk_nil 2 33826394861 1777943713200 43 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 56862169761341 2988766721202000 43 NB :=
  (chkN_sound [] sk_nil 2 56862169761341 2988766721202000 43 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 865279583 45403089600 45 NB :=
  (chkN_sound [] sk_nil 2 865279583 45403089600 45 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 37207022069 1953364741200 45 NB :=
  (chkN_sound [] sk_nil 2 37207022069 1953364741200 45 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 1599901948967 83995715760000 45 NB :=
  (chkN_sound [] sk_nil 2 1599901948967 83995715760000 45 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 68795783805581 3611816809568400 45 NB :=
  (chkN_sound [] sk_nil 2 68795783805581 3611816809568400 45 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 945770707 49530643200 49 NB :=
  (chkN_sound [] sk_nil 2 945770707 49530643200 49 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 44451223229 2328972118800 49 NB :=
  (chkN_sound [] sk_nil 2 44451223229 2328972118800 49 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 98192752112861 5144748941072400 49 NB :=
  (chkN_sound [] sk_nil 2 98192752112861 5144748941072400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 3 20122781 1031888400 31 NB :=
  (good_split (chkN_sound [(2, 37713331361741, 1987645105736400, 39), (2, 33826394861, 1777943713200, 43), (2, 56862169761341, 2988766721202000, 43), (2, 865279583, 45403089600, 45), (2, 37207022069, 1953364741200, 45), (2, 1599901948967, 83995715760000, 45), (2, 68795783805581, 3611816809568400, 45), (2, 945770707, 49530643200, 49), (2, 44451223229, 2328972118800, 49), (2, 98192752112861, 5144748941072400, 49)] (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 sk_nil)))))))))) 3 20122781 1031888400 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20122781 1031888400 49 NB (by decide +kernel) rfl (by decide)))

private theorem near178 : Good 2 29559097553797 1559673863352800 39 NB :=
  (chkN_sound [] sk_nil 2 29559097553797 1559673863352800 39 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 1093686609490489 57707962903213480 39 NB :=
  (chkN_sound [] sk_nil 2 1093686609490489 57707962903213480 39 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 23925986609 1258284714960 43 NB :=
  (chkN_sound [] sk_nil 2 23925986609 1258284714960 43 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 980965450969 51619632473240 43 NB :=
  (chkN_sound [] sk_nil 2 980965450969 51619632473240 43 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 1649002923078889 86773860472231400 43 NB :=
  (chkN_sound [] sk_nil 2 1649002923078889 86773860472231400 43 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 25093107907 1318203034720 45 NB :=
  (chkN_sound [] sk_nil 2 25093107907 1318203034720 45 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 1079003640001 56712689652840 45 NB :=
  (chkN_sound [] sk_nil 2 1079003640001 56712689652840 45 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 46397156520043 2438675614232000 45 NB :=
  (chkN_sound [] sk_nil 2 46397156520043 2438675614232000 45 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 1995077730361849 104863081371135880 45 NB :=
  (chkN_sound [] sk_nil 2 1995077730361849 104863081371135880 45 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 27427350503 1438039674240 49 NB :=
  (chkN_sound [] sk_nil 2 27427350503 1438039674240 49 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 1289085473641 67617823849160 49 NB :=
  (chkN_sound [] sk_nil 2 1289085473641 67617823849160 49 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 2847589811272969 149369210922468680 49 NB :=
  (chkN_sound [] sk_nil 2 2847589811272969 149369210922468680 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 3 583560649 29959159880 31 NB :=
  (good_split (chkN_sound [(2, 29559097553797, 1559673863352800, 39), (2, 1093686609490489, 57707962903213480, 39), (2, 23925986609, 1258284714960, 43), (2, 980965450969, 51619632473240, 43), (2, 1649002923078889, 86773860472231400, 43), (2, 25093107907, 1318203034720, 45), (2, 1079003640001, 56712689652840, 45), (2, 46397156520043, 2438675614232000, 45), (2, 1995077730361849, 104863081371135880, 45), (2, 27427350503, 1438039674240, 49), (2, 1289085473641, 67617823849160, 49), (2, 2847589811272969, 149369210922468680, 49)] (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 sk_nil)))))))))))) 3 583560649 29959159880 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 583560649 29959159880 49 NB (by decide +kernel) rfl (by decide)))

private theorem near191 : Good 3 16923258821 868850032800 31 NB :=
  (chkN_sound [] sk_nil 3 16923258821 868850032800 31 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 3 490774505809 25196685347480 31 NB :=
  (chkN_sound [] sk_nil 3 490774505809 25196685347480 31 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 1710240014413 89595430144000 45 NB :=
  (chkN_sound [] sk_nil 2 1710240014413 89595430144000 45 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 73540320619759 3852604596872960 45 NB :=
  (chkN_sound [] sk_nil 2 73540320619759 3852604596872960 45 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 1010996273 52832686080 49 NB :=
  (chkN_sound [] sk_nil 2 1010996273 52832686080 49 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 47516824831 2484236926720 49 NB :=
  (chkN_sound [] sk_nil 2 47516824831 2484236926720 49 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 3 21510559 1100680960 33 NB :=
  (chkN_sound [(2, 1710240014413, 89595430144000, 45), (2, 73540320619759, 3852604596872960, 45), (2, 1010996273, 52832686080, 49), (2, 47516824831, 2484236926720, 49)] (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 sk_nil)))) 3 21510559 1100680960 33 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 3 666827329 34155506040 33 NB :=
  (chkN_sound [] sk_nil 3 666827329 34155506040 33 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 3 25673893 1307058640 39 NB :=
  (chkN_sound [] sk_nil 3 25673893 1307058640 39 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 3 35147559517 1790670336800 39 NB :=
  (chkN_sound [] sk_nil 3 35147559517 1790670336800 39 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 3 28449449 1444643760 43 NB :=
  (chkN_sound [] sk_nil 3 28449449 1444643760 43 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 3 1166427409 59264790440 43 NB :=
  (chkN_sound [] sk_nil 3 1166427409 59264790440 43 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 3 1960764474529 99625557373400 43 NB :=
  (chkN_sound [] sk_nil 3 1960764474529 99625557373400 43 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 3 55169032723 2799857192000 45 NB :=
  (chkN_sound [] sk_nil 3 55169032723 2799857192000 45 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 3 2372268407089 120393893652280 45 NB :=
  (chkN_sound [] sk_nil 3 2372268407089 120393893652280 45 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 3 102007541504827 5176937461444320 45 NB :=
  (chkN_sound [] sk_nil 3 102007541504827 5176937461444320 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 4 693889 34396280 19 NB :=
  (good_split (chkN_sound [(3, 13183891, 687925600, 21), (3, 250493929, 13104982680, 21), (3, 4759384651, 249029067200, 21), (3, 90428308369, 4731586673080, 21), (3, 32644619321209, 1708103476907480, 21), (3, 15959447, 825510720, 25), (3, 367067281, 19021142840, 25), (3, 8442547463, 437520681600, 25), (3, 194178591649, 10063010073080, 25), (3, 20122781, 1031888400, 31), (3, 583560649, 29959159880, 31), (3, 16923258821, 868850032800, 31), (3, 490774505809, 25196685347480, 31)] (sk_cons near66 (sk_cons near79 (sk_cons near96 (sk_cons near105 (sk_cons near106 (sk_cons near125 (sk_cons near143 (sk_cons near155 (sk_cons near166 (sk_cons near177 (sk_cons near190 (sk_cons near191 (sk_cons near192 sk_nil))))))))))))) 4 693889 34396280 19 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 21510559, 1100680960, 33), (3, 666827329, 34155506040, 33), (3, 25673893, 1307058640, 39), (3, 35147559517, 1790670336800, 39), (3, 28449449, 1444643760, 43), (3, 1166427409, 59264790440, 43), (3, 1960764474529, 99625557373400, 43), (3, 55169032723, 2799857192000, 45), (3, 2372268407089, 120393893652280, 45), (3, 102007541504827, 5176937461444320, 45)] (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil)))))))))) 4 693889 34396280 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 693889 34396280 45 NB (by decide +kernel) rfl (by decide))))

private theorem near208 : Good 2 6947910557 374303232000 33 NB :=
  (chkN_sound [] sk_nil 2 6947910557 374303232000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 2 6676942045277 360079709184000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 6676942045277 360079709184000 33 1309 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6676942045277 360079709184000 1309 NB (by decide +kernel) rfl (by decide)))

private theorem near210 : Good 2 17819597569529 952133846400000 45 NB :=
  (chkN_sound [] sk_nil 2 17819597569529 952133846400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 766242695489747 40941767092176000 45 NB :=
  (chkN_sound [] sk_nil 2 766242695489747 40941767092176000 45 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 495094658723 26400074832000 49 NB :=
  (chkN_sound [] sk_nil 2 495094658723 26400074832000 49 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 1093664101119107 58318326758736000 49 NB :=
  (chkN_sound [] sk_nil 2 1093664101119107 58318326758736000 49 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 1768463104506707 94069666023696000 55 NB :=
  (chkN_sound [] sk_nil 2 1768463104506707 94069666023696000 55 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 780183117707 41418992016000 61 NB :=
  (chkN_sound [] sk_nil 2 780183117707 41418992016000 61 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 2715817432738067 144180213026256000 61 NB :=
  (chkN_sound [] sk_nil 2 2715817432738067 144180213026256000 61 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 13671694967 725212512000 63 NB :=
  (chkN_sound [] sk_nil 2 13671694967 725212512000 63 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 50872376972207 2699240969664000 63 NB :=
  (chkN_sound [] sk_nil 2 50872376972207 2699240969664000 63 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 3103214995304627 164653710846480000 63 NB :=
  (chkN_sound [] sk_nil 2 3103214995304627 164653710846480000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 3 224126147 11696976000 21 NB :=
  (good_split (chkN_sound [(2, 6947910557, 374303232000, 33), (2, 6676942045277, 360079709184000, 33), (2, 17819597569529, 952133846400000, 45), (2, 766242695489747, 40941767092176000, 45), (2, 495094658723, 26400074832000, 49), (2, 1093664101119107, 58318326758736000, 49), (2, 1768463104506707, 94069666023696000, 55), (2, 780183117707, 41418992016000, 61), (2, 2715817432738067, 144180213026256000, 61), (2, 13671694967, 725212512000, 63), (2, 50872376972207, 2699240969664000, 63), (2, 3103214995304627, 164653710846480000, 63)] (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 sk_nil)))))))))))) 3 224126147 11696976000 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 224126147 11696976000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near221 : Good 3 80909539067 4234305312000 21 NB :=
  (chkN_sound [] sk_nil 3 80909539067 4234305312000 21 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 3 365679503 18715161600 33 NB :=
  (chkN_sound [] sk_nil 3 365679503 18715161600 33 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 3 351418002383 18003985459200 33 NB :=
  (chkN_sound [] sk_nil 3 351418002383 18003985459200 33 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 3 10893958073873 558124134084000 33 NB :=
  (chkN_sound [] sk_nil 3 10893958073873 558124134084000 33 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 3 436456181 22224254400 39 NB :=
  (chkN_sound [] sk_nil 3 436456181 22224254400 39 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 3 19829265953 1007694482400 43 NB :=
  (chkN_sound [] sk_nil 3 19829265953 1007694482400 43 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 3 33332996066993 1693958988564000 43 NB :=
  (chkN_sound [] sk_nil 3 33332996066993 1693958988564000 43 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 3 937873556291 47606692320000 45 NB :=
  (chkN_sound [] sk_nil 3 937873556291 47606692320000 45 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 3 40328562920513 2047088354608800 45 NB :=
  (chkN_sound [] sk_nil 3 40328562920513 2047088354608800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near230 : Good 4 11796113 584848800 19 NB :=
  (good_split (chkN_sound [(3, 224126147, 11696976000, 21), (3, 80909539067, 4234305312000, 21), (3, 365679503, 18715161600, 33), (3, 351418002383, 18003985459200, 33), (3, 10893958073873, 558124134084000, 33), (3, 436456181, 22224254400, 39), (3, 19829265953, 1007694482400, 43), (3, 33332996066993, 1693958988564000, 43), (3, 937873556291, 47606692320000, 45), (3, 40328562920513, 2047088354608800, 45)] (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 sk_nil)))))))))) 4 11796113 584848800 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 11796113 584848800 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near231 : Good 2 110494190471 5965524984000 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 31 1751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 1751 3471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 3471 5155 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 5155 5831 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 5831 6523 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 6523 7199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 7199 7879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 7879 8567 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 8567 9261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 110494190471 5965524984000 9261 9933 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 110494190471 5965524984000 9933 NB (by decide +kernel) rfl (by decide))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near232 : Good 2 118114479469 6363226649600 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 118114479469 6363226649600 33 757 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 118114479469 6363226649600 757 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near233 : Good 2 3661548863539 197458876970400 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 3661548863539 197458876970400 33 1149 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3661548863539 197458876970400 1149 NB (by decide +kernel) rfl (by decide)))

private theorem near234 : Good 2 6404852902819 342619984914400 43 NB :=
  (chkN_sound [] sk_nil 2 6404852902819 342619984914400 43 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 163836213457 8749436643200 45 NB :=
  (chkN_sound [] sk_nil 2 163836213457 8749436643200 45 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 7044957178651 376424626490400 45 NB :=
  (chkN_sound [] sk_nil 2 7044957178651 376424626490400 45 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 302933158681993 16186457789920000 45 NB :=
  (chkN_sound [] sk_nil 2 302933158681993 16186457789920000 45 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 179076791453 9544839974400 49 NB :=
  (chkN_sound [] sk_nil 2 179076791453 9544839974400 49 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 8416609198291 448806329629600 49 NB :=
  (chkN_sound [] sk_nil 2 8416609198291 448806329629600 49 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 10702695897691 569309934306400 55 NB :=
  (chkN_sound [] sk_nil 2 10702695897691 569309934306400 55 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 20304260035171 1074391049618400 75 NB :=
  (chkN_sound [] sk_nil 2 20304260035171 1074391049618400 75 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 1482210982567483 78430745472976000 75 NB :=
  (chkN_sound [] sk_nil 2 1482210982567483 78430745472976000 75 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 301001415421 15908066624000 81 NB :=
  (chkN_sound [] sk_nil 2 301001415421 15908066624000 81 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 1878549833642461 99298151867008000 81 NB :=
  (chkN_sound [] sk_nil 2 1878549833642461 99298151867008000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near245 : Good 3 3810144499 198850832800 21 NB :=
  (good_split (chkN_sound [(2, 110494190471, 5965524984000, 31), (2, 118114479469, 6363226649600, 33), (2, 3661548863539, 197458876970400, 33), (2, 6404852902819, 342619984914400, 43), (2, 163836213457, 8749436643200, 45), (2, 7044957178651, 376424626490400, 45), (2, 302933158681993, 16186457789920000, 45), (2, 179076791453, 9544839974400, 49), (2, 8416609198291, 448806329629600, 49), (2, 10702695897691, 569309934306400, 55)] (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 sk_nil)))))))))) 3 3810144499 198850832800 21 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 20304260035171, 1074391049618400, 75), (2, 1482210982567483, 78430745472976000, 75), (2, 301001415421, 15908066624000, 81), (2, 1878549833642461, 99298151867008000, 81)] (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 sk_nil)))) 3 3810144499 198850832800 55 NB (by decide +kernel) rfl (by decide)))

private theorem near246 : Good 2 159915574767529 8549760579443880 49 NB :=
  (chkN_sound [] sk_nil 2 159915574767529 8549760579443880 49 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 203351222056129 10845354248536920 55 NB :=
  (chkN_sound [] sk_nil 2 203351222056129 10845354248536920 55 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 4271171983379 227286501890400 61 NB :=
  (chkN_sound [] sk_nil 2 4271171983379 227286501890400 61 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 251999147019361 13413691719898440 61 NB :=
  (chkN_sound [] sk_nil 2 251999147019361 13413691719898440 61 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 4415957474341 234862718620080 63 NB :=
  (chkN_sound [] sk_nil 2 4415957474341 234862718620080 63 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 269373405934801 14330413944189720 63 NB :=
  (chkN_sound [] sk_nil 2 269373405934801 14330413944189720 63 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 364931829969721 19368598069426920 73 NB :=
  (chkN_sound [] sk_nil 2 364931829969721 19368598069426920 73 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 5284670420113 280320018998160 75 NB :=
  (chkN_sound [] sk_nil 2 5284670420113 280320018998160 75 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 5719026892999 303048669187200 81 NB :=
  (chkN_sound [] sk_nil 2 5719026892999 303048669187200 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near255 : Good 3 72392745481 3788108364840 21 NB :=
  (good_split (chkN_sound [(2, 159915574767529, 8549760579443880, 49), (2, 203351222056129, 10845354248536920, 55), (2, 4271171983379, 227286501890400, 61), (2, 251999147019361, 13413691719898440, 61), (2, 4415957474341, 234862718620080, 63), (2, 269373405934801, 14330413944189720, 63), (2, 364931829969721, 19368598069426920, 73), (2, 5284670420113, 280320018998160, 75), (2, 5719026892999, 303048669187200, 81)] (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 sk_nil))))))))) 3 72392745481 3788108364840 21 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 72392745481 3788108364840 87 NB (by decide +kernel) rfl (by decide)))

private theorem near256 : Good 2 4787983793367859 254895349218017600 61 NB :=
  (chkN_sound [] sk_nil 2 4787983793367859 254895349218017600 61 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 83903192012479 4463008091363200 63 NB :=
  (chkN_sound [] sk_nil 2 83903192012479 4463008091363200 63 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 97657813653869 5182848106099200 73 NB :=
  (chkN_sound [] sk_nil 2 97657813653869 5182848106099200 73 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 6933704769424699 368054199534516800 73 NB :=
  (chkN_sound [] sk_nil 2 6933704769424699 368054199534516800 73 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 100408737982147 5326816109046400 75 NB :=
  (chkN_sound [] sk_nil 2 100408737982147 5326816109046400 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near261 : Good 3 1375462164139 71984001473600 21 NB :=
  (good_split (chkN_sound [(2, 4787983793367859, 254895349218017600, 61), (2, 83903192012479, 4463008091363200, 63), (2, 97657813653869, 5182848106099200, 73), (2, 6933704769424699, 368054199534516800, 73), (2, 100408737982147, 5326816109046400, 75)] (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 sk_nil))))) 3 1375462164139 71984001473600 21 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1375462164139 71984001473600 79 NB (by decide +kernel) rfl (by decide)))

private theorem near262 : Good 3 26133781118641 1367705970540040 21 NB :=
  (chkN_sound [] sk_nil 3 26133781118641 1367705970540040 21 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 142980685673 7635871979520 33 NB :=
  (chkN_sound [] sk_nil 2 142980685673 7635871979520 33 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 137404438931753 7345708844298240 33 NB :=
  (chkN_sound [] sk_nil 2 137404438931753 7345708844298240 33 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 12955895034047 683171921167680 55 NB :=
  (chkN_sound [] sk_nil 2 12955895034047 683171921167680 55 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 16055347317023 844956958733760 61 NB :=
  (chkN_sound [] sk_nil 2 16055347317023 844956958733760 61 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 947265491704357 49852699186291200 61 NB :=
  (chkN_sound [] sk_nil 2 947265491704357 49852699186291200 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near268 : Good 3 4612280183 238620999360 25 NB :=
  (good_split (chkN_sound [(2, 142980685673, 7635871979520, 33), (2, 137404438931753, 7345708844298240, 33)] (sk_cons near263 (sk_cons near264 sk_nil)) 3 4612280183 238620999360 25 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 12955895034047, 683171921167680, 55), (2, 16055347317023, 844956958733760, 61), (2, 947265491704357, 49852699186291200, 61)] (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil))) 3 4612280183 238620999360 33 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4612280183 238620999360 61 NB (by decide +kernel) rfl (by decide))))

private theorem near269 : Good 2 101945228884849 5459737948231560 33 NB :=
  (chkN_sound [] sk_nil 2 101945228884849 5459737948231560 33 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 3925050435733 208932570022960 39 NB :=
  (chkN_sound [] sk_nil 2 3925050435733 208932570022960 39 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 178324588715329 9473442582883160 43 NB :=
  (chkN_sound [] sk_nil 2 178324588715329 9473442582883160 43 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 4561545100987 241921923184480 45 NB :=
  (chkN_sound [] sk_nil 2 4561545100987 241921923184480 45 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 8434296891724963 447555557891288000 45 NB :=
  (chkN_sound [] sk_nil 2 8434296891724963 447555557891288000 45 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 4985874877823 263914825292160 49 NB :=
  (chkN_sound [] sk_nil 2 4985874877823 263914825292160 49 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 234336119257681 12409495014258440 49 NB :=
  (chkN_sound [] sk_nil 2 234336119257681 12409495014258440 49 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 6258864208331 329893531615200 61 NB :=
  (chkN_sound [] sk_nil 2 6258864208331 329893531615200 61 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 369272988291529 19469216590823720 61 NB :=
  (chkN_sound [] sk_nil 2 369272988291529 19469216590823720 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 3 106082444209 5498225526920 25 NB :=
  (good_split (chkN_sound [(2, 101945228884849, 5459737948231560, 33), (2, 3925050435733, 208932570022960, 39), (2, 178324588715329, 9473442582883160, 43), (2, 4561545100987, 241921923184480, 45), (2, 8434296891724963, 447555557891288000, 45), (2, 4985874877823, 263914825292160, 49), (2, 234336119257681, 12409495014258440, 49), (2, 6258864208331, 329893531615200, 61), (2, 369272988291529, 19469216590823720, 61)] (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 sk_nil))))))))) 3 106082444209 5498225526920 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 106082444209 5498225526920 61 NB (by decide +kernel) rfl (by decide)))

private theorem near279 : Good 2 143953876791613 7588147779648000 61 NB :=
  (chkN_sound [] sk_nil 2 143953876791613 7588147779648000 61 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 148833669225227 7841086038969600 63 NB :=
  (chkN_sound [] sk_nil 2 148833669225227 7841086038969600 63 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 3 2439896216807 126469129660800 25 NB :=
  (chkN_sound [(2, 143953876791613, 7588147779648000, 61), (2, 148833669225227, 7841086038969600, 63)] (sk_cons near279 (sk_cons near280 sk_nil)) 3 2439896216807 126469129660800 25 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 3 56117612986561 2908799924740040 25 NB :=
  (chkN_sound [] sk_nil 3 56117612986561 2908799924740040 25 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 3 5815483709 298276249200 31 NB :=
  (chkN_sound [] sk_nil 3 5815483709 298276249200 31 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 3 168649027561 8659953768440 31 NB :=
  (chkN_sound [] sk_nil 3 168649027561 8659953768440 31 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 3 6216551551 318161332480 33 NB :=
  (chkN_sound [] sk_nil 3 6216551551 318161332480 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near286 : Good 4 200533921 9942541640 19 NB :=
  (good_split (chkN_sound [(3, 3810144499, 198850832800, 21), (3, 72392745481, 3788108364840, 21), (3, 1375462164139, 71984001473600, 21), (3, 26133781118641, 1367705970540040, 21), (3, 4612280183, 238620999360, 25), (3, 106082444209, 5498225526920, 25), (3, 2439896216807, 126469129660800, 25), (3, 56117612986561, 2908799924740040, 25), (3, 5815483709, 298276249200, 31), (3, 168649027561, 8659953768440, 31)] (sk_cons near245 (sk_cons near255 (sk_cons near261 (sk_cons near262 (sk_cons near268 (sk_cons near278 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 sk_nil)))))))))) 4 200533921 9942541640 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 6216551551, 318161332480, 33)] (sk_cons near285 sk_nil) 4 200533921 9942541640 31 NB (by decide +kernel) rfl (by decide)))

private theorem near287 : Good 2 31932821046119 1724037930408000 31 NB :=
  (chkN_sound [] sk_nil 2 31932821046119 1724037930408000 31 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 34135084566541 1838973792435200 33 NB :=
  (chkN_sound [] sk_nil 2 34135084566541 1838973792435200 33 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 64966773852449 3448075860816000 61 NB :=
  (chkN_sound [] sk_nil 2 64966773852449 3448075860816000 61 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 67169037372871 3563011722843200 63 NB :=
  (chkN_sound [] sk_nil 2 67169037372871 3563011722843200 63 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 4097311279745131 217401183024448800 63 NB :=
  (chkN_sound [] sk_nil 2 4097311279745131 217401183024448800 63 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 78180354974981 4137691032979200 73 NB :=
  (chkN_sound [] sk_nil 2 78180354974981 4137691032979200 73 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 5550805203223651 293833531272536800 73 NB :=
  (chkN_sound [] sk_nil 2 5550805203223651 293833531272536800 73 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 80382618495403 4252626895006400 75 NB :=
  (chkN_sound [] sk_nil 2 80382618495403 4252626895006400 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 3 1101131760211 57467931013600 21 NB :=
  (good_split (chkN_sound [(2, 31932821046119, 1724037930408000, 31), (2, 34135084566541, 1838973792435200, 33), (2, 64966773852449, 3448075860816000, 61), (2, 67169037372871, 3563011722843200, 63), (2, 4097311279745131, 217401183024448800, 63), (2, 78180354974981, 4137691032979200, 73), (2, 5550805203223651, 293833531272536800, 73), (2, 80382618495403, 4252626895006400, 75)] (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 sk_nil)))))))) 3 1101131760211 57467931013600 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1101131760211 57467931013600 75 NB (by decide +kernel) rfl (by decide)))

private theorem near296 : Good 3 20921503444009 1094764085809080 21 NB :=
  (chkN_sound [] sk_nil 3 20921503444009 1094764085809080 21 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 62648601725689 3310152826383360 49 NB :=
  (chkN_sound [] sk_nil 2 62648601725689 3310152826383360 49 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 2944484281107383 155646144357234240 49 NB :=
  (chkN_sound [] sk_nil 2 2944484281107383 155646144357234240 49 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 78643989400333 4137691032979200 61 NB :=
  (chkN_sound [] sk_nil 2 78643989400333 4137691032979200 61 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 4639995374619647 244192732462989120 61 NB :=
  (chkN_sound [] sk_nil 2 4639995374619647 244192732462989120 61 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 81309887346107 4275614067411840 63 NB :=
  (chkN_sound [] sk_nil 2 81309887346107 4275614067411840 63 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 4959903128112527 260881419629338560 63 NB :=
  (chkN_sound [] sk_nil 2 4959903128112527 260881419629338560 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near303 : Good 3 1332948972887 68961517216320 25 NB :=
  (good_split (chkN_sound [(2, 62648601725689, 3310152826383360, 49), (2, 2944484281107383, 155646144357234240, 49), (2, 78643989400333, 4137691032979200, 61), (2, 4639995374619647, 244192732462989120, 61), (2, 81309887346107, 4275614067411840, 63), (2, 4959903128112527, 260881419629338560, 63)] (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 sk_nil)))))) 3 1332948972887 68961517216320 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1332948972887 68961517216320 63 NB (by decide +kernel) rfl (by decide)))

private theorem near304 : Good 3 30657826376401 1588988292526040 25 NB :=
  (chkN_sound [] sk_nil 3 30657826376401 1588988292526040 25 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 3 1796583398239 91948689621760 33 NB :=
  (chkN_sound [] sk_nil 3 1796583398239 91948689621760 33 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 3 2144309217253 109189068925840 39 NB :=
  (chkN_sound [] sk_nil 3 2144309217253 109189068925840 39 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 3 97421183627089 4950862256821640 43 NB :=
  (chkN_sound [] sk_nil 3 97421183627089 4950862256821640 43 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 4 57954303169 2873396550680 19 NB :=
  (chkN_sound [(3, 1101131760211, 57467931013600, 21), (3, 20921503444009, 1094764085809080, 21), (3, 1332948972887, 68961517216320, 25), (3, 30657826376401, 1588988292526040, 25), (3, 1796583398239, 91948689621760, 33), (3, 2144309217253, 109189068925840, 39), (3, 97421183627089, 4950862256821640, 43)] (sk_cons near295 (sk_cons near296 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 sk_nil))))))) 4 57954303169 2873396550680 19 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 4 985223153873 48847741473600 19 NB :=
  (chkN_sound [] sk_nil 4 985223153873 48847741473600 19 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 4 16748793615841 830411605163240 19 NB :=
  (chkN_sound [] sk_nil 4 16748793615841 830411605163240 19 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 624110636856077 33131590997971200 31 NB :=
  (chkN_sound [] sk_nil 2 624110636856077 33131590997971200 31 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 32526347 1720934400 33 NB :=
  (chkN_sound [] sk_nil 2 32526347 1720934400 33 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 1008316757 53402745600 33 NB :=
  (chkN_sound [] sk_nil 2 1008316757 53402745600 33 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 31257819467 1655538892800 33 NB :=
  (chkN_sound [] sk_nil 2 31257819467 1655538892800 33 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 968992403477 51321759456000 33 NB :=
  (chkN_sound [] sk_nil 2 968992403477 51321759456000 33 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 931201699741397 49320212558150400 33 NB :=
  (chkN_sound [] sk_nil 2 931201699741397 49320212558150400 33 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 1966439065157 103590624403200 39 NB :=
  (chkN_sound [] sk_nil 2 1966439065157 103590624403200 39 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 2692055080199933 141815566851590400 39 NB :=
  (chkN_sound [] sk_nil 2 2692055080199933 141815566851590400 39 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 1763767397 92661561600 43 NB :=
  (chkN_sound [] sk_nil 2 1763767397 92661561600 43 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 2964892994357 155766343776000 43 NB :=
  (chkN_sound [] sk_nil 2 2964892994357 155766343776000 43 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 4983985123514117 261843226146182400 43 NB :=
  (chkN_sound [] sk_nil 2 4983985123514117 261843226146182400 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near322 : Good 3 1049237 53779200 25 NB :=
  (good_split (chkN_sound [(2, 624110636856077, 33131590997971200, 31), (2, 32526347, 1720934400, 33), (2, 1008316757, 53402745600, 33), (2, 31257819467, 1655538892800, 33), (2, 968992403477, 51321759456000, 33), (2, 931201699741397, 49320212558150400, 33), (2, 1966439065157, 103590624403200, 39), (2, 2692055080199933, 141815566851590400, 39), (2, 1763767397, 92661561600, 43), (2, 2964892994357, 155766343776000, 43), (2, 4983985123514117, 261843226146182400, 43)] (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 sk_nil))))))))))) 3 1049237 53779200 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1049237 53779200 43 NB (by decide +kernel) rfl (by decide)))

private theorem near323 : Good 2 23191285411 1230488263200 33 NB :=
  (chkN_sound [] sk_nil 2 23191285411 1230488263200 33 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 718929847741 38146375321600 33 NB :=
  (chkN_sound [] sk_nil 2 718929847741 38146375321600 33 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 22286825279971 1182538874132000 33 NB :=
  (chkN_sound [] sk_nil 2 22286825279971 1182538874132000 33 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 45228098498611 2386900637290400 39 NB :=
  (chkN_sound [] sk_nil 2 45228098498611 2386900637290400 39 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 40566650131 2135076815200 43 NB :=
  (chkN_sound [] sk_nil 2 40566650131 2135076815200 43 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 68192538870211 3589116171172000 43 NB :=
  (chkN_sound [] sk_nil 2 68192538870211 3589116171172000 43 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 1037695393 54523145600 45 NB :=
  (chkN_sound [] sk_nil 2 1037695393 54523145600 45 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 44620901899 2345734423200 45 NB :=
  (chkN_sound [] sk_nil 2 44620901899 2345734423200 45 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 1918698781657 100867819360000 45 NB :=
  (chkN_sound [] sk_nil 2 1918698781657 100867819360000 45 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 82504047611251 4337317471642400 45 NB :=
  (chkN_sound [] sk_nil 2 82504047611251 4337317471642400 45 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 3547674047283793 186504652519785600 45 NB :=
  (chkN_sound [] sk_nil 2 3547674047283793 186504652519785600 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 3 24132451 1239162400 25 NB :=
  (good_split (chkN_sound [(2, 23191285411, 1230488263200, 33), (2, 718929847741, 38146375321600, 33), (2, 22286825279971, 1182538874132000, 33), (2, 45228098498611, 2386900637290400, 39), (2, 40566650131, 2135076815200, 43), (2, 68192538870211, 3589116171172000, 43), (2, 1037695393, 54523145600, 45), (2, 44620901899, 2345734423200, 45), (2, 1918698781657, 100867819360000, 45), (2, 82504047611251, 4337317471642400, 45), (2, 3547674047283793, 186504652519785600, 45)] (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 sk_nil))))))))))) 3 24132451 1239162400 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24132451 1239162400 45 NB (by decide +kernel) rfl (by decide)))

private theorem near335 : Good 2 16535386498043 877435613184000 33 NB :=
  (chkN_sound [] sk_nil 2 16535386498043 877435613184000 33 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 512596981439333 27200532511680000 33 NB :=
  (chkN_sound [] sk_nil 2 512596981439333 27200532511680000 33 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 1040246265468053 54903030933696000 39 NB :=
  (chkN_sound [] sk_nil 2 1040246265468053 54903030933696000 39 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 933032953013 49110627648000 43 NB :=
  (chkN_sound [] sk_nil 2 933032953013 49110627648000 43 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 1568428394014853 82556162201280000 43 NB :=
  (chkN_sound [] sk_nil 2 1568428394014853 82556162201280000 43 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 23866994039 1254130944000 45 NB :=
  (chkN_sound [] sk_nil 2 23866994039 1254130944000 45 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 1026280743677 53956133568000 45 NB :=
  (chkN_sound [] sk_nil 2 1026280743677 53956133568000 45 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 44130071978111 2320142246400000 45 NB :=
  (chkN_sound [] sk_nil 2 44130071978111 2320142246400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 1897593095058773 99766145098176000 45 NB :=
  (chkN_sound [] sk_nil 2 1897593095058773 99766145098176000 45 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 26087179531 1368142848000 49 NB :=
  (chkN_sound [] sk_nil 2 26087179531 1368142848000 49 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 1226097437957 64331216832000 49 NB :=
  (chkN_sound [] sk_nil 2 1226097437957 64331216832000 49 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 57626579583979 3023595694080000 49 NB :=
  (chkN_sound [] sk_nil 2 57626579583979 3023595694080000 49 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 2708449240447013 142109026124736000 49 NB :=
  (chkN_sound [] sk_nil 2 2708449240447013 142109026124736000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near348 : Good 3 555046373 28502976000 25 NB :=
  (good_split (chkN_sound [(2, 16535386498043, 877435613184000, 33), (2, 512596981439333, 27200532511680000, 33), (2, 1040246265468053, 54903030933696000, 39), (2, 933032953013, 49110627648000, 43), (2, 1568428394014853, 82556162201280000, 43), (2, 23866994039, 1254130944000, 45), (2, 1026280743677, 53956133568000, 45), (2, 44130071978111, 2320142246400000, 45), (2, 1897593095058773, 99766145098176000, 45), (2, 26087179531, 1368142848000, 49), (2, 1226097437957, 64331216832000, 49), (2, 57626579583979, 3023595694080000, 49), (2, 2708449240447013, 142109026124736000, 49)] (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 sk_nil))))))))))))) 3 555046373 28502976000 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 555046373 28502976000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near349 : Good 2 380313889454989 20181088084019200 33 NB :=
  (chkN_sound [] sk_nil 2 380313889454989 20181088084019200 33 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 523408729739 27533968929600 43 NB :=
  (chkN_sound [] sk_nil 2 523408729739 27533968929600 43 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 21459757919299 1129548296802400 43 NB :=
  (chkN_sound [] sk_nil 2 21459757919299 1129548296802400 43 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 879850074691259 46312135739587200 43 NB :=
  (chkN_sound [] sk_nil 2 879850074691259 46312135739587200 43 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 548940862897 28845110307200 45 NB :=
  (chkN_sound [] sk_nil 2 548940862897 28845110307200 45 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 23604457104571 1240995313898400 45 NB :=
  (chkN_sound [] sk_nil 2 23604457104571 1240995313898400 45 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 1014991655496553 53363454068320000 45 NB :=
  (chkN_sound [] sk_nil 2 1014991655496553 53363454068320000 45 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 600005129213 31467393062400 49 NB :=
  (chkN_sound [] sk_nil 2 600005129213 31467393062400 49 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 28200241073011 1479623044621600 49 NB :=
  (chkN_sound [] sk_nil 2 28200241073011 1479623044621600 49 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 1325411330431517 69542938667904000 49 NB :=
  (chkN_sound [] sk_nil 2 1325411330431517 69542938667904000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near359 : Good 3 12766066579 655570688800 25 NB :=
  (good_split (chkN_sound [(2, 380313889454989, 20181088084019200, 33), (2, 523408729739, 27533968929600, 43), (2, 21459757919299, 1129548296802400, 43), (2, 879850074691259, 46312135739587200, 43), (2, 548940862897, 28845110307200, 45), (2, 23604457104571, 1240995313898400, 45), (2, 1014991655496553, 53363454068320000, 45), (2, 600005129213, 31467393062400, 49), (2, 28200241073011, 1479623044621600, 49), (2, 1325411330431517, 69542938667904000, 49)] (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 sk_nil)))))))))) 3 12766066579 655570688800 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12766066579 655570688800 49 NB (by decide +kernel) rfl (by decide)))

private theorem near360 : Good 2 2446136399 127255032000 45 NB :=
  (chkN_sound [] sk_nil 2 2446136399 127255032000 45 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 105183865157 5472033600000 45 NB :=
  (chkN_sound [] sk_nil 2 105183865157 5472033600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 4522906201751 235297512024000 45 NB :=
  (chkN_sound [] sk_nil 2 4522906201751 235297512024000 45 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 194484966675293 10117793084256000 45 NB :=
  (chkN_sound [] sk_nil 2 194484966675293 10117793084256000 45 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 8362853567037599 435065102690232000 45 NB :=
  (chkN_sound [] sk_nil 2 8362853567037599 435065102690232000 45 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 2922398759 151724568000 49 NB :=
  (chkN_sound [] sk_nil 2 2922398759 151724568000 49 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 137352741673 7131121920000 49 NB :=
  (chkN_sound [] sk_nil 2 137352741673 7131121920000 49 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 6455578858631 335162797464000 49 NB :=
  (chkN_sound [] sk_nil 2 6455578858631 335162797464000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 3 1322951 67224000 31 NB :=
  (good_split (chkN_sound [(2, 2446136399, 127255032000, 45), (2, 105183865157, 5472033600000, 45), (2, 4522906201751, 235297512024000, 45), (2, 194484966675293, 10117793084256000, 45), (2, 8362853567037599, 435065102690232000, 45), (2, 2922398759, 151724568000, 49), (2, 137352741673, 7131121920000, 49), (2, 6455578858631, 335162797464000, 49)] (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 sk_nil)))))))) 3 1322951 67224000 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1322951 67224000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near369 : Good 2 1649719897 85876419200 45 NB :=
  (chkN_sound [] sk_nil 2 1649719897 85876419200 45 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 70937955571 3694637762400 45 NB :=
  (chkN_sound [] sk_nil 2 70937955571 3694637762400 45 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 3050332089553 158871375520000 45 NB :=
  (chkN_sound [] sk_nil 2 3050332089553 158871375520000 45 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 131164279850779 6831471099096800 45 NB :=
  (chkN_sound [] sk_nil 2 131164279850779 6831471099096800 45 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 187211786900299 9730893219704800 49 NB :=
  (chkN_sound [] sk_nil 2 187211786900299 9730893219704800 49 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 3 38365579 1951736800 31 NB :=
  (chkN_sound [(2, 1649719897, 85876419200, 45), (2, 70937955571, 3694637762400, 45), (2, 3050332089553, 158871375520000, 45), (2, 131164279850779, 6831471099096800, 45), (2, 187211786900299, 9730893219704800, 49)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 sk_nil))))) 3 38365579 1951736800 31 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 3 1112601791 56602608000 31 NB :=
  (chkN_sound [] sk_nil 3 1112601791 56602608000 31 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 3 32265451939 1641477872800 31 NB :=
  (chkN_sound [] sk_nil 3 32265451939 1641477872800 31 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 3 1414189 71705600 33 NB :=
  (chkN_sound [] sk_nil 3 1414189 71705600 33 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 3 43839859 2225114400 33 NB :=
  (chkN_sound [] sk_nil 3 43839859 2225114400 33 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 3 1359035629 68980787200 33 NB :=
  (chkN_sound [] sk_nil 3 1359035629 68980787200 33 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 3 40487030423539 2055008856589600 33 NB :=
  (chkN_sound [] sk_nil 3 40487030423539 2055008856589600 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near381 : Good 4 45619 2240800 21 NB :=
  (good_split (chkN_sound [(3, 1049237, 53779200, 25), (3, 24132451, 1239162400, 25), (3, 555046373, 28502976000, 25), (3, 12766066579, 655570688800, 25), (3, 1322951, 67224000, 31), (3, 38365579, 1951736800, 31), (3, 1112601791, 56602608000, 31), (3, 32265451939, 1641477872800, 31), (3, 1414189, 71705600, 33), (3, 43839859, 2225114400, 33), (3, 1359035629, 68980787200, 33), (3, 40487030423539, 2055008856589600, 33)] (sk_cons near322 (sk_cons near334 (sk_cons near348 (sk_cons near359 (sk_cons near368 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 sk_nil)))))))))))) 4 45619 2240800 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 45619 2240800 33 NB (by decide +kernel) rfl (by decide)))

private theorem near382 : Good 2 56332966892783 2967348848932800 43 NB :=
  (chkN_sound [] sk_nil 2 56332966892783 2967348848932800 43 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 857226629 45077725440 45 NB :=
  (chkN_sound [] sk_nil 2 857226629 45077725440 45 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 1585012037021 83393792064000 45 NB :=
  (chkN_sound [] sk_nil 2 1585012037021 83393792064000 45 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 68155517591903 3585934083245760 45 NB :=
  (chkN_sound [] sk_nil 2 68155517591903 3585934083245760 45 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 44037526127 2312282416320 49 NB :=
  (chkN_sound [] sk_nil 2 44037526127 2312282416320 49 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 97278895214543 5107881033351360 49 NB :=
  (chkN_sound [] sk_nil 2 97278895214543 5107881033351360 49 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 157300707646943 8239205231040960 55 NB :=
  (chkN_sound [] sk_nil 2 157300707646943 8239205231040960 55 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 69395485943 3627732404160 61 NB :=
  (chkN_sound [] sk_nil 2 69395485943 3627732404160 61 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 3 19935503 1024493760 25 NB :=
  (chkN_sound [(2, 56332966892783, 2967348848932800, 43), (2, 857226629, 45077725440, 45), (2, 1585012037021, 83393792064000, 45), (2, 68155517591903, 3585934083245760, 45), (2, 44037526127, 2312282416320, 49), (2, 97278895214543, 5107881033351360, 49), (2, 157300707646943, 8239205231040960, 55), (2, 69395485943, 3627732404160, 61)] (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 sk_nil)))))))) 3 19935503 1024493760 25 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 1567576904613769 82625897834787720 45 NB :=
  (chkN_sound [] sk_nil 2 1567576904613769 82625897834787720 45 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 1012863100921 53278840676040 49 NB :=
  (chkN_sound [] sk_nil 2 1012863100921 53278840676040 49 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 2237414589934489 117694092143470920 49 NB :=
  (chkN_sound [] sk_nil 2 2237414589934489 117694092143470920 49 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 3617916275879689 189845020531902120 55 NB :=
  (chkN_sound [] sk_nil 2 3617916275879689 189845020531902120 55 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 1596096176689 83589000812520 61 NB :=
  (chkN_sound [] sk_nil 2 1596096176689 83589000812520 61 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 2 5556010791054409 290974728191005320 61 NB :=
  (chkN_sound [] sk_nil 2 5556010791054409 290974728191005320 61 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 3 458516569 23606043720 25 NB :=
  (chkN_sound [(2, 1567576904613769, 82625897834787720, 45), (2, 1012863100921, 53278840676040, 49), (2, 2237414589934489, 117694092143470920, 49), (2, 3617916275879689, 189845020531902120, 55), (2, 1596096176689, 83589000812520, 61), (2, 5556010791054409, 290974728191005320, 61)] (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 sk_nil)))))) 3 458516569 23606043720 25 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 3 10545881087 542981692800 25 NB :=
  (chkN_sound [] sk_nil 3 10545881087 542981692800 25 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 242555265001 12488621621640 25 NB :=
  (chkN_sound [] sk_nil 3 242555265001 12488621621640 25 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 3 25136069 1280617200 31 NB :=
  (chkN_sound [] sk_nil 3 25136069 1280617200 31 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 728946001 37180586040 31 NB :=
  (chkN_sound [] sk_nil 3 728946001 37180586040 31 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 3 26869591 1365991680 33 NB :=
  (chkN_sound [] sk_nil 3 26869591 1365991680 33 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 3 25821676951 1314083996160 33 NB :=
  (chkN_sound [] sk_nil 3 25821676951 1314083996160 33 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 3 800471985481 40736646568200 33 NB :=
  (chkN_sound [] sk_nil 3 800471985481 40736646568200 33 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 4 866761 42687240 21 NB :=
  (chkN_sound [(3, 19935503, 1024493760, 25), (3, 458516569, 23606043720, 25), (3, 10545881087, 542981692800, 25), (3, 242555265001, 12488621621640, 25), (3, 25136069, 1280617200, 31), (3, 728946001, 37180586040, 31), (3, 26869591, 1365991680, 33), (3, 25821676951, 1314083996160, 33), (3, 800471985481, 40736646568200, 33)] (sk_cons near390 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 sk_nil))))))))) 4 866761 42687240 21 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 364002349277 19331793907200 33 NB :=
  (chkN_sound [] sk_nil 2 364002349277 19331793907200 33 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 2 11284072827587 599305079193600 33 NB :=
  (chkN_sound [] sk_nil 2 11284072827587 599305079193600 33 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 349806257655197 18578476923072000 33 NB :=
  (chkN_sound [] sk_nil 2 349806257655197 18578476923072000 33 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 709884502521677 37499806033958400 39 NB :=
  (chkN_sound [] sk_nil 2 709884502521677 37499806033958400 39 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 636720030317 33543485299200 43 NB :=
  (chkN_sound [] sk_nil 2 636720030317 33543485299200 43 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 1070326370962877 56387416446912000 43 NB :=
  (chkN_sound [] sk_nil 2 1070326370962877 56387416446912000 43 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 16287305951 856595097600 45 NB :=
  (chkN_sound [] sk_nil 2 16287305951 856595097600 45 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 700354155893 36853057267200 45 NB :=
  (chkN_sound [] sk_nil 2 700354155893 36853057267200 45 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 30115228703399 1584700930560000 45 NB :=
  (chkN_sound [] sk_nil 2 30115228703399 1584700930560000 45 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 1294954834246157 68142159482150400 45 NB :=
  (chkN_sound [] sk_nil 2 1294954834246157 68142159482150400 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near416 : Good 3 378774557 19468070400 25 NB :=
  (good_split (chkN_sound [(2, 364002349277, 19331793907200, 33), (2, 11284072827587, 599305079193600, 33), (2, 349806257655197, 18578476923072000, 33), (2, 709884502521677, 37499806033958400, 39), (2, 636720030317, 33543485299200, 43), (2, 1070326370962877, 56387416446912000, 43), (2, 16287305951, 856595097600, 45), (2, 700354155893, 36853057267200, 45), (2, 30115228703399, 1584700930560000, 45), (2, 1294954834246157, 68142159482150400, 45)] (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 sk_nil)))))))))) 3 378774557 19468070400 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 378774557 19468070400 45 NB (by decide +kernel) rfl (by decide)))

private theorem near417 : Good 2 374608036873 19737378707200 45 NB :=
  (chkN_sound [] sk_nil 2 374608036873 19737378707200 45 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 16108145585539 849155861198400 45 NB :=
  (chkN_sound [] sk_nil 2 16108145585539 849155861198400 45 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 692650260178177 36514150608320000 45 NB :=
  (chkN_sound [] sk_nil 2 692650260178177 36514150608320000 45 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 409455296117 21531685862400 49 NB :=
  (chkN_sound [] sk_nil 2 409455296117 21531685862400 49 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 19244398917499 1012437812321600 49 NB :=
  (chkN_sound [] sk_nil 2 19244398917499 1012437812321600 49 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 904486749122453 47585025755904000 49 NB :=
  (chkN_sound [] sk_nil 2 904486749122453 47585025755904000 49 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 513997073849 26914607328000 61 NB :=
  (chkN_sound [] sk_nil 2 513997073849 26914607328000 61 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 30325827357091 1588410409140800 61 NB :=
  (chkN_sound [] sk_nil 2 30325827357091 1588410409140800 61 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 1789223814068369 93716662716096000 61 NB :=
  (chkN_sound [] sk_nil 2 1789223814068369 93716662716096000 61 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 531420703471 27811760905600 63 NB :=
  (chkN_sound [] sk_nil 2 531420703471 27811760905600 63 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 32416662911731 1696965992030400 63 NB :=
  (chkN_sound [] sk_nil 2 32416662911731 1696965992030400 63 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 1977416437615591 103515374090643200 63 NB :=
  (chkN_sound [] sk_nil 2 1977416437615591 103515374090643200 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 3 8711814811 448576788800 25 NB :=
  (good_split (chkN_sound [(2, 374608036873, 19737378707200, 45), (2, 16108145585539, 849155861198400, 45), (2, 692650260178177, 36514150608320000, 45), (2, 409455296117, 21531685862400, 49), (2, 19244398917499, 1012437812321600, 49), (2, 904486749122453, 47585025755904000, 49), (2, 513997073849, 26914607328000, 61), (2, 30325827357091, 1588410409140800, 61), (2, 1789223814068369, 93716662716096000, 61), (2, 531420703471, 27811760905600, 63), (2, 32416662911731, 1696965992030400, 63), (2, 1977416437615591, 103515374090643200, 63)] (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 sk_nil)))))))))))) 3 8711814811 448576788800 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8711814811 448576788800 63 NB (by decide +kernel) rfl (by decide)))

private theorem near430 : Good 3 200371740653 10318077312000 25 NB :=
  (chkN_sound [] sk_nil 3 200371740653 10318077312000 25 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 3 4608550035019 237316589345600 25 NB :=
  (chkN_sound [] sk_nil 3 4608550035019 237316589345600 25 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 3 477585311 24335088000 31 NB :=
  (chkN_sound [] sk_nil 3 477585311 24335088000 31 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 3 13849974019 706528721600 31 NB :=
  (chkN_sound [] sk_nil 3 13849974019 706528721600 31 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 3 15826189099 805491412800 33 NB :=
  (chkN_sound [] sk_nil 3 15826189099 805491412800 33 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 3 490611862069 24971044966400 33 NB :=
  (chkN_sound [] sk_nil 3 490611862069 24971044966400 33 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 3 22545320371 1141315627200 39 NB :=
  (chkN_sound [] sk_nil 3 22545320371 1141315627200 39 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 3 30864543587899 1562491918081600 39 NB :=
  (chkN_sound [] sk_nil 3 30864543587899 1562491918081600 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near438 : Good 4 16468459 811169600 21 NB :=
  (good_split (chkN_sound [(3, 378774557, 19468070400, 25), (3, 8711814811, 448576788800, 25), (3, 200371740653, 10318077312000, 25), (3, 4608550035019, 237316589345600, 25), (3, 477585311, 24335088000, 31), (3, 13849974019, 706528721600, 31), (3, 15826189099, 805491412800, 33), (3, 490611862069, 24971044966400, 33), (3, 22545320371, 1141315627200, 39), (3, 30864543587899, 1562491918081600, 39)] (sk_cons near416 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 sk_nil)))))))))) 4 16468459 811169600 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 16468459 811169600 39 NB (by decide +kernel) rfl (by decide)))

private theorem near439 : Good 2 12097680576023 637330853762880 43 NB :=
  (chkN_sound [] sk_nil 2 12097680576023 637330853762880 43 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 309458813069 16275425168640 45 NB :=
  (chkN_sound [] sk_nil 2 309458813069 16275425168640 45 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 13306728961967 700213178278080 45 NB :=
  (chkN_sound [] sk_nil 2 13306728961967 700213178278080 45 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 572189345364581 30109536561984000 45 NB :=
  (chkN_sound [] sk_nil 2 572189345364581 30109536561984000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near443 : Good 3 7196716583 369896026560 25 NB :=
  (good_split (chkN_sound [(2, 12097680576023, 637330853762880, 43), (2, 309458813069, 16275425168640, 45), (2, 13306728961967, 700213178278080, 45), (2, 572189345364581, 30109536561984000, 45)] (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 sk_nil)))) 3 7196716583 369896026560 25 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7196716583 369896026560 47 NB (by decide +kernel) rfl (by decide)))

private theorem near444 : Good 3 165524481409 8523020945320 25 NB :=
  (chkN_sound [] sk_nil 3 165524481409 8523020945320 25 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 3 3807063072407 196044894076800 25 NB :=
  (chkN_sound [] sk_nil 3 3807063072407 196044894076800 25 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 3 9074120909 462370033200 31 NB :=
  (chkN_sound [] sk_nil 3 9074120909 462370033200 31 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 3 7631335684469 389315567954400 31 NB :=
  (chkN_sound [] sk_nil 3 7631335684469 389315567954400 31 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 3 221308734849601 11290166883012040 31 NB :=
  (chkN_sound [] sk_nil 3 221308734849601 11290166883012040 31 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 3 9699922351 493194702080 33 NB :=
  (chkN_sound [] sk_nil 3 9699922351 493194702080 33 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 3 9321625379311 474453303400960 33 NB :=
  (chkN_sound [] sk_nil 3 9321625379311 474453303400960 33 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 3 288970386758641 14708067817764200 33 NB :=
  (chkN_sound [] sk_nil 3 288970386758641 14708067817764200 33 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 3 428361087049 21685154557080 39 NB :=
  (chkN_sound [] sk_nil 3 428361087049 21685154557080 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near453 : Good 4 312900721 15412334440 21 NB :=
  (good_split (chkN_sound [(3, 7196716583, 369896026560, 25), (3, 165524481409, 8523020945320, 25), (3, 3807063072407, 196044894076800, 25), (3, 9074120909, 462370033200, 31), (3, 7631335684469, 389315567954400, 31), (3, 221308734849601, 11290166883012040, 31), (3, 9699922351, 493194702080, 33), (3, 9321625379311, 474453303400960, 33), (3, 288970386758641, 14708067817764200, 33), (3, 428361087049, 21685154557080, 39)] (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 sk_nil)))))))))) 4 312900721 15412334440 21 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 312900721 15412334440 39 NB (by decide +kernel) rfl (by decide)))

private theorem near454 : Good 3 2598014686463 133532519367360 25 NB :=
  (chkN_sound [] sk_nil 3 2598014686463 133532519367360 25 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 4 112957160281 5563854973640 21 NB :=
  (chkN_sound [(3, 2598014686463, 133532519367360, 25)] (sk_cons near454 sk_nil) 4 112957160281 5563854973640 21 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 4 2146186045339 105713244611200 21 NB :=
  (chkN_sound [] sk_nil 4 2146186045339 105713244611200 21 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 4 40777534861441 2008551647724840 21 NB :=
  (chkN_sound [] sk_nil 4 40777534861441 2008551647724840 21 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 3 46442543 2342084160 31 NB :=
  (chkN_sound [] sk_nil 3 46442543 2342084160 31 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 3 1711913 86046720 33 NB :=
  (chkN_sound [] sk_nil 3 1711913 86046720 33 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 3 53069303 2670137280 33 NB :=
  (chkN_sound [] sk_nil 3 53069303 2670137280 33 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 3 1645148393 82776944640 33 NB :=
  (chkN_sound [] sk_nil 3 1645148393 82776944640 33 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 3 50999600183 2566087972800 33 NB :=
  (chkN_sound [] sk_nil 3 50999600183 2566087972800 33 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 3 141687109484207 7090778342579520 39 NB :=
  (chkN_sound [] sk_nil 3 141687109484207 7090778342579520 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near464 : Good 4 55223 2688960 25 NB :=
  (good_split (chkN_sound [(3, 46442543, 2342084160, 31), (3, 1711913, 86046720, 33), (3, 53069303, 2670137280, 33), (3, 1645148393, 82776944640, 33), (3, 50999600183, 2566087972800, 33), (3, 141687109484207, 7090778342579520, 39)] (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 sk_nil)))))) 4 55223 2688960 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 55223 2688960 39 NB (by decide +kernel) rfl (by decide)))

private theorem near465 : Good 3 898338109249 45386863182920 31 NB :=
  (chkN_sound [] sk_nil 3 898338109249 45386863182920 31 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 3 39373999 1982659840 33 NB :=
  (chkN_sound [] sk_nil 3 39373999 1982659840 33 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 3 1220593969 61524413160 33 NB :=
  (chkN_sound [] sk_nil 3 1220593969 61524413160 33 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 3 64335844237 3225539727200 39 NB :=
  (chkN_sound [] sk_nil 3 64335844237 3225539727200 39 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 3 2380426236769 119345031864520 39 NB :=
  (chkN_sound [] sk_nil 3 2380426236769 119345031864520 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near470 : Good 4 1270129 61958120 25 NB :=
  (good_split (chkN_sound [(3, 898338109249, 45386863182920, 31), (3, 39373999, 1982659840, 33), (3, 1220593969, 61524413160, 33), (3, 64335844237, 3225539727200, 39), (3, 2380426236769, 119345031864520, 39)] (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 sk_nil))))) 4 1270129 61958120 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1270129 61958120 39 NB (by decide +kernel) rfl (by decide)))

private theorem near471 : Good 4 29212967 1425148800 25 NB :=
  (chkN_sound [] sk_nil 4 29212967 1425148800 25 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 4 671898241 32778534440 25 NB :=
  (chkN_sound [] sk_nil 4 671898241 32778534440 25 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 4 355434169489 17339847407720 25 NB :=
  (chkN_sound [] sk_nil 4 355434169489 17339847407720 25 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 4 8174985898247 398816490489600 25 NB :=
  (chkN_sound [] sk_nil 4 8174985898247 398816490489600 25 NB (by decide +kernel) rfl (by decide))

private def Seed (p b : ℕ) : Prop :=
  let u := 2401 * p ^ b
  let s := 112040 * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p b u s : ℕ} (hu : 2401 * p ^ b = u)
    (hs : 112040 * sigmaPE p b = s) (hinv : 48 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds17 {b : ℕ} (hb : 1 ≤ b) (h : 27 * (2401 * 17 ^ b) * 19 ^ 4 < NB) : Seed 17 b := by
  have hb' : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (2401 * 17 ^ 9) * 19 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 40817) (s := 2016720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near43 (by decide +kernel)
  · exact seed_of_checks (u := 693889) (s := 34396280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near207 (by decide +kernel)
  · exact seed_of_checks (u := 11796113) (s := 584848800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near230 (by decide +kernel)
  · exact seed_of_checks (u := 200533921) (s := 9942541640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near286 (by decide +kernel)
  · exact seed_of_checks (u := 3409076657) (s := 169023319920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 57954303169) (s := 2873396550680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near308 (by decide +kernel)
  · exact seed_of_checks (u := 985223153873) (s := 48847741473600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near309 (by decide +kernel)
  · exact seed_of_checks (u := 16748793615841) (s := 830411605163240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near310 (by decide +kernel)

private lemma seeds19 {b : ℕ} (hb : 1 ≤ b) (h : 27 * (2401 * 19 ^ b) * 21 ^ 4 < NB) : Seed 19 b := by
  have hb' : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (2401 * 19 ^ 9) * 21 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 45619) (s := 2240800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near381 (by decide +kernel)
  · exact seed_of_checks (u := 866761) (s := 42687240) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near405 (by decide +kernel)
  · exact seed_of_checks (u := 16468459) (s := 811169600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near438 (by decide +kernel)
  · exact seed_of_checks (u := 312900721) (s := 15412334440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near453 (by decide +kernel)
  · exact seed_of_checks (u := 5945113699) (s := 292834466400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 112957160281) (s := 5563854973640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near455 (by decide +kernel)
  · exact seed_of_checks (u := 2146186045339) (s := 105713244611200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near456 (by decide +kernel)
  · exact seed_of_checks (u := 40777534861441) (s := 2008551647724840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near457 (by decide +kernel)

private lemma seeds23 {b : ℕ} (hb : 1 ≤ b) (h : 27 * (2401 * 23 ^ b) * 25 ^ 4 < NB) : Seed 23 b := by
  have hb' : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 27 * (2401 * 23 ^ 8) * 25 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 55223) (s := 2688960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near464 (by decide +kernel)
  · exact seed_of_checks (u := 1270129) (s := 61958120) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near470 (by decide +kernel)
  · exact seed_of_checks (u := 29212967) (s := 1425148800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near471 (by decide +kernel)
  · exact seed_of_checks (u := 671898241) (s := 32778534440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near472 (by decide +kernel)
  · exact seed_of_checks (u := 15453659543) (s := 753906404160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 355434169489) (s := 17339847407720) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near473 (by decide +kernel)
  · exact seed_of_checks (u := 8174985898247) (s := 398816490489600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near474 (by decide +kernel)

private lemma nd250 (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 27 * 2401 := by
  rw [show 27 * 2401 = 3 ^ 3 * 7 ^ 4 by decide]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (64827 * p ^ (k+1)))
    (seeds : ∀ {b}, 1 ≤ b → 27 * (2401 * p ^ b) * (p+2) ^ 4 < NB → Seed p b)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * ((2401 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * ((2401 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * ((2401 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 2401 * p ^ b := by
    have h := pow_ge_self (q := p) hp.pos hb
    omega
  have hbase : 64827 ∣ 27 * (2401 * p ^ b) := ⟨p ^ b, by ring⟩
  have hcov : Cov (27 * (2401 * p ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact hcov_p j
  have hsig : ∑ d ∈ (27 * (2401 * p ^ b)).divisors, d = 112040 * sigmaPE p b := by
    rw [show 27 * (2401 * p ^ b) = 64827 * p ^ b by ring, sig_mul_pow hp (nd250 p hp hp17), sig64827]
  have small : 27 * (2401 * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 27 * (2401 * p ^ b) * (p+2) ^ 4 =
      27 * (2401 * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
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
    (hW : (27 * (2401 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h31 : 31 ≤ q1 := by omega
  have h37 : 37 ≤ q2 := prime_gap hp2 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q3 := prime_gap hp3 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q4 := by omega
  have s0 : ∑ d ∈ (27 * 2401).divisors, d = 112040 := sig64827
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
  have hprod := Nat.mul_le_mul_left 112040 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (112040 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 50803200 ≤ (2 * (27 * (2401 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 50803200 := by
    calc (112040 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 50803200 =
          112040 * ((sigmaPE q0 e0 * (29 - 1)) * (sigmaPE q1 e1 * (31 - 1)) * (sigmaPE q2 e2 * (37 - 1)) * (sigmaPE q3 e3 * (41 - 1)) * (sigmaPE q4 e4 * (43 - 1))) := by norm_num; ring
      _ ≤ 112040 * ((q0 ^ e0 * 29) * (q1 ^ e1 * 31) * (q2 ^ e2 * 37) * (q3 ^ e3 * 41) * (q4 ^ e4 * 43)) := hprod
      _ = (112040 * 58642669) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (129654 * 50803200) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (27 * (2401 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 50803200 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 27 * (2401 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, ha_eq⟩
  have he3 : e3 = 3 := (he3_eq rfl).symm
  have ha : a = 4 := (ha_eq rfl).symm
  subst e3 a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 27 * (2401 * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp29 : 29 ≤ p
  · exact FivePrimes.bound29 hp hq1 hq2 hq3 hq4 hp29 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 ∨ p = 23 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
