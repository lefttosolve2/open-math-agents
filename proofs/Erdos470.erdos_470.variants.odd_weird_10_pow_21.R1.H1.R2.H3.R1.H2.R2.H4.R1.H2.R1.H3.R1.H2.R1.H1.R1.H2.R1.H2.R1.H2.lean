import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-
Using the three hypotheses reduces to 567 times five prime powers with
first prime p ≥ 19. The estimates at 29,31,37,41,43 force p < 29, and
size bounds the exponent by 10 for 19 and by 9 for 23. Lift coverage
with margin 46 and exclude the ten small exceptional excesses for these
19 prime powers.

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


private lemma sig567 : ∑ d ∈ Nat.divisors 567, d = 968 := by
  rw [show (567 : ℕ) = 3 ^ 4 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 567 % d = 0 ∧ d < 567) {N : ℕ}
    (hN : 567 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (567 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 567 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sub567 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 567) : R ⊆ Nat.divisors 567 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL19 : List ℕ := [3591, 1539, 1197, 567, 513, 399, 189, 171, 133, 81, 63, 57, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (10773 % d) 0 && Nat.blt d 10773) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 8541 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 8541 → ∃ T ⊆ (10773 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (10773 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (10773 : ℕ).properDivisors, d = 8587 := by
  have h := propsum (N := 567 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig567,
    show sigmaPE 19 1 = 20 by rfl, show 567 * 19 ^ 1 = 10773 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 968 * 20 = 8587 + 10773))

private lemma cov_base19 : Cov 10773 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 567, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub567 (by decide), by decide⟩
  · exact ⟨{1}, sub567 (by decide), by decide⟩
  · exact ⟨{21}, sub567 (by decide), by decide⟩
  · exact ⟨{3}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub567 (by decide), by decide⟩
  · exact ⟨{81}, sub567 (by decide), by decide⟩
  · exact ⟨{63}, sub567 (by decide), by decide⟩
  · exact ⟨{7}, sub567 (by decide), by decide⟩
  · exact ⟨{27}, sub567 (by decide), by decide⟩
  · exact ⟨{9}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub567 (by decide), by decide⟩
  · exact ⟨{3, 27}, sub567 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub567 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub567 (by decide), by decide⟩
  · exact ⟨{9, 81}, sub567 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub567 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub567 (by decide), by decide⟩
  · exact ⟨{9, 27}, sub567 (by decide), by decide⟩
  · exact ⟨{189}, sub567 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (567 * 19 ^ (k + 1))
  | 0 => by
    rw [show 567 * 19 ^ (0 + 1) = 10773 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 10773) (N := 567 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig567]
      omega

private def baseL23 : List ℕ := [4347, 1863, 1449, 621, 567, 483, 207, 189, 161, 81, 69, 63, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (13041 % d) 0 && Nat.blt d 13041) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 10145 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 10145 → ∃ T ⊆ (13041 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (13041 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (13041 : ℕ).properDivisors, d = 10191 := by
  have h := propsum (N := 567 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig567,
    show sigmaPE 23 1 = 24 by rfl, show 567 * 23 ^ 1 = 13041 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 968 * 24 = 10191 + 13041))

private lemma cov_base23 : Cov 13041 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 567, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub567 (by decide), by decide⟩
  · exact ⟨{1}, sub567 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub567 (by decide), by decide⟩
  · exact ⟨{3}, sub567 (by decide), by decide⟩
  · exact ⟨{27}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 189}, sub567 (by decide), by decide⟩
  · exact ⟨{7}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub567 (by decide), by decide⟩
  · exact ⟨{9}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub567 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub567 (by decide), by decide⟩
  · exact ⟨{81}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub567 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub567 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub567 (by decide), by decide⟩
  · exact ⟨{63}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub567 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub567 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub567 (by decide), by decide⟩
  · exact ⟨{21}, sub567 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub567 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (567 * 23 ^ (k + 1))
  | 0 => by
    rw [show 567 * 23 ^ (0 + 1) = 13041 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 13041) (N := 567 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig567]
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
    (hcov0 : Cov (81 * u0)) (h567 : 567 ∣ 81 * u0)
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
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h567 hdvd1) (by omega) _ hsm (by omega) hDs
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
private theorem near0 : Good 2 94829 14868480 33 NB :=
  (chkN_sound [] sk_nil 2 94829 14868480 33 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 2939699 461387520 33 NB :=
  (chkN_sound [] sk_nil 2 2939699 461387520 33 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 91130669 14303477760 33 NB :=
  (chkN_sound [] sk_nil 2 91130669 14303477760 33 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 2825050739 443408275200 33 NB :=
  (chkN_sound [] sk_nil 2 2825050739 443408275200 33 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 84161086565549 13209576387870720 33 NB :=
  (chkN_sound [] sk_nil 2 84161086565549 13209576387870720 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near5 : Good 3 3059 464640 25 NB :=
  (good_split (chkN_sound [(2, 94829, 14868480, 33), (2, 2939699, 461387520, 33), (2, 91130669, 14303477760, 33), (2, 2825050739, 443408275200, 33), (2, 84161086565549, 13209576387870720, 33)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 sk_nil))))) 3 3059 464640 25 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3059 464640 33 NB (by decide +kernel) rfl (by decide)))

private theorem near6 : Good 2 1213649547472313 191274218459385600 31 NB :=
  (chkN_sound [] sk_nil 2 1213649547472313 191274218459385600 31 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 2181067 342594560 33 NB :=
  (chkN_sound [] sk_nil 2 2181067 342594560 33 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 67613077 10631137440 33 NB :=
  (chkN_sound [] sk_nil 2 67613077 10631137440 33 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 2096005387 329575966720 33 NB :=
  (chkN_sound [] sk_nil 2 2096005387 329575966720 33 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 64976166997 10216865674400 33 NB :=
  (chkN_sound [] sk_nil 2 64976166997 10216865674400 33 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 62442096484117 9818408255692960 33 NB :=
  (chkN_sound [] sk_nil 2 62442096484117 9818408255692960 33 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 1935704991007627 304370655937187840 33 NB :=
  (chkN_sound [] sk_nil 2 1935704991007627 304370655937187840 33 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 96318733 15063454560 39 NB :=
  (chkN_sound [] sk_nil 2 96318733 15063454560 39 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 131860345477 20622276123680 39 NB :=
  (chkN_sound [] sk_nil 2 131860345477 20622276123680 39 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 180516812958013 28231896420148960 39 NB :=
  (chkN_sound [] sk_nil 2 180516812958013 28231896420148960 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near16 : Good 3 70357 10706080 25 NB :=
  (good_split (chkN_sound [(2, 1213649547472313, 191274218459385600, 31), (2, 2181067, 342594560, 33), (2, 67613077, 10631137440, 33), (2, 2096005387, 329575966720, 33), (2, 64976166997, 10216865674400, 33), (2, 62442096484117, 9818408255692960, 33), (2, 1935704991007627, 304370655937187840, 33), (2, 96318733, 15063454560, 39), (2, 131860345477, 20622276123680, 39), (2, 180516812958013, 28231896420148960, 39)] (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 sk_nil)))))))))) 3 70357 10706080 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 70357 10706080 39 NB (by decide +kernel) rfl (by decide)))

private theorem near17 : Good 2 48208123901 7580843212800 33 NB :=
  (chkN_sound [] sk_nil 2 48208123901 7580843212800 33 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 1494451840931 235006385856000 33 NB :=
  (chkN_sound [] sk_nil 2 1494451840931 235006385856000 33 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 3032787945971 474349642483200 39 NB :=
  (chkN_sound [] sk_nil 2 3032787945971 474349642483200 39 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 4151886698034299 649384669917350400 39 NB :=
  (chkN_sound [] sk_nil 2 4151886698034299 649384669917350400 39 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 2720212691 424304601600 43 NB :=
  (chkN_sound [] sk_nil 2 2720212691 424304601600 43 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 4572677533571 713266378176000 43 NB :=
  (chkN_sound [] sk_nil 2 4572677533571 713266378176000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 3 1618211 246259200 25 NB :=
  (good_split (chkN_sound [(2, 48208123901, 7580843212800, 33), (2, 1494451840931, 235006385856000, 33), (2, 3032787945971, 474349642483200, 39), (2, 4151886698034299, 649384669917350400, 39), (2, 2720212691, 424304601600, 43), (2, 4572677533571, 713266378176000, 43)] (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 sk_nil)))))) 3 1618211 246259200 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1618211 246259200 43 NB (by decide +kernel) rfl (by decide)))

private theorem near24 : Good 2 35767317733 5624333093280 33 NB :=
  (chkN_sound [] sk_nil 2 35767317733 5624333093280 33 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 1108786849723 174359989872640 33 NB :=
  (chkN_sound [] sk_nil 2 1108786849723 174359989872640 33 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 34372392341413 5405165350032800 33 NB :=
  (chkN_sound [] sk_nil 2 34372392341413 5405165350032800 33 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 69754122757333 10910079068752160 39 NB :=
  (chkN_sound [] sk_nil 2 69754122757333 10910079068752160 39 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 1525972973 237887200320 43 NB :=
  (chkN_sound [] sk_nil 2 1525972973 237887200320 43 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 62564891893 9759039194080 43 NB :=
  (chkN_sound [] sk_nil 2 62564891893 9759039194080 43 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 2565160567613 400126270938240 43 NB :=
  (chkN_sound [] sk_nil 2 2565160567613 400126270938240 43 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 105171583272133 16405182772448800 43 NB :=
  (chkN_sound [] sk_nil 2 105171583272133 16405182772448800 43 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 1600410679 249215162240 45 NB :=
  (chkN_sound [] sk_nil 2 1600410679 249215162240 45 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 68817659197 10721915957280 45 NB :=
  (chkN_sound [] sk_nil 2 68817659197 10721915957280 45 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 2959159345471 461048050144000 45 NB :=
  (chkN_sound [] sk_nil 2 2959159345471 461048050144000 45 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 5471485629775879 852478093931418240 45 NB :=
  (chkN_sound [] sk_nil 2 5471485629775879 852478093931418240 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 37218853 5663980960 25 NB :=
  (good_split (chkN_sound [(2, 35767317733, 5624333093280, 33), (2, 1108786849723, 174359989872640, 33), (2, 34372392341413, 5405165350032800, 33), (2, 69754122757333, 10910079068752160, 39), (2, 1525972973, 237887200320, 43), (2, 62564891893, 9759039194080, 43), (2, 2565160567613, 400126270938240, 43), (2, 105171583272133, 16405182772448800, 43), (2, 1600410679, 249215162240, 45), (2, 68817659197, 10721915957280, 45), (2, 2959159345471, 461048050144000, 45), (2, 5471485629775879, 852478093931418240, 45)] (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 sk_nil)))))))))))) 3 37218853 5663980960 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 37218853 5663980960 45 NB (by decide +kernel) rfl (by decide)))

private theorem near37 : Good 3 3857 580800 31 NB :=
  (chkN_sound [] sk_nil 3 3857 580800 31 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 3 111853 16862560 31 NB :=
  (chkN_sound [] sk_nil 3 111853 16862560 31 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 3 3243737 489033600 31 NB :=
  (chkN_sound [] sk_nil 3 3243737 489033600 31 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 3 94068373 14181993760 31 NB :=
  (chkN_sound [] sk_nil 3 94068373 14181993760 31 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 3 79111501693 11927057332960 31 NB :=
  (chkN_sound [] sk_nil 3 79111501693 11927057332960 31 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 3 66532772923813 10030655217600160 31 NB :=
  (chkN_sound [] sk_nil 3 66532772923813 10030655217600160 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near43 : Good 4 133 19360 21 NB :=
  (good_split (chkN_sound [(3, 3059, 464640, 25), (3, 70357, 10706080, 25), (3, 1618211, 246259200, 25), (3, 37218853, 5663980960, 25), (3, 3857, 580800, 31), (3, 111853, 16862560, 31), (3, 3243737, 489033600, 31), (3, 94068373, 14181993760, 31), (3, 79111501693, 11927057332960, 31), (3, 66532772923813, 10030655217600160, 31)] (sk_cons near5 (sk_cons near16 (sk_cons near23 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 sk_nil)))))))))) 4 133 19360 21 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 133 19360 31 NB (by decide +kernel) rfl (by decide)))

private theorem near44 : Good 3 58121 8851392 25 NB :=
  (chkN_sound [] sk_nil 3 58121 8851392 25 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 3 1336783 203950824 25 NB :=
  (chkN_sound [] sk_nil 3 1336783 203950824 25 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 3 30746009 4691237760 25 NB :=
  (chkN_sound [] sk_nil 3 30746009 4691237760 25 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 1998260082170527 312518731815149640 43 NB :=
  (chkN_sound [] sk_nil 2 1998260082170527 312518731815149640 43 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 30407802901 4747548840672 45 NB :=
  (chkN_sound [] sk_nil 2 30407802901 4747548840672 45 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 1307535524743 204252498986184 45 NB :=
  (chkN_sound [] sk_nil 2 1307535524743 204252498986184 45 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 56224027563949 8782965355243200 45 NB :=
  (chkN_sound [] sk_nil 2 56224027563949 8782965355243200 45 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 2417633185249807 377667618174294888 45 NB :=
  (chkN_sound [] sk_nil 2 2417633185249807 377667618174294888 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 3 707158207 107898837288 25 NB :=
  (good_split (chkN_sound [(2, 1998260082170527, 312518731815149640, 43), (2, 30407802901, 4747548840672, 45), (2, 1307535524743, 204252498986184, 45), (2, 56224027563949, 8782965355243200, 45), (2, 2417633185249807, 377667618174294888, 45)] (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 sk_nil))))) 3 707158207 107898837288 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 707158207 107898837288 49 NB (by decide +kernel) rfl (by decide)))

private theorem near53 : Good 3 2125207 321231768 31 NB :=
  (chkN_sound [] sk_nil 3 2125207 321231768 31 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 3 1787299087 270166981128 31 NB :=
  (chkN_sound [] sk_nil 3 1787299087 270166981128 31 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 3 75281857 11353385472 33 NB :=
  (chkN_sound [] sk_nil 3 75281857 11353385472 33 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 3 2333737567 351955318440 33 NB :=
  (chkN_sound [] sk_nil 3 2333737567 351955318440 33 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 3 2242721801887 338229072822696 33 NB :=
  (chkN_sound [] sk_nil 3 2242721801887 338229072822696 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 4 2527 368808 21 NB :=
  (good_split (chkN_sound [(3, 58121, 8851392, 25), (3, 1336783, 203950824, 25), (3, 30746009, 4691237760, 25), (3, 707158207, 107898837288, 25), (3, 2125207, 321231768, 31), (3, 1787299087, 270166981128, 31), (3, 75281857, 11353385472, 33), (3, 2333737567, 351955318440, 33), (3, 2242721801887, 338229072822696, 33)] (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil))))))))) 4 2527 368808 21 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2527 368808 35 NB (by decide +kernel) rfl (by decide)))

private theorem near59 : Good 2 1061231339 167022282240 33 NB :=
  (chkN_sound [] sk_nil 2 1061231339 167022282240 33 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 32898171509 5177858949120 33 NB :=
  (chkN_sound [] sk_nil 2 32898171509 5177858949120 33 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 1019843316779 160513795622400 33 NB :=
  (chkN_sound [] sk_nil 2 1019843316779 160513795622400 33 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 2069634118139 323989755809280 39 NB :=
  (chkN_sound [] sk_nil 2 2069634118139 323989755809280 39 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 2833329107732291 443541982094492160 39 NB :=
  (chkN_sound [] sk_nil 2 2833329107732291 443541982094492160 39 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 1856326619 289808048640 43 NB :=
  (chkN_sound [] sk_nil 2 1856326619 289808048640 43 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 3120485046539 487174394150400 43 NB :=
  (chkN_sound [] sk_nil 2 3120485046539 487174394150400 43 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 47484857 7400785920 45 NB :=
  (chkN_sound [] sk_nil 2 47484857 7400785920 45 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 2041848851 318401994240 45 NB :=
  (chkN_sound [] sk_nil 2 2041848851 318401994240 45 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 87799500593 13691453952000 45 NB :=
  (chkN_sound [] sk_nil 2 87799500593 13691453952000 45 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 3775378525499 588732688135680 45 NB :=
  (chkN_sound [] sk_nil 2 3775378525499 588732688135680 45 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 162341276596457 25315505758033920 45 NB :=
  (chkN_sound [] sk_nil 2 162341276596457 25315505758033920 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 3 1104299 168199680 25 NB :=
  (good_split (chkN_sound [(2, 1061231339, 167022282240, 33), (2, 32898171509, 5177858949120, 33), (2, 1019843316779, 160513795622400, 33), (2, 2069634118139, 323989755809280, 39), (2, 2833329107732291, 443541982094492160, 39), (2, 1856326619, 289808048640, 43), (2, 3120485046539, 487174394150400, 43), (2, 47484857, 7400785920, 45), (2, 2041848851, 318401994240, 45), (2, 87799500593, 13691453952000, 45), (2, 3775378525499, 588732688135680, 45), (2, 162341276596457, 25315505758033920, 45)] (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 sk_nil)))))))))))) 3 1104299 168199680 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1104299 168199680 45 NB (by decide +kernel) rfl (by decide)))

private theorem near72 : Good 2 756657944707 119306499952640 33 NB :=
  (chkN_sound [] sk_nil 2 756657944707 119306499952640 33 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 23456396285917 3698505374132800 33 NB :=
  (chkN_sound [] sk_nil 2 23456396285917 3698505374132800 33 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 34771062613 5452970550720 39 NB :=
  (chkN_sound [] sk_nil 2 34771062613 5452970550720 39 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 47601584717197 7465263956772160 39 NB :=
  (chkN_sound [] sk_nil 2 47601584717197 7465263956772160 39 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 1041353957 162775240320 43 NB :=
  (chkN_sound [] sk_nil 2 1041353957 162775240320 43 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 42695512237 6677660454080 43 NB :=
  (chkN_sound [] sk_nil 2 42695512237 6677660454080 43 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 1750516001717 273787954218240 43 NB :=
  (chkN_sound [] sk_nil 2 1750516001717 273787954218240 43 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 71771156070397 11225309998548800 43 NB :=
  (chkN_sound [] sk_nil 2 71771156070397 11225309998548800 43 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 1092151711 170526442240 45 NB :=
  (chkN_sound [] sk_nil 2 1092151711 170526442240 45 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 2019388513639 315473918144000 45 NB :=
  (chkN_sound [] sk_nil 2 2019388513639 315473918144000 45 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 86833706086477 13565382355792960 45 NB :=
  (chkN_sound [] sk_nil 2 86833706086477 13565382355792960 45 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 3733849361718511 583311445174698240 45 NB :=
  (chkN_sound [] sk_nil 2 3733849361718511 583311445174698240 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near84 : Good 3 25398877 3875600960 25 NB :=
  (good_split (chkN_sound [(2, 756657944707, 119306499952640, 33), (2, 23456396285917, 3698505374132800, 33), (2, 34771062613, 5452970550720, 39), (2, 47601584717197, 7465263956772160, 39), (2, 1041353957, 162775240320, 43), (2, 42695512237, 6677660454080, 43), (2, 1750516001717, 273787954218240, 43), (2, 71771156070397, 11225309998548800, 43), (2, 1092151711, 170526442240, 45), (2, 2019388513639, 315473918144000, 45), (2, 86833706086477, 13565382355792960, 45), (2, 3733849361718511, 583311445174698240, 45)] (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 sk_nil)))))))))))) 3 25398877 3875600960 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 25398877 3875600960 45 NB (by decide +kernel) rfl (by decide)))

private theorem near85 : Good 2 25119489353 3922416537600 45 NB :=
  (chkN_sound [] sk_nil 2 25119489353 3922416537600 45 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 46445935813697 7256470594560000 45 NB :=
  (chkN_sound [] sk_nil 2 46445935813697 7256470594560000 45 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 1997175239988971 312028324711910400 45 NB :=
  (chkN_sound [] sk_nil 2 1997175239988971 312028324711910400 45 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 60650714955733 9456589688832000 49 NB :=
  (chkN_sound [] sk_nil 2 60650714955733 9456589688832000 49 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 2850583602919451 444459804520934400 49 NB :=
  (chkN_sound [] sk_nil 2 2850583602919451 444459804520934400 49 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 3 584174171 89145830400 25 NB :=
  (chkN_sound [(2, 25119489353, 3922416537600, 45), (2, 46445935813697, 7256470594560000, 45), (2, 1997175239988971, 312028324711910400, 45), (2, 60650714955733, 9456589688832000, 49), (2, 2850583602919451, 444459804520934400, 49)] (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 sk_nil))))) 3 584174171 89145830400 25 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 3 13436005933 2050361107520 25 NB :=
  (chkN_sound [] sk_nil 3 13436005933 2050361107520 25 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 3 40378933 6104246720 31 NB :=
  (chkN_sound [] sk_nil 3 40378933 6104246720 31 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 3 33958682653 5133881741120 31 NB :=
  (chkN_sound [] sk_nil 3 33958682653 5133881741120 31 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 3 28559252111173 4317594754531520 31 NB :=
  (chkN_sound [] sk_nil 3 28559252111173 4317594754531520 31 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 3 1488403 224266240 33 NB :=
  (chkN_sound [] sk_nil 3 1488403 224266240 33 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 3 46140493 6959261760 33 NB :=
  (chkN_sound [] sk_nil 3 46140493 6959261760 33 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 3 1430355283 215744122880 33 NB :=
  (chkN_sound [] sk_nil 3 1430355283 215744122880 33 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 3 44341013773 6688074817600 33 NB :=
  (chkN_sound [] sk_nil 3 44341013773 6688074817600 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 4 48013 7008320 21 NB :=
  (good_split (chkN_sound [(3, 1104299, 168199680, 25), (3, 25398877, 3875600960, 25), (3, 584174171, 89145830400, 25), (3, 13436005933, 2050361107520, 25), (3, 40378933, 6104246720, 31), (3, 33958682653, 5133881741120, 31), (3, 28559252111173, 4317594754531520, 31), (3, 1488403, 224266240, 33), (3, 46140493, 6959261760, 33), (3, 1430355283, 215744122880, 33), (3, 44341013773, 6688074817600, 33)] (sk_cons near71 (sk_cons near84 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 sk_nil))))))))))) 4 48013 7008320 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 48013 7008320 33 NB (by decide +kernel) rfl (by decide)))

private theorem near100 : Good 2 19377023018801 3049784287239360 33 NB :=
  (chkN_sound [] sk_nil 2 19377023018801 3049784287239360 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 3 20981681 3195817152 25 NB :=
  (good_split (chkN_sound [(2, 19377023018801, 3049784287239360, 33)] (sk_cons near100 sk_nil) 3 20981681 3195817152 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20981681 3195817152 39 NB (by decide +kernel) rfl (by decide)))

private theorem near102 : Good 2 660650189647 103607193636408 39 NB :=
  (chkN_sound [] sk_nil 2 660650189647 103607193636408 39 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 904430109626743 141841046292477224 39 NB :=
  (chkN_sound [] sk_nil 2 904430109626743 141841046292477224 39 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 19785725183 3092752048848 43 NB :=
  (chkN_sound [] sk_nil 2 19785725183 3092752048848 43 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 811214732503 126876470956312 43 NB :=
  (chkN_sound [] sk_nil 2 811214732503 126876470956312 43 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 33259804032623 5202008946162336 43 NB :=
  (chkN_sound [] sk_nil 2 33259804032623 5202008946162336 43 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 20750882509 3240025955936 45 NB :=
  (chkN_sound [] sk_nil 2 20750882509 3240025955936 45 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 892287947887 139394753058792 45 NB :=
  (chkN_sound [] sk_nil 2 892287947887 139394753058792 45 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 38368381759141 5994048018481600 45 NB :=
  (chkN_sound [] sk_nil 2 38368381759141 5994048018481600 45 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 1649840415643063 257744138431662344 45 NB :=
  (chkN_sound [] sk_nil 2 1649840415643063 257744138431662344 45 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 22681197161 3534573770112 49 NB :=
  (chkN_sound [] sk_nil 2 22681197161 3534573770112 49 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 1066016266567 166198604148808 49 NB :=
  (chkN_sound [] sk_nil 2 1066016266567 166198604148808 49 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 50102764528649 7811408031947520 49 NB :=
  (chkN_sound [] sk_nil 2 50102764528649 7811408031947520 49 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 2354829932846503 367136251138486984 49 NB :=
  (chkN_sound [] sk_nil 2 2354829932846503 367136251138486984 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 3 482578663 73636953544 25 NB :=
  (good_split (chkN_sound [(2, 660650189647, 103607193636408, 39), (2, 904430109626743, 141841046292477224, 39), (2, 19785725183, 3092752048848, 43), (2, 811214732503, 126876470956312, 43), (2, 33259804032623, 5202008946162336, 43), (2, 20750882509, 3240025955936, 45), (2, 892287947887, 139394753058792, 45), (2, 38368381759141, 5994048018481600, 45), (2, 1649840415643063, 257744138431662344, 45), (2, 22681197161, 3534573770112, 49), (2, 1066016266567, 166198604148808, 49), (2, 50102764528649, 7811408031947520, 49), (2, 2354829932846503, 367136251138486984, 49)] (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 sk_nil))))))))))))) 3 482578663 73636953544 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 482578663 73636953544 49 NB (by decide +kernel) rfl (by decide)))

private theorem near116 : Good 3 11099309249 1693783090560 25 NB :=
  (chkN_sound [] sk_nil 3 11099309249 1693783090560 25 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 3 255284112727 38957144241928 25 NB :=
  (chkN_sound [] sk_nil 3 255284112727 38957144241928 25 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 3 645214970407 97544462180968 31 NB :=
  (chkN_sound [] sk_nil 3 645214970407 97544462180968 31 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 3 28279657 4261089536 33 NB :=
  (chkN_sound [] sk_nil 3 28279657 4261089536 33 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 3 876669367 132226934664 33 NB :=
  (chkN_sound [] sk_nil 3 876669367 132226934664 33 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 3 27176750377 4099168133632 33 NB :=
  (chkN_sound [] sk_nil 3 27176750377 4099168133632 33 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 3 842479261687 127074345301640 33 NB :=
  (chkN_sound [] sk_nil 3 842479261687 127074345301640 33 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 4 912247 133159048 21 NB :=
  (chkN_sound [(3, 20981681, 3195817152, 25), (3, 482578663, 73636953544, 25), (3, 11099309249, 1693783090560, 25), (3, 255284112727, 38957144241928, 25), (3, 645214970407, 97544462180968, 31), (3, 28279657, 4261089536, 33), (3, 876669367, 132226934664, 33), (3, 27176750377, 4099168133632, 33), (3, 842479261687, 127074345301640, 33)] (sk_cons near101 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 sk_nil))))))))) 4 912247 133159048 21 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 4 17332693 2530022880 21 NB :=
  (chkN_sound [] sk_nil 4 17332693 2530022880 21 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 3 7574386841 1153690456512 25 NB :=
  (chkN_sound [] sk_nil 3 7574386841 1153690456512 25 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 3 174210897343 26582950935464 25 NB :=
  (chkN_sound [] sk_nil 3 174210897343 26582950935464 25 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 4 329321167 48070435688 21 NB :=
  (chkN_sound [(3, 7574386841, 1153690456512, 25), (3, 174210897343, 26582950935464, 25)] (sk_cons near125 (sk_cons near126 sk_nil)) 4 329321167 48070435688 21 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 3 5262222927493 795517641043840 31 NB :=
  (chkN_sound [] sk_nil 3 5262222927493 795517641043840 31 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 3 193970167363 29226824929280 33 NB :=
  (chkN_sound [] sk_nil 3 193970167363 29226824929280 33 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 3 6013075188253 906944911086720 33 NB :=
  (chkN_sound [] sk_nil 3 6013075188253 906944911086720 33 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 3 186405330835843 28116205581967360 33 NB :=
  (chkN_sound [] sk_nil 3 186405330835843 28116205581967360 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 4 6257102173 913338279040 21 NB :=
  (good_split (chkN_sound [(3, 5262222927493, 795517641043840, 31), (3, 193970167363, 29226824929280, 33), (3, 6013075188253, 906944911086720, 33), (3, 186405330835843, 28116205581967360, 33)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 sk_nil)))) 4 6257102173 913338279040 21 37 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 6257102173 913338279040 37 NB (by decide +kernel) rfl (by decide)))

private theorem near133 : Good 4 118884941287 17353427302728 21 NB :=
  (chkN_sound [] sk_nil 4 118884941287 17353427302728 21 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 4 2258813884453 329715118752800 21 NB :=
  (chkN_sound [] sk_nil 4 2258813884453 329715118752800 21 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 4 42917463804607 6264587256304168 21 NB :=
  (chkN_sound [] sk_nil 4 42917463804607 6264587256304168 21 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 4 161 23232 25 NB :=
  (chkN_sound [] sk_nil 4 161 23232 25 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 4 3703 535304 25 NB :=
  (chkN_sound [] sk_nil 4 3703 535304 25 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 4 85169 12312960 25 NB :=
  (chkN_sound [] sk_nil 4 85169 12312960 25 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 4 1958887 283199048 25 NB :=
  (chkN_sound [] sk_nil 4 1958887 283199048 25 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 4 1036251223 149812319624 25 NB :=
  (chkN_sound [] sk_nil 4 1036251223 149812319624 25 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 4 23833778129 3445683352320 25 NB :=
  (chkN_sound [] sk_nil 4 23833778129 3445683352320 25 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 4 548176896967 79250717104328 25 NB :=
  (chkN_sound [] sk_nil 4 548176896967 79250717104328 25 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 4 12608068630241 1822766493400512 25 NB :=
  (chkN_sound [] sk_nil 4 12608068630241 1822766493400512 25 NB (by decide +kernel) rfl (by decide))

private def Seed (p b : ℕ) : Prop :=
  let u := 7 * p ^ b
  let s := 968 * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p b u s : ℕ} (hu : 7 * p ^ b = u)
    (hs : 968 * sigmaPE p b = s) (hinv : 143 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds19 {b : ℕ} (hb : 1 ≤ b) (h : 81 * (7 * 19 ^ b) * 21 ^ 4 < NB) : Seed 19 b := by
  have hb' : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 * 19 ^ 11) * 21 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 133) (s := 19360) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near43 (by decide +kernel)
  · exact seed_of_checks (u := 2527) (s := 368808) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near58 (by decide +kernel)
  · exact seed_of_checks (u := 48013) (s := 7008320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near99 (by decide +kernel)
  · exact seed_of_checks (u := 912247) (s := 133159048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near123 (by decide +kernel)
  · exact seed_of_checks (u := 17332693) (s := 2530022880) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near124 (by decide +kernel)
  · exact seed_of_checks (u := 329321167) (s := 48070435688) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near127 (by decide +kernel)
  · exact seed_of_checks (u := 6257102173) (s := 913338279040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near132 (by decide +kernel)
  · exact seed_of_checks (u := 118884941287) (s := 17353427302728) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near133 (by decide +kernel)
  · exact seed_of_checks (u := 2258813884453) (s := 329715118752800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near134 (by decide +kernel)
  · exact seed_of_checks (u := 42917463804607) (s := 6264587256304168) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near135 (by decide +kernel)

private lemma seeds23 {b : ℕ} (hb : 1 ≤ b) (h : 81 * (7 * 23 ^ b) * 25 ^ 4 < NB) : Seed 23 b := by
  have hb' : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 81 * (7 * 23 ^ 10) * 25 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 161) (s := 23232) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near136 (by decide +kernel)
  · exact seed_of_checks (u := 3703) (s := 535304) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near137 (by decide +kernel)
  · exact seed_of_checks (u := 85169) (s := 12312960) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near138 (by decide +kernel)
  · exact seed_of_checks (u := 1958887) (s := 283199048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near139 (by decide +kernel)
  · exact seed_of_checks (u := 45054401) (s := 6513579072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 1036251223) (s := 149812319624) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near140 (by decide +kernel)
  · exact seed_of_checks (u := 23833778129) (s := 3445683352320) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near141 (by decide +kernel)
  · exact seed_of_checks (u := 548176896967) (s := 79250717104328) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near142 (by decide +kernel)
  · exact seed_of_checks (u := 12608068630241) (s := 1822766493400512) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near143 (by decide +kernel)

private lemma nd250 (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 81 * 7 := by
  rw [show 81 * 7 = 3 ^ 4 * 7 ^ 1 by decide]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (567 * p ^ (k+1)))
    (seeds : ∀ {b}, 1 ≤ b → 81 * (7 * p ^ b) * (p+2) ^ 4 < NB → Seed p b)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 81 * ((7 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (81 * ((7 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (81 * ((7 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 * p ^ b := by
    have h := pow_ge_self (q := p) hp.pos hb
    omega
  have hbase : 567 ∣ 81 * (7 * p ^ b) := ⟨p ^ b, by ring⟩
  have hcov : Cov (81 * (7 * p ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact hcov_p j
  have hsig : ∑ d ∈ (81 * (7 * p ^ b)).divisors, d = 968 * sigmaPE p b := by
    rw [show 81 * (7 * p ^ b) = 567 * p ^ b by ring, sig_mul_pow hp (nd250 p hp hp17), sig567]
  have small : 81 * (7 * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 81 * (7 * p ^ b) * (p+2) ^ 4 =
      81 * (7 * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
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
    (hW : (81 * (7 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h31 : 31 ≤ q1 := by omega
  have h37 : 37 ≤ q2 := prime_gap hp2 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q3 := prime_gap hp3 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q4 := by omega
  have s0 : ∑ d ∈ (81 * 7).divisors, d = 968 := sig567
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
  have hprod := Nat.mul_le_mul_left 968 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (968 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 50803200 ≤ (2 * (81 * (7 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 50803200 := by
    calc (968 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 50803200 =
          968 * ((sigmaPE q0 e0 * (29 - 1)) * (sigmaPE q1 e1 * (31 - 1)) * (sigmaPE q2 e2 * (37 - 1)) * (sigmaPE q3 e3 * (41 - 1)) * (sigmaPE q4 e4 * (43 - 1))) := by norm_num; ring
      _ ≤ 968 * ((q0 ^ e0 * 29) * (q1 ^ e1 * 31) * (q2 ^ e2 * 37) * (q3 ^ e3 * 41) * (q4 ^ e4 * 43)) := hprod
      _ = (968 * 58642669) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (1134 * 50803200) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (81 * (7 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 50803200 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 81 * (7 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro first17 sevenLarge threeLarge xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨hp3, rfl, he, _⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  change 4 ≤ e at he
  change 1 ≤ a at ha
  by_cases he5 : 5 ≤ e
  · exact threeLarge [(3,e),(7,a)] ys
      ⟨.cons ⟨hp3, rfl, he5, by simp⟩ (.cons ⟨hp7, rfl, ha, by simp⟩ .nil), hys, hlen⟩ hpair
  have h4 : e = 4 := by omega
  subst e
  by_cases ha2 : 2 ≤ a
  · exact sevenLarge [(3,4),(7,a)] ys
      ⟨.cons ⟨hp3, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp7, rfl, ha2, by simp⟩ .nil), hys, hlen⟩ hpair
  have h1 : a = 1 := by omega
  subst a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  by_cases low : p = 17
  · subst p
    exact first17 [(3,4),(7,1),(17,b)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)]
      ⟨.cons ⟨hp3, rfl, le_rfl, fun _ => rfl⟩
         (.cons ⟨hp7, rfl, le_rfl, fun _ => rfl⟩
           (.cons ⟨hp, rfl, hb, by simp⟩ .nil)), rest, rfl⟩ hpair hn hW hdef
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 81 * (7 * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp29 : 29 ≤ p
  · exact FivePrimes.bound29 hp hq1 hq2 hq3 hq4 hp29 h01 h12 h23 h34 hW
  have hcases : p = 19 ∨ p = 23 := by
    interval_cases p <;> first | contradiction | decide | norm_num at hp
  rcases hcases with rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
