import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
The first free prime is ≤29, by the geometric upper bound for 31,37,41,43,47.
Use the premise for 19. For 17, 23 and 29, prove interval coverage with margin
46 by lifting from the first power. Check its four later lifts, and separately
exclude the ten exceptional excesses of 250047 below 46. The size constraint
leaves 21 first prime powers. All checks are reduced by the kernel.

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


private lemma sig250047 : ∑ d ∈ Nat.divisors 250047, d = 437200 := by
  rw [show (250047 : ℕ) = 3 ^ 6 * 7 ^ 3 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 250047 % d = 0 ∧ d < 250047) {N : ℕ}
    (hN : 250047 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (250047 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 250047 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sub250047 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 250047) : R ⊆ Nat.divisors 250047 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [1416933, 607257, 472311, 250047, 202419, 157437, 86751, 83349, 67473, 52479, 35721, 28917, 27783, 22491, 17493, 12393, 11907, 9639, 9261, 7497, 5831, 5103, 4131, 3969, 3213, 3087, 2499, 1701, 1377, 1323, 1071, 1029, 833, 729, 567, 459, 441, 357, 343, 243, 189, 153, 147, 119, 81, 63, 51, 49, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (4250799 % d) 0 && Nat.blt d 4250799) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 3618755 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 3618755 → ∃ T ⊆ (4250799 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (4250799 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (4250799 : ℕ).properDivisors, d = 3618801 := by
  have h := propsum (N := 250047 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig250047,
    show sigmaPE 17 1 = 18 by rfl, show 250047 * 17 ^ 1 = 4250799 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 437200 * 18 = 3618801 + 4250799))

private lemma cov_base17 : Cov 4250799 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 250047, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub250047 (by decide), by decide⟩
  · exact ⟨{1}, sub250047 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub250047 (by decide), by decide⟩
  · exact ⟨{3}, sub250047 (by decide), by decide⟩
  · exact ⟨{21}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub250047 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub250047 (by decide), by decide⟩
  · exact ⟨{7}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub250047 (by decide), by decide⟩
  · exact ⟨{9}, sub250047 (by decide), by decide⟩
  · exact ⟨{27}, sub250047 (by decide), by decide⟩
  · exact ⟨{147}, sub250047 (by decide), by decide⟩
  · exact ⟨{63}, sub250047 (by decide), by decide⟩
  · exact ⟨{81}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub250047 (by decide), by decide⟩
  · exact ⟨{49}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub250047 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (250047 * 17 ^ (k + 1))
  | 0 => by
    rw [show 250047 * 17 ^ (0 + 1) = 4250799 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 4250799) (N := 250047 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig250047]
      omega


private def baseL23 : List ℕ := [1917027, 821583, 639009, 273861, 250047, 213003, 117369, 91287, 83349, 71001, 39123, 35721, 30429, 27783, 23667, 16767, 13041, 11907, 10143, 9261, 7889, 5589, 5103, 4347, 3969, 3381, 3087, 1863, 1701, 1449, 1323, 1127, 1029, 729, 621, 567, 483, 441, 343, 243, 207, 189, 161, 147, 81, 69, 63, 49, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (5751081 % d) 0 && Nat.blt d 5751081) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 4741673 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 4741673 → ∃ T ⊆ (5751081 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (5751081 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (5751081 : ℕ).properDivisors, d = 4741719 := by
  have h := propsum (N := 250047 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig250047,
    show sigmaPE 23 1 = 24 by rfl, show 250047 * 23 ^ 1 = 5751081 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 437200 * 24 = 4741719 + 5751081))

private lemma cov_base23 : Cov 5751081 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 250047, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub250047 (by decide), by decide⟩
  · exact ⟨{1}, sub250047 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub250047 (by decide), by decide⟩
  · exact ⟨{3}, sub250047 (by decide), by decide⟩
  · exact ⟨{27}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub250047 (by decide), by decide⟩
  · exact ⟨{3, 49}, sub250047 (by decide), by decide⟩
  · exact ⟨{7}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub250047 (by decide), by decide⟩
  · exact ⟨{9}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub250047 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub250047 (by decide), by decide⟩
  · exact ⟨{81}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub250047 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub250047 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub250047 (by decide), by decide⟩
  · exact ⟨{63}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub250047 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub250047 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub250047 (by decide), by decide⟩
  · exact ⟨{21}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub250047 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (250047 * 23 ^ (k + 1))
  | 0 => by
    rw [show 250047 * 23 ^ (0 + 1) = 5751081 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 5751081) (N := 250047 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig250047]
      omega


private def baseL29 : List ℕ := [2417121, 1035909, 805707, 345303, 268569, 250047, 147987, 115101, 89523, 83349, 49329, 38367, 35721, 29841, 27783, 21141, 16443, 12789, 11907, 9947, 9261, 7047, 5481, 5103, 4263, 3969, 3087, 2349, 1827, 1701, 1421, 1323, 1029, 783, 729, 609, 567, 441, 343, 261, 243, 203, 189, 147, 87, 81, 63, 49, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (7251363 % d) 0 && Nat.blt d 7251363) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 5864591 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 5864591 → ∃ T ⊆ (7251363 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (7251363 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (7251363 : ℕ).properDivisors, d = 5864637 := by
  have h := propsum (N := 250047 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig250047,
    show sigmaPE 29 1 = 30 by rfl, show 250047 * 29 ^ 1 = 7251363 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 437200 * 30 = 5864637 + 7251363))

private lemma cov_base29 : Cov 7251363 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 250047, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub250047 (by decide), by decide⟩
  · exact ⟨{1}, sub250047 (by decide), by decide⟩
  · exact ⟨{147}, sub250047 (by decide), by decide⟩
  · exact ⟨{3}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub250047 (by decide), by decide⟩
  · exact ⟨{63}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub250047 (by decide), by decide⟩
  · exact ⟨{7}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub250047 (by decide), by decide⟩
  · exact ⟨{9}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub250047 (by decide), by decide⟩
  · exact ⟨{9, 147}, sub250047 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub250047 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub250047 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub250047 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub250047 (by decide), by decide⟩
  · exact ⟨{27, 49}, sub250047 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub250047 (by decide), by decide⟩
  · exact ⟨{49}, sub250047 (by decide), by decide⟩
  · exact ⟨{21}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub250047 (by decide), by decide⟩
  · exact ⟨{81}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub250047 (by decide), by decide⟩
  · exact ⟨{49, 63}, sub250047 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub250047 (by decide), by decide⟩
  · exact ⟨{27}, sub250047 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub250047 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (250047 * 29 ^ (k + 1))
  | 0 => by
    rw [show 250047 * 29 ^ (0 + 1) = 7251363 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 7251363) (N := 250047 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig250047]
      omega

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
    (hcov0 : Cov (729 * u0)) (h250047 : 250047 ∣ 729 * u0)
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
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h250047 hdvd1) (by omega) _ hsm (by omega) hDs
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



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 186236309 271186416000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 186236309 271186416000 43 1183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 186236309 271186416000 1183 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 313063235429 455870975760000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 313063235429 455870975760000 43 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 313063235429 455870975760000 1323 NB (by decide +kernel) rfl (by decide)))

private theorem near2 : Good 2 4763927 6925248000 45 NB :=
  (chkN_sound [] sk_nil 2 4763927 6925248000 45 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 8808501023 12811708800000 45 NB :=
  (chkN_sound [] sk_nil 2 8808501023 12811708800000 45 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 378765543989 550903635792000 45 NB :=
  (chkN_sound [] sk_nil 2 378765543989 550903635792000 45 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 385656509 557325072000 61 NB :=
  (chkN_sound [] sk_nil 2 385656509 557325072000 61 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 1342470307829 1940058019152000 61 NB :=
  (chkN_sound [] sk_nil 2 1342470307829 1940058019152000 61 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 6758129 9758304000 63 NB :=
  (chkN_sound [] sk_nil 2 6758129 9758304000 63 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 25146998009 36320407488000 63 NB :=
  (chkN_sound [] sk_nil 2 25146998009 36320407488000 63 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 1533966878549 2215545014160000 63 NB :=
  (chkN_sound [] sk_nil 2 1533966878549 2215545014160000 63 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 54623297771 78595269120000 81 NB :=
  (chkN_sound [] sk_nil 2 54623297771 78595269120000 81 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 4315240523909 6209026417872000 81 NB :=
  (chkN_sound [] sk_nil 2 4315240523909 6209026417872000 81 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 5257859925269 7560652252752000 85 NB :=
  (chkN_sound [] sk_nil 2 5257859925269 7560652252752000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 3 110789 157392000 21 NB :=
  (good_split (chkN_sound [(2, 186236309, 271186416000, 43), (2, 313063235429, 455870975760000, 43), (2, 4763927, 6925248000, 45), (2, 8808501023, 12811708800000, 45), (2, 378765543989, 550903635792000, 45), (2, 385656509, 557325072000, 61), (2, 1342470307829, 1940058019152000, 61), (2, 6758129, 9758304000, 63), (2, 25146998009, 36320407488000, 63), (2, 1533966878549, 2215545014160000, 63)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 110789 157392000 21 63 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 54623297771, 78595269120000, 81), (2, 4315240523909, 6209026417872000, 81), (2, 5257859925269, 7560652252752000, 85)] (sk_cons near10 (sk_cons near11 (sk_cons near12 sk_nil))) 3 110789 157392000 63 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 110789 157392000 89 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 2 1719777647 2506939776000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 1719777647 2506939776000 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1719777647 2506939776000 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1719777647 2506939776000 3485 5133 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1719777647 2506939776000 5133 6069 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1719777647 2506939776000 6069 6999 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1719777647 2506939776000 6999 7941 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1719777647 2506939776000 7941 8889 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1719777647 2506939776000 8889 9841 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1719777647 2506939776000 9841 NB (by decide +kernel) rfl (by decide))))))))))

private theorem near15 : Good 2 88348577261 128594615328000 49 NB :=
  (chkN_sound [] sk_nil 2 88348577261 128594615328000 49 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 2919622517 4216216896000 75 NB :=
  (chkN_sound [] sk_nil 2 2919622517 4216216896000 75 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 15558668393093 22472436055680000 75 NB :=
  (chkN_sound [] sk_nil 2 15558668393093 22472436055680000 75 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 3159591491 4558072320000 81 NB :=
  (chkN_sound [] sk_nil 2 3159591491 4558072320000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near19 : Good 3 39994829 56975904000 21 NB :=
  (good_split (chkN_sound [(2, 1719777647, 2506939776000, 45), (2, 88348577261, 128594615328000, 49), (2, 2919622517, 4216216896000, 75), (2, 15558668393093, 22472436055680000, 75), (2, 3159591491, 4558072320000, 81)] (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 sk_nil))))) 3 39994829 56975904000 21 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39994829 56975904000 85 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 2 32675775293 47632202006400 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 32675775293 47632202006400 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32675775293 47632202006400 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32675775293 47632202006400 3485 5205 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 32675775293 47632202006400 5205 6153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 32675775293 47632202006400 6153 NB (by decide +kernel) rfl (by decide))))))

private theorem near21 : Good 2 1678622967959 2443315452919200 49 NB :=
  (chkN_sound [] sk_nil 2 1678622967959 2443315452919200 49 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 6019181769671 8672308415301600 91 NB :=
  (chkN_sound [] sk_nil 2 6019181769671 8672308415301600 91 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 78269880353 112585204742400 105 NB :=
  (chkN_sound [] sk_nil 2 78269880353 112585204742400 105 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 82829290859 119080505016000 111 NB :=
  (chkN_sound [] sk_nil 2 82829290859 119080505016000 111 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 9703185458519 13946492237464800 115 NB :=
  (chkN_sound [] sk_nil 2 9703185458519 13946492237464800 115 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 3 759901751 1082550045600 21 NB :=
  (chkN_sound [(2, 32675775293, 47632202006400, 45), (2, 1678622967959, 2443315452919200, 49), (2, 6019181769671, 8672308415301600, 91), (2, 78269880353, 112585204742400, 105), (2, 82829290859, 119080505016000, 111), (2, 9703185458519, 13946492237464800, 115)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 sk_nil)))))) 3 759901751 1082550045600 21 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 3 274324532111 390800723853600 21 NB :=
  (chkN_sound [] sk_nil 3 274324532111 390800723853600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 2 50584339001 73674817459200 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 50584339001 73674817459200 33 1393 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 50584339001 73674817459200 1393 NB (by decide +kernel) rfl (by decide)))

private theorem near29 : Good 2 5680131743951 8152579019469600 61 NB :=
  (chkN_sound [] sk_nil 2 5680131743951 8152579019469600 61 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 99536925131 142744958827200 63 NB :=
  (chkN_sound [] sk_nil 2 99536925131 142744958827200 63 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 119117959583 170373015374400 75 NB :=
  (chkN_sound [] sk_nil 2 119117959583 170373015374400 75 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 128908476809 184187043648000 81 NB :=
  (chkN_sound [] sk_nil 2 128908476809 184187043648000 81 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 11241145528319 16054203191968800 85 NB :=
  (chkN_sound [] sk_nil 2 11241145528319 16054203191968800 85 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 12925114491191 18444030083301600 91 NB :=
  (chkN_sound [] sk_nil 2 12925114491191 18444030083301600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 3 1631752871 2302338045600 25 NB :=
  (good_split (chkN_sound [(2, 50584339001, 73674817459200, 33), (2, 5680131743951, 8152579019469600, 61), (2, 99536925131, 142744958827200, 63), (2, 119117959583, 170373015374400, 75), (2, 128908476809, 184187043648000, 81), (2, 11241145528319, 16054203191968800, 85), (2, 12925114491191, 18444030083301600, 91)] (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 sk_nil))))))) 3 1631752871 2302338045600 25 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1631752871 2302338045600 91 NB (by decide +kernel) rfl (by decide)))

private theorem near36 : Good 3 863197268759 1217937014992800 25 NB :=
  (chkN_sound [] sk_nil 3 863197268759 1217937014992800 25 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 8243407151 11810168416800 43 NB :=
  (chkN_sound [] sk_nil 2 8243407151 11810168416800 43 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 13857167420831 19853180994348000 43 NB :=
  (chkN_sound [] sk_nil 2 13857167420831 19853180994348000 43 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 210866453 301594550400 45 NB :=
  (chkN_sound [] sk_nil 2 210866453 301594550400 45 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 389892071597 557949918240000 45 NB :=
  (chkN_sound [] sk_nil 2 389892071597 557949918240000 45 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 16765359078671 23991853338741600 45 NB :=
  (chkN_sound [] sk_nil 2 16765359078671 23991853338741600 45 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 10832651039 15470429551200 49 NB :=
  (chkN_sound [] sk_nil 2 10832651039 15470429551200 49 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 23929326145151 34174507890837600 49 NB :=
  (chkN_sound [] sk_nil 2 23929326145151 34174507890837600 49 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 38693900951951 55124773334373600 55 NB :=
  (chkN_sound [] sk_nil 2 38693900951951 55124773334373600 55 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 17070374951 24271506885600 61 NB :=
  (chkN_sound [] sk_nil 2 17070374951 24271506885600 61 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 59421975204431 84489526734069600 61 NB :=
  (chkN_sound [] sk_nil 2 59421975204431 84489526734069600 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 3 4903871 6854421600 31 NB :=
  (good_split (chkN_sound [(2, 8243407151, 11810168416800, 43), (2, 13857167420831, 19853180994348000, 43), (2, 210866453, 301594550400, 45), (2, 389892071597, 557949918240000, 45), (2, 16765359078671, 23991853338741600, 45), (2, 10832651039, 15470429551200, 49), (2, 23929326145151, 34174507890837600, 49), (2, 38693900951951, 55124773334373600, 55), (2, 17070374951, 24271506885600, 61), (2, 59421975204431, 84489526734069600, 61)] (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 sk_nil)))))))))) 3 4903871 6854421600 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4903871 6854421600 61 NB (by decide +kernel) rfl (by decide)))

private theorem near48 : Good 3 4124155511 5764804653600 31 NB :=
  (chkN_sound [] sk_nil 3 4124155511 5764804653600 31 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 399301049 568373990400 49 NB :=
  (chkN_sound [] sk_nil 2 399301049 568373990400 49 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 3 180761 251827200 33 NB :=
  (chkN_sound [(2, 399301049, 568373990400, 49)] (sk_cons near49 sk_nil) 3 180761 251827200 33 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 3 215747 299044800 39 NB :=
  (chkN_sound [] sk_nil 3 215747 299044800 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 4 5831 7869600 19 NB :=
  (good_split (chkN_sound [(3, 110789, 157392000, 21), (3, 39994829, 56975904000, 21), (3, 759901751, 1082550045600, 21), (3, 274324532111, 390800723853600, 21), (3, 1631752871, 2302338045600, 25), (3, 863197268759, 1217937014992800, 25), (3, 4903871, 6854421600, 31), (3, 4124155511, 5764804653600, 31), (3, 180761, 251827200, 33), (3, 215747, 299044800, 39)] (sk_cons near13 (sk_cons near19 (sk_cons near26 (sk_cons near27 (sk_cons near35 (sk_cons near36 (sk_cons near47 (sk_cons near48 (sk_cons near50 (sk_cons near51 sk_nil)))))))))) 4 5831 7869600 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 5831 7869600 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near53 : Good 2 88520411 128851584000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 88520411 128851584000 49 881 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 88520411 128851584000 881 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near54 : Good 2 4160459317 6058708856000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 4160459317 6058708856000 49 1193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4160459317 6058708856000 1193 NB (by decide +kernel) rfl (by decide)))

private theorem near55 : Good 2 5290507117 7685460104000 55 NB :=
  (chkN_sound [] sk_nil 2 5290507117 7685460104000 55 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 111121367 161064480000 61 NB :=
  (chkN_sound [] sk_nil 2 111121367 161064480000 61 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 6556160653 9505488728000 61 NB :=
  (chkN_sound [] sk_nil 2 6556160653 9505488728000 61 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 114888193 166433296000 63 NB :=
  (chkN_sound [] sk_nil 2 114888193 166433296000 63 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 7008179773 10155115464000 63 NB :=
  (chkN_sound [] sk_nil 2 7008179773 10155115464000 63 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 427498966153 619464727712000 63 NB :=
  (chkN_sound [] sk_nil 2 427498966153 619464727712000 63 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 26077436935333 37787351074840000 63 NB :=
  (chkN_sound [] sk_nil 2 26077436935333 37787351074840000 63 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 37952883255973 54913433871928000 69 NB :=
  (chkN_sound [] sk_nil 2 37952883255973 54913433871928000 69 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 137489149 198646192000 75 NB :=
  (chkN_sound [] sk_nil 2 137489149 198646192000 75 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 10036707877 14503856424000 75 NB :=
  (chkN_sound [] sk_nil 2 10036707877 14503856424000 75 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 732679675021 1058784203360000 75 NB :=
  (chkN_sound [] sk_nil 2 732679675021 1058784203360000 75 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 148789627 214752640000 81 NB :=
  (chkN_sound [] sk_nil 2 148789627 214752640000 81 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 928596062107 1340485978880000 81 NB :=
  (chkN_sound [] sk_nil 2 928596062107 1340485978880000 81 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 156323279 225490272000 85 NB :=
  (chkN_sound [] sk_nil 2 156323279 225490272000 85 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 1076911069031 1553627974080000 85 NB :=
  (chkN_sound [] sk_nil 2 1076911069031 1553627974080000 85 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 89383618729573 128951124533048000 85 NB :=
  (chkN_sound [] sk_nil 2 89383618729573 128951124533048000 85 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 167623757 241596720000 91 NB :=
  (chkN_sound [] sk_nil 2 167623757 241596720000 91 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 14918514373 21504792488000 91 NB :=
  (chkN_sound [] sk_nil 2 14918514373 21504792488000 91 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 118169552348533 170339702894168000 91 NB :=
  (chkN_sound [] sk_nil 2 118169552348533 170339702894168000 91 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 24049300597 34583228264000 115 NB :=
  (chkN_sound [] sk_nil 2 24049300597 34583228264000 115 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 239193451 343604224000 129 NB :=
  (chkN_sound [] sk_nil 2 239193451 343604224000 129 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 3857951171179 5542336133120000 129 NB :=
  (chkN_sound [] sk_nil 2 3857951171179 5542336133120000 129 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 4234083814583 6081214932672000 133 NB :=
  (chkN_sound [] sk_nil 2 4234083814583 6081214932672000 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near78 : Good 3 1883413 2684408000 21 NB :=
  (good_split (chkN_sound [(2, 88520411, 128851584000, 49), (2, 4160459317, 6058708856000, 49), (2, 5290507117, 7685460104000, 55), (2, 111121367, 161064480000, 61), (2, 6556160653, 9505488728000, 61), (2, 114888193, 166433296000, 63), (2, 7008179773, 10155115464000, 63), (2, 427498966153, 619464727712000, 63), (2, 26077436935333, 37787351074840000, 63), (2, 37952883255973, 54913433871928000, 69)] (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 sk_nil)))))))))) 3 1883413 2684408000 21 69 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 137489149, 198646192000, 75), (2, 10036707877, 14503856424000, 75), (2, 732679675021, 1058784203360000, 75), (2, 148789627, 214752640000, 81), (2, 928596062107, 1340485978880000, 81), (2, 156323279, 225490272000, 85), (2, 1076911069031, 1553627974080000, 85), (2, 89383618729573, 128951124533048000, 85), (2, 167623757, 241596720000, 91), (2, 14918514373, 21504792488000, 91), (2, 118169552348533, 170339702894168000, 91)] (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 sk_nil))))))))))) 3 1883413 2684408000 69 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 24049300597, 34583228264000, 115), (2, 239193451, 343604224000, 129), (2, 3857951171179, 5542336133120000, 129), (2, 4234083814583, 6081214932672000, 133)] (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 sk_nil)))) 3 1883413 2684408000 91 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 2 100519635223 146408014981200 55 NB :=
  (good_split (chkN_sound [] sk_nil 2 100519635223 146408014981200 55 1403 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 100519635223 146408014981200 1403 NB (by decide +kernel) rfl (by decide)))

private theorem near80 : Good 2 2111305973 3068278344000 61 NB :=
  (chkN_sound [] sk_nil 2 2111305973 3068278344000 61 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 124567052407 181079560268400 61 NB :=
  (chkN_sound [] sk_nil 2 124567052407 181079560268400 61 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 2182875667 3170554288800 63 NB :=
  (chkN_sound [] sk_nil 2 2182875667 3170554288800 63 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 8122480356907 11800803062913600 63 NB :=
  (chkN_sound [] sk_nil 2 8122480356907 11800803062913600 63 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 180391413727 261468452881200 73 NB :=
  (chkN_sound [] sk_nil 2 180391413727 261468452881200 73 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 2612293831 3784209957600 75 NB :=
  (chkN_sound [] sk_nil 2 2612293831 3784209957600 75 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 13920913825399 20169839074008000 75 NB :=
  (chkN_sound [] sk_nil 2 13920913825399 20169839074008000 75 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 2827002913 4091037792000 81 NB :=
  (chkN_sound [] sk_nil 2 2827002913 4091037792000 81 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 17643325180033 25536257897664000 81 NB :=
  (chkN_sound [] sk_nil 2 17643325180033 25536257897664000 81 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 409700713303 591001547026800 109 NB :=
  (chkN_sound [] sk_nil 2 409700713303 591001547026800 109 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 3900548323 5625176964000 111 NB :=
  (chkN_sound [] sk_nil 2 3900548323 5625176964000 111 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 46342414625563 66838352686248000 111 NB :=
  (chkN_sound [] sk_nil 2 46342414625563 66838352686248000 111 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 456936711343 658810498429200 115 NB :=
  (chkN_sound [] sk_nil 2 456936711343 658810498429200 115 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 614103759367 884328956713200 133 NB :=
  (chkN_sound [] sk_nil 2 614103759367 884328956713200 133 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 4902524039 7057040191200 139 NB :=
  (chkN_sound [] sk_nil 2 4902524039 7057040191200 139 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 671645793343 966865644166800 139 NB :=
  (chkN_sound [] sk_nil 2 671645793343 966865644166800 139 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 4974093733 7159316136000 141 NB :=
  (chkN_sound [] sk_nil 2 4974093733 7159316136000 141 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 691399028887 995196080876400 141 NB :=
  (chkN_sound [] sk_nil 2 691399028887 995196080876400 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 3 35784847 51137972400 21 NB :=
  (good_split (chkN_sound [(2, 100519635223, 146408014981200, 55), (2, 2111305973, 3068278344000, 61), (2, 124567052407, 181079560268400, 61), (2, 2182875667, 3170554288800, 63), (2, 8122480356907, 11800803062913600, 63), (2, 180391413727, 261468452881200, 73), (2, 2612293831, 3784209957600, 75), (2, 13920913825399, 20169839074008000, 75), (2, 2827002913, 4091037792000, 81), (2, 17643325180033, 25536257897664000, 81)] (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 sk_nil)))))))))) 3 35784847 51137972400 21 81 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 409700713303, 591001547026800, 109), (2, 3900548323, 5625176964000, 111), (2, 46342414625563, 66838352686248000, 111), (2, 456936711343, 658810498429200, 115), (2, 614103759367, 884328956713200, 133), (2, 4902524039, 7057040191200, 139), (2, 671645793343, 966865644166800, 139), (2, 4974093733, 7159316136000, 141), (2, 691399028887, 995196080876400, 141)] (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 sk_nil))))))))) 3 35784847 51137972400 81 147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35784847 51137972400 147 NB (by decide +kernel) rfl (by decide))))

private theorem near99 : Good 2 40114813487 58305341760000 61 NB :=
  (chkN_sound [] sk_nil 2 40114813487 58305341760000 61 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 2366773995733 3440986919536000 61 NB :=
  (chkN_sound [] sk_nil 2 2366773995733 3440986919536000 61 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 41474637673 60248853152000 63 NB :=
  (chkN_sound [] sk_nil 2 41474637673 60248853152000 63 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 2529952898053 3676151797968000 63 NB :=
  (chkN_sound [] sk_nil 2 2529952898053 3676151797968000 63 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 3427436860813 4968586873648000 73 NB :=
  (chkN_sound [] sk_nil 2 3427436860813 4968586873648000 73 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 49633582789 71909921504000 75 NB :=
  (chkN_sound [] sk_nil 2 49633582789 71909921504000 75 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 3623251543597 5250396025488000 75 NB :=
  (chkN_sound [] sk_nil 2 3623251543597 5250396025488000 75 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 53713055347 77740455680000 81 NB :=
  (chkN_sound [] sk_nil 2 53713055347 77740455680000 81 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 56432703719 81627478464000 85 NB :=
  (chkN_sound [] sk_nil 2 56432703719 81627478464000 85 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 5385583688653 7784734880656000 91 NB :=
  (chkN_sound [] sk_nil 2 5385583688653 7784734880656000 91 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 8078035576933 11652322550736000 111 NB :=
  (chkN_sound [] sk_nil 2 8078035576933 11652322550736000 111 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 8681797515517 12519128631568000 115 NB :=
  (chkN_sound [] sk_nil 2 8681797515517 12519128631568000 115 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 86348835811 124384729088000 129 NB :=
  (chkN_sound [] sk_nil 2 86348835811 124384729088000 129 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 10966302147997 15797832349872000 129 NB :=
  (chkN_sound [] sk_nil 2 10966302147997 15797832349872000 129 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 89068484183 128271751872000 133 NB :=
  (chkN_sound [] sk_nil 2 89068484183 128271751872000 133 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 11667971427973 16804571250928000 133 NB :=
  (chkN_sound [] sk_nil 2 11667971427973 16804571250928000 133 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 93147956741 134102286048000 139 NB :=
  (chkN_sound [] sk_nil 2 93147956741 134102286048000 139 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 12761270073517 18372984944272000 139 NB :=
  (chkN_sound [] sk_nil 2 12761270073517 18372984944272000 139 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 94507780927 136045797440000 141 NB :=
  (chkN_sound [] sk_nil 2 94507780927 136045797440000 141 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 13136581548853 18911337599856000 141 NB :=
  (chkN_sound [] sk_nil 2 13136581548853 18911337599856000 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near119 : Good 3 679912093 971755696000 21 NB :=
  (good_split (chkN_sound [(2, 40114813487, 58305341760000, 61), (2, 2366773995733, 3440986919536000, 61), (2, 41474637673, 60248853152000, 63), (2, 2529952898053, 3676151797968000, 63), (2, 3427436860813, 4968586873648000, 73), (2, 49633582789, 71909921504000, 75), (2, 3623251543597, 5250396025488000, 75), (2, 53713055347, 77740455680000, 81), (2, 56432703719, 81627478464000, 85), (2, 5385583688653, 7784734880656000, 91)] (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 sk_nil)))))))))) 3 679912093 971755696000 21 91 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 8078035576933, 11652322550736000, 111), (2, 8681797515517, 12519128631568000, 115), (2, 86348835811, 124384729088000, 129), (2, 10966302147997, 15797832349872000, 129), (2, 89068484183, 128271751872000, 133), (2, 11667971427973, 16804571250928000, 133), (2, 93147956741, 134102286048000, 139), (2, 12761270073517, 18372984944272000, 139), (2, 94507780927, 136045797440000, 141), (2, 13136581548853, 18911337599856000, 141)] (sk_cons near109 (sk_cons near110 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 sk_nil)))))))))) 3 679912093 971755696000 91 141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 679912093 971755696000 141 NB (by decide +kernel) rfl (by decide))))

private theorem near120 : Good 2 762181456253 1107809546664000 61 NB :=
  (chkN_sound [] sk_nil 2 762181456253 1107809546664000 61 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 788018115787 1144736531552800 63 NB :=
  (chkN_sound [] sk_nil 2 788018115787 1144736531552800 63 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 1020548051593 1477079395552000 81 NB :=
  (chkN_sound [] sk_nil 2 1020548051593 1477079395552000 81 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 1072221370661 1550933365329600 85 NB :=
  (chkN_sound [] sk_nil 2 1072221370661 1550933365329600 85 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 102326090084407 147911037972088400 91 NB :=
  (chkN_sound [] sk_nil 2 102326090084407 147911037972088400 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 3 12918329767 18463492444400 21 NB :=
  (good_split (chkN_sound [(2, 762181456253, 1107809546664000, 61), (2, 788018115787, 1144736531552800, 63), (2, 1020548051593, 1477079395552000, 81), (2, 1072221370661, 1550933365329600, 85), (2, 102326090084407, 147911037972088400, 91)] (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 sk_nil))))) 3 12918329767 18463492444400 21 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12918329767 18463492444400 97 NB (by decide +kernel) rfl (by decide)))

private theorem near126 : Good 2 84357077 122409004800 39 NB :=
  (chkN_sound [] sk_nil 2 84357077 122409004800 39 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 3832547201 5550281980800 43 NB :=
  (chkN_sound [] sk_nil 2 3832547201 5550281980800 43 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 6442511844881 9330159303888000 43 NB :=
  (chkN_sound [] sk_nil 2 6442511844881 9330159303888000 43 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 98036603 141736742400 45 NB :=
  (chkN_sound [] sk_nil 2 98036603 141736742400 45 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 4215573929 6097901212800 45 NB :=
  (chkN_sound [] sk_nil 2 4215573929 6097901212800 45 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 181269678947 262212973440000 45 NB :=
  (chkN_sound [] sk_nil 2 181269678947 262212973440000 45 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 7794596194721 11275161079209600 45 NB :=
  (chkN_sound [] sk_nil 2 7794596194721 11275161079209600 45 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 107156287 154621900800 49 NB :=
  (chkN_sound [] sk_nil 2 107156287 154621900800 49 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 5036345489 7270450627200 49 NB :=
  (chkN_sound [] sk_nil 2 5036345489 7270450627200 49 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 11125287185201 16060580057385600 49 NB :=
  (chkN_sound [] sk_nil 2 11125287185201 16060580057385600 49 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 139075181 199719955200 63 NB :=
  (chkN_sound [] sk_nil 2 139075181 199719955200 63 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 8483586041 12186138556800 63 NB :=
  (chkN_sound [] sk_nil 2 8483586041 12186138556800 63 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 517498748501 743357673254400 63 NB :=
  (chkN_sound [] sk_nil 2 517498748501 743357673254400 63 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 31567423658561 45344821289808000 63 NB :=
  (chkN_sound [] sk_nil 2 31567423658561 45344821289808000 63 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 11493081761 16470453724800 73 NB :=
  (chkN_sound [] sk_nil 2 11493081761 16470453724800 73 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 57936625157201 83027789159568000 73 NB :=
  (chkN_sound [] sk_nil 2 57936625157201 83027789159568000 73 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 166434233 238375430400 75 NB :=
  (chkN_sound [] sk_nil 2 166434233 238375430400 75 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 12149699009 17404627708800 75 NB :=
  (chkN_sound [] sk_nil 2 12149699009 17404627708800 75 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 886928027657 1270541044032000 75 NB :=
  (chkN_sound [] sk_nil 2 886928027657 1270541044032000 75 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 64745746018961 92749499435625600 75 NB :=
  (chkN_sound [] sk_nil 2 64745746018961 92749499435625600 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 3 2279921 3221289600 25 NB :=
  (good_split (chkN_sound [(2, 84357077, 122409004800, 39), (2, 3832547201, 5550281980800, 43), (2, 6442511844881, 9330159303888000, 43), (2, 98036603, 141736742400, 45), (2, 4215573929, 6097901212800, 45), (2, 181269678947, 262212973440000, 45), (2, 7794596194721, 11275161079209600, 45), (2, 107156287, 154621900800, 49), (2, 5036345489, 7270450627200, 49), (2, 11125287185201, 16060580057385600, 49)] (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 sk_nil)))))))))) 3 2279921 3221289600 25 49 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 139075181, 199719955200, 63), (2, 8483586041, 12186138556800, 63), (2, 517498748501, 743357673254400, 63), (2, 31567423658561, 45344821289808000, 63), (2, 11493081761, 16470453724800, 73), (2, 57936625157201, 83027789159568000, 73), (2, 166434233, 238375430400, 75), (2, 12149699009, 17404627708800, 75), (2, 886928027657, 1270541044032000, 75), (2, 64745746018961, 92749499435625600, 75)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 sk_nil)))))))))) 3 2279921 3221289600 49 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2279921 3221289600 75 NB (by decide +kernel) rfl (by decide))))

private theorem near147 : Good 2 1940212771 2820507485600 39 NB :=
  (chkN_sound [] sk_nil 2 1940212771 2820507485600 39 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 2656151283499 3864095255272000 39 NB :=
  (chkN_sound [] sk_nil 2 2656151283499 3864095255272000 39 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 96958200367 140505807111600 45 NB :=
  (chkN_sound [] sk_nil 2 96958200367 140505807111600 45 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 4169202615781 6041823929680000 45 NB :=
  (chkN_sound [] sk_nil 2 4169202615781 6041823929680000 45 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 2464594601 3562746297600 49 NB :=
  (chkN_sound [] sk_nil 2 2464594601 3562746297600 49 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 115835946247 167523299868400 49 NB :=
  (chkN_sound [] sk_nil 2 115835946247 167523299868400 49 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 3093852797 4453432872000 61 NB :=
  (chkN_sound [] sk_nil 2 3093852797 4453432872000 61 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 182537315023 262826763329200 61 NB :=
  (chkN_sound [] sk_nil 2 182537315023 262826763329200 61 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 10769701586357 15506853260304000 61 NB :=
  (chkN_sound [] sk_nil 2 10769701586357 15506853260304000 61 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 3198729163 4601880634400 63 NB :=
  (chkN_sound [] sk_nil 2 3198729163 4601880634400 63 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 195122478943 280788942579600 63 NB :=
  (chkN_sound [] sk_nil 2 195122478943 280788942579600 63 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 11902471215523 17128199721236800 63 NB :=
  (chkN_sound [] sk_nil 2 11902471215523 17128199721236800 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 3 52438183 74223881200 25 NB :=
  (good_split (chkN_sound [(2, 1940212771, 2820507485600, 39), (2, 2656151283499, 3864095255272000, 39), (2, 96958200367, 140505807111600, 45), (2, 4169202615781, 6041823929680000, 45), (2, 2464594601, 3562746297600, 49), (2, 115835946247, 167523299868400, 49), (2, 3093852797, 4453432872000, 61), (2, 182537315023, 262826763329200, 61), (2, 10769701586357, 15506853260304000, 61), (2, 3198729163, 4601880634400, 63), (2, 195122478943, 280788942579600, 63), (2, 11902471215523, 17128199721236800, 63)] (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 sk_nil)))))))))))) 3 52438183 74223881200 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 52438183 74223881200 63 NB (by decide +kernel) rfl (by decide)))

private theorem near160 : Good 2 44624893733 64876772544000 39 NB :=
  (chkN_sound [] sk_nil 2 44624893733 64876772544000 39 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 2230038608441 3231887642784000 45 NB :=
  (chkN_sound [] sk_nil 2 2230038608441 3231887642784000 45 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 56685675823 81949607424000 49 NB :=
  (chkN_sound [] sk_nil 2 56685675823 81949607424000 49 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 2664226763681 3853338832416000 49 NB :=
  (chkN_sound [] sk_nil 2 2664226763681 3853338832416000 49 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 71158614331 102437009280000 61 NB :=
  (chkN_sound [] sk_nil 2 71158614331 102437009280000 61 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 4198358245529 6045490831008000 61 NB :=
  (chkN_sound [] sk_nil 2 4198358245529 6045490831008000 61 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 73570770749 105851576256000 63 NB :=
  (chkN_sound [] sk_nil 2 73570770749 105851576256000 63 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 4487817015689 6458653435104000 63 NB :=
  (chkN_sound [] sk_nil 2 4487817015689 6458653435104000 63 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 6079840251569 8729340474144000 73 NB :=
  (chkN_sound [] sk_nil 2 6079840251569 8729340474144000 73 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 88043709257 126338978112000 75 NB :=
  (chkN_sound [] sk_nil 2 88043709257 126338978112000 75 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 6427190775761 9224452685664000 75 NB :=
  (chkN_sound [] sk_nil 2 6427190775761 9224452685664000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 3 1206078209 1707283488000 25 NB :=
  (good_split (chkN_sound [(2, 44624893733, 64876772544000, 39), (2, 2230038608441, 3231887642784000, 45), (2, 56685675823, 81949607424000, 49), (2, 2664226763681, 3853338832416000, 49), (2, 71158614331, 102437009280000, 61), (2, 4198358245529, 6045490831008000, 61), (2, 73570770749, 105851576256000, 63), (2, 4487817015689, 6458653435104000, 63), (2, 6079840251569, 8729340474144000, 73), (2, 88043709257, 126338978112000, 75), (2, 6427190775761, 9224452685664000, 75)] (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 sk_nil))))))))))) 3 1206078209 1707283488000 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1206078209 1707283488000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near172 : Good 2 1026372555859 1492170868887200 39 NB :=
  (chkN_sound [] sk_nil 2 1026372555859 1492170868887200 39 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 1303770543929 1884847413331200 49 NB :=
  (chkN_sound [] sk_nil 2 1303770543929 1884847413331200 49 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 1636648129613 2356059266664000 61 NB :=
  (chkN_sound [] sk_nil 2 1636648129613 2356059266664000 61 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 96562239647167 139046764387620400 61 NB :=
  (chkN_sound [] sk_nil 2 96562239647167 139046764387620400 61 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 1692127727227 2434594575552800 63 NB :=
  (chkN_sound [] sk_nil 2 1692127727227 2434594575552800 63 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 103219791360847 148549536763165200 63 NB :=
  (chkN_sound [] sk_nil 2 103219791360847 148549536763165200 63 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 1969525715297 2827271119996800 73 NB :=
  (chkN_sound [] sk_nil 2 1969525715297 2827271119996800 73 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 139836325786087 200775517174217200 73 NB :=
  (chkN_sound [] sk_nil 2 139836325786087 200775517174217200 73 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 2025005312911 2905806428885600 75 NB :=
  (chkN_sound [] sk_nil 2 2025005312911 2905806428885600 75 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 147825387842503 212163136963093200 75 NB :=
  (chkN_sound [] sk_nil 2 147825387842503 212163136963093200 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 3 27739798807 39267654444400 25 NB :=
  (good_split (chkN_sound [(2, 1026372555859, 1492170868887200, 39), (2, 1303770543929, 1884847413331200, 49), (2, 1636648129613, 2356059266664000, 61), (2, 96562239647167, 139046764387620400, 61), (2, 1692127727227, 2434594575552800, 63), (2, 103219791360847, 148549536763165200, 63), (2, 1969525715297, 2827271119996800, 73), (2, 139836325786087, 200775517174217200, 73), (2, 2025005312911, 2905806428885600, 75), (2, 147825387842503, 212163136963093200, 75)] (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 sk_nil)))))))))) 3 27739798807 39267654444400 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27739798807 39267654444400 75 NB (by decide +kernel) rfl (by decide)))

private theorem near183 : Good 2 85639681253 123955223808000 33 NB :=
  (chkN_sound [] sk_nil 2 85639681253 123955223808000 33 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 106363271 153011256000 39 NB :=
  (chkN_sound [] sk_nil 2 106363271 153011256000 39 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 145611317999 209625420720000 39 NB :=
  (chkN_sound [] sk_nil 2 145611317999 209625420720000 39 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 5387618765963 7756144593252000 39 NB :=
  (chkN_sound [] sk_nil 2 5387618765963 7756144593252000 39 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 4832342123 6937852476000 43 NB :=
  (chkN_sound [] sk_nil 2 4832342123 6937852476000 43 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 8123167108763 11662699129860000 43 NB :=
  (chkN_sound [] sk_nil 2 8123167108763 11662699129860000 43 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 123611369 177170928000 45 NB :=
  (chkN_sound [] sk_nil 2 123611369 177170928000 45 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 5315288867 7622376516000 45 NB :=
  (chkN_sound [] sk_nil 2 5315288867 7622376516000 45 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 228557421281 327766216800000 45 NB :=
  (chkN_sound [] sk_nil 2 228557421281 327766216800000 45 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 9827969115083 14093951349012000 45 NB :=
  (chkN_sound [] sk_nil 2 9827969115083 14093951349012000 45 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 10696695443 15232673196000 63 NB :=
  (chkN_sound [] sk_nil 2 10696695443 15232673196000 63 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 39802403743403 56681026612260000 63 NB :=
  (chkN_sound [] sk_nil 2 39802403743403 56681026612260000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near195 : Good 3 2874683 4026612000 31 NB :=
  (good_split (chkN_sound [(2, 85639681253, 123955223808000, 33), (2, 106363271, 153011256000, 39), (2, 145611317999, 209625420720000, 39), (2, 5387618765963, 7756144593252000, 39), (2, 4832342123, 6937852476000, 43), (2, 8123167108763, 11662699129860000, 43), (2, 123611369, 177170928000, 45), (2, 5315288867, 7622376516000, 45), (2, 228557421281, 327766216800000, 45), (2, 9827969115083, 14093951349012000, 45)] (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 sk_nil)))))))))) 3 2874683 4026612000 31 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10696695443, 15232673196000, 63), (2, 39802403743403, 56681026612260000, 63)] (sk_cons near193 (sk_cons near194 sk_nil)) 3 2874683 4026612000 45 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2874683 4026612000 63 NB (by decide +kernel) rfl (by decide))))

private theorem near196 : Good 2 2483550756337 3598833331225600 33 NB :=
  (chkN_sound [] sk_nil 2 2483550756337 3598833331225600 33 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 3084534859 4442426799200 39 NB :=
  (chkN_sound [] sk_nil 2 3084534859 4442426799200 39 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 114127789783 164486697538800 39 NB :=
  (chkN_sound [] sk_nil 2 114127789783 164486697538800 39 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 4222728221971 6086124714904000 39 NB :=
  (chkN_sound [] sk_nil 2 4222728221971 6086124714904000 39 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 3417998087 4910050672800 43 NB :=
  (chkN_sound [] sk_nil 2 3417998087 4910050672800 43 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 140137921567 201428983553200 43 NB :=
  (chkN_sound [] sk_nil 2 140137921567 201428983553200 43 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 3584729701 5143862609600 45 NB :=
  (chkN_sound [] sk_nil 2 3584729701 5143862609600 45 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 154143377143 221302998181200 45 NB :=
  (chkN_sound [] sk_nil 2 154143377143 221302998181200 45 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 6628165217149 9516145827760000 45 NB :=
  (chkN_sound [] sk_nil 2 6628165217149 9516145827760000 45 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 285011104337407 409194387499648400 45 NB :=
  (chkN_sound [] sk_nil 2 285011104337407 409194387499648400 45 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 29837539349177 42439672272441600 73 NB :=
  (chkN_sound [] sk_nil 2 29837539349177 42439672272441600 73 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 6085703911 8651041661600 75 NB :=
  (chkN_sound [] sk_nil 2 6085703911 8651041661600 75 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 444256385503 631642947265200 75 NB :=
  (chkN_sound [] sk_nil 2 444256385503 631642947265200 75 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 32430716141719 46110052056328000 75 NB :=
  (chkN_sound [] sk_nil 2 32430716141719 46110052056328000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near210 : Good 3 83365807 116905968400 31 NB :=
  (good_split (chkN_sound [(2, 2483550756337, 3598833331225600, 33), (2, 3084534859, 4442426799200, 39), (2, 114127789783, 164486697538800, 39), (2, 4222728221971, 6086124714904000, 39), (2, 3417998087, 4910050672800, 43), (2, 140137921567, 201428983553200, 43), (2, 3584729701, 5143862609600, 45), (2, 154143377143, 221302998181200, 45), (2, 6628165217149, 9516145827760000, 45), (2, 285011104337407, 409194387499648400, 45)] (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 sk_nil)))))))))) 3 83365807 116905968400 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 29837539349177, 42439672272441600, 73), (2, 6085703911, 8651041661600, 75), (2, 444256385503, 631642947265200, 75), (2, 32430716141719, 46110052056328000, 75)] (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 sk_nil)))) 3 83365807 116905968400 45 NB (by decide +kernel) rfl (by decide)))

private theorem near211 : Good 2 4063999725443 5841671784792000 43 NB :=
  (chkN_sound [] sk_nil 2 4063999725443 5841671784792000 43 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 103957161329 149177921376000 45 NB :=
  (chkN_sound [] sk_nil 2 103957161329 149177921376000 45 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 4470157937147 6418041026472000 45 NB :=
  (chkN_sound [] sk_nil 2 4470157937147 6418041026472000 45 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 113627594941 162739550592000 49 NB :=
  (chkN_sound [] sk_nil 2 113627594941 162739550592000 49 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 5340496962227 7652149285128000 49 NB :=
  (chkN_sound [] sk_nil 2 5340496962227 7652149285128000 49 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 6791062004027 9706736111352000 55 NB :=
  (chkN_sound [] sk_nil 2 6791062004027 9706736111352000 55 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 142638895777 203424438240000 61 NB :=
  (chkN_sound [] sk_nil 2 142638895777 203424438240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 8415694850843 12005432263464000 61 NB :=
  (chkN_sound [] sk_nil 2 8415694850843 12005432263464000 61 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 147474112583 210205252848000 63 NB :=
  (chkN_sound [] sk_nil 2 147474112583 210205252848000 63 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 8995920867563 12825910831032000 63 NB :=
  (chkN_sound [] sk_nil 2 8995920867563 12825910831032000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 3 2417608403 3390407304000 31 NB :=
  (good_split (chkN_sound [(2, 4063999725443, 5841671784792000, 43), (2, 103957161329, 149177921376000, 45), (2, 4470157937147, 6418041026472000, 45), (2, 113627594941, 162739550592000, 49), (2, 5340496962227, 7652149285128000, 49), (2, 6791062004027, 9706736111352000, 55), (2, 142638895777, 203424438240000, 61), (2, 8415694850843, 12005432263464000, 61), (2, 147474112583, 210205252848000, 63), (2, 8995920867563, 12825910831032000, 63)] (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 sk_nil)))))))))) 3 2417608403 3390407304000 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2417608403 3390407304000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near222 : Good 2 3295200253289 4719453409747200 49 NB :=
  (chkN_sound [] sk_nil 2 3295200253289 4719453409747200 49 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 154874411904583 221912632204154800 49 NB :=
  (chkN_sound [] sk_nil 2 154874411904583 221912632204154800 49 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 4136527977533 5899316762184000 61 NB :=
  (chkN_sound [] sk_nil 2 4136527977533 5899316762184000 61 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 244055150674447 348158010914892400 61 NB :=
  (chkN_sound [] sk_nil 2 244055150674447 348158010914892400 61 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 4276749264907 6095960654256800 63 NB :=
  (chkN_sound [] sk_nil 2 4276749264907 6095960654256800 63 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 4977855701777 7079180114620800 73 NB :=
  (chkN_sound [] sk_nil 2 4977855701777 7079180114620800 73 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 5118076989151 7275824006693600 75 NB :=
  (chkN_sound [] sk_nil 2 5118076989151 7275824006693600 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near229 : Good 3 70110643687 98321946036400 31 NB :=
  (good_split (chkN_sound [(2, 3295200253289, 4719453409747200, 49), (2, 154874411904583, 221912632204154800, 49), (2, 4136527977533, 5899316762184000, 61), (2, 244055150674447, 348158010914892400, 61), (2, 4276749264907, 6095960654256800, 63), (2, 4977855701777, 7079180114620800, 73), (2, 5118076989151, 7275824006693600, 75)] (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 sk_nil))))))) 3 70110643687 98321946036400 31 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 70110643687 98321946036400 77 NB (by decide +kernel) rfl (by decide)))

private theorem near230 : Good 2 5165607097 7400375974400 43 NB :=
  (chkN_sound [] sk_nil 2 5165607097 7400375974400 43 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 211789890977 303419710003200 43 NB :=
  (chkN_sound [] sk_nil 2 211789890977 303419710003200 43 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 8683385530057 12440212405184000 43 NB :=
  (chkN_sound [] sk_nil 2 8683385530057 12440212405184000 43 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 132136291 188982323200 45 NB :=
  (chkN_sound [] sk_nil 2 132136291 188982323200 45 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 5681860513 8130534950400 45 NB :=
  (chkN_sound [] sk_nil 2 5681860513 8130534950400 45 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 244320002059 349617297920000 45 NB :=
  (chkN_sound [] sk_nil 2 244320002059 349617297920000 45 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 10505760088537 15033548105612800 45 NB :=
  (chkN_sound [] sk_nil 2 10505760088537 15033548105612800 45 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 144428039 206162534400 49 NB :=
  (chkN_sound [] sk_nil 2 144428039 206162534400 49 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 6788117833 9693934169600 49 NB :=
  (chkN_sound [] sk_nil 2 6788117833 9693934169600 49 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 8631880033 12296736166400 55 NB :=
  (chkN_sound [] sk_nil 2 8631880033 12296736166400 55 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 24246951012697 34541763824268800 55 NB :=
  (chkN_sound [] sk_nil 2 24246951012697 34541763824268800 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 3 3072937 4295052800 33 NB :=
  (good_split (chkN_sound [(2, 5165607097, 7400375974400, 43), (2, 211789890977, 303419710003200, 43), (2, 8683385530057, 12440212405184000, 43), (2, 132136291, 188982323200, 45), (2, 5681860513, 8130534950400, 45), (2, 244320002059, 349617297920000, 45), (2, 10505760088537, 15033548105612800, 45), (2, 144428039, 206162534400, 49), (2, 6788117833, 9693934169600, 49), (2, 8631880033, 12296736166400, 55), (2, 24246951012697, 34541763824268800, 55)] (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 sk_nil))))))))))) 3 3072937 4295052800 33 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3072937 4295052800 55 NB (by decide +kernel) rfl (by decide)))

private theorem near242 : Good 2 4477269209 6397481145600 49 NB :=
  (chkN_sound [] sk_nil 2 4477269209 6397481145600 49 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 210431652823 300814894700400 49 NB :=
  (chkN_sound [] sk_nil 2 210431652823 300814894700400 49 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 267588281023 381583094163600 55 NB :=
  (chkN_sound [] sk_nil 2 267588281023 381583094163600 55 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 5620401773 7996851432000 61 NB :=
  (chkN_sound [] sk_nil 2 5620401773 7996851432000 61 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 331603704607 471947515345200 61 NB :=
  (chkN_sound [] sk_nil 2 331603704607 471947515345200 61 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 354466355887 504201482787600 63 NB :=
  (chkN_sound [] sk_nil 2 354466355887 504201482787600 63 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 480210937927 681465022863600 73 NB :=
  (chkN_sound [] sk_nil 2 480210937927 681465022863600 73 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 3 95261047 133280857200 33 NB :=
  (chkN_sound [(2, 4477269209, 6397481145600, 49), (2, 210431652823, 300814894700400, 49), (2, 267588281023, 381583094163600, 55), (2, 5620401773, 7996851432000, 61), (2, 331603704607, 471947515345200, 61), (2, 354466355887, 504201482787600, 63), (2, 480210937927, 681465022863600, 73)] (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 sk_nil))))))) 3 95261047 133280857200 33 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 3 2953092457 4131840793600 33 NB :=
  (chkN_sound [] sk_nil 3 2953092457 4131840793600 33 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 3 91545866167 128087198822000 33 NB :=
  (chkN_sound [] sk_nil 3 91545866167 128087198822000 33 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 10302566491 14602374197600 55 NB :=
  (chkN_sound [] sk_nil 2 10302566491 14602374197600 55 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 216394241 306022512000 61 NB :=
  (chkN_sound [] sk_nil 2 216394241 306022512000 61 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 12767260219 18060428583200 61 NB :=
  (chkN_sound [] sk_nil 2 12767260219 18060428583200 61 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 44442832822339 62868657920631200 61 NB :=
  (chkN_sound [] sk_nil 2 44442832822339 62868657920631200 61 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 223729639 316223262400 63 NB :=
  (chkN_sound [] sk_nil 2 223729639 316223262400 63 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 13647507979 19294719381600 63 NB :=
  (chkN_sound [] sk_nil 2 13647507979 19294719381600 63 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 832497986719 1176982982652800 63 NB :=
  (chkN_sound [] sk_nil 2 832497986719 1176982982652800 63 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 50782377189859 71795967042196000 63 NB :=
  (chkN_sound [] sk_nil 2 50782377189859 71795967042196000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 3 3667699 5100375200 39 NB :=
  (good_split (chkN_sound [(2, 10302566491, 14602374197600, 55), (2, 216394241, 306022512000, 61), (2, 12767260219, 18060428583200, 61), (2, 44442832822339, 62868657920631200, 61), (2, 223729639, 316223262400, 63), (2, 13647507979, 19294719381600, 63), (2, 832497986719, 1176982982652800, 63), (2, 50782377189859, 71795967042196000, 63)] (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 sk_nil)))))))) 3 3667699 5100375200 39 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3667699 5100375200 63 NB (by decide +kernel) rfl (by decide)))

private theorem near261 : Good 3 4064207 5637256800 43 NB :=
  (chkN_sound [] sk_nil 3 4064207 5637256800 43 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 3 166632487 231261749200 43 NB :=
  (chkN_sound [] sk_nil 3 166632487 231261749200 43 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 3 280109210647 388756637662000 43 NB :=
  (chkN_sound [] sk_nil 3 280109210647 388756637662000 43 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 4262461 5905697600 45 NB :=
  (chkN_sound [] sk_nil 3 4262461 5905697600 45 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 3 183285823 254079217200 45 NB :=
  (chkN_sound [] sk_nil 3 183285823 254079217200 45 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 3 7881290389 10925540560000 45 NB :=
  (chkN_sound [] sk_nil 3 7881290389 10925540560000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near267 : Good 4 99127 134220400 19 NB :=
  (good_split (chkN_sound [(3, 1883413, 2684408000, 21), (3, 35784847, 51137972400, 21), (3, 679912093, 971755696000, 21), (3, 12918329767, 18463492444400, 21), (3, 2279921, 3221289600, 25), (3, 52438183, 74223881200, 25), (3, 1206078209, 1707283488000, 25), (3, 27739798807, 39267654444400, 25), (3, 2874683, 4026612000, 31), (3, 83365807, 116905968400, 31), (3, 2417608403, 3390407304000, 31), (3, 70110643687, 98321946036400, 31)] (sk_cons near78 (sk_cons near98 (sk_cons near119 (sk_cons near125 (sk_cons near146 (sk_cons near159 (sk_cons near171 (sk_cons near182 (sk_cons near195 (sk_cons near210 (sk_cons near221 (sk_cons near229 sk_nil)))))))))))) 4 99127 134220400 19 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 3072937, 4295052800, 33), (3, 95261047, 133280857200, 33), (3, 2953092457, 4131840793600, 33), (3, 91545866167, 128087198822000, 33), (3, 3667699, 5100375200, 39), (3, 4064207, 5637256800, 43), (3, 166632487, 231261749200, 43), (3, 280109210647, 388756637662000, 43), (3, 4262461, 5905697600, 45), (3, 183285823, 254079217200, 45), (3, 7881290389, 10925540560000, 45)] (sk_cons near241 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 sk_nil))))))))))) 4 99127 134220400 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 99127 134220400 45 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near268 : Good 2 70727808389 103017785760000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 70727808389 103017785760000 49 1431 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 70727808389 103017785760000 1431 NB (by decide +kernel) rfl (by decide)))

private theorem near269 : Good 2 161402843861 233376135840000 73 NB :=
  (chkN_sound [] sk_nil 2 161402843861 233376135840000 73 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 2337315533 3377632320000 75 NB :=
  (chkN_sound [] sk_nil 2 2337315533 3377632320000 75 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 2529423659 3651494400000 81 NB :=
  (chkN_sound [] sk_nil 2 2529423659 3651494400000 81 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 15786133055819 22792628044800000 81 NB :=
  (chkN_sound [] sk_nil 2 15786133055819 22792628044800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 253614744341 365651520480000 91 NB :=
  (chkN_sound [] sk_nil 2 253614744341 365651520480000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near274 : Good 3 32018021 45643680000 21 NB :=
  (good_split (chkN_sound [(2, 70727808389, 103017785760000, 49), (2, 161402843861, 233376135840000, 73), (2, 2337315533, 3377632320000, 75), (2, 2529423659, 3651494400000, 81), (2, 15786133055819, 22792628044800000, 81), (2, 253614744341, 365651520480000, 91)] (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 sk_nil)))))) 3 32018021 45643680000 21 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32018021 45643680000 99 NB (by decide +kernel) rfl (by decide)))

private theorem near275 : Good 2 117908315431781 170236594284480000 103 NB :=
  (chkN_sound [] sk_nil 2 117908315431781 170236594284480000 103 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 1190526074843 1718393264640000 105 NB :=
  (chkN_sound [] sk_nil 2 1190526074843 1718393264640000 105 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 1259877108329 1817531337600000 111 NB :=
  (chkN_sound [] sk_nil 2 1259877108329 1817531337600000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 3 11558505581 16523012160000 21 NB :=
  (good_split (chkN_sound [(2, 117908315431781, 170236594284480000, 103), (2, 1190526074843, 1718393264640000, 105), (2, 1259877108329, 1817531337600000, 111)] (sk_cons near275 (sk_cons near276 (sk_cons near277 sk_nil))) 3 11558505581 16523012160000 21 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11558505581 16523012160000 117 NB (by decide +kernel) rfl (by decide)))

private theorem near279 : Good 3 219611606039 313939513224000 21 NB :=
  (chkN_sound [] sk_nil 3 219611606039 313939513224000 21 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 3 471576579719 667678033224000 25 NB :=
  (chkN_sound [] sk_nil 3 471576579719 667678033224000 25 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 3 52239929 73029888000 33 NB :=
  (chkN_sound [] sk_nil 3 52239929 73029888000 33 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 3 2832752279 3932203032000 43 NB :=
  (chkN_sound [] sk_nil 3 2832752279 3932203032000 43 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 3 72461837 100416096000 45 NB :=
  (chkN_sound [] sk_nil 3 72461837 100416096000 45 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 3 133981936613 185769777600000 45 NB :=
  (chkN_sound [] sk_nil 3 133981936613 185769777600000 45 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 3 3722516231 5150889288000 49 NB :=
  (chkN_sound [] sk_nil 3 3722516231 5150889288000 49 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 3 8223038354279 11378423982024000 49 NB :=
  (chkN_sound [] sk_nil 3 8223038354279 11378423982024000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near287 : Good 4 1685159 2282184000 19 NB :=
  (good_split (chkN_sound [(3, 32018021, 45643680000, 21), (3, 11558505581, 16523012160000, 21), (3, 219611606039, 313939513224000, 21), (3, 471576579719, 667678033224000, 25), (3, 52239929, 73029888000, 33), (3, 2832752279, 3932203032000, 43), (3, 72461837, 100416096000, 45), (3, 133981936613, 185769777600000, 45), (3, 3722516231, 5150889288000, 49), (3, 8223038354279, 11378423982024000, 49)] (sk_cons near274 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 sk_nil)))))))))) 4 1685159 2282184000 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1685159 2282184000 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near288 : Good 2 25582398779 37245662592000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 25582398779 37245662592000 49 1119 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25582398779 37245662592000 1119 NB (by decide +kernel) rfl (by decide)))

private theorem near289 : Good 2 1202372742613 1751322093128000 49 NB :=
  (chkN_sound [] sk_nil 2 1202372742613 1751322093128000 49 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 1528956556813 2221548583352000 55 NB :=
  (chkN_sound [] sk_nil 2 1528956556813 2221548583352000 55 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 33202687777 48108980848000 63 NB :=
  (chkN_sound [] sk_nil 2 33202687777 48108980848000 63 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 2025363954397 2935423783032000 63 NB :=
  (chkN_sound [] sk_nil 2 2025363954397 2935423783032000 63 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 38645751347 55868493888000 73 NB :=
  (chkN_sound [] sk_nil 2 38645751347 55868493888000 73 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 2743848345637 3967439017352000 73 NB :=
  (chkN_sound [] sk_nil 2 2743848345637 3967439017352000 73 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 39734364061 57420396496000 75 NB :=
  (chkN_sound [] sk_nil 2 39734364061 57420396496000 75 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 2900608576453 4192464895512000 75 NB :=
  (chkN_sound [] sk_nil 2 2900608576453 4192464895512000 75 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 43000202203 62076104320000 81 NB :=
  (chkN_sound [] sk_nil 2 43000202203 62076104320000 81 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 6950247872533 9996580649432000 115 NB :=
  (chkN_sound [] sk_nil 2 6950247872533 9996580649432000 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near299 : Good 3 544306357 775951304000 21 NB :=
  (good_split (chkN_sound [(2, 25582398779, 37245662592000, 49), (2, 1202372742613, 1751322093128000, 49), (2, 1528956556813, 2221548583352000, 55), (2, 33202687777, 48108980848000, 63), (2, 2025363954397, 2935423783032000, 63), (2, 38645751347, 55868493888000, 73), (2, 2743848345637, 3967439017352000, 73), (2, 39734364061, 57420396496000, 75), (2, 2900608576453, 4192464895512000, 75), (2, 43000202203, 62076104320000, 81)] (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil)))))))))) 3 544306357 775951304000 21 81 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6950247872533, 9996580649432000, 115)] (sk_cons near298 sk_nil) 3 544306357 775951304000 81 125 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 544306357 775951304000 125 NB (by decide +kernel) rfl (by decide))))

private theorem near300 : Good 2 630851067763 916476085154400 63 NB :=
  (chkN_sound [] sk_nil 2 630851067763 916476085154400 63 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 754952917159 1093858553248800 75 NB :=
  (chkN_sound [] sk_nil 2 754952917159 1093858553248800 75 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 817003841857 1182549787296000 81 NB :=
  (chkN_sound [] sk_nil 2 817003841857 1182549787296000 81 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 1065207540649 1537314723484800 105 NB :=
  (chkN_sound [] sk_nil 2 1065207540649 1537314723484800 105 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 1127258465347 1626005957532000 111 NB :=
  (chkN_sound [] sk_nil 2 1127258465347 1626005957532000 111 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 1354778522573 1951207149038400 133 NB :=
  (chkN_sound [] sk_nil 2 1354778522573 1951207149038400 133 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 1437513088837 2069462127768000 141 NB :=
  (chkN_sound [] sk_nil 2 1437513088837 2069462127768000 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near307 : Good 3 10341820783 14781872341200 21 NB :=
  (good_split (chkN_sound [(2, 630851067763, 916476085154400, 63), (2, 754952917159, 1093858553248800, 75), (2, 817003841857, 1182549787296000, 81), (2, 1065207540649, 1537314723484800, 105), (2, 1127258465347, 1626005957532000, 111), (2, 1354778522573, 1951207149038400, 133), (2, 1437513088837, 2069462127768000, 141)] (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 sk_nil))))))) 3 10341820783 14781872341200 21 143 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10341820783 14781872341200 143 NB (by decide +kernel) rfl (by decide)))

private theorem near308 : Good 2 15523072995283 22471549763840000 81 NB :=
  (chkN_sound [] sk_nil 2 15523072995283 22471549763840000 81 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 16309051374791 23595127252032000 85 NB :=
  (chkN_sound [] sk_nil 2 16309051374791 23595127252032000 85 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 17488018944053 25280493484320000 91 NB :=
  (chkN_sound [] sk_nil 2 17488018944053 25280493484320000 91 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 20238943272331 29213014692992000 105 NB :=
  (chkN_sound [] sk_nil 2 20238943272331 29213014692992000 105 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 21417910841593 30898380925280000 111 NB :=
  (chkN_sound [] sk_nil 2 21417910841593 30898380925280000 111 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 25740791928887 37078057110336000 133 NB :=
  (chkN_sound [] sk_nil 2 25740791928887 37078057110336000 133 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 26919759498149 38763423342624000 139 NB :=
  (chkN_sound [] sk_nil 2 26919759498149 38763423342624000 139 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 27312748687903 39325212086720000 141 NB :=
  (chkN_sound [] sk_nil 2 27312748687903 39325212086720000 141 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 3 196494594877 280894372048000 21 NB :=
  (chkN_sound [(2, 15523072995283, 22471549763840000, 81), (2, 16309051374791, 23595127252032000, 85), (2, 17488018944053, 25280493484320000, 91), (2, 20238943272331, 29213014692992000, 105), (2, 21417910841593, 30898380925280000, 111), (2, 25740791928887, 37078057110336000, 133), (2, 26919759498149, 38763423342624000, 139), (2, 27312748687903, 39325212086720000, 141)] (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 sk_nil)))))))) 3 196494594877 280894372048000 21 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 24379195253 35383379462400 39 NB :=
  (chkN_sound [] sk_nil 2 24379195253 35383379462400 39 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 52386937215683 75794923374720000 45 NB :=
  (chkN_sound [] sk_nil 2 52386937215683 75794923374720000 45 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 30968166943 44694795110400 49 NB :=
  (chkN_sound [] sk_nil 2 30968166943 44694795110400 49 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 1455503846321 2101586511753600 49 NB :=
  (chkN_sound [] sk_nil 2 1455503846321 2101586511753600 49 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 1850842147721 2665858300022400 55 NB :=
  (chkN_sound [] sk_nil 2 1850842147721 2665858300022400 55 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 38874932971 55868493888000 61 NB :=
  (chkN_sound [] sk_nil 2 38874932971 55868493888000 61 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 2293621045289 3297172280956800 61 NB :=
  (chkN_sound [] sk_nil 2 2293621045289 3297172280956800 61 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 40192727309 57730777017600 63 NB :=
  (chkN_sound [] sk_nil 2 40192727309 57730777017600 63 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 2451756365849 3522508539638400 63 NB :=
  (chkN_sound [] sk_nil 2 2451756365849 3522508539638400 63 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 149557138316789 214873952059507200 63 NB :=
  (chkN_sound [] sk_nil 2 149557138316789 214873952059507200 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near327 : Good 3 658897169 931141564800 25 NB :=
  (good_split (chkN_sound [(2, 24379195253, 35383379462400, 39), (2, 52386937215683, 75794923374720000, 45), (2, 30968166943, 44694795110400, 49), (2, 1455503846321, 2101586511753600, 49), (2, 1850842147721, 2665858300022400, 55), (2, 38874932971, 55868493888000, 61), (2, 2293621045289, 3297172280956800, 61), (2, 40192727309, 57730777017600, 63), (2, 2451756365849, 3522508539638400, 63), (2, 149557138316789, 214873952059507200, 63)] (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 sk_nil)))))))))) 3 658897169 931141564800 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 658897169 931141564800 63 NB (by decide +kernel) rfl (by decide)))

private theorem near328 : Good 2 560721490819 815292035112800 39 NB :=
  (chkN_sound [] sk_nil 2 560721490819 815292035112800 39 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 52753284041647 75972344640379600 61 NB :=
  (chkN_sound [] sk_nil 2 52753284041647 75972344640379600 61 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 924432728107 1330213320447200 63 NB :=
  (chkN_sound [] sk_nil 2 924432728107 1330213320447200 63 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 56390396414527 81164467600834800 63 NB :=
  (chkN_sound [] sk_nil 2 56390396414527 81164467600834800 63 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 76394514465367 109699688829782800 73 NB :=
  (chkN_sound [] sk_nil 2 76394514465367 109699688829782800 73 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 1106288346751 1587673963114400 75 NB :=
  (chkN_sound [] sk_nil 2 1106288346751 1587673963114400 75 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 80759049312823 115921654360906800 75 NB :=
  (chkN_sound [] sk_nil 2 80759049312823 115921654360906800 75 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 104400279736543 149606088443198800 85 NB :=
  (chkN_sound [] sk_nil 2 104400279736543 149606088443198800 85 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 120039862939927 171876434033911600 91 NB :=
  (chkN_sound [] sk_nil 2 120039862939927 171876434033911600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near337 : Good 3 15154634887 21455053555600 25 NB :=
  (good_split (chkN_sound [(2, 560721490819, 815292035112800, 39), (2, 52753284041647, 75972344640379600, 61), (2, 924432728107, 1330213320447200, 63), (2, 56390396414527, 81164467600834800, 63), (2, 76394514465367, 109699688829782800, 73), (2, 1106288346751, 1587673963114400, 75), (2, 80759049312823, 115921654360906800, 75), (2, 104400279736543, 149606088443198800, 85), (2, 120039862939927, 171876434033911600, 91)] (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 sk_nil))))))))) 3 15154634887 21455053555600 25 95 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15154634887 21455053555600 95 NB (by decide +kernel) rfl (by decide)))

private theorem near338 : Good 3 348556602401 493505029344000 25 NB :=
  (chkN_sound [] sk_nil 3 348556602401 493505029344000 25 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 30738985319 44229224328000 39 NB :=
  (chkN_sound [] sk_nil 2 30738985319 44229224328000 39 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 1396546873547 2005446145188000 43 NB :=
  (chkN_sound [] sk_nil 2 1396546873547 2005446145188000 43 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 35723685641 51212786064000 45 NB :=
  (chkN_sound [] sk_nil 2 35723685641 51212786064000 45 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 1536118482563 2203313727708000 45 NB :=
  (chkN_sound [] sk_nil 2 1536118482563 2203313727708000 45 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 66053094750209 94743654218400000 45 NB :=
  (chkN_sound [] sk_nil 2 66053094750209 94743654218400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 39046819189 55868493888000 49 NB :=
  (chkN_sound [] sk_nil 2 39046819189 55868493888000 49 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 1835200501883 2626983139692000 49 NB :=
  (chkN_sound [] sk_nil 2 1835200501883 2626983139692000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near346 : Good 3 830783387 1163926956000 31 NB :=
  (good_split (chkN_sound [(2, 30738985319, 44229224328000, 39), (2, 1396546873547, 2005446145188000, 43), (2, 35723685641, 51212786064000, 45), (2, 1536118482563, 2203313727708000, 45), (2, 66053094750209, 94743654218400000, 45), (2, 39046819189, 55868493888000, 49), (2, 1835200501883, 2626983139692000, 49)] (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 sk_nil))))))) 3 830783387 1163926956000 31 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 830783387 1163926956000 57 NB (by decide +kernel) rfl (by decide)))

private theorem near347 : Good 2 40499859332863 58224786415291600 43 NB :=
  (chkN_sound [] sk_nil 2 40499859332863 58224786415291600 43 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 1035986883589 1486877888724800 45 NB :=
  (chkN_sound [] sk_nil 2 1035986883589 1486877888724800 45 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 44547435994327 63969541894455600 45 NB :=
  (chkN_sound [] sk_nil 2 44547435994327 63969541894455600 45 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 1132357756481 1622048605881600 49 NB :=
  (chkN_sound [] sk_nil 2 1132357756481 1622048605881600 49 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 53220814554607 76270077155724400 49 NB :=
  (chkN_sound [] sk_nil 2 53220814554607 76270077155724400 49 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 67676445488407 96748440804979600 55 NB :=
  (chkN_sound [] sk_nil 2 67676445488407 96748440804979600 55 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 1421470375157 2027560757352000 61 NB :=
  (chkN_sound [] sk_nil 2 1421470375157 2027560757352000 61 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 83866752134263 119659877363057200 61 NB :=
  (chkN_sound [] sk_nil 2 83866752134263 119659877363057200 61 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 1469655811603 2095146115930400 63 NB :=
  (chkN_sound [] sk_nil 2 1469655811603 2095146115930400 63 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 89649004507783 127837705751043600 63 NB :=
  (chkN_sound [] sk_nil 2 89649004507783 127837705751043600 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near357 : Good 3 24092718223 33792679289200 31 NB :=
  (good_split (chkN_sound [(2, 40499859332863, 58224786415291600, 43), (2, 1035986883589, 1486877888724800, 45), (2, 44547435994327, 63969541894455600, 45), (2, 1132357756481, 1622048605881600, 49), (2, 53220814554607, 76270077155724400, 49), (2, 67676445488407, 96748440804979600, 55), (2, 1421470375157, 2027560757352000, 61), (2, 83866752134263, 119659877363057200, 61), (2, 1469655811603, 2095146115930400, 63), (2, 89649004507783, 127837705751043600, 63)] (sk_cons near347 (sk_cons near348 (sk_cons near349 (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 sk_nil)))))))))) 3 24092718223 33792679289200 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24092718223 33792679289200 63 NB (by decide +kernel) rfl (by decide)))

private theorem near358 : Good 3 698688828467 980026496952000 31 NB :=
  (chkN_sound [] sk_nil 3 698688828467 980026496952000 31 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 1642057688257 2350201309555200 45 NB :=
  (chkN_sound [] sk_nil 2 1642057688257 2350201309555200 45 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 70608480595051 101059897832960000 45 NB :=
  (chkN_sound [] sk_nil 2 70608480595051 101059897832960000 45 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 41739703271 59593060147200 49 NB :=
  (chkN_sound [] sk_nil 2 41739703271 59593060147200 49 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 1961766053737 2802115349004800 49 NB :=
  (chkN_sound [] sk_nil 2 1961766053737 2802115349004800 49 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 2494613329537 3554477733363200 55 NB :=
  (chkN_sound [] sk_nil 2 2494613329537 3554477733363200 55 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 52396648787 74491325184000 61 NB :=
  (chkN_sound [] sk_nil 2 52396648787 74491325184000 61 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 3091402278433 4396229707942400 61 NB :=
  (chkN_sound [] sk_nil 2 3091402278433 4396229707942400 61 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 3304541188753 4696678052851200 63 NB :=
  (chkN_sound [] sk_nil 2 3304541188753 4696678052851200 63 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 3 888078793 1241522086400 33 NB :=
  (chkN_sound [(2, 1642057688257, 2350201309555200, 45), (2, 70608480595051, 101059897832960000, 45), (2, 41739703271, 59593060147200, 49), (2, 1961766053737, 2802115349004800, 49), (2, 2494613329537, 3554477733363200, 55), (2, 52396648787, 74491325184000, 61), (2, 3091402278433, 4396229707942400, 61), (2, 3304541188753, 4696678052851200, 63)] (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 sk_nil)))))))) 3 888078793 1241522086400 33 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 3 27530442583 38525982243600 33 NB :=
  (chkN_sound [] sk_nil 3 27530442583 38525982243600 33 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 3 1059965011 1474307477600 39 NB :=
  (chkN_sound [] sk_nil 3 1059965011 1474307477600 39 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 3 2277692922421 3158121807280000 45 NB :=
  (chkN_sound [] sk_nil 3 2277692922421 3158121807280000 45 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 3 1346442041 1862283129600 49 NB :=
  (chkN_sound [] sk_nil 3 1346442041 1862283129600 49 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 3 63282775927 87566104656400 49 NB :=
  (chkN_sound [] sk_nil 3 63282775927 87566104656400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near373 : Good 4 28647703 38797565200 19 NB :=
  (good_split (chkN_sound [(3, 544306357, 775951304000, 21), (3, 10341820783, 14781872341200, 21), (3, 196494594877, 280894372048000, 21), (3, 658897169, 931141564800, 25), (3, 15154634887, 21455053555600, 25), (3, 348556602401, 493505029344000, 25), (3, 830783387, 1163926956000, 31), (3, 24092718223, 33792679289200, 31), (3, 698688828467, 980026496952000, 31), (3, 888078793, 1241522086400, 33), (3, 27530442583, 38525982243600, 33)] (sk_cons near299 (sk_cons near307 (sk_cons near316 (sk_cons near327 (sk_cons near337 (sk_cons near338 (sk_cons near346 (sk_cons near357 (sk_cons near358 (sk_cons near367 (sk_cons near368 sk_nil))))))))))) 4 28647703 38797565200 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 1059965011, 1474307477600, 39), (3, 2277692922421, 3158121807280000, 45), (3, 1346442041, 1862283129600, 49), (3, 63282775927, 87566104656400, 49)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 sk_nil)))) 4 28647703 38797565200 33 NB (by decide +kernel) rfl (by decide)))

private theorem near374 : Good 2 11168622139283 16146006065856000 73 NB :=
  (chkN_sound [] sk_nil 2 11168622139283 16146006065856000 73 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 11483231213629 16594506234352000 75 NB :=
  (chkN_sound [] sk_nil 2 11483231213629 16594506234352000 75 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 12427058436667 17940006739840000 81 NB :=
  (chkN_sound [] sk_nil 2 12427058436667 17940006739840000 81 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 13056276585359 18837007076832000 85 NB :=
  (chkN_sound [] sk_nil 2 13056276585359 18837007076832000 85 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 14000103808397 20182507582320000 91 NB :=
  (chkN_sound [] sk_nil 2 14000103808397 20182507582320000 91 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 16202367328819 23322008761792000 105 NB :=
  (chkN_sound [] sk_nil 2 16202367328819 23322008761792000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near380 : Good 3 157304537173 224250084248000 21 NB :=
  (good_split (chkN_sound [(2, 11168622139283, 16146006065856000, 73), (2, 11483231213629, 16594506234352000, 75), (2, 12427058436667, 17940006739840000, 81), (2, 13056276585359, 18837007076832000, 85), (2, 14000103808397, 20182507582320000, 91), (2, 16202367328819, 23322008761792000, 105)] (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 sk_nil)))))) 3 157304537173 224250084248000 21 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 157304537173 224250084248000 115 NB (by decide +kernel) rfl (by decide)))

private theorem near381 : Good 2 11615698192301 16684206268051200 63 NB :=
  (chkN_sound [] sk_nil 2 11615698192301 16684206268051200 63 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 15043281265439 21528008087808000 81 NB :=
  (chkN_sound [] sk_nil 2 15043281265439 21528008087808000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near383 : Good 3 190421281841 269100101097600 25 NB :=
  (good_split (chkN_sound [(2, 11615698192301, 16684206268051200, 63), (2, 15043281265439, 21528008087808000, 81)] (sk_cons near381 (sk_cons near382 sk_nil)) 3 190421281841 269100101097600 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 190421281841 269100101097600 89 NB (by decide +kernel) rfl (by decide)))

private theorem near384 : Good 3 240096398843 336375126372000 31 NB :=
  (chkN_sound [] sk_nil 3 240096398843 336375126372000 31 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 3 339446632847 470925176920800 43 NB :=
  (chkN_sound [] sk_nil 3 339446632847 470925176920800 43 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 3 356005005181 493350185345600 45 NB :=
  (chkN_sound [] sk_nil 3 356005005181 493350185345600 45 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 4 8279186167 11212504212400 19 NB :=
  (chkN_sound [(3, 157304537173, 224250084248000, 21), (3, 190421281841, 269100101097600, 25), (3, 240096398843, 336375126372000, 31), (3, 339446632847, 470925176920800, 43), (3, 356005005181, 493350185345600, 45)] (sk_cons near380 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 sk_nil))))) 4 8279186167 11212504212400 19 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 4 140746164839 190612572048000 19 NB :=
  (chkN_sound [] sk_nil 4 140746164839 190612572048000 19 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 4 2392684802263 3240413725253200 19 NB :=
  (chkN_sound [] sk_nil 4 2392684802263 3240413725253200 19 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 3 228781 314784000 31 NB :=
  (chkN_sound [] sk_nil 3 228781 314784000 31 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 285289907 402126067200 45 NB :=
  (chkN_sound [] sk_nil 2 285289907 402126067200 45 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 527501038043 743933224320000 45 NB :=
  (chkN_sound [] sk_nil 2 527501038043 743933224320000 45 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 22682544635849 31989137784988800 45 NB :=
  (chkN_sound [] sk_nil 2 22682544635849 31989137784988800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near394 : Good 3 6634649 9139228800 31 NB :=
  (good_split (chkN_sound [(2, 285289907, 402126067200, 45), (2, 527501038043, 743933224320000, 45), (2, 22682544635849, 31989137784988800, 45)] (sk_cons near391 (sk_cons near392 (sk_cons near393 sk_nil))) 3 6634649 9139228800 31 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6634649 9139228800 47 NB (by decide +kernel) rfl (by decide)))

private theorem near395 : Good 3 192404821 265048128000 31 NB :=
  (chkN_sound [] sk_nil 3 192404821 265048128000 31 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 3 5579739809 7686406204800 31 NB :=
  (chkN_sound [] sk_nil 3 5579739809 7686406204800 31 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 3 244559 335769600 33 NB :=
  (chkN_sound [] sk_nil 3 244559 335769600 33 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 4 7889 10492800 25 NB :=
  (chkN_sound [(3, 228781, 314784000, 31), (3, 6634649, 9139228800, 31), (3, 192404821, 265048128000, 31), (3, 5579739809, 7686406204800, 31), (3, 244559, 335769600, 33)] (sk_cons near390 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 sk_nil))))) 4 7889 10492800 25 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 5261963 7253148000 31 NB :=
  (chkN_sound [] sk_nil 3 5261963 7253148000 31 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 3 152596927 210583063600 31 NB :=
  (chkN_sound [] sk_nil 3 152596927 210583063600 31 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 5624857 7736691200 33 NB :=
  (chkN_sound [] sk_nil 3 5624857 7736691200 33 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 3 5405487577 7442696934400 33 NB :=
  (chkN_sound [] sk_nil 3 5405487577 7442696934400 33 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 3 167570114887 230723846738000 33 NB :=
  (chkN_sound [] sk_nil 3 167570114887 230723846738000 33 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 3 6713539 9187320800 39 NB :=
  (chkN_sound [] sk_nil 3 6713539 9187320800 39 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 3 305012407 416572466800 43 NB :=
  (chkN_sound [] sk_nil 3 305012407 416572466800 43 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 3 512725856167 700268471098000 43 NB :=
  (chkN_sound [] sk_nil 3 512725856167 700268471098000 43 NB (by decide +kernel) rfl (by decide))

private theorem near407 : Good 3 14426306629 19680208240000 45 NB :=
  (chkN_sound [] sk_nil 3 14426306629 19680208240000 45 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 3 620331185047 846249196091600 45 NB :=
  (chkN_sound [] sk_nil 3 620331185047 846249196091600 45 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 4 181447 241771600 25 NB :=
  (chkN_sound [(3, 5261963, 7253148000, 31), (3, 152596927, 210583063600, 31), (3, 5624857, 7736691200, 33), (3, 5405487577, 7442696934400, 33), (3, 167570114887, 230723846738000, 33), (3, 6713539, 9187320800, 39), (3, 305012407, 416572466800, 43), (3, 512725856167, 700268471098000, 43), (3, 14426306629, 19680208240000, 45), (3, 620331185047, 846249196091600, 45)] (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 (sk_cons near407 (sk_cons near408 sk_nil)))))))))) 4 181447 241771600 25 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 3 121025149 166835520000 31 NB :=
  (chkN_sound [] sk_nil 3 121025149 166835520000 31 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 3 3509729321 4843791264000 31 NB :=
  (chkN_sound [] sk_nil 3 3509729321 4843791264000 31 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 3 124326214271 171195488256000 33 NB :=
  (chkN_sound [] sk_nil 3 124326214271 171195488256000 33 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 3 3854112642401 5307065697120000 33 NB :=
  (chkN_sound [] sk_nil 3 3854112642401 5307065697120000 33 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 3 154411397 211324992000 39 NB :=
  (chkN_sound [] sk_nil 3 154411397 211324992000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near415 : Good 4 4173281 5561184000 25 NB :=
  (good_split (chkN_sound [(3, 121025149, 166835520000, 31), (3, 3509729321, 4843791264000, 31), (3, 124326214271, 171195488256000, 33), (3, 3854112642401, 5307065697120000, 33), (3, 154411397, 211324992000, 39)] (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 sk_nil))))) 4 4173281 5561184000 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4173281 5561184000 39 NB (by decide +kernel) rfl (by decide)))

private theorem near416 : Good 3 2783578427 3837230076000 31 NB :=
  (chkN_sound [] sk_nil 3 2783578427 3837230076000 31 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 3 80723774383 111407579873200 31 NB :=
  (chkN_sound [] sk_nil 3 80723774383 111407579873200 31 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 3 161351563303 220384914031600 43 NB :=
  (chkN_sound [] sk_nil 3 161351563303 220384914031600 43 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 4 95985463 127907669200 25 NB :=
  (chkN_sound [(3, 2783578427, 3837230076000, 31), (3, 80723774383, 111407579873200, 31), (3, 161351563303, 220384914031600, 43)] (sk_cons near416 (sk_cons near417 (sk_cons near418 sk_nil))) 4 95985463 127907669200 25 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 4 50776309927 67663167499600 25 NB :=
  (chkN_sound [] sk_nil 4 50776309927 67663167499600 25 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 4 1167855128321 1556252852928000 25 NB :=
  (chkN_sound [] sk_nil 4 1167855128321 1556252852928000 25 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 4 9947 13116000 31 NB :=
  (chkN_sound [] sk_nil 4 9947 13116000 31 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 4 288463 380801200 31 NB :=
  (chkN_sound [] sk_nil 4 288463 380801200 31 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 4 8365427 11043672000 31 NB :=
  (chkN_sound [] sk_nil 4 8365427 11043672000 31 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 4 242597383 320266925200 31 NB :=
  (chkN_sound [] sk_nil 4 242597383 320266925200 31 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 4 7035324107 9287741268000 31 NB :=
  (chkN_sound [] sk_nil 4 7035324107 9287741268000 31 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 4 204024399103 269344497209200 31 NB :=
  (chkN_sound [] sk_nil 4 204024399103 269344497209200 31 NB (by decide +kernel) rfl (by decide))


private def Seed (p b : ℕ) : Prop :=
  let u := 343 * p ^ b
  let s := 437200 * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p b u s : ℕ} (hu : 343 * p ^ b = u)
    (hs : 437200 * sigmaPE p b = s) (hinv : 1291 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma seeds17 {b : ℕ} (hb : 1 ≤ b) (h : 729 * (343 * 17 ^ b) * 19 ^ 4 < NB) : Seed 17 b := by
  have hb' : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (343 * 17 ^ 9) * 19 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 5831) (s := 7869600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near52 (by decide +kernel)
  · exact seed_of_checks (u := 99127) (s := 134220400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near267 (by decide +kernel)
  · exact seed_of_checks (u := 1685159) (s := 2282184000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near287 (by decide +kernel)
  · exact seed_of_checks (u := 28647703) (s := 38797565200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near373 (by decide +kernel)
  · exact seed_of_checks (u := 487010951) (s := 659559045600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 8279186167) (s := 11212504212400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near387 (by decide +kernel)
  · exact seed_of_checks (u := 140746164839) (s := 190612572048000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near388 (by decide +kernel)
  · exact seed_of_checks (u := 2392684802263) (s := 3240413725253200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near389 (by decide +kernel)

private lemma seeds23 {b : ℕ} (hb : 1 ≤ b) (h : 729 * (343 * 23 ^ b) * 25 ^ 4 < NB) : Seed 23 b := by
  have hb' : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (343 * 23 ^ 8) * 25 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 7889) (s := 10492800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near398 (by decide +kernel)
  · exact seed_of_checks (u := 181447) (s := 241771600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near409 (by decide +kernel)
  · exact seed_of_checks (u := 4173281) (s := 5561184000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near415 (by decide +kernel)
  · exact seed_of_checks (u := 95985463) (s := 127907669200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near419 (by decide +kernel)
  · exact seed_of_checks (u := 2207665649) (s := 2941876828800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact seed_of_checks (u := 50776309927) (s := 67663167499600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near420 (by decide +kernel)
  · exact seed_of_checks (u := 1167855128321) (s := 1556252852928000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near421 (by decide +kernel)

private lemma seeds29 {b : ℕ} (hb : 1 ≤ b) (h : 729 * (343 * 29 ^ b) * 31 ^ 4 < NB) : Seed 29 b := by
  have hb' : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (343 * 29 ^ 7) * 31 ^ 4))
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbig)))) h)
  interval_cases b
  · exact seed_of_checks (u := 9947) (s := 13116000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near422 (by decide +kernel)
  · exact seed_of_checks (u := 288463) (s := 380801200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near423 (by decide +kernel)
  · exact seed_of_checks (u := 8365427) (s := 11043672000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near424 (by decide +kernel)
  · exact seed_of_checks (u := 242597383) (s := 320266925200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near425 (by decide +kernel)
  · exact seed_of_checks (u := 7035324107) (s := 9287741268000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near426 (by decide +kernel)
  · exact seed_of_checks (u := 204024399103) (s := 269344497209200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) near427 (by decide +kernel)

private lemma nd250 (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 729 * 343 := by
  rw [show 729 * 343 = 3 ^ 6 * 7 ^ 3 by decide]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (250047 * p ^ (k+1)))
    (seeds : ∀ {b}, 1 ≤ b → 729 * (343 * p ^ b) * (p+2) ^ 4 < NB → Seed p b)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * ((343 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * ((343 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * ((343 * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 343 * p ^ b := by
    have h := pow_ge_self (q := p) hp.pos hb
    omega
  have hbase : 250047 ∣ 729 * (343 * p ^ b) := ⟨p ^ b, by ring⟩
  have hcov : Cov (729 * (343 * p ^ b)) := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [← mul_assoc]
    exact hcov_p j
  have hsig : ∑ d ∈ (729 * (343 * p ^ b)).divisors, d = 437200 * sigmaPE p b := by
    rw [show 729 * (343 * p ^ b) = 250047 * p ^ b by ring, sig_mul_pow hp (nd250 p hp hp17), sig250047]
  have small : 729 * (343 * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 729 * (343 * p ^ b) * (p+2) ^ 4 =
      729 * (343 * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound31 {q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h31 : 31 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (729 * (343 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
  have h37 : 37 ≤ q1 := prime_gap hp1 (a := 33) (by omega) (by decide)
  have h41 : 41 ≤ q2 := prime_gap hp2 (a := 39) (by omega) (by decide)
  have h43 : 43 ≤ q3 := by omega
  have h47 : 47 ≤ q4 := prime_gap hp4 (a := 45) (by omega) (by decide)
  have s0 : ∑ d ∈ (729 * 343).divisors, d = 437200 := sig250047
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
  have hprod := Nat.mul_le_mul_left 437200 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (437200 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 83462400 ≤ (2 * (729 * (343 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 83462400 := by
    calc (437200 * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 83462400 =
          437200 * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ 437200 * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (437200 * 95041567) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (500094 * 83462400) * (q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (729 * (343 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 83462400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 729 * (343 * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro high xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, ha_eq⟩
  have he3 : e3 = 6 := (he3_eq rfl).symm
  have ha : a = 3 := (ha_eq rfl).symm
  subst e3 a
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  by_cases hp19 : p = 19
  · subst p
    exact high [(3,6),(7,3),(19,b)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)]
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
         (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
           (.cons ⟨hp, rfl, hb, by simp⟩ .nil)), rest, rfl⟩ hpair hn hW hdef
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 729 * (343 * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp31 : 31 ≤ p
  · exact FivePrimes.bound31 hp hq1 hq2 hq3 hq4 hp31 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 23 ∨ p = 29 := by
    interval_cases p <;> first | contradiction | norm_num at hp ⊢
  rcases hcases with rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
