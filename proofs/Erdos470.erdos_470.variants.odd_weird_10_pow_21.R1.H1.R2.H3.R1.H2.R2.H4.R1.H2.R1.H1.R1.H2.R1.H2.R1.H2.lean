import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-
The three assumptions handle the square exponent, the high exponents and the
cubic with a second factor of 7. The exceptional fourth prime 13 is incompatible
with deficiency in the latter two ranges. For the 218 remaining triples,
start with [46,1715] at 2079 = 3³·7·11. Lift the interval through 11,7,3 and
then through larger primes by approximating quotients with divisor sums with
gaps of at most two. Rule out 2,5,6,26 by divisibility and final prime windows.

Adapted from S105 by @adammcarter, PR #242664, with a different initial
interval, exceptional excesses and divisibility filter.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace Eleven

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

private def Ds : List ℕ := [2, 5, 6, 26]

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
  rcases hD with rfl | rfl | rfl | rfl <;> decide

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
    !(Nat.beq (q % 11) 0)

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

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (hlo13 : 13 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 11 → q % p ≠ 0 := by
    intro p hp hp13 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  have h11 := hne 11 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7, beqF h11]; rfl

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
    (hnext : ∀ q u' s', q % 2 = 1 → 13 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 13 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, hlo13, h => by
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
        rw [if_pos (wheelB_of hq hlo13)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd hlo13) 80 1 q (1 + q) (pow_one q).symm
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
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 13 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, hlo13 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd hlo13 h D hD ys hlen hhd hsol
    intro q u' s' hq hq13 hn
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

private def baseL : List ℕ := [693, 297, 231, 189, 99, 77, 63, 33, 27, 21, 11, 9, 7, 3, 1]

private def baseChk : Bool :=
  nodupBool baseL && baseL.all (fun d => Nat.beq (2079 % d) 0 && Nat.blt d 2079) &&
    (subsetSumIvs baseL).any (fun iv => Nat.ble iv.1 46 && Nat.ble 1715 iv.2)

private theorem baseChk_ok : baseChk = true := by decide +kernel

private lemma base_facts :
    ∀ t, 46 ≤ t → t ≤ 1715 → ∃ T ⊆ (2079 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok
  simp only [baseChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL (nodup_of_nodupBool h1)
  have hsub : baseL.toFinset ⊆ (2079 : ℕ).properDivisors := by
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 2079 % d = 0 ∧ d < 2079) {N : ℕ}
    (hN : 2079 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (2079 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 2079 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
    (ht0 : 0 < t) (hD : t ∉ Ds) : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
  interval_cases t <;> simp [Ds] at hD
  · exact ⟨{1}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9, 11}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 11, 21}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 11, 33}, small_sub (by decide) hN hN0, by decide⟩

private lemma sig189 : ∑ d ∈ Nat.divisors 189, d = 320 := by
  rw [show (189 : ℕ) = 3 ^ 3 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma base_sum : ∑ d ∈ (2079 : ℕ).properDivisors, d = 1761 := by
  have h := propsum (N := 189 * 11 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig189,
    show sigmaPE 11 1 = 12 by rfl, show 189 * 11 ^ 1 = 2079 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 320 * 12 = 1761 + 2079))

private lemma cov_base : Cov 2079 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact base_facts t h1 (by omega)

private lemma sub189 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 189) : R ⊆ Nat.divisors 189 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private lemma res11 : ∀ c, c < 11 →
    ∃ R ⊆ Nat.divisors 189, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub189 (by decide), by decide⟩
  · exact ⟨{1}, sub189 (by decide), by decide⟩
  · exact ⟨{189}, sub189 (by decide), by decide⟩
  · exact ⟨{3}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub189 (by decide), by decide⟩
  · exact ⟨{27}, sub189 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub189 (by decide), by decide⟩
  · exact ⟨{7}, sub189 (by decide), by decide⟩
  · exact ⟨{63}, sub189 (by decide), by decide⟩
  · exact ⟨{9}, sub189 (by decide), by decide⟩
  · exact ⟨{21}, sub189 (by decide), by decide⟩

private lemma cov11 : ∀ k, Cov (189 * 11 ^ (k + 1))
  | 0 => by
    rw [show 189 * 11 ^ (0 + 1) = 2079 by decide]
    exact cov_base
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 2079) (N := 189 * 11 ^ (k+1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at h
      rw [sig189]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (162 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 162 * x * x ≤ 162 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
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
  | u, s, (q, e) :: ys => 27 * u + 3 * q + 92 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    have hNB : NB ≤ 162 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have hu35 : 35 ≤ u := by
        by_contra! hu
        have hsmall := Nat.mul_le_mul (Nat.mul_le_mul_left 162 hu.le) hu.le
        exact (by decide : ¬ NB ≤ 162 * 35 * 35) (hNB.trans hsmall)
      have huq : 6 * u ≤ q := by omega
      have h1 : 162 * u * u ≤ 27 * (u * T) := by
        calc 162 * u * u = 27 * u * (6 * u) := by ring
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

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 27 * u - 92) / 3 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    27 * u + 3 * q + 92 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 27 * u - 92) / 3 < q := by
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
    (hnext : ∀ q u' s', q % 2 = 1 → 13 ≤ q → 49 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 13 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
      ∀ (q1 e1 : ℕ) (ys : List (ℕ × ℕ)), ys.length = k' → (hi = 0 ∨ q1 < hi) →
        CSol u s q ((q1, e1) :: ys) → NoFail (u * q1 ^ e1) (s * sigmaPE q1 e1) ys
  | 0, _, _, _, h => by simp [lqLoop] at h
  | f + 1, q, hodd, hlo13, h => by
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
        rw [if_pos (wheelB_of hq1 hlo13)] at h1
        rcases ys with _ | ⟨y, ys⟩
        · trivial
        · obtain ⟨-, -, -, hdef, hrest⟩ := hc
          exact leLoop_sound hq1 hinv (hnext q · · hodd hlo13) 80 1 q (1 + q) (pow_one q).symm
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
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 13 ≤ lo → LGh k u s lo hi
  | 0, _, _, _, _, _, _, _ => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨y, ys⟩
    · exact False.elim hc
    · simp at hlen
  | 1, u, s, lo, hi, h, _, hlo13 => by
    intro _ ys hlen _ hc
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · have h' : nodeOK 1 u s lo = true := h
      refine ⟨nodeOK_sound h' (by omega) hlen hc, ?_⟩
      have : ys = [] := by simpa using hlen
      subst this
      trivial
  | k + 2, u, s, lo, hi, h, hodd, hlo13 => by
    intro hinv ys hlen hhd hc
    change (nodeOK (k + 2) u s lo && lqLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || lchk sk (k + 1) u' s' lo' 0) 1000000 lo) = true at h
    rw [Bool.and_eq_true] at h
    rcases ys with _ | ⟨⟨q, e⟩, ys⟩
    · exact False.elim hc
    · refine ⟨nodeOK_sound h.1 (by omega) hlen hc, ?_⟩
      have hl : ys.length = k + 1 := by simp at hlen; omega
      refine lqLoop_sound (k' := k + 1) hinv ?_ 1000000 lo hodd hlo13 h.2 q e ys hl
        (hhd (q, e) (by simp)) hc
      intro q' u' s' hqo hq13 hinv' hn ys' hlen' hc'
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

private lemma approximate (j : ℕ) (h : j ≤ 80) :
    ∃ U ⊆ (2079 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 2 := by
  have cert : ∀ i : Fin 81, (subsetSumIvs baseL).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 2)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 2)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL, 2079 % d = 0 ∧ d < 2079 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 2079 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 3*q + 92 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 46 ≤ t) (ht' : t < 46*q + (46 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 46) / q
  have hj : j ≤ 80 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 46 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 46 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 46) q
    have hm := Nat.mod_lt (t - 46) hp.pos
    unfold j
    omega
  have hupper := Nat.mul_le_mul_left q hhi
  rw [Nat.mul_add] at hupper
  obtain ⟨T,hT,hs⟩ := hcov (t - q * ∑ d ∈ U, d) (by omega) (by rw [Nat.mul_succ] at hh; omega)
  have hdis : Disjoint T (U.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro d ht hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact hnd ((dvd_mul_right q x).trans (Nat.mem_properDivisors.mp (hT ht)).1)
  refine ⟨T ∪ U.image (q * ·), ?_, ?_⟩
  · rw [(prop_eq (k := k) hp hnd hM).1]
    exact Finset.union_subset_union (hT.trans Nat.properDivisors_subset_divisors)
      (Finset.image_mono _ (hsub.trans (prop_mono (N := M * q ^ k) ⟨q ^ k, rfl⟩ (Nat.mul_ne_zero hM.ne' (pow_pos hp.pos _).ne'))))
  · rw [Finset.sum_union hdis, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      ← Finset.mul_sum, hs]
    omega

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q) (hnd : ¬ q ∣ M) (hd : 2079 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 3 * q + 92 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq13 hnd hd hM hcov hbig k
    refine cov_lift hq hnd hM (46 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 46 < q * (46 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 46 q
        have := Nat.mod_lt 46 hq.pos
        omega
      have hhi := Nat.mul_div_le 46 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (46 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 2079).trans hd) hM
      have hs : 693 ≤ ∑ d ∈ M.properDivisors, d := by
        have := Nat.le_of_dvd hM hd
        omega
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hq13
      nlinarith [Nat.mul_le_mul_left x hs, Nat.mul_le_mul_left (13 + x) h1]

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 77 ≤ u0) (hS0 : ∑ d ∈ (27 * u0).divisors, d = S0)
    (hcov0 : Cov (27 * u0)) (h2079 : 2079 ∣ 27 * u0)
    (nd0 : ∀ q, q.Prime → 13 ≤ q → ¬ q ∣ 27 * u0)
    (hroot : Good 4 u0 S0 13 NB) (hlift : LG 4 u0 S0 13)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 13 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
  have hb1 : 77 * 13 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans hlo g1)
  have hb2 : 77 * 13 * 15 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 77 * 13 * 15 * 17 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 77 * 13 * 15 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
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
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h2079 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 13 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have hd : ∀ u, 2079 ∣ 27 * (u0 * u) := fun u => by rw [← mul_assoc]; exact h2079.trans (dvd_mul_right _ _)
  have L1 : 3 * q1 + 92 ≤ ∑ d ∈ (27 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) h2079 (by omega) hcov0 L1 e1
  rw [show 27 * u0 * q1 ^ e1 = 27 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 3 * q2 + 92 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (hd _) (by omega) cov1 L2 e2
  rw [show 27 * (u0 * q1 ^ e1) * q2 ^ e2 = 27 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 3 * q3 + 92 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (by rw [mul_assoc u0]; exact hd _) (by omega) cov2 L3 e3
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 3 * q4 + 92 ≤ ∑ d ∈ (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (by rw [mul_assoc u0, mul_assoc u0]; exact hd _) (by omega) cov3 L4 e4
  rw [show 27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (27 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs




private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

private lemma low_lift {m p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7)
    (hnd : ¬ p ∣ m) (hm : 0 < m) (hk : 7 ≤ p ^ k) (hb : 2079 ∣ m * p ^ k)
    (hs : ∑ d ∈ m.divisors, d ≤ 4 * m) (hc : Cov (m * p ^ k))
    (hr : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ 13 ∧ (∑ d ∈ R, d) % p = c) :
    Cov (m * p ^ (k + 1)) := by
  refine cov_lift hp hnd hm 13 hc hr ?_ ?_
  · intro t ht hu
    obtain ⟨T,hT,hs⟩ := base_facts t ht (by omega)
    exact ⟨T, hT.trans (prop_mono (hb.trans ⟨p, by rw [pow_succ, mul_assoc]⟩) (by positivity)), hs⟩
  · have h3 := three_le_prop ((by decide : 3 ∣ 2079).trans hb) (by positivity)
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

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (27 * (7 * 11 ^ b)) := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
  rw [← mul_assoc]
  exact cov11 j

private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2079 ∣ 27 * (7 ^ a * 11 ^ b) := by
  exact Nat.mul_dvd_mul_left 27 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 11 hb))

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (27 * 11 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 27 * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 27) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (by decide) (by decide) (by decide) hn (by positivity)
      (pow_ge_self (by decide) (Nat.succ_pos k)) ?_ ?_ (cov7 hb k) ?_
    · rw [show 27 * 11 ^ b * 7 ^ (k + 1) = 27 * (7 ^ (k + 1) * 11 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    · exact sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) (by decide) 3 b
    · exact residues7 (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 27) _)

private lemma cov3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ k, Cov (7 ^ a * 11 ^ b * 3 ^ (3 + k))
  | 0 => by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a-1, by omega⟩
    rw [show 7 ^ (j+1) * 11 ^ b * 3 ^ (3+0) = 27 * 11 ^ b * 7 ^ (j+1) by ring]
    exact cov7 hb j
  | k + 1 => by
    have hn : ¬ 3 ∣ 7 ^ a * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 3).dvd_mul.mp h with h | h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    refine low_lift (k := 3 + k) (by decide) (by decide) (by decide) hn (by positivity) ?_ ?_
      (sig_pair (by decide) (by decide) (by decide) _ _) (cov3 ha hb k) ?_
    · exact (by decide : 7 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show 7 ^ a * 11 ^ b * 3 ^ (3 + k) = 27 * (7 ^ a * 11 ^ b) * 3 ^ k by ring]
      exact dvd_mul_of_dvd_left (base_dvd ha hb) _
    · exact residues3 (by positivity) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 7 ha) _)



/- A seed records both certificates for a single triple of exponents. -/

/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 77462693 4174414080 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 77462693 4174414080 61 861 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 77462693 4174414080 861 NB (by decide +kernel) rfl (by decide)))

private theorem near1 : Good 2 1357433 73090560 63 NB :=
  (chkN_sound [] sk_nil 2 1357433 73090560 63 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 5051008193 272043064320 63 NB :=
  (chkN_sound [] sk_nil 2 5051008193 272043064320 63 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 308111499773 16594628102400 63 NB :=
  (chkN_sound [] sk_nil 2 308111499773 16594628102400 63 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 112177373 6027613440 73 NB :=
  (chkN_sound [] sk_nil 2 112177373 6027613440 73 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 1624469 87237120 75 NB :=
  (chkN_sound [] sk_nil 2 1624469 87237120 75 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 8656795301 464973849600 75 NB :=
  (chkN_sound [] sk_nil 2 8656795301 464973849600 75 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 631946056973 33943092199680 75 NB :=
  (chkN_sound [] sk_nil 2 631946056973 33943092199680 75 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 1757987 94310400 81 NB :=
  (chkN_sound [] sk_nil 2 1757987 94310400 81 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 10971596867 588685516800 81 NB :=
  (chkN_sound [] sk_nil 2 10971596867 588685516800 81 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 866756152493 46506157006080 81 NB :=
  (chkN_sound [] sk_nil 2 866756152493 46506157006080 81 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 1396203088973 74806090932480 91 NB :=
  (chkN_sound [] sk_nil 2 1396203088973 74806090932480 91 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 227002853 12146000640 103 NB :=
  (chkN_sound [] sk_nil 2 227002853 12146000640 103 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 2315656103453 123901472774400 103 NB :=
  (chkN_sound [] sk_nil 2 2315656103453 123901472774400 103 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 2292059 122603520 105 NB :=
  (chkN_sound [] sk_nil 2 2292059 122603520 105 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 24316453931 1300823347200 105 NB :=
  (chkN_sound [] sk_nil 2 24316453931 1300823347200 105 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 2916914361053 155984923034880 109 NB :=
  (chkN_sound [] sk_nil 2 2916914361053 155984923034880 109 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 3141192556733 167949352577280 111 NB :=
  (chkN_sound [] sk_nil 2 3141192556733 167949352577280 111 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 284148557 15187511040 115 NB :=
  (chkN_sound [] sk_nil 2 284148557 15187511040 115 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 2826131 150896640 129 NB :=
  (chkN_sound [] sk_nil 2 2826131 150896640 129 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 5788998696173 309113277185280 129 NB :=
  (chkN_sound [] sk_nil 2 5788998696173 309113277185280 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 3 22253 1178880 19 NB :=
  (good_split (chkN_sound [(2, 77462693, 4174414080, 61), (2, 1357433, 73090560, 63), (2, 5051008193, 272043064320, 63), (2, 308111499773, 16594628102400, 63), (2, 112177373, 6027613440, 73), (2, 1624469, 87237120, 75), (2, 8656795301, 464973849600, 75), (2, 631946056973, 33943092199680, 75), (2, 1757987, 94310400, 81), (2, 10971596867, 588685516800, 81), (2, 866756152493, 46506157006080, 81)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 sk_nil))))))))))) 3 22253 1178880 19 81 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1396203088973, 74806090932480, 91), (2, 227002853, 12146000640, 103), (2, 2315656103453, 123901472774400, 103), (2, 2292059, 122603520, 105), (2, 24316453931, 1300823347200, 105), (2, 2916914361053, 155984923034880, 109), (2, 3141192556733, 167949352577280, 111), (2, 284148557, 15187511040, 115), (2, 2826131, 150896640, 129), (2, 5788998696173, 309113277185280, 129)] (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil)))))))))) 3 22253 1178880 81 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22253 1178880 129 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 2 22386718277 1206650423040 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 22386718277 1206650423040 61 1009 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 22386718277 1206650423040 1009 NB (by decide +kernel) rfl (by decide)))

private theorem near23 : Good 2 392298137 21127457280 63 NB :=
  (chkN_sound [] sk_nil 2 392298137 21127457280 63 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 1459741367777 78636395996160 63 NB :=
  (chkN_sound [] sk_nil 2 1459741367777 78636395996160 63 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 32419260797 1742333694720 73 NB :=
  (chkN_sound [] sk_nil 2 32419260797 1742333694720 73 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 469471541 25216642560 75 NB :=
  (chkN_sound [] sk_nil 2 469471541 25216642560 75 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 2501813841989 134404704844800 75 NB :=
  (chkN_sound [] sk_nil 2 2501813841989 134404704844800 75 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 182632410465197 9811543794435840 75 NB :=
  (chkN_sound [] sk_nil 2 182632410465197 9811543794435840 75 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 508058243 27261235200 81 NB :=
  (chkN_sound [] sk_nil 2 508058243 27261235200 81 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 3170791494563 170164630118400 81 NB :=
  (chkN_sound [] sk_nil 2 3170791494563 170164630118400 81 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 250492528070477 13443006120119040 81 NB :=
  (chkN_sound [] sk_nil 2 250492528070477 13443006120119040 81 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 65603824517 3510906328320 103 NB :=
  (chkN_sound [] sk_nil 2 65603824517 3510906328320 103 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 662405051 35439605760 105 NB :=
  (chkN_sound [] sk_nil 2 662405051 35439605760 105 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 7027455186059 376014217113600 105 NB :=
  (chkN_sound [] sk_nil 2 7027455186059 376014217113600 105 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 842988250344317 45088788452893440 109 NB :=
  (chkN_sound [] sk_nil 2 842988250344317 45088788452893440 109 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 907804648895837 48547210088144640 111 NB :=
  (chkN_sound [] sk_nil 2 907804648895837 48547210088144640 111 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 82118932973 4390081163520 115 NB :=
  (chkN_sound [] sk_nil 2 82118932973 4390081163520 115 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 816751859 43617976320 129 NB :=
  (chkN_sound [] sk_nil 2 816751859 43617976320 129 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 13173390733811 703557958041600 129 NB :=
  (chkN_sound [] sk_nil 2 13173390733811 703557958041600 129 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 1673020623193997 89351861012048640 129 NB :=
  (chkN_sound [] sk_nil 2 1673020623193997 89351861012048640 129 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 110364398837 5892856753920 133 NB :=
  (chkN_sound [] sk_nil 2 110364398837 5892856753920 133 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 1893963448441757 101127359735059200 133 NB :=
  (chkN_sound [] sk_nil 2 1893963448441757 101127359735059200 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near43 : Good 3 6431117 340765440 19 NB :=
  (good_split (chkN_sound [(2, 22386718277, 1206650423040, 61), (2, 392298137, 21127457280, 63), (2, 1459741367777, 78636395996160, 63), (2, 32419260797, 1742333694720, 73), (2, 469471541, 25216642560, 75), (2, 2501813841989, 134404704844800, 75), (2, 182632410465197, 9811543794435840, 75), (2, 508058243, 27261235200, 81), (2, 3170791494563, 170164630118400, 81), (2, 250492528070477, 13443006120119040, 81)] (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 sk_nil)))))))))) 3 6431117 340765440 19 81 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 65603824517, 3510906328320, 103), (2, 662405051, 35439605760, 105), (2, 7027455186059, 376014217113600, 105), (2, 842988250344317, 45088788452893440, 109), (2, 907804648895837, 48547210088144640, 111), (2, 82118932973, 4390081163520, 115), (2, 816751859, 43617976320, 129), (2, 13173390733811, 703557958041600, 129), (2, 1673020623193997, 89351861012048640, 129), (2, 110364398837, 5892856753920, 133), (2, 1893963448441757, 101127359735059200, 133)] (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 sk_nil))))))))))) 3 6431117 340765440 81 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6431117 340765440 133 NB (by decide +kernel) rfl (by decide))))

private theorem near44 : Good 2 6469761582053 348722217012480 61 NB :=
  (chkN_sound [] sk_nil 2 6469761582053 348722217012480 61 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 113374161593 6105839439360 63 NB :=
  (chkN_sound [] sk_nil 2 113374161593 6105839439360 63 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 146828832227 7878502502400 81 NB :=
  (chkN_sound [] sk_nil 2 146828832227 7878502502400 81 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 916358741928707 49177612619980800 81 NB :=
  (chkN_sound [] sk_nil 2 916358741928707 49177612619980800 81 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 12803845888757 686709974365440 85 NB :=
  (chkN_sound [] sk_nil 2 12803845888757 686709974365440 85 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 14721913671773 788933544334080 91 NB :=
  (chkN_sound [] sk_nil 2 14721913671773 788933544334080 91 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 18959505285413 1014652641027840 103 NB :=
  (chkN_sound [] sk_nil 2 18959505285413 1014652641027840 103 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 191435059739 10242053253120 105 NB :=
  (chkN_sound [] sk_nil 2 191435059739 10242053253120 105 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 23732371629197 1268734346730240 115 NB :=
  (chkN_sound [] sk_nil 2 23732371629197 1268734346730240 115 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 236041287251 12605604003840 129 NB :=
  (chkN_sound [] sk_nil 2 236041287251 12605604003840 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near54 : Good 3 1858592813 98481281280 19 NB :=
  (good_split (chkN_sound [(2, 6469761582053, 348722217012480, 61), (2, 113374161593, 6105839439360, 63), (2, 146828832227, 7878502502400, 81), (2, 916358741928707, 49177612619980800, 81), (2, 12803845888757, 686709974365440, 85), (2, 14721913671773, 788933544334080, 91), (2, 18959505285413, 1014652641027840, 103), (2, 191435059739, 10242053253120, 105), (2, 23732371629197, 1268734346730240, 115), (2, 236041287251, 12605604003840, 129)] (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 sk_nil)))))))))) 3 1858592813 98481281280 19 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1858592813 98481281280 129 NB (by decide +kernel) rfl (by decide)))

private theorem near55 : Good 2 32765132700377 1764587602260480 63 NB :=
  (chkN_sound [] sk_nil 2 32765132700377 1764587602260480 63 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 3 537133322957 28461090359040 19 NB :=
  (chkN_sound [(2, 32765132700377, 1764587602260480, 63)] (sk_cons near55 sk_nil) 3 537133322957 28461090359040 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near57 : Good 2 3753657736367 202521337881600 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 3753657736367 202521337881600 39 1471 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3753657736367 202521337881600 1471 NB (by decide +kernel) rfl (by decide)))

private theorem near58 : Good 2 2459303 132326400 43 NB :=
  (chkN_sound [] sk_nil 2 2459303 132326400 43 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 4134088343 222443904000 43 NB :=
  (chkN_sound [] sk_nil 2 4134088343 222443904000 43 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 3231767 173337600 49 NB :=
  (chkN_sound [] sk_nil 2 3231767 173337600 49 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 15769992026327 845840340249600 49 NB :=
  (chkN_sound [] sk_nil 2 15769992026327 845840340249600 49 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 32426460331727 1734957991142400 55 NB :=
  (chkN_sound [] sk_nil 2 32426460331727 1734957991142400 55 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 5092703 271948800 61 NB :=
  (chkN_sound [] sk_nil 2 5092703 271948800 61 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 61710120716783 3295317828172800 61 NB :=
  (chkN_sound [] sk_nil 2 61710120716783 3295317828172800 61 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 89243 4761600 63 NB :=
  (chkN_sound [] sk_nil 2 89243 4761600 63 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 332073203 17722675200 63 NB :=
  (chkN_sound [] sk_nil 2 332073203 17722675200 63 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 20256465383 1081083264000 63 NB :=
  (chkN_sound [] sk_nil 2 20256465383 1081083264000 63 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 75374307690143 4022710830105600 63 NB :=
  (chkN_sound [] sk_nil 2 75374307690143 4022710830105600 63 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 106799 5683200 75 NB :=
  (chkN_sound [] sk_nil 2 106799 5683200 75 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 41546626583 2211276364800 75 NB :=
  (chkN_sound [] sk_nil 2 41546626583 2211276364800 75 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 221401973060807 11783891753702400 75 NB :=
  (chkN_sound [] sk_nil 2 221401973060807 11783891753702400 75 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 115577 6144000 81 NB :=
  (chkN_sound [] sk_nil 2 115577 6144000 81 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 721316057 38350848000 81 NB :=
  (chkN_sound [] sk_nil 2 721316057 38350848000 81 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 56983968503 3029717068800 81 NB :=
  (chkN_sound [] sk_nil 2 56983968503 3029717068800 81 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 355636947427223 18908464232524800 81 NB :=
  (chkN_sound [] sk_nil 2 355636947427223 18908464232524800 81 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 69431523623 3689247820800 85 NB :=
  (chkN_sound [] sk_nil 2 69431523623 3689247820800 85 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 478313766238847 25415228243942400 85 NB :=
  (chkN_sound [] sk_nil 2 478313766238847 25415228243942400 85 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 11588423 615244800 91 NB :=
  (chkN_sound [] sk_nil 2 11588423 615244800 91 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 91791898583 4873360972800 91 NB :=
  (chkN_sound [] sk_nil 2 91791898583 4873360972800 91 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 727083628675943 38601892272460800 91 NB :=
  (chkN_sound [] sk_nil 2 727083628675943 38601892272460800 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 3 1463 76800 21 NB :=
  (good_split (chkN_sound [(2, 3753657736367, 202521337881600, 39), (2, 2459303, 132326400, 43), (2, 4134088343, 222443904000, 43), (2, 3231767, 173337600, 49), (2, 15769992026327, 845840340249600, 49), (2, 32426460331727, 1734957991142400, 55), (2, 5092703, 271948800, 61), (2, 61710120716783, 3295317828172800, 61), (2, 89243, 4761600, 63), (2, 332073203, 17722675200, 63), (2, 20256465383, 1081083264000, 63), (2, 75374307690143, 4022710830105600, 63)] (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 sk_nil)))))))))))) 3 1463 76800 21 63 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 106799, 5683200, 75), (2, 41546626583, 2211276364800, 75), (2, 221401973060807, 11783891753702400, 75), (2, 115577, 6144000, 81), (2, 721316057, 38350848000, 81), (2, 56983968503, 3029717068800, 81), (2, 355636947427223, 18908464232524800, 81), (2, 69431523623, 3689247820800, 85), (2, 478313766238847, 25415228243942400, 85), (2, 11588423, 615244800, 91), (2, 91791898583, 4873360972800, 91), (2, 727083628675943, 38601892272460800, 91)] (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 sk_nil)))))))))))) 3 1463 76800 63 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1463 76800 91 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 2 887808383 47902156800 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 887808383 47902156800 43 1415 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 887808383 47902156800 1415 2067 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 887808383 47902156800 2067 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near83 : Good 2 1492405891823 80524693248000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 1492405891823 80524693248000 43 1511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1492405891823 80524693248000 1511 2439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1492405891823 80524693248000 2439 NB (by decide +kernel) rfl (by decide))))

private theorem near84 : Good 2 1805615816543 97311188121600 45 NB :=
  (chkN_sound [] sk_nil 2 1805615816543 97311188121600 45 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 1166667887 62748211200 49 NB :=
  (chkN_sound [] sk_nil 2 1166667887 62748211200 49 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 35385581 1890508800 69 NB :=
  (chkN_sound [] sk_nil 2 35385581 1890508800 69 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 158845873109 8488384512000 69 NB :=
  (chkN_sound [] sk_nil 2 158845873109 8488384512000 69 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 10642673498303 568721790105600 69 NB :=
  (chkN_sound [] sk_nil 2 10642673498303 568721790105600 69 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 2662368863 142149580800 73 NB :=
  (chkN_sound [] sk_nil 2 2662368863 142149580800 73 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 38554439 2057318400 75 NB :=
  (chkN_sound [] sk_nil 2 38554439 2057318400 75 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 205456605431 10965507072000 75 NB :=
  (chkN_sound [] sk_nil 2 205456605431 10965507072000 75 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 14998332196463 800482044057600 75 NB :=
  (chkN_sound [] sk_nil 2 14998332196463 800482044057600 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 3 528143 27801600 21 NB :=
  (good_split (chkN_sound [(2, 887808383, 47902156800, 43), (2, 1492405891823, 80524693248000, 43), (2, 1805615816543, 97311188121600, 45), (2, 1166667887, 62748211200, 49), (2, 35385581, 1890508800, 69), (2, 158845873109, 8488384512000, 69), (2, 10642673498303, 568721790105600, 69), (2, 2662368863, 142149580800, 73), (2, 38554439, 2057318400, 75), (2, 205456605431, 10965507072000, 75), (2, 14998332196463, 800482044057600, 75)] (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 sk_nil))))))))))) 3 528143 27801600 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 528143 27801600 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near94 : Good 2 16868359277 910147595520 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 16868359277 910147595520 43 1487 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 16868359277 910147595520 1487 2415 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 16868359277 910147595520 2415 NB (by decide +kernel) rfl (by decide))))

private theorem near95 : Good 2 28355711944637 1529980293907200 43 NB :=
  (chkN_sound [] sk_nil 2 28355711944637 1529980293907200 43 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 34306700514317 1848926015082240 45 NB :=
  (chkN_sound [] sk_nil 2 34306700514317 1848926015082240 45 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 2277690099377 121897446159360 63 NB :=
  (chkN_sound [] sk_nil 2 2277690099377 121897446159360 63 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 138939096061997 7435744743955200 63 NB :=
  (chkN_sound [] sk_nil 2 138939096061997 7435744743955200 63 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 672326039 35919928320 69 NB :=
  (chkN_sound [] sk_nil 2 672326039 35919928320 69 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 3018071589071 161280478156800 69 NB :=
  (chkN_sound [] sk_nil 2 3018071589071 161280478156800 69 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 202210796467757 10805792564739840 69 NB :=
  (chkN_sound [] sk_nil 2 202210796467757 10805792564739840 69 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 50585008397 2700861669120 73 NB :=
  (chkN_sound [] sk_nil 2 50585008397 2700861669120 73 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 732534341 39089333760 75 NB :=
  (chkN_sound [] sk_nil 2 732534341 39089333760 75 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 3903675503189 208346148940800 75 NB :=
  (chkN_sound [] sk_nil 2 3903675503189 208346148940800 75 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 284968311732797 15209269400912640 75 NB :=
  (chkN_sound [] sk_nil 2 284968311732797 15209269400912640 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 3 10034717 528234240 21 NB :=
  (good_split (chkN_sound [(2, 16868359277, 910147595520, 43), (2, 28355711944637, 1529980293907200, 43), (2, 34306700514317, 1848926015082240, 45), (2, 2277690099377, 121897446159360, 63), (2, 138939096061997, 7435744743955200, 63), (2, 672326039, 35919928320, 69), (2, 3018071589071, 161280478156800, 69), (2, 202210796467757, 10805792564739840, 69), (2, 50585008397, 2700861669120, 73), (2, 732534341, 39089333760, 75), (2, 3903675503189, 208346148940800, 75), (2, 284968311732797, 15209269400912640, 75)] (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 sk_nil)))))))))))) 3 10034717 528234240 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10034717 528234240 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 2 6089477698997 328563414309120 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 6089477698997 328563414309120 43 1511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6089477698997 328563414309120 1511 2439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6089477698997 328563414309120 2439 NB (by decide +kernel) rfl (by decide))))

private theorem near108 : Good 2 242709700079 12967099345920 69 NB :=
  (chkN_sound [] sk_nil 2 242709700079 12967099345920 69 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 18261188031317 975011455230720 73 NB :=
  (chkN_sound [] sk_nil 2 18261188031317 975011455230720 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near110 : Good 3 3622532837 190692637440 21 NB :=
  (good_split (chkN_sound [(2, 6089477698997, 328563414309120, 43), (2, 242709700079, 12967099345920, 69), (2, 18261188031317, 975011455230720, 73)] (sk_cons near107 (sk_cons near108 (sk_cons near109 sk_nil))) 3 3622532837 190692637440 21 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3622532837 190692637440 73 NB (by decide +kernel) rfl (by decide)))

private theorem near111 : Good 2 4198515558083 224635927142400 63 NB :=
  (chkN_sound [] sk_nil 2 4198515558083 224635927142400 63 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 346962572595023 18525217669017600 73 NB :=
  (chkN_sound [] sk_nil 2 346962572595023 18525217669017600 73 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 5024453044919 268113848524800 75 NB :=
  (chkN_sound [] sk_nil 2 5024453044919 268113848524800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 3 68828123903 3623160115200 21 NB :=
  (good_split (chkN_sound [(2, 4198515558083, 224635927142400, 63), (2, 346962572595023, 18525217669017600, 73), (2, 5024453044919, 268113848524800, 75)] (sk_cons near111 (sk_cons near112 (sk_cons near113 sk_nil))) 3 68828123903 3623160115200 21 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 68828123903 3623160115200 77 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 2 18121663637 978511223040 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 31 1751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 1751 3471 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 3471 5191 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 5191 6911 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 6911 8631 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 8631 10351 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 10351 12071 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 12071 13791 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 13791 15511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 15511 17001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 17001 17953 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 17953 18941 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 18941 19881 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 19881 20845 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 20845 21797 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 21797 22755 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 22755 23755 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 23755 24707 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 24707 25671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 25671 26631 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 26631 27607 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 27607 28581 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 28581 29545 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 29545 30519 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 30519 31485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 18121663637 978511223040 31485 32437 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 18121663637 978511223040 32437 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))))

private theorem near116 : Good 2 15240319118717 822961641603840 31 NB :=
  (chkN_sound [] sk_nil 2 15240319118717 822961641603840 31 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 667980467 35949895680 33 NB :=
  (chkN_sound [] sk_nil 2 667980467 35949895680 33 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 641929228787 34583799644160 33 NB :=
  (chkN_sound [] sk_nil 2 641929228787 34583799644160 33 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 47598995213 2535591079680 49 NB :=
  (chkN_sound [] sk_nil 2 47598995213 2535591079680 49 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 75007742117 3978080643840 61 NB :=
  (chkN_sound [] sk_nil 2 75007742117 3978080643840 61 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 1314413177 69652922880 63 NB :=
  (chkN_sound [] sk_nil 2 1314413177 69652922880 63 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 4890931431617 259248178959360 63 NB :=
  (chkN_sound [] sk_nil 2 4890931431617 259248178959360 63 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 298346817328637 15814140039955200 63 NB :=
  (chkN_sound [] sk_nil 2 298346817328637 15814140039955200 63 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 1443699719 76393528320 69 NB :=
  (chkN_sound [] sk_nil 2 1443699719 76393528320 69 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 6480768038591 343006942156800 69 NB :=
  (chkN_sound [] sk_nil 2 6480768038591 343006942156800 69 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 434211458585597 22981466247939840 69 NB :=
  (chkN_sound [] sk_nil 2 434211458585597 22981466247939840 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 3 21547757 1123434240 25 NB :=
  (good_split (chkN_sound [(2, 18121663637, 978511223040, 31), (2, 15240319118717, 822961641603840, 31), (2, 667980467, 35949895680, 33), (2, 641929228787, 34583799644160, 33), (2, 47598995213, 2535591079680, 49), (2, 75007742117, 3978080643840, 61), (2, 1314413177, 69652922880, 63), (2, 4890931431617, 259248178959360, 63), (2, 298346817328637, 15814140039955200, 63), (2, 1443699719, 76393528320, 69), (2, 6480768038591, 343006942156800, 69), (2, 434211458585597, 22981466247939840, 69)] (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil)))))))))))) 3 21547757 1123434240 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21547757 1123434240 69 NB (by decide +kernel) rfl (by decide)))

private theorem near128 : Good 2 353361667043 19017497763840 33 NB :=
  (chkN_sound [] sk_nil 2 353361667043 19017497763840 33 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 695324570633 36846401917440 63 NB :=
  (chkN_sound [] sk_nil 2 695324570633 36846401917440 63 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 763717151351 40412182748160 69 NB :=
  (chkN_sound [] sk_nil 2 763717151351 40412182748160 69 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 3428326292414639 181450700539238400 69 NB :=
  (chkN_sound [] sk_nil 2 3428326292414639 181450700539238400 69 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 57461166566573 3038639564578560 73 NB :=
  (chkN_sound [] sk_nil 2 57461166566573 3038639564578560 73 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 832109732069 43977963578880 75 NB :=
  (chkN_sound [] sk_nil 2 832109732069 43977963578880 75 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 900502312787 47543744409600 81 NB :=
  (chkN_sound [] sk_nil 2 900502312787 47543744409600 81 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 78526081427717 4144031622101760 85 NB :=
  (chkN_sound [] sk_nil 2 78526081427717 4144031622101760 85 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 3 11398763453 594296805120 25 NB :=
  (chkN_sound [(2, 353361667043, 19017497763840, 33), (2, 695324570633, 36846401917440, 63), (2, 763717151351, 40412182748160, 69), (2, 3428326292414639, 181450700539238400, 69), (2, 57461166566573, 3038639564578560, 73), (2, 832109732069, 43977963578880, 75), (2, 900502312787, 47543744409600, 81), (2, 78526081427717, 4144031622101760, 85)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 sk_nil)))))))) 3 11398763453 594296805120 25 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 166148745067613 8819804264743680 39 NB :=
  (chkN_sound [] sk_nil 2 166148745067613 8819804264743680 39 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 6147503567501681 326332757798860800 39 NB :=
  (chkN_sound [] sk_nil 2 6147503567501681 326332757798860800 39 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 108856517 5762814720 43 NB :=
  (chkN_sound [] sk_nil 2 108856517 5762814720 43 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 182987805077 9687432019200 43 NB :=
  (chkN_sound [] sk_nil 2 182987805077 9687432019200 43 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 307602500334437 16284573364750080 43 NB :=
  (chkN_sound [] sk_nil 2 307602500334437 16284573364750080 43 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 221391296357 11706912272640 45 NB :=
  (chkN_sound [] sk_nil 2 221391296357 11706912272640 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 3 64757 3344640 31 NB :=
  (good_split (chkN_sound [(2, 166148745067613, 8819804264743680, 39), (2, 6147503567501681, 326332757798860800, 39), (2, 108856517, 5762814720, 43), (2, 182987805077, 9687432019200, 43), (2, 307602500334437, 16284573364750080, 43), (2, 221391296357, 11706912272640, 45)] (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 sk_nil)))))) 3 64757 3344640 31 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 64757 3344640 47 NB (by decide +kernel) rfl (by decide)))

private theorem near144 : Good 2 189577477397 9960682295040 61 NB :=
  (chkN_sound [] sk_nil 2 189577477397 9960682295040 61 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 3322098857 174403361280 63 NB :=
  (chkN_sound [] sk_nil 2 3322098857 174403361280 63 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 12361529846897 649129310684160 63 NB :=
  (chkN_sound [] sk_nil 2 12361529846897 649129310684160 63 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 754053320660717 39596890764691200 63 NB :=
  (chkN_sound [] sk_nil 2 754053320660717 39596890764691200 63 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 3 54460637 2812957440 31 NB :=
  (chkN_sound [(2, 189577477397, 9960682295040, 61), (2, 3322098857, 174403361280, 63), (2, 12361529846897, 649129310684160, 63), (2, 754053320660717, 39596890764691200, 63)] (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 sk_nil)))) 3 54460637 2812957440 31 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 5272883 277340160 49 NB :=
  (chkN_sound [] sk_nil 2 5272883 277340160 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 3 2387 122880 33 NB :=
  (good_split (chkN_sound [(2, 5272883, 277340160, 49)] (sk_cons near149 sk_nil) 3 2387 122880 33 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2387 122880 59 NB (by decide +kernel) rfl (by decide)))

private theorem near151 : Good 3 2118471286547 109170052792320 33 NB :=
  (chkN_sound [] sk_nil 3 2118471286547 109170052792320 33 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 3 2849 145920 39 NB :=
  (chkN_sound [] sk_nil 3 2849 145920 39 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 3 3900281 199910400 39 NB :=
  (chkN_sound [] sk_nil 3 3900281 199910400 39 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 3 7309754539241 374664475084800 39 NB :=
  (chkN_sound [] sk_nil 3 7309754539241 374664475084800 39 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 3 129437 6616320 43 NB :=
  (chkN_sound [] sk_nil 3 129437 6616320 43 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 3 217583597 11122195200 43 NB :=
  (chkN_sound [] sk_nil 3 217583597 11122195200 43 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 3 365758026557 18696410292480 43 NB :=
  (chkN_sound [] sk_nil 3 365758026557 18696410292480 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 4 77 3840 13 NB :=
  (good_split (chkN_sound [(3, 22253, 1178880, 19), (3, 6431117, 340765440, 19), (3, 1858592813, 98481281280, 19), (3, 537133322957, 28461090359040, 19), (3, 1463, 76800, 21), (3, 528143, 27801600, 21), (3, 10034717, 528234240, 21), (3, 3622532837, 190692637440, 21), (3, 68828123903, 3623160115200, 21), (3, 21547757, 1123434240, 25), (3, 11398763453, 594296805120, 25)] (sk_cons near21 (sk_cons near43 (sk_cons near54 (sk_cons near56 (sk_cons near81 (sk_cons near93 (sk_cons near106 (sk_cons near110 (sk_cons near114 (sk_cons near127 (sk_cons near136 sk_nil))))))))))) 4 77 3840 13 25 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 64757, 3344640, 31), (3, 54460637, 2812957440, 31), (3, 2387, 122880, 33), (3, 2118471286547, 109170052792320, 33), (3, 2849, 145920, 39), (3, 3900281, 199910400, 39), (3, 7309754539241, 374664475084800, 39), (3, 129437, 6616320, 43), (3, 217583597, 11122195200, 43), (3, 365758026557, 18696410292480, 43)] (sk_cons near143 (sk_cons near148 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 sk_nil)))))))))) 4 77 3840 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 77 3840 43 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 2 27467345213 1481812078080 103 NB :=
  (good_split (chkN_sound [] sk_nil 2 27467345213 1481812078080 103 1439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27467345213 1481812078080 1439 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 2 277339139 14957629440 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 277339139 14957629440 105 1221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 277339139 14957629440 1221 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near161 : Good 2 2942290925651 158700448358400 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 2942290925651 158700448358400 105 1417 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2942290925651 158700448358400 1417 NB (by decide +kernel) rfl (by decide)))

private theorem near162 : Good 2 34381975397 1852876346880 115 NB :=
  (chkN_sound [] sk_nil 2 34381975397 1852876346880 115 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 341961851 18409390080 129 NB :=
  (chkN_sound [] sk_nil 2 341961851 18409390080 129 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 46207931693 2487137364480 133 NB :=
  (chkN_sound [] sk_nil 2 46207931693 2487137364480 133 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 422740241 22724090880 159 NB :=
  (chkN_sound [] sk_nil 2 422740241 22724090880 159 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 438895919 23587031040 165 NB :=
  (chkN_sound [] sk_nil 2 438895919 23587031040 165 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 11661025671911 626707414732800 165 NB :=
  (chkN_sound [] sk_nil 2 11661025671911 626707414732800 165 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 75094283957 4035252011520 169 NB :=
  (chkN_sound [] sk_nil 2 75094283957 4035252011520 169 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 80587214477 4329514606080 175 NB :=
  (chkN_sound [] sk_nil 2 80587214477 4329514606080 175 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 519674309 27901731840 195 NB :=
  (chkN_sound [] sk_nil 2 519674309 27901731840 195 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 19357348335941 1039339511040000 195 NB :=
  (chkN_sound [] sk_nil 2 19357348335941 1039339511040000 195 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 104497617917 5610117803520 199 NB :=
  (chkN_sound [] sk_nil 2 104497617917 5610117803520 199 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 535829987 28764672000 201 NB :=
  (chkN_sound [] sk_nil 2 535829987 28764672000 201 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 21219403315187 1139138540544000 201 NB :=
  (chkN_sound [] sk_nil 2 21219403315187 1139138540544000 201 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 177844396037 9536495531520 259 NB :=
  (chkN_sound [] sk_nil 2 177844396037 9536495531520 259 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 194840169293 10446034460160 271 NB :=
  (chkN_sound [] sk_nil 2 194840169293 10446034460160 271 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 3 2692613 143823360 19 NB :=
  (good_split (chkN_sound [(2, 27467345213, 1481812078080, 103), (2, 277339139, 14957629440, 105), (2, 2942290925651, 158700448358400, 105), (2, 34381975397, 1852876346880, 115), (2, 341961851, 18409390080, 129)] (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 sk_nil))))) 3 2692613 143823360 19 131 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 46207931693, 2487137364480, 133), (2, 422740241, 22724090880, 159), (2, 438895919, 23587031040, 165), (2, 11661025671911, 626707414732800, 165), (2, 75094283957, 4035252011520, 169), (2, 80587214477, 4329514606080, 175), (2, 519674309, 27901731840, 195), (2, 19357348335941, 1039339511040000, 195), (2, 104497617917, 5610117803520, 199), (2, 535829987, 28764672000, 201), (2, 21219403315187, 1139138540544000, 201)] (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 sk_nil))))))))))) 3 2692613 143823360 131 201 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 177844396037, 9536495531520, 259), (2, 194840169293, 10446034460160, 271)] (sk_cons near175 (sk_cons near176 sk_nil)) 3 2692613 143823360 201 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near178 : Good 2 7938062766557 428330572055040 103 NB :=
  (good_split (chkN_sound [] sk_nil 2 7938062766557 428330572055040 103 1571 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7938062766557 428330572055040 1571 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near179 : Good 2 80151011171 4323631902720 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 80151011171 4323631902720 105 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 80151011171 4323631902720 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near180 : Good 2 9936390889733 535589901949440 115 NB :=
  (chkN_sound [] sk_nil 2 9936390889733 535589901949440 115 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 98826974939 5321393111040 129 NB :=
  (chkN_sound [] sk_nil 2 98826974939 5321393111040 129 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 117502938707 6319154319360 153 NB :=
  (chkN_sound [] sk_nil 2 117502938707 6319154319360 153 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 122171929649 6568594621440 159 NB :=
  (chkN_sound [] sk_nil 2 122171929649 6568594621440 159 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 21702248063573 1166424425909760 169 NB :=
  (chkN_sound [] sk_nil 2 21702248063573 1166424425909760 169 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 23289704983853 1251483568919040 175 NB :=
  (chkN_sound [] sk_nil 2 23289704983853 1251483568919040 175 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 178199820953 9561878246400 231 NB :=
  (chkN_sound [] sk_nil 2 178199820953 9561878246400 231 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 44449571932997 2384690861268480 241 NB :=
  (chkN_sound [] sk_nil 2 44449571932997 2384690861268480 241 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 192206793779 10310199152640 249 NB :=
  (chkN_sound [] sk_nil 2 192206793779 10310199152640 249 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 49025183056157 2629641237911040 253 NB :=
  (chkN_sound [] sk_nil 2 49025183056157 2629641237911040 253 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 3 778165157 41573383680 19 NB :=
  (good_split (chkN_sound [(2, 7938062766557, 428330572055040, 103), (2, 80151011171, 4323631902720, 105), (2, 9936390889733, 535589901949440, 115), (2, 98826974939, 5321393111040, 129), (2, 117502938707, 6319154319360, 153), (2, 122171929649, 6568594621440, 159), (2, 21702248063573, 1166424425909760, 169), (2, 23289704983853, 1251483568919040, 175)] (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 sk_nil)))))))) 3 778165157 41573383680 19 189 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 178199820953, 9561878246400, 231), (2, 44449571932997, 2384690861268480, 241), (2, 192206793779, 10310199152640, 249), (2, 49025183056157, 2629641237911040, 253)] (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 sk_nil)))) 3 778165157 41573383680 189 259 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 778165157 41573383680 259 NB (by decide +kernel) rfl (by decide))))

private theorem near191 : Good 2 23163642228419 1249530496880640 105 NB :=
  (chkN_sound [] sk_nil 2 23163642228419 1249530496880640 105 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 28560995757371 1537883688468480 129 NB :=
  (chkN_sound [] sk_nil 2 28560995757371 1537883688468480 129 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 43403717961989 2330854965335040 195 NB :=
  (chkN_sound [] sk_nil 2 43403717961989 2330854965335040 195 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 44753056344227 2402943263232000 201 NB :=
  (chkN_sound [] sk_nil 2 44753056344227 2402943263232000 201 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 47451733108703 2547119859025920 213 NB :=
  (chkN_sound [] sk_nil 2 47451733108703 2547119859025920 213 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 51499748255417 2763384752716800 231 NB :=
  (chkN_sound [] sk_nil 2 51499748255417 2763384752716800 231 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 55547763402131 2979649646407680 249 NB :=
  (chkN_sound [] sk_nil 2 55547763402131 2979649646407680 249 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 3 224889730373 12014716316160 19 NB :=
  (good_split (chkN_sound [(2, 23163642228419, 1249530496880640, 105), (2, 28560995757371, 1537883688468480, 129), (2, 43403717961989, 2330854965335040, 195), (2, 44753056344227, 2402943263232000, 201), (2, 47451733108703, 2547119859025920, 213), (2, 51499748255417, 2763384752716800, 231), (2, 55547763402131, 2979649646407680, 249)] (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 sk_nil))))))) 3 224889730373 12014716316160 19 251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 224889730373 12014716316160 251 NB (by decide +kernel) rfl (by decide)))

private theorem near199 : Good 2 616217063 33177753600 61 NB :=
  (chkN_sound [] sk_nil 2 616217063 33177753600 61 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 11860541 637132800 69 NB :=
  (chkN_sound [] sk_nil 2 11860541 637132800 69 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 892372943 47906764800 73 NB :=
  (chkN_sound [] sk_nil 2 892372943 47906764800 73 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 12922679 693350400 75 NB :=
  (chkN_sound [] sk_nil 2 12922679 693350400 75 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 5027141816543 269775716505600 75 NB :=
  (chkN_sound [] sk_nil 2 5027141816543 269775716505600 75 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 13984817 749568000 81 NB :=
  (chkN_sound [] sk_nil 2 13984817 749568000 81 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 87279242897 4678803456000 81 NB :=
  (chkN_sound [] sk_nil 2 87279242897 4678803456000 81 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 6895060188863 369625482393600 81 NB :=
  (chkN_sound [] sk_nil 2 6895060188863 369625482393600 81 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 8401214358383 450088234137600 85 NB :=
  (chkN_sound [] sk_nil 2 8401214358383 450088234137600 85 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 1402199183 75059865600 91 NB :=
  (chkN_sound [] sk_nil 2 1402199183 75059865600 91 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 11106819728543 594550038681600 91 NB :=
  (chkN_sound [] sk_nil 2 11106819728543 594550038681600 91 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 362610903809 19344850944000 129 NB :=
  (chkN_sound [] sk_nil 2 362610903809 19344850944000 129 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 46051584783743 2456796079257600 129 NB :=
  (chkN_sound [] sk_nil 2 46051584783743 2456796079257600 129 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 3037891703 162028492800 133 NB :=
  (chkN_sound [] sk_nil 2 3037891703 162028492800 133 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 66082870180943 3523026951321600 141 NB :=
  (chkN_sound [] sk_nil 2 66082870180943 3523026951321600 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near214 : Good 3 177023 9369600 21 NB :=
  (good_split (chkN_sound [(2, 616217063, 33177753600, 61), (2, 11860541, 637132800, 69), (2, 892372943, 47906764800, 73), (2, 12922679, 693350400, 75), (2, 5027141816543, 269775716505600, 75), (2, 13984817, 749568000, 81), (2, 87279242897, 4678803456000, 81), (2, 6895060188863, 369625482393600, 81), (2, 8401214358383, 450088234137600, 85), (2, 1402199183, 75059865600, 91), (2, 11106819728543, 594550038681600, 91)] (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 sk_nil))))))))))) 3 177023 9369600 21 91 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 362610903809, 19344850944000, 129), (2, 46051584783743, 2456796079257600, 129), (2, 3037891703, 162028492800, 133), (2, 66082870180943, 3523026951321600, 141)] (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 sk_nil)))) 3 177023 9369600 91 141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 177023 9369600 141 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 2 222454359743 12010346803200 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 222454359743 12010346803200 61 1781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 222454359743 12010346803200 1781 3501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 222454359743 12010346803200 3501 5221 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 222454359743 12010346803200 5221 6279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 222454359743 12010346803200 6279 7215 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 222454359743 12010346803200 7215 8155 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 222454359743 12010346803200 8155 9075 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 222454359743 12010346803200 9075 10015 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 222454359743 12010346803200 10015 10941 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 222454359743 12010346803200 10941 NB (by decide +kernel) rfl (by decide)))))))))))

private theorem near216 : Good 2 4281655301 230642073600 69 NB :=
  (chkN_sound [] sk_nil 2 4281655301 230642073600 69 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 19220350646189 1035582910464000 69 NB :=
  (chkN_sound [] sk_nil 2 19220350646189 1035582910464000 69 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 322146632423 17342248857600 73 NB :=
  (chkN_sound [] sk_nil 2 322146632423 17342248857600 73 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 4665087119 250992844800 75 NB :=
  (chkN_sound [] sk_nil 2 4665087119 250992844800 75 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 31507806685817 1693726851072000 81 NB :=
  (chkN_sound [] sk_nil 2 31507806685817 1693726851072000 81 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 3032838383376263 162931940757811200 85 NB :=
  (chkN_sound [] sk_nil 2 3032838383376263 162931940757811200 85 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 506193905063 27171671347200 91 NB :=
  (chkN_sound [] sk_nil 2 506193905063 27171671347200 91 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 4009561922004023 215227114002739200 91 NB :=
  (chkN_sound [] sk_nil 2 4009561922004023 215227114002739200 91 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 1096678904783 58654314393600 133 NB :=
  (chkN_sound [] sk_nil 2 1096678904783 58654314393600 133 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 10033132571 535903641600 159 NB :=
  (chkN_sound [] sk_nil 2 10033132571 535903641600 159 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 247306684742579 13210024765440000 159 NB :=
  (chkN_sound [] sk_nil 2 247306684742579 13210024765440000 159 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 10416564389 556254412800 165 NB :=
  (chkN_sound [] sk_nil 2 10416564389 556254412800 165 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 276757699251341 14779679748096000 165 NB :=
  (chkN_sound [] sk_nil 2 276757699251341 14779679748096000 165 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 1782254995367 95163597926400 169 NB :=
  (chkN_sound [] sk_nil 2 1782254995367 95163597926400 169 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 10799996207 576605184000 171 NB :=
  (chkN_sound [] sk_nil 2 10799996207 576605184000 171 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near231 : Good 3 63905303 3391795200 21 NB :=
  (good_split (chkN_sound [(2, 222454359743, 12010346803200, 61), (2, 4281655301, 230642073600, 69), (2, 19220350646189, 1035582910464000, 69), (2, 322146632423, 17342248857600, 73), (2, 4665087119, 250992844800, 75), (2, 31507806685817, 1693726851072000, 81), (2, 3032838383376263, 162931940757811200, 85), (2, 506193905063, 27171671347200, 91), (2, 4009561922004023, 215227114002739200, 91)] (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 sk_nil))))))))) 3 63905303 3391795200 21 93 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 1096678904783, 58654314393600, 133), (2, 10033132571, 535903641600, 159), (2, 247306684742579, 13210024765440000, 159), (2, 10416564389, 556254412800, 165), (2, 276757699251341, 14779679748096000, 165), (2, 1782254995367, 95163597926400, 169), (2, 10799996207, 576605184000, 171)] (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 sk_nil))))))) 3 63905303 3391795200 93 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near232 : Good 2 4226632835117 228198248148480 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 4226632835117 228198248148480 61 1781 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4226632835117 228198248148480 1781 NB (by decide +kernel) rfl (by decide)))

private theorem near233 : Good 2 81351450719 4382231255040 69 NB :=
  (chkN_sound [] sk_nil 2 81351450719 4382231255040 69 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 88636655261 4768898718720 75 NB :=
  (chkN_sound [] sk_nil 2 88636655261 4768898718720 75 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 95921859803 5155566182400 81 NB :=
  (chkN_sound [] sk_nil 2 95921859803 5155566182400 81 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 9617684196197 516265508590080 91 NB :=
  (chkN_sound [] sk_nil 2 9617684196197 516265508590080 91 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 12386061922157 663972479715840 103 NB :=
  (chkN_sound [] sk_nil 2 12386061922157 663972479715840 103 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 125062677971 6702236037120 105 NB :=
  (chkN_sound [] sk_nil 2 125062677971 6702236037120 105 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 15504129466133 830239489098240 115 NB :=
  (chkN_sound [] sk_nil 2 15504129466133 830239489098240 115 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 154203496139 8248905891840 129 NB :=
  (chkN_sound [] sk_nil 2 154203496139 8248905891840 129 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 20836899190877 1114440074903040 133 NB :=
  (chkN_sound [] sk_nil 2 20836899190877 1114440074903040 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 3 1214200757 64444577280 21 NB :=
  (good_split (chkN_sound [(2, 4226632835117, 228198248148480, 61), (2, 81351450719, 4382231255040, 69), (2, 88636655261, 4768898718720, 75), (2, 95921859803, 5155566182400, 81), (2, 9617684196197, 516265508590080, 91), (2, 12386061922157, 663972479715840, 103), (2, 125062677971, 6702236037120, 105), (2, 15504129466133, 830239489098240, 115), (2, 154203496139, 8248905891840, 129), (2, 20836899190877, 1114440074903040, 133)] (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil)))))))))) 3 1214200757 64444577280 21 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1214200757 64444577280 133 NB (by decide +kernel) rfl (by decide)))

private theorem near243 : Good 2 29367873709559 1581986120202240 69 NB :=
  (chkN_sound [] sk_nil 2 29367873709559 1581986120202240 69 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 45147626747531 2419508183838720 105 NB :=
  (chkN_sound [] sk_nil 2 45147626747531 2419508183838720 105 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 68817256304489 3675791279293440 159 NB :=
  (chkN_sound [] sk_nil 2 68817256304489 3675791279293440 159 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 71447215144151 3815378289899520 165 NB :=
  (chkN_sound [] sk_nil 2 71447215144151 3815378289899520 165 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 74077173983813 3954965300505600 171 NB :=
  (chkN_sound [] sk_nil 2 74077173983813 3954965300505600 171 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 3 438326473277 23264501767680 21 NB :=
  (chkN_sound [(2, 29367873709559, 1581986120202240, 69), (2, 45147626747531, 2419508183838720, 105), (2, 68817256304489, 3675791279293440, 159), (2, 71447215144151, 3815378289899520, 165), (2, 74077173983813, 3954965300505600, 171)] (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 sk_nil))))) 3 438326473277 23264501767680 21 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 3 8328202992263 442025534054400 21 NB :=
  (chkN_sound [] sk_nil 3 8328202992263 442025534054400 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near250 : Good 2 96469308089 5208241136640 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 96469308089 5208241136640 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 96469308089 5208241136640 1759 3479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 96469308089 5208241136640 3479 5001 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 96469308089 5208241136640 5001 5941 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 96469308089 5208241136640 5941 6873 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 96469308089 5208241136640 6873 7839 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 96469308089 5208241136640 7839 8779 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 96469308089 5208241136640 8779 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near251 : Good 2 4382835321557 236152617853440 43 NB :=
  (chkN_sound [] sk_nil 2 4382835321557 236152617853440 43 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 1014275697969149 54058801818777600 75 NB :=
  (chkN_sound [] sk_nil 2 1014275697969149 54058801818777600 75 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 205975009163 10964718182400 81 NB :=
  (chkN_sound [] sk_nil 2 205975009163 10964718182400 81 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 1285490032186283 68441770894540800 81 NB :=
  (chkN_sound [] sk_nil 2 1285490032186283 68441770894540800 81 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 17961542254733 955712248573440 85 NB :=
  (chkN_sound [] sk_nil 2 17961542254733 955712248573440 85 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 20652253766837 1097979466990080 91 NB :=
  (chkN_sound [] sk_nil 2 20652253766837 1097979466990080 91 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 2849043719464019 151236357889843200 105 NB :=
  (chkN_sound [] sk_nil 2 2849043719464019 151236357889843200 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near258 : Good 3 2607278597 137058977280 25 NB :=
  (good_split (chkN_sound [(2, 96469308089, 5208241136640, 39), (2, 4382835321557, 236152617853440, 43), (2, 1014275697969149, 54058801818777600, 75), (2, 205975009163, 10964718182400, 81), (2, 1285490032186283, 68441770894540800, 81), (2, 17961542254733, 955712248573440, 85), (2, 20652253766837, 1097979466990080, 91), (2, 2849043719464019, 151236357889843200, 105)] (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 sk_nil)))))))) 3 2607278597 137058977280 25 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2607278597 137058977280 105 NB (by decide +kernel) rfl (by decide)))

private theorem near259 : Good 3 1379250377813 72504210224640 25 NB :=
  (chkN_sound [] sk_nil 3 1379250377813 72504210224640 25 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 242903507 13057474560 33 NB :=
  (chkN_sound [] sk_nil 2 242903507 13057474560 33 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 233430270227 12561290526720 33 NB :=
  (chkN_sound [] sk_nil 2 233430270227 12561290526720 33 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 17308833773 920960002560 49 NB :=
  (chkN_sound [] sk_nil 2 17308833773 920960002560 49 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 39499244477 2086339607040 73 NB :=
  (chkN_sound [] sk_nil 2 39499244477 2086339607040 73 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 571998581 30195409920 75 NB :=
  (chkN_sound [] sk_nil 2 571998581 30195409920 75 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 3048180438149 160941534873600 75 NB :=
  (chkN_sound [] sk_nil 2 3048180438149 160941534873600 75 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 222517171984877 11748732453818880 75 NB :=
  (chkN_sound [] sk_nil 2 222517171984877 11748732453818880 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near267 : Good 3 7835597 408046080 31 NB :=
  (good_split (chkN_sound [(2, 242903507, 13057474560, 33), (2, 233430270227, 12561290526720, 33), (2, 17308833773, 920960002560, 49), (2, 39499244477, 2086339607040, 73), (2, 571998581, 30195409920, 75), (2, 3048180438149, 160941534873600, 75), (2, 222517171984877, 11748732453818880, 75)] (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 sk_nil))))))) 3 7835597 408046080 31 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7835597 408046080 77 NB (by decide +kernel) rfl (by decide)))

private theorem near268 : Good 2 333789952161281 17865992847820800 39 NB :=
  (chkN_sound [] sk_nil 2 333789952161281 17865992847820800 39 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 11077348026437 591300531632640 43 NB :=
  (chkN_sound [] sk_nil 2 11077348026437 591300531632640 43 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 14556729203093 774559082933760 49 NB :=
  (chkN_sound [] sk_nil 2 14556729203093 774559082933760 49 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 22938874765037 1215203239994880 61 NB :=
  (chkN_sound [] sk_nil 2 22938874765037 1215203239994880 61 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 441512384159 23336294922240 69 NB :=
  (chkN_sound [] sk_nil 2 441512384159 23336294922240 69 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 33218864605157 1754683469667840 73 NB :=
  (chkN_sound [] sk_nil 2 33218864605157 1754683469667840 73 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 481050806621 25395379768320 75 NB :=
  (chkN_sound [] sk_nil 2 481050806621 25395379768320 75 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 520589229083 27454464614400 81 NB :=
  (chkN_sound [] sk_nil 2 520589229083 27454464614400 81 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 3 6589737077 343180807680 31 NB :=
  (chkN_sound [(2, 333789952161281, 17865992847820800, 39), (2, 11077348026437, 591300531632640, 43), (2, 14556729203093, 774559082933760, 49), (2, 22938874765037, 1215203239994880, 61), (2, 441512384159, 23336294922240, 69), (2, 33218864605157, 1754683469667840, 73), (2, 481050806621, 25395379768320, 75), (2, 520589229083, 27454464614400, 81)] (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 sk_nil)))))))) 3 6589737077 343180807680 31 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 987442036427 52472773263360 45 NB :=
  (chkN_sound [] sk_nil 2 987442036427 52472773263360 45 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 638018843 33835499520 49 NB :=
  (chkN_sound [] sk_nil 2 638018843 33835499520 49 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 3113328425829083 165108034416721920 49 NB :=
  (chkN_sound [] sk_nil 2 3113328425829083 165108034416721920 49 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 1005406787 53084405760 61 NB :=
  (chkN_sound [] sk_nil 2 1005406787 53084405760 61 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 19351409 1019412480 69 NB :=
  (chkN_sound [] sk_nil 2 19351409 1019412480 69 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 86868475001 4577162035200 69 NB :=
  (chkN_sound [] sk_nil 2 86868475001 4577162035200 69 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 5820187825067 306669871349760 69 NB :=
  (chkN_sound [] sk_nil 2 5820187825067 306669871349760 69 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 1455976907 76650823680 73 NB :=
  (chkN_sound [] sk_nil 2 1455976907 76650823680 73 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 3 288827 14991360 33 NB :=
  (chkN_sound [(2, 987442036427, 52472773263360, 45), (2, 638018843, 33835499520, 49), (2, 3113328425829083, 165108034416721920, 49), (2, 1005406787, 53084405760, 61), (2, 19351409, 1019412480, 69), (2, 86868475001, 4577162035200, 69), (2, 5820187825067, 306669871349760, 69), (2, 1455976907, 76650823680, 73)] (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 sk_nil)))))))) 3 288827 14991360 33 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 3 277562747 14421688320 33 NB :=
  (chkN_sound [] sk_nil 3 277562747 14421688320 33 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 3 15661877 807191040 43 NB :=
  (chkN_sound [] sk_nil 3 15661877 807191040 43 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 3 44256721213397 2280962055682560 43 NB :=
  (chkN_sound [] sk_nil 3 44256721213397 2280962055682560 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near289 : Good 4 9317 468480 13 NB :=
  (good_split (chkN_sound [(3, 2692613, 143823360, 19), (3, 778165157, 41573383680, 19), (3, 224889730373, 12014716316160, 19), (3, 177023, 9369600, 21), (3, 63905303, 3391795200, 21), (3, 1214200757, 64444577280, 21), (3, 438326473277, 23264501767680, 21), (3, 8328202992263, 442025534054400, 21), (3, 2607278597, 137058977280, 25), (3, 1379250377813, 72504210224640, 25)] (sk_cons near177 (sk_cons near190 (sk_cons near198 (sk_cons near214 (sk_cons near231 (sk_cons near242 (sk_cons near248 (sk_cons near249 (sk_cons near258 (sk_cons near259 sk_nil)))))))))) 4 9317 468480 13 25 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 7835597, 408046080, 31), (3, 6589737077, 343180807680, 31), (3, 288827, 14991360, 33), (3, 277562747, 14421688320, 33), (3, 15661877, 807191040, 43), (3, 44256721213397, 2280962055682560, 43)] (sk_cons near267 (sk_cons near276 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 sk_nil)))))) 4 9317 468480 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9317 468480 43 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near290 : Good 2 278682752887 15041549486400 99 NB :=
  (good_split (chkN_sound [] sk_nil 2 278682752887 15041549486400 99 1819 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 278682752887 15041549486400 1819 2867 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 278682752887 15041549486400 2867 3795 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 278682752887 15041549486400 3795 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near291 : Good 2 302140797343 16300945025600 103 NB :=
  (good_split (chkN_sound [] sk_nil 2 302140797343 16300945025600 103 1393 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 302140797343 16300945025600 1393 2093 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 302140797343 16300945025600 2093 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 2 3050730529 164544140800 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 3050730529 164544140800 105 1093 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3050730529 164544140800 1093 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3050730529 164544140800 1515 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 2 314225244487 16949628657600 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 314225244487 16949628657600 105 1393 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 314225244487 16949628657600 1393 NB (by decide +kernel) rfl (by decide)))

private theorem near294 : Good 2 32365200182161 1745813333888000 105 NB :=
  (chkN_sound [] sk_nil 2 32365200182161 1745813333888000 105 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 3346917959 180365692800 115 NB :=
  (chkN_sound [] sk_nil 2 3346917959 180365692800 115 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 378201729367 20382905441600 115 NB :=
  (chkN_sound [] sk_nil 2 378201729367 20382905441600 115 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 42736795418471 2303269897056000 115 NB :=
  (chkN_sound [] sk_nil 2 42736795418471 2303269897056000 115 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 3761580361 202515865600 129 NB :=
  (chkN_sound [] sk_nil 2 3761580361 202515865600 129 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 477720705847 25721097086400 129 NB :=
  (chkN_sound [] sk_nil 2 477720705847 25721097086400 129 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 60670529642569 3266580912128000 129 NB :=
  (chkN_sound [] sk_nil 2 60670529642569 3266580912128000 129 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 508287248623 27360209873600 133 NB :=
  (chkN_sound [] sk_nil 2 508287248623 27360209873600 133 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 4057767791 218337417600 139 NB :=
  (chkN_sound [] sk_nil 2 4057767791 218337417600 139 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 4413192707 237323280000 151 NB :=
  (chkN_sound [] sk_nil 2 4413192707 237323280000 151 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 4472430193 240487590400 153 NB :=
  (chkN_sound [] sk_nil 2 4472430193 240487590400 153 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 101975880830593 5483598036300800 153 NB :=
  (chkN_sound [] sk_nil 2 101975880830593 5483598036300800 153 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 4650142651 249980521600 159 NB :=
  (chkN_sound [] sk_nil 2 4650142651 249980521600 159 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 730072396207 39248524046400 159 NB :=
  (chkN_sound [] sk_nil 2 730072396207 39248524046400 159 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 4827855109 259473452800 165 NB :=
  (chkN_sound [] sk_nil 2 4827855109 259473452800 165 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 128271282391021 6894209640896000 165 NB :=
  (chkN_sound [] sk_nil 2 128271282391021 6894209640896000 165 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 826037123527 44390528446400 169 NB :=
  (chkN_sound [] sk_nil 2 826037123527 44390528446400 169 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 886459359247 47627617985600 175 NB :=
  (chkN_sound [] sk_nil 2 886459359247 47627617985600 175 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 970339639423 52120938753600 183 NB :=
  (chkN_sound [] sk_nil 2 970339639423 52120938753600 183 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 5657179913 303773798400 193 NB :=
  (chkN_sound [] sk_nil 2 5657179913 303773798400 193 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 5716417399 306938108800 195 NB :=
  (chkN_sound [] sk_nil 2 5716417399 306938108800 195 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 212930831695351 11433444552800000 195 NB :=
  (chkN_sound [] sk_nil 2 212930831695351 11433444552800000 195 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 1149473797087 61715127886400 199 NB :=
  (chkN_sound [] sk_nil 2 1149473797087 61715127886400 199 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 5894129857 316431040000 201 NB :=
  (chkN_sound [] sk_nil 2 5894129857 316431040000 201 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 1172931841543 62971359115200 201 NB :=
  (chkN_sound [] sk_nil 2 1172931841543 62971359115200 201 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 233413436467057 12531302046080000 201 NB :=
  (chkN_sound [] sk_nil 2 233413436467057 12531302046080000 201 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 6249554773 335416902400 213 NB :=
  (chkN_sound [] sk_nil 2 6249554773 335416902400 213 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 1318656057103 70774548561600 213 NB :=
  (chkN_sound [] sk_nil 2 1318656057103 70774548561600 213 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 278236428048733 14933431328652800 213 NB :=
  (chkN_sound [] sk_nil 2 278236428048733 14933431328652800 213 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 1553236501663 83333696539200 231 NB :=
  (chkN_sound [] sk_nil 2 1553236501663 83333696539200 231 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 355691158880827 19083418089632000 231 NB :=
  (chkN_sound [] sk_nil 2 355691158880827 19083418089632000 231 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 7078879577 379717248000 241 NB :=
  (chkN_sound [] sk_nil 2 7078879577 379717248000 241 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 1691852218903 90754004427200 241 NB :=
  (chkN_sound [] sk_nil 2 1691852218903 90754004427200 241 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 404352680317817 21690208640256000 241 NB :=
  (chkN_sound [] sk_nil 2 404352680317817 21690208640256000 241 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 1720286212183 92276037729600 243 NB :=
  (chkN_sound [] sk_nil 2 1720286212183 92276037729600 243 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 7315829521 392374489600 249 NB :=
  (chkN_sound [] sk_nil 2 7315829521 392374489600 249 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 446331443246689 23938767610496000 249 NB :=
  (chkN_sound [] sk_nil 2 446331443246689 23938767610496000 249 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 1866010427743 100076062865600 253 NB :=
  (chkN_sound [] sk_nil 2 1866010427743 100076062865600 253 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 2 7612016951 408196041600 259 NB :=
  (chkN_sound [] sk_nil 2 7612016951 408196041600 259 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 1956288356407 104907964846400 259 NB :=
  (chkN_sound [] sk_nil 2 1956288356407 104907964846400 259 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 3 29618743 1582155200 19 NB :=
  (good_split (chkN_sound [(2, 278682752887, 15041549486400, 99), (2, 302140797343, 16300945025600, 103), (2, 3050730529, 164544140800, 105), (2, 314225244487, 16949628657600, 105), (2, 32365200182161, 1745813333888000, 105), (2, 3346917959, 180365692800, 115), (2, 378201729367, 20382905441600, 115), (2, 42736795418471, 2303269897056000, 115), (2, 3761580361, 202515865600, 129), (2, 477720705847, 25721097086400, 129), (2, 60670529642569, 3266580912128000, 129)] (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 sk_nil))))))))))) 3 29618743 1582155200 19 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 508287248623, 27360209873600, 133), (2, 4057767791, 218337417600, 139), (2, 4413192707, 237323280000, 151), (2, 4472430193, 240487590400, 153), (2, 101975880830593, 5483598036300800, 153), (2, 4650142651, 249980521600, 159), (2, 730072396207, 39248524046400, 159), (2, 4827855109, 259473452800, 165), (2, 128271282391021, 6894209640896000, 165), (2, 826037123527, 44390528446400, 169)] (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 sk_nil)))))))))) 3 29618743 1582155200 129 169 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 886459359247, 47627617985600, 175), (2, 970339639423, 52120938753600, 183), (2, 5657179913, 303773798400, 193), (2, 5716417399, 306938108800, 195), (2, 212930831695351, 11433444552800000, 195), (2, 1149473797087, 61715127886400, 199), (2, 5894129857, 316431040000, 201), (2, 1172931841543, 62971359115200, 201), (2, 233413436467057, 12531302046080000, 201), (2, 6249554773, 335416902400, 213), (2, 1318656057103, 70774548561600, 213), (2, 278236428048733, 14933431328652800, 213)] (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 sk_nil)))))))))))) 3 29618743 1582155200 169 213 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1553236501663, 83333696539200, 231), (2, 355691158880827, 19083418089632000, 231), (2, 7078879577, 379717248000, 241), (2, 1691852218903, 90754004427200, 241), (2, 404352680317817, 21690208640256000, 241), (2, 1720286212183, 92276037729600, 243), (2, 7315829521, 392374489600, 249), (2, 446331443246689, 23938767610496000, 249), (2, 1866010427743, 100076062865600, 253), (2, 7612016951, 408196041600, 259), (2, 1956288356407, 104907964846400, 259)] (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 sk_nil))))))))))) 3 29618743 1582155200 213 259 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 29618743 1582155200 259 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 2 881661122881 47562904230400 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 881661122881 47562904230400 105 1345 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 881661122881 47562904230400 1345 NB (by decide +kernel) rfl (by decide)))

private theorem near336 : Good 2 90811095656743 4899436471348800 105 NB :=
  (chkN_sound [] sk_nil 2 90811095656743 4899436471348800 105 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 967259290151 52136260406400 115 NB :=
  (chkN_sound [] sk_nil 2 967259290151 52136260406400 115 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 1087096724329 58538959052800 129 NB :=
  (chkN_sound [] sk_nil 2 1087096724329 58538959052800 129 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 138061283989783 7434905135323200 129 NB :=
  (chkN_sound [] sk_nil 2 138061283989783 7434905135323200 129 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 165384218982367 8900208454113600 141 NB :=
  (chkN_sound [] sk_nil 2 165384218982367 8900208454113600 141 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 1275412692323 68600342640000 151 NB :=
  (chkN_sound [] sk_nil 2 1275412692323 68600342640000 151 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 1292532325777 69515013875200 153 NB :=
  (chkN_sound [] sk_nil 2 1292532325777 69515013875200 153 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 1343891226139 72259027580800 159 NB :=
  (chkN_sound [] sk_nil 2 1343891226139 72259027580800 159 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 210990922503823 11345124665803200 159 NB :=
  (chkN_sound [] sk_nil 2 210990922503823 11345124665803200 159 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 1395250126501 75003041286400 165 NB :=
  (chkN_sound [] sk_nil 2 1395250126501 75003041286400 165 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 238724728699303 12831465423003200 169 NB :=
  (chkN_sound [] sk_nil 2 238724728699303 12831465423003200 169 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 244476925539847 13139709629265600 171 NB :=
  (chkN_sound [] sk_nil 2 244476925539847 13139709629265600 171 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 1480848293771 79576397462400 175 NB :=
  (chkN_sound [] sk_nil 2 1480848293771 79576397462400 175 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 256186754822383 13767174096612800 175 NB :=
  (chkN_sound [] sk_nil 2 256186754822383 13767174096612800 175 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 1703403528673 91467123520000 201 NB :=
  (chkN_sound [] sk_nil 2 1703403528673 91467123520000 201 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 338977302205927 18202414916097600 201 NB :=
  (chkN_sound [] sk_nil 2 338977302205927 18202414916097600 201 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 1806121329397 96955150931200 213 NB :=
  (chkN_sound [] sk_nil 2 1806121329397 96955150931200 213 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 381091600502767 20457994182100800 213 NB :=
  (chkN_sound [] sk_nil 2 381091600502767 20457994182100800 213 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 1891719496667 101528507107200 223 NB :=
  (chkN_sound [] sk_nil 2 1891719496667 101528507107200 223 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 425671126016983 22845286105972800 225 NB :=
  (chkN_sound [] sk_nil 2 425671126016983 22845286105972800 225 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 1943078397029 104272520812800 229 NB :=
  (chkN_sound [] sk_nil 2 1943078397029 104272520812800 229 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 441078796125583 23670319560123200 229 NB :=
  (chkN_sound [] sk_nil 2 441078796125583 23670319560123200 229 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 1960198030483 105187192048000 231 NB :=
  (chkN_sound [] sk_nil 2 1960198030483 105187192048000 231 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 448885348980607 24088324314609600 231 NB :=
  (chkN_sound [] sk_nil 2 448885348980607 24088324314609600 231 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near360 : Good 3 8559816727 457335617600 19 NB :=
  (good_split (chkN_sound [(2, 881661122881, 47562904230400, 105), (2, 90811095656743, 4899436471348800, 105), (2, 967259290151, 52136260406400, 115), (2, 1087096724329, 58538959052800, 129), (2, 138061283989783, 7434905135323200, 129)] (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 sk_nil))))) 3 8559816727 457335617600 19 129 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 165384218982367, 8900208454113600, 141), (2, 1275412692323, 68600342640000, 151), (2, 1292532325777, 69515013875200, 153), (2, 1343891226139, 72259027580800, 159), (2, 210990922503823, 11345124665803200, 159), (2, 1395250126501, 75003041286400, 165), (2, 238724728699303, 12831465423003200, 169), (2, 244476925539847, 13139709629265600, 171), (2, 1480848293771, 79576397462400, 175), (2, 256186754822383, 13767174096612800, 175)] (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 sk_nil)))))))))) 3 8559816727 457335617600 129 175 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 1703403528673, 91467123520000, 201), (2, 338977302205927, 18202414916097600, 201), (2, 1806121329397, 96955150931200, 213), (2, 381091600502767, 20457994182100800, 213), (2, 1891719496667, 101528507107200, 223), (2, 425671126016983, 22845286105972800, 225), (2, 1943078397029, 104272520812800, 229), (2, 441078796125583, 23670319560123200, 229), (2, 1960198030483, 105187192048000, 231), (2, 448885348980607, 24088324314609600, 231)] (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 sk_nil)))))))))) 3 8559816727 457335617600 175 231 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8559816727 457335617600 231 NB (by decide +kernel) rfl (by decide)))))

private theorem near361 : Good 2 388384564354171 20882873627689600 159 NB :=
  (chkN_sound [] sk_nil 2 388384564354171 20882873627689600 159 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 403227286558789 21675894145196800 165 NB :=
  (chkN_sound [] sk_nil 2 403227286558789 21675894145196800 165 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 427965156899819 22997595007708800 175 NB :=
  (chkN_sound [] sk_nil 2 427965156899819 22997595007708800 175 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 472493323513673 25376656560230400 193 NB :=
  (chkN_sound [] sk_nil 2 472493323513673 25376656560230400 193 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 477440897581879 25640996732732800 195 NB :=
  (chkN_sound [] sk_nil 2 477440897581879 25640996732732800 195 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 492283619786497 26434017250240000 201 NB :=
  (chkN_sound [] sk_nil 2 492283619786497 26434017250240000 201 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 521969064195733 28020058285254400 213 NB :=
  (chkN_sound [] sk_nil 2 521969064195733 28020058285254400 213 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 561549656741381 30134779665273600 229 NB :=
  (chkN_sound [] sk_nil 2 561549656741381 30134779665273600 229 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 566497230809587 30399119837776000 231 NB :=
  (chkN_sound [] sk_nil 2 566497230809587 30399119837776000 231 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 591235101150617 31720820700288000 241 NB :=
  (chkN_sound [] sk_nil 2 591235101150617 31720820700288000 241 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near371 : Good 3 2473787034103 132170086251200 19 NB :=
  (good_split (chkN_sound [(2, 388384564354171, 20882873627689600, 159), (2, 403227286558789, 21675894145196800, 165), (2, 427965156899819, 22997595007708800, 175), (2, 472493323513673, 25376656560230400, 193), (2, 477440897581879, 25640996732732800, 195), (2, 492283619786497, 26434017250240000, 201), (2, 521969064195733, 28020058285254400, 213), (2, 561549656741381, 30134779665273600, 229), (2, 566497230809587, 30399119837776000, 231), (2, 591235101150617, 31720820700288000, 241)] (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 sk_nil)))))))))) 3 2473787034103 132170086251200 19 241 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2473787034103 132170086251200 241 NB (by decide +kernel) rfl (by decide)))

private theorem near372 : Good 2 114887927 6184320000 61 NB :=
  (chkN_sound [] sk_nil 2 114887927 6184320000 61 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 6778387693 364977952000 61 NB :=
  (chkN_sound [] sk_nil 2 6778387693 364977952000 61 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 399924873887 21533802240000 61 NB :=
  (chkN_sound [] sk_nil 2 399924873887 21533802240000 61 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 118782433 6390464000 63 NB :=
  (chkN_sound [] sk_nil 2 118782433 6390464000 63 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 7245728413 389921376000 63 NB :=
  (chkN_sound [] sk_nil 2 7245728413 389921376000 63 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 441989433193 23785307008000 63 NB :=
  (chkN_sound [] sk_nil 2 441989433193 23785307008000 63 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 26961355424773 1450903830560000 63 NB :=
  (chkN_sound [] sk_nil 2 26961355424773 1450903830560000 63 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 130465951 7008896000 69 NB :=
  (chkN_sound [] sk_nil 2 130465951 7008896000 69 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 585661654039 31469943040000 69 NB :=
  (chkN_sound [] sk_nil 2 585661654039 31469943040000 69 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 142149469 7627328000 75 NB :=
  (chkN_sound [] sk_nil 2 142149469 7627328000 75 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 10376911237 556898016000 75 NB :=
  (chkN_sound [] sk_nil 2 10376911237 556898016000 75 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 757514520301 40653658240000 75 NB :=
  (chkN_sound [] sk_nil 2 757514520301 40653658240000 75 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 55298559981973 2967717154592000 75 NB :=
  (chkN_sound [] sk_nil 2 55298559981973 2967717154592000 75 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 92413357942213 4951278012832000 85 NB :=
  (chkN_sound [] sk_nil 2 92413357942213 4951278012832000 85 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 15424191013 825709792000 91 NB :=
  (chkN_sound [] sk_nil 2 15424191013 825709792000 91 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 122175017013973 6540456538912000 91 NB :=
  (chkN_sound [] sk_nil 2 122175017013973 6540456538912000 91 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 18321703477 979905504000 99 NB :=
  (chkN_sound [] sk_nil 2 18321703477 979905504000 99 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 196672553 10513344000 103 NB :=
  (chkN_sound [] sk_nil 2 196672553 10513344000 103 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 19863927853 1061950816000 103 NB :=
  (chkN_sound [] sk_nil 2 19863927853 1061950816000 103 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 2006256713153 107257135488000 103 NB :=
  (chkN_sound [] sk_nil 2 2006256713153 107257135488000 103 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 202631928028453 10832970787360000 103 NB :=
  (chkN_sound [] sk_nil 2 202631928028453 10832970787360000 103 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 200567059 10719488000 105 NB :=
  (chkN_sound [] sk_nil 2 200567059 10719488000 105 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 20658407077 1104210336000 105 NB :=
  (chkN_sound [] sk_nil 2 20658407077 1104210336000 105 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 2127815928931 113733767680000 105 NB :=
  (chkN_sound [] sk_nil 2 2127815928931 113733767680000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near396 : Good 3 1947253 103072000 21 NB :=
  (good_split (chkN_sound [(2, 114887927, 6184320000, 61), (2, 6778387693, 364977952000, 61), (2, 399924873887, 21533802240000, 61), (2, 118782433, 6390464000, 63), (2, 7245728413, 389921376000, 63), (2, 441989433193, 23785307008000, 63), (2, 26961355424773, 1450903830560000, 63), (2, 130465951, 7008896000, 69), (2, 585661654039, 31469943040000, 69), (2, 142149469, 7627328000, 75), (2, 10376911237, 556898016000, 75), (2, 757514520301, 40653658240000, 75), (2, 55298559981973, 2967717154592000, 75)] (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 sk_nil))))))))))))) 3 1947253 103072000 21 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 92413357942213, 4951278012832000, 85), (2, 15424191013, 825709792000, 91), (2, 122175017013973, 6540456538912000, 91), (2, 18321703477, 979905504000, 99), (2, 196672553, 10513344000, 103), (2, 19863927853, 1061950816000, 103), (2, 2006256713153, 107257135488000, 103), (2, 202631928028453, 10832970787360000, 103), (2, 200567059, 10719488000, 105), (2, 20658407077, 1104210336000, 105), (2, 2127815928931, 113733767680000, 105)] (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 sk_nil))))))))))) 3 1947253 103072000 75 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1947253 103072000 105 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 2 128789366167 6952829985600 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 128789366167 6952829985600 61 1781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 128789366167 6952829985600 1781 3501 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 128789366167 6952829985600 3501 4597 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 128789366167 6952829985600 4597 5513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 128789366167 6952829985600 5513 6429 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 128789366167 6952829985600 6429 7381 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 128789366167 6952829985600 7381 NB (by decide +kernel) rfl (by decide))))))))

set_option maxHeartbeats 3000000 in
private theorem near398 : Good 2 2256866227 121738339200 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 2256866227 121738339200 63 1267 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2256866227 121738339200 1267 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 2 8397799230667 453110098502400 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 8397799230667 453110098502400 63 1531 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8397799230667 453110098502400 1531 NB (by decide +kernel) rfl (by decide)))

private theorem near400 : Good 2 2478853069 133519468800 69 NB :=
  (chkN_sound [] sk_nil 2 2478853069 133519468800 69 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 11127571426741 599502414912000 69 NB :=
  (chkN_sound [] sk_nil 2 11127571426741 599502414912000 69 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 186505945087 10039485940800 73 NB :=
  (chkN_sound [] sk_nil 2 186505945087 10039485940800 73 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 2700839911 145300598400 75 NB :=
  (chkN_sound [] sk_nil 2 2700839911 145300598400 75 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 2922826753 157081728000 81 NB :=
  (chkN_sound [] sk_nil 2 2922826753 157081728000 81 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 18241361765473 980504146176000 81 NB :=
  (chkN_sound [] sk_nil 2 18241361765473 980504146176000 81 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 293059629247 15729771537600 91 NB :=
  (chkN_sound [] sk_nil 2 293059629247 15729771537600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near407 : Good 3 36997807 1963521600 21 NB :=
  (good_split (chkN_sound [(2, 128789366167, 6952829985600, 61), (2, 2256866227, 121738339200, 63), (2, 8397799230667, 453110098502400, 63), (2, 2478853069, 133519468800, 69), (2, 11127571426741, 599502414912000, 69), (2, 186505945087, 10039485940800, 73), (2, 2700839911, 145300598400, 75), (2, 2922826753, 157081728000, 81), (2, 18241361765473, 980504146176000, 81), (2, 293059629247, 15729771537600, 91)] (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 sk_nil)))))))))) 3 36997807 1963521600 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36997807 1963521600 91 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 2 41474541647 2238723840000 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 41474541647 2238723840000 61 1781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41474541647 2238723840000 1781 3045 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41474541647 2238723840000 3045 3961 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 41474541647 2238723840000 3961 4877 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 41474541647 2238723840000 4877 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near409 : Good 2 2446997957173 132122018624000 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 2446997957173 132122018624000 61 1781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2446997957173 132122018624000 1781 3501 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2446997957173 132122018624000 3501 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near410 : Good 2 42880458313 2313347968000 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 42880458313 2313347968000 63 1371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 42880458313 2313347968000 1371 2083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 42880458313 2313347968000 2083 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near411 : Good 2 2615707957093 141151538112000 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 2615707957093 141151538112000 63 1639 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2615707957093 141151538112000 1639 2595 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2615707957093 141151538112000 2595 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near412 : Good 2 47098208311 2537220352000 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 47098208311 2537220352000 69 781 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 47098208311 2537220352000 781 NB (by decide +kernel) rfl (by decide)))

private theorem near413 : Good 2 3543612956653 190776583232000 73 NB :=
  (chkN_sound [] sk_nil 2 3543612956653 190776583232000 73 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 51315958309 2761092736000 75 NB :=
  (chkN_sound [] sk_nil 2 51315958309 2761092736000 75 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 3746064956557 201597081792000 75 NB :=
  (chkN_sound [] sk_nil 2 3746064956557 201597081792000 75 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 55533708307 2984965120000 81 NB :=
  (chkN_sound [] sk_nil 2 55533708307 2984965120000 81 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 346585873543987 18632152279040000 81 NB :=
  (chkN_sound [] sk_nil 2 346585873543987 18632152279040000 81 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 724258673448233 38827083046656000 103 NB :=
  (chkN_sound [] sk_nil 2 724258673448233 38827083046656000 103 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 72404708299 3880454656000 105 NB :=
  (chkN_sound [] sk_nil 2 72404708299 3880454656000 105 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 7457684954797 399724141632000 105 NB :=
  (chkN_sound [] sk_nil 2 7457684954797 399724141632000 105 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 768141550344091 41171623900160000 105 NB :=
  (chkN_sound [] sk_nil 2 768141550344091 41171623900160000 105 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 8976074954077 480691320512000 115 NB :=
  (chkN_sound [] sk_nil 2 8976074954077 480691320512000 115 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 89275708291 4775944192000 129 NB :=
  (chkN_sound [] sk_nil 2 89275708291 4775944192000 129 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 11338014952957 606582224448000 129 NB :=
  (chkN_sound [] sk_nil 2 11338014952957 606582224448000 129 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 1439927899025539 77035979816960000 129 NB :=
  (chkN_sound [] sk_nil 2 1439927899025539 77035979816960000 129 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 12063467952613 645237522752000 133 NB :=
  (chkN_sound [] sk_nil 2 12063467952613 645237522752000 133 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 96305291621 5149064832000 139 NB :=
  (chkN_sound [] sk_nil 2 96305291621 5149064832000 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near428 : Good 3 702958333 37312064000 21 NB :=
  (good_split (chkN_sound [(2, 41474541647, 2238723840000, 61), (2, 2446997957173, 132122018624000, 61), (2, 42880458313, 2313347968000, 63), (2, 2615707957093, 141151538112000, 63), (2, 47098208311, 2537220352000, 69), (2, 3543612956653, 190776583232000, 73), (2, 51315958309, 2761092736000, 75), (2, 3746064956557, 201597081792000, 75), (2, 55533708307, 2984965120000, 81), (2, 346585873543987, 18632152279040000, 81)] (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 sk_nil)))))))))) 3 702958333 37312064000 21 81 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 724258673448233, 38827083046656000, 103), (2, 72404708299, 3880454656000, 105), (2, 7457684954797, 399724141632000, 105), (2, 768141550344091, 41171623900160000, 105), (2, 8976074954077, 480691320512000, 115), (2, 89275708291, 4775944192000, 129), (2, 11338014952957, 606582224448000, 129), (2, 1439927899025539, 77035979816960000, 129), (2, 12063467952613, 645237522752000, 133), (2, 96305291621, 5149064832000, 139)] (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 sk_nil)))))))))) 3 702958333 37312064000 81 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 702958333 37312064000 139 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 2 788016291293 42536062176000 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 788016291293 42536062176000 61 1781 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 788016291293 42536062176000 1781 3063 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 788016291293 42536062176000 3063 3975 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 788016291293 42536062176000 3975 4903 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 788016291293 42536062176000 4903 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near430 : Good 2 814728707947 43953930915200 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 814728707947 43953930915200 63 1371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 814728707947 43953930915200 1371 2083 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 814728707947 43953930915200 2083 NB (by decide +kernel) rfl (by decide))))

private theorem near431 : Good 2 49698451184767 2681898720196800 63 NB :=
  (chkN_sound [] sk_nil 2 49698451184767 2681898720196800 63 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 894865957909 48207537132800 69 NB :=
  (chkN_sound [] sk_nil 2 894865957909 48207537132800 69 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 67328646176407 3624781431764800 73 NB :=
  (chkN_sound [] sk_nil 2 67328646176407 3624781431764800 73 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 975003207871 52461143350400 75 NB :=
  (chkN_sound [] sk_nil 2 975003207871 52461143350400 75 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 71175234174583 3830372398948800 75 NB :=
  (chkN_sound [] sk_nil 2 71175234174583 3830372398948800 75 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 1055140457833 56714749568000 81 NB :=
  (chkN_sound [] sk_nil 2 1055140457833 56714749568000 81 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 125668564148743 6739839051787200 99 NB :=
  (chkN_sound [] sk_nil 2 125668564148743 6739839051787200 99 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 1348977041027 72311305699200 103 NB :=
  (chkN_sound [] sk_nil 2 1348977041027 72311305699200 103 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 136246681143727 7304150809988800 103 NB :=
  (chkN_sound [] sk_nil 2 136246681143727 7304150809988800 103 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 229205891099647 12259602053492800 133 NB :=
  (chkN_sound [] sk_nil 2 229205891099647 12259602053492800 133 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 258055301085967 13796571766785600 141 NB :=
  (chkN_sound [] sk_nil 2 258055301085967 13796571766785600 141 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 1990075040723 106340155440000 151 NB :=
  (chkN_sound [] sk_nil 2 1990075040723 106340155440000 151 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 2096924707339 112011630396800 159 NB :=
  (chkN_sound [] sk_nil 2 2096924707339 112011630396800 159 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 329217179052223 17586534906667200 159 NB :=
  (chkN_sound [] sk_nil 2 329217179052223 17586534906667200 159 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 2177061957301 116265236614400 165 NB :=
  (chkN_sound [] sk_nil 2 2177061957301 116265236614400 165 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 372491294031703 19890571607867200 169 NB :=
  (chkN_sound [] sk_nil 2 372491294031703 19890571607867200 169 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near447 : Good 3 13356208327 708934369600 21 NB :=
  (good_split (chkN_sound [(2, 788016291293, 42536062176000, 61), (2, 814728707947, 43953930915200, 63), (2, 49698451184767, 2681898720196800, 63), (2, 894865957909, 48207537132800, 69), (2, 67328646176407, 3624781431764800, 73), (2, 975003207871, 52461143350400, 75), (2, 71175234174583, 3830372398948800, 75), (2, 1055140457833, 56714749568000, 81), (2, 125668564148743, 6739839051787200, 99), (2, 1348977041027, 72311305699200, 103), (2, 136246681143727, 7304150809988800, 103)] (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 sk_nil))))))))))) 3 13356208327 708934369600 21 103 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 229205891099647, 12259602053492800, 133), (2, 258055301085967, 13796571766785600, 141), (2, 1990075040723, 106340155440000, 151), (2, 2096924707339, 112011630396800, 159), (2, 329217179052223, 17586534906667200, 159), (2, 2177061957301, 116265236614400, 165), (2, 372491294031703, 19890571607867200, 169)] (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 sk_nil))))))) 3 13356208327 708934369600 103 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13356208327 708934369600 169 NB (by decide +kernel) rfl (by decide))))

private theorem near448 : Good 2 486980711810747 26104391870755200 103 NB :=
  (chkN_sound [] sk_nil 2 486980711810747 26104391870755200 103 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 496623894222841 26616242691750400 105 NB :=
  (chkN_sound [] sk_nil 2 496623894222841 26616242691750400 105 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 612342083167969 32758452543692800 129 NB :=
  (chkN_sound [] sk_nil 2 612342083167969 32758452543692800 129 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 660557995228439 35317706648668800 139 NB :=
  (chkN_sound [] sk_nil 2 660557995228439 35317706648668800 139 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 718417089701003 38388811574640000 151 NB :=
  (chkN_sound [] sk_nil 2 718417089701003 38388811574640000 151 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 756989819349379 40436214858620800 159 NB :=
  (chkN_sound [] sk_nil 2 756989819349379 40436214858620800 159 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 785919366585661 41971767321606400 165 NB :=
  (chkN_sound [] sk_nil 2 785919366585661 41971767321606400 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near455 : Good 3 4821591206047 255925410497600 21 NB :=
  (good_split (chkN_sound [(2, 486980711810747, 26104391870755200, 103), (2, 496623894222841, 26616242691750400, 105), (2, 612342083167969, 32758452543692800, 129), (2, 660557995228439, 35317706648668800, 139), (2, 718417089701003, 38388811574640000, 151), (2, 756989819349379, 40436214858620800, 159), (2, 785919366585661, 41971767321606400, 165)] (sk_cons near448 (sk_cons near449 (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 sk_nil))))))) 3 4821591206047 255925410497600 21 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4821591206047 255925410497600 169 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near456 : Good 2 87216437 4700083200 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 87216437 4700083200 39 883 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 87216437 4700083200 883 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near457 : Good 2 119399302253 6439113984000 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 119399302253 6439113984000 39 1303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 119399302253 6439113984000 1303 NB (by decide +kernel) rfl (by decide)))

private theorem near458 : Good 2 3962454881 213111667200 43 NB :=
  (chkN_sound [] sk_nil 2 3962454881 213111667200 43 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 5207057009 279160204800 49 NB :=
  (chkN_sound [] sk_nil 2 5207057009 279160204800 49 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 143789261 7668556800 63 NB :=
  (chkN_sound [] sk_nil 2 143789261 7668556800 63 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 535039840181 28542368409600 63 NB :=
  (chkN_sound [] sk_nil 2 535039840181 28542368409600 63 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 32637430251041 1741084596672000 63 NB :=
  (chkN_sound [] sk_nil 2 32637430251041 1741084596672000 63 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 2 157932467 8410675200 69 NB :=
  (chkN_sound [] sk_nil 2 157932467 8410675200 69 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 2 708958844363 37763931648000 69 NB :=
  (chkN_sound [] sk_nil 2 708958844363 37763931648000 69 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 47500242572321 2530183544102400 69 NB :=
  (chkN_sound [] sk_nil 2 47500242572321 2530183544102400 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near466 : Good 3 2357201 123686400 25 NB :=
  (good_split (chkN_sound [(2, 87216437, 4700083200, 39), (2, 119399302253, 6439113984000, 39), (2, 3962454881, 213111667200, 43), (2, 5207057009, 279160204800, 49), (2, 143789261, 7668556800, 63), (2, 535039840181, 28542368409600, 63), (2, 32637430251041, 1741084596672000, 63), (2, 157932467, 8410675200, 69), (2, 708958844363, 37763931648000, 69), (2, 47500242572321, 2530183544102400, 69)] (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 sk_nil)))))))))) 3 2357201 123686400 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2357201 123686400 69 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near467 : Good 2 46137495173 2491044096000 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 1759 3479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 3479 5199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 5199 6751 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 6751 7719 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 7719 8635 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 8635 9609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 9609 10545 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 10545 11493 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 46137495173 2491044096000 11493 12469 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 46137495173 2491044096000 12469 NB (by decide +kernel) rfl (by decide))))))))))))

private theorem near468 : Good 2 2096138632049 112949183616000 43 NB :=
  (chkN_sound [] sk_nil 2 2096138632049 112949183616000 43 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 2 375039228668027 20014883773440000 69 NB :=
  (chkN_sound [] sk_nil 2 375039228668027 20014883773440000 69 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 6285921977489 335176538496000 73 NB :=
  (chkN_sound [] sk_nil 2 6285921977489 335176538496000 73 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 91028031017 4850980608000 75 NB :=
  (chkN_sound [] sk_nil 2 91028031017 4850980608000 75 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 485088377289593 25855726640640000 75 NB :=
  (chkN_sound [] sk_nil 2 485088377289593 25855726640640000 75 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 98509786991 5244303360000 81 NB :=
  (chkN_sound [] sk_nil 2 98509786991 5244303360000 81 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 614799580610831 32734941573120000 81 NB :=
  (chkN_sound [] sk_nil 2 614799580610831 32734941573120000 81 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 8590302817481 457106591616000 85 NB :=
  (chkN_sound [] sk_nil 2 8590302817481 457106591616000 85 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 9877164845009 525151427712000 91 NB :=
  (chkN_sound [] sk_nil 2 9877164845009 525151427712000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near477 : Good 3 1246959329 65553792000 25 NB :=
  (good_split (chkN_sound [(2, 46137495173, 2491044096000, 39), (2, 2096138632049, 112949183616000, 43), (2, 375039228668027, 20014883773440000, 69), (2, 6285921977489, 335176538496000, 73), (2, 91028031017, 4850980608000, 75), (2, 485088377289593, 25855726640640000, 75), (2, 98509786991, 5244303360000, 81), (2, 614799580610831, 32734941573120000, 81), (2, 8590302817481, 457106591616000, 85), (2, 9877164845009, 525151427712000, 91)] (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 sk_nil)))))))))) 3 1246959329 65553792000 25 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1246959329 65553792000 91 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near478 : Good 2 1061162388979 57294210044800 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 1061162388979 57294210044800 39 1759 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1061162388979 57294210044800 1759 3479 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1061162388979 57294210044800 3479 5199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1061162388979 57294210044800 5199 NB (by decide +kernel) rfl (by decide)))))

private theorem near479 : Good 2 48211188537127 2597840102820800 43 NB :=
  (chkN_sound [] sk_nil 2 48211188537127 2597840102820800 43 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 63354262628503 3402974528187200 49 NB :=
  (chkN_sound [] sk_nil 2 63354262628503 3402974528187200 49 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 1692123809453 90464542176000 61 NB :=
  (chkN_sound [] sk_nil 2 1692123809453 90464542176000 61 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 99835304757727 5338915730753600 61 NB :=
  (chkN_sound [] sk_nil 2 99835304757727 5338915730753600 61 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 1749483938587 93480026915200 63 NB :=
  (chkN_sound [] sk_nil 2 1749483938587 93480026915200 63 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 1921564325989 102526481132800 69 NB :=
  (chkN_sound [] sk_nil 2 1921564325989 102526481132800 69 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 144576205482247 7709086735764800 73 NB :=
  (chkN_sound [] sk_nil 2 144576205482247 7709086735764800 73 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 2093644713391 111572935350400 75 NB :=
  (chkN_sound [] sk_nil 2 2093644713391 111572935350400 75 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 152836064077543 8146332022948800 75 NB :=
  (chkN_sound [] sk_nil 2 152836064077543 8146332022948800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near488 : Good 3 28680064567 1507742369600 25 NB :=
  (good_split (chkN_sound [(2, 1061162388979, 57294210044800, 39), (2, 48211188537127, 2597840102820800, 43), (2, 63354262628503, 3402974528187200, 49), (2, 1692123809453, 90464542176000, 61), (2, 99835304757727, 5338915730753600, 61), (2, 1749483938587, 93480026915200, 63), (2, 1921564325989, 102526481132800, 69), (2, 144576205482247, 7709086735764800, 73), (2, 2093644713391, 111572935350400, 75), (2, 152836064077543, 8146332022948800, 75)] (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 sk_nil)))))))))) 3 28680064567 1507742369600 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28680064567 1507742369600 75 NB (by decide +kernel) rfl (by decide)))

private theorem near489 : Good 3 15171754155943 797595837204800 25 NB :=
  (chkN_sound [] sk_nil 3 15171754155943 797595837204800 25 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 109968551 5875104000 39 NB :=
  (chkN_sound [] sk_nil 2 109968551 5875104000 39 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 150546946319 8048892480000 39 NB :=
  (chkN_sound [] sk_nil 2 150546946319 8048892480000 39 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 4996138763 266389584000 43 NB :=
  (chkN_sound [] sk_nil 2 4996138763 266389584000 43 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 8398509260603 447807384240000 43 NB :=
  (chkN_sound [] sk_nil 2 8398509260603 447807384240000 43 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 10161097084523 541159076208000 45 NB :=
  (chkN_sound [] sk_nil 2 10161097084523 541159076208000 45 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 6565419707 348950256000 49 NB :=
  (chkN_sound [] sk_nil 2 6565419707 348950256000 49 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 10345960163 547466928000 61 NB :=
  (chkN_sound [] sk_nil 2 10345960163 547466928000 61 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 181299503 9585696000 63 NB :=
  (chkN_sound [] sk_nil 2 181299503 9585696000 63 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 674615450663 35677960512000 63 NB :=
  (chkN_sound [] sk_nil 2 674615450663 35677960512000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near499 : Good 3 2972123 154608000 31 NB :=
  (good_split (chkN_sound [(2, 109968551, 5875104000, 39), (2, 150546946319, 8048892480000, 39), (2, 4996138763, 266389584000, 43), (2, 8398509260603, 447807384240000, 43), (2, 10161097084523, 541159076208000, 45), (2, 6565419707, 348950256000, 49), (2, 10345960163, 547466928000, 61), (2, 181299503, 9585696000, 63), (2, 674615450663, 35677960512000, 63)] (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 sk_nil))))))))) 3 2972123 154608000 31 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2972123 154608000 67 NB (by decide +kernel) rfl (by decide)))

private theorem near500 : Good 2 2671938577 143641139200 33 NB :=
  (chkN_sound [] sk_nil 2 2671938577 143641139200 33 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 82830095887 4457364100800 33 NB :=
  (chkN_sound [] sk_nil 2 82830095887 4457364100800 33 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 2567732972497 138182775910400 33 NB :=
  (chkN_sound [] sk_nil 2 2567732972497 138182775910400 33 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 159368207383 8497271140800 45 NB :=
  (chkN_sound [] sk_nil 2 159368207383 8497271140800 45 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 294671815451167 15711651845905600 45 NB :=
  (chkN_sound [] sk_nil 2 294671815451167 15711651845905600 45 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 4051003649 215461708800 49 NB :=
  (chkN_sound [] sk_nil 2 4051003649 215461708800 49 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 190397171503 10131189099200 49 NB :=
  (chkN_sound [] sk_nil 2 190397171503 10131189099200 49 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 8948667060641 476170376448000 49 NB :=
  (chkN_sound [] sk_nil 2 8948667060641 476170376448000 49 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 5085302453 269327136000 61 NB :=
  (chkN_sound [] sk_nil 2 5085302453 269327136000 61 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 300032844727 15894789809600 61 NB :=
  (chkN_sound [] sk_nil 2 300032844727 15894789809600 61 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 2 17701937838893 937797087552000 61 NB :=
  (chkN_sound [] sk_nil 2 17701937838893 937797087552000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near511 : Good 3 86191567 4488785600 31 NB :=
  (good_split (chkN_sound [(2, 2671938577, 143641139200, 33), (2, 82830095887, 4457364100800, 33), (2, 2567732972497, 138182775910400, 33), (2, 159368207383, 8497271140800, 45), (2, 294671815451167, 15711651845905600, 45), (2, 4051003649, 215461708800, 49), (2, 190397171503, 10131189099200, 49), (2, 8948667060641, 476170376448000, 49), (2, 5085302453, 269327136000, 61), (2, 300032844727, 15894789809600, 61), (2, 17701937838893, 937797087552000, 61)] (sk_cons near500 (sk_cons near501 (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 sk_nil))))))))))) 3 86191567 4488785600 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 86191567 4488785600 61 NB (by decide +kernel) rfl (by decide)))

private theorem near512 : Good 2 92483551391 4946837568000 39 NB :=
  (chkN_sound [] sk_nil 2 92483551391 4946837568000 39 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 2 126609981854279 6777167468160000 39 NB :=
  (chkN_sound [] sk_nil 2 126609981854279 6777167468160000 39 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 4201752699683 224300029728000 43 NB :=
  (chkN_sound [] sk_nil 2 4201752699683 224300029728000 43 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 5521517973587 293816115552000 49 NB :=
  (chkN_sound [] sk_nil 2 5521517973587 293816115552000 49 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 8700952497083 460967153376000 61 NB :=
  (chkN_sound [] sk_nil 2 8700952497083 460967153376000 61 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 152472882023 8071156032000 63 NB :=
  (chkN_sound [] sk_nil 2 152472882023 8071156032000 63 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 167470214681 8852235648000 69 NB :=
  (chkN_sound [] sk_nil 2 167470214681 8852235648000 69 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 751773793703009 39746538059520000 69 NB :=
  (chkN_sound [] sk_nil 2 751773793703009 39746538059520000 69 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 12600258988163 665610012768000 73 NB :=
  (chkN_sound [] sk_nil 2 12600258988163 665610012768000 73 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 182467547339 9633315264000 75 NB :=
  (chkN_sound [] sk_nil 2 182467547339 9633315264000 75 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 972369559769531 51345570357120000 75 NB :=
  (chkN_sound [] sk_nil 2 972369559769531 51345570357120000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near523 : Good 3 2499555443 130179936000 31 NB :=
  (good_split (chkN_sound [(2, 92483551391, 4946837568000, 39), (2, 126609981854279, 6777167468160000, 39), (2, 4201752699683, 224300029728000, 43), (2, 5521517973587, 293816115552000, 49), (2, 8700952497083, 460967153376000, 61), (2, 152472882023, 8071156032000, 63), (2, 167470214681, 8852235648000, 69), (2, 751773793703009, 39746538059520000, 69), (2, 12600258988163, 665610012768000, 73), (2, 182467547339, 9633315264000, 75), (2, 972369559769531, 51345570357120000, 75)] (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 sk_nil))))))))))) 3 2499555443 130179936000 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2499555443 130179936000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near524 : Good 2 2682022990339 143458485308800 39 NB :=
  (chkN_sound [] sk_nil 2 2682022990339 143458485308800 39 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 3671689473774091 196538124873056000 39 NB :=
  (chkN_sound [] sk_nil 2 3671689473774091 196538124873056000 39 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 121850828290807 6504709741764800 43 NB :=
  (chkN_sound [] sk_nil 2 121850828290807 6504709741764800 43 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 134028662409103 7146497702356800 45 NB :=
  (chkN_sound [] sk_nil 2 134028662409103 7146497702356800 45 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 3406894068809 181210718284800 49 NB :=
  (chkN_sound [] sk_nil 2 3406894068809 181210718284800 49 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 160124021234023 8520678982683200 49 NB :=
  (chkN_sound [] sk_nil 2 160124021234023 8520678982683200 49 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 7525828997999081 400475687409408000 49 NB :=
  (chkN_sound [] sk_nil 2 7525828997999081 400475687409408000 49 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 4276739362973 226513397856000 61 NB :=
  (chkN_sound [] sk_nil 2 4276739362973 226513397856000 61 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 252327622415407 13368065696801600 61 NB :=
  (chkN_sound [] sk_nil 2 252327622415407 13368065696801600 61 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 4421713578667 234063844451200 63 NB :=
  (chkN_sound [] sk_nil 2 4421713578667 234063844451200 63 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 2 269724528298687 14281669734820800 63 NB :=
  (chkN_sound [] sk_nil 2 269724528298687 14281669734820800 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near535 : Good 3 72487107847 3775223297600 31 NB :=
  (good_split (chkN_sound [(2, 2682022990339, 143458485308800, 39), (2, 3671689473774091, 196538124873056000, 39), (2, 121850828290807, 6504709741764800, 43), (2, 134028662409103, 7146497702356800, 45), (2, 3406894068809, 181210718284800, 49), (2, 160124021234023, 8520678982683200, 49), (2, 7525828997999081, 400475687409408000, 49), (2, 4276739362973, 226513397856000, 61), (2, 252327622415407, 13368065696801600, 61), (2, 4421713578667, 234063844451200, 63), (2, 269724528298687, 14281669734820800, 63)] (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 (sk_cons near533 (sk_cons near534 sk_nil))))))))))) 3 72487107847 3775223297600 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 72487107847 3775223297600 63 NB (by decide +kernel) rfl (by decide)))

private theorem near536 : Good 2 5874452353 312184473600 45 NB :=
  (chkN_sound [] sk_nil 2 5874452353 312184473600 45 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 10861862400697 577236347955200 45 NB :=
  (chkN_sound [] sk_nil 2 10861862400697 577236347955200 45 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 149323559 7915929600 49 NB :=
  (chkN_sound [] sk_nil 2 149323559 7915929600 49 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 7018207273 372213606400 49 NB :=
  (chkN_sound [] sk_nil 2 7018207273 372213606400 49 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 329855741831 17494204416000 49 NB :=
  (chkN_sound [] sk_nil 2 329855741831 17494204416000 49 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 187448723 9894912000 61 NB :=
  (chkN_sound [] sk_nil 2 187448723 9894912000 61 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 11059474657 583964723200 61 NB :=
  (chkN_sound [] sk_nil 2 11059474657 583964723200 61 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 652509004763 34454083584000 61 NB :=
  (chkN_sound [] sk_nil 2 652509004763 34454083584000 61 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 11821977937 623874201600 63 NB :=
  (chkN_sound [] sk_nil 2 11821977937 623874201600 63 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 43989579903577 2321446128896000 63 NB :=
  (chkN_sound [] sk_nil 2 43989579903577 2321446128896000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near546 : Good 3 3177097 164915200 33 NB :=
  (good_split (chkN_sound [(2, 5874452353, 312184473600, 45), (2, 10861862400697, 577236347955200, 45), (2, 149323559, 7915929600, 49), (2, 7018207273, 372213606400, 49), (2, 329855741831, 17494204416000, 49), (2, 187448723, 9894912000, 61), (2, 11059474657, 583964723200, 61), (2, 652509004763, 34454083584000, 61), (2, 11821977937, 623874201600, 63), (2, 43989579903577, 2321446128896000, 63)] (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 (sk_cons near541 (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 sk_nil)))))))))) 3 3177097 164915200 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3177097 164915200 63 NB (by decide +kernel) rfl (by decide)))

private theorem near547 : Good 2 6598830469 347991686400 69 NB :=
  (chkN_sound [] sk_nil 2 6598830469 347991686400 69 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 1984684048347847 104686344137236800 69 NB :=
  (chkN_sound [] sk_nil 2 1984684048347847 104686344137236800 69 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 496488125287 26165904302400 73 NB :=
  (chkN_sound [] sk_nil 2 496488125287 26165904302400 73 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 7189770511 378696835200 75 NB :=
  (chkN_sound [] sk_nil 2 7189770511 378696835200 75 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 38314287053119 2018454131616000 75 NB :=
  (chkN_sound [] sk_nil 2 38314287053119 2018454131616000 75 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 2796942954877687 147347156725492800 75 NB :=
  (chkN_sound [] sk_nil 2 2796942954877687 147347156725492800 75 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 3 98490007 5117524800 33 NB :=
  (chkN_sound [(2, 6598830469, 347991686400, 69), (2, 1984684048347847, 104686344137236800, 69), (2, 496488125287, 26165904302400, 73), (2, 7189770511, 378696835200, 75), (2, 38314287053119, 2018454131616000, 75), (2, 2796942954877687, 147347156725492800, 75)] (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 sk_nil)))))) 3 98490007 5117524800 33 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 204563744539 10788092723200 69 NB :=
  (chkN_sound [] sk_nil 2 204563744539 10788092723200 69 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 15391131883897 811169383731200 73 NB :=
  (chkN_sound [] sk_nil 2 15391131883897 811169383731200 73 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 222882885841 11739983257600 75 NB :=
  (chkN_sound [] sk_nil 2 222882885841 11739983257600 75 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 1187742898646689 62574110763008000 75 NB :=
  (chkN_sound [] sk_nil 2 1187742898646689 62574110763008000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near558 : Good 3 3053190217 158648422400 33 NB :=
  (good_split (chkN_sound [(2, 204563744539, 10788092723200, 69), (2, 15391131883897, 811169383731200, 73), (2, 222882885841, 11739983257600, 75), (2, 1187742898646689, 62574110763008000, 75)] (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 sk_nil)))) 3 3053190217 158648422400 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3053190217 158648422400 75 NB (by decide +kernel) rfl (by decide)))

private theorem near559 : Good 2 860716264639 45192083315200 63 NB :=
  (chkN_sound [] sk_nil 2 860716264639 45192083315200 63 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 52503692142979 2756717278064000 63 NB :=
  (chkN_sound [] sk_nil 2 52503692142979 2756717278064000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near561 : Good 3 3792019 195836800 39 NB :=
  (good_split (chkN_sound [(2, 860716264639, 45192083315200, 63), (2, 52503692142979, 2756717278064000, 63)] (sk_cons near559 (sk_cons near560 sk_nil)) 3 3792019 195836800 39 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3792019 195836800 65 NB (by decide +kernel) rfl (by decide)))

private theorem near562 : Good 3 5191274011 268296416000 39 NB :=
  (chkN_sound [] sk_nil 3 5191274011 268296416000 39 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 3 172280647 8879652800 43 NB :=
  (chkN_sound [] sk_nil 3 172280647 8879652800 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near564 : Good 4 102487 5153600 13 NB :=
  (good_split (chkN_sound [(3, 29618743, 1582155200, 19), (3, 8559816727, 457335617600, 19), (3, 2473787034103, 132170086251200, 19), (3, 1947253, 103072000, 21), (3, 36997807, 1963521600, 21), (3, 702958333, 37312064000, 21), (3, 13356208327, 708934369600, 21), (3, 4821591206047, 255925410497600, 21), (3, 2357201, 123686400, 25), (3, 1246959329, 65553792000, 25), (3, 28680064567, 1507742369600, 25), (3, 15171754155943, 797595837204800, 25)] (sk_cons near334 (sk_cons near360 (sk_cons near371 (sk_cons near396 (sk_cons near407 (sk_cons near428 (sk_cons near447 (sk_cons near455 (sk_cons near466 (sk_cons near477 (sk_cons near488 (sk_cons near489 sk_nil)))))))))))) 4 102487 5153600 13 25 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 2972123, 154608000, 31), (3, 86191567, 4488785600, 31), (3, 2499555443, 130179936000, 31), (3, 72487107847, 3775223297600, 31), (3, 3177097, 164915200, 33), (3, 98490007, 5117524800, 33), (3, 3053190217, 158648422400, 33), (3, 3792019, 195836800, 39), (3, 5191274011, 268296416000, 39), (3, 172280647, 8879652800, 43)] (sk_cons near499 (sk_cons near511 (sk_cons near523 (sk_cons near535 (sk_cons near546 (sk_cons near553 (sk_cons near558 (sk_cons near561 (sk_cons near562 (sk_cons near563 sk_nil)))))))))) 4 102487 5153600 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 102487 5153600 43 NB (by decide +kernel) rfl (by decide))))

private theorem near565 : Good 2 33720613099327 1820038695466560 99 NB :=
  (chkN_sound [] sk_nil 2 33720613099327 1820038695466560 99 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 36559036478503 1972426494098240 103 NB :=
  (chkN_sound [] sk_nil 2 36559036478503 1972426494098240 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near567 : Good 2 369138394009 19909963640320 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 369138394009 19909963640320 105 1239 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 369138394009 19909963640320 1239 NB (by decide +kernel) rfl (by decide)))

private theorem near568 : Good 2 38021254582927 2050917696911040 105 NB :=
  (chkN_sound [] sk_nil 2 38021254582927 2050917696911040 105 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 404977073039 21824383221120 115 NB :=
  (chkN_sound [] sk_nil 2 404977073039 21824383221120 115 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 45762409253407 2466346745944640 115 NB :=
  (chkN_sound [] sk_nil 2 45762409253407 2466346745944640 115 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 455151223681 24504570634240 129 NB :=
  (chkN_sound [] sk_nil 2 455151223681 24504570634240 129 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 61502757083383 3310605781077440 133 NB :=
  (chkN_sound [] sk_nil 2 61502757083383 3310605781077440 133 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 490989902711 26418990215040 139 NB :=
  (chkN_sound [] sk_nil 2 490989902711 26418990215040 139 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 533996317547 28716293712000 151 NB :=
  (chkN_sound [] sk_nil 2 533996317547 28716293712000 151 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 541164053353 29099177628160 153 NB :=
  (chkN_sound [] sk_nil 2 541164053353 29099177628160 153 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 2 562667260771 30247829376640 159 NB :=
  (chkN_sound [] sk_nil 2 562667260771 30247829376640 159 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 584170468189 31396481125120 165 NB :=
  (chkN_sound [] sk_nil 2 584170468189 31396481125120 165 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 620009147219 33310900705920 175 NB :=
  (chkN_sound [] sk_nil 2 620009147219 33310900705920 175 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 107261582468887 5762977264082240 175 NB :=
  (chkN_sound [] sk_nil 2 107261582468887 5762977264082240 175 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 117411096370183 6306672425029440 183 NB :=
  (chkN_sound [] sk_nil 2 117411096370183 6306672425029440 183 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 684518769473 36756855951360 193 NB :=
  (chkN_sound [] sk_nil 2 684518769473 36756855951360 193 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 691686505279 37139739867520 195 NB :=
  (chkN_sound [] sk_nil 2 691686505279 37139739867520 195 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 139086329447527 7467576458826560 199 NB :=
  (chkN_sound [] sk_nil 2 139086329447527 7467576458826560 199 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 2 713189712697 38288391616000 201 NB :=
  (chkN_sound [] sk_nil 2 713189712697 38288391616000 201 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 141924752826703 7619581373542080 201 NB :=
  (chkN_sound [] sk_nil 2 141924752826703 7619581373542080 201 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 820705749787 44031650358400 231 NB :=
  (chkN_sound [] sk_nil 2 820705749787 44031650358400 231 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 856544428817 45946069939200 241 NB :=
  (chkN_sound [] sk_nil 2 856544428817 45946069939200 241 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 204714118487263 10981302157426880 241 NB :=
  (chkN_sound [] sk_nil 2 204714118487263 10981302157426880 241 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 208154631674143 11165469321099840 243 NB :=
  (chkN_sound [] sk_nil 2 208154631674143 11165469321099840 243 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 885215372041 47477605603840 249 NB :=
  (chkN_sound [] sk_nil 2 885215372041 47477605603840 249 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 225787261756903 12109278174434240 253 NB :=
  (chkN_sound [] sk_nil 2 225787261756903 12109278174434240 253 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 921054051071 49392025184640 259 NB :=
  (chkN_sound [] sk_nil 2 921054051071 49392025184640 259 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 236710891125247 12693941914410560 259 NB :=
  (chkN_sound [] sk_nil 2 236710891125247 12693941914410560 259 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 259332265328983 13904620857308480 271 NB :=
  (chkN_sound [] sk_nil 2 259332265328983 13904620857308480 271 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near595 : Good 3 3583867903 191441958080 19 NB :=
  (good_split (chkN_sound [(2, 33720613099327, 1820038695466560, 99), (2, 36559036478503, 1972426494098240, 103), (2, 369138394009, 19909963640320, 105), (2, 38021254582927, 2050917696911040, 105), (2, 404977073039, 21824383221120, 115), (2, 45762409253407, 2466346745944640, 115), (2, 455151223681, 24504570634240, 129), (2, 61502757083383, 3310605781077440, 133), (2, 490989902711, 26418990215040, 139), (2, 533996317547, 28716293712000, 151)] (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 sk_nil)))))))))) 3 3583867903 191441958080 19 151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 541164053353, 29099177628160, 153), (2, 562667260771, 30247829376640, 159), (2, 584170468189, 31396481125120, 165), (2, 620009147219, 33310900705920, 175), (2, 107261582468887, 5762977264082240, 175), (2, 117411096370183, 6306672425029440, 183), (2, 684518769473, 36756855951360, 193), (2, 691686505279, 37139739867520, 195), (2, 139086329447527, 7467576458826560, 199), (2, 713189712697, 38288391616000, 201), (2, 141924752826703, 7619581373542080, 201)] (sk_cons near575 (sk_cons near576 (sk_cons near577 (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 (sk_cons near582 (sk_cons near583 (sk_cons near584 (sk_cons near585 sk_nil))))))))))) 3 3583867903 191441958080 151 201 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 820705749787, 44031650358400, 231), (2, 856544428817, 45946069939200, 241), (2, 204714118487263, 10981302157426880, 241), (2, 208154631674143, 11165469321099840, 243), (2, 885215372041, 47477605603840, 249), (2, 225787261756903, 12109278174434240, 253), (2, 921054051071, 49392025184640, 259), (2, 236710891125247, 12693941914410560, 259), (2, 259332265328983, 13904620857308480, 271)] (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 (sk_cons near594 sk_nil))))))))) 3 3583867903 191441958080 201 277 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3583867903 191441958080 277 NB (by decide +kernel) rfl (by decide)))))

private theorem near596 : Good 2 131538703643809 7083257663365120 129 NB :=
  (chkN_sound [] sk_nil 2 131538703643809 7083257663365120 129 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 154324935771083 8300692574256000 151 NB :=
  (chkN_sound [] sk_nil 2 154324935771083 8300692574256000 151 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 156396411419017 8411368475246080 153 NB :=
  (chkN_sound [] sk_nil 2 156396411419017 8411368475246080 153 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 162610838362819 8743396178216320 159 NB :=
  (chkN_sound [] sk_nil 2 162610838362819 8743396178216320 159 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 2 168825265306621 9075423881186560 165 NB :=
  (chkN_sound [] sk_nil 2 168825265306621 9075423881186560 165 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 2 179182643546291 9628803386136960 175 NB :=
  (chkN_sound [] sk_nil 2 179182643546291 9628803386136960 175 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 2 197825924377697 10624886495047680 193 NB :=
  (chkN_sound [] sk_nil 2 197825924377697 10624886495047680 193 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 2 199897400025631 10735562396037760 195 NB :=
  (chkN_sound [] sk_nil 2 199897400025631 10735562396037760 195 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 2 206111826969433 11067590099008000 201 NB :=
  (chkN_sound [] sk_nil 2 206111826969433 11067590099008000 201 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 218540680857037 11731645504948480 213 NB :=
  (chkN_sound [] sk_nil 2 218540680857037 11731645504948480 213 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near606 : Good 3 1035737823967 55337950495040 19 NB :=
  (good_split (chkN_sound [(2, 131538703643809, 7083257663365120, 129), (2, 154324935771083, 8300692574256000, 151), (2, 156396411419017, 8411368475246080, 153), (2, 162610838362819, 8743396178216320, 159), (2, 168825265306621, 9075423881186560, 165), (2, 179182643546291, 9628803386136960, 175), (2, 197825924377697, 10624886495047680, 193), (2, 199897400025631, 10735562396037760, 195), (2, 206111826969433, 11067590099008000, 201), (2, 218540680857037, 11731645504948480, 213)] (sk_cons near596 (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 (sk_cons near601 (sk_cons near602 (sk_cons near603 (sk_cons near604 (sk_cons near605 sk_nil)))))))))) 3 1035737823967 55337950495040 19 213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1035737823967 55337950495040 213 NB (by decide +kernel) rfl (by decide)))

private theorem near607 : Good 2 13901439167 748307328000 61 NB :=
  (chkN_sound [] sk_nil 2 13901439167 748307328000 61 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 820184910853 44162604140800 61 NB :=
  (chkN_sound [] sk_nil 2 820184910853 44162604140800 61 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 2 48390909740327 2605606116096000 61 NB :=
  (chkN_sound [] sk_nil 2 48390909740327 2605606116096000 61 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 14372674393 773250905600 63 NB :=
  (chkN_sound [] sk_nil 2 14372674393 773250905600 63 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 53480721416353 2878039870643200 63 NB :=
  (chkN_sound [] sk_nil 2 53480721416353 2878039870643200 63 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 70865060138719 3807886556416000 69 NB :=
  (chkN_sound [] sk_nil 2 70865060138719 3807886556416000 69 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 2 1187748387133 63768256134400 73 NB :=
  (chkN_sound [] sk_nil 2 1187748387133 63768256134400 73 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 2 17200085749 922912371200 75 NB :=
  (chkN_sound [] sk_nil 2 17200085749 922912371200 75 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 2 1255606259677 67385074886400 75 NB :=
  (chkN_sound [] sk_nil 2 1255606259677 67385074886400 75 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 2 91659256956421 4919122938496000 75 NB :=
  (chkN_sound [] sk_nil 2 91659256956421 4919122938496000 75 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 2 2216926120717 118569296121600 99 NB :=
  (chkN_sound [] sk_nil 2 2216926120717 118569296121600 99 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 2 23797378913 1272122457600 103 NB :=
  (chkN_sound [] sk_nil 2 23797378913 1272122457600 103 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 2403535270213 128496840006400 103 NB :=
  (chkN_sound [] sk_nil 2 2403535270213 128496840006400 103 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 24268614139 1297066035200 105 NB :=
  (chkN_sound [] sk_nil 2 24268614139 1297066035200 105 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 2499667256317 133610273414400 105 NB :=
  (chkN_sound [] sk_nil 2 2499667256317 133610273414400 105 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 257465727400651 13761870633472000 105 NB :=
  (chkN_sound [] sk_nil 2 257465727400651 13761870633472000 105 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 3008601300397 160674055110400 115 NB :=
  (chkN_sound [] sk_nil 2 3008601300397 160674055110400 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near624 : Good 3 235617613 12471788800 21 NB :=
  (good_split (chkN_sound [(2, 13901439167, 748307328000, 61), (2, 820184910853, 44162604140800, 61), (2, 48390909740327, 2605606116096000, 61), (2, 14372674393, 773250905600, 63), (2, 53480721416353, 2878039870643200, 63), (2, 70865060138719, 3807886556416000, 69), (2, 1187748387133, 63768256134400, 73), (2, 17200085749, 922912371200, 75), (2, 1255606259677, 67385074886400, 75), (2, 91659256956421, 4919122938496000, 75)] (sk_cons near607 (sk_cons near608 (sk_cons near609 (sk_cons near610 (sk_cons near611 (sk_cons near612 (sk_cons near613 (sk_cons near614 (sk_cons near615 (sk_cons near616 sk_nil)))))))))) 3 235617613 12471788800 21 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2216926120717, 118569296121600, 99), (2, 23797378913, 1272122457600, 103), (2, 2403535270213, 128496840006400, 103), (2, 24268614139, 1297066035200, 105), (2, 2499667256317, 133610273414400, 105), (2, 257465727400651, 13761870633472000, 105), (2, 3008601300397, 160674055110400, 115)] (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 (sk_cons near623 sk_nil))))))) 3 235617613 12471788800 75 121 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 235617613 12471788800 121 NB (by decide +kernel) rfl (by decide))))

private theorem near625 : Good 2 15583513306207 841297608882240 61 NB :=
  (chkN_sound [] sk_nil 2 15583513306207 841297608882240 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near626 : Good 2 273080813467 14730429751680 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 273080813467 14730429751680 63 1399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 273080813467 14730429751680 1399 NB (by decide +kernel) rfl (by decide)))

private theorem near627 : Good 2 299941221349 16155955211520 69 NB :=
  (chkN_sound [] sk_nil 2 299941221349 16155955211520 69 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 2 326801629231 17581480671360 75 NB :=
  (chkN_sound [] sk_nil 2 326801629231 17581480671360 75 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 2 353662037113 19007006131200 81 NB :=
  (chkN_sound [] sk_nil 2 353662037113 19007006131200 81 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 2 45667170134047 2447864802121920 103 NB :=
  (chkN_sound [] sk_nil 2 45667170134047 2447864802121920 103 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 461103668641 24709107970560 105 NB :=
  (chkN_sound [] sk_nil 2 461103668641 24709107970560 105 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 57163424707543 3060840749853120 115 NB :=
  (chkN_sound [] sk_nil 2 57163424707543 3060840749853120 115 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 2 76825243277167 4108601962835520 133 NB :=
  (chkN_sound [] sk_nil 2 76825243277167 4108601962835520 133 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 2 702847339579 37538837109120 159 NB :=
  (chkN_sound [] sk_nil 2 702847339579 37538837109120 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near635 : Good 3 4476734647 237587576640 21 NB :=
  (good_split (chkN_sound [(2, 15583513306207, 841297608882240, 61), (2, 273080813467, 14730429751680, 63), (2, 299941221349, 16155955211520, 69), (2, 326801629231, 17581480671360, 75), (2, 353662037113, 19007006131200, 81), (2, 45667170134047, 2447864802121920, 103), (2, 461103668641, 24709107970560, 105), (2, 57163424707543, 3060840749853120, 115), (2, 76825243277167, 4108601962835520, 133), (2, 702847339579, 37538837109120, 159)] (sk_cons near625 (sk_cons near626 (sk_cons near627 (sk_cons near628 (sk_cons near629 (sk_cons near630 (sk_cons near631 (sk_cons near632 (sk_cons near633 (sk_cons near634 sk_nil)))))))))) 3 4476734647 237587576640 21 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4476734647 237587576640 159 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near636 : Good 2 5018419539287 270887252736000 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 5018419539287 270887252736000 61 1781 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5018419539287 270887252736000 1781 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near637 : Good 2 5188535455873 279916827827200 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 5188535455873 279916827827200 63 1375 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5188535455873 279916827827200 1375 2111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5188535455873 279916827827200 2111 NB (by decide +kernel) rfl (by decide))))

private theorem near638 : Good 2 5698883205631 307005553100800 69 NB :=
  (chkN_sound [] sk_nil 2 5698883205631 307005553100800 69 NB (by decide +kernel) rfl (by decide))

private theorem near639 : Good 2 6209230955389 334094278374400 75 NB :=
  (chkN_sound [] sk_nil 2 6209230955389 334094278374400 75 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 2 6719578705147 361183003648000 81 NB :=
  (chkN_sound [] sk_nil 2 6719578705147 361183003648000 81 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 2 8590853787593 460508329651200 103 NB :=
  (chkN_sound [] sk_nil 2 8590853787593 460508329651200 103 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 2 8760969704179 469537904742400 105 NB :=
  (chkN_sound [] sk_nil 2 8760969704179 469537904742400 105 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 2 902379879530437 48366918976012800 105 NB :=
  (chkN_sound [] sk_nil 2 902379879530437 48366918976012800 105 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 2 1086105069443317 58164007949964800 115 NB :=
  (chkN_sound [] sk_nil 2 1086105069443317 58164007949964800 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near645 : Good 3 85057958293 4514787545600 21 NB :=
  (good_split (chkN_sound [(2, 5018419539287, 270887252736000, 61), (2, 5188535455873, 279916827827200, 63), (2, 5698883205631, 307005553100800, 69), (2, 6209230955389, 334094278374400, 75), (2, 6719578705147, 361183003648000, 81), (2, 8590853787593, 460508329651200, 103), (2, 8760969704179, 469537904742400, 105), (2, 902379879530437, 48366918976012800, 105), (2, 1086105069443317, 58164007949964800, 115)] (sk_cons near636 (sk_cons near637 (sk_cons near638 (sk_cons near639 (sk_cons near640 (sk_cons near641 (sk_cons near642 (sk_cons near643 (sk_cons near644 sk_nil))))))))) 3 85057958293 4514787545600 21 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 85057958293 4514787545600 115 NB (by decide +kernel) rfl (by decide)))

private theorem near646 : Good 2 108278780906989 5833147912997120 69 NB :=
  (chkN_sound [] sk_nil 2 108278780906989 5833147912997120 69 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 2 117975388152391 6347837434732160 75 NB :=
  (chkN_sound [] sk_nil 2 117975388152391 6347837434732160 75 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 2 127671995397793 6862526956467200 81 NB :=
  (chkN_sound [] sk_nil 2 127671995397793 6862526956467200 81 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 166458424379401 8921285043407360 105 NB :=
  (chkN_sound [] sk_nil 2 166458424379401 8921285043407360 105 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 205244853361009 10980043130347520 129 NB :=
  (chkN_sound [] sk_nil 2 205244853361009 10980043130347520 129 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 240799079927483 12867238043376000 151 NB :=
  (chkN_sound [] sk_nil 2 240799079927483 12867238043376000 151 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 253727889588019 13553490739022720 159 NB :=
  (chkN_sound [] sk_nil 2 253727889588019 13553490739022720 159 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 2 263424496833421 14068180260757760 165 NB :=
  (chkN_sound [] sk_nil 2 263424496833421 14068180260757760 165 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 273121104078823 14582869782492800 171 NB :=
  (chkN_sound [] sk_nil 2 273121104078823 14582869782492800 171 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 3 1616101207567 85781586955840 21 NB :=
  (chkN_sound [(2, 108278780906989, 5833147912997120, 69), (2, 117975388152391, 6347837434732160, 75), (2, 127671995397793, 6862526956467200, 81), (2, 166458424379401, 8921285043407360, 105), (2, 205244853361009, 10980043130347520, 129), (2, 240799079927483, 12867238043376000, 151), (2, 253727889588019, 13553490739022720, 159), (2, 263424496833421, 14068180260757760, 165), (2, 273121104078823, 14582869782492800, 171)] (sk_cons near646 (sk_cons near647 (sk_cons near648 (sk_cons near649 (sk_cons near650 (sk_cons near651 (sk_cons near652 (sk_cons near653 (sk_cons near654 sk_nil))))))))) 3 1616101207567 85781586955840 21 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 10553188877 568713569280 39 NB :=
  (chkN_sound [] sk_nil 2 10553188877 568713569280 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near657 : Good 2 14447315572613 779137589913600 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 14447315572613 779137589913600 39 1303 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14447315572613 779137589913600 1303 NB (by decide +kernel) rfl (by decide)))

private theorem near658 : Good 2 17398500581 927901086720 63 NB :=
  (chkN_sound [] sk_nil 2 17398500581 927901086720 63 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 2 64739820661901 3453647844771840 63 NB :=
  (chkN_sound [] sk_nil 2 64739820661901 3453647844771840 63 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 3949129060375961 210672533497228800 63 NB :=
  (chkN_sound [] sk_nil 2 3949129060375961 210672533497228800 63 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 2 19109828507 1017697966080 69 NB :=
  (chkN_sound [] sk_nil 2 19109828507 1017697966080 69 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 2 85784020167923 4569463867699200 69 NB :=
  (chkN_sound [] sk_nil 2 85784020167923 4569463867699200 69 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 2 5747529351250841 306154094101992960 69 NB :=
  (chkN_sound [] sk_nil 2 5747529351250841 306154094101992960 69 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 2 1437800679161 76521907361280 73 NB :=
  (chkN_sound [] sk_nil 2 1437800679161 76521907361280 73 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 20821156433 1107494845440 75 NB :=
  (chkN_sound [] sk_nil 2 20821156433 1107494845440 75 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 2 110955942631457 5902947526195200 75 NB :=
  (chkN_sound [] sk_nil 2 110955942631457 5902947526195200 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near667 : Good 3 285221321 14966146560 25 NB :=
  (good_split (chkN_sound [(2, 10553188877, 568713569280, 39), (2, 14447315572613, 779137589913600, 39), (2, 17398500581, 927901086720, 63), (2, 64739820661901, 3453647844771840, 63), (2, 3949129060375961, 210672533497228800, 63), (2, 19109828507, 1017697966080, 69), (2, 85784020167923, 4569463867699200, 69), (2, 5747529351250841, 306154094101992960, 69), (2, 1437800679161, 76521907361280, 73), (2, 20821156433, 1107494845440, 75), (2, 110955942631457, 5902947526195200, 75)] (sk_cons near656 (sk_cons near657 (sk_cons near658 (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 (sk_cons near666 sk_nil))))))))))) 3 285221321 14966146560 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 285221321 14966146560 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near668 : Good 2 5582636915933 301418191718400 39 NB :=
  (good_split (chkN_sound [] sk_nil 2 5582636915933 301418191718400 39 1759 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5582636915933 301418191718400 1759 NB (by decide +kernel) rfl (by decide)))

private theorem near669 : Good 2 11014391753057 586972268083200 75 NB :=
  (chkN_sound [] sk_nil 2 11014391753057 586972268083200 75 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 11919684225911 634564614144000 81 NB :=
  (chkN_sound [] sk_nil 2 11919684225911 634564614144000 81 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 2 1195136946246089 63543714048844800 91 NB :=
  (chkN_sound [] sk_nil 2 1195136946246089 63543714048844800 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near672 : Good 3 150882078809 7932057676800 25 NB :=
  (good_split (chkN_sound [(2, 5582636915933, 301418191718400, 39), (2, 11014391753057, 586972268083200, 75), (2, 11919684225911, 634564614144000, 81), (2, 1195136946246089, 63543714048844800, 91)] (sk_cons near668 (sk_cons near669 (sk_cons near670 (sk_cons near671 sk_nil)))) 3 150882078809 7932057676800 25 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 150882078809 7932057676800 91 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near673 : Good 3 3470287812607 182437950155840 25 NB :=
  (good_split (chkN_sound [] sk_nil 3 3470287812607 182437950155840 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3470287812607 182437950155840 73 NB (by decide +kernel) rfl (by decide)))

private theorem near674 : Good 2 18216180504599 973921987392000 39 NB :=
  (chkN_sound [] sk_nil 2 18216180504599 973921987392000 39 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 2 604532790323 32233338153600 43 NB :=
  (chkN_sound [] sk_nil 2 604532790323 32233338153600 43 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 2 1016219620532963 54185027158896000 43 NB :=
  (chkN_sound [] sk_nil 2 1016219620532963 54185027158896000 43 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 2 794415784547 42223240982400 49 NB :=
  (chkN_sound [] sk_nil 2 794415784547 42223240982400 49 NB (by decide +kernel) rfl (by decide))

private theorem near678 : Good 2 1251861179723 66243906211200 61 NB :=
  (chkN_sound [] sk_nil 2 1251861179723 66243906211200 61 NB (by decide +kernel) rfl (by decide))

private theorem near679 : Good 2 21937239863 1159876358400 63 NB :=
  (chkN_sound [] sk_nil 2 21937239863 1159876358400 63 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 2 24095001161 1272122457600 69 NB :=
  (chkN_sound [] sk_nil 2 24095001161 1272122457600 69 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 2 108162460211729 5711829834624000 69 NB :=
  (chkN_sound [] sk_nil 2 108162460211729 5711829834624000 69 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 2 7246884834185843 382692617627491200 69 NB :=
  (chkN_sound [] sk_nil 2 7246884834185843 382692617627491200 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near683 : Good 3 359626883 18707683200 31 NB :=
  (good_split (chkN_sound [(2, 18216180504599, 973921987392000, 39), (2, 604532790323, 32233338153600, 43), (2, 1016219620532963, 54185027158896000, 43), (2, 794415784547, 42223240982400, 49), (2, 1251861179723, 66243906211200, 61), (2, 21937239863, 1159876358400, 63), (2, 24095001161, 1272122457600, 69), (2, 108162460211729, 5711829834624000, 69), (2, 7246884834185843, 382692617627491200, 69)] (sk_cons near674 (sk_cons near675 (sk_cons near676 (sk_cons near677 (sk_cons near678 (sk_cons near679 (sk_cons near680 (sk_cons near681 (sk_cons near682 sk_nil))))))))) 3 359626883 18707683200 31 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359626883 18707683200 69 NB (by decide +kernel) rfl (by decide)))

private theorem near684 : Good 2 323304567817 17380684871680 33 NB :=
  (chkN_sound [] sk_nil 2 323304567817 17380684871680 33 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 2 528269234633371 28276201700614400 39 NB :=
  (chkN_sound [] sk_nil 2 528269234633371 28276201700614400 39 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 2 17531450919367 935841251059520 43 NB :=
  (chkN_sound [] sk_nil 2 17531450919367 935841251059520 43 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 2 490171441529 26071027307520 49 NB :=
  (chkN_sound [] sk_nil 2 490171441529 26071027307520 49 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 2 23038057751863 1225881429855680 49 NB :=
  (chkN_sound [] sk_nil 2 23038057751863 1225881429855680 49 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 2 615321596813 32588784134400 61 NB :=
  (chkN_sound [] sk_nil 2 615321596813 32588784134400 61 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 2 36303974211967 1923281410331840 61 NB :=
  (chkN_sound [] sk_nil 2 36303974211967 1923281410331840 61 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 2 2141934478506053 113474146355980800 61 NB :=
  (chkN_sound [] sk_nil 2 2141934478506053 113474146355980800 61 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 2 636179956027 33675076938880 63 NB :=
  (chkN_sound [] sk_nil 2 636179956027 33675076938880 63 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 2 38806977317647 2054722839673920 63 NB :=
  (chkN_sound [] sk_nil 2 38806977317647 2054722839673920 63 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 2367225616376467 125338636366511360 63 NB :=
  (chkN_sound [] sk_nil 2 2367225616376467 125338636366511360 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near695 : Good 3 10429179607 543146402240 31 NB :=
  (good_split (chkN_sound [(2, 323304567817, 17380684871680, 33), (2, 528269234633371, 28276201700614400, 39), (2, 17531450919367, 935841251059520, 43), (2, 490171441529, 26071027307520, 49), (2, 23038057751863, 1225881429855680, 49), (2, 615321596813, 32588784134400, 61), (2, 36303974211967, 1923281410331840, 61), (2, 2141934478506053, 113474146355980800, 61), (2, 636179956027, 33675076938880, 63), (2, 38806977317647, 2054722839673920, 63), (2, 2367225616376467, 125338636366511360, 63)] (sk_cons near684 (sk_cons near685 (sk_cons near686 (sk_cons near687 (sk_cons near688 (sk_cons near689 (sk_cons near690 (sk_cons near691 (sk_cons near692 (sk_cons near693 (sk_cons near694 sk_nil))))))))))) 3 10429179607 543146402240 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10429179607 543146402240 63 NB (by decide +kernel) rfl (by decide)))

private theorem near696 : Good 3 302446208603 15751869254400 31 NB :=
  (chkN_sound [] sk_nil 3 302446208603 15751869254400 31 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 3 8770940049487 456804831967040 31 NB :=
  (chkN_sound [] sk_nil 3 8770940049487 456804831967040 31 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 2 849203080033 45038123714560 49 NB :=
  (chkN_sound [] sk_nil 2 849203080033 45038123714560 49 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 2 22681295483 1197291724800 61 NB :=
  (chkN_sound [] sk_nil 2 22681295483 1197291724800 61 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 2 1338196433497 70660166625280 61 NB :=
  (chkN_sound [] sk_nil 2 1338196433497 70660166625280 61 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 2 1430459330377 75489243248640 63 NB :=
  (chkN_sound [] sk_nil 2 1430459330377 75489243248640 63 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 2 5322739168332817 280896711329638400 63 NB :=
  (chkN_sound [] sk_nil 2 5322739168332817 280896711329638400 63 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 2 25756725379 1356930621440 69 NB :=
  (chkN_sound [] sk_nil 2 25756725379 1356930621440 69 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 2 115621940226331 6092618490265600 69 NB :=
  (chkN_sound [] sk_nil 2 115621940226331 6092618490265600 69 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 2 1937905263217 102029209815040 73 NB :=
  (chkN_sound [] sk_nil 2 1937905263217 102029209815040 73 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 2 149549313981529 7870596701593600 75 NB :=
  (chkN_sound [] sk_nil 2 149549313981529 7870596701593600 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near707 : Good 3 384428737 19954862080 33 NB :=
  (good_split (chkN_sound [(2, 849203080033, 45038123714560, 49), (2, 22681295483, 1197291724800, 61), (2, 1338196433497, 70660166625280, 61), (2, 1430459330377, 75489243248640, 63), (2, 5322739168332817, 280896711329638400, 63), (2, 25756725379, 1356930621440, 69), (2, 115621940226331, 6092618490265600, 69), (2, 1937905263217, 102029209815040, 73), (2, 149549313981529, 7870596701593600, 75)] (sk_cons near698 (sk_cons near699 (sk_cons near700 (sk_cons near701 (sk_cons near702 (sk_cons near703 (sk_cons near704 (sk_cons near705 (sk_cons near706 sk_nil))))))))) 3 384428737 19954862080 33 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 384428737 19954862080 75 NB (by decide +kernel) rfl (by decide)))

private theorem near708 : Good 3 11917290847 619224313920 33 NB :=
  (chkN_sound [] sk_nil 3 11917290847 619224313920 33 NB (by decide +kernel) rfl (by decide))

private theorem near709 : Good 3 369436016257 19196577320960 33 NB :=
  (chkN_sound [] sk_nil 3 369436016257 19196577320960 33 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 3 458834299 23696398720 39 NB :=
  (chkN_sound [] sk_nil 3 458834299 23696398720 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near711 : Good 4 12400927 623589440 13 NB :=
  (good_split (chkN_sound [(3, 3583867903, 191441958080, 19), (3, 1035737823967, 55337950495040, 19), (3, 235617613, 12471788800, 21), (3, 4476734647, 237587576640, 21), (3, 85057958293, 4514787545600, 21), (3, 1616101207567, 85781586955840, 21), (3, 285221321, 14966146560, 25), (3, 150882078809, 7932057676800, 25), (3, 3470287812607, 182437950155840, 25), (3, 359626883, 18707683200, 31), (3, 10429179607, 543146402240, 31), (3, 302446208603, 15751869254400, 31), (3, 8770940049487, 456804831967040, 31)] (sk_cons near595 (sk_cons near606 (sk_cons near624 (sk_cons near635 (sk_cons near645 (sk_cons near655 (sk_cons near667 (sk_cons near672 (sk_cons near673 (sk_cons near683 (sk_cons near695 (sk_cons near696 (sk_cons near697 sk_nil))))))))))))) 4 12400927 623589440 13 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 384428737, 19954862080, 33), (3, 11917290847, 619224313920, 33), (3, 369436016257, 19196577320960, 33), (3, 458834299, 23696398720, 39)] (sk_cons near707 (sk_cons near708 (sk_cons near709 (sk_cons near710 sk_nil)))) 4 12400927 623589440 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near712 : Good 2 4060522334099 219009610260480 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 4060522334099 219009610260480 105 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4060522334099 219009610260480 1413 NB (by decide +kernel) rfl (by decide)))

private theorem near713 : Good 2 5952804586883 320090968842240 153 NB :=
  (chkN_sound [] sk_nil 2 5952804586883 320090968842240 153 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 2 6189339868481 332726138664960 159 NB :=
  (chkN_sound [] sk_nil 2 6189339868481 332726138664960 159 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 2 6425875150079 345361308487680 165 NB :=
  (chkN_sound [] sk_nil 2 6425875150079 345361308487680 165 NB (by decide +kernel) rfl (by decide))

private theorem near716 : Good 2 7608551558069 408537157601280 195 NB :=
  (chkN_sound [] sk_nil 2 7608551558069 408537157601280 195 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 2 7845086839667 421172327424000 201 NB :=
  (chkN_sound [] sk_nil 2 7845086839667 421172327424000 201 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near718 : Good 3 39422546933 2105861637120 19 NB :=
  (good_split (chkN_sound [(2, 4060522334099, 219009610260480, 105), (2, 5952804586883, 320090968842240, 153), (2, 6189339868481, 332726138664960, 159), (2, 6425875150079, 345361308487680, 165), (2, 7608551558069, 408537157601280, 195), (2, 7845086839667, 421172327424000, 201)] (sk_cons near712 (sk_cons near713 (sk_cons near714 (sk_cons near715 (sk_cons near716 (sk_cons near717 sk_nil)))))) 3 39422546933 2105861637120 19 229 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39422546933 2105861637120 229 NB (by decide +kernel) rfl (by decide)))

private theorem near719 : Good 2 9022034019383 485788668211200 61 NB :=
  (chkN_sound [] sk_nil 2 9022034019383 485788668211200 61 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 2 1008251826520631 54110354847744000 75 NB :=
  (chkN_sound [] sk_nil 2 1008251826520631 54110354847744000 75 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 2 204751705697 10975174656000 81 NB :=
  (chkN_sound [] sk_nil 2 204751705697 10975174656000 81 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 2 1277855395254977 68507040202752000 81 NB :=
  (chkN_sound [] sk_nil 2 1277855395254977 68507040202752000 81 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 2 20529598238303 1099026552115200 91 NB :=
  (chkN_sound [] sk_nil 2 20529598238303 1099026552115200 91 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 2 26438887972343 1413465306009600 103 NB :=
  (chkN_sound [] sk_nil 2 26438887972343 1413465306009600 103 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 2 266954755529 14267727052800 105 NB :=
  (chkN_sound [] sk_nil 2 266954755529 14267727052800 105 NB (by decide +kernel) rfl (by decide))

private theorem near726 : Good 2 2832123001407161 151380584030208000 105 NB :=
  (chkN_sound [] sk_nil 2 2832123001407161 151380584030208000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near727 : Good 3 2591793743 137189683200 21 NB :=
  (good_split (chkN_sound [(2, 9022034019383, 485788668211200, 61), (2, 1008251826520631, 54110354847744000, 75), (2, 204751705697, 10975174656000, 81), (2, 1277855395254977, 68507040202752000, 81), (2, 20529598238303, 1099026552115200, 91), (2, 26438887972343, 1413465306009600, 103), (2, 266954755529, 14267727052800, 105), (2, 2832123001407161, 151380584030208000, 105)] (sk_cons near719 (sk_cons near720 (sk_cons near721 (sk_cons near722 (sk_cons near723 (sk_cons near724 (sk_cons near725 (sk_cons near726 sk_nil)))))))) 3 2591793743 137189683200 21 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2591793743 137189683200 109 NB (by decide +kernel) rfl (by decide)))

private theorem near728 : Good 2 62687715261941 3377061241651200 69 NB :=
  (chkN_sound [] sk_nil 2 62687715261941 3377061241651200 69 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 2 118825967735321 6356821160755200 129 NB :=
  (chkN_sound [] sk_nil 2 118825967735321 6356821160755200 129 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 2 146895093972011 7846701120307200 159 NB :=
  (chkN_sound [] sk_nil 2 146895093972011 7846701120307200 159 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 2 158122744466687 8442653104128000 171 NB :=
  (chkN_sound [] sk_nil 2 158122744466687 8442653104128000 171 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 3 935637541223 49662665318400 21 NB :=
  (chkN_sound [(2, 62687715261941, 3377061241651200, 69), (2, 118825967735321, 6356821160755200, 129), (2, 146895093972011, 7846701120307200, 159), (2, 158122744466687, 8442653104128000, 171)] (sk_cons near728 (sk_cons near729 (sk_cons near730 (sk_cons near731 sk_nil)))) 3 935637541223 49662665318400 21 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 3 114720975677 5974610703360 31 NB :=
  (chkN_sound [] sk_nil 3 114720975677 5974610703360 31 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 3 4228716107 219503493120 33 NB :=
  (chkN_sound [] sk_nil 3 4228716107 219503493120 33 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 3 229305541157 11818891207680 43 NB :=
  (chkN_sound [] sk_nil 3 229305541157 11818891207680 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near736 : Good 4 136410197 6859484160 13 NB :=
  (good_split (chkN_sound [(3, 39422546933, 2105861637120, 19), (3, 2591793743, 137189683200, 21), (3, 935637541223, 49662665318400, 21), (3, 114720975677, 5974610703360, 31), (3, 4228716107, 219503493120, 33), (3, 229305541157, 11818891207680, 43)] (sk_cons near718 (sk_cons near727 (sk_cons near732 (sk_cons near733 (sk_cons near734 (sk_cons near735 sk_nil)))))) 4 136410197 6859484160 13 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 136410197 6859484160 49 NB (by decide +kernel) rfl (by decide)))

private theorem near737 : Good 2 22893314131919 1228396429056000 75 NB :=
  (chkN_sound [] sk_nil 2 22893314131919 1228396429056000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near738 : Good 3 313607042903 16599951744000 21 NB :=
  (good_split (chkN_sound [(2, 22893314131919, 1228396429056000, 75)] (sk_cons near737 sk_nil) 3 313607042903 16599951744000 21 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 313607042903 16599951744000 89 NB (by decide +kernel) rfl (by decide)))

private theorem near739 : Good 3 511674648947 26559922790400 33 NB :=
  (chkN_sound [] sk_nil 3 511674648947 26559922790400 33 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 3 27745970479997 1430085842745600 43 NB :=
  (chkN_sound [] sk_nil 3 27745970479997 1430085842745600 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near741 : Good 4 16505633837 829997587200 13 NB :=
  (good_split (chkN_sound [(3, 313607042903, 16599951744000, 21), (3, 511674648947, 26559922790400, 33), (3, 27745970479997, 1430085842745600, 43)] (sk_cons near738 (sk_cons near739 (sk_cons near740 sk_nil))) 4 16505633837 829997587200 13 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 16505633837 829997587200 53 NB (by decide +kernel) rfl (by decide)))

private theorem near742 : Good 2 251826455451109 13512360720089600 75 NB :=
  (chkN_sound [] sk_nil 2 251826455451109 13512360720089600 75 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 2 272524520282707 14607957535232000 81 NB :=
  (chkN_sound [] sk_nil 2 272524520282707 14607957535232000 81 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 2 348417424665233 18625145857420800 103 NB :=
  (chkN_sound [] sk_nil 2 348417424665233 18625145857420800 103 NB (by decide +kernel) rfl (by decide))

private theorem near745 : Good 2 355316779609099 18990344795801600 105 NB :=
  (chkN_sound [] sk_nil 2 355316779609099 18990344795801600 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near746 : Good 3 3449677471933 182599469190400 21 NB :=
  (good_split (chkN_sound [(2, 251826455451109, 13512360720089600, 75), (2, 272524520282707, 14607957535232000, 81), (2, 348417424665233, 18625145857420800, 103), (2, 355316779609099, 18990344795801600, 105)] (sk_cons near742 (sk_cons near743 (sk_cons near744 (sk_cons near745 sk_nil)))) 3 3449677471933 182599469190400 21 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3449677471933 182599469190400 109 NB (by decide +kernel) rfl (by decide)))

private theorem near747 : Good 3 4175925360761 219119363028480 25 NB :=
  (chkN_sound [] sk_nil 3 4175925360761 219119363028480 25 NB (by decide +kernel) rfl (by decide))

private theorem near748 : Good 3 5265297194003 273899203785600 31 NB :=
  (chkN_sound [] sk_nil 3 5265297194003 273899203785600 31 NB (by decide +kernel) rfl (by decide))

private theorem near749 : Good 4 181561972207 9129973459520 13 NB :=
  (chkN_sound [(3, 3449677471933, 182599469190400, 21), (3, 4175925360761, 219119363028480, 25), (3, 5265297194003, 273899203785600, 31)] (sk_cons near746 (sk_cons near747 (sk_cons near748 sk_nil))) 4 181561972207 9129973459520 13 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 4 21968998637047 1104726788605760 13 NB :=
  (chkN_sound [] sk_nil 4 21968998637047 1104726788605760 13 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 4 241658985007517 12151994674663680 13 NB :=
  (chkN_sound [] sk_nil 4 241658985007517 12151994674663680 13 NB (by decide +kernel) rfl (by decide))


private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩


private theorem cover0 : LGh 2 191191 10321920 193 0 :=
  lchk_sound [] lsk_nil
    2 191191 10321920 193 0 (by decide +kernel) rfl (by decide)

private theorem cover1 : LGh 2 193193 10429440 195 0 :=
  lchk_sound [] lsk_nil
    2 193193 10429440 195 0 (by decide +kernel) rfl (by decide)

private theorem cover2 : LGh 2 197197 10644480 199 0 :=
  lchk_sound [] lsk_nil
    2 197197 10644480 199 0 (by decide +kernel) rfl (by decide)

private theorem cover3 : LGh 2 199199 10752000 201 0 :=
  lchk_sound [] lsk_nil
    2 199199 10752000 201 0 (by decide +kernel) rfl (by decide)

private theorem cover4 : LGh 2 211211 11397120 213 0 :=
  lchk_sound [] lsk_nil
    2 211211 11397120 213 0 (by decide +kernel) rfl (by decide)

private theorem cover5 : LGh 2 221221 11934720 223 0 :=
  lchk_sound [] lsk_nil
    2 221221 11934720 223 0 (by decide +kernel) rfl (by decide)

private theorem cover6 : LGh 2 223223 12042240 225 0 :=
  lchk_sound [] lsk_nil
    2 223223 12042240 225 0 (by decide +kernel) rfl (by decide)

private theorem cover7 : LGh 2 227227 12257280 229 0 :=
  lchk_sound [] lsk_nil
    2 227227 12257280 229 0 (by decide +kernel) rfl (by decide)

private theorem cover8 : LGh 2 229229 12364800 231 0 :=
  lchk_sound [] lsk_nil
    2 229229 12364800 231 0 (by decide +kernel) rfl (by decide)

private theorem cover9 : LGh 2 233233 12579840 235 0 :=
  lchk_sound [] lsk_nil
    2 233233 12579840 235 0 (by decide +kernel) rfl (by decide)

private theorem cover10 : LGh 2 239239 12902400 241 0 :=
  lchk_sound [] lsk_nil
    2 239239 12902400 241 0 (by decide +kernel) rfl (by decide)

private theorem cover11 : LGh 2 241241 13009920 243 0 :=
  lchk_sound [] lsk_nil
    2 241241 13009920 243 0 (by decide +kernel) rfl (by decide)

private theorem cover12 : LGh 2 247247 13332480 249 0 :=
  lchk_sound [] lsk_nil
    2 247247 13332480 249 0 (by decide +kernel) rfl (by decide)

private theorem cover13 : LGh 2 251251 13547520 253 0 :=
  lchk_sound [] lsk_nil
    2 251251 13547520 253 0 (by decide +kernel) rfl (by decide)

private theorem cover14 : LGh 2 257257 13870080 259 0 :=
  lchk_sound [] lsk_nil
    2 257257 13870080 259 0 (by decide +kernel) rfl (by decide)

private theorem cover15 : LGh 2 263263 14192640 265 0 :=
  lchk_sound [] lsk_nil
    2 263263 14192640 265 0 (by decide +kernel) rfl (by decide)

private theorem cover16 : LGh 2 269269 14515200 271 0 :=
  lchk_sound [] lsk_nil
    2 269269 14515200 271 0 (by decide +kernel) rfl (by decide)

private theorem cover17 : LGh 2 271271 14622720 273 0 :=
  lchk_sound [] lsk_nil
    2 271271 14622720 273 0 (by decide +kernel) rfl (by decide)

private theorem cover18 : LGh 2 277277 14945280 279 0 :=
  lchk_sound [] lsk_nil
    2 277277 14945280 279 0 (by decide +kernel) rfl (by decide)

private theorem cover19 : LGh 2 281281 15160320 283 0 :=
  lchk_sound [] lsk_nil
    2 281281 15160320 283 0 (by decide +kernel) rfl (by decide)

private theorem cover20 : LGh 2 283283 15267840 285 0 :=
  lchk_sound [] lsk_nil
    2 283283 15267840 285 0 (by decide +kernel) rfl (by decide)

private theorem cover21 : LGh 2 289289 15590400 291 0 :=
  lchk_sound [] lsk_nil
    2 289289 15590400 291 0 (by decide +kernel) rfl (by decide)

private theorem cover22 : LGh 2 293293 15805440 295 0 :=
  lchk_sound [] lsk_nil
    2 293293 15805440 295 0 (by decide +kernel) rfl (by decide)

private theorem cover23 : LGh 2 299299 16128000 301 0 :=
  lchk_sound [] lsk_nil
    2 299299 16128000 301 0 (by decide +kernel) rfl (by decide)

private theorem cover24 : LGh 2 307307 16558080 309 0 :=
  lchk_sound [] lsk_nil
    2 307307 16558080 309 0 (by decide +kernel) rfl (by decide)

private theorem cover25 : LGh 2 311311 16773120 313 0 :=
  lchk_sound [] lsk_nil
    2 311311 16773120 313 0 (by decide +kernel) rfl (by decide)

private theorem cover26 : LGh 2 313313 16880640 315 0 :=
  lchk_sound [] lsk_nil
    2 313313 16880640 315 0 (by decide +kernel) rfl (by decide)

private theorem cover27 : LGh 2 317317 17095680 319 0 :=
  lchk_sound [] lsk_nil
    2 317317 17095680 319 0 (by decide +kernel) rfl (by decide)

private theorem cover28 : LGh 2 323323 17418240 325 0 :=
  lchk_sound [] lsk_nil
    2 323323 17418240 325 0 (by decide +kernel) rfl (by decide)

private theorem cover29 : LGh 2 331331 17848320 333 0 :=
  lchk_sound [] lsk_nil
    2 331331 17848320 333 0 (by decide +kernel) rfl (by decide)

private theorem cover30 : LGh 2 337337 18170880 339 0 :=
  lchk_sound [] lsk_nil
    2 337337 18170880 339 0 (by decide +kernel) rfl (by decide)

private theorem cover31 : LGh 2 347347 18708480 349 0 :=
  lchk_sound [] lsk_nil
    2 347347 18708480 349 0 (by decide +kernel) rfl (by decide)

private theorem cover32 : LGh 2 349349 18816000 351 0 :=
  lchk_sound [] lsk_nil
    2 349349 18816000 351 0 (by decide +kernel) rfl (by decide)

private theorem cover33 : LGh 2 353353 19031040 355 0 :=
  lchk_sound [] lsk_nil
    2 353353 19031040 355 0 (by decide +kernel) rfl (by decide)

private theorem cover34 : LGh 2 359359 19353600 361 0 :=
  lchk_sound [] lsk_nil
    2 359359 19353600 361 0 (by decide +kernel) rfl (by decide)

private theorem cover35 : LGh 2 361361 19461120 363 0 :=
  lchk_sound [] lsk_nil
    2 361361 19461120 363 0 (by decide +kernel) rfl (by decide)

private theorem cover36 : LGh 2 367367 19783680 369 0 :=
  lchk_sound [] lsk_nil
    2 367367 19783680 369 0 (by decide +kernel) rfl (by decide)

private theorem cover37 : LGh 2 373373 20106240 375 0 :=
  lchk_sound [] lsk_nil
    2 373373 20106240 375 0 (by decide +kernel) rfl (by decide)

private theorem cover38 : LGh 2 377377 20321280 379 0 :=
  lchk_sound [] lsk_nil
    2 377377 20321280 379 0 (by decide +kernel) rfl (by decide)

private theorem cover39 : LGh 2 379379 20428800 381 0 :=
  lchk_sound [] lsk_nil
    2 379379 20428800 381 0 (by decide +kernel) rfl (by decide)

private theorem cover40 : LGh 2 383383 20643840 385 0 :=
  lchk_sound [] lsk_nil
    2 383383 20643840 385 0 (by decide +kernel) rfl (by decide)

private theorem cover41 : LGh 2 389389 20966400 391 0 :=
  lchk_sound [] lsk_nil
    2 389389 20966400 391 0 (by decide +kernel) rfl (by decide)

private theorem cover42 : LGh 2 391391 21073920 393 0 :=
  lchk_sound [] lsk_nil
    2 391391 21073920 393 0 (by decide +kernel) rfl (by decide)

private theorem cover43 : LGh 2 397397 21396480 399 0 :=
  lchk_sound [] lsk_nil
    2 397397 21396480 399 0 (by decide +kernel) rfl (by decide)

private theorem cover44 : LGh 3 1001 53760 15 0 :=
  lchk_sound [(2, 191191, 10321920, 193), (2, 193193, 10429440, 195), (2, 197197, 10644480, 199), (2, 199199, 10752000, 201), (2, 211211, 11397120, 213), (2, 221221, 11934720, 223), (2, 223223, 12042240, 225), (2, 227227, 12257280, 229), (2, 229229, 12364800, 231), (2, 233233, 12579840, 235), (2, 239239, 12902400, 241), (2, 241241, 13009920, 243), (2, 247247, 13332480, 249), (2, 251251, 13547520, 253), (2, 257257, 13870080, 259), (2, 263263, 14192640, 265), (2, 269269, 14515200, 271), (2, 271271, 14622720, 273), (2, 277277, 14945280, 279), (2, 281281, 15160320, 283), (2, 283283, 15267840, 285), (2, 289289, 15590400, 291), (2, 293293, 15805440, 295), (2, 299299, 16128000, 301), (2, 307307, 16558080, 309), (2, 311311, 16773120, 313), (2, 313313, 16880640, 315), (2, 317317, 17095680, 319), (2, 323323, 17418240, 325), (2, 331331, 17848320, 333), (2, 337337, 18170880, 339), (2, 347347, 18708480, 349), (2, 349349, 18816000, 351), (2, 353353, 19031040, 355), (2, 359359, 19353600, 361), (2, 361361, 19461120, 363), (2, 367367, 19783680, 369), (2, 373373, 20106240, 375), (2, 377377, 20321280, 379), (2, 379379, 20428800, 381), (2, 383383, 20643840, 385), (2, 389389, 20966400, 391), (2, 391391, 21073920, 393), (2, 397397, 21396480, 399)] (lsk_cons cover0 (lsk_cons cover1 (lsk_cons cover2 (lsk_cons cover3 (lsk_cons cover4 (lsk_cons cover5 (lsk_cons cover6 (lsk_cons cover7 (lsk_cons cover8 (lsk_cons cover9 (lsk_cons cover10 (lsk_cons cover11 (lsk_cons cover12 (lsk_cons cover13 (lsk_cons cover14 (lsk_cons cover15 (lsk_cons cover16 (lsk_cons cover17 (lsk_cons cover18 (lsk_cons cover19 (lsk_cons cover20 (lsk_cons cover21 (lsk_cons cover22 (lsk_cons cover23 (lsk_cons cover24 (lsk_cons cover25 (lsk_cons cover26 (lsk_cons cover27 (lsk_cons cover28 (lsk_cons cover29 (lsk_cons cover30 (lsk_cons cover31 (lsk_cons cover32 (lsk_cons cover33 (lsk_cons cover34 (lsk_cons cover35 (lsk_cons cover36 (lsk_cons cover37 (lsk_cons cover38 (lsk_cons cover39 (lsk_cons cover40 (lsk_cons cover41 (lsk_cons cover42 (lsk_cons cover43 lsk_nil))))))))))))))))))))))))))))))))))))))))))))
    3 1001 53760 15 0 (by decide +kernel) rfl (by decide)

private theorem cover45 : LGh 3 1309 69120 19 0 :=
  lchk_sound [] lsk_nil
    3 1309 69120 19 0 (by decide +kernel) rfl (by decide)

private theorem cover46 : LGh 3 1463 76800 21 0 :=
  lchk_sound [] lsk_nil
    3 1463 76800 21 0 (by decide +kernel) rfl (by decide)

private theorem cover47 : LGh 3 22253 1178880 19 0 :=
  lchk_sound [] lsk_nil
    3 22253 1178880 19 0 (by decide +kernel) rfl (by decide)

private theorem cover48 : LGh 3 1771 92160 25 0 :=
  lchk_sound [] lsk_nil
    3 1771 92160 25 0 (by decide +kernel) rfl (by decide)

private theorem cover49 : LGh 3 27797 1463040 21 0 :=
  lchk_sound [] lsk_nil
    3 27797 1463040 21 0 (by decide +kernel) rfl (by decide)

private theorem cover50 : LGh 3 40733 2123520 25 0 :=
  lchk_sound [] lsk_nil
    3 40733 2123520 25 0 (by decide +kernel) rfl (by decide)

private theorem cover51 : LGh 4 77 3840 13 0 :=
  lchk_sound [(3, 1001, 53760, 15), (3, 1309, 69120, 19), (3, 1463, 76800, 21), (3, 22253, 1178880, 19), (3, 1771, 92160, 25), (3, 27797, 1463040, 21), (3, 40733, 2123520, 25)] (lsk_cons cover44 (lsk_cons cover45 (lsk_cons cover46 (lsk_cons cover47 (lsk_cons cover48 (lsk_cons cover49 (lsk_cons cover50 lsk_nil)))))))
    4 77 3840 13 0 (by decide +kernel) rfl (by decide)

private theorem cover52 : LGh 2 1022329 55157760 73 0 :=
  lchk_sound [] lsk_nil
    2 1022329 55157760 73 0 (by decide +kernel) rfl (by decide)

private theorem cover53 : LGh 2 964733 52093440 69 0 :=
  lchk_sound [] lsk_nil
    2 964733 52093440 69 0 (by decide +kernel) rfl (by decide)

private theorem cover54 : LGh 2 1051127 56689920 75 0 :=
  lchk_sound [] lsk_nil
    2 1051127 56689920 75 0 (by decide +kernel) rfl (by decide)

private theorem cover55 : LGh 3 14399 766080 19 0 :=
  lchk_sound [(2, 1022329, 55157760, 73), (2, 964733, 52093440, 69), (2, 1051127, 56689920, 75)] (lsk_cons cover52 (lsk_cons cover53 (lsk_cons cover54 lsk_nil)))
    3 14399 766080 19 0 (by decide +kernel) rfl (by decide)

private theorem cover56 : LGh 3 16093 851200 21 0 :=
  lchk_sound [] lsk_nil
    3 16093 851200 21 0 (by decide +kernel) rfl (by decide)

private theorem cover57 : LGh 3 19481 1021440 25 0 :=
  lchk_sound [] lsk_nil
    3 19481 1021440 25 0 (by decide +kernel) rfl (by decide)

private theorem cover58 : LGh 4 847 42560 13 0 :=
  lchk_sound [(3, 14399, 766080, 19), (3, 16093, 851200, 21), (3, 19481, 1021440, 25)] (lsk_cons cover55 (lsk_cons cover56 (lsk_cons cover57 lsk_nil)))
    4 847 42560 13 0 (by decide +kernel) rfl (by decide)

private theorem cover59 : LGh 4 9317 468480 13 0 :=
  lchk_sound [] lsk_nil
    4 9317 468480 13 0 (by decide +kernel) rfl (by decide)

private theorem cover60 : LGh 4 102487 5153600 13 0 :=
  lchk_sound [] lsk_nil
    4 102487 5153600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover61 : LGh 4 1127357 56689920 13 0 :=
  lchk_sound [] lsk_nil
    4 1127357 56689920 13 0 (by decide +kernel) rfl (by decide)

private theorem cover62 : LGh 4 12400927 623589440 13 0 :=
  lchk_sound [] lsk_nil
    4 12400927 623589440 13 0 (by decide +kernel) rfl (by decide)

private theorem cover63 : LGh 4 136410197 6859484160 13 0 :=
  lchk_sound [] lsk_nil
    4 136410197 6859484160 13 0 (by decide +kernel) rfl (by decide)

private theorem cover64 : LGh 4 1500512167 75454326080 13 0 :=
  lchk_sound [] lsk_nil
    4 1500512167 75454326080 13 0 (by decide +kernel) rfl (by decide)

private theorem cover65 : LGh 4 16505633837 829997587200 13 0 :=
  lchk_sound [] lsk_nil
    4 16505633837 829997587200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover66 : LGh 4 181561972207 9129973459520 13 0 :=
  lchk_sound [] lsk_nil
    4 181561972207 9129973459520 13 0 (by decide +kernel) rfl (by decide)

private theorem cover67 : LGh 4 1997181694277 100429708055040 13 0 :=
  lchk_sound [] lsk_nil
    4 1997181694277 100429708055040 13 0 (by decide +kernel) rfl (by decide)

private theorem cover68 : LGh 4 21968998637047 1104726788605760 13 0 :=
  lchk_sound [] lsk_nil
    4 21968998637047 1104726788605760 13 0 (by decide +kernel) rfl (by decide)

private theorem cover69 : LGh 4 241658985007517 12151994674663680 13 0 :=
  lchk_sound [] lsk_nil
    4 241658985007517 12151994674663680 13 0 (by decide +kernel) rfl (by decide)

private theorem cover70 : LGh 2 278817 15054336 73 0 :=
  lchk_sound [] lsk_nil
    2 278817 15054336 73 0 (by decide +kernel) rfl (by decide)

private theorem cover71 : LGh 2 286671 15472512 75 0 :=
  lchk_sound [] lsk_nil
    2 286671 15472512 75 0 (by decide +kernel) rfl (by decide)

private theorem cover72 : LGh 2 310233 16727040 81 0 :=
  lchk_sound [] lsk_nil
    2 310233 16727040 81 0 (by decide +kernel) rfl (by decide)

private theorem cover73 : LGh 2 325941 17563392 85 0 :=
  lchk_sound [] lsk_nil
    2 325941 17563392 85 0 (by decide +kernel) rfl (by decide)

private theorem cover74 : LGh 3 3927 209088 19 0 :=
  lchk_sound [(2, 278817, 15054336, 73), (2, 286671, 15472512, 75), (2, 310233, 16727040, 81), (2, 325941, 17563392, 85)] (lsk_cons cover70 (lsk_cons cover71 (lsk_cons cover72 (lsk_cons cover73 lsk_nil))))
    3 3927 209088 19 0 (by decide +kernel) rfl (by decide)

private theorem cover75 : LGh 3 4389 232320 21 0 :=
  lchk_sound [] lsk_nil
    3 4389 232320 21 0 (by decide +kernel) rfl (by decide)

private theorem cover76 : LGh 3 83391 4425696 21 0 :=
  lchk_sound [] lsk_nil
    3 83391 4425696 21 0 (by decide +kernel) rfl (by decide)

private theorem cover77 : LGh 3 5313 278784 25 0 :=
  lchk_sound [] lsk_nil
    3 5313 278784 25 0 (by decide +kernel) rfl (by decide)

private theorem cover78 : LGh 3 122199 6423648 25 0 :=
  lchk_sound [] lsk_nil
    3 122199 6423648 25 0 (by decide +kernel) rfl (by decide)

private theorem cover79 : LGh 3 66759 3566112 19 0 :=
  lchk_sound [] lsk_nil
    3 66759 3566112 19 0 (by decide +kernel) rfl (by decide)

private theorem cover80 : LGh 3 6699 348480 31 0 :=
  lchk_sound [] lsk_nil
    3 6699 348480 31 0 (by decide +kernel) rfl (by decide)

private theorem cover81 : LGh 3 194271 10117536 31 0 :=
  lchk_sound [] lsk_nil
    3 194271 10117536 31 0 (by decide +kernel) rfl (by decide)

private theorem cover82 : LGh 4 231 11616 13 0 :=
  lchk_sound [(3, 3927, 209088, 19), (3, 4389, 232320, 21), (3, 83391, 4425696, 21), (3, 5313, 278784, 25), (3, 122199, 6423648, 25), (3, 66759, 3566112, 19), (3, 6699, 348480, 31), (3, 194271, 10117536, 31)] (lsk_cons cover74 (lsk_cons cover75 (lsk_cons cover76 (lsk_cons cover77 (lsk_cons cover78 (lsk_cons cover79 (lsk_cons cover80 (lsk_cons cover81 lsk_nil))))))))
    4 231 11616 13 0 (by decide +kernel) rfl (by decide)

private theorem cover83 : LGh 3 48279 2574880 21 0 :=
  lchk_sound [] lsk_nil
    3 48279 2574880 21 0 (by decide +kernel) rfl (by decide)

private theorem cover84 : LGh 3 58443 3089856 25 0 :=
  lchk_sound [] lsk_nil
    3 58443 3089856 25 0 (by decide +kernel) rfl (by decide)

private theorem cover85 : LGh 3 73689 3862320 31 0 :=
  lchk_sound [] lsk_nil
    3 73689 3862320 31 0 (by decide +kernel) rfl (by decide)

private theorem cover86 : LGh 3 43197 2317392 19 0 :=
  lchk_sound [] lsk_nil
    3 43197 2317392 19 0 (by decide +kernel) rfl (by decide)

private theorem cover87 : LGh 4 2541 128744 13 0 :=
  lchk_sound [(3, 48279, 2574880, 21), (3, 58443, 3089856, 25), (3, 73689, 3862320, 31), (3, 43197, 2317392, 19)] (lsk_cons cover83 (lsk_cons cover84 (lsk_cons cover85 (lsk_cons cover86 lsk_nil))))
    4 2541 128744 13 0 (by decide +kernel) rfl (by decide)

private theorem cover88 : LGh 4 27951 1417152 13 0 :=
  lchk_sound [] lsk_nil
    4 27951 1417152 13 0 (by decide +kernel) rfl (by decide)

private theorem cover89 : LGh 4 307461 15589640 13 0 :=
  lchk_sound [] lsk_nil
    4 307461 15589640 13 0 (by decide +kernel) rfl (by decide)

private theorem cover90 : LGh 4 3382071 171487008 13 0 :=
  lchk_sound [] lsk_nil
    4 3382071 171487008 13 0 (by decide +kernel) rfl (by decide)

private theorem cover91 : LGh 4 37202781 1886358056 13 0 :=
  lchk_sound [] lsk_nil
    4 37202781 1886358056 13 0 (by decide +kernel) rfl (by decide)

private theorem cover92 : LGh 4 409230591 20749939584 13 0 :=
  lchk_sound [] lsk_nil
    4 409230591 20749939584 13 0 (by decide +kernel) rfl (by decide)

private theorem cover93 : LGh 4 4501536501 228249336392 13 0 :=
  lchk_sound [] lsk_nil
    4 4501536501 228249336392 13 0 (by decide +kernel) rfl (by decide)

private theorem cover94 : LGh 4 49516901511 2510742701280 13 0 :=
  lchk_sound [] lsk_nil
    4 49516901511 2510742701280 13 0 (by decide +kernel) rfl (by decide)

private theorem cover95 : LGh 4 544685916621 27618169715048 13 0 :=
  lchk_sound [] lsk_nil
    4 544685916621 27618169715048 13 0 (by decide +kernel) rfl (by decide)

private theorem cover96 : LGh 4 5991545082831 303799866866496 13 0 :=
  lchk_sound [] lsk_nil
    4 5991545082831 303799866866496 13 0 (by decide +kernel) rfl (by decide)

private theorem cover97 : LGh 4 65906995911141 3341798535532424 13 0 :=
  lchk_sound [] lsk_nil
    4 65906995911141 3341798535532424 13 0 (by decide +kernel) rfl (by decide)

private theorem cover98 : LGh 4 724976955022551 36759783890857632 13 0 :=
  lchk_sound [] lsk_nil
    4 724976955022551 36759783890857632 13 0 (by decide +kernel) rfl (by decide)

private theorem cover99 : LGh 3 37191 1986336 25 0 :=
  lchk_sound [] lsk_nil
    3 37191 1986336 25 0 (by decide +kernel) rfl (by decide)

private theorem cover100 : LGh 3 46893 2482920 31 0 :=
  lchk_sound [] lsk_nil
    3 46893 2482920 31 0 (by decide +kernel) rfl (by decide)

private theorem cover101 : LGh 3 50127 2648448 33 0 :=
  lchk_sound [] lsk_nil
    3 50127 2648448 33 0 (by decide +kernel) rfl (by decide)

private theorem cover102 : LGh 3 59829 3145032 39 0 :=
  lchk_sound [] lsk_nil
    3 59829 3145032 39 0 (by decide +kernel) rfl (by decide)

private theorem cover103 : LGh 3 30723 1655280 21 0 :=
  lchk_sound [] lsk_nil
    3 30723 1655280 21 0 (by decide +kernel) rfl (by decide)

private theorem cover104 : LGh 4 1617 82764 13 0 :=
  lchk_sound [(3, 37191, 1986336, 25), (3, 46893, 2482920, 31), (3, 50127, 2648448, 33), (3, 59829, 3145032, 39), (3, 30723, 1655280, 21)] (lsk_cons cover99 (lsk_cons cover100 (lsk_cons cover101 (lsk_cons cover102 (lsk_cons cover103 lsk_nil)))))
    4 1617 82764 13 0 (by decide +kernel) rfl (by decide)

private theorem cover105 : LGh 4 17787 917301 13 0 :=
  lchk_sound [] lsk_nil
    4 17787 917301 13 0 (by decide +kernel) rfl (by decide)

private theorem cover106 : LGh 4 195657 10097208 13 0 :=
  lchk_sound [] lsk_nil
    4 195657 10097208 13 0 (by decide +kernel) rfl (by decide)

private theorem cover107 : LGh 4 2152227 111076185 13 0 :=
  lchk_sound [] lsk_nil
    4 2152227 111076185 13 0 (by decide +kernel) rfl (by decide)

private theorem cover108 : LGh 4 23674497 1221844932 13 0 :=
  lchk_sound [] lsk_nil
    4 23674497 1221844932 13 0 (by decide +kernel) rfl (by decide)

private theorem cover109 : LGh 4 260419467 13440301149 13 0 :=
  lchk_sound [] lsk_nil
    4 260419467 13440301149 13 0 (by decide +kernel) rfl (by decide)

private theorem cover110 : LGh 4 2864614137 147843319536 13 0 :=
  lchk_sound [] lsk_nil
    4 2864614137 147843319536 13 0 (by decide +kernel) rfl (by decide)

private theorem cover111 : LGh 4 31510755507 1626276521793 13 0 :=
  lchk_sound [] lsk_nil
    4 31510755507 1626276521793 13 0 (by decide +kernel) rfl (by decide)

private theorem cover112 : LGh 4 346618310577 17889041746620 13 0 :=
  lchk_sound [] lsk_nil
    4 346618310577 17889041746620 13 0 (by decide +kernel) rfl (by decide)

private theorem cover113 : LGh 4 3812801416347 196779459219717 13 0 :=
  lchk_sound [] lsk_nil
    4 3812801416347 196779459219717 13 0 (by decide +kernel) rfl (by decide)

private theorem cover114 : LGh 4 41940815579817 2164574051423784 13 0 :=
  lchk_sound [] lsk_nil
    4 41940815579817 2164574051423784 13 0 (by decide +kernel) rfl (by decide)

private theorem cover115 : LGh 4 461348971377987 23810314565668521 13 0 :=
  lchk_sound [] lsk_nil
    4 461348971377987 23810314565668521 13 0 (by decide +kernel) rfl (by decide)

private theorem cover116 : LGh 4 11319 580800 13 0 :=
  lchk_sound [] lsk_nil
    4 11319 580800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover117 : LGh 4 124509 6437200 13 0 :=
  lchk_sound [] lsk_nil
    4 124509 6437200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover118 : LGh 4 1369599 70857600 13 0 :=
  lchk_sound [] lsk_nil
    4 1369599 70857600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover119 : LGh 4 15065589 779482000 13 0 :=
  lchk_sound [] lsk_nil
    4 15065589 779482000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover120 : LGh 4 165721479 8574350400 13 0 :=
  lchk_sound [] lsk_nil
    4 165721479 8574350400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover121 : LGh 4 1822936269 94317902800 13 0 :=
  lchk_sound [] lsk_nil
    4 1822936269 94317902800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover122 : LGh 4 20052298959 1037496979200 13 0 :=
  lchk_sound [] lsk_nil
    4 20052298959 1037496979200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover123 : LGh 4 220575288549 11412466819600 13 0 :=
  lchk_sound [] lsk_nil
    4 220575288549 11412466819600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover124 : LGh 4 2426328174039 125537135064000 13 0 :=
  lchk_sound [] lsk_nil
    4 2426328174039 125537135064000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover125 : LGh 4 26689609914429 1380908485752400 13 0 :=
  lchk_sound [] lsk_nil
    4 26689609914429 1380908485752400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover126 : LGh 4 293585709058719 15189993343324800 13 0 :=
  lchk_sound [] lsk_nil
    4 293585709058719 15189993343324800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover127 : LGh 4 79233 4067052 13 0 :=
  lchk_sound [] lsk_nil
    4 79233 4067052 13 0 (by decide +kernel) rfl (by decide)

private theorem cover128 : LGh 4 871563 45076493 13 0 :=
  lchk_sound [] lsk_nil
    4 871563 45076493 13 0 (by decide +kernel) rfl (by decide)

private theorem cover129 : LGh 4 9587193 496180344 13 0 :=
  lchk_sound [] lsk_nil
    4 9587193 496180344 13 0 (by decide +kernel) rfl (by decide)

private theorem cover130 : LGh 4 105459123 5458322705 13 0 :=
  lchk_sound [] lsk_nil
    4 105459123 5458322705 13 0 (by decide +kernel) rfl (by decide)

private theorem cover131 : LGh 4 1160050353 60041888676 13 0 :=
  lchk_sound [] lsk_nil
    4 1160050353 60041888676 13 0 (by decide +kernel) rfl (by decide)

private theorem cover132 : LGh 4 12760553883 660461114357 13 0 :=
  lchk_sound [] lsk_nil
    4 12760553883 660461114357 13 0 (by decide +kernel) rfl (by decide)

private theorem cover133 : LGh 4 140366092713 7265072596848 13 0 :=
  lchk_sound [] lsk_nil
    4 140366092713 7265072596848 13 0 (by decide +kernel) rfl (by decide)

private theorem cover134 : LGh 4 1544027019843 79915798904249 13 0 :=
  lchk_sound [] lsk_nil
    4 1544027019843 79915798904249 13 0 (by decide +kernel) rfl (by decide)

private theorem cover135 : LGh 4 16984297218273 879073788285660 13 0 :=
  lchk_sound [] lsk_nil
    4 16984297218273 879073788285660 13 0 (by decide +kernel) rfl (by decide)

private theorem cover136 : LGh 4 186827269401003 9669811671481181 13 0 :=
  lchk_sound [] lsk_nil
    4 186827269401003 9669811671481181 13 0 (by decide +kernel) rfl (by decide)

private theorem cover137 : LGh 4 554631 28470816 13 0 :=
  lchk_sound [] lsk_nil
    4 554631 28470816 13 0 (by decide +kernel) rfl (by decide)

private theorem cover138 : LGh 4 6100941 315551544 13 0 :=
  lchk_sound [] lsk_nil
    4 6100941 315551544 13 0 (by decide +kernel) rfl (by decide)

private theorem cover139 : LGh 4 67110351 3473439552 13 0 :=
  lchk_sound [] lsk_nil
    4 67110351 3473439552 13 0 (by decide +kernel) rfl (by decide)

private theorem cover140 : LGh 4 738213861 38210207640 13 0 :=
  lchk_sound [] lsk_nil
    4 738213861 38210207640 13 0 (by decide +kernel) rfl (by decide)

private theorem cover141 : LGh 4 8120352471 420314656608 13 0 :=
  lchk_sound [] lsk_nil
    4 8120352471 420314656608 13 0 (by decide +kernel) rfl (by decide)

private theorem cover142 : LGh 4 89323877181 4623463595256 13 0 :=
  lchk_sound [] lsk_nil
    4 89323877181 4623463595256 13 0 (by decide +kernel) rfl (by decide)

private theorem cover143 : LGh 4 982562648991 50858101920384 13 0 :=
  lchk_sound [] lsk_nil
    4 982562648991 50858101920384 13 0 (by decide +kernel) rfl (by decide)

private theorem cover144 : LGh 4 10808189138901 559439123496792 13 0 :=
  lchk_sound [] lsk_nil
    4 10808189138901 559439123496792 13 0 (by decide +kernel) rfl (by decide)

private theorem cover145 : LGh 4 118890080527911 6153830360837280 13 0 :=
  lchk_sound [] lsk_nil
    4 118890080527911 6153830360837280 13 0 (by decide +kernel) rfl (by decide)

private theorem cover146 : LGh 4 3882417 199297164 13 0 :=
  lchk_sound [] lsk_nil
    4 3882417 199297164 13 0 (by decide +kernel) rfl (by decide)

private theorem cover147 : LGh 4 42706587 2208876901 13 0 :=
  lchk_sound [] lsk_nil
    4 42706587 2208876901 13 0 (by decide +kernel) rfl (by decide)

private theorem cover148 : LGh 4 469772457 24314254008 13 0 :=
  lchk_sound [] lsk_nil
    4 469772457 24314254008 13 0 (by decide +kernel) rfl (by decide)

private theorem cover149 : LGh 4 5167497027 267473402185 13 0 :=
  lchk_sound [] lsk_nil
    4 5167497027 267473402185 13 0 (by decide +kernel) rfl (by decide)

private theorem cover150 : LGh 4 56842467297 2942224032132 13 0 :=
  lchk_sound [] lsk_nil
    4 56842467297 2942224032132 13 0 (by decide +kernel) rfl (by decide)

private theorem cover151 : LGh 4 625267140267 32364480961549 13 0 :=
  lchk_sound [] lsk_nil
    4 625267140267 32364480961549 13 0 (by decide +kernel) rfl (by decide)

private theorem cover152 : LGh 4 6877938542937 356009307185136 13 0 :=
  lchk_sound [] lsk_nil
    4 6877938542937 356009307185136 13 0 (by decide +kernel) rfl (by decide)

private theorem cover153 : LGh 4 75657323972307 3916102395644593 13 0 :=
  lchk_sound [] lsk_nil
    4 75657323972307 3916102395644593 13 0 (by decide +kernel) rfl (by decide)

private theorem cover154 : LGh 4 832230563695377 43077126368698620 13 0 :=
  lchk_sound [] lsk_nil
    4 832230563695377 43077126368698620 13 0 (by decide +kernel) rfl (by decide)

private theorem cover155 : LGh 4 27176919 1395081600 13 0 :=
  lchk_sound [] lsk_nil
    4 27176919 1395081600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover156 : LGh 4 298946109 15462154400 13 0 :=
  lchk_sound [] lsk_nil
    4 298946109 15462154400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover157 : LGh 4 3288407199 170199955200 13 0 :=
  lchk_sound [] lsk_nil
    4 3288407199 170199955200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover158 : LGh 4 36172479189 1872315764000 13 0 :=
  lchk_sound [] lsk_nil
    4 36172479189 1872315764000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover159 : LGh 4 397897271079 20595589660800 13 0 :=
  lchk_sound [] lsk_nil
    4 397897271079 20595589660800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover160 : LGh 4 4376869981869 226551602525600 13 0 :=
  lchk_sound [] lsk_nil
    4 4376869981869 226551602525600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover161 : LGh 4 48145569800559 2492067744038400 13 0 :=
  lchk_sound [] lsk_nil
    4 48145569800559 2492067744038400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover162 : LGh 4 529601267806149 27412745300679200 13 0 :=
  lchk_sound [] lsk_nil
    4 529601267806149 27412745300679200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover163 : LGh 4 190238433 9765572652 13 0 :=
  lchk_sound [] lsk_nil
    4 190238433 9765572652 13 0 (by decide +kernel) rfl (by decide)

private theorem cover164 : LGh 4 2092622763 108235096893 13 0 :=
  lchk_sound [] lsk_nil
    4 2092622763 108235096893 13 0 (by decide +kernel) rfl (by decide)

private theorem cover165 : LGh 4 23018850393 1191399863544 13 0 :=
  lchk_sound [] lsk_nil
    4 23018850393 1191399863544 13 0 (by decide +kernel) rfl (by decide)

private theorem cover166 : LGh 4 253207354323 13106212296705 13 0 :=
  lchk_sound [] lsk_nil
    4 253207354323 13106212296705 13 0 (by decide +kernel) rfl (by decide)

private theorem cover167 : LGh 4 2785280897553 144169149061476 13 0 :=
  lchk_sound [] lsk_nil
    4 2785280897553 144169149061476 13 0 (by decide +kernel) rfl (by decide)

private theorem cover168 : LGh 4 30638089873083 1585861453473957 13 0 :=
  lchk_sound [] lsk_nil
    4 30638089873083 1585861453473957 13 0 (by decide +kernel) rfl (by decide)

private theorem cover169 : LGh 4 337018988603913 17444476802011248 13 0 :=
  lchk_sound [] lsk_nil
    4 337018988603913 17444476802011248 13 0 (by decide +kernel) rfl (by decide)

private theorem cover170 : LGh 4 1331669031 68359010016 13 0 :=
  lchk_sound [] lsk_nil
    4 1331669031 68359010016 13 0 (by decide +kernel) rfl (by decide)

private theorem cover171 : LGh 4 14648359341 757645694344 13 0 :=
  lchk_sound [] lsk_nil
    4 14648359341 757645694344 13 0 (by decide +kernel) rfl (by decide)

private theorem cover172 : LGh 4 161131952751 8339799221952 13 0 :=
  lchk_sound [] lsk_nil
    4 161131952751 8339799221952 13 0 (by decide +kernel) rfl (by decide)

private theorem cover173 : LGh 4 1772451480261 91743488025640 13 0 :=
  lchk_sound [] lsk_nil
    4 1772451480261 91743488025640 13 0 (by decide +kernel) rfl (by decide)

private theorem cover174 : LGh 4 19496966282871 1009184064866208 13 0 :=
  lchk_sound [] lsk_nil
    4 19496966282871 1009184064866208 13 0 (by decide +kernel) rfl (by decide)

private theorem cover175 : LGh 4 214466629111581 11101030410112456 13 0 :=
  lchk_sound [] lsk_nil
    4 214466629111581 11101030410112456 13 0 (by decide +kernel) rfl (by decide)

private theorem cover176 : LGh 4 9321683217 478513071564 13 0 :=
  lchk_sound [] lsk_nil
    4 9321683217 478513071564 13 0 (by decide +kernel) rfl (by decide)

private theorem cover177 : LGh 4 102538515387 5303519876501 13 0 :=
  lchk_sound [] lsk_nil
    4 102538515387 5303519876501 13 0 (by decide +kernel) rfl (by decide)

private theorem cover178 : LGh 4 1127923669257 58378594730808 13 0 :=
  lchk_sound [] lsk_nil
    4 1127923669257 58378594730808 13 0 (by decide +kernel) rfl (by decide)

private theorem cover179 : LGh 4 12407160361827 642204418128185 13 0 :=
  lchk_sound [] lsk_nil
    4 12407160361827 642204418128185 13 0 (by decide +kernel) rfl (by decide)

private theorem cover180 : LGh 4 136478763980097 7064288475499332 13 0 :=
  lchk_sound [] lsk_nil
    4 136478763980097 7064288475499332 13 0 (by decide +kernel) rfl (by decide)

private theorem cover181 : LGh 4 65251782519 3349591502400 13 0 :=
  lchk_sound [] lsk_nil
    4 65251782519 3349591502400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover182 : LGh 4 717769607709 37124639151600 13 0 :=
  lchk_sound [] lsk_nil
    4 717769607709 37124639151600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover183 : LGh 4 7895465684799 408650163292800 13 0 :=
  lchk_sound [] lsk_nil
    4 7895465684799 408650163292800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover184 : LGh 4 86850122532789 4495430928846000 13 0 :=
  lchk_sound [] lsk_nil
    4 86850122532789 4495430928846000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover185 : LGh 4 955351347860679 49450019349931200 13 0 :=
  lchk_sound [] lsk_nil
    4 955351347860679 49450019349931200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover186 : LGh 4 456762477633 23447140518252 13 0 :=
  lchk_sound [] lsk_nil
    4 456762477633 23447140518252 13 0 (by decide +kernel) rfl (by decide)

private theorem cover187 : LGh 4 5024387253963 259872474077293 13 0 :=
  lchk_sound [] lsk_nil
    4 5024387253963 259872474077293 13 0 (by decide +kernel) rfl (by decide)

private theorem cover188 : LGh 4 55268259793593 2860551143226744 13 0 :=
  lchk_sound [] lsk_nil
    4 55268259793593 2860551143226744 13 0 (by decide +kernel) rfl (by decide)

private theorem cover189 : LGh 4 607950857729523 31468016503870705 13 0 :=
  lchk_sound [] lsk_nil
    4 607950857729523 31468016503870705 13 0 (by decide +kernel) rfl (by decide)

private theorem cover190 : LGh 4 3197337343431 164129983629216 13 0 :=
  lchk_sound [] lsk_nil
    4 3197337343431 164129983629216 13 0 (by decide +kernel) rfl (by decide)

private theorem cover191 : LGh 4 35170710777741 1819107318557144 13 0 :=
  lchk_sound [] lsk_nil
    4 35170710777741 1819107318557144 13 0 (by decide +kernel) rfl (by decide)

private theorem cover192 : LGh 4 386877818555151 20023858002764352 13 0 :=
  lchk_sound [] lsk_nil
    4 386877818555151 20023858002764352 13 0 (by decide +kernel) rfl (by decide)

private theorem cover193 : LGh 4 22381361404017 1148909885405964 13 0 :=
  lchk_sound [] lsk_nil
    4 22381361404017 1148909885405964 13 0 (by decide +kernel) rfl (by decide)

private theorem cover194 : LGh 4 246194975444187 12733751229916101 13 0 :=
  lchk_sound [] lsk_nil
    4 246194975444187 12733751229916101 13 0 (by decide +kernel) rfl (by decide)

private theorem cover195 : LGh 4 156669529828119 8042369197843200 13 0 :=
  lchk_sound [] lsk_nil
    4 156669529828119 8042369197843200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover196 : LGh 4 1096686708796833 56296584384903852 13 0 :=
  lchk_sound [] lsk_nil
    4 1096686708796833 56296584384903852 13 0 (by decide +kernel) rfl (by decide)

private theorem cover197 : LGh 2 1048509 56609280 91 0 :=
  lchk_sound [] lsk_nil
    2 1048509 56609280 91 0 (by decide +kernel) rfl (by decide)

private theorem cover198 : LGh 2 1142757 61641216 99 0 :=
  lchk_sound [] lsk_nil
    2 1142757 61641216 99 0 (by decide +kernel) rfl (by decide)

private theorem cover199 : LGh 2 1189881 64157184 103 0 :=
  lchk_sound [] lsk_nil
    2 1189881 64157184 103 0 (by decide +kernel) rfl (by decide)

private theorem cover200 : LGh 2 1213443 65415168 105 0 :=
  lchk_sound [] lsk_nil
    2 1213443 65415168 105 0 (by decide +kernel) rfl (by decide)

private theorem cover201 : LGh 2 1260567 67931136 109 0 :=
  lchk_sound [] lsk_nil
    2 1260567 67931136 109 0 (by decide +kernel) rfl (by decide)

private theorem cover202 : LGh 2 1284129 69189120 111 0 :=
  lchk_sound [] lsk_nil
    2 1284129 69189120 111 0 (by decide +kernel) rfl (by decide)

private theorem cover203 : LGh 2 1331253 71705088 115 0 :=
  lchk_sound [] lsk_nil
    2 1331253 71705088 115 0 (by decide +kernel) rfl (by decide)

private theorem cover204 : LGh 2 1496187 80510976 129 0 :=
  lchk_sound [] lsk_nil
    2 1496187 80510976 129 0 (by decide +kernel) rfl (by decide)

private theorem cover205 : LGh 3 11781 628992 19 0 :=
  lchk_sound [(2, 1048509, 56609280, 91), (2, 1142757, 61641216, 99), (2, 1189881, 64157184, 103), (2, 1213443, 65415168, 105), (2, 1260567, 67931136, 109), (2, 1284129, 69189120, 111), (2, 1331253, 71705088, 115), (2, 1496187, 80510976, 129)] (lsk_cons cover197 (lsk_cons cover198 (lsk_cons cover199 (lsk_cons cover200 (lsk_cons cover201 (lsk_cons cover202 (lsk_cons cover203 (lsk_cons cover204 lsk_nil))))))))
    3 11781 628992 19 0 (by decide +kernel) rfl (by decide)

private theorem cover206 : LGh 2 776853 41932800 61 0 :=
  lchk_sound [] lsk_nil
    2 776853 41932800 61 0 (by decide +kernel) rfl (by decide)

private theorem cover207 : LGh 2 803187 43330560 63 0 :=
  lchk_sound [] lsk_nil
    2 803187 43330560 63 0 (by decide +kernel) rfl (by decide)

private theorem cover208 : LGh 3 13167 698880 21 0 :=
  lchk_sound [(2, 776853, 41932800, 61), (2, 803187, 43330560, 63)] (lsk_cons cover206 (lsk_cons cover207 lsk_nil))
    3 13167 698880 21 0 (by decide +kernel) rfl (by decide)

private theorem cover209 : LGh 3 15939 838656 25 0 :=
  lchk_sound [] lsk_nil
    3 15939 838656 25 0 (by decide +kernel) rfl (by decide)

private theorem cover210 : LGh 3 20097 1048320 31 0 :=
  lchk_sound [] lsk_nil
    3 20097 1048320 31 0 (by decide +kernel) rfl (by decide)

private theorem cover211 : LGh 4 693 34944 13 0 :=
  lchk_sound [(3, 11781, 628992, 19), (3, 13167, 698880, 21), (3, 15939, 838656, 25), (3, 20097, 1048320, 31)] (lsk_cons cover205 (lsk_cons cover208 (lsk_cons cover209 (lsk_cons cover210 lsk_nil))))
    4 693 34944 13 0 (by decide +kernel) rfl (by decide)

private theorem cover212 : LGh 3 221067 11618880 31 0 :=
  lchk_sound [] lsk_nil
    3 221067 11618880 31 0 (by decide +kernel) rfl (by decide)

private theorem cover213 : LGh 3 236313 12393472 33 0 :=
  lchk_sound [] lsk_nil
    3 236313 12393472 33 0 (by decide +kernel) rfl (by decide)

private theorem cover214 : LGh 3 175329 9295104 25 0 :=
  lchk_sound [] lsk_nil
    3 175329 9295104 25 0 (by decide +kernel) rfl (by decide)

private theorem cover215 : LGh 3 2203047 118899872 19 0 :=
  lchk_sound [] lsk_nil
    3 2203047 118899872 19 0 (by decide +kernel) rfl (by decide)

private theorem cover216 : LGh 4 7623 387296 13 0 :=
  lchk_sound [(3, 221067, 11618880, 31), (3, 236313, 12393472, 33), (3, 175329, 9295104, 25), (3, 2203047, 118899872, 19)] (lsk_cons cover212 (lsk_cons cover213 (lsk_cons cover214 (lsk_cons cover215 lsk_nil))))
    4 7623 387296 13 0 (by decide +kernel) rfl (by decide)

private theorem cover217 : LGh 4 83853 4263168 13 0 :=
  lchk_sound [] lsk_nil
    4 83853 4263168 13 0 (by decide +kernel) rfl (by decide)

private theorem cover218 : LGh 4 922383 46897760 13 0 :=
  lchk_sound [] lsk_nil
    4 922383 46897760 13 0 (by decide +kernel) rfl (by decide)

private theorem cover219 : LGh 4 10146213 515878272 13 0 :=
  lchk_sound [] lsk_nil
    4 10146213 515878272 13 0 (by decide +kernel) rfl (by decide)

private theorem cover220 : LGh 4 111608343 5674663904 13 0 :=
  lchk_sound [] lsk_nil
    4 111608343 5674663904 13 0 (by decide +kernel) rfl (by decide)

private theorem cover221 : LGh 4 1227691773 62421305856 13 0 :=
  lchk_sound [] lsk_nil
    4 1227691773 62421305856 13 0 (by decide +kernel) rfl (by decide)

private theorem cover222 : LGh 4 13504609503 686634367328 13 0 :=
  lchk_sound [] lsk_nil
    4 13504609503 686634367328 13 0 (by decide +kernel) rfl (by decide)

private theorem cover223 : LGh 4 148550704533 7552978043520 13 0 :=
  lchk_sound [] lsk_nil
    4 148550704533 7552978043520 13 0 (by decide +kernel) rfl (by decide)

private theorem cover224 : LGh 4 1634057749863 83082758481632 13 0 :=
  lchk_sound [] lsk_nil
    4 1634057749863 83082758481632 13 0 (by decide +kernel) rfl (by decide)

private theorem cover225 : LGh 4 17974635248493 913910343300864 13 0 :=
  lchk_sound [] lsk_nil
    4 17974635248493 913910343300864 13 0 (by decide +kernel) rfl (by decide)

private theorem cover226 : LGh 4 197720987733423 10053013776312416 13 0 :=
  lchk_sound [] lsk_nil
    4 197720987733423 10053013776312416 13 0 (by decide +kernel) rfl (by decide)

private theorem cover227 : LGh 3 179487 9461088 39 0 :=
  lchk_sound [] lsk_nil
    3 179487 9461088 39 0 (by decide +kernel) rfl (by decide)

private theorem cover228 : LGh 3 150381 7967232 33 0 :=
  lchk_sound [] lsk_nil
    3 150381 7967232 33 0 (by decide +kernel) rfl (by decide)

private theorem cover229 : LGh 3 140679 7469280 31 0 :=
  lchk_sound [] lsk_nil
    3 140679 7469280 31 0 (by decide +kernel) rfl (by decide)

private theorem cover230 : LGh 3 198891 10456992 43 0 :=
  lchk_sound [] lsk_nil
    3 198891 10456992 43 0 (by decide +kernel) rfl (by decide)

private theorem cover231 : LGh 4 4851 248976 13 0 :=
  lchk_sound [(3, 179487, 9461088, 39), (3, 150381, 7967232, 33), (3, 140679, 7469280, 31), (3, 198891, 10456992, 43)] (lsk_cons cover227 (lsk_cons cover228 (lsk_cons cover229 (lsk_cons cover230 lsk_nil))))
    4 4851 248976 13 0 (by decide +kernel) rfl (by decide)

private theorem cover232 : LGh 4 53361 2759484 13 0 :=
  lchk_sound [] lsk_nil
    4 53361 2759484 13 0 (by decide +kernel) rfl (by decide)

private theorem cover233 : LGh 4 586971 30375072 13 0 :=
  lchk_sound [] lsk_nil
    4 586971 30375072 13 0 (by decide +kernel) rfl (by decide)

private theorem cover234 : LGh 4 6456681 334146540 13 0 :=
  lchk_sound [] lsk_nil
    4 6456681 334146540 13 0 (by decide +kernel) rfl (by decide)

private theorem cover235 : LGh 4 71023491 3675632688 13 0 :=
  lchk_sound [] lsk_nil
    4 71023491 3675632688 13 0 (by decide +kernel) rfl (by decide)

private theorem cover236 : LGh 4 781258401 40431980316 13 0 :=
  lchk_sound [] lsk_nil
    4 781258401 40431980316 13 0 (by decide +kernel) rfl (by decide)

private theorem cover237 : LGh 4 8593842411 444751804224 13 0 :=
  lchk_sound [] lsk_nil
    4 8593842411 444751804224 13 0 (by decide +kernel) rfl (by decide)

private theorem cover238 : LGh 4 94532266521 4892269867212 13 0 :=
  lchk_sound [] lsk_nil
    4 94532266521 4892269867212 13 0 (by decide +kernel) rfl (by decide)

private theorem cover239 : LGh 4 1039854931731 53814968560080 13 0 :=
  lchk_sound [] lsk_nil
    4 1039854931731 53814968560080 13 0 (by decide +kernel) rfl (by decide)

private theorem cover240 : LGh 4 11438404249041 591964654181628 13 0 :=
  lchk_sound [] lsk_nil
    4 11438404249041 591964654181628 13 0 (by decide +kernel) rfl (by decide)

private theorem cover241 : LGh 4 125822446739451 6511611196018656 13 0 :=
  lchk_sound [] lsk_nil
    4 125822446739451 6511611196018656 13 0 (by decide +kernel) rfl (by decide)

private theorem cover242 : LGh 4 33957 1747200 13 0 :=
  lchk_sound [] lsk_nil
    4 33957 1747200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover243 : LGh 4 373527 19364800 13 0 :=
  lchk_sound [] lsk_nil
    4 373527 19364800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover244 : LGh 4 4108797 213158400 13 0 :=
  lchk_sound [] lsk_nil
    4 4108797 213158400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover245 : LGh 4 45196767 2344888000 13 0 :=
  lchk_sound [] lsk_nil
    4 45196767 2344888000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover246 : LGh 4 497164437 25793913600 13 0 :=
  lchk_sound [] lsk_nil
    4 497164437 25793913600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover247 : LGh 4 5468808807 283733195200 13 0 :=
  lchk_sound [] lsk_nil
    4 5468808807 283733195200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover248 : LGh 4 60156896877 3121065292800 13 0 :=
  lchk_sound [] lsk_nil
    4 60156896877 3121065292800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover249 : LGh 4 661725865647 34331718366400 13 0 :=
  lchk_sound [] lsk_nil
    4 661725865647 34331718366400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover250 : LGh 4 7278984522117 377648902176000 13 0 :=
  lchk_sound [] lsk_nil
    4 7278984522117 377648902176000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover251 : LGh 4 80068829743287 4154137924081600 13 0 :=
  lchk_sound [] lsk_nil
    4 80068829743287 4154137924081600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover252 : LGh 4 880757127176157 45695517165043200 13 0 :=
  lchk_sound [] lsk_nil
    4 880757127176157 45695517165043200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover253 : LGh 4 237699 12234768 13 0 :=
  lchk_sound [] lsk_nil
    4 237699 12234768 13 0 (by decide +kernel) rfl (by decide)

private theorem cover254 : LGh 4 2614689 135602012 13 0 :=
  lchk_sound [] lsk_nil
    4 2614689 135602012 13 0 (by decide +kernel) rfl (by decide)

private theorem cover255 : LGh 4 28761579 1492641696 13 0 :=
  lchk_sound [] lsk_nil
    4 28761579 1492641696 13 0 (by decide +kernel) rfl (by decide)

private theorem cover256 : LGh 4 316377369 16420078220 13 0 :=
  lchk_sound [] lsk_nil
    4 316377369 16420078220 13 0 (by decide +kernel) rfl (by decide)

private theorem cover257 : LGh 4 3480151059 180621879984 13 0 :=
  lchk_sound [] lsk_nil
    4 3480151059 180621879984 13 0 (by decide +kernel) rfl (by decide)

private theorem cover258 : LGh 4 38281661649 1986841699388 13 0 :=
  lchk_sound [] lsk_nil
    4 38281661649 1986841699388 13 0 (by decide +kernel) rfl (by decide)

private theorem cover259 : LGh 4 421098278139 21855259712832 13 0 :=
  lchk_sound [] lsk_nil
    4 421098278139 21855259712832 13 0 (by decide +kernel) rfl (by decide)

private theorem cover260 : LGh 4 4632081059529 240407857860716 13 0 :=
  lchk_sound [] lsk_nil
    4 4632081059529 240407857860716 13 0 (by decide +kernel) rfl (by decide)

private theorem cover261 : LGh 4 50952891654819 2644486437487440 13 0 :=
  lchk_sound [] lsk_nil
    4 50952891654819 2644486437487440 13 0 (by decide +kernel) rfl (by decide)

private theorem cover262 : LGh 4 560481808203009 29089350813381404 13 0 :=
  lchk_sound [] lsk_nil
    4 560481808203009 29089350813381404 13 0 (by decide +kernel) rfl (by decide)

private theorem cover263 : LGh 4 1663893 85647744 13 0 :=
  lchk_sound [] lsk_nil
    4 1663893 85647744 13 0 (by decide +kernel) rfl (by decide)

private theorem cover264 : LGh 4 18302823 949262496 13 0 :=
  lchk_sound [] lsk_nil
    4 18302823 949262496 13 0 (by decide +kernel) rfl (by decide)

private theorem cover265 : LGh 4 201331053 10449024768 13 0 :=
  lchk_sound [] lsk_nil
    4 201331053 10449024768 13 0 (by decide +kernel) rfl (by decide)

private theorem cover266 : LGh 4 2214641583 114946409760 13 0 :=
  lchk_sound [] lsk_nil
    4 2214641583 114946409760 13 0 (by decide +kernel) rfl (by decide)

private theorem cover267 : LGh 4 24361057413 1264417644672 13 0 :=
  lchk_sound [] lsk_nil
    4 24361057413 1264417644672 13 0 (by decide +kernel) rfl (by decide)

private theorem cover268 : LGh 4 267971631543 13908601228704 13 0 :=
  lchk_sound [] lsk_nil
    4 267971631543 13908601228704 13 0 (by decide +kernel) rfl (by decide)

private theorem cover269 : LGh 4 2947687946973 152994620653056 13 0 :=
  lchk_sound [] lsk_nil
    4 2947687946973 152994620653056 13 0 (by decide +kernel) rfl (by decide)

private theorem cover270 : LGh 4 32424567416703 1682940834320928 13 0 :=
  lchk_sound [] lsk_nil
    4 32424567416703 1682940834320928 13 0 (by decide +kernel) rfl (by decide)

private theorem cover271 : LGh 4 356670241583733 18512349184667520 13 0 :=
  lchk_sound [] lsk_nil
    4 356670241583733 18512349184667520 13 0 (by decide +kernel) rfl (by decide)

private theorem cover272 : LGh 4 11647251 599538576 13 0 :=
  lchk_sound [] lsk_nil
    4 11647251 599538576 13 0 (by decide +kernel) rfl (by decide)

private theorem cover273 : LGh 4 128119761 6644885884 13 0 :=
  lchk_sound [] lsk_nil
    4 128119761 6644885884 13 0 (by decide +kernel) rfl (by decide)

private theorem cover274 : LGh 4 1409317371 73143706272 13 0 :=
  lchk_sound [] lsk_nil
    4 1409317371 73143706272 13 0 (by decide +kernel) rfl (by decide)

private theorem cover275 : LGh 4 15502491081 804630730540 13 0 :=
  lchk_sound [] lsk_nil
    4 15502491081 804630730540 13 0 (by decide +kernel) rfl (by decide)

private theorem cover276 : LGh 4 170527401891 8850987997488 13 0 :=
  lchk_sound [] lsk_nil
    4 170527401891 8850987997488 13 0 (by decide +kernel) rfl (by decide)

private theorem cover277 : LGh 4 1875801420801 97360917933916 13 0 :=
  lchk_sound [] lsk_nil
    4 1875801420801 97360917933916 13 0 (by decide +kernel) rfl (by decide)

private theorem cover278 : LGh 4 20633815628811 1070970147234624 13 0 :=
  lchk_sound [] lsk_nil
    4 20633815628811 1070970147234624 13 0 (by decide +kernel) rfl (by decide)

private theorem cover279 : LGh 4 226971971916921 11780671669542412 13 0 :=
  lchk_sound [] lsk_nil
    4 226971971916921 11780671669542412 13 0 (by decide +kernel) rfl (by decide)

private theorem cover280 : LGh 4 81530757 4196774400 13 0 :=
  lchk_sound [] lsk_nil
    4 81530757 4196774400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover281 : LGh 4 896838327 46514249600 13 0 :=
  lchk_sound [] lsk_nil
    4 896838327 46514249600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover282 : LGh 4 9865221597 512006476800 13 0 :=
  lchk_sound [] lsk_nil
    4 9865221597 512006476800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover283 : LGh 4 108517437567 5632420976000 13 0 :=
  lchk_sound [] lsk_nil
    4 108517437567 5632420976000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover284 : LGh 4 1193691813237 61956980467200 13 0 :=
  lchk_sound [] lsk_nil
    4 1193691813237 61956980467200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover285 : LGh 4 13130609945607 681527134870400 13 0 :=
  lchk_sound [] lsk_nil
    4 13130609945607 681527134870400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover286 : LGh 4 144436709401677 7496798833305600 13 0 :=
  lchk_sound [] lsk_nil
    4 144436709401677 7496798833305600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover287 : LGh 4 570715299 29377425168 13 0 :=
  lchk_sound [] lsk_nil
    4 570715299 29377425168 13 0 (by decide +kernel) rfl (by decide)

private theorem cover288 : LGh 4 6277868289 325599795612 13 0 :=
  lchk_sound [] lsk_nil
    4 6277868289 325599795612 13 0 (by decide +kernel) rfl (by decide)

private theorem cover289 : LGh 4 69056551179 3584045870496 13 0 :=
  lchk_sound [] lsk_nil
    4 69056551179 3584045870496 13 0 (by decide +kernel) rfl (by decide)

private theorem cover290 : LGh 4 759622062969 39426952694220 13 0 :=
  lchk_sound [] lsk_nil
    4 759622062969 39426952694220 13 0 (by decide +kernel) rfl (by decide)

private theorem cover291 : LGh 4 8355842692659 433698927755184 13 0 :=
  lchk_sound [] lsk_nil
    4 8355842692659 433698927755184 13 0 (by decide +kernel) rfl (by decide)

private theorem cover292 : LGh 4 91914269619249 4770690653425788 13 0 :=
  lchk_sound [] lsk_nil
    4 91914269619249 4770690653425788 13 0 (by decide +kernel) rfl (by decide)

private theorem cover293 : LGh 4 1011056965811739 52477599635802432 13 0 :=
  lchk_sound [] lsk_nil
    4 1011056965811739 52477599635802432 13 0 (by decide +kernel) rfl (by decide)

private theorem cover294 : LGh 4 3995007093 205641980544 13 0 :=
  lchk_sound [] lsk_nil
    4 3995007093 205641980544 13 0 (by decide +kernel) rfl (by decide)

private theorem cover295 : LGh 4 43945078023 2279198617696 13 0 :=
  lchk_sound [] lsk_nil
    4 43945078023 2279198617696 13 0 (by decide +kernel) rfl (by decide)

private theorem cover296 : LGh 4 483395858253 25088321626368 13 0 :=
  lchk_sound [] lsk_nil
    4 483395858253 25088321626368 13 0 (by decide +kernel) rfl (by decide)

private theorem cover297 : LGh 4 5317354440783 275988674721760 13 0 :=
  lchk_sound [] lsk_nil
    4 5317354440783 275988674721760 13 0 (by decide +kernel) rfl (by decide)

private theorem cover298 : LGh 4 58490898848613 3035892558771072 13 0 :=
  lchk_sound [] lsk_nil
    4 58490898848613 3035892558771072 13 0 (by decide +kernel) rfl (by decide)

private theorem cover299 : LGh 4 643399887334743 33394835283313504 13 0 :=
  lchk_sound [] lsk_nil
    4 643399887334743 33394835283313504 13 0 (by decide +kernel) rfl (by decide)

private theorem cover300 : LGh 4 27965049651 1439493868176 13 0 :=
  lchk_sound [] lsk_nil
    4 27965049651 1439493868176 13 0 (by decide +kernel) rfl (by decide)

private theorem cover301 : LGh 4 307615546161 15954390372284 13 0 :=
  lchk_sound [] lsk_nil
    4 307615546161 15954390372284 13 0 (by decide +kernel) rfl (by decide)

private theorem cover302 : LGh 4 3383771007771 175618251917472 13 0 :=
  lchk_sound [] lsk_nil
    4 3383771007771 175618251917472 13 0 (by decide +kernel) rfl (by decide)

private theorem cover303 : LGh 4 37221481085481 1931920728914540 13 0 :=
  lchk_sound [] lsk_nil
    4 37221481085481 1931920728914540 13 0 (by decide +kernel) rfl (by decide)

private theorem cover304 : LGh 4 409436291940291 21251247975882288 13 0 :=
  lchk_sound [] lsk_nil
    4 409436291940291 21251247975882288 13 0 (by decide +kernel) rfl (by decide)

private theorem cover305 : LGh 4 195755347557 10076457081600 13 0 :=
  lchk_sound [] lsk_nil
    4 195755347557 10076457081600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover306 : LGh 4 2153308823127 111680732654400 13 0 :=
  lchk_sound [] lsk_nil
    4 2153308823127 111680732654400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover307 : LGh 4 23686397054397 1229327763955200 13 0 :=
  lchk_sound [] lsk_nil
    4 23686397054397 1229327763955200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover308 : LGh 4 260550367598367 13523445108264000 13 0 :=
  lchk_sound [] lsk_nil
    4 260550367598367 13523445108264000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover309 : LGh 4 1370287432899 70535199575568 13 0 :=
  lchk_sound [] lsk_nil
    4 1370287432899 70535199575568 13 0 (by decide +kernel) rfl (by decide)

private theorem cover310 : LGh 4 15073161761889 781765128629212 13 0 :=
  lchk_sound [] lsk_nil
    4 15073161761889 781765128629212 13 0 (by decide +kernel) rfl (by decide)

private theorem cover311 : LGh 4 165804779380779 8605294348219296 13 0 :=
  lchk_sound [] lsk_nil
    4 165804779380779 8605294348219296 13 0 (by decide +kernel) rfl (by decide)

private theorem cover312 : LGh 4 9592012030293 493746397033344 13 0 :=
  lchk_sound [] lsk_nil
    4 9592012030293 493746397033344 13 0 (by decide +kernel) rfl (by decide)

private theorem cover313 : LGh 4 105512132333223 5472355900452896 13 0 :=
  lchk_sound [] lsk_nil
    4 105512132333223 5472355900452896 13 0 (by decide +kernel) rfl (by decide)

private theorem cover314 : LGh 4 1160633455665453 60237060438067968 13 0 :=
  lchk_sound [] lsk_nil
    4 1160633455665453 60237060438067968 13 0 (by decide +kernel) rfl (by decide)

private theorem cover315 : LGh 4 67144084212051 3456224779237776 13 0 :=
  lchk_sound [] lsk_nil
    4 67144084212051 3456224779237776 13 0 (by decide +kernel) rfl (by decide)

private theorem cover316 : LGh 4 738584926332561 38306491303218684 13 0 :=
  lchk_sound [] lsk_nil
    4 738584926332561 38306491303218684 13 0 (by decide +kernel) rfl (by decide)

private theorem cover317 : LGh 4 470008589484357 24193573454668800 13 0 :=
  lchk_sound [] lsk_nil
    4 470008589484357 24193573454668800 13 0 (by decide +kernel) rfl (by decide)

private def Seed (t a b : ℕ) : Prop :=
  let u := 3 ^ t * (7 ^ a * 11 ^ b)
  let s := sigmaPE 3 (3 + t) * sigmaPE 7 a * sigmaPE 11 b
  Good 4 u s 13 NB ∧ LG 4 u s 13

private lemma seed_of_checks {t a b u s : ℕ} (hu : 3 ^ t * (7 ^ a * 11 ^ b) = u)
    (hs : sigmaPE 3 (3 + t) * sigmaPE 7 a * sigmaPE 11 b = s) (hinv : 49 * u ≤ s)
    (hg : Good 4 u s 13 NB) (hl : LGh 4 u s 13 0) : Seed t a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private def size (t a b : ℕ) := 27 * (3 ^ t * (7 ^ a * 11 ^ b)) * 13 ^ 4

private lemma size_mono {t a b k i j : ℕ} (ht : k ≤ t) (ha : i ≤ a) (hb : j ≤ b) :
    size k i j ≤ size t a b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ht) (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb))))

private theorem seed_0_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 0 1 b < NB) : Seed 0 1 b := by
  have hmax : b ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 0 1 14))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 77) (s := 3840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near158 cover51
  · exact seed_of_checks (u := 847) (s := 42560) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover58
  · exact seed_of_checks (u := 9317) (s := 468480) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near289 cover59
  · exact seed_of_checks (u := 102487) (s := 5153600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near564 cover60
  · exact seed_of_checks (u := 1127357) (s := 56689920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover61
  · exact seed_of_checks (u := 12400927) (s := 623589440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near711 cover62
  · exact seed_of_checks (u := 136410197) (s := 6859484160) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near736 cover63
  · exact seed_of_checks (u := 1500512167) (s := 75454326080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover64
  · exact seed_of_checks (u := 16505633837) (s := 829997587200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near741 cover65
  · exact seed_of_checks (u := 181561972207) (s := 9129973459520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near749 cover66
  · exact seed_of_checks (u := 1997181694277) (s := 100429708055040) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover67
  · exact seed_of_checks (u := 21968998637047) (s := 1104726788605760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near750 cover68
  · exact seed_of_checks (u := 241658985007517) (s := 12151994674663680) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near751 cover69

private theorem seed_1_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 1 b < NB) : Seed 1 1 b := by
  have hmax : b ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 1 14))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 231) (s := 11616) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover82
  · exact seed_of_checks (u := 2541) (s := 128744) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover87
  · exact seed_of_checks (u := 27951) (s := 1417152) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover88
  · exact seed_of_checks (u := 307461) (s := 15589640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover89
  · exact seed_of_checks (u := 3382071) (s := 171487008) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover90
  · exact seed_of_checks (u := 37202781) (s := 1886358056) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover91
  · exact seed_of_checks (u := 409230591) (s := 20749939584) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover92
  · exact seed_of_checks (u := 4501536501) (s := 228249336392) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover93
  · exact seed_of_checks (u := 49516901511) (s := 2510742701280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover94
  · exact seed_of_checks (u := 544685916621) (s := 27618169715048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover95
  · exact seed_of_checks (u := 5991545082831) (s := 303799866866496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover96
  · exact seed_of_checks (u := 65906995911141) (s := 3341798535532424) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover97
  · exact seed_of_checks (u := 724976955022551) (s := 36759783890857632) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover98

private theorem seed_1_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 2 b < NB) : Seed 1 2 b := by
  have hmax : b ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 2 13))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1617) (s := 82764) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover104
  · exact seed_of_checks (u := 17787) (s := 917301) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover105
  · exact seed_of_checks (u := 195657) (s := 10097208) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover106
  · exact seed_of_checks (u := 2152227) (s := 111076185) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover107
  · exact seed_of_checks (u := 23674497) (s := 1221844932) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover108
  · exact seed_of_checks (u := 260419467) (s := 13440301149) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover109
  · exact seed_of_checks (u := 2864614137) (s := 147843319536) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover110
  · exact seed_of_checks (u := 31510755507) (s := 1626276521793) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover111
  · exact seed_of_checks (u := 346618310577) (s := 17889041746620) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover112
  · exact seed_of_checks (u := 3812801416347) (s := 196779459219717) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover113
  · exact seed_of_checks (u := 41940815579817) (s := 2164574051423784) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover114
  · exact seed_of_checks (u := 461348971377987) (s := 23810314565668521) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover115

private theorem seed_1_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 3 b < NB) : Seed 1 3 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 3 12))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11319) (s := 580800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover116
  · exact seed_of_checks (u := 124509) (s := 6437200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover117
  · exact seed_of_checks (u := 1369599) (s := 70857600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover118
  · exact seed_of_checks (u := 15065589) (s := 779482000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover119
  · exact seed_of_checks (u := 165721479) (s := 8574350400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover120
  · exact seed_of_checks (u := 1822936269) (s := 94317902800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover121
  · exact seed_of_checks (u := 20052298959) (s := 1037496979200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover122
  · exact seed_of_checks (u := 220575288549) (s := 11412466819600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover123
  · exact seed_of_checks (u := 2426328174039) (s := 125537135064000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover124
  · exact seed_of_checks (u := 26689609914429) (s := 1380908485752400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover125
  · exact seed_of_checks (u := 293585709058719) (s := 15189993343324800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover126

private theorem seed_1_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 4 b < NB) : Seed 1 4 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 4 11))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 79233) (s := 4067052) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover127
  · exact seed_of_checks (u := 871563) (s := 45076493) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover128
  · exact seed_of_checks (u := 9587193) (s := 496180344) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover129
  · exact seed_of_checks (u := 105459123) (s := 5458322705) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover130
  · exact seed_of_checks (u := 1160050353) (s := 60041888676) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover131
  · exact seed_of_checks (u := 12760553883) (s := 660461114357) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover132
  · exact seed_of_checks (u := 140366092713) (s := 7265072596848) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover133
  · exact seed_of_checks (u := 1544027019843) (s := 79915798904249) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover134
  · exact seed_of_checks (u := 16984297218273) (s := 879073788285660) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover135
  · exact seed_of_checks (u := 186827269401003) (s := 9669811671481181) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover136

private theorem seed_1_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 5 b < NB) : Seed 1 5 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 5 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 554631) (s := 28470816) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover137
  · exact seed_of_checks (u := 6100941) (s := 315551544) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover138
  · exact seed_of_checks (u := 67110351) (s := 3473439552) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover139
  · exact seed_of_checks (u := 738213861) (s := 38210207640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover140
  · exact seed_of_checks (u := 8120352471) (s := 420314656608) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover141
  · exact seed_of_checks (u := 89323877181) (s := 4623463595256) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover142
  · exact seed_of_checks (u := 982562648991) (s := 50858101920384) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover143
  · exact seed_of_checks (u := 10808189138901) (s := 559439123496792) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover144
  · exact seed_of_checks (u := 118890080527911) (s := 6153830360837280) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover145

private theorem seed_1_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 6 b < NB) : Seed 1 6 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 6 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3882417) (s := 199297164) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover146
  · exact seed_of_checks (u := 42706587) (s := 2208876901) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover147
  · exact seed_of_checks (u := 469772457) (s := 24314254008) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover148
  · exact seed_of_checks (u := 5167497027) (s := 267473402185) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover149
  · exact seed_of_checks (u := 56842467297) (s := 2942224032132) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover150
  · exact seed_of_checks (u := 625267140267) (s := 32364480961549) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover151
  · exact seed_of_checks (u := 6877938542937) (s := 356009307185136) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover152
  · exact seed_of_checks (u := 75657323972307) (s := 3916102395644593) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover153
  · exact seed_of_checks (u := 832230563695377) (s := 43077126368698620) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover154

private theorem seed_1_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 7 b < NB) : Seed 1 7 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 7 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 27176919) (s := 1395081600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover155
  · exact seed_of_checks (u := 298946109) (s := 15462154400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover156
  · exact seed_of_checks (u := 3288407199) (s := 170199955200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover157
  · exact seed_of_checks (u := 36172479189) (s := 1872315764000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover158
  · exact seed_of_checks (u := 397897271079) (s := 20595589660800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover159
  · exact seed_of_checks (u := 4376869981869) (s := 226551602525600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover160
  · exact seed_of_checks (u := 48145569800559) (s := 2492067744038400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover161
  · exact seed_of_checks (u := 529601267806149) (s := 27412745300679200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover162

private theorem seed_1_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 8 b < NB) : Seed 1 8 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 8 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 190238433) (s := 9765572652) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover163
  · exact seed_of_checks (u := 2092622763) (s := 108235096893) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover164
  · exact seed_of_checks (u := 23018850393) (s := 1191399863544) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover165
  · exact seed_of_checks (u := 253207354323) (s := 13106212296705) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover166
  · exact seed_of_checks (u := 2785280897553) (s := 144169149061476) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover167
  · exact seed_of_checks (u := 30638089873083) (s := 1585861453473957) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover168
  · exact seed_of_checks (u := 337018988603913) (s := 17444476802011248) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover169

private theorem seed_1_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 9 b < NB) : Seed 1 9 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 9 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1331669031) (s := 68359010016) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover170
  · exact seed_of_checks (u := 14648359341) (s := 757645694344) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover171
  · exact seed_of_checks (u := 161131952751) (s := 8339799221952) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover172
  · exact seed_of_checks (u := 1772451480261) (s := 91743488025640) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover173
  · exact seed_of_checks (u := 19496966282871) (s := 1009184064866208) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover174
  · exact seed_of_checks (u := 214466629111581) (s := 11101030410112456) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover175

private theorem seed_1_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 10 b < NB) : Seed 1 10 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 10 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9321683217) (s := 478513071564) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover176
  · exact seed_of_checks (u := 102538515387) (s := 5303519876501) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover177
  · exact seed_of_checks (u := 1127923669257) (s := 58378594730808) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover178
  · exact seed_of_checks (u := 12407160361827) (s := 642204418128185) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover179
  · exact seed_of_checks (u := 136478763980097) (s := 7064288475499332) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover180

private theorem seed_1_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 11 b < NB) : Seed 1 11 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 11 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 65251782519) (s := 3349591502400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover181
  · exact seed_of_checks (u := 717769607709) (s := 37124639151600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover182
  · exact seed_of_checks (u := 7895465684799) (s := 408650163292800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover183
  · exact seed_of_checks (u := 86850122532789) (s := 4495430928846000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover184
  · exact seed_of_checks (u := 955351347860679) (s := 49450019349931200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover185

private theorem seed_1_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 12 b < NB) : Seed 1 12 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 12 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 456762477633) (s := 23447140518252) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover186
  · exact seed_of_checks (u := 5024387253963) (s := 259872474077293) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover187
  · exact seed_of_checks (u := 55268259793593) (s := 2860551143226744) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover188
  · exact seed_of_checks (u := 607950857729523) (s := 31468016503870705) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover189

private theorem seed_1_13 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 13 b < NB) : Seed 1 13 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 13 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3197337343431) (s := 164129983629216) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover190
  · exact seed_of_checks (u := 35170710777741) (s := 1819107318557144) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover191
  · exact seed_of_checks (u := 386877818555151) (s := 20023858002764352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover192

private theorem seed_1_14 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 14 b < NB) : Seed 1 14 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 14 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 22381361404017) (s := 1148909885405964) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover193
  · exact seed_of_checks (u := 246194975444187) (s := 12733751229916101) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover194

private theorem seed_1_15 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 15 b < NB) : Seed 1 15 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 15 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 156669529828119) (s := 8042369197843200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover195

private theorem seed_1_16 {b : ℕ} (hb : 1 ≤ b)
    (h : size 1 16 b < NB) : Seed 1 16 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 16 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1096686708796833) (s := 56296584384903852) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover196

private theorem seed_1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 1 a b < NB) : Seed 1 a b := by
  have hmax : a ≤ 16 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 1 17 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_1_1 hb h
  · exact seed_1_2 hb h
  · exact seed_1_3 hb h
  · exact seed_1_4 hb h
  · exact seed_1_5 hb h
  · exact seed_1_6 hb h
  · exact seed_1_7 hb h
  · exact seed_1_8 hb h
  · exact seed_1_9 hb h
  · exact seed_1_10 hb h
  · exact seed_1_11 hb h
  · exact seed_1_12 hb h
  · exact seed_1_13 hb h
  · exact seed_1_14 hb h
  · exact seed_1_15 hb h
  · exact seed_1_16 hb h

private theorem seed_2_1 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 1 b < NB) : Seed 2 1 b := by
  have hmax : b ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 1 13))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 693) (s := 34944) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover211
  · exact seed_of_checks (u := 7623) (s := 387296) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover216
  · exact seed_of_checks (u := 83853) (s := 4263168) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover217
  · exact seed_of_checks (u := 922383) (s := 46897760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover218
  · exact seed_of_checks (u := 10146213) (s := 515878272) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover219
  · exact seed_of_checks (u := 111608343) (s := 5674663904) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover220
  · exact seed_of_checks (u := 1227691773) (s := 62421305856) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover221
  · exact seed_of_checks (u := 13504609503) (s := 686634367328) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover222
  · exact seed_of_checks (u := 148550704533) (s := 7552978043520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover223
  · exact seed_of_checks (u := 1634057749863) (s := 83082758481632) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover224
  · exact seed_of_checks (u := 17974635248493) (s := 913910343300864) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover225
  · exact seed_of_checks (u := 197720987733423) (s := 10053013776312416) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover226

private theorem seed_2_2 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 2 b < NB) : Seed 2 2 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 2 12))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 4851) (s := 248976) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover231
  · exact seed_of_checks (u := 53361) (s := 2759484) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover232
  · exact seed_of_checks (u := 586971) (s := 30375072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover233
  · exact seed_of_checks (u := 6456681) (s := 334146540) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover234
  · exact seed_of_checks (u := 71023491) (s := 3675632688) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover235
  · exact seed_of_checks (u := 781258401) (s := 40431980316) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover236
  · exact seed_of_checks (u := 8593842411) (s := 444751804224) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover237
  · exact seed_of_checks (u := 94532266521) (s := 4892269867212) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover238
  · exact seed_of_checks (u := 1039854931731) (s := 53814968560080) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover239
  · exact seed_of_checks (u := 11438404249041) (s := 591964654181628) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover240
  · exact seed_of_checks (u := 125822446739451) (s := 6511611196018656) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover241

private theorem seed_2_3 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 3 b < NB) : Seed 2 3 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 3 12))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 33957) (s := 1747200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover242
  · exact seed_of_checks (u := 373527) (s := 19364800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover243
  · exact seed_of_checks (u := 4108797) (s := 213158400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover244
  · exact seed_of_checks (u := 45196767) (s := 2344888000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover245
  · exact seed_of_checks (u := 497164437) (s := 25793913600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover246
  · exact seed_of_checks (u := 5468808807) (s := 283733195200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover247
  · exact seed_of_checks (u := 60156896877) (s := 3121065292800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover248
  · exact seed_of_checks (u := 661725865647) (s := 34331718366400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover249
  · exact seed_of_checks (u := 7278984522117) (s := 377648902176000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover250
  · exact seed_of_checks (u := 80068829743287) (s := 4154137924081600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover251
  · exact seed_of_checks (u := 880757127176157) (s := 45695517165043200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover252

private theorem seed_2_4 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 4 b < NB) : Seed 2 4 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 4 11))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 237699) (s := 12234768) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover253
  · exact seed_of_checks (u := 2614689) (s := 135602012) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover254
  · exact seed_of_checks (u := 28761579) (s := 1492641696) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover255
  · exact seed_of_checks (u := 316377369) (s := 16420078220) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover256
  · exact seed_of_checks (u := 3480151059) (s := 180621879984) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover257
  · exact seed_of_checks (u := 38281661649) (s := 1986841699388) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover258
  · exact seed_of_checks (u := 421098278139) (s := 21855259712832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover259
  · exact seed_of_checks (u := 4632081059529) (s := 240407857860716) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover260
  · exact seed_of_checks (u := 50952891654819) (s := 2644486437487440) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover261
  · exact seed_of_checks (u := 560481808203009) (s := 29089350813381404) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover262

private theorem seed_2_5 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 5 b < NB) : Seed 2 5 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 5 10))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1663893) (s := 85647744) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover263
  · exact seed_of_checks (u := 18302823) (s := 949262496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover264
  · exact seed_of_checks (u := 201331053) (s := 10449024768) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover265
  · exact seed_of_checks (u := 2214641583) (s := 114946409760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover266
  · exact seed_of_checks (u := 24361057413) (s := 1264417644672) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover267
  · exact seed_of_checks (u := 267971631543) (s := 13908601228704) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover268
  · exact seed_of_checks (u := 2947687946973) (s := 152994620653056) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover269
  · exact seed_of_checks (u := 32424567416703) (s := 1682940834320928) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover270
  · exact seed_of_checks (u := 356670241583733) (s := 18512349184667520) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover271

private theorem seed_2_6 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 6 b < NB) : Seed 2 6 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 6 9))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 11647251) (s := 599538576) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover272
  · exact seed_of_checks (u := 128119761) (s := 6644885884) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover273
  · exact seed_of_checks (u := 1409317371) (s := 73143706272) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover274
  · exact seed_of_checks (u := 15502491081) (s := 804630730540) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover275
  · exact seed_of_checks (u := 170527401891) (s := 8850987997488) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover276
  · exact seed_of_checks (u := 1875801420801) (s := 97360917933916) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover277
  · exact seed_of_checks (u := 20633815628811) (s := 1070970147234624) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover278
  · exact seed_of_checks (u := 226971971916921) (s := 11780671669542412) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover279

private theorem seed_2_7 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 7 b < NB) : Seed 2 7 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 7 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 81530757) (s := 4196774400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover280
  · exact seed_of_checks (u := 896838327) (s := 46514249600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover281
  · exact seed_of_checks (u := 9865221597) (s := 512006476800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover282
  · exact seed_of_checks (u := 108517437567) (s := 5632420976000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover283
  · exact seed_of_checks (u := 1193691813237) (s := 61956980467200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover284
  · exact seed_of_checks (u := 13130609945607) (s := 681527134870400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover285
  · exact seed_of_checks (u := 144436709401677) (s := 7496798833305600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover286

private theorem seed_2_8 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 8 b < NB) : Seed 2 8 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 8 8))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 570715299) (s := 29377425168) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover287
  · exact seed_of_checks (u := 6277868289) (s := 325599795612) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover288
  · exact seed_of_checks (u := 69056551179) (s := 3584045870496) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover289
  · exact seed_of_checks (u := 759622062969) (s := 39426952694220) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover290
  · exact seed_of_checks (u := 8355842692659) (s := 433698927755184) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover291
  · exact seed_of_checks (u := 91914269619249) (s := 4770690653425788) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover292
  · exact seed_of_checks (u := 1011056965811739) (s := 52477599635802432) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover293

private theorem seed_2_9 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 9 b < NB) : Seed 2 9 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 9 7))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3995007093) (s := 205641980544) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover294
  · exact seed_of_checks (u := 43945078023) (s := 2279198617696) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover295
  · exact seed_of_checks (u := 483395858253) (s := 25088321626368) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover296
  · exact seed_of_checks (u := 5317354440783) (s := 275988674721760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover297
  · exact seed_of_checks (u := 58490898848613) (s := 3035892558771072) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover298
  · exact seed_of_checks (u := 643399887334743) (s := 33394835283313504) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover299

private theorem seed_2_10 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 10 b < NB) : Seed 2 10 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 10 6))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 27965049651) (s := 1439493868176) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover300
  · exact seed_of_checks (u := 307615546161) (s := 15954390372284) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover301
  · exact seed_of_checks (u := 3383771007771) (s := 175618251917472) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover302
  · exact seed_of_checks (u := 37221481085481) (s := 1931920728914540) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover303
  · exact seed_of_checks (u := 409436291940291) (s := 21251247975882288) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover304

private theorem seed_2_11 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 11 b < NB) : Seed 2 11 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 11 5))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 195755347557) (s := 10076457081600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover305
  · exact seed_of_checks (u := 2153308823127) (s := 111680732654400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover306
  · exact seed_of_checks (u := 23686397054397) (s := 1229327763955200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover307
  · exact seed_of_checks (u := 260550367598367) (s := 13523445108264000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover308

private theorem seed_2_12 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 12 b < NB) : Seed 2 12 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 12 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1370287432899) (s := 70535199575568) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover309
  · exact seed_of_checks (u := 15073161761889) (s := 781765128629212) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover310
  · exact seed_of_checks (u := 165804779380779) (s := 8605294348219296) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover311

private theorem seed_2_13 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 13 b < NB) : Seed 2 13 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 13 4))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9592012030293) (s := 493746397033344) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover312
  · exact seed_of_checks (u := 105512132333223) (s := 5472355900452896) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover313
  · exact seed_of_checks (u := 1160633455665453) (s := 60237060438067968) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover314

private theorem seed_2_14 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 14 b < NB) : Seed 2 14 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 14 3))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 67144084212051) (s := 3456224779237776) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover315
  · exact seed_of_checks (u := 738584926332561) (s := 38306491303218684) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover316

private theorem seed_2_15 {b : ℕ} (hb : 1 ≤ b)
    (h : size 2 15 b < NB) : Seed 2 15 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 15 2))
      (lt_of_le_of_lt (size_mono le_rfl le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 470008589484357) (s := 24193573454668800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover317

private theorem seed_2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size 2 a b < NB) : Seed 2 a b := by
  have hmax : a ≤ 15 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ size 2 16 1))
      (lt_of_le_of_lt (size_mono le_rfl hbig hb) h)
  interval_cases a
  · exact seed_2_1 hb h
  · exact seed_2_2 hb h
  · exact seed_2_3 hb h
  · exact seed_2_4 hb h
  · exact seed_2_5 hb h
  · exact seed_2_6 hb h
  · exact seed_2_7 hb h
  · exact seed_2_8 hb h
  · exact seed_2_9 hb h
  · exact seed_2_10 hb h
  · exact seed_2_11 hb h
  · exact seed_2_12 hb h
  · exact seed_2_13 hb h
  · exact seed_2_14 hb h
  · exact seed_2_15 hb h

private theorem seed_all {t a b : ℕ} (ht : t ≤ 2) (h : t = 0 → a = 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : size t a b < NB) : Seed t a b := by
  interval_cases t
  · obtain rfl := h rfl
    exact seed_0_1 hb hn
  · exact seed_1 ha hb hn
  · exact seed_2 ha hb hn

private lemma nd_zero {q t a b : ℕ} (hq : q.Prime) (h13 : 13 ≤ q) :
    ¬ q ∣ 27 * (3 ^ t * (7 ^ a * 11 ^ b)) := by
  rw [show 27 * (3 ^ t * (7 ^ a * 11 ^ b)) = 3 ^ (3 + t) * 7 ^ a * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1

private lemma sigma3 (t a b : ℕ) :
    ∑ d ∈ (27 * (3 ^ t * (7 ^ a * 11 ^ b))).divisors, d =
      sigmaPE 3 (3 + t) * sigmaPE 7 a * sigmaPE 11 b := by
  have hn : ¬ 11 ∣ 3 ^ (3 + t) * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp hd with h | h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  have h7 : ¬ 7 ∣ 3 ^ (3 + t) := not_dvd_pow (by decide) (by decide) (by decide)
  rw [show 27 * (3 ^ t * (7 ^ a * 11 ^ b)) = 3 ^ (3 + t) * 7 ^ a * 11 ^ b by ring,
    sig_mul_pow (by decide) hn, sig_mul_pow (by decide) h7,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]

private lemma core {t a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ht : t ≤ 2) (hc : t = 0 → a = 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h13 : 13 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 27 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (27 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (27 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 77 ≤ 3 ^ t * (7 ^ a * 11 ^ b) := by
    have hu : 77 ≤ 7 ^ a * 11 ^ b :=
      Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 11) (by decide) hb)
    exact hu.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h2079 : 2079 ∣ 27 * (3 ^ t * (7 ^ a * 11 ^ b)) :=
    (base_dvd ha hb).trans ⟨3 ^ t, by ring⟩
  have hcov : Cov (27 * (3 ^ t * (7 ^ a * 11 ^ b))) := by
    rw [show 27 * (3 ^ t * (7 ^ a * 11 ^ b)) = 7 ^ a * 11 ^ b * 3 ^ (3 + t) by ring]
    exact cov3 ha hb t
  have small : 27 * (3 ^ t * (7 ^ a * 11 ^ b)) * 13 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 27 * (3 ^ t * (7 ^ a * 11 ^ b)) * 13 ^ 4 =
      27 * (3 ^ t * (7 ^ a * 11 ^ b) * 13 * 13 * 13 * 13) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h13.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg, hl⟩ := seed_all ht hc ha hb small
  exact core_gen hu0 (sigma3 t a b) hcov h2079 (fun q hq h => nd_zero hq h) hg hl
    hq1 hq2 hq3 hq4 h13 h12 h23 h34 he1 he2 he3 he4 hn hW hdef


private lemma exclude_13 {e a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (he : 3 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : 2 ≤ a ∨ 6 ≤ e)
    (h13 : 13 ≤ q1) (hp : q1.Prime) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (hdef : ∀ d ∈ (3 ^ e * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
        d.Deficient) : 17 ≤ q1 := by
  by_contra! hlt
  have heq : q1 = 13 := by interval_cases q1 <;> first | rfl | (revert hp; decide)
  subst q1
  have le2 := hp2.two_le.trans (pow_ge_self hp2.one_lt.le he2)
  have hm : 3 ^ e * 7 ^ a * 11 ^ b * 13 ^ e1 ∈
      (3 ^ e * (7 ^ a * 11 ^ b * 13 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 3 ^ e * (7 ^ a * 11 ^ b * 13 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      (3 ^ e * 7 ^ a * 11 ^ b * 13 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by positivity) (le2.trans (Nat.le_mul_of_pos_right _
      (Nat.mul_pos (pow_pos hp3.pos _) (pow_pos hp4.pos _))))
  have hd (i j : ℕ) (hi : i ≤ e) (hj : j ≤ a) :
      ∑ d ∈ (3 ^ i * 7 ^ j * 11 ^ 1 * 13 ^ 1).divisors, d < 2 * (3 ^ i * 7 ^ j * 11 ^ 1 * 13 ^ 1) := by
    have hdiv := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.pow_dvd_pow 3 hi) (Nat.pow_dvd_pow 7 hj)) (Nat.pow_dvd_pow 11 hb)) (Nat.pow_dvd_pow 13 he1)
    have hmem := Nat.mem_properDivisors.mp hm
    exact def_sig (by positivity) (hdef _ (Nat.mem_properDivisors.mpr
      ⟨hdiv.trans hmem.1, lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hdiv) hmem.2⟩))
  rcases h with h | h
  · have hh := hd 3 2 he h
    rw [sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)] at hh
    exact (by decide : ¬ sigmaPE 3 3 * sigmaPE 7 2 * sigmaPE 11 1 * sigmaPE 13 1 <
      2 * (3 ^ 3 * 7 ^ 2 * 11 ^ 1 * 13 ^ 1)) hh
  · have hh := hd 6 1 h ha
    rw [sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)] at hh
    exact (by decide : ¬ sigmaPE 3 6 * sigmaPE 7 1 * sigmaPE 11 1 * sigmaPE 13 1 <
      2 * (3 ^ 6 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1)) hh

end Eleven

private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False


private lemma close_all
    (c3 : Closes [(3,3,true),(7,2,false),(11,1,false)] 17 4 (10^21))
    (chi : Closes [(3,6,false),(7,1,false),(11,1,false)] 15 4 (10^21))
    (c2 : Closes [(3,2,true),(7,1,false),(11,1,false)] 13 4 (10^21)) :
    Closes [(3,2,false),(7,1,false),(11,1,false)] 13 4 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hp
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, he, _⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  intro n hn hW hdef
  change 2 ≤ e at he
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  by_cases h2 : e = 2
  · subst e
    exact c2 [(3,2),(7,a),(11,b)] ys
      ⟨.cons ⟨(by decide : Nat.Prime 3),rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 7),rfl,ha,by simp⟩
        (.cons ⟨(by decide : Nat.Prime 11),rfl,hb,by simp⟩ .nil)), hys, hlen⟩ hp hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h13, b1, hq1, o1, he1, h12, b2, hq2, o2, he2, h23, b3, hq3, o3, he3, h34, b4, hq4, o4, he4, _⟩
  have hn_eq : n = 3 ^ e * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  change 13 ≤ q1 at h13
  have hx (h : 2 ≤ a ∨ 6 ≤ e) : 17 ≤ q1 := by
    have hd := hdef
    rw [hn_eq] at hd
    exact Eleven.exclude_13 (by omega : 3 ≤ e) ha hb h h13 hq1 he1 he2 hq2 hq3 hq4 hd
  by_cases hh : 6 ≤ e
  · have hh17 := hx (.inr hh)
    exact chi [(3,e),(7,a),(11,b)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)]
      ⟨.cons ⟨(by decide : Nat.Prime 3),rfl,hh,by simp⟩
        (.cons ⟨(by decide : Nat.Prime 7),rfl,ha,by simp⟩
        (.cons ⟨(by decide : Nat.Prime 11),rfl,hb,by simp⟩ .nil)),
        ⟨by change 15 ≤ q1; omega,b1,hq1,o1,he1,h12,b2,hq2,o2,he2,h23,b3,hq3,o3,he3,h34,b4,hq4,o4,he4,trivial⟩,rfl⟩ hp hn hW hdef
  have ha1 : e = 3 → a = 1 := by
    rintro rfl
    by_contra! ha2
    have h2a : 2 ≤ a := by omega
    have hh17 := hx (.inl h2a)
    exact c3 [(3,3),(7,a),(11,b)] [(q1,e1),(q2,e2),(q3,e3),(q4,e4)]
      ⟨.cons ⟨(by decide : Nat.Prime 3),rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 7),rfl,h2a,by simp⟩
        (.cons ⟨(by decide : Nat.Prime 11),rfl,hb,by simp⟩ .nil)),
        ⟨hh17,b1,hq1,o1,he1,h12,b2,hq2,o2,he2,h23,b3,hq3,o3,he3,h34,b4,hq4,o4,he4,trivial⟩,rfl⟩ hp hn hW hdef
  obtain ⟨t, rfl⟩ : ∃ t, e = 3 + t := ⟨e-3, by omega⟩
  rw [hn_eq, show 3 ^ (3 + t) * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
    27 * (3 ^ t * (7 ^ a * 11 ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at hn hW hdef
  exact Eleven.core (by omega : t ≤ 2) (fun h => ha1 (by omega)) ha hb
    hq1 hq2 hq3 hq4 h13 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H1.lean
-- Use the sorted support argument of OddWeirdCover.sorted_support for the first three primes.
private lemma support {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ q r s t, n.primeFactors.sort = [3,7,11,q,r,s,t] := by
  have info (p : ℕ) (hp : p ∈ n.primeFactors.sort) :
      p.Prime ∧ Odd p ∧ p ≠ 5 := by
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, ho.of_dvd_nat hd,
      fun heq => h5 (heq ▸ hd)⟩
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ : p ∈ n.primeFactors)
  have m3 := hmem (by decide) h3
  have m7 := hmem (by decide) h7
  have m11 := hmem (by decide) h11
  have ord : n.primeFactors.sort.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  generalize n.primeFactors.sort = L at info hlen m3 m7 m11 ord ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  obtain ⟨ha,ord⟩ := List.pairwise_cons.mp ord
  obtain ⟨hb,ord⟩ := List.pairwise_cons.mp ord
  obtain ⟨hc,_⟩ := List.pairwise_cons.mp ord
  have hab := ha b (by simp)
  have hbc := hb c (by simp)
  have a3 : a = 3 := by
    obtain ⟨hp, ⟨k,hk⟩, _⟩ := info a (by simp)
    have := hp.two_le
    rcases List.mem_cons.mp m3 with h | h
    · exact h.symm
    · have := ha 3 h
      omega
  subst a
  have b7 : b = 7 := by
    obtain ⟨_, ⟨k,hk⟩, hn5⟩ := info b (by simp)
    rcases List.mem_cons.mp (List.mem_cons.mp m7 |>.resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hb 7 h
      omega
  subst b
  have c11 : c = 11 := by
    obtain ⟨hp, ⟨k,hk⟩, _⟩ := info c (by simp)
    have hn9 : c ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
    have h := (List.mem_cons.mp m11).resolve_left (by decide)
    rcases List.mem_cons.mp ((List.mem_cons.mp h).resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hc 11 h
      omega
  exact ⟨q,r,s,t, by rw [c11]⟩

private lemma finish {n : ℕ} (cl : Closes [(3,2,false),(7,1,false),(11,1,false)] 13 4 (10^21))
    (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 7)
    (he : 2 ≤ n.factorization 3) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rintro rfl; exact h5 (dvd_zero _)
  obtain ⟨q,r,s,t,hsort⟩ := support hn0 ho hc h3 h5 h7 h11
  have hi (p : ℕ) (hp : p ∈ [3,7,11,q,r,s,t]) : p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
    rw [← hsort] at hp
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hd' := Nat.dvd_of_mem_primeFactors hm
    exact ⟨hp', ho.of_dvd_nat hd', hp'.factorization_pos_of_dvd hn0 hd'⟩
  have horder := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at horder
  have tail : [11,q,r,s,t].Pairwise (· < ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp horder).2).2
  obtain ⟨hl0,ht0⟩ := List.pairwise_cons.mp tail
  obtain ⟨hl1,ht1⟩ := List.pairwise_cons.mp ht0
  obtain ⟨hl2,ht2⟩ := List.pairwise_cons.mp ht1
  obtain ⟨hl3,_⟩ := List.pairwise_cons.mp ht2
  have h11q := hl0 q (by simp)
  have hqr := hl1 r (by simp)
  have hrs := hl2 s (by simp)
  have hst := hl3 t (by simp)
  obtain ⟨pq,oq,eq⟩ := hi q (by simp)
  obtain ⟨pr,orr,er⟩ := hi r (by simp)
  obtain ⟨ps,os,es⟩ := hi s (by simp)
  obtain ⟨pt,ot,et⟩ := hi t (by simp)
  have ⟨_,hq⟩ := oq
  have ⟨_,hr⟩ := orr
  have ⟨_,hs⟩ := os
  have ⟨_,ht⟩ := ot
  let F := fun p => (p, n.factorization p)
  let xs := [F 3,F 7,F 11]
  let ys := [F q,F r,F s,F t]
  have heq : xs ++ ys = [3,7,11,q,r,s,t].map F := rfl
  have hprod : ((xs ++ ys).map fun (p,e) => p ^ e).prod = n := by
    rw [heq, ← hsort, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hprimes : ∀ x ∈ xs ++ ys, x.1.Prime := by
    rw [heq]
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (hi p hp).1
  have hpairs : (xs ++ ys).Pairwise (fun x y => x.1 < y.1) := by
    rw [heq, List.pairwise_map]
    exact horder
  by_contra hw
  have hw' : n.Weird := ⟨ha, hw⟩
  refine cl xs ys ?_ ⟨hprimes,hpairs⟩
    (by rw [hprod]; exact hn) (by rw [hprod]; exact hw') (by rw [hprod]; exact hd)
  exact ⟨.cons ⟨(by decide : Nat.Prime 3), rfl,he,by simp⟩ (.cons ⟨(by decide : Nat.Prime 7), rfl,(hi 7 (by simp)).2.2,by simp⟩
      (.cons ⟨(by decide : Nat.Prime 11), rfl,(hi 11 (by simp)).2.2,by simp⟩ .nil)),
    ⟨by change 13 ≤ q; omega,by change 2 < q; omega,pq,oq,eq,
      by change q+2 ≤ r; omega,by change 2 < r; omega,pr,orr,er,
      by change r+2 ≤ s; omega,by change 2 < s; omega,ps,os,es,
      by change s+2 ≤ t; omega,by change 2 < t; omega,pt,ot,et,trivial⟩, rfl⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c3 chi c2 n hn ho ha hd h3 hc he _ h5 h7 h11
  exact finish (close_all c3 chi c2) hn ho ha hd h3 hc he h5 h7 h11
