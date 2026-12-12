import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H3_R1

/-
Use the upper abundancy bounds 3/2 and 11/10 to leave seven possibilities
for the next prime pair (p,r). Check a middle interval of proper divisor sums
on 81·11·p·r, then lift through powers of 11, p, r, 3 and the last three primes.
Handle the small excesses separately with a divisibility filter and exact
last-prime bounds, starting one prime earlier to share work across the roots.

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

private def Ds : List ℕ := [2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29, 35]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (9 * u) + D ∧ 9 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (9 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (9 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (9 * (u * T)) + D ∧ 9 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (9 * (u * q ^ e * T)) + D := hW
        _ = 2 * (9 * (u * (q ^ e * T))) + D := by ring
    · calc 9 * (u * (q ^ e * T)) = 9 * (u * q ^ e * T) := by ring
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
  omega

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (9 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 9 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (9 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (9 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (9 * u) * (q - 1) ^ ys.length)
          = 2 * (9 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 9 * u * q ^ ys.length ≤ 9 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 9 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (9 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (9 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (9 * (u * T)) := by
    rw [show 2 * (9 * (u * T)) = 2 * (9 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (9 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (9 * u))) 0) && Nat.blt s (2 * (9 * u))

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
  let m := 9 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (9 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (9 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (9 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (9 * u)) ∣ D)
    (hlt : s < 2 * (9 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (9 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 9 * u * q ^ e < NB := by
      calc 9 * u * q ^ e = 9 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (9 * u) - s) - 1) / (2 * (9 * u) - s)) = true then
        (s - D + (2 * (9 * u) - s) - 1) / (2 * (9 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (9 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (9 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 9 * (u * q ^ j * T) := by
          have hp : 0 < 9 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 9 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 9 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 9 * u * q ^ j * q ^ k' ≤ 9 * (u * q ^ e * T) := by
        calc 9 * u * q ^ j * q ^ k' ≤ 9 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 9 * (u * q ^ e * T) := by ring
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

private def Small (m : ℕ) : Prop :=
  ∀ t, 0 < t → t < 46 → t ∉ Ds → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t

private lemma small_mono {m n : ℕ} (h : Small m) (hd : m ∣ n) (hn : 0 < n) : Small n := by
  intro t h1 h2 h3
  obtain ⟨T, hT, hs⟩ := h t h1 h2 h3
  exact ⟨T, hT.trans (prop_mono hd hn.ne'), hs⟩

private def rootChk (m s : ℕ) (l : List ℕ) : Bool :=
  nodupBool l && l.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 46 && Nat.ble (s - m - 46) iv.2) &&
    (List.range 46).all (fun t => Nat.beq t 0 || Ds.contains t ||
      (subsetSumIvs l).any (fun iv => Nat.ble iv.1 t && Nat.ble t iv.2))

private lemma root_ok {m s : ℕ} (hm : 0 < m) (hs : ∑ d ∈ m.divisors, d = s)
    (l : List ℕ) (h : rootChk m s l = true) : Cov m ∧ Small m := by
  simp only [rootChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have hv := validIvs_subsetSumIvs l (nodup_of_nodupBool h1)
  have hsub : l.toFinset ⊆ m.properDivisors := by
    intro d hd
    have h := List.all_eq_true.mp h2 d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1,h.2⟩
  constructor
  · intro t ht hu
    have := propsum hm
    obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h3
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨T,hT,he⟩ := hv iv hiv t (by omega) (by omega)
    exact ⟨T, hT.trans hsub, he⟩
  · intro t ht hu hD
    have h := List.all_eq_true.mp h4 t (List.mem_range.mpr hu)
    simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at h
    obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp (h.resolve_left (by aesop))
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨T,hT,he⟩ := hv iv hiv t hc.1 hc.2
    exact ⟨T, hT.trans hsub, he⟩

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 100 ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {m p n : ℕ} (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p ≤ 29)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 6000 ≤ m * p) (hc : Cov (m * p)) :
    ∀ k, 1 ≤ k → Cov (m * p ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hc
  | k + 2, _ => by
    have ih := repeat_prime hp hlo hhi hm hnd hd hres h3 h6 hc (k+1) (by omega)
    have hM : 0 < m * p ^ (k + 1) := by positivity
    have hprop := three_le_prop (dvd_mul_of_dvd_left h3 (p ^ (k + 1))) hM
    have hbig := h6.trans (Nat.mul_le_mul_left m (Nat.le_self_pow (by omega : k + 1 ≠ 0) p))
    refine cov_lift hp hnd hm 100 ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨R,hR,hs⟩ := hres c hc
      exact ⟨R, fun d hd' => Nat.mem_divisors.mpr ⟨(hR d hd').trans hd,hm.ne'⟩,hs⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨p, by rw [pow_succ _ (k+1), mul_assoc]⟩ (by positivity)), hs⟩
    · have hm3 := three_le_prop h3 hm
      have hb := propsum_mono (dvd_mul_right m (p ^ (k+1))) hM.ne'
      have := propsum hm
      exact le_trans (by omega) (Nat.mul_le_mul_right _ hlo)

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 9 * u)
    (hs : ∑ d ∈ (9 * u).divisors, d = s) :
    ∑ d ∈ (9 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 9 * (u * q ^ e) = 9 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 9 * u) : ¬ q ∣ 9 * (u * p ^ k) := by
  rw [show 9 * (u * p ^ k) = 9 * u * p ^ k by ring]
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

private lemma no_prod {p m n : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) : ¬ p ∣ m * n :=
  fun h => (hp.dvd_mul.mp h).elim hm hn

private lemma extend_root {m p r a b c : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp1 : 13 ≤ p) (hpr : p < r) (hr1 : r ≤ 29)
    (h3 : 3 ∣ m) (h11 : ¬ 11 ∣ m) (hp0 : ¬ p ∣ m) (hr0 : ¬ r ∣ m)
    (h6 : 6000 ≤ m * 11 * p * r) (hc : Cov (m * 11 * p * r) ∧ Small (m * 11 * p * r))
    (r11 : Res 11 (m * p * r)) (rp : Res p (m * 11 * r)) (rr : Res r (m * 11 * p))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ c) :
    Cov (m * 11 ^ a * p ^ b * r ^ c) ∧ Small (m * 11 ^ a * p ^ b * r ^ c) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact h11 (dvd_zero _))
  have hpp := hp.pos
  have hrp := hr.pos
  have e11 : Nat.Prime 11 := by decide
  have da : 11 ∣ 11 ^ a := dvd_pow_self _ (by omega)
  have db : p ∣ p ^ b := dvd_pow_self _ (by omega)
  have dc : r ∣ r ^ c := dvd_pow_self _ (by omega)
  have hd1 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) (dvd_refl p)) (dvd_refl r)
  have hd2 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) db) (dvd_refl r)
  have hd3 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) db) dc
  refine ⟨?_, small_mono hc.2 hd3 (by positivity)⟩
  have c11 : Cov (m * p * r * 11 ^ a) := by
    have eq : m * p * r * 11 = m * 11 * p * r := by ring
    refine repeat_prime e11 le_rfl (by decide) (by positivity) ?_ dvd_rfl r11
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _) (by rw [eq]; exact h6) (eq.symm ▸ hc.1) a ha
    exact no_prod e11 (no_prod e11 h11 (by intro h; have := (Nat.prime_dvd_prime_iff_eq e11 hp).mp h; omega))
      (by intro h; have := (Nat.prime_dvd_prime_iff_eq e11 hr).mp h; omega)
  have cp : Cov (m * 11 ^ a * r * p ^ b) := by
    have eq : m * 11 ^ a * r * p = m * 11 ^ a * p * r := by ring
    refine repeat_prime hp (by omega) (by omega) (by positivity) ?_
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) (dvd_refl r)) rp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _) ?_ ?_ b hb
    · exact no_prod hp (no_prod hp hp0 (not_dvd_pow hp e11 (by omega)))
        (by intro h; have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h; omega)
    · rw [eq]; exact h6.trans (Nat.le_of_dvd (by positivity) hd1)
    · rw [show m * 11 ^ a * r * p = m * p * r * 11 ^ a by ring]; exact c11
  refine repeat_prime hr (by omega) hr1 (by positivity)
    (no_prod hr (no_prod hr hr0 (not_dvd_pow hr e11 (by omega))) (not_dvd_pow hr hp (by omega)))
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left m da) db) rr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _) (h6.trans (Nat.le_of_dvd (by positivity) hd2)) ?_ c hd
  rw [show m * 11 ^ a * p ^ b * r = m * 11 ^ a * r * p ^ b by ring]
  exact cp

private lemma res11_17901 : Res 11 17901 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{1,3,9,17}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_20007 : Res 11 20007 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,9,19}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_24219 : Res 11 24219 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,3,13,23}, by decide⟩
  · exact ⟨{3,27}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_26163 : Res 11 26163 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,9,17}, by decide⟩
  · exact ⟨{17}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_30537 : Res 11 30537 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{29}, by decide⟩
  · exact ⟨{3,27}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_31671 : Res 11 31671 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,9,17}, by decide⟩
  · exact ⟨{17}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{1,3,9,17}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res11_35397 : Res 11 35397 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,23}, by decide⟩
  · exact ⟨{9,19}, by decide⟩
  · exact ⟨{1,9,19}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩

private lemma res13_15147 : Res 13 15147 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{1,3,11,17}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩

private lemma res13_16929 : Res 13 16929 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,9,19}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩

private lemma res13_20493 : Res 13 20493 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,27}, by decide⟩
  · exact ⟨{9,23}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩

private lemma res13_25839 : Res 13 25839 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,27}, by decide⟩
  · exact ⟨{3,29}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩

private lemma res17_11583 : Res 17 11583 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{3,9,11,13}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{9,13}, by decide⟩
  · exact ⟨{3,9,11}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{3,9,13}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,13}, by decide⟩

private lemma res17_16929 : Res 17 16929 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,19}, by decide⟩
  · exact ⟨{3,9,11}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{3,9,11,19}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,11,19}, by decide⟩

private lemma res17_20493 : Res 17 20493 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,9,23}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{3,9,27}, by decide⟩
  · exact ⟨{3,9,11}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{1,3,11,27}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{1,9,23}, by decide⟩

private lemma res19_11583 : Res 19 11583 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{3,9,13}, by decide⟩
  · exact ⟨{1,3,9,13}, by decide⟩
  · exact ⟨{3,11,13}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{1,3,9,11,13}, by decide⟩

private lemma res19_15147 : Res 19 15147 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{17,27}, by decide⟩
  · exact ⟨{9,17}, by decide⟩
  · exact ⟨{1,9,17}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{1,9,17,27}, by decide⟩
  · exact ⟨{17}, by decide⟩
  · exact ⟨{1,17}, by decide⟩

private lemma res19_20493 : Res 19 20493 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{1,9,11,23}, by decide⟩
  · exact ⟨{3,23}, by decide⟩
  · exact ⟨{1,3,23}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,9,23}, by decide⟩
  · exact ⟨{1,3,9,23}, by decide⟩
  · exact ⟨{3,11,23}, by decide⟩

private lemma res23_11583 : Res 23 11583 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{3,9,13}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,3,11,13}, by decide⟩
  · exact ⟨{3,9,13,27}, by decide⟩
  · exact ⟨{3,27}, by decide⟩
  · exact ⟨{1,3,27}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{3,11,27}, by decide⟩
  · exact ⟨{1,3,11,27}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9,13}, by decide⟩

private lemma res23_15147 : Res 23 15147 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,9,11,27}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{11,17}, by decide⟩
  · exact ⟨{3,9,17}, by decide⟩
  · exact ⟨{1,3,9,17}, by decide⟩
  · exact ⟨{3,11,17}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,9,27}, by decide⟩
  · exact ⟨{17}, by decide⟩
  · exact ⟨{1,17}, by decide⟩
  · exact ⟨{1,3,11,27}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{1,17,27}, by decide⟩

private lemma res23_16929 : Res 23 16929 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,9,11,27}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{9,19}, by decide⟩
  · exact ⟨{1,9,19}, by decide⟩
  · exact ⟨{11,19}, by decide⟩
  · exact ⟨{3,9,19}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{9,11,19}, by decide⟩
  · exact ⟨{1,9,11,19}, by decide⟩
  · exact ⟨{3,11,27}, by decide⟩
  · exact ⟨{19}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{3,19}, by decide⟩

private lemma res29_11583 : Res 29 11583 := by
  intro c hc
  interval_cases c
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{1,3,27}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩
  · exact ⟨{1,9,11,13}, by decide⟩
  · exact ⟨{1,3,9,11,13,27}, by decide⟩
  · exact ⟨{3,9,11,13}, by decide⟩
  · exact ⟨{1,3,9,11,13}, by decide⟩
  · exact ⟨{9}, by decide⟩
  · exact ⟨{1,9}, by decide⟩
  · exact ⟨{11}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{1,3,9}, by decide⟩
  · exact ⟨{3,11}, by decide⟩
  · exact ⟨{1,3,11}, by decide⟩
  · exact ⟨{3,13}, by decide⟩
  · exact ⟨{1,3,13}, by decide⟩
  · exact ⟨{9,11,27}, by decide⟩
  · exact ⟨{1,9,11,27}, by decide⟩
  · exact ⟨{9,11}, by decide⟩
  · exact ⟨{1,9,11}, by decide⟩
  · exact ⟨{9,13}, by decide⟩
  · exact ⟨{3,9,11}, by decide⟩
  · exact ⟨{1,3,9,11}, by decide⟩
  · exact ⟨{3,9,13}, by decide⟩
  · exact ⟨{1,3,9,13}, by decide⟩
  · exact ⟨{3,11,13}, by decide⟩
  · exact ⟨{1,3,11,13}, by decide⟩

private lemma root_4_13_17 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 4 * 11 ^ a * 13 ^ b * 17 ^ c) ∧ Small (3 ^ 4 * 11 ^ a * 13 ^ b * 17 ^ c) := by
  have hs : ∑ d ∈ (196911 : ℕ).divisors, d = 365904 := by
    rw [show (196911 : ℕ) = 3 ^ 4 * 11 ^ 1 * 13 ^ 1 * 17 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_17901 res13_15147 res17_11583 ha hb hc
  exact root_ok (by decide) hs [65637, 21879, 17901, 15147, 11583, 7293, 5967, 5049, 3861, 2431, 1989, 1683, 1377, 1287, 1053, 891, 663, 561, 459, 429, 351, 297, 221, 187, 153, 143, 117, 99, 81, 51, 39, 33, 27, 17, 13, 11, 9, 3, 1] (by decide +kernel)

private lemma root_4_13_19 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 4 * 11 ^ a * 13 ^ b * 19 ^ c) ∧ Small (3 ^ 4 * 11 ^ a * 13 ^ b * 19 ^ c) := by
  have hs : ∑ d ∈ (220077 : ℕ).divisors, d = 406560 := by
    rw [show (220077 : ℕ) = 3 ^ 4 * 11 ^ 1 * 13 ^ 1 * 19 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_20007 res13_16929 res19_11583 ha hb hc
  exact root_ok (by decide) hs [73359, 24453, 20007, 16929, 11583, 8151, 6669, 5643, 3861, 2717, 2223, 1881, 1539, 1287, 1053, 891, 741, 627, 513, 429, 351, 297, 247, 209, 171, 143, 117, 99, 81, 57, 39, 33, 27, 19, 13, 11, 9, 3, 1] (by decide +kernel)

private lemma root_4_13_23 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 4 * 11 ^ a * 13 ^ b * 23 ^ c) ∧ Small (3 ^ 4 * 11 ^ a * 13 ^ b * 23 ^ c) := by
  have hs : ∑ d ∈ (266409 : ℕ).divisors, d = 487872 := by
    rw [show (266409 : ℕ) = 3 ^ 4 * 11 ^ 1 * 13 ^ 1 * 23 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_24219 res13_20493 res23_11583 ha hb hc
  exact root_ok (by decide) hs [88803, 29601, 24219, 20493, 11583, 9867, 8073, 6831, 3861, 3289, 2691, 2277, 1863, 1287, 1053, 897, 891, 759, 621, 429, 351, 299, 297, 253, 207, 143, 117, 99, 81, 69, 39, 33, 27, 23, 13, 11, 9, 3, 1] (by decide +kernel)

private lemma root_4_13_29 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 4 * 11 ^ a * 13 ^ b * 29 ^ c) ∧ Small (3 ^ 4 * 11 ^ a * 13 ^ b * 29 ^ c) := by
  have hs : ∑ d ∈ (335907 : ℕ).divisors, d = 609840 := by
    rw [show (335907 : ℕ) = 3 ^ 4 * 11 ^ 1 * 13 ^ 1 * 29 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_30537 res13_25839 res29_11583 ha hb hc
  exact root_ok (by decide) hs [111969, 37323, 30537, 25839, 12441, 11583, 10179, 8613, 4147, 3861, 3393, 2871, 2349, 1287, 1131, 1053, 957, 891, 783, 429, 377, 351, 319, 297, 261, 143, 117, 99, 87, 81, 39, 33, 29, 27, 13, 11, 9, 3, 1] (by decide +kernel)

private lemma root_4_17_19 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 4 * 11 ^ a * 17 ^ b * 19 ^ c) ∧ Small (3 ^ 4 * 11 ^ a * 17 ^ b * 19 ^ c) := by
  have hs : ∑ d ∈ (287793 : ℕ).divisors, d = 522720 := by
    rw [show (287793 : ℕ) = 3 ^ 4 * 11 ^ 1 * 17 ^ 1 * 19 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_26163 res17_16929 res19_15147 ha hb hc
  exact root_ok (by decide) hs [95931, 31977, 26163, 16929, 15147, 10659, 8721, 5643, 5049, 3553, 2907, 1881, 1683, 1539, 1377, 969, 891, 627, 561, 513, 459, 323, 297, 209, 187, 171, 153, 99, 81, 57, 51, 33, 27, 19, 17, 11, 9, 3, 1] (by decide +kernel)

private lemma root_4_17_23 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 4 * 11 ^ a * 17 ^ b * 23 ^ c) ∧ Small (3 ^ 4 * 11 ^ a * 17 ^ b * 23 ^ c) := by
  have hs : ∑ d ∈ (348381 : ℕ).divisors, d = 627264 := by
    rw [show (348381 : ℕ) = 3 ^ 4 * 11 ^ 1 * 17 ^ 1 * 23 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_31671 res17_20493 res23_15147 ha hb hc
  exact root_ok (by decide) hs [116127, 38709, 31671, 20493, 15147, 12903, 10557, 6831, 5049, 4301, 3519, 2277, 1863, 1683, 1377, 1173, 891, 759, 621, 561, 459, 391, 297, 253, 207, 187, 153, 99, 81, 69, 51, 33, 27, 23, 17, 11, 9, 3, 1] (by decide +kernel)

private lemma root_4_19_23 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ 4 * 11 ^ a * 19 ^ b * 23 ^ c) ∧ Small (3 ^ 4 * 11 ^ a * 19 ^ b * 23 ^ c) := by
  have hs : ∑ d ∈ (389367 : ℕ).divisors, d = 696960 := by
    rw [show (389367 : ℕ) = 3 ^ 4 * 11 ^ 1 * 19 ^ 1 * 23 ^ 1 by decide,
      sig_mul_pow (by decide) (by decide), sig_mul_pow (by decide) (by decide),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rfl
  refine extend_root (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    res11_35397 res19_20493 res23_16929 ha hb hc
  exact root_ok (by decide) hs [129789, 43263, 35397, 20493, 16929, 14421, 11799, 6831, 5643, 4807, 3933, 2277, 1881, 1863, 1539, 1311, 891, 759, 627, 621, 513, 437, 297, 253, 209, 207, 171, 99, 81, 69, 57, 33, 27, 23, 19, 11, 9, 3, 1] (by decide +kernel)

private lemma repeat_three {m : ℕ} (h11 : 11 ∣ m) (hnd : ¬ 3 ∣ m)
    (h0 : Cov (m * 3 ^ 4) ∧ Small (m * 3 ^ 4)) :
    ∀ e, 4 ≤ e → Cov (m * 3 ^ e) ∧ Small (m * 3 ^ e)
  | 0, he => by omega
  | k+1, he => by
    by_cases hk : k+1 = 4
    · rw [hk]; exact h0
    have ih := repeat_three h11 hnd h0 k (by omega)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hnd (dvd_zero _))
    have hmp : 0 < m * 3 ^ k := by positivity
    have hmp' : 0 < m * 3 ^ (k+1) := by positivity
    have hdiv : m * 3 ^ k ∣ m * 3 ^ (k+1) := ⟨3, by rw [pow_succ, mul_assoc]⟩
    have hsize := Nat.le_of_dvd hm h11
    have hbig : m * 81 ≤ m * 3 ^ k :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ k))
    have h3 : 3 ∣ m * 3 ^ k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hprop := three_le_prop h3 hmp
    refine ⟨cov_lift (by decide) hnd hm 11 ih.1 ?_ ?_ ?_, small_mono ih.2 hdiv hmp'⟩
    · intro c hc
      interval_cases c
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩), by decide⟩
      · exact ⟨{11}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨h11,hm.ne'⟩), by decide⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih.1 t ht (by omega)
      exact ⟨T, hT.trans (prop_mono hdiv hmp'.ne'), hs⟩
    · have hh := propsum_mono (dvd_mul_right m (3 ^ k)) hmp.ne'
      have := propsum hm
      omega

private def baseL : List ℕ := [33,11,9,3,1]

private lemma approximate (j : ℕ) (h : j ≤ 48) :
    ∃ U ⊆ (99 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 8 := by
  have cert : ∀ i : Fin 49, (subsetSumIvs baseL).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 8)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 8)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL, 99 % d = 0 ∧ d < 99 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 99 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 12*q + 92 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 46 ≤ t) (ht' : t < 46*q + (46 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 46) / q
  have hj : j ≤ 48 := by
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q) (hnd : ¬ q ∣ M) (hd : 99 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 12 * q + 92 ≤ ∑ d ∈ M.properDivisors, d) :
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
      have h3 := three_le_prop ((by decide : 3 ∣ 99).trans hd) hM
      have aux : 12 * q * q + 92 * q + 4 * (∑ d ∈ M.properDivisors, d) ≤
          q * (∑ d ∈ M.properDivisors, d) + 4 * (12 * q + 92) := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 4 ≤ q by omega)
        nlinarith [Nat.mul_le_mul_left x hbig]
      nlinarith [Nat.mul_le_mul_left q h1]

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : x * x ≤ y * y := Nat.mul_le_mul h h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (9 * (u * q ^ e)) < s * sigmaPE q e ∧ 9 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (9 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 9 * u + 12 * q + 92 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (9 * (u * T)) < s * W ∧ 9 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (9 * (u * (q ^ e * T))) = 2 * (9 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 9 * (u * (q ^ e * T)) = 9 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 15 * u ≤ s) : 15 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 15 * (u * q ^ e) = (15 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 15 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have hu35 : 35 ≤ u := by
        by_contra! hu
        have hsmall := Nat.mul_le_mul hu.le hu.le
        exact (by decide : ¬ NB ≤ 35 * 35) (hNB.trans hsmall)
      have huq : u ≤ 9 * q := by omega
      have h1 : u * u ≤ 9 * (u * T) := by
        calc u * u ≤ u * (9 * T) := Nat.mul_le_mul_left _ (by omega)
          _ = 9 * (u * T) := by ring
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
    have e1 : 2 * (9 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (9 * u) * (t - 1) ^ ys.length * T
          = 2 * (9 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 9 * u * t ^ ys.length ≤ 9 * u * T := Nat.mul_le_mul_left _ htT
      _ = 9 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 9 * u - 92) / 12 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    9 * u + 12 * q + 92 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 9 * u - 92) / 12 < q := by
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
      (if Nat.blt (s * se) (2 * (9 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 15 * u ≤ s)
    (hnext : ∀ u' s', 15 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (9 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 15 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  15 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 15 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 15 * u' ≤ s' → next u' s' (q + 2) = true →
      LG k' u' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 17 ≤ q → lqLoop (k' + 1) u s hi next f q = true →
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
    ∀ (k u s lo hi : ℕ), lchk sk k u s lo hi = true → lo % 2 = 1 → 17 ≤ lo → LGh k u s lo hi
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

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core_gen {lo u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 143 ≤ u0) (hS0 : ∑ d ∈ (9 * u0).divisors, d = S0)
    (cov1 : Cov (9 * (u0 * q1 ^ e1))) (sm1 : Small (9 * (u0 * q1 ^ e1))) (h99 : 99 ∣ 9 * u0)
    (nd0 : ∀ q, q.Prime → q1 ≤ q → ¬ q ∣ 9 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hl : 17 ≤ lo) (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 9 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
    nd_step hq4 hq3 (by omega) (nd_step hq4 hq2 (by omega)
      (nd_step hq4 hq1 (by omega) (nd0 q4 hq4 (by omega))))
  have hS1 := sig_step (e := e1) hq1 (nd0 q1 hq1 le_rfl) hS0
  have hS2 := sig_step (e := e2) hq2 nd2 hS1
  have hS3 := sig_step (e := e3) hq3 nd3 hS2
  have hS4 := sig_step (e := e4) hq4 nd4 hS3
  have hb1 : 143 * 17 ≤ u0 * q1 ^ e1 := Nat.mul_le_mul hu0 (le_trans (hl.trans hlo) g1)
  have hb2 : 143 * 17 * 19 ≤ u0 * q1 ^ e1 * q2 ^ e2 :=
    Nat.mul_le_mul hb1 (le_trans (by omega) g2)
  have hb3 : 143 * 17 * 19 * 21 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 :=
    Nat.mul_le_mul hb2 (le_trans (by omega) g3)
  have hb4 : 143 * 17 * 19 * 21 * 23 ≤ u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
    Nat.mul_le_mul hb3 (le_trans (by omega) g4)
  have hp1 : 2 ≤ q1 ^ e1 := le_trans hq1.two_le g1
  have hp2 : 2 ≤ q2 ^ e2 := le_trans hq2.two_le g2
  have hp3 : 2 ≤ q3 ^ e3 := le_trans hq3.two_le g3
  have hp4 : 2 ≤ q4 ^ e4 := le_trans hq4.two_le g4
  have m0 : 9 * u0 ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 9 * (u0 * q1 ^ e1) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 9 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 9 * u0) (by omega)
  have hP1 := propsum (N := 9 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_mono sm1 (Nat.mem_properDivisors.mp m1).1 (by omega) _ (by omega) hsm hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have hd : ∀ u, 99 ∣ 9 * (u0 * u) := fun u => by rw [← mul_assoc]; exact h99.trans (dvd_mul_right _ _)
  have L2 : 12 * q2 + 92 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (hd _) (by omega) cov1 L2 e2
  rw [show 9 * (u0 * q1 ^ e1) * q2 ^ e2 = 9 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 12 * q3 + 92 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (by rw [mul_assoc u0]; exact hd _) (by omega) cov2 L3 e3
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 12 * q4 + 92 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (by rw [mul_assoc u0, mul_assoc u0]; exact hd _) (by omega) cov3 L4 e4
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs




private lemma ratio { e a p b r c x i y j z k P R X Y Z : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 13 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (hp2 : 2 ≤ P) (hr2 : 2 ≤ R) (hx2 : 2 ≤ X) (hy2 : 2 ≤ Y) (hz2 : 2 ≤ Z)
    (hp3 : P ≤ p) (hr3 : R ≤ r) (hx3 : X ≤ x) (hy3 : Y ≤ y) (hz3 : Z ≤ z)
    (hW : (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird)
    (hcoef : 3 * (11 * P * R * X * Y * Z) ≤
      4 * (10 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1))) : False := by
  have h11 : Nat.Prime 11 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 11 a) s0
  rw [← sig_mul_pow h11 (not_dvd_pow h11 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h11 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h11 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h11 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h11 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h11 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  have b0 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 11) le_rfl a).le
  have b1 := (sigmaPE_mul_sub_lt_of_le hp2 hp3 b).le
  have b2 := (sigmaPE_mul_sub_lt_of_le hr2 hr3 c).le
  have b3 := (sigmaPE_mul_sub_lt_of_le hx2 hx3 i).le
  have b4 := (sigmaPE_mul_sub_lt_of_le hy2 hy3 j).le
  have b5 := (sigmaPE_mul_sub_lt_of_le hz2 hz3 k).le
  have hv := Nat.mul_le_mul_left (sigmaPE 3 e)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4) b5)
  let d := 10 * (P-1) * (R-1) * (X-1) * (Y-1) * (Z-1)
  have h3e : sigmaPE 3 e * 2 ≤ 3 ^ e * 3 :=
    (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 3) le_rfl e).le
  have hm : sigmaPE 3 e * (11 * P * R * X * Y * Z) ≤ 2 * 3 ^ e * d := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc _ = sigmaPE 3 e * 2 * (11 * P * R * X * Y * Z) := by ring
      _ ≤ 3 ^ e * 3 * (11 * P * R * X * Y * Z) := Nat.mul_le_mul_right _ h3e
      _ = 3 ^ e * (3 * (11 * P * R * X * Y * Z)) := by ring
      _ ≤ 3 ^ e * (4 * d) := Nat.mul_le_mul_left _ hcoef
      _ = _ := by ring
  have hle : (sigmaPE 3 e * sigmaPE 11 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k) * d ≤ 2 * (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) * d := by
    calc _ = sigmaPE 3 e * ((sigmaPE 11 a * (11-1)) * (sigmaPE p b * (P-1)) * (sigmaPE r c * (R-1)) *
          (sigmaPE x i * (X-1)) * (sigmaPE y j * (Y-1)) * (sigmaPE z k * (Z-1))) := by unfold d; norm_num; ring
      _ ≤ _ := hv
      _ = sigmaPE 3 e * (11 * P * R * X * Y * Z) * (11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := by ring
      _ ≤ 2 * 3 ^ e * d * (11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  have hd : 0 < d := by
    have bp : 0 < P-1 := by omega
    have br : 0 < R-1 := by omega
    have bx : 0 < X-1 := by omega
    have by' : 0 < Y-1 := by omega
    have bz : 0 < Z-1 := by omega
    unfold d
    positivity
  have hh := Nat.le_of_mul_le_mul_right hle hd
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) (by
    have := hp.pos; have := hr.pos; have := hx.pos; have := hy.pos; have := hz.pos; positivity)
  rw [s6] at hs
  omega

private def Allowed (p r : ℕ) : Prop :=
  (p = 13 ∧ (r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29)) ∨
  (p = 17 ∧ (r = 19 ∨ r = 23)) ∨ (p = 19 ∧ r = 23)

private lemma choices { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 13 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (hW : (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : Allowed p r := by
  have h17 : 17 ≤ r := prime_gap hr (a := 15) (by omega) (by decide)
  have px : p = 13 ∨ p = 17 ∨ p = 19 ∨ 23 ≤ p := by
    by_cases h : p = 13 ∨ p = 17 ∨ p = 19
    · omega
    have h' : 20 ≤ p := by
      by_contra! hh
      interval_cases p <;> first | omega | revert hp; decide
    have h23 : 23 ≤ p := prime_gap hp (a := 20) h' (by decide)
    omega
  have rx : r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ 31 ≤ r := by
    by_cases h : r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29
    · omega
    have h' : 30 ≤ r := by
      by_contra! hh
      interval_cases r <;> first | omega | revert hr; decide
    have h31 : 31 ≤ r := prime_gap hr (a := 30) h' (by decide)
    omega
  unfold Allowed
  have pp : p = 13 ∨ p = 17 ∨ p = 19 := by
    by_contra h
    have gp : 23 ≤ p := by omega
    have gr : 29 ≤ r := prime_gap hr (a := 25) (by omega) (by decide)
    have gx : 31 ≤ x := by omega
    have gy : 37 ≤ y := prime_gap hy (a := 33) (by omega) (by decide)
    have gz : 41 ≤ z := prime_gap hz (a := 39) (by omega) (by decide)
    exact @ratio e a p b r c x i y j z k 23 29 31 37 41 hp hr hx hy hz hp1 hpr hrx hxy hyz
      (by decide) (by decide) (by decide) (by decide) (by decide) gp gr gx gy gz hW (by decide +kernel)
  rcases pp with h | h | h
  · left
    refine ⟨h,?_⟩
    by_contra hh
    have gp : 13 ≤ p := by omega
    have gr : 31 ≤ r := by omega
    have gx : 37 ≤ x := prime_gap hx (a := 33) (by omega) (by decide)
    have gy : 41 ≤ y := prime_gap hy (a := 39) (by omega) (by decide)
    have gz : 43 ≤ z := by omega
    exact @ratio e a p b r c x i y j z k 13 31 37 41 43 hp hr hx hy hz hp1 hpr hrx hxy hyz
      (by decide) (by decide) (by decide) (by decide) (by decide) gp gr gx gy gz hW (by decide +kernel)
  · right; left
    refine ⟨h,?_⟩
    by_contra hh
    have gp : 17 ≤ p := by omega
    have gr : 29 ≤ r := prime_gap hr (a := 24) (by omega) (by decide)
    have gx : 31 ≤ x := by omega
    have gy : 37 ≤ y := prime_gap hy (a := 33) (by omega) (by decide)
    have gz : 41 ≤ z := prime_gap hz (a := 39) (by omega) (by decide)
    exact @ratio e a p b r c x i y j z k 17 29 31 37 41 hp hr hx hy hz hp1 hpr hrx hxy hyz
      (by decide) (by decide) (by decide) (by decide) (by decide) gp gr gx gy gz hW (by decide +kernel)
  · right; right
    refine ⟨h,?_⟩
    by_contra hh
    have gp : 19 ≤ p := prime_gap hp (a := 18) (by omega) (by decide)
    have gr : 29 ≤ r := by omega
    have gx : 31 ≤ x := by omega
    have gy : 37 ≤ y := prime_gap hy (a := 33) (by omega) (by decide)
    have gz : 41 ≤ z := prime_gap hz (a := 39) (by omega) (by decide)
    exact @ratio e a p b r c x i y j z k 19 29 31 37 41 hp hr hx hy hz hp1 hpr hrx hxy hyz
      (by decide) (by decide) (by decide) (by decide) (by decide) gp gr gx gy gz hW (by decide +kernel)

private def first (p : ℕ) := if p = 13 then 17 else if p = 17 then 19 else 23

private def Seed (e p a b : ℕ) : Prop :=
  let u := 3 ^ (e - 2) * (11 ^ a * p ^ b)
  let s := sigmaPE 3 e * sigmaPE 11 a * sigmaPE p b
  Good 4 u s (first p) NB ∧ LG 4 u s (first p)

private def size (e p a b : ℕ) := 9 * (3 ^ (e - 2) * (11 ^ a * p ^ b)) * first p ^ 4

private lemma size_mono {e p a b i j : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    size e p i j ≤ size e p a b :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb))))

private def entry (sk : List (ℕ × ℕ × ℕ × ℕ)) (e p a b : ℕ) : Bool :=
  let u := 3 ^ (e-2) * (11 ^ a * p ^ b)
  let s := sigmaPE 3 e * sigmaPE 11 a * sigmaPE p b
  Nat.ble (15 * u) s &&
    (!okB u s || skipB sk 4 u s (first p) || chkN [] 4 u s (first p) NB) &&
    lchk [] 4 u s (first p) 0

private lemma entry_sound {e p a b : ℕ} (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) (h : entry sk e p a b = true) :
    Seed e p a b := by
  have ho : first p % 2 = 1 := by unfold first; split_ifs <;> decide
  have h17 : 17 ≤ first p := by unfold first; split_ifs <;> decide
  simp only [entry, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hinv,hn⟩,hl⟩ := h
  refine ⟨?_, fun ys hlen hc => lchk_sound [] lsk_nil _ _ _ _ _ hl ho h17 hinv ys hlen (fun _ _ => Or.inl rfl) hc⟩
  rcases Bool.or_eq_true_iff.mp hn with ht | ht
  · rcases Bool.or_eq_true_iff.mp ht with hb | hs
    · exact good_of_okB (by simpa using hb)
    · obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hs
      simp only [Bool.and_eq_true, Nat.beq_eq] at he
      obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he
      have := hsk x hx
      rw [h1,h2,h3,h4] at this
      exact this
  · exact chkN_sound [] sk_nil _ _ _ _ _ ht ho h17

private def Row (e p a : ℕ) : Prop :=
  ∀ {b}, 1 ≤ b → size e p a b < NB → Seed e p a b

private lemma row_of_checks {e p a : ℕ} (hp : 0 < p) (n : ℕ)
    (sk : List (ℕ × ℕ × ℕ × ℕ)) (hsk : ∀ x ∈ sk, Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB)
    (hmax : NB ≤ size e p a (n+1))
    (hc : (List.range n).all (fun j => entry sk e p a (j+1)) = true) : Row e p a := by
  intro b hb hsize
  have hu : b ≤ n := by
    by_contra! hh
    exact not_le_of_gt hsize (hmax.trans (size_mono hp le_rfl hh))
  have hh := List.all_eq_true.mp hc (b-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hb] at hh
  exact entry_sound sk hsk hh

private def Slice (e p : ℕ) : Prop :=
  ∀ {a}, 1 ≤ a → size e p a 1 < NB → Row e p a

private lemma size_le {e p d : ℕ} (he : d ≤ e) : size d p 1 1 ≤ size e p 1 1 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le_sub_right he 2))))

private lemma root_cases {e p r a b c : ℕ} (h : Allowed p r)
    (he : 4 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Cov (3 ^ e * 11 ^ a * p ^ b * r ^ c) ∧ Small (3 ^ e * 11 ^ a * p ^ b * r ^ c) := by
  have h0 : Cov (3 ^ 4 * 11 ^ a * p ^ b * r ^ c) ∧ Small (3 ^ 4 * 11 ^ a * p ^ b * r ^ c) := by
    rcases h with ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩
    · exact root_4_13_17 ha hb hc
    · exact root_4_13_19 ha hb hc
    · exact root_4_13_23 ha hb hc
    · exact root_4_13_29 ha hb hc
    · exact root_4_17_19 ha hb hc
    · exact root_4_17_23 ha hb hc
    · exact root_4_19_23 ha hb hc
  have h3 : Nat.Prime 3 := by decide
  have h11 : 11 ∣ 11 ^ a * p ^ b * r ^ c :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have nd : ¬ 3 ∣ 11 ^ a * p ^ b * r ^ c := by
    have np : ¬ 3 ∣ p := by
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    have nr : ¬ 3 ∣ r := by
      rcases h with ⟨_,rfl|rfl|rfl|rfl⟩ | ⟨_,rfl|rfl⟩ | ⟨_,rfl⟩ <;> decide
    exact no_prod h3 (no_prod h3 (not_dvd_pow h3 (by decide) (by decide))
      (fun hd => np (h3.dvd_of_dvd_pow hd))) (fun hd => nr (h3.dvd_of_dvd_pow hd))
  rw [show 3 ^ 4 * 11 ^ a * p ^ b * r ^ c = 11 ^ a * p ^ b * r ^ c * 3 ^ 4 by ring] at h0
  rw [show 3 ^ e * 11 ^ a * p ^ b * r ^ c = 11 ^ a * p ^ b * r ^ c * 3 ^ e by ring]
  exact repeat_three h11 nd h0 e he

private def AllSeeds : Prop := ∀ {e p r a b}, Allowed p r → 4 ≤ e → 1 ≤ a → 1 ≤ b →
    size e p a b < NB → Seed e p a b

private lemma exclude { e a p b r c x i y j z k : ℕ} (seeds : AllSeeds)
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 13 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : 4 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k < NB) (hW : (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird)
    (hdef : ∀ d ∈ (3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient) : False := by
  have hch := choices hp hr hx hy hz hp1 hpr hrx hxy hyz hW
  have hfirst : first p ≤ r := by
    rcases hch with ⟨rfl,rfl|rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have hlo : 17 ≤ first p := by unfold first; split_ifs <;> decide
  have hpp := hp.pos
  let u := 3 ^ (e - 2) * (11 ^ a * p ^ b)
  have hu : 143 ≤ u := by
    have hp13 : 13 ≤ p ^ b := hp1.trans (pow_ge_self hp.one_lt.le hb)
    have h11a : 11 ≤ 11 ^ a := pow_ge_self (by decide : 1 ≤ 11) ha
    exact le_trans (Nat.mul_le_mul h11a hp13) (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 : 3 ^ e = 9 * 3 ^ (e - 2) := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ e)]
  have hbase : 3 ^ e * 11 ^ a * p ^ b = 9 * u := by rw [h3]; unfold u; ring
  have hfull : 3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 9 * (u * r ^ c * x ^ i * y ^ j * z ^ k) := by
    rw [hbase]; ring
  have hsize : size e p a b < NB := by
    change 9 * u * first p ^ 4 < NB
    refine lt_of_le_of_lt ?_ hn
    rw [hbase, show first p ^ 4 = first p * first p * first p * first p by ring, ← mul_assoc (9 * u), ← mul_assoc (9 * u), ← mul_assoc (9 * u)]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
      (hfirst.trans (pow_ge_self hr.one_lt.le hc))) (le_trans (by omega) (pow_ge_self hx.one_lt.le hi)))
      (le_trans (by omega) (pow_ge_self hy.one_lt.le hj))) (le_trans (by omega) (pow_ge_self hz.one_lt.le hk))
  have hse := seeds hch he ha hb hsize
  have h11 : Nat.Prime 11 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hs : ∑ d ∈ (9 * u).divisors, d = sigmaPE 3 e * sigmaPE 11 a * sigmaPE p b := by
    rw [← hbase, sig_mul_pow hp (no_prod hp (not_dvd_pow hp hp3 (by omega)) (not_dvd_pow hp h11 (by omega))),
      sig_mul_pow h11 (not_dvd_pow h11 hp3 (by decide)), sum_divisors_prime_pow_eq_sigmaPE hp3]
  have h99 : 99 ∣ 9 * u := by
    have d : 11 ∣ 11 ^ a := dvd_pow_self _ (by omega)
    exact Nat.mul_dvd_mul (dvd_refl 9) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d _) _)
  have nd (q : ℕ) (hq : q.Prime) (hq1 : r ≤ q) : ¬ q ∣ 9 * u := by
    rw [← hbase]
    exact no_prod hq (no_prod hq (not_dvd_pow hq hp3 (by omega)) (not_dvd_pow hq h11 (by omega)))
      (not_dvd_pow hq hp (by omega))
  have hroot := root_cases hch he ha hb hc
  rw [hbase, mul_assoc] at hroot
  rw [hfull] at hn hW hdef
  exact core_gen hu hs hroot.1 hroot.2 h99 nd hse.1 hse.2 hr hx hy hz hlo hfirst hrx hxy hyz hc hi hj hk hn hW hdef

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


private lemma close_all (seeds : AllSeeds) : Closes [(3,4,false),(11,1,false)] 13 5 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpw
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p11', a⟩, xs2, h11, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, he, _⟩
  rcases h11 with ⟨_, rfl, ha, _⟩
  intro n hn hW hdef
  change 4 ≤ e at he
  change 1 ≤ a at ha
  rcases ys with _ | ⟨⟨p,b⟩, _ | ⟨⟨r,c⟩, _ | ⟨⟨x,i⟩, _ | ⟨⟨y,j⟩, _ | ⟨⟨z,k⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1, _, hp, _, hb, hpr, _, hr, _, hc, hrx, _, hx, _, hi, hxy, _, hy, _, hj, hyz, _, hz, _, hk, _⟩
  have hn_eq : n = 3 ^ e * 11 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact exclude seeds hp hr hx hy hz hp1 hpr hrx hxy hyz he ha hb hc hi hj hk hn hW hdef

private lemma check_exact {k u s lo : ℕ} (h : chkN [] k u s lo NB = true)
    (ho : lo % 2 = 1) (hl : 17 ≤ lo) : Good k u s lo NB :=
  chkN_sound [] sk_nil k u s lo NB h ho hl

/- Exact small excess checks with disjoint prime ranges. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 8288709213213 147338726078880 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 157485475051047 2799435851871288 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 76992201 1352941632 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near3 : Good 2 1770820623 31174030104 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 40728874329 717059064960 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near5 : Good 2 936764109567 16492414866648 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near6 : Good 2 495548213960943 8724488817398424 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near7 : Good 2 11397608921101689 200663242856536320 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near8 : Good 2 97077123 1691177040 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 2 81641860443 1423971067680 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near10 : Good 2 2367613952847 41295217335288 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near11 : Good 2 1991163334344327 34729279470154248 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near12 : Good 3 3347487 56372568 19 NB :=
  (good_split (chkN_sound [(2, 8288709213213, 147338726078880, 21), (2, 157485475051047, 2799435851871288, 21), (2, 76992201, 1352941632, 25), (2, 1770820623, 31174030104, 25), (2, 40728874329, 717059064960, 25), (2, 936764109567, 16492414866648, 25), (2, 495548213960943, 8724488817398424, 25), (2, 11397608921101689, 200663242856536320, 25), (2, 97077123, 1691177040, 31), (2, 81641860443, 1423971067680, 31), (2, 2367613952847, 41295217335288, 31), (2, 1991163334344327, 34729279470154248, 31)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 sk_nil)))))))))))) 3 3347487 56372568 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3347487 56372568 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near13 : Good 2 511767160047 9011122493352 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near14 : Good 2 11770644681081 207272112324480 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near15 : Good 2 270724827664863 4767274878440424 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near16 : Good 2 28055288547 488849321520 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near17 : Good 2 23594497668027 411611128719840 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near18 : Good 2 684240432372783 11936739027852744 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near19 : Good 3 967423743 16294977384 19 NB :=
  (good_split (chkN_sound [(2, 511767160047, 9011122493352, 25), (2, 11770644681081, 207272112324480, 25), (2, 270724827664863, 4767274878440424, 25), (2, 28055288547, 488849321520, 31), (2, 23594497668027, 411611128719840, 31), (2, 684240432372783, 11936739027852744, 31)] (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 sk_nil)))))) 3 967423743 16294977384 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 967423743 16294977384 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 2 10344662083899 178951567229904 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near21 : Good 2 382752497104263 6625917239275656 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near22 : Good 2 14161842392857731 245163647104968480 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near23 : Good 2 11463003930807 197788574306736 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 2 469983161163087 8114040798345384 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near25 : Good 2 19269309607686567 332680381983929952 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 3 279585461727 4709251769208 19 NB :=
  (good_split (chkN_sound [(2, 10344662083899, 178951567229904, 39), (2, 382752497104263, 6625917239275656, 39), (2, 14161842392857731, 245163647104968480, 39), (2, 11463003930807, 197788574306736, 43), (2, 469983161163087, 8114040798345384, 43), (2, 19269309607686567, 332680381983929952, 43)] (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 sk_nil)))))) 3 279585461727 4709251769208 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 279585461727 4709251769208 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near27 : Good 2 6822387 117519360 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near28 : Good 2 211493997 3646772640 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near29 : Good 2 301285413 5167179360 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near30 : Good 2 564657370913493 9684317225825760 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near31 : Good 3 220077 3672480 21 NB :=
  (chkN_sound [(2, 6822387, 117519360, 33), (2, 211493997, 3646772640, 33), (2, 301285413, 5167179360, 39), (2, 564657370913493, 9684317225825760, 39)] (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 sk_nil)))) 3 220077 3672480 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near32 : Good 3 79447797 1329437760 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 3 1509508143 25259501064 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near34 : Good 3 544932439623 9118683556584 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near35 : Good 3 10353716352837 173254987758720 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 6127407 101544072 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near37 : Good 3 3241398303 53721221064 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near38 : Good 3 1714699702287 28418530349832 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near39 : Good 3 907076142509823 15033402559468104 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 4 11583 183624 17 NB :=
  (good_split (chkN_sound [(3, 3347487, 56372568, 19), (3, 967423743, 16294977384, 19), (3, 279585461727, 4709251769208, 19), (3, 220077, 3672480, 21), (3, 79447797, 1329437760, 21), (3, 1509508143, 25259501064, 21), (3, 544932439623, 9118683556584, 21), (3, 10353716352837, 173254987758720, 21), (3, 6127407, 101544072, 25), (3, 3241398303, 53721221064, 25), (3, 1714699702287, 28418530349832, 25), (3, 907076142509823, 15033402559468104, 25)] (sk_cons near12 (sk_cons near19 (sk_cons near26 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 (sk_cons near38 (sk_cons near39 sk_nil)))))))))))) 4 11583 183624 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 11583 183624 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near41 : Good 2 2047311175663611 36592625778031836 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near42 : Good 2 12177933424371 215579422899756 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near43 : Good 2 6442126781492259 114041532398850828 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near44 : Good 2 30778981387011 539787483739836 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near45 : Good 2 1349037261 23579839872 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near46 : Good 2 38621791449795411 675773994972841452 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 2 1610141247 28001059848 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 2 2204283367143 38361451991760 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near49 : Good 2 73152633411 1269627003108 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 2 122969576763891 2134273940764380 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near51 : Good 3 43517331 736869996 19 NB :=
  (good_split (chkN_sound [(2, 2047311175663611, 36592625778031836, 21), (2, 12177933424371, 215579422899756, 25), (2, 6442126781492259, 114041532398850828, 25), (2, 30778981387011, 539787483739836, 31), (2, 1349037261, 23579839872, 33), (2, 38621791449795411, 675773994972841452, 33), (2, 1610141247, 28001059848, 39), (2, 2204283367143, 38361451991760, 39), (2, 73152633411, 1269627003108, 43), (2, 122969576763891, 2134273940764380, 43)] (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 (sk_cons near50 sk_nil)))))))))) 3 43517331 736869996 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 43517331 736869996 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near52 : Good 2 21141111055779 366996644569404 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near53 : Good 2 35538207684764499 616930305463751940 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near54 : Good 2 27781507627731 480737914563636 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near55 : Good 3 12576508659 212998632948 19 NB :=
  (good_split (chkN_sound [(2, 21141111055779, 366996644569404, 43), (2, 35538207684764499, 616930305463751940, 43), (2, 27781507627731, 480737914563636, 49)] (sk_cons near52 (sk_cons near53 (sk_cons near54 sk_nil))) 3 12576508659 212998632948 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12576508659 212998632948 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near56 : Good 3 1032821361 17377650720 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near57 : Good 3 19623605859 330177763908 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 3 134598312586881 2264690197131840 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near59 : Good 3 79656291 1327326084 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 3 42138177939 702213103908 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 3 22291096129731 371470789572804 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near62 : Good 3 106501665699 1758265419348 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near63 : Good 4 150579 2400228 17 NB :=
  (chkN_sound [(3, 43517331, 736869996, 19), (3, 12576508659, 212998632948, 19), (3, 1032821361, 17377650720, 21), (3, 19623605859, 330177763908, 21), (3, 134598312586881, 2264690197131840, 21), (3, 79656291, 1327326084, 25), (3, 42138177939, 702213103908, 25), (3, 22291096129731, 371470789572804, 25), (3, 106501665699, 1758265419348, 31)] (sk_cons near51 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 sk_nil))))))))) 4 150579 2400228 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near64 : Good 2 1152983403 19978291200 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 2 33008935944980853 572557308711259200 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near66 : Good 2 50917234797 878420491200 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near67 : Good 2 62521454853 1075706116800 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near68 : Good 2 105098565607893 1808288203848000 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 3 37193013 624321600 21 NB :=
  (chkN_sound [(2, 1152983403, 19978291200, 33), (2, 33008935944980853, 572557308711259200, 33), (2, 50917234797, 878420491200, 39), (2, 62521454853, 1075706116800, 43), (2, 105098565607893, 1808288203848000, 43)] (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 sk_nil))))) 3 37193013 624321600 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 3 13426677693 226004419200 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near71 : Good 3 255106876167 4294115180880 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near72 : Good 3 1035531783 17262492240 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near73 : Good 3 547796313207 9132607580880 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near74 : Good 3 1164382711087167 19231197100736880 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near75 : Good 3 56042336069577 923479529172480 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near76 : Good 3 1737312418156887 28627865435562960 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near77 : Good 4 1957527 31216080 17 NB :=
  (good_split (chkN_sound [(3, 37193013, 624321600, 21), (3, 13426677693, 226004419200, 21), (3, 255106876167, 4294115180880, 21), (3, 1035531783, 17262492240, 25), (3, 547796313207, 9132607580880, 25), (3, 1164382711087167, 19231197100736880, 31), (3, 56042336069577, 923479529172480, 33), (3, 1737312418156887, 28627865435562960, 33)] (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 sk_nil)))))))) 4 1957527 31216080 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1957527 31216080 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near78 : Good 2 958436533759419 17138367591665412 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 2 169151865597 2990097645408 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near80 : Good 2 3890492908731 68896833246276 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 2 89481336900813 1584751752066240 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near82 : Good 2 2058070748718699 36449414884925412 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near83 : Good 2 213278439231 3737622056760 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near84 : Good 2 179367167393271 3147077771791920 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near85 : Good 2 5201647854404859 91265379969367572 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near86 : Good 2 227987297109 3986796860544 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near87 : Good 2 7067606210379 123715290078756 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 3 7354428939 124587401892 19 NB :=
  (good_split (chkN_sound [(2, 958436533759419, 17138367591665412, 21), (2, 169151865597, 2990097645408, 25), (2, 3890492908731, 68896833246276, 25), (2, 89481336900813, 1584751752066240, 25), (2, 2058070748718699, 36449414884925412, 25), (2, 213278439231, 3737622056760, 31), (2, 179367167393271, 3147077771791920, 31), (2, 5201647854404859, 91265379969367572, 31), (2, 227987297109, 3986796860544, 33), (2, 7067606210379, 123715290078756, 33)] (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 sk_nil)))))))))) 3 7354428939 124587401892 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7354428939 124587401892 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near89 : Good 2 2909713619854899 50670380971453572 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near90 : Good 3 2125429963371 36013063945596 19 NB :=
  (good_split (chkN_sound [(2, 2909713619854899, 50670380971453572, 39)] (sk_cons near89 sk_nil) 3 2125429963371 36013063945596 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2125429963371 36013063945596 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 3 483509169 8116443120 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 3 174546810009 2938152409440 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 3 1197216569851731 20152941994590396 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near94 : Good 3 585300573 9739731744 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near95 : Good 3 13461913179 224419652268 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near96 : Good 3 309624003117 5162057824320 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near97 : Good 3 7121352071691 118727735781516 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 3 17998781503131 297281367978396 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near99 : Good 4 25447851 405822156 17 NB :=
  (good_split (chkN_sound [(3, 7354428939, 124587401892, 19), (3, 2125429963371, 36013063945596, 19), (3, 483509169, 8116443120, 21), (3, 174546810009, 2938152409440, 21), (3, 1197216569851731, 20152941994590396, 21), (3, 585300573, 9739731744, 25), (3, 13461913179, 224419652268, 25), (3, 309624003117, 5162057824320, 25), (3, 7121352071691, 118727735781516, 25), (3, 17998781503131, 297281367978396, 31)] (sk_cons near88 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 sk_nil)))))))))) 4 25447851 405822156 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 25447851 405822156 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 3 95607576207 1619640251208 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 4 330822063 5275701144 17 NB :=
  (chkN_sound [(3, 95607576207, 1619640251208, 19)] (sk_cons near100 sk_nil) 4 330822063 5275701144 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 2 38529853211421 673770473354112 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near103 : Good 2 45987244155567 800102437108008 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 2 2089312362851571 36278328924660468 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near105 : Good 3 1242898490691 21055327292316 19 NB :=
  (good_split (chkN_sound [(2, 38529853211421, 673770473354112, 33), (2, 45987244155567, 800102437108008, 39), (2, 2089312362851571, 36278328924660468, 43)] (sk_cons near102 (sk_cons near103 (sk_cons near104 sk_nil))) 3 1242898490691 21055327292316 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1242898490691 21055327292316 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near106 : Good 3 81713049561 1371682559760 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near107 : Good 3 2275063327251 37927022777364 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near108 : Good 3 1203508500115779 20065041068297268 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 4 4300686819 68584127988 17 NB :=
  (chkN_sound [(3, 1242898490691, 21055327292316, 19), (3, 81713049561, 1371682559760, 21), (3, 2275063327251, 37927022777364, 25), (3, 1203508500115779, 20065041068297268, 25)] (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 sk_nil)))) 4 4300686819 68584127988 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near110 : Good 4 55908928647 891593676960 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 3 2166021 36632988 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near112 : Good 2 5451030353570373 96696417726165866 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near113 : Good 2 1067848353 18743878860 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near114 : Good 2 898060464873 15782346000120 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near115 : Good 2 26043753481317 457688658799442 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 2 1141493067 19993470784 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 2 35386285077 620422390266 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 2 34006219958997 596245910516410 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near119 : Good 2 1054192818728907 18483623850804672 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near120 : Good 2 32679977380596117 572992339999740794 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near121 : Good 2 1362427209 23742246556 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near122 : Good 2 50409806733 879087918534 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near123 : Good 2 1865162849121 32526877781720 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near124 : Good 2 69011025417477 1203495102719602 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 2 2553407940446649 44529319425421236 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near126 : Good 3 36822357 624795962 19 NB :=
  (good_split (chkN_sound [(2, 5451030353570373, 96696417726165866, 25), (2, 1067848353, 18743878860, 31), (2, 898060464873, 15782346000120, 31), (2, 26043753481317, 457688658799442, 31), (2, 1141493067, 19993470784, 33), (2, 35386285077, 620422390266, 33), (2, 34006219958997, 596245910516410, 33), (2, 1054192818728907, 18483623850804672, 33), (2, 32679977380596117, 572992339999740794, 33), (2, 1362427209, 23742246556, 39), (2, 50409806733, 879087918534, 39), (2, 1865162849121, 32526877781720, 39), (2, 69011025417477, 1203495102719602, 39), (2, 2553407940446649, 44529319425421236, 39)] (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 sk_nil)))))))))))))) 3 36822357 624795962 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 36822357 624795962 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 3 625980069 10623566520 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near128 : Good 2 7526644756100613 132298857558701246 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near129 : Good 2 329891496363 5779285312192 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near130 : Good 2 10226636387253 179338447343958 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near131 : Good 2 9827797568150133 172350027182855830 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 2 393741463401 6862901308228 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 2 14568434145837 254107951070442 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near134 : Good 2 539032063395969 9402174792272360 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 2 19944186345650853 347880647916743326 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 2 436308108093 7585311972252 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near137 : Good 2 17888632431813 311178393528338 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near138 : Good 2 733433929704333 12758494737327864 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 2 30070791117877653 523098464833108430 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near140 : Good 3 10641661173 180602666006 19 NB :=
  (good_split (chkN_sound [(2, 7526644756100613, 132298857558701246, 31), (2, 329891496363, 5779285312192, 33), (2, 10226636387253, 179338447343958, 33), (2, 9827797568150133, 172350027182855830, 33), (2, 393741463401, 6862901308228, 39), (2, 14568434145837, 254107951070442, 39), (2, 539032063395969, 9402174792272360, 39), (2, 19944186345650853, 347880647916743326, 39), (2, 436308108093, 7585311972252, 43), (2, 17888632431813, 311178393528338, 43), (2, 733433929704333, 12758494737327864, 43), (2, 30070791117877653, 523098464833108430, 43)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 sk_nil)))))))))))) 3 10641661173 180602666006 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10641661173 180602666006 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near141 : Good 3 3075440078997 52194207108722 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near142 : Good 3 2930499 48843984 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 3 67401477 1125446798 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near144 : Good 3 35655381333 595410200126 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 3 90116794053 1490842536806 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 3 75788223798573 1253798634508826 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near147 : Good 3 2197858490158617 36360160402791120 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near148 : Good 4 127413 2035166 17 NB :=
  (good_split (chkN_sound [(3, 2166021, 36632988, 19), (3, 36822357, 624795962, 19), (3, 625980069, 10623566520, 19), (3, 10641661173, 180602666006, 19), (3, 3075440078997, 52194207108722, 19), (3, 2930499, 48843984, 25), (3, 67401477, 1125446798, 25), (3, 35655381333, 595410200126, 25), (3, 90116794053, 1490842536806, 31), (3, 75788223798573, 1253798634508826, 31), (3, 2197858490158617, 36360160402791120, 31)] (sk_cons near111 (sk_cons near126 (sk_cons near127 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 sk_nil))))))))))) 4 127413 2035166 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 127413 2035166 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near149 : Good 2 13882028589 245009273670 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 2 11674786043349 206297808430140 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 2 338568795257121 5982644611449849 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near152 : Good 2 14839409871 261343225248 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 2 460021706001 8109806958477 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near154 : Good 2 13704506643475791 241607368906946784 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 2 17711553717 310345079982 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near156 : Good 2 655327487529 11490934935123 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 2 24247117038573 425172759575340 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near158 : Good 2 19626316281 343012983138 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near159 : Good 2 804678967521 14071699284447 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near160 : Good 2 32991837668361 576947837638116 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near161 : Good 2 1352665344402801 23654869510138545 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 3 478690641 8166975789 19 NB :=
  (good_split (chkN_sound [(2, 13882028589, 245009273670, 31), (2, 11674786043349, 206297808430140, 31), (2, 338568795257121, 5982644611449849, 31), (2, 14839409871, 261343225248, 33), (2, 460021706001, 8109806958477, 33), (2, 13704506643475791, 241607368906946784, 33), (2, 17711553717, 310345079982, 39), (2, 655327487529, 11490934935123, 39), (2, 24247117038573, 425172759575340, 39), (2, 19626316281, 343012983138, 43), (2, 804678967521, 14071699284447, 43), (2, 32991837668361, 576947837638116, 43), (2, 1352665344402801, 23654869510138545, 43)] (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 sk_nil))))))))))))) 3 478690641 8166975789 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 478690641 8166975789 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near163 : Good 3 138341595249 2360734848507 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 138341595249 2360734848507 19 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 138341595249 2360734848507 35 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 3 876219201 14711197431 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near165 : Good 3 463519957329 7782861901647 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 3 985246909381449 16388939293936797 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near167 : Good 3 1591770609 26416309311 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near168 : Good 3 47420438212719 786994686993312 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 3 1470033584594289 24396835323395199 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near170 : Good 4 1656369 26602527 17 NB :=
  (good_split (chkN_sound [(3, 478690641, 8166975789, 19), (3, 138341595249, 2360734848507, 19), (3, 876219201, 14711197431, 25), (3, 463519957329, 7782861901647, 25), (3, 985246909381449, 16388939293936797, 31), (3, 1591770609, 26416309311, 33), (3, 47420438212719, 786994686993312, 33), (3, 1470033584594289, 24396835323395199, 33)] (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 sk_nil)))))))) 4 1656369 26602527 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1656369 26602527 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near171 : Good 3 495254331 8303477280 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 3 11390849613 191325955660 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near173 : Good 4 21532797 345978220 17 NB :=
  (chkN_sound [(3, 495254331, 8303477280, 25), (3, 11390849613, 191325955660, 25)] (sk_cons near171 (sk_cons near172 sk_nil)) 4 21532797 345978220 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 3 4758748137 80961520122 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near175 : Good 2 1973038841325981 34880111970693780 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 2 2507860268199 44186998537696 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 2 77743668314169 1371177798372879 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near178 : Good 2 2993252578173 52472060763514 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near179 : Good 2 110750345392401 1942847091954321 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near180 : Good 2 4097762779518837 71886723246014180 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 2 3316847451489 57995435580726 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 2 135990745511049 2379193702514069 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near183 : Good 2 5575620565953009 97548322646781132 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near184 : Good 2 3478644888147 60757122989332 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near185 : Good 2 149581730190321 2613937132245579 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near186 : Good 3 80898718329 1380843704303 19 NB :=
  (good_split (chkN_sound [(2, 1973038841325981, 34880111970693780, 31), (2, 2507860268199, 44186998537696, 33), (2, 77743668314169, 1371177798372879, 33), (2, 2993252578173, 52472060763514, 39), (2, 110750345392401, 1942847091954321, 39), (2, 4097762779518837, 71886723246014180, 39), (2, 3316847451489, 57995435580726, 43), (2, 135990745511049, 2379193702514069, 43), (2, 5575620565953009, 97548322646781132, 43), (2, 3478644888147, 60757122989332, 45), (2, 149581730190321, 2613937132245579, 45)] (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 sk_nil))))))))))) 3 80898718329 1380843704303 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 80898718329 1380843704303 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near187 : Good 3 23379729597081 399144792063689 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near188 : Good 3 148081044969 2487317812637 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 3 3405864034287 57212807552880 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near190 : Good 3 8117864469 134935866870 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near191 : Good 3 6827124018429 113615999904540 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near192 : Good 3 197986596534441 3294868495093889 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near193 : Good 3 269009232921 4466377193397 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near194 : Good 3 258517872837081 4292332414445845 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near195 : Good 4 279926361 4497862229 17 NB :=
  (good_split (chkN_sound [(3, 4758748137, 80961520122, 19), (3, 80898718329, 1380843704303, 19), (3, 23379729597081, 399144792063689, 19), (3, 148081044969, 2487317812637, 25), (3, 3405864034287, 57212807552880, 25), (3, 8117864469, 134935866870, 31), (3, 6827124018429, 113615999904540, 31), (3, 197986596534441, 3294868495093889, 31), (3, 269009232921, 4466377193397, 33), (3, 258517872837081, 4292332414445845, 33)] (sk_cons near174 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 sk_nil)))))))))) 4 279926361 4497862229 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 279926361 4497862229 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near196 : Good 2 2954178497220093 51393749601227586 55 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near197 : Good 3 1051683338277 17951012784222 19 NB :=
  (chkN_sound [(2, 2954178497220093, 51393749601227586, 55)] (sk_cons near196 sk_nil) 3 1051683338277 17951012784222 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near198 : Good 4 3639042693 58472354346 17 NB :=
  (chkN_sound [(3, 1051683338277, 17951012784222, 19)] (sk_cons near197 sk_nil) 4 3639042693 58472354346 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near199 : Good 3 13671883397601 233363210823169 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near200 : Good 3 575591021794503 9668990363748240 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near201 : Good 3 1371919095261 22804222556010 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near202 : Good 4 47307555009 760140751867 17 NB :=
  (chkN_sound [(3, 13671883397601, 233363210823169, 19), (3, 575591021794503, 9668990363748240, 25), (3, 1371919095261, 22804222556010, 31)] (sk_cons near199 (sk_cons near200 (sk_cons near201 sk_nil))) 4 47307555009 760140751867 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near203 : Good 4 614998215117 9881829919640 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near204 : Good 2 2778210013293 49792761863040 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near205 : Good 2 52785990252567 946069352851056 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near206 : Good 2 1002933814798773 17975324581623360 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 2 9316056321 165058879104 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near208 : Good 2 214269295383 3803231672688 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 2 4928193793809 87481205925120 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near210 : Good 2 113348457257607 2012074613731056 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near211 : Good 2 11746331883 206323598880 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near212 : Good 2 9878665113603 173724470256960 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near213 : Good 2 286481288294487 5038016514905136 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near214 : Good 3 405045927 6877453296 19 NB :=
  (good_split (chkN_sound [(2, 2778210013293, 49792761863040, 21), (2, 52785990252567, 946069352851056, 21), (2, 1002933814798773, 17975324581623360, 21), (2, 9316056321, 165058879104, 25), (2, 214269295383, 3803231672688, 25), (2, 4928193793809, 87481205925120, 25), (2, 113348457257607, 2012074613731056, 25), (2, 11746331883, 206323598880, 31), (2, 9878665113603, 173724470256960, 31), (2, 286481288294487, 5038016514905136, 31)] (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 sk_nil)))))))))) 3 405045927 6877453296 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 405045927 6877453296 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near215 : Good 2 802902693841677 14393027623739520 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near216 : Good 2 61923826365687 1099356944188944 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near217 : Good 2 1424248006410801 25287197703586560 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 2 3394689914187 59639617225440 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near219 : Good 2 2854934217831267 50216557703820480 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 2 3628806459993 63615591707136 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near221 : Good 2 112493000259783 1974071330162064 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near222 : Good 2 4331156097411 75543515152224 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near223 : Good 2 160252775604207 2797098047873136 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near224 : Good 2 5929352697355659 103494615758546880 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near225 : Good 3 117058272903 1987987240848 19 NB :=
  (good_split (chkN_sound [(2, 802902693841677, 14393027623739520, 21), (2, 61923826365687, 1099356944188944, 25), (2, 1424248006410801, 25287197703586560, 25), (2, 3394689914187, 59639617225440, 31), (2, 2854934217831267, 50216557703820480, 31), (2, 3628806459993, 63615591707136, 33), (2, 112493000259783, 1974071330162064, 33), (2, 4331156097411, 75543515152224, 39), (2, 160252775604207, 2797098047873136, 39), (2, 5929352697355659, 103494615758546880, 39)] (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 sk_nil)))))))))) 3 117058272903 1987987240848 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 117058272903 1987987240848 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near226 : Good 3 33829840868967 574528715843376 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near227 : Good 2 25590773637 444906262080 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near228 : Good 2 23633616860015877 410894068604550720 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near229 : Good 2 36455534973 630395881920 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near230 : Good 2 44763881877 771977330880 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near231 : Good 2 1835319156957 31651518608640 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near232 : Good 2 75248085435237 1297712710996800 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near233 : Good 3 26629317 448042560 21 NB :=
  (chkN_sound [(2, 25590773637, 444906262080, 33), (2, 23633616860015877, 410894068604550720, 33), (2, 36455534973, 630395881920, 39), (2, 44763881877, 771977330880, 43), (2, 1835319156957, 31651518608640, 43), (2, 75248085435237, 1297712710996800, 43)] (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 sk_nil)))))) 3 26629317 448042560 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near234 : Good 3 9613183437 162191406720 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near235 : Good 3 182650485303 3081659129808 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near236 : Good 3 741416247 12388376784 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near237 : Good 3 17052573681 284955068160 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near238 : Good 3 392209194663 6553988969808 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near239 : Good 3 34182232227 565877753280 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near240 : Good 3 991284734583 16410477247248 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 3 833670461784303 13801212036999408 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 4 1401543 22402128 17 NB :=
  (good_split (chkN_sound [(3, 405045927, 6877453296, 19), (3, 117058272903, 1987987240848, 19), (3, 33829840868967, 574528715843376, 19), (3, 26629317, 448042560, 21), (3, 9613183437, 162191406720, 21), (3, 182650485303, 3081659129808, 21), (3, 741416247, 12388376784, 25), (3, 17052573681, 284955068160, 25), (3, 392209194663, 6553988969808, 25), (3, 34182232227, 565877753280, 31), (3, 991284734583, 16410477247248, 31), (3, 833670461784303, 13801212036999408, 31)] (sk_cons near214 (sk_cons near225 (sk_cons near226 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 sk_nil)))))))))))) 4 1401543 22402128 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1401543 22402128 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near243 : Good 2 100046343969 1797962790240 21 NB :=
  (good_split (chkN_sound [] sk_nil 2 100046343969 1797962790240 21 1021 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 100046343969 1797962790240 1021 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near244 : Good 3 5265597051 89898139512 19 NB :=
  (chkN_sound [(2, 100046343969, 1797962790240, 21)] (sk_cons near243 sk_nil) 3 5265597051 89898139512 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near245 : Good 2 28913393407041 519716664393120 21 NB :=
  (good_split (chkN_sound [] sk_nil 2 28913393407041 519716664393120 21 1285 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28913393407041 519716664393120 1285 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near246 : Good 3 1521757547739 25985833219656 19 NB :=
  (chkN_sound [(2, 28913393407041, 519716664393120, 21)] (sk_cons near245 sk_nil) 3 1521757547739 25985833219656 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near247 : Good 3 2374456308939 40281687196776 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near248 : Good 3 9638411211 161933782248 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 4 18220059 292827816 17 NB :=
  (good_split (chkN_sound [(3, 5265597051, 89898139512, 19), (3, 1521757547739, 25985833219656, 19), (3, 2374456308939, 40281687196776, 21), (3, 9638411211, 161933782248, 25)] (sk_cons near244 (sk_cons near246 (sk_cons near247 (sk_cons near248 sk_nil)))) 4 18220059 292827816 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 18220059 292827816 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near250 : Good 2 7565096037213 131236146249600 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near251 : Good 2 310168937525733 5380758163468800 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 2 12716926438555053 220611160869456000 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near253 : Good 2 8321155605477 144184576233600 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near254 : Good 2 15385816714526973 266600632814275200 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near255 : Good 3 4500354573 76167235200 21 NB :=
  (chkN_sound [(2, 7565096037213, 131236146249600, 43), (2, 310168937525733, 5380758163468800, 43), (2, 12716926438555053, 220611160869456000, 43), (2, 8321155605477, 144184576233600, 45), (2, 15385816714526973, 266600632814275200, 45)] (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 sk_nil))))) 3 4500354573 76167235200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near256 : Good 3 1624628000853 27572539142400 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near257 : Good 3 125299345743 2106024053280 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near258 : Good 3 6868962243 114250852800 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near259 : Good 3 5776797246363 96199218057600 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near260 : Good 3 167527120144527 2789781132032160 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near261 : Good 4 236860767 3808361760 17 NB :=
  (chkN_sound [(3, 4500354573, 76167235200, 21), (3, 1624628000853, 27572539142400, 21), (3, 125299345743, 2106024053280, 25), (3, 6868962243, 114250852800, 31), (3, 5776797246363, 96199218057600, 31), (3, 167527120144527, 2789781132032160, 31)] (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 sk_nil)))))) 4 236860767 3808361760 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near262 : Good 2 16907832130761 303993260616480 21 NB :=
  (good_split (chkN_sound [] sk_nil 2 16907832130761 303993260616480 21 1251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 16907832130761 303993260616480 1251 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near263 : Good 2 36485321966379 638385847294608 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 2 1645399032093531 28772962117349832 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near265 : Good 2 41824637376093 729583825479552 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near266 : Good 2 1965757956676371 34305639460569768 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near267 : Good 2 2499689497647771 43516635257249112 55 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near268 : Good 3 889885901619 15199663030824 19 NB :=
  (chkN_sound [(2, 16907832130761, 303993260616480, 21), (2, 36485321966379, 638385847294608, 43), (2, 1645399032093531, 28772962117349832, 45), (2, 41824637376093, 729583825479552, 49), (2, 1965757956676371, 34305639460569768, 49), (2, 2499689497647771, 43516635257249112, 55)] (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil)))))) 3 889885901619 15199663030824 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near269 : Good 3 58504609449 990206060640 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near270 : Good 3 401283116210691 6810686795384952 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 3 70821369333 1188247272768 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near272 : Good 3 1628891494659 27379197576696 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near273 : Good 3 37464504377157 629771054567040 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near274 : Good 3 861683600674611 14484783765344952 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near275 : Good 4 3079189971 49510303032 17 NB :=
  (good_split (chkN_sound [(3, 889885901619, 15199663030824, 19), (3, 58504609449, 990206060640, 21), (3, 401283116210691, 6810686795384952, 21), (3, 70821369333, 1188247272768, 25), (3, 1628891494659, 27379197576696, 25), (3, 37464504377157, 629771054567040, 25), (3, 861683600674611, 14484783765344952, 25)] (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil))))))) 4 3079189971 49510303032 17 27 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3079189971 49510303032 27 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near276 : Good 3 11568516721047 197596110647376 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near277 : Good 4 40029469623 643635539568 17 NB :=
  (chkN_sound [(3, 11568516721047, 197596110647376, 19)] (sk_cons near276 sk_nil) 4 40029469623 643635539568 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 4 520383105099 8367263614536 17 NB :=
  (good_split (chkN_sound [] sk_nil 4 520383105099 8367263614536 17 23 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 520383105099 8367263614536 23 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near279 : Good 4 6764980366287 108774428589120 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near280 : Good 2 38798510163647949 686520646926066540 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near281 : Good 3 262088541 4435896780 19 NB :=
  (good_split (chkN_sound [(2, 38798510163647949, 686520646926066540, 25)] (sk_cons near280 sk_nil) 3 262088541 4435896780 19 29 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 262088541 4435896780 29 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 2 1608437376117 28825196592570 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near283 : Good 2 580645892778237 10407409103597170 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near284 : Good 2 102476619531 1815760415280 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near285 : Good 2 2356962249213 41838146235410 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near286 : Good 2 54210131731899 962353020098400 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near287 : Good 2 1246833029833677 22134195118947170 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near288 : Good 2 129209650713 2269700519100 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near289 : Good 2 108665316249633 1911087837082200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near290 : Good 2 3151294171239357 55421622932067770 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near291 : Good 2 138120661107 2421013887040 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near292 : Good 2 4281740494317 75127087182210 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 2 4114752615038637 72199551795990850 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 3 4455505197 75656683970 19 NB :=
  (good_split (chkN_sound [(2, 1608437376117, 28825196592570, 21), (2, 580645892778237, 10407409103597170, 21), (2, 102476619531, 1815760415280, 25), (2, 2356962249213, 41838146235410, 25), (2, 54210131731899, 962353020098400, 25), (2, 1246833029833677, 22134195118947170, 25), (2, 129209650713, 2269700519100, 31), (2, 108665316249633, 1911087837082200, 31), (2, 3151294171239357, 55421622932067770, 31), (2, 138120661107, 2421013887040, 33), (2, 4281740494317, 75127087182210, 33), (2, 4114752615038637, 72199551795990850, 33)] (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 sk_nil)))))))))))) 3 4455505197 75656683970 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4455505197 75656683970 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near295 : Good 2 3836639980641897 66970508046372000 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near296 : Good 2 127324972014669 2216484544062600 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near297 : Good 2 167317586662941 2903427519413400 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 3 75743588349 1286410066200 19 NB :=
  (good_split (chkN_sound [(2, 3836639980641897, 66970508046372000, 39), (2, 127324972014669, 2216484544062600, 43), (2, 167317586662941, 2903427519413400, 49)] (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil))) 3 75743588349 1286410066200 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 75743588349 1286410066200 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near299 : Good 2 29615743044459 524861221538640 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near300 : Good 2 15666728070518811 278176447415479200 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near301 : Good 2 37341589056057 656076526923300 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near302 : Good 2 39916871059923 699814962051520 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near303 : Good 2 1237423002857613 21716133041161230 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near304 : Good 3 1287641001933 21869217564110 19 NB :=
  (good_split (chkN_sound [(2, 29615743044459, 524861221538640, 25), (2, 15666728070518811, 278176447415479200, 25), (2, 37341589056057, 656076526923300, 31), (2, 39916871059923, 699814962051520, 33), (2, 1237423002857613, 21716133041161230, 33)] (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 sk_nil))))) 3 1287641001933 21869217564110 19 37 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1287641001933 21869217564110 37 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near305 : Good 2 207178509527847 3610529181242200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near306 : Good 2 9080597097 157720774400 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near307 : Good 2 281498510007 4894272780600 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near308 : Good 2 401010884703 6934785299400 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near309 : Good 2 12009821967 207008516400 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near310 : Good 2 492402700647 8492277946600 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near311 : Good 2 20188510726527 348188324584800 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near312 : Good 2 827728939787607 14275726236751000 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near313 : Good 2 33936886531291887 585304780635565200 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near314 : Good 2 541613678463 9330169560600 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near315 : Good 2 23289388173909 401202219880000 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near316 : Good 2 1001443691478087 17251700383614200 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near317 : Good 3 292922487 4928774200 21 NB :=
  (chkN_sound [(2, 207178509527847, 3610529181242200, 31), (2, 9080597097, 157720774400, 33), (2, 281498510007, 4894272780600, 33), (2, 401010884703, 6934785299400, 39), (2, 12009821967, 207008516400, 43), (2, 492402700647, 8492277946600, 43), (2, 20188510726527, 348188324584800, 43), (2, 827728939787607, 14275726236751000, 43), (2, 33936886531291887, 585304780635565200, 43), (2, 541613678463, 9330169560600, 45), (2, 23289388173909, 401202219880000, 45), (2, 1001443691478087, 17251700383614200, 45)] (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 sk_nil)))))))))))) 3 292922487 4928774200 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near318 : Good 3 5565527253 93893148510 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near319 : Good 3 105745017807 1784216260400 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near320 : Good 3 2009155338333 33900355386310 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near321 : Good 3 354590379 5914529040 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near322 : Good 3 8155578717 136280606630 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near323 : Good 3 187578310491 3134700391200 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near324 : Good 3 4314301141293 72098355436310 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near325 : Good 4 15416973 246438710 17 NB :=
  (good_split (chkN_sound [(3, 262088541, 4435896780, 19), (3, 4455505197, 75656683970, 19), (3, 75743588349, 1286410066200, 19), (3, 1287641001933, 21869217564110, 19), (3, 292922487, 4928774200, 21), (3, 5565527253, 93893148510, 21), (3, 105745017807, 1784216260400, 21), (3, 2009155338333, 33900355386310, 21), (3, 354590379, 5914529040, 25), (3, 8155578717, 136280606630, 25), (3, 187578310491, 3134700391200, 25), (3, 4314301141293, 72098355436310, 25)] (sk_cons near281 (sk_cons near294 (sk_cons near298 (sk_cons near304 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 sk_nil)))))))))))) 4 15416973 246438710 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 15416973 246438710 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near326 : Good 2 1100509783659 19778818809300 21 NB :=
  (good_split (chkN_sound [] sk_nil 2 1100509783659 19778818809300 21 1117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1100509783659 19778818809300 1117 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near327 : Good 2 1795568594391 31646110094880 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near328 : Good 2 2143097999757 37579755737670 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near329 : Good 2 79294625991009 1391439903234255 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near330 : Good 2 2933901161667333 51484265360607900 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near331 : Good 2 2374784270001 41535519499530 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 2 97366155070041 1703945240421195 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near333 : Good 2 107096978420289 1872065200300245 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near334 : Good 2 2722313675367 47469165142320 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near335 : Good 2 127948742742249 2232039702629505 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near336 : Good 3 57921567561 988940940465 19 NB :=
  (good_split (chkN_sound [(2, 1100509783659, 19778818809300, 21), (2, 1795568594391, 31646110094880, 33), (2, 2143097999757, 37579755737670, 39), (2, 79294625991009, 1391439903234255, 39), (2, 2933901161667333, 51484265360607900, 39), (2, 2374784270001, 41535519499530, 43), (2, 97366155070041, 1703945240421195, 43), (2, 107096978420289, 1872065200300245, 45), (2, 2722313675367, 47469165142320, 49), (2, 127948742742249, 2232039702629505, 49)] (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 sk_nil)))))))))) 3 57921567561 988940940465 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 57921567561 988940940465 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near337 : Good 3 16739333025129 285861915302295 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near338 : Good 2 6401235108411 111006204587700 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near339 : Good 2 10760476217238891 186604135808959500 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near340 : Good 2 7040977820019 121958644970700 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near341 : Good 2 13018767989215131 225504369300099900 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near342 : Good 3 3807992331 64426119900 21 NB :=
  (chkN_sound [(2, 6401235108411, 111006204587700, 43), (2, 10760476217238891, 186604135808959500, 43), (2, 7040977820019, 121958644970700, 45), (2, 13018767989215131, 225504369300099900, 45)] (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 sk_nil)))) 3 3807992331 64426119900 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near343 : Good 3 1374685231491 23322255403800 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near344 : Good 3 106022523321 1781382215235 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near345 : Good 3 56085914836809 942428503203195 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near346 : Good 3 4888059208461 81370189433700 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near347 : Good 3 141753717045369 2359738714883295 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near348 : Good 4 200420649 3221305995 17 NB :=
  (chkN_sound [(3, 57921567561, 988940940465, 19), (3, 16739333025129, 285861915302295, 19), (3, 3807992331, 64426119900, 21), (3, 1374685231491, 23322255403800, 21), (3, 106022523321, 1781382215235, 25), (3, 56085914836809, 942428503203195, 25), (3, 4888059208461, 81370189433700, 31), (3, 141753717045369, 2359738714883295, 31)] (sk_cons near336 (sk_cons near337 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 sk_nil)))))))) 4 200420649 3221305995 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near349 : Good 2 47573248191183 832026372702000 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near350 : Good 3 49503900303 837891614000 21 NB :=
  (good_split (chkN_sound [(2, 47573248191183, 832026372702000, 33)] (sk_cons near349 sk_nil) 3 49503900303 837891614000 21 37 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 49503900303 837891614000 37 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near351 : Good 3 940574105757 15961835246700 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near352 : Good 3 17870908009383 303316764268000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near353 : Good 3 1378292803173 23167703127100 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near354 : Good 3 75558584673 1256837421000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near355 : Good 3 63544769709993 1058257108482000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near356 : Good 3 80769521547 1340626582400 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near357 : Good 3 2503855167957 41601318635100 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near358 : Good 3 2406204816406677 39980207834913500 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near359 : Good 4 2605468437 41894580700 17 NB :=
  (good_split (chkN_sound [(3, 49503900303, 837891614000, 21), (3, 940574105757, 15961835246700, 21), (3, 17870908009383, 303316764268000, 21), (3, 1378292803173, 23167703127100, 25), (3, 75558584673, 1256837421000, 31), (3, 63544769709993, 1058257108482000, 31), (3, 80769521547, 1340626582400, 33), (3, 2503855167957, 41601318635100, 33), (3, 2406204816406677, 39980207834913500, 33)] (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 sk_nil))))))))) 4 2605468437 41894580700 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2605468437 41894580700 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near360 : Good 3 575808524577 9803648733570 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near361 : Good 2 9406983866014449 166036228893197115 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near362 : Good 2 362183561958933 6353853673657090 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near363 : Good 2 13400791792480521 235259792600934885 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near364 : Good 2 401338541630169 7022680376147310 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near365 : Good 2 16454880206836929 288097102097662265 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near366 : Good 2 18099389353028841 316522236953496615 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near367 : Good 2 460071011137023 8025920429882640 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near368 : Good 2 21623337523440081 377385466880106635 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near369 : Good 2 27496584474125481 478712712307374965 55 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near370 : Good 3 9788744917809 167206675622555 19 NB :=
  (good_split (chkN_sound [(2, 9406983866014449, 166036228893197115, 33), (2, 362183561958933, 6353853673657090, 39), (2, 13400791792480521, 235259792600934885, 39), (2, 401338541630169, 7022680376147310, 43), (2, 16454880206836929, 288097102097662265, 43), (2, 18099389353028841, 316522236953496615, 45), (2, 460071011137023, 8025920429882640, 49), (2, 21623337523440081, 377385466880106635, 49), (2, 27496584474125481, 478712712307374965, 55)] (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 sk_nil))))))))) 3 9788744917809 167206675622555 19 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9788744917809 167206675622555 55 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near371 : Good 3 643550703939 10892943037300 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near372 : Good 3 12227463374841 207510564860565 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near373 : Good 3 17917806441249 301189874981345 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near374 : Good 3 982261600749 16339414555950 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near375 : Good 4 33871089681 544647151865 17 NB :=
  (chkN_sound [(3, 575808524577, 9803648733570, 19), (3, 9788744917809, 167206675622555, 19), (3, 643550703939, 10892943037300, 21), (3, 12227463374841, 207510564860565, 21), (3, 17917806441249, 301189874981345, 25), (3, 982261600749, 16339414555950, 31)] (sk_cons near360 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 sk_nil)))))) 4 33871089681 544647151865 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near376 : Good 3 158957023872933 2697644049840810 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near377 : Good 3 10127455814619 169930333848240 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near378 : Good 3 232931483736237 3915478109086530 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near379 : Good 3 13650049141443 226573778464320 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near380 : Good 3 423151523384733 7030867562970930 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near381 : Good 4 440324165853 7080430577010 17 NB :=
  (good_split (chkN_sound [(3, 158957023872933, 2697644049840810, 21), (3, 10127455814619, 169930333848240, 25), (3, 232931483736237, 3915478109086530, 25), (3, 13650049141443, 226573778464320, 33), (3, 423151523384733, 7030867562970930, 33)] (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 sk_nil))))) 4 440324165853 7080430577010 17 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 440324165853 7080430577010 35 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near382 : Good 4 5724214156089 92045615103895 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near383 : Good 4 169586703 2710841112 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 3 31712713461 536746815612 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near385 : Good 2 12399670963251 219708363190512 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near386 : Good 2 285192432154773 5062446868514714 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near387 : Good 2 15634367736273 274635453988140 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near388 : Good 2 13148503266205593 231243052258013880 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near389 : Good 3 539116128837 9154515132938 19 NB :=
  (good_split (chkN_sound [(2, 12399670963251, 219708363190512, 25), (2, 285192432154773, 5062446868514714, 25), (2, 15634367736273, 274635453988140, 31), (2, 13148503266205593, 231243052258013880, 31)] (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 sk_nil)))) 3 539116128837 9154515132938 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 539116128837 9154515132938 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near390 : Good 3 155804561233893 2646191620234694 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near391 : Good 3 35443620927 596385350680 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near392 : Good 3 673428797613 11361140930454 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near393 : Good 3 243107795938293 4101968261244574 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near394 : Good 3 42905435859 715662420816 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near395 : Good 3 986825024757 16490054946302 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near396 : Good 3 22696975569411 379301083032480 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near397 : Good 3 522030438096453 8723954729014574 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near398 : Good 4 1865453733 29819267534 17 NB :=
  (good_split (chkN_sound [(3, 31712713461, 536746815612, 19), (3, 539116128837, 9154515132938, 19), (3, 155804561233893, 2646191620234694, 19), (3, 35443620927, 596385350680, 21), (3, 673428797613, 11361140930454, 21), (3, 243107795938293, 4101968261244574, 21), (3, 42905435859, 715662420816, 25), (3, 986825024757, 16490054946302, 25), (3, 22696975569411, 379301083032480, 25), (3, 522030438096453, 8723954729014574, 25)] (sk_cons near384 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 sk_nil)))))))))) 4 1865453733 29819267534 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1865453733 29819267534 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near399 : Good 2 133161683822739 2393251813325220 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near400 : Good 3 7008509674881 119662590666261 19 NB :=
  (chkN_sound [(2, 133161683822739, 2393251813325220, 21)] (sk_cons near399 sk_nil) 3 7008509674881 119662590666261 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near401 : Good 3 460767072051 7795608512460 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near402 : Good 4 24250898529 389780425623 17 NB :=
  (chkN_sound [(3, 7008509674881, 119662590666261, 19), (3, 460767072051, 7795608512460, 21)] (sk_cons near400 (sk_cons near401 sk_nil)) 4 24250898529 389780425623 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near403 : Good 3 5989971936663 101385509615600 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near404 : Good 4 315261680877 5069275480780 17 NB :=
  (chkN_sound [(3, 5989971936663, 101385509615600, 21)] (sk_cons near403 sk_nil) 4 315261680877 5069275480780 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near405 : Good 4 4098401851401 65902711197821 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near406 : Good 2 278723038608729 4833584215681536 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near407 : Good 2 13099982814610263 227279157808192224 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near408 : Good 3 5930277417207 100699671160032 19 NB :=
  (chkN_sound [(2, 278723038608729, 4833584215681536, 49), (2, 13099982814610263, 227279157808192224, 49)] (sk_cons near406 (sk_cons near407 sk_nil)) 3 5930277417207 100699671160032 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near409 : Good 3 389879830197 6560239163520 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near410 : Good 4 20519991063 328011958176 17 NB :=
  (chkN_sound [(3, 5930277417207, 100699671160032, 19), (3, 389879830197, 6560239163520, 21)] (sk_cons near408 (sk_cons near409 sk_nil)) 4 20519991063 328011958176 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near411 : Good 4 266759883819 4287584881872 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near412 : Good 4 3467878489647 55762032889920 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 4 225719901693 3608131555238 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 4 2934358722009 47163433900611 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near415 : Good 4 2482918918623 39689447122920 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near416 : Good 4 27312108104853 436583918367422 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near417 : Good 2 24866127639639 442150980364800 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near418 : Good 2 472456425153141 8400868796100480 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near419 : Good 2 230976603 4060062720 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near420 : Good 2 5312461869 93550611840 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near421 : Good 2 122186622987 2151833241600 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near422 : Good 2 2810292328701 49492333726080 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near423 : Good 2 1486644641882829 26181448601159040 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near424 : Good 2 291231369 5075078400 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near425 : Good 2 244925581329 4273216012800 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near426 : Good 2 7102841858541 123923433540480 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near427 : Good 3 10042461 169169280 19 NB :=
  (good_split (chkN_sound [(2, 24866127639639, 442150980364800, 21), (2, 472456425153141, 8400868796100480, 21), (2, 230976603, 4060062720, 25), (2, 5312461869, 93550611840, 25), (2, 122186622987, 2151833241600, 25), (2, 2810292328701, 49492333726080, 25), (2, 1486644641882829, 26181448601159040, 25), (2, 291231369, 5075078400, 31), (2, 244925581329, 4273216012800, 31), (2, 7102841858541, 123923433540480, 31)] (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 sk_nil)))))))))) 3 10042461 169169280 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10042461 169169280 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near428 : Good 2 1535301480141 27041611873920 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 2 35311934043243 622005972940800 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near430 : Good 2 84165865641 1466995219200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near431 : Good 2 70783493004081 1235209974566400 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near432 : Good 2 2052721297118349 35821138162266240 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near433 : Good 2 89970408099 1564794900480 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near434 : Good 2 2789082651069 48557541755520 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near435 : Good 2 83089561257996579 1446626283980451840 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near436 : Good 3 2902271229 48899840640 19 NB :=
  (good_split (chkN_sound [(2, 1535301480141, 27041611873920, 25), (2, 35311934043243, 622005972940800, 25), (2, 84165865641, 1466995219200, 31), (2, 70783493004081, 1235209974566400, 31), (2, 2052721297118349, 35821138162266240, 31), (2, 89970408099, 1564794900480, 33), (2, 2789082651069, 48557541755520, 33), (2, 83089561257996579, 1446626283980451840, 33)] (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 sk_nil)))))))) 3 2902271229 48899840640 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2902271229 48899840640 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near437 : Good 3 838756385181 14132063863680 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near438 : Good 3 660231 11020800 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near439 : Good 3 238343391 3989529600 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near440 : Good 3 4528524429 75801613440 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near441 : Good 3 31061149058511 519923476531200 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near442 : Good 3 799227 13224960 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near443 : Good 3 18382221 304725120 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near444 : Good 3 9724194909 161212813440 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near445 : Good 3 5144099106861 85281591534720 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near446 : Good 3 118314279457803 1961476605849600 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near447 : Good 3 2721228427529469 45113961935091840 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near448 : Good 4 34749 551040 17 NB :=
  (good_split (chkN_sound [(3, 10042461, 169169280, 19), (3, 2902271229, 48899840640, 19), (3, 838756385181, 14132063863680, 19), (3, 660231, 11020800, 21), (3, 238343391, 3989529600, 21), (3, 4528524429, 75801613440, 21), (3, 31061149058511, 519923476531200, 21), (3, 799227, 13224960, 25), (3, 18382221, 304725120, 25), (3, 9724194909, 161212813440, 25), (3, 5144099106861, 85281591534720, 25), (3, 118314279457803, 1961476605849600, 25), (3, 2721228427529469, 45113961935091840, 25)] (sk_cons near427 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 sk_nil))))))))))))) 4 34749 551040 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 34749 551040 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near449 : Good 2 36533800273113 646935505133760 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near450 : Good 2 19326380344476777 342228935286578880 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near451 : Good 3 130551993 2211284160 19 NB :=
  (good_split (chkN_sound [(2, 36533800273113, 646935505133760, 25), (2, 19326380344476777, 342228935286578880, 25)] (sk_cons near449 (sk_cons near450 sk_nil)) 3 130551993 2211284160 19 29 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 130551993 2211284160 29 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near452 : Good 3 37729525977 639190774080 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near453 : Good 3 58870817577 990835375680 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near454 : Good 3 21252365145297 357691714678080 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near455 : Good 3 238968873 3983192640 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near456 : Good 3 126414533817 2107281775680 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near457 : Good 4 451737 7202880 17 NB :=
  (good_split (chkN_sound [(3, 130551993, 2211284160, 19), (3, 37729525977, 639190774080, 19), (3, 58870817577, 990835375680, 21), (3, 21252365145297, 357691714678080, 21), (3, 238968873, 3983192640, 25), (3, 126414533817, 2107281775680, 25)] (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 sk_nil)))))) 4 451737 7202880 17 29 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 451737 7202880 29 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near458 : Good 3 111579039 1873536000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near459 : Good 3 40280033079 678220032000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near460 : Good 3 135069363 2248243200 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near461 : Good 3 3106595349 51803270400 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near462 : Good 3 71451693027 1191568896000 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near463 : Good 3 1643388939621 27406178284800 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near464 : Good 3 170304849 2810304000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near465 : Good 3 143226378009 2366275968000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near466 : Good 3 4153564962261 68622096748800 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near467 : Good 3 182050011 2997657600 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near468 : Good 3 5643550341 93021062400 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near469 : Good 3 168127008208731 2771283491020800 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near470 : Good 4 5872581 93676800 17 NB :=
  (good_split (chkN_sound [(3, 111579039, 1873536000, 21), (3, 40280033079, 678220032000, 21), (3, 135069363, 2248243200, 25), (3, 3106595349, 51803270400, 25), (3, 71451693027, 1191568896000, 25), (3, 1643388939621, 27406178284800, 25), (3, 170304849, 2810304000, 31), (3, 143226378009, 2366275968000, 31), (3, 4153564962261, 68622096748800, 31), (3, 182050011, 2997657600, 33), (3, 5643550341, 93021062400, 33), (3, 168127008208731, 2771283491020800, 33)] (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 sk_nil)))))))))))) 4 5872581 93676800 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 5872581 93676800 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near471 : Good 2 2875309601278257 51430782891731520 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near472 : Good 2 507455596791 8973028615680 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near473 : Good 2 11671478726193 206753534352960 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near474 : Good 2 6174212246156097 109381592701331520 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near475 : Good 2 639835317693 11216285769600 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near476 : Good 2 538101502179813 9444112618003200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near477 : Good 2 15604943563214577 273879639798285120 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near478 : Good 2 683961891327 11964038154240 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near479 : Good 2 21202818631137 371259058973760 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near480 : Good 2 816341612229 14207295308160 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near481 : Good 2 30204639652473 526043802594240 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near482 : Good 2 1117571667141501 19463994572179200 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near483 : Good 3 22063286817 373876192320 19 NB :=
  (good_split (chkN_sound [(2, 2875309601278257, 51430782891731520, 21), (2, 507455596791, 8973028615680, 25), (2, 11671478726193, 206753534352960, 25), (2, 6174212246156097, 109381592701331520, 25), (2, 639835317693, 11216285769600, 31), (2, 538101502179813, 9444112618003200, 31), (2, 15604943563214577, 273879639798285120, 31), (2, 683961891327, 11964038154240, 33), (2, 21202818631137, 371259058973760, 33), (2, 816341612229, 14207295308160, 39), (2, 30204639652473, 526043802594240, 39), (2, 1117571667141501, 19463994572179200, 39)] (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 sk_nil)))))))))))) 3 22063286817 373876192320 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22063286817 373876192320 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near484 : Good 3 6376289890113 108072140660160 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near485 : Good 3 1450527507 24356755200 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near486 : Good 3 9949168170513 167526980103360 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near487 : Good 3 40385739537 673464281280 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near488 : Good 3 21364056215073 356291832903360 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near489 : Good 3 53996344509393 892116090548160 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near490 : Good 4 76343553 1217837760 17 NB :=
  (chkN_sound [(3, 22063286817, 373876192320, 19), (3, 6376289890113, 108072140660160, 19), (3, 1450527507, 24356755200, 21), (3, 9949168170513, 167526980103360, 21), (3, 40385739537, 673464281280, 25), (3, 21364056215073, 356291832903360, 25), (3, 53996344509393, 892116090548160, 31)] (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 sk_nil))))))) 4 76343553 1217837760 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near491 : Good 3 286822728621 4860402583680 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near492 : Good 4 992466189 15831930240 17 NB :=
  (chkN_sound [(3, 286822728621, 4860402583680, 19)] (sk_cons near491 sk_nil) 4 992466189 15831930240 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near493 : Good 3 3728695472073 63185245671360 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near494 : Good 3 6825189981753 113815768261440 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near495 : Good 4 12902060457 205815132480 17 NB :=
  (chkN_sound [(3, 3728695472073, 63185245671360, 19), (3, 6825189981753, 113815768261440, 25)] (sk_cons near493 (sk_cons near494 sk_nil)) 4 12902060457 205815132480 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near496 : Good 4 167726785941 2675596761600 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near497 : Good 3 6498063 109932480 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near498 : Good 2 3203545059 56248785600 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near499 : Good 2 2694181394619 47361477475200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near500 : Good 2 78131260443951 1373484721740320 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near501 : Good 2 3424479201 59998704640 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near502 : Good 2 106158855231 1861834803360 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near503 : Good 2 102018659876991 1789283244733600 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near504 : Good 2 3162578456186721 55467782461701120 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near505 : Good 2 4087281627 71248461760 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near506 : Good 2 151229420199 2638068044640 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near507 : Good 2 5595488547363 97610392611200 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near508 : Good 2 207033076252431 3611586401573920 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near509 : Good 2 7660223821339947 133628698733194560 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near510 : Good 3 110467071 1874959520 19 NB :=
  (good_split (chkN_sound [(2, 3203545059, 56248785600, 31), (2, 2694181394619, 47361477475200, 31), (2, 78131260443951, 1373484721740320, 31), (2, 3424479201, 59998704640, 33), (2, 106158855231, 1861834803360, 33), (2, 102018659876991, 1789283244733600, 33), (2, 3162578456186721, 55467782461701120, 33), (2, 4087281627, 71248461760, 39), (2, 151229420199, 2638068044640, 39), (2, 5595488547363, 97610392611200, 39), (2, 207033076252431, 3611586401573920, 39), (2, 7660223821339947, 133628698733194560, 39)] (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 sk_nil)))))))))))) 3 110467071 1874959520 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 110467071 1874959520 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near511 : Good 2 989674489089 17343143480320 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near512 : Good 2 1181224390203 20594982882880 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near513 : Good 2 43705302437511 762556339900320 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near514 : Good 2 1617096190187907 28215126549545600 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near515 : Good 2 1372774291317 23846822285440 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near516 : Good 2 59029294526631 1025955331507680 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near517 : Good 2 2538259664645133 44116621228064000 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near518 : Good 2 1500474225393 26014715220480 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near519 : Good 2 70522288593471 1223233588596320 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near520 : Good 3 31924983519 541973233760 19 NB :=
  (good_split (chkN_sound [(2, 989674489089, 17343143480320, 33), (2, 1181224390203, 20594982882880, 39), (2, 43705302437511, 762556339900320, 39), (2, 1617096190187907, 28215126549545600, 39), (2, 1372774291317, 23846822285440, 45), (2, 59029294526631, 1025955331507680, 45), (2, 2538259664645133, 44116621228064000, 45), (2, 1500474225393, 26014715220480, 49), (2, 70522288593471, 1223233588596320, 49)] (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 sk_nil))))))))) 3 31924983519 541973233760 19 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 31924983519 541973233760 51 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near521 : Good 3 9226320236991 156630374489120 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near522 : Good 3 202204431 3377370080 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near523 : Good 3 4650701913 77685619200 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near524 : Good 3 106966143999 1786775348960 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near525 : Good 3 1301457074035833 21739699048166400 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near526 : Good 4 382239 6107360 17 NB :=
  (good_split (chkN_sound [(3, 6498063, 109932480, 19), (3, 110467071, 1874959520, 19), (3, 31924983519, 541973233760, 19), (3, 9226320236991, 156630374489120, 19), (3, 202204431, 3377370080, 25), (3, 4650701913, 77685619200, 25), (3, 106966143999, 1786775348960, 25), (3, 1301457074035833, 21739699048166400, 25)] (sk_cons near497 (sk_cons near510 (sk_cons near520 (sk_cons near521 (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 sk_nil)))))))) 4 382239 6107360 17 29 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 382239 6107360 29 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near527 : Good 2 41646085767 735251983200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near528 : Good 2 35024358130047 619082169854400 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near529 : Good 2 1015706385771363 17953407434177040 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near530 : Good 2 44518229613 784268782080 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near531 : Good 2 1380065118003 24336840643920 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near532 : Good 3 1436071923 24508399440 19 NB :=
  (good_split (chkN_sound [(2, 41646085767, 735251983200, 31), (2, 35024358130047, 619082169854400, 31), (2, 1015706385771363, 17953407434177040, 31), (2, 44518229613, 784268782080, 33), (2, 1380065118003, 24336840643920, 33)] (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 sk_nil))))) 3 1436071923 24508399440 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1436071923 24508399440 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near533 : Good 2 21022250472442791 368812011326203200 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near534 : Good 2 767380828846203 13410701833278960 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near535 : Good 2 19506164930109 340049491810560 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near536 : Good 3 415024785747 7084364412720 19 NB :=
  (good_split (chkN_sound [(2, 21022250472442791, 368812011326203200, 39), (2, 767380828846203, 13410701833278960, 45), (2, 19506164930109, 340049491810560, 49)] (sk_cons near533 (sk_cons near534 (sk_cons near535 sk_nil))) 3 415024785747 7084364412720 19 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 415024785747 7084364412720 51 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near537 : Good 3 1390559871987 23355706347120 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near538 : Good 3 121191550623 2016554299200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near539 : Good 3 3514554968067 58480154508720 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near540 : Good 4 4969107 79831920 17 NB :=
  (good_split (chkN_sound [(3, 1436071923, 24508399440, 19), (3, 415024785747, 7084364412720, 19), (3, 1390559871987, 23355706347120, 25), (3, 121191550623, 2016554299200, 31), (3, 3514554968067, 58480154508720, 31)] (sk_cons near532 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 sk_nil))))) 4 4969107 79831920 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4969107 79831920 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near541 : Good 3 18077278335831 303751809323200 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near542 : Good 4 64598391 1038251200 17 NB :=
  (good_split (chkN_sound [(3, 18077278335831, 303751809323200, 25)] (sk_cons near541 sk_nil) 4 64598391 1038251200 17 27 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 64598391 1038251200 27 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near543 : Good 3 14276244411 242958633120 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near544 : Good 2 7523580804597 132601422876160 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near545 : Good 2 233231004942507 4114787903625840 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near546 : Good 2 8979757734519 157464189665440 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near547 : Good 2 332251036177203 5830318812086160 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near548 : Good 2 12293288338556511 215725939841652800 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near549 : Good 2 10435934664441 182326956454720 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near550 : Good 2 448745190570963 7844202922017840 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near551 : Good 2 11406719284389 198902134314240 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near552 : Good 2 536115806366283 9352544107234160 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near553 : Good 2 681733499358483 11863683552951440 55 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near554 : Good 3 242696154987 4143794464880 19 NB :=
  (good_split (chkN_sound [(2, 7523580804597, 132601422876160, 33), (2, 233231004942507, 4114787903625840, 33), (2, 8979757734519, 157464189665440, 39), (2, 332251036177203, 5830318812086160, 39), (2, 12293288338556511, 215725939841652800, 39), (2, 10435934664441, 182326956454720, 45), (2, 448745190570963, 7844202922017840, 45), (2, 11406719284389, 198902134314240, 49), (2, 536115806366283, 9352544107234160, 49), (2, 681733499358483, 11863683552951440, 55)] (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 (sk_cons near553 sk_nil)))))))))) 3 242696154987 4143794464880 19 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 242696154987 4143794464880 55 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near555 : Good 3 19314918909 323944844160 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near556 : Good 3 444243134907 7464229117520 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near557 : Good 3 10217592102861 171690767404800 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near558 : Good 3 24353593407 404931055200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near559 : Good 3 20481372055287 340951948478400 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near560 : Good 3 775553618511243 12880924354421200 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near561 : Good 4 839779083 13497701840 17 NB :=
  (good_split (chkN_sound [(3, 14276244411, 242958633120, 19), (3, 242696154987, 4143794464880, 19), (3, 19314918909, 323944844160, 25), (3, 444243134907, 7464229117520, 25), (3, 10217592102861, 171690767404800, 25), (3, 24353593407, 404931055200, 31), (3, 20481372055287, 340951948478400, 31), (3, 775553618511243, 12880924354421200, 33)] (sk_cons near543 (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 sk_nil)))))))) 4 839779083 13497701840 17 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 839779083 13497701840 35 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near562 : Good 3 3155050014831 53869461969120 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near563 : Good 4 10917128079 175470560160 17 NB :=
  (chkN_sound [(3, 3155050014831, 53869461969120, 19)] (sk_cons near562 sk_nil) 4 10917128079 175470560160 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near564 : Good 3 41015650192803 700303139524240 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near565 : Good 4 141922665027 2281117718320 17 NB :=
  (chkN_sound [(3, 41015650192803, 700303139524240, 19)] (sk_cons near564 sk_nil) 4 141922665027 2281117718320 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near566 : Good 4 1844994645351 29654530774400 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near567 : Good 2 8334630039879 149423841638400 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near568 : Good 2 158357970757701 2839073629781760 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near569 : Good 2 3008801444396319 53942419604505600 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near570 : Good 2 27948168963 495327651840 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near571 : Good 2 642807886149 11413174644480 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near572 : Good 2 14784581381427 262523655475200 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near573 : Good 2 340045371772821 6038064714581760 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near574 : Good 2 35238995649 619159564800 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near575 : Good 2 29635995340809 521332353561600 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near576 : Good 2 859443864883461 15118658891938560 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near577 : Good 3 1215137781 20638652160 19 NB :=
  (good_split (chkN_sound [(2, 8334630039879, 149423841638400, 21), (2, 158357970757701, 2839073629781760, 21), (2, 3008801444396319, 53942419604505600, 21), (2, 27948168963, 495327651840, 25), (2, 642807886149, 11413174644480, 25), (2, 14784581381427, 262523655475200, 25), (2, 340045371772821, 6038064714581760, 25), (2, 35238995649, 619159564800, 31), (2, 29635995340809, 521332353561600, 31), (2, 859443864883461, 15118658891938560, 31)] (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 (sk_cons near575 (sk_cons near576 sk_nil)))))))))) 3 1215137781 20638652160 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1215137781 20638652160 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near578 : Good 2 8077020830307 143178733393920 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near579 : Good 2 185771479097061 3299076648618240 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near580 : Good 2 4272744019232403 75884728698777600 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near581 : Good 2 10184069742561 178973416742400 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near582 : Good 2 10886419379979 190904977858560 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near583 : Good 2 337479000779349 5924020094173440 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near584 : Good 2 12993468292233 226699661207040 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near585 : Good 2 480758326812621 8393853245218560 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near586 : Good 2 17788058092066977 310578535853644800 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near587 : Good 3 351174818709 5965780558080 19 NB :=
  (good_split (chkN_sound [(2, 8077020830307, 143178733393920, 25), (2, 185771479097061, 3299076648618240, 25), (2, 4272744019232403, 75884728698777600, 25), (2, 10184069742561, 178973416742400, 31), (2, 10886419379979, 190904977858560, 33), (2, 337479000779349, 5924020094173440, 33), (2, 12993468292233, 226699661207040, 39), (2, 480758326812621, 8393853245218560, 39), (2, 17788058092066977, 310578535853644800, 39)] (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 (sk_cons near582 (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 sk_nil))))))))) 3 351174818709 5965780558080 19 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 351174818709 5965780558080 47 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near588 : Good 3 79887951 1344537600 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near589 : Good 3 28839550311 486722611200 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near590 : Good 3 547951455909 9247796839680 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near591 : Good 3 197810475583149 3338456003662080 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near592 : Good 3 2224248741 37176464640 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near593 : Good 3 51157721043 855125913600 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near594 : Good 3 1176627583989 19667963239680 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near595 : Good 3 622435991930181 10404354167235840 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near596 : Good 4 4204629 67226880 17 NB :=
  (good_split (chkN_sound [(3, 1215137781, 20638652160, 19), (3, 351174818709, 5965780558080, 19), (3, 79887951, 1344537600, 21), (3, 28839550311, 486722611200, 21), (3, 547951455909, 9247796839680, 21), (3, 197810475583149, 3338456003662080, 21), (3, 2224248741, 37176464640, 25), (3, 51157721043, 855125913600, 25), (3, 1176627583989, 19667963239680, 25), (3, 622435991930181, 10404354167235840, 25)] (sk_cons near577 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 (sk_cons near594 (sk_cons near595 sk_nil)))))))))) 4 4204629 67226880 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4204629 67226880 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near597 : Good 2 300139031907 5395533350400 21 NB :=
  (good_split (chkN_sound [] sk_nil 2 300139031907 5395533350400 21 1321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 300139031907 5395533350400 1321 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near598 : Good 3 15796791153 269776667520 19 NB :=
  (chkN_sound [(2, 300139031907, 5395533350400, 21)] (sk_cons near597 sk_nil) 3 15796791153 269776667520 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near599 : Good 2 86740180221123 1559625488755200 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near600 : Good 3 4565272643217 77981274437760 19 NB :=
  (chkN_sound [(2, 86740180221123, 1559625488755200, 21)] (sk_cons near599 sk_nil) 3 4565272643217 77981274437760 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near601 : Good 4 54660177 878751360 17 NB :=
  (chkN_sound [(3, 15796791153, 269776667520, 19), (3, 4565272643217, 77981274437760, 19)] (sk_cons near598 (sk_cons near600 sk_nil)) 4 54660177 878751360 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near602 : Good 3 13501063719 228571392000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near603 : Good 3 16343392923 274285670400 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near604 : Good 3 375898037229 6319998988800 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near605 : Good 3 8645654856267 145371405312000 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near606 : Good 3 198850061694141 3343553750745600 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near607 : Good 3 17330391739089 288685668096000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near608 : Good 3 502581360433581 8371895803353600 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near609 : Good 3 682869591261 11348569612800 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near610 : Good 4 710582301 11428569600 17 NB :=
  (chkN_sound [(3, 13501063719, 228571392000, 21), (3, 16343392923, 274285670400, 25), (3, 375898037229, 6319998988800, 25), (3, 8645654856267, 145371405312000, 25), (3, 198850061694141, 3343553750745600, 25), (3, 17330391739089, 288685668096000, 31), (3, 502581360433581, 8371895803353600, 31), (3, 682869591261, 11348569612800, 33)] (sk_cons near602 (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 (sk_cons near608 (sk_cons near609 sk_nil)))))))) 4 710582301 11428569600 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near611 : Good 2 50723496392283 912257909260800 21 NB :=
  (good_split (chkN_sound [] sk_nil 2 50723496392283 912257909260800 21 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 50723496392283 912257909260800 1413 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near612 : Good 3 2669657704857 45612895463040 19 NB :=
  (chkN_sound [(2, 50723496392283, 912257909260800, 21)] (sk_cons near611 sk_nil) 3 2669657704857 45612895463040 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near613 : Good 3 175513828347 2971524134400 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near614 : Good 3 225295092608157 3753034981747200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near615 : Good 4 9237569913 148576206720 17 NB :=
  (chkN_sound [(3, 2669657704857, 45612895463040, 19), (3, 175513828347, 2971524134400, 21), (3, 225295092608157, 3753034981747200, 31)] (sk_cons near612 (sk_cons near613 (sk_cons near614 sk_nil))) 4 9237569913 148576206720 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near616 : Good 4 120088408869 1931495489280 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near617 : Good 4 1561149315297 25109446162560 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near618 : Good 4 20294941098861 326422804915200 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near619 : Good 2 556110736101063 9751401777700800 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near620 : Good 2 24374234313 425975961600 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near621 : Good 2 39826712601819 693009642528000 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near622 : Good 3 786265623 13311748800 19 NB :=
  (chkN_sound [(2, 556110736101063, 9751401777700800, 31), (2, 24374234313, 425975961600, 33), (2, 39826712601819, 693009642528000, 39)] (sk_cons near619 (sk_cons near620 (sk_cons near621 sk_nil))) 3 786265623 13311748800 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near623 : Good 2 4825312128351 86501962327200 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near624 : Good 2 91680930438669 1643764323488000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near625 : Good 2 162630395195697 2887939529664000 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near626 : Good 2 3740499089501031 66422836221543200 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near627 : Good 2 387628952139 6811178136000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near628 : Good 2 325995948748899 5735011990512000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near629 : Good 2 9453882513718071 166315574764119200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near630 : Good 2 414361983321 7265256678400 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near631 : Good 2 12845221482951 225449996301600 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near632 : Good 2 12344257845115911 216664711702516000 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near633 : Good 3 13366515591 227039271200 19 NB :=
  (good_split (chkN_sound [(2, 4825312128351, 86501962327200, 21), (2, 91680930438669, 1643764323488000, 21), (2, 162630395195697, 2887939529664000, 25), (2, 3740499089501031, 66422836221543200, 25), (2, 387628952139, 6811178136000, 31), (2, 325995948748899, 5735011990512000, 31), (2, 9453882513718071, 166315574764119200, 31), (2, 414361983321, 7265256678400, 33), (2, 12845221482951, 225449996301600, 33), (2, 12344257845115911, 216664711702516000, 33)] (sk_cons near623 (sk_cons near624 (sk_cons near625 (sk_cons near626 (sk_cons near627 (sk_cons near628 (sk_cons near629 (sk_cons near630 (sk_cons near631 (sk_cons near632 sk_nil)))))))))) 3 13366515591 227039271200 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13366515591 227039271200 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near634 : Good 3 227230765047 3860407152000 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near635 : Good 2 119750613179769 2100085156019200 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near636 : Good 2 3712269008572839 65168267497720800 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near637 : Good 2 142928151214563 2493851122772800 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near638 : Good 2 166105689249357 2887617089526400 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near639 : Good 2 7142544637722351 124233162510760800 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near640 : Good 3 3862923005799 65627661125600 19 NB :=
  (good_split (chkN_sound [(2, 119750613179769, 2100085156019200, 33), (2, 3712269008572839, 65168267497720800, 33), (2, 142928151214563, 2493851122772800, 39), (2, 166105689249357, 2887617089526400, 45), (2, 7142544637722351, 124233162510760800, 45)] (sk_cons near635 (sk_cons near636 (sk_cons near637 (sk_cons near638 (sk_cons near639 sk_nil))))) 3 3862923005799 65627661125600 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3862923005799 65627661125600 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near641 : Good 2 844495530021 14687296176000 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near642 : Good 2 1203032654109 20810700624000 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near643 : Good 2 1646951703475221 28490411205872000 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near644 : Good 3 878767461 14790832000 21 NB :=
  (good_split (chkN_sound [(2, 844495530021, 14687296176000, 33), (2, 1203032654109, 20810700624000, 39), (2, 1646951703475221, 28490411205872000, 39)] (sk_cons near641 (sk_cons near642 (sk_cons near643 sk_nil))) 3 878767461 14790832000 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 878767461 14790832000 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near645 : Good 3 16696581759 281765349600 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near646 : Good 3 317235053421 5354281184000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near647 : Good 3 1063771137 17748998400 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near648 : Good 3 24466736151 408966504800 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near649 : Good 3 12942903423879 216361030037600 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near650 : Good 4 46250919 739541600 17 NB :=
  (good_split (chkN_sound [(3, 786265623, 13311748800, 19), (3, 13366515591, 227039271200, 19), (3, 227230765047, 3860407152000, 19), (3, 3862923005799, 65627661125600, 19), (3, 878767461, 14790832000, 21), (3, 16696581759, 281765349600, 21), (3, 317235053421, 5354281184000, 21), (3, 1063771137, 17748998400, 25), (3, 24466736151, 408966504800, 25), (3, 12942903423879, 216361030037600, 25)] (sk_cons near622 (sk_cons near633 (sk_cons near634 (sk_cons near640 (sk_cons near644 (sk_cons near645 (sk_cons near646 (sk_cons near647 (sk_cons near648 (sk_cons near649 sk_nil)))))))))) 4 46250919 739541600 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 46250919 739541600 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near651 : Good 2 3301529350977 59354552328000 21 NB :=
  (good_split (chkN_sound [] sk_nil 2 3301529350977 59354552328000 21 1213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3301529350977 59354552328000 1213 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near652 : Good 2 166987879278363 2946953523085200 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near653 : Good 2 6429293999271 112773649423200 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near654 : Good 2 8801703485001999 154499899709784000 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near655 : Good 2 321290935260867 5617908377845200 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near656 : Good 3 173764702683 2967727616400 19 NB :=
  (good_split (chkN_sound [(2, 3301529350977, 59354552328000, 21), (2, 166987879278363, 2946953523085200, 33), (2, 6429293999271, 112773649423200, 39), (2, 8801703485001999, 154499899709784000, 39), (2, 321290935260867, 5617908377845200, 45)] (sk_cons near651 (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 sk_nil))))) 3 173764702683 2967727616400 19 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 173764702683 2967727616400 47 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near657 : Good 3 50217999075387 857847284713200 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near658 : Good 3 11423976993 193337304000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near659 : Good 3 13829024781 232004764800 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near660 : Good 3 318067569963 5345776455600 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near661 : Good 3 168257744510427 2828147749777200 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near662 : Good 3 17436596463 290005956000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near663 : Good 3 14664177625383 244185014952000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near664 : Good 3 425261151136107 7081375100473200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near665 : Good 3 18639120357 309339686400 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near666 : Good 3 577812731067 9599197143600 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near667 : Good 4 601261947 9666865200 17 NB :=
  (good_split (chkN_sound [(3, 173764702683, 2967727616400, 19), (3, 50217999075387, 857847284713200, 19), (3, 11423976993, 193337304000, 21), (3, 13829024781, 232004764800, 25), (3, 318067569963, 5345776455600, 25), (3, 168257744510427, 2828147749777200, 25), (3, 17436596463, 290005956000, 31), (3, 14664177625383, 244185014952000, 31), (3, 425261151136107, 7081375100473200, 31), (3, 18639120357, 309339686400, 33), (3, 577812731067, 9599197143600, 33)] (sk_cons near656 (sk_cons near657 (sk_cons near658 (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 (sk_cons near666 sk_nil))))))))))) 4 601261947 9666865200 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 601261947 9666865200 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near668 : Good 3 148511700909 2514441440000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near669 : Good 3 2821722317271 47900109432000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near670 : Good 3 226675754019 3771662160000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near671 : Good 3 190634309129979 3175739538720000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near672 : Good 3 242308564641 4023106304000 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near673 : Good 3 7511565503871 124842017496000 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near674 : Good 4 7816405311 125722072000 17 NB :=
  (good_split (chkN_sound [(3, 148511700909, 2514441440000, 21), (3, 2821722317271, 47900109432000, 21), (3, 226675754019, 3771662160000, 31), (3, 190634309129979, 3175739538720000, 31), (3, 242308564641, 4023106304000, 33), (3, 7511565503871, 124842017496000, 33)] (sk_cons near668 (sk_cons near669 (sk_cons near670 (sk_cons near671 (sk_cons near672 (sk_cons near673 sk_nil)))))) 4 7816405311 125722072000 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 7816405311 125722072000 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near675 : Good 3 1727425573731 29419915687200 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near676 : Good 3 29366234753427 501773006442800 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near677 : Good 3 1930652111817 32688795208000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near678 : Good 3 1236328644446181 20790073752288000 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near679 : Good 3 2946784802247 49033192812000 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near680 : Good 4 101613269043 1634439760400 17 NB :=
  (chkN_sound [(3, 1727425573731, 29419915687200, 19), (3, 29366234753427, 501773006442800, 19), (3, 1930652111817, 32688795208000, 21), (3, 1236328644446181, 20790073752288000, 25), (3, 2946784802247, 49033192812000, 31)] (sk_cons near675 (sk_cons near676 (sk_cons near677 (sk_cons near678 (sk_cons near679 sk_nil))))) 4 101613269043 1634439760400 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near681 : Good 4 1320972497559 21247769709600 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near682 : Good 4 17172642468267 276221059049200 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near683 : Good 4 508760109 8135003520 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near684 : Good 3 95138140383 1610731523520 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near685 : Good 2 855577296464319 15191972304417440 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near686 : Good 2 46903103208819 824157629534400 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near687 : Good 2 50137799981841 879101471503360 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near688 : Good 2 1554271799437071 27279617537588640 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near689 : Good 2 59841890300907 1043932997410240 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near690 : Good 2 2214149941133559 38652992825163360 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near691 : Good 2 76015374166017 1318652207255040 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near692 : Good 2 3572722585802799 62004125661971360 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near693 : Good 3 1617348386511 27471920984480 19 NB :=
  (good_split (chkN_sound [(2, 855577296464319, 15191972304417440, 25), (2, 46903103208819, 824157629534400, 31), (2, 50137799981841, 879101471503360, 33), (2, 1554271799437071, 27279617537588640, 33), (2, 59841890300907, 1043932997410240, 39), (2, 2214149941133559, 38652992825163360, 39), (2, 76015374166017, 1318652207255040, 49), (2, 3572722585802799, 62004125661971360, 49)] (sk_cons near685 (sk_cons near686 (sk_cons near687 (sk_cons near688 (sk_cons near689 (sk_cons near690 (sk_cons near691 (sk_cons near692 sk_nil)))))))) 3 1617348386511 27471920984480 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1617348386511 27471920984480 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near694 : Good 3 106330862781 1789701692800 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near695 : Good 3 2020286392839 34093817247840 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near696 : Good 3 729323387814879 12309657728163040 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near697 : Good 3 128716307577 2147642031360 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near698 : Good 3 2960475074271 49485251805920 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near699 : Good 3 68090926708233 1138250276620800 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near700 : Good 3 1566091314289359 26179845847363040 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near701 : Good 3 162294474771 2684552539200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near702 : Good 4 5596361199 89485084640 17 NB :=
  (good_split (chkN_sound [(3, 95138140383, 1610731523520, 19), (3, 1617348386511, 27471920984480, 19), (3, 106330862781, 1789701692800, 21), (3, 2020286392839, 34093817247840, 21), (3, 729323387814879, 12309657728163040, 21), (3, 128716307577, 2147642031360, 25), (3, 2960475074271, 49485251805920, 25), (3, 68090926708233, 1138250276620800, 25), (3, 1566091314289359, 26179845847363040, 25), (3, 162294474771, 2684552539200, 31)] (sk_cons near684 (sk_cons near693 (sk_cons near694 (sk_cons near695 (sk_cons near696 (sk_cons near697 (sk_cons near698 (sk_cons near699 (sk_cons near700 (sk_cons near701 sk_nil)))))))))) 4 5596361199 89485084640 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 5596361199 89485084640 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near703 : Good 3 21025529024643 359097252868560 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near704 : Good 3 2109828172023 35090936762400 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near705 : Good 3 1774365492671343 29546568753940800 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near706 : Good 3 69915340459107 1161510006835440 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near707 : Good 4 72752695587 1169697892080 17 NB :=
  (chkN_sound [(3, 21025529024643, 359097252868560, 19), (3, 2109828172023, 35090936762400, 31), (3, 1774365492671343, 29546568753940800, 31), (3, 69915340459107, 1161510006835440, 33)] (sk_cons near703 (sk_cons near704 (sk_cons near705 (sk_cons near706 sk_nil)))) 4 72752695587 1169697892080 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near708 : Good 4 945785042631 15212464388800 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near709 : Good 4 12295205554203 197768428846160 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near710 : Good 3 17790832251621 302191144926720 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near711 : Good 4 61559973189 984335976960 17 NB :=
  (chkN_sound [(3, 17790832251621, 302191144926720, 19)] (sk_cons near710 sk_nil) 4 61559973189 984335976960 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near712 : Good 4 800279651457 12866677413120 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near713 : Good 4 10403635468941 167337116083200 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near714 : Good 4 677159705079 10827695792480 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near715 : Good 4 7448756755869 119104653763200 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near716 : Good 2 7863246963 137047231440 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near717 : Good 2 6612990695883 115393768872480 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near718 : Good 2 191776730180607 3346423865542968 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near719 : Good 2 8405539857 146183713536 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near720 : Good 2 260571735567 4536263360664 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near721 : Good 2 7762692574276497 135144358040901888 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near722 : Good 2 10032418539 173593159824 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near723 : Good 2 371199485943 6427515154536 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near724 : Good 2 13734380979891 237822628958880 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near725 : Good 2 18802367561470779 325579352637866544 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near726 : Good 3 271146447 4568241048 19 NB :=
  (good_split (chkN_sound [(2, 7863246963, 137047231440, 31), (2, 6612990695883, 115393768872480, 31), (2, 191776730180607, 3346423865542968, 31), (2, 8405539857, 146183713536, 33), (2, 260571735567, 4536263360664, 33), (2, 7762692574276497, 135144358040901888, 33), (2, 10032418539, 173593159824, 39), (2, 371199485943, 6427515154536, 39), (2, 13734380979891, 237822628958880, 39), (2, 18802367561470779, 325579352637866544, 39)] (sk_cons near716 (sk_cons near717 (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 (sk_cons near722 (sk_cons near723 (sk_cons near724 (sk_cons near725 sk_nil)))))))))) 3 271146447 4568241048 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 271146447 4568241048 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near727 : Good 3 78361323183 1320489507624 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near728 : Good 3 6435271557 107733111360 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near729 : Good 3 122270159583 2046943996104 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near730 : Good 3 44139527609463 738947080198824 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near731 : Good 3 22882320747 375875468640 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near732 : Good 3 663587301663 10900403470824 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near733 : Good 3 558076920698583 9167239765370904 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near734 : Good 4 938223 14880264 17 NB :=
  (good_split (chkN_sound [(3, 271146447, 4568241048, 19), (3, 78361323183, 1320489507624, 19), (3, 6435271557, 107733111360, 21), (3, 122270159583, 2046943996104, 21), (3, 44139527609463, 738947080198824, 21), (3, 22882320747, 375875468640, 31), (3, 663587301663, 10900403470824, 31), (3, 558076920698583, 9167239765370904, 31)] (sk_cons near726 (sk_cons near727 (sk_cons near728 (sk_cons near729 (sk_cons near730 (sk_cons near731 (sk_cons near732 (sk_cons near733 sk_nil)))))))) 4 938223 14880264 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 938223 14880264 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near735 : Good 3 3524903811 59713436556 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near736 : Good 4 12196899 194506308 17 NB :=
  (chkN_sound [(3, 3524903811, 59713436556, 19)] (sk_cons near735 sk_nil) 4 12196899 194506308 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near737 : Good 4 158559687 2529644880 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near738 : Good 2 22041223530183 383653282722456 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near739 : Good 2 30174435012820527 525604997329764720 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near740 : Good 2 1001386398763179 17395647529757676 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near741 : Good 2 1101465467765091 19111991162989716 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near742 : Good 3 595708744059 10096139019012 19 NB :=
  (good_split (chkN_sound [(2, 22041223530183, 383653282722456, 39), (2, 30174435012820527, 525604997329764720, 39), (2, 1001386398763179, 17395647529757676, 43), (2, 1101465467765091, 19111991162989716, 45)] (sk_cons near738 (sk_cons near739 (sk_cons near740 (sk_cons near741 sk_nil)))) 3 595708744059 10096139019012 19 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 595708744059 10096139019012 47 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near743 : Good 4 2061275931 32886446316 17 NB :=
  (chkN_sound [(3, 595708744059, 10096139019012, 19)] (sk_cons near742 sk_nil) 4 2061275931 32886446316 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near744 : Good 4 26796587103 427524864984 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near745 : Good 4 348355632339 5557824307668 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near746 : Good 2 151078190778801 2635867470960920 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near747 : Good 3 2982610917 50631338282 19 NB :=
  (good_split (chkN_sound [(2, 151078190778801, 2635867470960920, 39)] (sk_cons near746 sk_nil) 3 2982610917 50631338282 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2982610917 50631338282 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near748 : Good 3 861974555013 14635425376166 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near749 : Good 4 10320453 164922926 17 NB :=
  (chkN_sound [(3, 2982610917, 50631338282, 19), (3, 861974555013, 14635425376166, 19)] (sk_cons near747 (sk_cons near748 sk_nil)) 4 10320453 164922926 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near750 : Good 3 38773941921 661823921829 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near751 : Good 4 134165889 2155778247 17 NB :=
  (chkN_sound [(3, 38773941921, 661823921829, 19)] (sk_cons near750 sk_nil) 4 134165889 2155778247 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near752 : Good 3 6552796184649 111898874127383 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near753 : Good 4 22674035241 364491446669 17 NB :=
  (chkN_sound [(3, 6552796184649, 111898874127383, 19)] (sk_cons near752 sk_nil) 4 22674035241 364491446669 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near754 : Good 4 294762458133 4738400586906 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near755 : Good 2 225035011076733 4035035952877440 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near756 : Good 2 800171874201843 14078039802442560 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near757 : Good 2 23204984351853447 408263711596242096 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near758 : Good 2 1017070322697 17834413051392 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near759 : Good 2 31529180003607 553424130001008 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near760 : Good 2 1213922643219 21178365498528 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near761 : Good 2 44915137799103 784156848853392 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near762 : Good 2 1661860098566811 29014360732983360 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near763 : Good 2 1345157523567 23407667129952 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near764 : Good 2 55151458466247 960271677735888 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near765 : Good 2 2261209797116127 39371696112579264 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near766 : Good 3 32808720087 557325407856 19 NB :=
  (good_split (chkN_sound [(2, 225035011076733, 4035035952877440, 21), (2, 800171874201843, 14078039802442560, 31), (2, 23204984351853447, 408263711596242096, 31), (2, 1017070322697, 17834413051392, 33), (2, 31529180003607, 553424130001008, 33), (2, 1213922643219, 21178365498528, 39), (2, 44915137799103, 784156848853392, 39), (2, 1661860098566811, 29014360732983360, 39), (2, 1345157523567, 23407667129952, 43), (2, 55151458466247, 960271677735888, 43), (2, 2261209797116127, 39371696112579264, 43)] (sk_cons near755 (sk_cons near756 (sk_cons near757 (sk_cons near758 (sk_cons near759 (sk_cons near760 (sk_cons near761 (sk_cons near762 (sk_cons near763 (sk_cons near764 (sk_cons near765 sk_nil))))))))))) 3 32808720087 557325407856 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32808720087 557325407856 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near767 : Good 3 9481720105143 161099719930128 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near768 : Good 3 281099096881317 4744817998361280 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near769 : Good 4 113524983 1815392208 17 NB :=
  (good_split (chkN_sound [(3, 32808720087, 557325407856, 19), (3, 9481720105143, 161099719930128, 19), (3, 281099096881317, 4744817998361280, 21)] (sk_cons near766 (sk_cons near767 (sk_cons near768 sk_nil))) 4 113524983 1815392208 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 113524983 1815392208 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near770 : Good 2 8103753861489 145700785196640 21 NB :=
  (good_split (chkN_sound [] sk_nil 2 8103753861489 145700785196640 21 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8103753861489 145700785196640 1389 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near771 : Good 3 426513361131 7285039259832 19 NB :=
  (chkN_sound [(2, 8103753861489, 145700785196640, 21)] (sk_cons near770 sk_nil) 3 426513361131 7285039259832 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near772 : Good 4 1475824779 23729769576 17 NB :=
  (chkN_sound [(3, 426513361131, 7285039259832, 19)] (sk_cons near771 sk_nil) 4 1475824779 23729769576 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near773 : Good 4 19185722127 308616675360 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near774 : Good 4 249414387651 4012146450552 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near775 : Good 3 21229171821 359469977580 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near776 : Good 3 360895920957 6130960173170 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 360895920957 6130960173170 19 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 360895920957 6130960173170 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near777 : Good 3 23726721447 399411086200 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near778 : Good 3 450807707493 7608781192110 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near779 : Good 3 8565346442367 144586813204400 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near780 : Good 3 162741582404973 2747169421437910 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near781 : Good 3 883234698513453 14629249824801710 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near782 : Good 3 1200072595293 19830760429830 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near783 : Good 3 1153269764076573 19057999830804550 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near784 : Good 4 1248774813 19970554310 17 NB :=
  (chkN_sound [(3, 21229171821, 359469977580, 19), (3, 360895920957, 6130960173170, 19), (3, 23726721447, 399411086200, 21), (3, 450807707493, 7608781192110, 21), (3, 8565346442367, 144586813204400, 21), (3, 162741582404973, 2747169421437910, 21), (3, 883234698513453, 14629249824801710, 31), (3, 1200072595293, 19830760429830, 33), (3, 1153269764076573, 19057999830804550, 33)] (sk_cons near775 (sk_cons near776 (sk_cons near777 (sk_cons near778 (sk_cons near779 (sk_cons near780 (sk_cons near781 (sk_cons near782 (sk_cons near783 sk_nil))))))))) 4 1248774813 19970554310 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near785 : Good 2 89141292476379 1602808159557300 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near786 : Good 3 4691646972441 80140407977865 19 NB :=
  (chkN_sound [(2, 89141292476379, 1602808159557300, 21)] (sk_cons near785 sk_nil) 3 4691646972441 80140407977865 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near787 : Good 4 16234072569 261043674195 17 NB :=
  (chkN_sound [(3, 4691646972441, 80140407977865, 19)] (sk_cons near786 sk_nil) 4 16234072569 261043674195 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near788 : Good 4 211042943397 3394994232700 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near789 : Good 4 2743558264161 44136351493265 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near790 : Good 3 43668406435797 741850749194618 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near791 : Good 4 151101752373 2416451951774 17 NB :=
  (chkN_sound [(3, 43668406435797, 741850749194618, 19)] (sk_cons near790 sk_nil) 4 151101752373 2416451951774 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near792 : Good 4 1964322780849 31586479083903 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near793 : Good 4 1662119276103 26580972709536 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near794 : Good 2 1290928234167 22736249782008 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near795 : Good 2 29691349385841 522974859361920 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near796 : Good 2 682901035874343 12028462879699896 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near797 : Good 2 70769222667 1233431272080 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near798 : Good 2 1725990571625463 30117965916025176 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near799 : Good 2 75649858713 1315660023552 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near800 : Good 2 2345145620103 40826575105848 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near801 : Good 2 69864233168488473 1216305325553423616 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near802 : Good 2 90291766851 1562346277968 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near803 : Good 2 3340795373487 57847926660552 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near804 : Good 2 123609428819019 2140414400816160 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near805 : Good 3 2440318023 41114375736 19 NB :=
  (good_split (chkN_sound [(2, 1290928234167, 22736249782008, 25), (2, 29691349385841, 522974859361920, 25), (2, 682901035874343, 12028462879699896, 25), (2, 70769222667, 1233431272080, 31), (2, 1725990571625463, 30117965916025176, 31), (2, 75649858713, 1315660023552, 33), (2, 2345145620103, 40826575105848, 33), (2, 69864233168488473, 1216305325553423616, 33), (2, 90291766851, 1562346277968, 39), (2, 3340795373487, 57847926660552, 39), (2, 123609428819019, 2140414400816160, 39)] (sk_cons near794 (sk_cons near795 (sk_cons near796 (sk_cons near797 (sk_cons near798 (sk_cons near799 (sk_cons near800 (sk_cons near801 (sk_cons near802 (sk_cons near803 (sk_cons near804 sk_nil))))))))))) 3 2440318023 41114375736 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2440318023 41114375736 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near806 : Good 3 705251908647 11884465202568 19 NB :=
  (good_split (chkN_sound [] sk_nil 3 705251908647 11884465202568 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 705251908647 11884465202568 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near807 : Good 3 160436133 2678460960 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near808 : Good 3 57917444013 969602867520 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near809 : Good 3 397255748485167 6650557093000968 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near810 : Good 3 194212161 3214153152 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near811 : Good 3 4466879703 74059445544 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near812 : Good 3 102738233169 1703501170560 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near813 : Good 3 2362979362887 39180660845928 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near814 : Good 3 205940886723 3382896192480 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near815 : Good 3 5972285714967 98104123504968 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near816 : Good 4 8444007 133923048 17 NB :=
  (good_split (chkN_sound [(3, 2440318023, 41114375736, 19), (3, 705251908647, 11884465202568, 19), (3, 160436133, 2678460960, 21), (3, 57917444013, 969602867520, 21), (3, 397255748485167, 6650557093000968, 21), (3, 194212161, 3214153152, 25), (3, 4466879703, 74059445544, 25), (3, 102738233169, 1703501170560, 25), (3, 2362979362887, 39180660845928, 25), (3, 205940886723, 3382896192480, 31), (3, 5972285714967, 98104123504968, 31)] (sk_cons near805 (sk_cons near806 (sk_cons near807 (sk_cons near808 (sk_cons near809 (sk_cons near810 (sk_cons near811 (sk_cons near812 (sk_cons near813 (sk_cons near814 (sk_cons near815 sk_nil))))))))))) 4 8444007 133923048 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 8444007 133923048 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near817 : Good 3 31724134299 537423625692 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near818 : Good 3 77639714294571 1282361042957796 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near819 : Good 4 109772091 1750565556 17 NB :=
  (chkN_sound [(3, 31724134299, 537423625692, 19), (3, 77639714294571, 1282361042957796, 31)] (sk_cons near817 (sk_cons near818 sk_nil)) 4 109772091 1750565556 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near820 : Good 3 27113706477 455338363200 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near821 : Good 3 399343512327903 6660712343807760 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near822 : Good 4 1427037183 22766918160 17 NB :=
  (chkN_sound [(3, 27113706477, 455338363200, 21), (3, 399343512327903, 6660712343807760, 25)] (sk_cons near820 (sk_cons near821 sk_nil)) 4 1427037183 22766918160 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near823 : Good 3 5361378696531 90865707117684 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near824 : Good 3 9813734707491 163676664612636 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near825 : Good 3 575095984749 9471344064384 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near826 : Good 3 17827975527219 293907645497916 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near827 : Good 4 18551483379 295979502012 17 NB :=
  (good_split (chkN_sound [(3, 5361378696531, 90865707117684, 19), (3, 9813734707491, 163676664612636, 25), (3, 575095984749, 9471344064384, 33), (3, 17827975527219, 293907645497916, 33)] (sk_cons near823 (sk_cons near824 (sk_cons near825 (sk_cons near826 sk_nil)))) 4 18551483379 295979502012 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 18551483379 295979502012 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near828 : Good 4 241169283927 3847743092088 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near829 : Good 4 3135200691051 50020669763076 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near830 : Good 2 832148445843 14581898594368 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near831 : Good 2 25796601821133 452494540756482 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near832 : Good 2 993209435361 17316004580812 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near833 : Good 2 36748749108357 641147853821118 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near834 : Good 2 1359703717009209 23722926275712440 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near835 : Good 2 1100583428373 19138741905108 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near836 : Good 2 45123920563293 785144102440502 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near837 : Good 2 1850080743095013 32191363884391656 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near838 : Good 2 1154270424879 20050110567256 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near839 : Good 2 49633628269797 862610438723082 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near840 : Good 3 26843498253 455684331074 19 NB :=
  (good_split (chkN_sound [(2, 832148445843, 14581898594368, 33), (2, 25796601821133, 452494540756482, 33), (2, 993209435361, 17316004580812, 39), (2, 36748749108357, 641147853821118, 39), (2, 1359703717009209, 23722926275712440, 39), (2, 1100583428373, 19138741905108, 43), (2, 45123920563293, 785144102440502, 43), (2, 1850080743095013, 32191363884391656, 43), (2, 1154270424879, 20050110567256, 45), (2, 49633628269797, 862610438723082, 45)] (sk_cons near830 (sk_cons near831 (sk_cons near832 (sk_cons near833 (sk_cons near834 (sk_cons near835 (sk_cons near836 (sk_cons near837 (sk_cons near838 (sk_cons near839 sk_nil)))))))))) 3 26843498253 455684331074 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 26843498253 455684331074 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near841 : Good 3 7757770995117 131719489328462 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near842 : Good 3 2136333771 35623530768 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near843 : Good 3 49135676733 820825521446 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near844 : Good 3 25992772991757 434252324375702 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near845 : Good 4 92884077 1484313782 17 NB :=
  (good_split (chkN_sound [(3, 26843498253, 455684331074, 19), (3, 7757770995117, 131719489328462, 19), (3, 2136333771, 35623530768, 25), (3, 49135676733, 820825521446, 25), (3, 25992772991757, 434252324375702, 25)] (sk_cons near840 (sk_cons near841 (sk_cons near842 (sk_cons near843 (sk_cons near844 sk_nil))))) 4 92884077 1484313782 17 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 92884077 1484313782 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near846 : Good 2 477733738408641 8380718374947471 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near847 : Good 2 17676148321119717 310092536318241180 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near848 : Good 2 14307584568849 250170697759626 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near849 : Good 2 586610967322809 10262955053329419 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near850 : Good 2 24051049660235169 420787113631690932 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near851 : Good 2 645237167507361 11275550734737429 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near852 : Good 3 348965477289 5956445184753 19 NB :=
  (good_split (chkN_sound [(2, 477733738408641, 8380718374947471, 39), (2, 17676148321119717, 310092536318241180, 39), (2, 14307584568849, 250170697759626, 43), (2, 586610967322809, 10262955053329419, 43), (2, 24051049660235169, 420787113631690932, 43), (2, 645237167507361, 11275550734737429, 45)] (sk_cons near846 (sk_cons near847 (sk_cons near848 (sk_cons near849 (sk_cons near850 (sk_cons near851 sk_nil)))))) 3 348965477289 5956445184753 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 348965477289 5956445184753 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near853 : Good 3 35017297029 582063047370 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near854 : Good 3 29449546801389 490097085885540 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near855 : Good 3 854036857240281 14212834892782239 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near856 : Good 4 1207493001 19402101579 17 NB :=
  (chkN_sound [(3, 348965477289, 5956445184753, 19), (3, 35017297029, 582063047370, 31), (3, 29449546801389, 490097085885540, 31), (3, 854036857240281, 14212834892782239, 31)] (sk_cons near852 (sk_cons near853 (sk_cons near854 (sk_cons near855 sk_nil)))) 4 1207493001 19402101579 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near857 : Good 4 15697409013 252333342940 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near858 : Good 3 58975165661841 1007094920554331 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near859 : Good 4 204066317169 3280439480633 17 NB :=
  (chkN_sound [(3, 58975165661841, 1007094920554331, 19)] (sk_cons near858 sk_nil) 4 204066317169 3280439480633 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near860 : Good 4 2652862123197 42645819270642 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near861 : Good 2 6791405058009 120382892155008 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near862 : Good 2 156202316334207 2773822473404976 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near863 : Good 2 3592653275686761 63802932842154240 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near864 : Good 2 8563075942707 150478615193760 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near865 : Good 2 9153632904273 160510522873344 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near866 : Good 2 283762620032463 4980842162913456 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near867 : Good 2 10925303788971 190606245912096 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near868 : Good 2 404236240191927 7057447052587344 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near869 : Good 2 14956740887101299 261130556899571520 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near870 : Good 2 12106417712103 210670061271264 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near871 : Good 2 496363126196223 8642488465961616 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near872 : Good 2 20350888174045143 354347043058266048 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near873 : Good 3 295278480783 5015953839792 19 NB :=
  (good_split (chkN_sound [(2, 6791405058009, 120382892155008, 25), (2, 156202316334207, 2773822473404976, 25), (2, 3592653275686761, 63802932842154240, 25), (2, 8563075942707, 150478615193760, 31), (2, 9153632904273, 160510522873344, 33), (2, 283762620032463, 4980842162913456, 33), (2, 10925303788971, 190606245912096, 39), (2, 404236240191927, 7057447052587344, 39), (2, 14956740887101299, 261130556899571520, 39), (2, 12106417712103, 210670061271264, 43), (2, 496363126196223, 8642488465961616, 43), (2, 20350888174045143, 354347043058266048, 43)] (sk_cons near861 (sk_cons near862 (sk_cons near863 (sk_cons near864 (sk_cons near865 (sk_cons near866 (sk_cons near867 (sk_cons near868 (sk_cons near869 (sk_cons near870 (sk_cons near871 (sk_cons near872 sk_nil)))))))))))) 3 295278480783 5015953839792 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 295278480783 5015953839792 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near874 : Good 3 85335480946287 1449904754713296 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near875 : Good 3 19412772093 326772237120 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near876 : Good 3 540492444063 9035252356368 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near877 : Good 4 1021724847 16338611856 17 NB :=
  (chkN_sound [(3, 295278480783, 5015953839792, 19), (3, 85335480946287, 1449904754713296, 19), (3, 19412772093, 326772237120, 21), (3, 540492444063, 9035252356368, 25)] (sk_cons near873 (sk_cons near874 (sk_cons near875 (sk_cons near876 sk_nil)))) 4 1021724847 16338611856 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near878 : Good 2 72933784753401 1311313646688480 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near879 : Good 3 3838620250179 65565682334424 19 NB :=
  (chkN_sound [(2, 72933784753401, 1311313646688480, 21)] (sk_cons near878 sk_nil) 3 3838620250179 65565682334424 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near880 : Good 4 13282423011 213568997832 17 NB :=
  (chkN_sound [(3, 3838620250179, 65565682334424, 19)] (sk_cons near879 sk_nil) 4 13282423011 213568997832 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near881 : Good 4 172671499143 2777564015520 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near882 : Good 4 2244729488859 36109499245464 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near883 : Good 3 191062546389 3235246032060 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near884 : Good 2 100689961947003 1765725389942080 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near885 : Good 2 3121388820357093 54792666006640170 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near886 : Good 3 3248063288613 55178918435690 19 NB :=
  (good_split (chkN_sound [(2, 100689961947003, 1765725389942080, 33), (2, 3121388820357093, 54792666006640170, 33)] (sk_cons near884 (sk_cons near885 sk_nil)) 3 3248063288613 55178918435690 19 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3248063288613 55178918435690 35 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near887 : Good 3 213540493023 3594717813400 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near888 : Good 3 77088117981303 1301287848450800 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near889 : Good 3 1464674241644757 24724648856455870 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near890 : Good 3 258496386291 4313661376080 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near891 : Good 3 5945416884693 99393947540510 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near892 : Good 3 136744588347939 2286240529322400 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near893 : Good 3 325930226193 5392076720100 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near894 : Good 3 274107320228313 4540128598324200 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near895 : Good 4 11238973317 179735890670 17 NB :=
  (good_split (chkN_sound [(3, 191062546389, 3235246032060, 19), (3, 3248063288613, 55178918435690, 19), (3, 213540493023, 3594717813400, 21), (3, 77088117981303, 1301287848450800, 21), (3, 1464674241644757, 24724648856455870, 21), (3, 258496386291, 4313661376080, 25), (3, 5945416884693, 99393947540510, 25), (3, 136744588347939, 2286240529322400, 25), (3, 325930226193, 5392076720100, 31), (3, 274107320228313, 4540128598324200, 31)] (sk_cons near883 (sk_cons near886 (sk_cons near887 (sk_cons near888 (sk_cons near889 (sk_cons near890 (sk_cons near891 (sk_cons near892 (sk_cons near893 (sk_cons near894 sk_nil)))))))))) 4 11238973317 179735890670 17 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 11238973317 179735890670 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near896 : Good 3 42224822751969 721267290980805 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near897 : Good 4 146106653121 2349404856615 17 NB :=
  (chkN_sound [(3, 42224822751969, 721267290980805, 19)] (sk_cons near896 sk_nil) 4 146106653121 2349404856615 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near898 : Good 4 1899386490573 30555101413900 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near899 : Good 4 24692024377449 397229156658605 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near900 : Good 3 25838399655783 434963533882360 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near901 : Good 3 719395443047853 12026741711847254 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near902 : Good 4 1359915771357 21748176694118 17 NB :=
  (good_split (chkN_sound [(3, 25838399655783, 434963533882360, 21), (3, 719395443047853, 12026741711847254, 25)] (sk_cons near900 (sk_cons near901 sk_nil)) 4 1359915771357 21748176694118 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1359915771357 21748176694118 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near903 : Good 4 17678905027641 284279738215971 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near904 : Good 2 89074048157523 1568925234132480 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near905 : Good 2 2048703107623029 36085403728225824 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near906 : Good 2 212307668001 3700295363520 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near907 : Good 2 178550748788841 3115648696083840 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near908 : Good 2 5177971714876389 90353935529610144 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near909 : Good 2 226949576139 3946981721088 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near910 : Good 2 7035436860309 122479776532512 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near911 : Good 2 270875300553 4687040793792 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near912 : Good 2 370828286457057 6421245887495040 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near913 : Good 2 12306523789989 212520297044832 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near914 : Good 2 504567475389549 8713455522016896 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near915 : Good 2 20687266490971509 357251799745871520 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near916 : Good 3 7320954069 123343178784 19 NB :=
  (good_split (chkN_sound [(2, 89074048157523, 1568925234132480, 25), (2, 2048703107623029, 36085403728225824, 25), (2, 212307668001, 3700295363520, 31), (2, 178550748788841, 3115648696083840, 31), (2, 5177971714876389, 90353935529610144, 31), (2, 226949576139, 3946981721088, 33), (2, 7035436860309, 122479776532512, 33), (2, 270875300553, 4687040793792, 39), (2, 370828286457057, 6421245887495040, 39), (2, 12306523789989, 212520297044832, 43), (2, 504567475389549, 8713455522016896, 43), (2, 20687266490971509, 357251799745871520, 43)] (sk_cons near904 (sk_cons near905 (sk_cons near906 (sk_cons near907 (sk_cons near908 (sk_cons near909 (sk_cons near910 (sk_cons near911 (sk_cons near912 (sk_cons near913 (sk_cons near914 (sk_cons near915 sk_nil)))))))))))) 3 7320954069 123343178784 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7320954069 123343178784 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near917 : Good 3 2115755725941 35653410516192 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near918 : Good 3 481308399 8035386240 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near919 : Good 3 3301294308741 55267788328032 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near920 : Good 3 1191767245455501 19951679621805792 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near921 : Good 3 13400639109 222178429536 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near922 : Good 3 308214699507 5110505648640 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near923 : Good 3 7088938088661 117542031688032 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near924 : Good 3 17916857144901 294312493581792 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near925 : Good 4 25332021 401769312 17 NB :=
  (chkN_sound [(3, 7320954069, 123343178784, 19), (3, 2115755725941, 35653410516192, 19), (3, 481308399, 8035386240, 21), (3, 3301294308741, 55267788328032, 21), (3, 1191767245455501, 19951679621805792, 21), (3, 13400639109, 222178429536, 25), (3, 308214699507, 5110505648640, 25), (3, 7088938088661, 117542031688032, 25), (3, 17916857144901, 294312493581792, 31)] (sk_cons near916 (sk_cons near917 (sk_cons near918 (sk_cons near919 (sk_cons near920 (sk_cons near921 (sk_cons near922 (sk_cons near923 (sk_cons near924 sk_nil))))))))) 4 25332021 401769312 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near926 : Good 3 95172402897 1612271551248 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near927 : Good 4 329316273 5251698864 17 NB :=
  (chkN_sound [(3, 95172402897, 1612271551248, 19)] (sk_cons near926 sk_nil) 4 329316273 5251698864 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near928 : Good 3 81341119431 1366015660800 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near929 : Good 4 4281111549 68300783040 17 NB :=
  (chkN_sound [(3, 81341119431, 1366015660800, 21)] (sk_cons near928 sk_nil) 4 4281111549 68300783040 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near930 : Good 3 16084136089593 272597235339696 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near931 : Good 4 55654450137 887938877328 17 NB :=
  (chkN_sound [(3, 16084136089593, 272597235339696, 19)] (sk_cons near930 sk_nil) 4 55654450137 887938877328 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near932 : Good 4 723507851781 11543234103072 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near933 : Good 2 77389805463399 1357484189902008 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near934 : Good 2 2979628306083 51948035464528 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near935 : Good 2 110246247325071 1923444365752392 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near936 : Good 2 3301750285119 57416249723952 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near937 : Good 2 135371761689879 2355433292246888 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near938 : Good 2 5550242229285039 96574132035687264 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near939 : Good 2 3462811274637 60150356853664 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near940 : Good 2 148900884809391 2587832398272408 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near941 : Good 2 3784933253673 65618571113088 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near942 : Good 2 177891862922631 3085439895879992 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near943 : Good 3 80530494759 1367053564856 19 NB :=
  (good_split (chkN_sound [(2, 77389805463399, 1357484189902008, 33), (2, 2979628306083, 51948035464528, 39), (2, 110246247325071, 1923444365752392, 39), (2, 3301750285119, 57416249723952, 43), (2, 135371761689879, 2355433292246888, 43), (2, 5550242229285039, 96574132035687264, 43), (2, 3462811274637, 60150356853664, 45), (2, 148900884809391, 2587832398272408, 45), (2, 3784933253673, 65618571113088, 49), (2, 177891862922631, 3085439895879992, 49)] (sk_cons near933 (sk_cons near934 (sk_cons near935 (sk_cons near936 (sk_cons near937 (sk_cons near938 (sk_cons near939 (sk_cons near940 (sk_cons near941 (sk_cons near942 sk_nil)))))))))) 3 80530494759 1367053564856 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 80530494759 1367053564856 49 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near944 : Good 3 23273312985351 395158633221128 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near945 : Good 3 147407030199 2462477594024 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near946 : Good 3 3390361694577 56641437605760 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near947 : Good 3 77978318975271 1302757517875688 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near948 : Good 3 8080914699 133588296240 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near949 : Good 3 197085428593911 3261963470531528 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near950 : Good 3 8638219161 142494182656 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near951 : Good 3 267784793991 4421772605544 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near952 : Good 3 257341187025351 4249465968110440 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near953 : Good 4 278652231 4452943208 17 NB :=
  (good_split (chkN_sound [(3, 80530494759, 1367053564856, 19), (3, 23273312985351, 395158633221128, 19), (3, 147407030199, 2462477594024, 25), (3, 3390361694577, 56641437605760, 25), (3, 77978318975271, 1302757517875688, 25), (3, 8080914699, 133588296240, 31), (3, 197085428593911, 3261963470531528, 31), (3, 8638219161, 142494182656, 33), (3, 267784793991, 4421772605544, 33), (3, 257341187025351, 4249465968110440, 33)] (sk_cons near943 (sk_cons near944 (sk_cons near945 (sk_cons near946 (sk_cons near947 (sk_cons near948 (sk_cons near949 (sk_cons near950 (sk_cons near951 (sk_cons near952 sk_nil)))))))))) 4 278652231 4452943208 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 278652231 4452943208 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near954 : Good 2 2312594217994203 40331107210431324 49 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near955 : Good 2 2940732077114403 51159929084388516 55 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near956 : Good 3 1046896431867 17869343026332 19 NB :=
  (chkN_sound [(2, 2312594217994203, 40331107210431324, 49), (2, 2940732077114403, 51159929084388516, 55)] (sk_cons near954 (sk_cons near955 sk_nil)) 3 1046896431867 17869343026332 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near957 : Good 4 3622479003 58206329076 17 NB :=
  (chkN_sound [(3, 1046896431867, 17869343026332, 19)] (sk_cons near956 sk_nil) 4 3622479003 58206329076 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near958 : Good 4 47092227039 757000345360 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near959 : Good 3 323853245347203 5442251374049756 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near960 : Good 4 612198951507 9841322557052 17 NB :=
  (chkN_sound [(3, 323853245347203, 5442251374049756, 25)] (sk_cons near959 sk_nil) 4 612198951507 9841322557052 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near961 : Good 2 468606949002621 8321470899841344 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near962 : Good 2 25689227828121 451436034349440 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near963 : Good 2 27460898712819 481531769972736 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near964 : Good 2 851287860097389 14942532736966464 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near965 : Good 3 885835442349 15047867811648 19 NB :=
  (good_split (chkN_sound [(2, 468606949002621, 8321470899841344, 25), (2, 25689227828121, 451436034349440, 31), (2, 27460898712819, 481531769972736, 33), (2, 851287860097389, 14942532736966464, 33)] (sk_cons near961 (sk_cons near962 (sk_cons near963 (sk_cons near964 sk_nil)))) 3 885835442349 15047867811648 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 885835442349 15047867811648 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near966 : Good 3 58238316279 980317121280 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near967 : Good 3 70499014443 1176380545536 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near968 : Good 3 1621477332189 27105768403392 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near969 : Good 3 37293978640347 623481689134080 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near970 : Good 3 857761508727981 14340127865939904 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near971 : Good 3 88890061689 1470475681920 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near972 : Good 3 74756541880449 1238140524176640 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near973 : Good 3 2167939714533021 35906124216978624 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near974 : Good 4 3065174541 49015856064 17 NB :=
  (chkN_sound [(3, 885835442349, 15047867811648, 19), (3, 58238316279, 980317121280, 21), (3, 70499014443, 1176380545536, 25), (3, 1621477332189, 27105768403392, 25), (3, 37293978640347, 623481689134080, 25), (3, 857761508727981, 14340127865939904, 25), (3, 88890061689, 1470475681920, 31), (3, 74756541880449, 1238140524176640, 31), (3, 2167939714533021, 35906124216978624, 31)] (sk_cons near965 (sk_cons near966 (sk_cons near967 (sk_cons near968 (sk_cons near969 (sk_cons near970 (sk_cons near971 (sk_cons near972 (sk_cons near973 sk_nil))))))))) 4 3065174541 49015856064 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near975 : Good 3 11515860750537 196697129252256 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near976 : Good 4 39847269033 640707261408 17 NB :=
  (chkN_sound [(3, 11515860750537, 196697129252256, 19)] (sk_cons near975 sk_nil) 4 39847269033 640707261408 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near977 : Good 4 518014497429 8332695530880 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near978 : Good 4 6734188466577 108328543034016 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near979 : Good 3 573187639167 9705742154640 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near980 : Good 2 360535025036043 6290399332001680 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near981 : Good 2 13339795926333591 232910312108588520 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near982 : Good 2 399511784499399 6952546630107120 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near983 : Good 2 419000164231077 7283620279159840 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near984 : Good 2 18017007061936311 313361208828399480 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near985 : Good 3 9744189865839 165536824526360 19 NB :=
  (good_split (chkN_sound [(2, 360535025036043, 6290399332001680, 39), (2, 13339795926333591, 232910312108588520, 39), (2, 399511784499399, 6952546630107120, 43), (2, 419000164231077, 7283620279159840, 45), (2, 18017007061936311, 313361208828399480, 45)] (sk_cons near980 (sk_cons near981 (sk_cons near982 (sk_cons near983 (sk_cons near984 sk_nil))))) 3 9744189865839 165536824526360 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 9744189865839 165536824526360 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near986 : Good 3 640621479069 10784157949600 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near987 : Good 3 775489158873 12940989539520 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near988 : Good 3 17836250654079 298181967306440 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near989 : Good 4 33716919951 539207897480 17 NB :=
  (good_split (chkN_sound [(3, 573187639167, 9705742154640, 19), (3, 9744189865839, 165536824526360, 19), (3, 640621479069, 10784157949600, 21), (3, 775489158873, 12940989539520, 25), (3, 17836250654079, 298181967306440, 25)] (sk_cons near979 (sk_cons near985 (sk_cons near986 (sk_cons near987 (sk_cons near988 sk_nil))))) 4 33716919951 539207897480 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 33716919951 539207897480 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near990 : Good 3 158233505330043 2685370873999860 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near991 : Good 3 10081359065349 169157220409440 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near992 : Good 3 231871258503027 3897664286934180 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near993 : Good 3 12711278821527 211446525511800 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near994 : Good 4 438319959363 7048217517060 17 NB :=
  (chkN_sound [(3, 158233505330043, 2685370873999860, 21), (3, 10081359065349, 169157220409440, 25), (3, 231871258503027, 3897664286934180, 25), (3, 12711278821527, 211446525511800, 31)] (sk_cons near990 (sk_cons near991 (sk_cons near992 (sk_cons near993 sk_nil)))) 4 438319959363 7048217517060 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near995 : Good 4 5698159471719 91665342571600 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near996 : Good 4 74076073132347 1191687968280620 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near997 : Good 4 4079747314071 65244557364392 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near998 : Good 3 29711648778669 497410187393280 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near999 : Good 3 120605751981 1999606237440 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1000 : Good 3 63800442797949 1057878481793280 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1001 : Good 4 227988189 3615924480 17 NB :=
  (chkN_sound [(3, 29711648778669, 497410187393280, 21), (3, 120605751981, 1999606237440, 25), (3, 63800442797949, 1057878481793280, 25)] (sk_cons near998 (sk_cons near999 (sk_cons near1000 sk_nil))) 4 227988189 3615924480 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1002 : Good 4 2963846457 47265298560 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1003 : Good 4 38530003941 614707161600 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1004 : Good 4 500890051233 7991451381120 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1005 : Good 4 2507870079 40076496320 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1006 : Good 4 32602311027 523857059040 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1007 : Good 4 423830043351 6813004374400 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1008 : Good 4 27586570869 441142786560 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1009 : Good 4 4662130476861 74994273715200 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1010 : Good 4 303452279559 4852871979200 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1011 : Good 4 3944879634267 63433969442400 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1012 : Good 4 51283435245471 824988236464000 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1013 : Good 4 36717725826639 587201125407680 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1014 : Good 2 189956795228343 3306954632172408 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1015 : Good 2 7313633114931 126550126910928 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1016 : Good 2 10012363734340539 173373673867971360 39 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1017 : Good 2 8104296154383 139871192901552 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1018 : Good 2 332276142329703 5738049175461288 43 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1019 : Good 2 365483989986687 6304194480062808 45 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1020 : Good 3 197665759863 3330266497656 19 NB :=
  (good_split (chkN_sound [(2, 189956795228343, 3306954632172408, 33), (2, 7313633114931, 126550126910928, 39), (2, 10012363734340539, 173373673867971360, 39), (2, 8104296154383, 139871192901552, 43), (2, 332276142329703, 5738049175461288, 43), (2, 365483989986687, 6304194480062808, 45)] (sk_cons near1014 (sk_cons near1015 (sk_cons near1016 (sk_cons near1017 (sk_cons near1018 (sk_cons near1019 sk_nil)))))) 3 197665759863 3330266497656 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 197665759863 3330266497656 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1021 : Good 3 12995326773 216955472160 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1022 : Good 3 361817255943 5998818805224 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1023 : Good 3 191401328393847 3173635494530088 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1024 : Good 4 683964567 10847773608 17 NB :=
  (chkN_sound [(3, 197665759863, 3330266497656, 19), (3, 12995326773, 216955472160, 21), (3, 361817255943, 5998818805224, 25), (3, 191401328393847, 3173635494530088, 25)] (sk_cons near1020 (sk_cons near1021 (sk_cons near1022 (sk_cons near1023 sk_nil)))) 4 683964567 10847773608 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1025 : Good 4 8891539371 141795897876 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1026 : Good 4 115590011823 1844121513360 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1027 : Good 4 1502670153699 23974354514652 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1028 : Good 3 2174323358493 36910453682354 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1029 : Good 3 3979989815373 66486908424566 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1030 : Good 3 218184696873 3606884724660 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1031 : Good 3 183493330070193 3036996938163720 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1032 : Good 3 233231917347 3847343706304 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1033 : Good 3 7230189437757 119387884386246 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1034 : Good 4 7523610237 120229490822 17 NB :=
  (good_split (chkN_sound [(3, 2174323358493, 36910453682354, 19), (3, 3979989815373, 66486908424566, 25), (3, 218184696873, 3606884724660, 31), (3, 183493330070193, 3036996938163720, 31), (3, 233231917347, 3847343706304, 33), (3, 7230189437757, 119387884386246, 33)] (sk_cons near1028 (sk_cons near1029 (sk_cons near1030 (sk_cons near1031 (sk_cons near1032 (sk_cons near1033 sk_nil)))))) 4 7523610237 120229490822 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 7523610237 120229490822 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1035 : Good 4 97806933081 1571571201459 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1036 : Good 4 1271490130053 20439013439740 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1037 : Good 3 23917556943423 406292512714032 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1038 : Good 4 82759712607 1323428380176 17 NB :=
  (chkN_sound [(3, 23917556943423, 406292512714032, 19)] (sk_cons near1037 sk_nil) 4 82759712607 1323428380176 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1039 : Good 4 1075876263891 17299099540872 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1040 : Good 4 13986391430583 224982824629920 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1041 : Good 3 17296779934863 291172323261400 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1042 : Good 3 20938207289571 349406787913680 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1043 : Good 3 481578767660133 8050914738177710 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1044 : Good 3 874852921968597 14456705849928510 33 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1045 : Good 4 910356838677 14558616163070 17 NB :=
  (good_split (chkN_sound [(3, 17296779934863, 291172323261400, 21), (3, 20938207289571, 349406787913680, 25), (3, 481578767660133, 8050914738177710, 25), (3, 874852921968597, 14456705849928510, 33)] (sk_cons near1041 (sk_cons near1042 (sk_cons near1043 (sk_cons near1044 sk_nil)))) 4 910356838677 14558616163070 17 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 910356838677 14558616163070 33 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1046 : Good 4 11834638902801 190301911274415 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1047 : Good 3 1778991838767 29972398685208 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1048 : Good 3 802214517024063 13430075360051784 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1049 : Good 3 3256355303487 53989369618632 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1050 : Good 3 1722611955544623 28562719647371784 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1051 : Good 4 6155681103 97629963144 17 NB :=
  (good_split (chkN_sound [(3, 1778991838767, 29972398685208, 19), (3, 802214517024063, 13430075360051784, 21), (3, 3256355303487, 53989369618632, 25), (3, 1722611955544623, 28562719647371784, 25)] (sk_cons near1047 (sk_cons near1048 (sk_cons near1049 (sk_cons near1050 sk_nil)))) 4 6155681103 97629963144 17 29 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 6155681103 97629963144 29 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1052 : Good 4 80023854339 1276163089668 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1053 : Good 4 1040310106407 16597093734480 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1054 : Good 3 19568910226437 332194085427722 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1055 : Good 4 67712492133 1082065424846 17 NB :=
  (chkN_sound [(3, 19568910226437, 332194085427722, 19)] (sk_cons near1054 sk_nil) 4 67712492133 1082065424846 17 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1056 : Good 4 880262397729 14144140910487 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1057 : Good 4 744837413463 11910855503568 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1058 : Good 4 8193211548093 131027546369510 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1059 : Good 4 166203389781 2636009007072 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1060 : Good 4 1828237287591 29215766495048 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1061 : Good 4 498610169343 7908027021384 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1062 : Good 4 5484711862773 87647299487006 17 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1063 : Good 3 1630827 26819520 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1064 : Good 3 4038089103873 66592252652016 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1065 : Good 4 85833 1340976 19 NB :=
  (good_split (chkN_sound [(3, 1630827, 26819520, 21), (3, 4038089103873, 66592252652016, 21)] (sk_cons near1063 (sk_cons near1064 sk_nil)) 4 85833 1340976 19 21 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 85833 1340976 21 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1066 : Good 3 61421460579963 1013108687398080 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1067 : Good 3 1167007751019297 19249065448184208 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1068 : Good 3 570531951 9302896512 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1069 : Good 3 13122234873 214354240464 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1070 : Good 3 6941662247817 113402696101968 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1071 : Good 4 24805737 387620688 19 NB :=
  (good_split (chkN_sound [(3, 61421460579963, 1013108687398080, 21), (3, 1167007751019297, 19249065448184208, 21), (3, 570531951, 9302896512, 25), (3, 13122234873, 214354240464, 25), (3, 6941662247817, 113402696101968, 25)] (sk_cons near1066 (sk_cons near1067 (sk_cons near1068 (sk_cons near1069 (sk_cons near1070 sk_nil))))) 4 24805737 387620688 19 27 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 24805737 387620688 27 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1072 : Good 4 7168857993 112022457456 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1073 : Good 4 944163 14862484 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1074 : Good 4 272863107 4296129292 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1075 : Good 3 197330067 3271981440 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1076 : Good 3 25716251661507 427592350523520 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1077 : Good 3 488608781568633 8124254823545952 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1078 : Good 3 238873239 3926377728 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1079 : Good 3 5494084497 90470286816 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1080 : Good 3 126363943431 2080980195840 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1081 : Good 3 2906370698913 47862708103392 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1082 : Good 3 1537470099724977 25319376513072096 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1083 : Good 4 10385793 163599072 19 NB :=
  (good_split (chkN_sound [(3, 197330067, 3271981440, 21), (3, 25716251661507, 427592350523520, 21), (3, 488608781568633, 8124254823545952, 21), (3, 238873239, 3926377728, 25), (3, 5494084497, 90470286816, 25), (3, 126363943431, 2080980195840, 25), (3, 2906370698913, 47862708103392, 25), (3, 1537470099724977, 25319376513072096, 25)] (sk_cons near1075 (sk_cons near1076 (sk_cons near1077 (sk_cons near1078 (sk_cons near1079 (sk_cons near1080 (sk_cons near1081 (sk_cons near1082 sk_nil)))))))) 4 10385793 163599072 19 27 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 10385793 163599072 27 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1084 : Good 4 3001494177 47289723936 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1085 : Good 4 867431817153 13666739809632 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1086 : Good 4 6720219 105519960 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1087 : Good 3 2170630737 35994030800 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1088 : Good 3 14888356225083 247568743543940 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1089 : Good 3 282878768276577 4703807927036400 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1090 : Good 4 114243723 1799701540 19 NB :=
  (good_split (chkN_sound [(3, 2170630737, 35994030800, 21), (3, 14888356225083, 247568743543940, 21), (3, 282878768276577, 4703807927036400, 21)] (sk_cons near1087 (sk_cons near1088 (sk_cons near1089 sk_nil))) 4 114243723 1799701540 19 21 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 114243723 1799701540 21 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1091 : Good 4 33016435947 520219265020 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1092 : Good 4 813146499 12767993784 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1093 : Good 3 7312626465507 120424170705748 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1094 : Good 3 168190408706661 2769973691459520 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1095 : Good 3 3868379400253203 63709612668796276 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1096 : Good 4 13823490483 217765227316 19 NB :=
  (chkN_sound [(3, 7312626465507, 120424170705748, 25), (3, 168190408706661, 2769973691459520, 25), (3, 3868379400253203, 63709612668796276, 25)] (sk_cons near1093 (sk_cons near1094 (sk_cons near1095 sk_nil))) 4 13823490483 217765227316 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1097 : Good 4 3994988749587 62946918688108 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1098 : Good 4 152058395313 2395417612224 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1099 : Good 3 4892481 80532240 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1100 : Good 3 637593016401 10524194719920 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1101 : Good 3 12114267311619 199959703705092 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1102 : Good 3 5922477 96638688 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1103 : Good 3 136216971 2226716436 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1104 : Good 3 3132990333 51218504640 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1105 : Good 3 72058777659 1178029633332 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1106 : Good 4 257499 4026612 19 NB :=
  (chkN_sound [(3, 4892481, 80532240, 21), (3, 637593016401, 10524194719920, 21), (3, 12114267311619, 199959703705092, 21), (3, 5922477, 96638688, 25), (3, 136216971, 2226716436, 25), (3, 3132990333, 51218504640, 25), (3, 72058777659, 1178029633332, 25)] (sk_cons near1099 (sk_cons near1100 (sk_cons near1101 (sk_cons near1102 (sk_cons near1103 (sk_cons near1104 (sk_cons near1105 sk_nil))))))) 4 257499 4026612 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1107 : Good 3 39366704619 643651606668 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1108 : Good 4 74417211 1163926956 19 NB :=
  (chkN_sound [(3, 39366704619, 643651606668, 25)] (sk_cons near1107 sk_nil) 4 74417211 1163926956 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1109 : Good 4 21506573979 336375126372 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1110 : Good 4 2832489 44628283 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1111 : Good 4 818589321 12900190429 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1112 : Good 3 591990201 9824933280 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1113 : Good 3 1465826344705899 24395083852021224 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1114 : Good 3 16482253491 271659405192 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1115 : Good 3 379091830293 6248657566080 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1116 : Good 3 8719112096739 143719615266504 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1117 : Good 4 31157379 491246664 19 NB :=
  (chkN_sound [(3, 591990201, 9824933280, 21), (3, 1465826344705899, 24395083852021224, 21), (3, 16482253491, 271659405192, 25), (3, 379091830293, 6248657566080, 25), (3, 8719112096739, 143719615266504, 25)] (sk_cons near1112 (sk_cons near1113 (sk_cons near1114 (sk_cons near1115 (sk_cons near1116 sk_nil))))) 4 31157379 491246664 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1118 : Good 4 9004482531 141999088632 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1119 : Good 4 2602295451459 41037765417384 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1120 : Good 4 20160657 316849770 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1121 : Good 3 6511892211 108080977100 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1122 : Good 3 44665068675249 743386364542655 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1123 : Good 3 7882816887 129697172520 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1124 : Good 3 181304788401 2988439016815 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1125 : Good 3 4170010133223 68739501435600 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1126 : Good 3 95910233064129 1581013937067655 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1127 : Good 4 342731169 5404048855 19 NB :=
  (chkN_sound [(3, 6511892211, 108080977100, 21), (3, 44665068675249, 743386364542655, 21), (3, 7882816887, 129697172520, 25), (3, 181304788401, 2988439016815, 25), (3, 4170010133223, 68739501435600, 25), (3, 95910233064129, 1581013937067655, 25)] (sk_cons near1121 (sk_cons near1122 (sk_cons near1123 (sk_cons near1124 (sk_cons near1125 (sk_cons near1126 sk_nil)))))) 4 342731169 5404048855 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1128 : Good 4 99049307841 1562086968865 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1129 : Good 4 2439439497 38339058258 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1130 : Good 4 41470471449 653893938067 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1131 : Good 4 456175185939 7192833654288 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1132 : Good 3 100672581537 1662221094720 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1133 : Good 3 1912779049203 31582212883200 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1134 : Good 3 36342801934857 600062056864320 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1135 : Good 3 17767431 290004480 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1136 : Good 3 408650913 6682186560 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1137 : Good 3 9398970999 153702374400 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1138 : Good 3 216176332977 3535166694720 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1139 : Good 4 772497 12083520 19 NB :=
  (chkN_sound [(3, 100672581537, 1662221094720, 21), (3, 1912779049203, 31582212883200, 21), (3, 36342801934857, 600062056864320, 21), (3, 17767431, 290004480, 25), (3, 408650913, 6682186560, 25), (3, 9398970999, 153702374400, 25), (3, 216176332977, 3535166694720, 25)] (sk_cons near1132 (sk_cons near1133 (sk_cons near1134 (sk_cons near1135 (sk_cons near1136 (sk_cons near1137 (sk_cons near1138 sk_nil))))))) 4 772497 12083520 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1140 : Good 4 223251633 3492845760 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1141 : Good 4 64519721937 1009433133120 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1142 : Good 4 8497467 133925680 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1143 : Good 4 2455767963 38712373840 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1144 : Good 3 12181382365977 202790973555840 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1145 : Good 3 49446760473 815226760320 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1146 : Good 3 1137275490879 18751689676800 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1147 : Good 3 26157336290217 431290336755840 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1148 : Good 3 2279691949293 37238025254400 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1149 : Good 3 66111066529497 1079904206567040 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1150 : Good 4 93472137 1474189440 19 NB :=
  (chkN_sound [(3, 12181382365977, 202790973555840, 21), (3, 49446760473, 815226760320, 25), (3, 1137275490879, 18751689676800, 25), (3, 26157336290217, 431290336755840, 25), (3, 2279691949293, 37238025254400, 31), (3, 66111066529497, 1079904206567040, 31)] (sk_cons near1144 (sk_cons near1145 (sk_cons near1146 (sk_cons near1147 (sk_cons near1148 (sk_cons near1149 sk_nil)))))) 4 93472137 1474189440 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1151 : Good 4 27013447593 426127182720 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1152 : Good 4 60481971 950839200 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1153 : Good 3 19535676633 324341816000 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1154 : Good 3 287730699192387 4744488301538800 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1155 : Good 4 1028193507 16217090800 19 NB :=
  (good_split (chkN_sound [(3, 19535676633, 324341816000, 21), (3, 287730699192387, 4744488301538800, 25)] (sk_cons near1153 (sk_cons near1154 sk_nil)) 4 1028193507 16217090800 19 29 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1028193507 16217090800 29 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1156 : Good 4 297147923523 4687690080400 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1157 : Good 4 124411414347 1962280070320 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1158 : Good 3 44032329 725084880 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1159 : Good 3 1225952739 20048596932 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1160 : Good 3 28196912997 461153983680 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1161 : Good 3 648528998931 10606577878884 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1162 : Good 4 2317491 36254244 19 NB :=
  (chkN_sound [(3, 44032329, 725084880, 21), (3, 1225952739, 20048596932, 25), (3, 28196912997, 461153983680, 25), (3, 648528998931, 10606577878884, 25)] (sk_cons near1158 (sk_cons near1159 (sk_cons near1160 (sk_cons near1161 sk_nil)))) 4 2317491 36254244 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1163 : Good 4 669754899 10479602172 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1164 : Good 4 193559165811 3028607153364 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1165 : Good 4 25492401 401817871 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1166 : Good 4 7367303889 116148924073 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1167 : Good 3 5327911809 88460355360 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1168 : Good 4 280416411 4423017768 19 NB :=
  (chkN_sound [(3, 5327911809, 88460355360, 21)] (sk_cons near1167 sk_nil) 4 280416411 4423017768 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1169 : Good 4 81040342779 1278511464984 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1170 : Good 4 181445913 2852807490 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1171 : Good 3 58607029899 973124332700 21 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1172 : Good 3 37530091199007 618907075597200 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1173 : Good 3 863192097577161 14234911394952235 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1174 : Good 3 2594132218161 42379564689085 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1175 : Good 3 75229834326669 1229056032200100 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1176 : Good 3 2181665195473401 35642673590019535 31 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1177 : Good 4 3084580521 48656216635 19 NB :=
  (chkN_sound [(3, 58607029899, 973124332700, 21), (3, 37530091199007, 618907075597200, 25), (3, 863192097577161, 14234911394952235, 25), (3, 2594132218161, 42379564689085, 31), (3, 75229834326669, 1229056032200100, 31), (3, 2181665195473401, 35642673590019535, 31)] (sk_cons near1171 (sk_cons near1172 (sk_cons near1173 (sk_cons near1174 (sk_cons near1175 (sk_cons near1176 sk_nil)))))) 4 3084580521 48656216635 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1178 : Good 4 891443770569 14064499415005 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1179 : Good 4 373234243041 5887438467079 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1180 : Good 4 20857419 326302932 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1181 : Good 4 2523747699 39808957704 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1182 : Good 4 27761224689 437925726655 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1183 : Good 3 33100723953 541338601440 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1184 : Good 3 761316650919 12451766745600 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1185 : Good 3 17510282971137 286391614061280 25 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1186 : Good 4 62572257 978912480 19 NB :=
  (chkN_sound [(3, 33100723953, 541338601440, 25), (3, 761316650919, 12451766745600, 25), (3, 17510282971137, 286391614061280, 25)] (sk_cons near1183 (sk_cons near1184 (sk_cons near1185 sk_nil))) 4 62572257 978912480 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1187 : Good 4 18083382273 282963102240 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1188 : Good 4 688294827 10849613320 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1189 : Good 4 7571243097 119427322560 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1190 : Good 4 2188089255033 34521498473280 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1191 : Good 4 4899039651 77029570800 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1192 : Good 4 83283674067 1313782124200 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1193 : Good 4 187716771 2936741124 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1194 : Good 4 54250146819 848890371612 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1195 : Good 4 2064884481 32548880791 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1196 : Good 4 22713729291 358282417128 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1197 : Good 4 249851022201 3941351316835 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1198 : Good 4 563150313 8810227056 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1199 : Good 4 162750440457 2546672179728 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1200 : Good 4 6194653443 97646683204 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1201 : Good 4 68141187873 1074847700832 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1202 : Good 4 749553066603 11824058894740 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1203 : Good 4 15205058451 237876178404 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1204 : Good 4 1839812072571 29020893765288 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1205 : Good 4 136845526059 2140885620372 19 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1206 : Good 4 7510833 117244400 23 NB :=
  check_exact (by decide +kernel) rfl (by decide)

set_option maxHeartbeats 3000000 in
private theorem near1207 : Good 4 22532499 352055300 23 NB :=
  check_exact (by decide +kernel) rfl (by decide)

/- Exponent rows for 11ᵃ·pᵇ and the shared interval certificate. -/
set_option maxHeartbeats 3000000 in
private theorem row_13_4_1 : Row 4 13 1 :=
  row_of_checks (by decide) 11 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_2 : Row 4 13 2 :=
  row_of_checks (by decide) 10 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_3 : Row 4 13 3 :=
  row_of_checks (by decide) 9 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_4 : Row 4 13 4 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_5 : Row 4 13 5 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_6 : Row 4 13 6 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_7 : Row 4 13 7 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_8 : Row 4 13 8 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_9 : Row 4 13 9 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_10 : Row 4 13 10 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_11 : Row 4 13 11 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_4_12 : Row 4 13 12 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_1 : Row 5 13 1 :=
  row_of_checks (by decide) 11 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_2 : Row 5 13 2 :=
  row_of_checks (by decide) 10 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_3 : Row 5 13 3 :=
  row_of_checks (by decide) 9 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_4 : Row 5 13 4 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_5 : Row 5 13 5 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_6 : Row 5 13 6 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_7 : Row 5 13 7 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_8 : Row 5 13 8 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_9 : Row 5 13 9 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_10 : Row 5 13 10 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_11 : Row 5 13 11 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_5_12 : Row 5 13 12 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_1 : Row 6 13 1 :=
  row_of_checks (by decide) 10 [(4, 11583, 183624, 17), (4, 150579, 2400228, 17), (4, 1957527, 31216080, 17), (4, 25447851, 405822156, 17), (4, 330822063, 5275701144, 17), (4, 4300686819, 68584127988, 17), (4, 55908928647, 891593676960, 17)]
    (sk_cons near40 (sk_cons near63 (sk_cons near77 (sk_cons near99 (sk_cons near101 (sk_cons near109 (sk_cons near110 sk_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_2 : Row 6 13 2 :=
  row_of_checks (by decide) 9 [(4, 127413, 2035166, 17), (4, 1656369, 26602527, 17), (4, 21532797, 345978220, 17), (4, 279926361, 4497862229, 17), (4, 3639042693, 58472354346, 17), (4, 47307555009, 760140751867, 17), (4, 614998215117, 9881829919640, 17)]
    (sk_cons near148 (sk_cons near170 (sk_cons near173 (sk_cons near195 (sk_cons near198 (sk_cons near202 (sk_cons near203 sk_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_3 : Row 6 13 3 :=
  row_of_checks (by decide) 9 [(4, 1401543, 22402128, 17), (4, 18220059, 292827816, 17), (4, 236860767, 3808361760, 17), (4, 3079189971, 49510303032, 17), (4, 40029469623, 643635539568, 17), (4, 520383105099, 8367263614536, 17), (4, 6764980366287, 108774428589120, 17)]
    (sk_cons near242 (sk_cons near249 (sk_cons near261 (sk_cons near275 (sk_cons near277 (sk_cons near278 (sk_cons near279 sk_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_4 : Row 6 13 4 :=
  row_of_checks (by decide) 8 [(4, 15416973, 246438710, 17), (4, 200420649, 3221305995, 17), (4, 2605468437, 41894580700, 17), (4, 33871089681, 544647151865, 17), (4, 440324165853, 7080430577010, 17), (4, 5724214156089, 92045615103895, 17)]
    (sk_cons near325 (sk_cons near348 (sk_cons near359 (sk_cons near375 (sk_cons near381 (sk_cons near382 sk_nil)))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_5 : Row 6 13 5 :=
  row_of_checks (by decide) 7 [(4, 169586703, 2710841112, 17)]
    (sk_cons near383 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_6 : Row 6 13 6 :=
  row_of_checks (by decide) 6 [(4, 1865453733, 29819267534, 17), (4, 24250898529, 389780425623, 17), (4, 315261680877, 5069275480780, 17), (4, 4098401851401, 65902711197821, 17)]
    (sk_cons near398 (sk_cons near402 (sk_cons near404 (sk_cons near405 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_7 : Row 6 13 7 :=
  row_of_checks (by decide) 5 [(4, 20519991063, 328011958176, 17), (4, 266759883819, 4287584881872, 17), (4, 3467878489647, 55762032889920, 17)]
    (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_8 : Row 6 13 8 :=
  row_of_checks (by decide) 4 [(4, 225719901693, 3608131555238, 17), (4, 2934358722009, 47163433900611, 17)]
    (sk_cons near413 (sk_cons near414 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_9 : Row 6 13 9 :=
  row_of_checks (by decide) 3 [(4, 2482918918623, 39689447122920, 17)]
    (sk_cons near415 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_10 : Row 6 13 10 :=
  row_of_checks (by decide) 2 [(4, 27312108104853, 436583918367422, 17)]
    (sk_cons near416 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_6_11 : Row 6 13 11 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_1 : Row 7 13 1 :=
  row_of_checks (by decide) 10 [(4, 34749, 551040, 17), (4, 451737, 7202880, 17), (4, 5872581, 93676800, 17), (4, 76343553, 1217837760, 17), (4, 992466189, 15831930240, 17), (4, 12902060457, 205815132480, 17), (4, 167726785941, 2675596761600, 17)]
    (sk_cons near448 (sk_cons near457 (sk_cons near470 (sk_cons near490 (sk_cons near492 (sk_cons near495 (sk_cons near496 sk_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_2 : Row 7 13 2 :=
  row_of_checks (by decide) 9 [(4, 382239, 6107360, 17), (4, 4969107, 79831920, 17), (4, 64598391, 1038251200, 17), (4, 839779083, 13497701840, 17), (4, 10917128079, 175470560160, 17), (4, 141922665027, 2281117718320, 17), (4, 1844994645351, 29654530774400, 17)]
    (sk_cons near526 (sk_cons near540 (sk_cons near542 (sk_cons near561 (sk_cons near563 (sk_cons near565 (sk_cons near566 sk_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_3 : Row 7 13 3 :=
  row_of_checks (by decide) 8 [(4, 4204629, 67226880, 17), (4, 54660177, 878751360, 17), (4, 710582301, 11428569600, 17), (4, 9237569913, 148576206720, 17), (4, 120088408869, 1931495489280, 17), (4, 1561149315297, 25109446162560, 17), (4, 20294941098861, 326422804915200, 17)]
    (sk_cons near596 (sk_cons near601 (sk_cons near610 (sk_cons near615 (sk_cons near616 (sk_cons near617 (sk_cons near618 sk_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_4 : Row 7 13 4 :=
  row_of_checks (by decide) 7 [(4, 46250919, 739541600, 17), (4, 601261947, 9666865200, 17), (4, 7816405311, 125722072000, 17), (4, 101613269043, 1634439760400, 17), (4, 1320972497559, 21247769709600, 17), (4, 17172642468267, 276221059049200, 17)]
    (sk_cons near650 (sk_cons near667 (sk_cons near674 (sk_cons near680 (sk_cons near681 (sk_cons near682 sk_nil)))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_5 : Row 7 13 5 :=
  row_of_checks (by decide) 6 [(4, 508760109, 8135003520, 17)]
    (sk_cons near683 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_6 : Row 7 13 6 :=
  row_of_checks (by decide) 5 [(4, 5596361199, 89485084640, 17), (4, 72752695587, 1169697892080, 17), (4, 945785042631, 15212464388800, 17), (4, 12295205554203, 197768428846160, 17)]
    (sk_cons near702 (sk_cons near707 (sk_cons near708 (sk_cons near709 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_7 : Row 7 13 7 :=
  row_of_checks (by decide) 4 [(4, 61559973189, 984335976960, 17), (4, 800279651457, 12866677413120, 17), (4, 10403635468941, 167337116083200, 17)]
    (sk_cons near711 (sk_cons near712 (sk_cons near713 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_8 : Row 7 13 8 :=
  row_of_checks (by decide) 3 [(4, 677159705079, 10827695792480, 17)]
    (sk_cons near714 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_9 : Row 7 13 9 :=
  row_of_checks (by decide) 3 [(4, 7448756755869, 119104653763200, 17)]
    (sk_cons near715 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_10 : Row 7 13 10 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_7_11 : Row 7 13 11 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_1 : Row 8 13 1 :=
  row_of_checks (by decide) 10 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_2 : Row 8 13 2 :=
  row_of_checks (by decide) 9 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_3 : Row 8 13 3 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_4 : Row 8 13 4 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_5 : Row 8 13 5 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_6 : Row 8 13 6 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_7 : Row 8 13 7 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_8 : Row 8 13 8 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_9 : Row 8 13 9 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_8_10 : Row 8 13 10 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_1 : Row 9 13 1 :=
  row_of_checks (by decide) 9 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_2 : Row 9 13 2 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_3 : Row 9 13 3 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_4 : Row 9 13 4 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_5 : Row 9 13 5 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_6 : Row 9 13 6 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_7 : Row 9 13 7 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_8 : Row 9 13 8 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_9 : Row 9 13 9 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_9_10 : Row 9 13 10 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_10_1 : Row 10 13 1 :=
  row_of_checks (by decide) 9 [(4, 938223, 14880264, 17), (4, 12196899, 194506308, 17), (4, 158559687, 2529644880, 17), (4, 2061275931, 32886446316, 17), (4, 26796587103, 427524864984, 17), (4, 348355632339, 5557824307668, 17)]
    (sk_cons near734 (sk_cons near736 (sk_cons near737 (sk_cons near743 (sk_cons near744 (sk_cons near745 sk_nil)))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_10_2 : Row 10 13 2 :=
  row_of_checks (by decide) 8 [(4, 10320453, 164922926, 17), (4, 134165889, 2155778247, 17), (4, 22674035241, 364491446669, 17), (4, 294762458133, 4738400586906, 17)]
    (sk_cons near749 (sk_cons near751 (sk_cons near753 (sk_cons near754 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_10_3 : Row 10 13 3 :=
  row_of_checks (by decide) 7 [(4, 113524983, 1815392208, 17), (4, 1475824779, 23729769576, 17), (4, 19185722127, 308616675360, 17), (4, 249414387651, 4012146450552, 17)]
    (sk_cons near769 (sk_cons near772 (sk_cons near773 (sk_cons near774 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_10_4 : Row 10 13 4 :=
  row_of_checks (by decide) 6 [(4, 1248774813, 19970554310, 17), (4, 16234072569, 261043674195, 17), (4, 211042943397, 3394994232700, 17), (4, 2743558264161, 44136351493265, 17)]
    (sk_cons near784 (sk_cons near787 (sk_cons near788 (sk_cons near789 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_10_5 : Row 10 13 5 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_10_6 : Row 10 13 6 :=
  row_of_checks (by decide) 4 [(4, 151101752373, 2416451951774, 17), (4, 1964322780849, 31586479083903, 17)]
    (sk_cons near791 (sk_cons near792 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_10_7 : Row 10 13 7 :=
  row_of_checks (by decide) 3 [(4, 1662119276103, 26580972709536, 17)]
    (sk_cons near793 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_10_8 : Row 10 13 8 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_10_9 : Row 10 13 9 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_11_1 : Row 11 13 1 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_11_2 : Row 11 13 2 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_11_3 : Row 11 13 3 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_11_4 : Row 11 13 4 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_11_5 : Row 11 13 5 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_11_6 : Row 11 13 6 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_11_7 : Row 11 13 7 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_11_8 : Row 11 13 8 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_11_9 : Row 11 13 9 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_12_1 : Row 12 13 1 :=
  row_of_checks (by decide) 8 [(4, 8444007, 133923048, 17), (4, 109772091, 1750565556, 17), (4, 1427037183, 22766918160, 17), (4, 18551483379, 295979502012, 17), (4, 241169283927, 3847743092088, 17), (4, 3135200691051, 50020669763076, 17)]
    (sk_cons near816 (sk_cons near819 (sk_cons near822 (sk_cons near827 (sk_cons near828 (sk_cons near829 sk_nil)))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_12_2 : Row 12 13 2 :=
  row_of_checks (by decide) 7 [(4, 92884077, 1484313782, 17), (4, 1207493001, 19402101579, 17), (4, 15697409013, 252333342940, 17), (4, 204066317169, 3280439480633, 17), (4, 2652862123197, 42645819270642, 17)]
    (sk_cons near845 (sk_cons near856 (sk_cons near857 (sk_cons near859 (sk_cons near860 sk_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_12_3 : Row 12 13 3 :=
  row_of_checks (by decide) 6 [(4, 1021724847, 16338611856, 17), (4, 13282423011, 213568997832, 17), (4, 172671499143, 2777564015520, 17), (4, 2244729488859, 36109499245464, 17)]
    (sk_cons near877 (sk_cons near880 (sk_cons near881 (sk_cons near882 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_12_4 : Row 12 13 4 :=
  row_of_checks (by decide) 5 [(4, 11238973317, 179735890670, 17), (4, 146106653121, 2349404856615, 17), (4, 1899386490573, 30555101413900, 17), (4, 24692024377449, 397229156658605, 17)]
    (sk_cons near895 (sk_cons near897 (sk_cons near898 (sk_cons near899 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_12_5 : Row 12 13 5 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_12_6 : Row 12 13 6 :=
  row_of_checks (by decide) 3 [(4, 1359915771357, 21748176694118, 17), (4, 17678905027641, 284279738215971, 17)]
    (sk_cons near902 (sk_cons near903 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_12_7 : Row 12 13 7 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_12_8 : Row 12 13 8 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_13_1 : Row 13 13 1 :=
  row_of_checks (by decide) 7 [(4, 25332021, 401769312, 17), (4, 329316273, 5251698864, 17), (4, 4281111549, 68300783040, 17), (4, 55654450137, 887938877328, 17), (4, 723507851781, 11543234103072, 17)]
    (sk_cons near925 (sk_cons near927 (sk_cons near929 (sk_cons near931 (sk_cons near932 sk_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_13_2 : Row 13 13 2 :=
  row_of_checks (by decide) 6 [(4, 278652231, 4452943208, 17), (4, 3622479003, 58206329076, 17), (4, 47092227039, 757000345360, 17), (4, 612198951507, 9841322557052, 17)]
    (sk_cons near953 (sk_cons near957 (sk_cons near958 (sk_cons near960 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_13_3 : Row 13 13 3 :=
  row_of_checks (by decide) 6 [(4, 3065174541, 49015856064, 17), (4, 39847269033, 640707261408, 17), (4, 518014497429, 8332695530880, 17), (4, 6734188466577, 108328543034016, 17)]
    (sk_cons near974 (sk_cons near976 (sk_cons near977 (sk_cons near978 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_13_4 : Row 13 13 4 :=
  row_of_checks (by decide) 5 [(4, 33716919951, 539207897480, 17), (4, 438319959363, 7048217517060, 17), (4, 5698159471719, 91665342571600, 17), (4, 74076073132347, 1191687968280620, 17)]
    (sk_cons near989 (sk_cons near994 (sk_cons near995 (sk_cons near996 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_13_5 : Row 13 13 5 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_13_6 : Row 13 13 6 :=
  row_of_checks (by decide) 3 [(4, 4079747314071, 65244557364392, 17)]
    (sk_cons near997 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_13_7 : Row 13 13 7 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_13_8 : Row 13 13 8 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_14_1 : Row 14 13 1 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_14_2 : Row 14 13 2 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_14_3 : Row 14 13 3 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_14_4 : Row 14 13 4 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_14_5 : Row 14 13 5 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_14_6 : Row 14 13 6 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_14_7 : Row 14 13 7 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_15_1 : Row 15 13 1 :=
  row_of_checks (by decide) 7 [(4, 227988189, 3615924480, 17), (4, 2963846457, 47265298560, 17), (4, 38530003941, 614707161600, 17), (4, 500890051233, 7991451381120, 17)]
    (sk_cons near1001 (sk_cons near1002 (sk_cons near1003 (sk_cons near1004 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_15_2 : Row 15 13 2 :=
  row_of_checks (by decide) 6 [(4, 2507870079, 40076496320, 17), (4, 32602311027, 523857059040, 17), (4, 423830043351, 6813004374400, 17)]
    (sk_cons near1005 (sk_cons near1006 (sk_cons near1007 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_15_3 : Row 15 13 3 :=
  row_of_checks (by decide) 5 [(4, 27586570869, 441142786560, 17), (4, 4662130476861, 74994273715200, 17)]
    (sk_cons near1008 (sk_cons near1009 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_15_4 : Row 15 13 4 :=
  row_of_checks (by decide) 4 [(4, 303452279559, 4852871979200, 17), (4, 3944879634267, 63433969442400, 17), (4, 51283435245471, 824988236464000, 17)]
    (sk_cons near1010 (sk_cons near1011 (sk_cons near1012 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_15_5 : Row 15 13 5 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_15_6 : Row 15 13 6 :=
  row_of_checks (by decide) 2 [(4, 36717725826639, 587201125407680, 17)]
    (sk_cons near1013 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_15_7 : Row 15 13 7 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_16_1 : Row 16 13 1 :=
  row_of_checks (by decide) 6 [(4, 683964567, 10847773608, 17), (4, 8891539371, 141795897876, 17), (4, 115590011823, 1844121513360, 17), (4, 1502670153699, 23974354514652, 17)]
    (sk_cons near1024 (sk_cons near1025 (sk_cons near1026 (sk_cons near1027 sk_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_16_2 : Row 16 13 2 :=
  row_of_checks (by decide) 5 [(4, 7523610237, 120229490822, 17), (4, 97806933081, 1571571201459, 17), (4, 1271490130053, 20439013439740, 17)]
    (sk_cons near1034 (sk_cons near1035 (sk_cons near1036 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_16_3 : Row 16 13 3 :=
  row_of_checks (by decide) 4 [(4, 82759712607, 1323428380176, 17), (4, 1075876263891, 17299099540872, 17), (4, 13986391430583, 224982824629920, 17)]
    (sk_cons near1038 (sk_cons near1039 (sk_cons near1040 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_16_4 : Row 16 13 4 :=
  row_of_checks (by decide) 3 [(4, 910356838677, 14558616163070, 17), (4, 11834638902801, 190301911274415, 17)]
    (sk_cons near1045 (sk_cons near1046 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_16_5 : Row 16 13 5 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_16_6 : Row 16 13 6 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_16_7 : Row 16 13 7 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_17_1 : Row 17 13 1 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_17_2 : Row 17 13 2 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_17_3 : Row 17 13 3 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_17_4 : Row 17 13 4 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_17_5 : Row 17 13 5 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_17_6 : Row 17 13 6 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_18_1 : Row 18 13 1 :=
  row_of_checks (by decide) 5 [(4, 6155681103, 97629963144, 17), (4, 80023854339, 1276163089668, 17), (4, 1040310106407, 16597093734480, 17)]
    (sk_cons near1051 (sk_cons near1052 (sk_cons near1053 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_18_2 : Row 18 13 2 :=
  row_of_checks (by decide) 4 [(4, 67712492133, 1082065424846, 17), (4, 880262397729, 14144140910487, 17)]
    (sk_cons near1055 (sk_cons near1056 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_18_3 : Row 18 13 3 :=
  row_of_checks (by decide) 3 [(4, 744837413463, 11910855503568, 17)]
    (sk_cons near1057 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_18_4 : Row 18 13 4 :=
  row_of_checks (by decide) 2 [(4, 8193211548093, 131027546369510, 17)]
    (sk_cons near1058 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_18_5 : Row 18 13 5 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_18_6 : Row 18 13 6 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_19_1 : Row 19 13 1 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_19_2 : Row 19 13 2 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_19_3 : Row 19 13 3 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_19_4 : Row 19 13 4 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_19_5 : Row 19 13 5 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_20_1 : Row 20 13 1 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_20_2 : Row 20 13 2 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_20_3 : Row 20 13 3 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_20_4 : Row 20 13 4 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_20_5 : Row 20 13 5 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_21_1 : Row 21 13 1 :=
  row_of_checks (by decide) 4 [(4, 166203389781, 2636009007072, 17)]
    (sk_cons near1059 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_21_2 : Row 21 13 2 :=
  row_of_checks (by decide) 3 [(4, 1828237287591, 29215766495048, 17)]
    (sk_cons near1060 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_21_3 : Row 21 13 3 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_21_4 : Row 21 13 4 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_22_1 : Row 22 13 1 :=
  row_of_checks (by decide) 4 [(4, 498610169343, 7908027021384, 17)]
    (sk_cons near1061 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_22_2 : Row 22 13 2 :=
  row_of_checks (by decide) 3 [(4, 5484711862773, 87647299487006, 17)]
    (sk_cons near1062 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_22_3 : Row 22 13 3 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_22_4 : Row 22 13 4 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_23_1 : Row 23 13 1 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_23_2 : Row 23 13 2 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_23_3 : Row 23 13 3 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_24_1 : Row 24 13 1 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_24_2 : Row 24 13 2 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_24_3 : Row 24 13 3 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_25_1 : Row 25 13 1 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_25_2 : Row 25 13 2 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_26_1 : Row 26 13 1 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_26_2 : Row 26 13 2 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_27_1 : Row 27 13 1 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_28_1 : Row 28 13 1 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_13_29_1 : Row 29 13 1 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_1 : Row 4 17 1 :=
  row_of_checks (by decide) 10 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_2 : Row 4 17 2 :=
  row_of_checks (by decide) 9 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_3 : Row 4 17 3 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_4 : Row 4 17 4 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_5 : Row 4 17 5 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_6 : Row 4 17 6 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_7 : Row 4 17 7 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_8 : Row 4 17 8 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_9 : Row 4 17 9 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_10 : Row 4 17 10 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_11 : Row 4 17 11 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_4_12 : Row 4 17 12 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_1 : Row 5 17 1 :=
  row_of_checks (by decide) 10 [(4, 85833, 1340976, 19), (4, 24805737, 387620688, 19), (4, 7168857993, 112022457456, 19)]
    (sk_cons near1065 (sk_cons near1071 (sk_cons near1072 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_2 : Row 5 17 2 :=
  row_of_checks (by decide) 9 [(4, 944163, 14862484, 19), (4, 272863107, 4296129292, 19)]
    (sk_cons near1073 (sk_cons near1074 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_3 : Row 5 17 3 :=
  row_of_checks (by decide) 8 [(4, 10385793, 163599072, 19), (4, 3001494177, 47289723936, 19), (4, 867431817153, 13666739809632, 19)]
    (sk_cons near1083 (sk_cons near1084 (sk_cons near1085 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_4 : Row 5 17 4 :=
  row_of_checks (by decide) 7 [(4, 6720219, 105519960, 19), (4, 114243723, 1799701540, 19), (4, 33016435947, 520219265020, 19)]
    (sk_cons near1086 (sk_cons near1090 (sk_cons near1091 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_5 : Row 5 17 5 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_6 : Row 5 17 6 :=
  row_of_checks (by decide) 5 [(4, 813146499, 12767993784, 19), (4, 13823490483, 217765227316, 19), (4, 3994988749587, 62946918688108, 19)]
    (sk_cons near1092 (sk_cons near1096 (sk_cons near1097 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_7 : Row 5 17 7 :=
  row_of_checks (by decide) 5 [(4, 152058395313, 2395417612224, 19)]
    (sk_cons near1098 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_8 : Row 5 17 8 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_9 : Row 5 17 9 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_10 : Row 5 17 10 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_5_11 : Row 5 17 11 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_1 : Row 6 17 1 :=
  row_of_checks (by decide) 9 [(4, 257499, 4026612, 19), (4, 74417211, 1163926956, 19), (4, 21506573979, 336375126372, 19)]
    (sk_cons near1106 (sk_cons near1108 (sk_cons near1109 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_2 : Row 6 17 2 :=
  row_of_checks (by decide) 8 [(4, 2832489, 44628283, 19), (4, 818589321, 12900190429, 19)]
    (sk_cons near1110 (sk_cons near1111 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_3 : Row 6 17 3 :=
  row_of_checks (by decide) 8 [(4, 31157379, 491246664, 19), (4, 9004482531, 141999088632, 19), (4, 2602295451459, 41037765417384, 19)]
    (sk_cons near1117 (sk_cons near1118 (sk_cons near1119 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_4 : Row 6 17 4 :=
  row_of_checks (by decide) 7 [(4, 20160657, 316849770, 19), (4, 342731169, 5404048855, 19), (4, 99049307841, 1562086968865, 19)]
    (sk_cons near1120 (sk_cons near1127 (sk_cons near1128 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_5 : Row 6 17 5 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_6 : Row 6 17 6 :=
  row_of_checks (by decide) 5 [(4, 2439439497, 38339058258, 19), (4, 41470471449, 653893938067, 19)]
    (sk_cons near1129 (sk_cons near1130 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_7 : Row 6 17 7 :=
  row_of_checks (by decide) 4 [(4, 456175185939, 7192833654288, 19)]
    (sk_cons near1131 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_8 : Row 6 17 8 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_9 : Row 6 17 9 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_10 : Row 6 17 10 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_6_11 : Row 6 17 11 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_1 : Row 7 17 1 :=
  row_of_checks (by decide) 9 [(4, 772497, 12083520, 19), (4, 223251633, 3492845760, 19), (4, 64519721937, 1009433133120, 19)]
    (sk_cons near1139 (sk_cons near1140 (sk_cons near1141 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_2 : Row 7 17 2 :=
  row_of_checks (by decide) 8 [(4, 8497467, 133925680, 19), (4, 2455767963, 38712373840, 19)]
    (sk_cons near1142 (sk_cons near1143 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_3 : Row 7 17 3 :=
  row_of_checks (by decide) 7 [(4, 93472137, 1474189440, 19), (4, 27013447593, 426127182720, 19)]
    (sk_cons near1150 (sk_cons near1151 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_4 : Row 7 17 4 :=
  row_of_checks (by decide) 6 [(4, 60481971, 950839200, 19), (4, 1028193507, 16217090800, 19), (4, 297147923523, 4687690080400, 19)]
    (sk_cons near1152 (sk_cons near1155 (sk_cons near1156 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_5 : Row 7 17 5 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_6 : Row 7 17 6 :=
  row_of_checks (by decide) 5 [(4, 124411414347, 1962280070320, 19)]
    (sk_cons near1157 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_7 : Row 7 17 7 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_8 : Row 7 17 8 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_9 : Row 7 17 9 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_7_10 : Row 7 17 10 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_1 : Row 8 17 1 :=
  row_of_checks (by decide) 8 [(4, 2317491, 36254244, 19), (4, 669754899, 10479602172, 19), (4, 193559165811, 3028607153364, 19)]
    (sk_cons near1162 (sk_cons near1163 (sk_cons near1164 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_2 : Row 8 17 2 :=
  row_of_checks (by decide) 8 [(4, 25492401, 401817871, 19), (4, 7367303889, 116148924073, 19)]
    (sk_cons near1165 (sk_cons near1166 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_3 : Row 8 17 3 :=
  row_of_checks (by decide) 7 [(4, 280416411, 4423017768, 19), (4, 81040342779, 1278511464984, 19)]
    (sk_cons near1168 (sk_cons near1169 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_4 : Row 8 17 4 :=
  row_of_checks (by decide) 6 [(4, 181445913, 2852807490, 19), (4, 3084580521, 48656216635, 19), (4, 891443770569, 14064499415005, 19)]
    (sk_cons near1170 (sk_cons near1177 (sk_cons near1178 sk_nil))) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_5 : Row 8 17 5 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_6 : Row 8 17 6 :=
  row_of_checks (by decide) 4 [(4, 373234243041, 5887438467079, 19)]
    (sk_cons near1179 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_7 : Row 8 17 7 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_8 : Row 8 17 8 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_9 : Row 8 17 9 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_8_10 : Row 8 17 10 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_9_1 : Row 9 17 1 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_9_2 : Row 9 17 2 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_9_3 : Row 9 17 3 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_9_4 : Row 9 17 4 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_9_5 : Row 9 17 5 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_9_6 : Row 9 17 6 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_9_7 : Row 9 17 7 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_9_8 : Row 9 17 8 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_9_9 : Row 9 17 9 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_10_1 : Row 10 17 1 :=
  row_of_checks (by decide) 8 [(4, 20857419, 326302932, 19)]
    (sk_cons near1180 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_10_2 : Row 10 17 2 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_10_3 : Row 10 17 3 :=
  row_of_checks (by decide) 6 [(4, 2523747699, 39808957704, 19)]
    (sk_cons near1181 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_10_4 : Row 10 17 4 :=
  row_of_checks (by decide) 5 [(4, 27761224689, 437925726655, 19)]
    (sk_cons near1182 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_10_5 : Row 10 17 5 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_10_6 : Row 10 17 6 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_10_7 : Row 10 17 7 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_10_8 : Row 10 17 8 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_10_9 : Row 10 17 9 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_11_1 : Row 11 17 1 :=
  row_of_checks (by decide) 7 [(4, 62572257, 978912480, 19), (4, 18083382273, 282963102240, 19)]
    (sk_cons near1186 (sk_cons near1187 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_11_2 : Row 11 17 2 :=
  row_of_checks (by decide) 6 [(4, 688294827, 10849613320, 19)]
    (sk_cons near1188 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_11_3 : Row 11 17 3 :=
  row_of_checks (by decide) 6 [(4, 7571243097, 119427322560, 19), (4, 2188089255033, 34521498473280, 19)]
    (sk_cons near1189 (sk_cons near1190 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_11_4 : Row 11 17 4 :=
  row_of_checks (by decide) 5 [(4, 4899039651, 77029570800, 19), (4, 83283674067, 1313782124200, 19)]
    (sk_cons near1191 (sk_cons near1192 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_11_5 : Row 11 17 5 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_11_6 : Row 11 17 6 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_11_7 : Row 11 17 7 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_11_8 : Row 11 17 8 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_11_9 : Row 11 17 9 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_12_1 : Row 12 17 1 :=
  row_of_checks (by decide) 7 [(4, 187716771, 2936741124, 19), (4, 54250146819, 848890371612, 19)]
    (sk_cons near1193 (sk_cons near1194 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_12_2 : Row 12 17 2 :=
  row_of_checks (by decide) 6 [(4, 2064884481, 32548880791, 19)]
    (sk_cons near1195 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_12_3 : Row 12 17 3 :=
  row_of_checks (by decide) 5 [(4, 22713729291, 358282417128, 19)]
    (sk_cons near1196 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_12_4 : Row 12 17 4 :=
  row_of_checks (by decide) 4 [(4, 249851022201, 3941351316835, 19)]
    (sk_cons near1197 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_12_5 : Row 12 17 5 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_12_6 : Row 12 17 6 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_12_7 : Row 12 17 7 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_12_8 : Row 12 17 8 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_13_1 : Row 13 17 1 :=
  row_of_checks (by decide) 7 [(4, 563150313, 8810227056, 19), (4, 162750440457, 2546672179728, 19)]
    (sk_cons near1198 (sk_cons near1199 sk_nil)) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_13_2 : Row 13 17 2 :=
  row_of_checks (by decide) 6 [(4, 6194653443, 97646683204, 19)]
    (sk_cons near1200 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_13_3 : Row 13 17 3 :=
  row_of_checks (by decide) 5 [(4, 68141187873, 1074847700832, 19)]
    (sk_cons near1201 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_13_4 : Row 13 17 4 :=
  row_of_checks (by decide) 4 [(4, 749553066603, 11824058894740, 19)]
    (sk_cons near1202 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_13_5 : Row 13 17 5 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_13_6 : Row 13 17 6 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_13_7 : Row 13 17 7 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_13_8 : Row 13 17 8 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_14_1 : Row 14 17 1 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_14_2 : Row 14 17 2 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_14_3 : Row 14 17 3 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_14_4 : Row 14 17 4 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_14_5 : Row 14 17 5 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_14_6 : Row 14 17 6 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_14_7 : Row 14 17 7 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_15_1 : Row 15 17 1 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_15_2 : Row 15 17 2 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_15_3 : Row 15 17 3 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_15_4 : Row 15 17 4 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_15_5 : Row 15 17 5 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_15_6 : Row 15 17 6 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_15_7 : Row 15 17 7 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_16_1 : Row 16 17 1 :=
  row_of_checks (by decide) 5 [(4, 15205058451, 237876178404, 19)]
    (sk_cons near1203 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_16_2 : Row 16 17 2 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_16_3 : Row 16 17 3 :=
  row_of_checks (by decide) 4 [(4, 1839812072571, 29020893765288, 19)]
    (sk_cons near1204 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_16_4 : Row 16 17 4 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_16_5 : Row 16 17 5 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_16_6 : Row 16 17 6 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_17_1 : Row 17 17 1 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_17_2 : Row 17 17 2 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_17_3 : Row 17 17 3 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_17_4 : Row 17 17 4 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_17_5 : Row 17 17 5 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_17_6 : Row 17 17 6 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_18_1 : Row 18 17 1 :=
  row_of_checks (by decide) 5 [(4, 136845526059, 2140885620372, 19)]
    (sk_cons near1205 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_18_2 : Row 18 17 2 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_18_3 : Row 18 17 3 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_18_4 : Row 18 17 4 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_18_5 : Row 18 17 5 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_19_1 : Row 19 17 1 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_19_2 : Row 19 17 2 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_19_3 : Row 19 17 3 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_19_4 : Row 19 17 4 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_19_5 : Row 19 17 5 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_20_1 : Row 20 17 1 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_20_2 : Row 20 17 2 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_20_3 : Row 20 17 3 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_20_4 : Row 20 17 4 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_21_1 : Row 21 17 1 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_21_2 : Row 21 17 2 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_21_3 : Row 21 17 3 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_21_4 : Row 21 17 4 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_22_1 : Row 22 17 1 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_22_2 : Row 22 17 2 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_22_3 : Row 22 17 3 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_23_1 : Row 23 17 1 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_23_2 : Row 23 17 2 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_23_3 : Row 23 17 3 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_24_1 : Row 24 17 1 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_24_2 : Row 24 17 2 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_24_3 : Row 24 17 3 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_25_1 : Row 25 17 1 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_25_2 : Row 25 17 2 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_26_1 : Row 26 17 1 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_26_2 : Row 26 17 2 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_27_1 : Row 27 17 1 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_17_28_1 : Row 28 17 1 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_1 : Row 4 19 1 :=
  row_of_checks (by decide) 9 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_2 : Row 4 19 2 :=
  row_of_checks (by decide) 9 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_3 : Row 4 19 3 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_4 : Row 4 19 4 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_5 : Row 4 19 5 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_6 : Row 4 19 6 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_7 : Row 4 19 7 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_8 : Row 4 19 8 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_9 : Row 4 19 9 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_10 : Row 4 19 10 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_4_11 : Row 4 19 11 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_1 : Row 5 19 1 :=
  row_of_checks (by decide) 9 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_2 : Row 5 19 2 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_3 : Row 5 19 3 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_4 : Row 5 19 4 :=
  row_of_checks (by decide) 7 [(4, 7510833, 117244400, 23)]
    (sk_cons near1206 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_5 : Row 5 19 5 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_6 : Row 5 19 6 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_7 : Row 5 19 7 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_8 : Row 5 19 8 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_9 : Row 5 19 9 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_10 : Row 5 19 10 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_5_11 : Row 5 19 11 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_1 : Row 6 19 1 :=
  row_of_checks (by decide) 9 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_2 : Row 6 19 2 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_3 : Row 6 19 3 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_4 : Row 6 19 4 :=
  row_of_checks (by decide) 6 [(4, 22532499, 352055300, 23)]
    (sk_cons near1207 sk_nil) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_5 : Row 6 19 5 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_6 : Row 6 19 6 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_7 : Row 6 19 7 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_8 : Row 6 19 8 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_9 : Row 6 19 9 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_6_10 : Row 6 19 10 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_1 : Row 7 19 1 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_2 : Row 7 19 2 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_3 : Row 7 19 3 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_4 : Row 7 19 4 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_5 : Row 7 19 5 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_6 : Row 7 19 6 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_7 : Row 7 19 7 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_8 : Row 7 19 8 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_9 : Row 7 19 9 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_7_10 : Row 7 19 10 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_1 : Row 8 19 1 :=
  row_of_checks (by decide) 8 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_2 : Row 8 19 2 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_3 : Row 8 19 3 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_4 : Row 8 19 4 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_5 : Row 8 19 5 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_6 : Row 8 19 6 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_7 : Row 8 19 7 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_8 : Row 8 19 8 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_9 : Row 8 19 9 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_8_10 : Row 8 19 10 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_9_1 : Row 9 19 1 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_9_2 : Row 9 19 2 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_9_3 : Row 9 19 3 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_9_4 : Row 9 19 4 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_9_5 : Row 9 19 5 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_9_6 : Row 9 19 6 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_9_7 : Row 9 19 7 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_9_8 : Row 9 19 8 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_9_9 : Row 9 19 9 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_10_1 : Row 10 19 1 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_10_2 : Row 10 19 2 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_10_3 : Row 10 19 3 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_10_4 : Row 10 19 4 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_10_5 : Row 10 19 5 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_10_6 : Row 10 19 6 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_10_7 : Row 10 19 7 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_10_8 : Row 10 19 8 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_10_9 : Row 10 19 9 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_11_1 : Row 11 19 1 :=
  row_of_checks (by decide) 7 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_11_2 : Row 11 19 2 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_11_3 : Row 11 19 3 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_11_4 : Row 11 19 4 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_11_5 : Row 11 19 5 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_11_6 : Row 11 19 6 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_11_7 : Row 11 19 7 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_11_8 : Row 11 19 8 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_12_1 : Row 12 19 1 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_12_2 : Row 12 19 2 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_12_3 : Row 12 19 3 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_12_4 : Row 12 19 4 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_12_5 : Row 12 19 5 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_12_6 : Row 12 19 6 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_12_7 : Row 12 19 7 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_12_8 : Row 12 19 8 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_13_1 : Row 13 19 1 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_13_2 : Row 13 19 2 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_13_3 : Row 13 19 3 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_13_4 : Row 13 19 4 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_13_5 : Row 13 19 5 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_13_6 : Row 13 19 6 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_13_7 : Row 13 19 7 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_14_1 : Row 14 19 1 :=
  row_of_checks (by decide) 6 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_14_2 : Row 14 19 2 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_14_3 : Row 14 19 3 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_14_4 : Row 14 19 4 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_14_5 : Row 14 19 5 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_14_6 : Row 14 19 6 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_14_7 : Row 14 19 7 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_15_1 : Row 15 19 1 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_15_2 : Row 15 19 2 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_15_3 : Row 15 19 3 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_15_4 : Row 15 19 4 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_15_5 : Row 15 19 5 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_15_6 : Row 15 19 6 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_16_1 : Row 16 19 1 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_16_2 : Row 16 19 2 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_16_3 : Row 16 19 3 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_16_4 : Row 16 19 4 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_16_5 : Row 16 19 5 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_16_6 : Row 16 19 6 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_17_1 : Row 17 19 1 :=
  row_of_checks (by decide) 5 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_17_2 : Row 17 19 2 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_17_3 : Row 17 19 3 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_17_4 : Row 17 19 4 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_17_5 : Row 17 19 5 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_18_1 : Row 18 19 1 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_18_2 : Row 18 19 2 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_18_3 : Row 18 19 3 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_18_4 : Row 18 19 4 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_18_5 : Row 18 19 5 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_19_1 : Row 19 19 1 :=
  row_of_checks (by decide) 4 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_19_2 : Row 19 19 2 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_19_3 : Row 19 19 3 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_19_4 : Row 19 19 4 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_19_5 : Row 19 19 5 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_20_1 : Row 20 19 1 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_20_2 : Row 20 19 2 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_20_3 : Row 20 19 3 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_20_4 : Row 20 19 4 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_21_1 : Row 21 19 1 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_21_2 : Row 21 19 2 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_21_3 : Row 21 19 3 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_21_4 : Row 21 19 4 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_22_1 : Row 22 19 1 :=
  row_of_checks (by decide) 3 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_22_2 : Row 22 19 2 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_22_3 : Row 22 19 3 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_23_1 : Row 23 19 1 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_23_2 : Row 23 19 2 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_23_3 : Row 23 19 3 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_24_1 : Row 24 19 1 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_24_2 : Row 24 19 2 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_25_1 : Row 25 19 1 :=
  row_of_checks (by decide) 2 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_25_2 : Row 25 19 2 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_26_1 : Row 26 19 1 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem row_19_27_1 : Row 27 19 1 :=
  row_of_checks (by decide) 1 []
    sk_nil (by decide +kernel) (by decide +kernel)

private theorem slice_13_4 : Slice 4 13 := by
  intro a ha h
  have hu : a ≤ 12 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 4 13 13 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_4_1
  · exact @row_13_4_2
  · exact @row_13_4_3
  · exact @row_13_4_4
  · exact @row_13_4_5
  · exact @row_13_4_6
  · exact @row_13_4_7
  · exact @row_13_4_8
  · exact @row_13_4_9
  · exact @row_13_4_10
  · exact @row_13_4_11
  · exact @row_13_4_12

private theorem slice_13_5 : Slice 5 13 := by
  intro a ha h
  have hu : a ≤ 12 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 5 13 13 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_5_1
  · exact @row_13_5_2
  · exact @row_13_5_3
  · exact @row_13_5_4
  · exact @row_13_5_5
  · exact @row_13_5_6
  · exact @row_13_5_7
  · exact @row_13_5_8
  · exact @row_13_5_9
  · exact @row_13_5_10
  · exact @row_13_5_11
  · exact @row_13_5_12

private theorem slice_13_6 : Slice 6 13 := by
  intro a ha h
  have hu : a ≤ 11 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 6 13 12 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_6_1
  · exact @row_13_6_2
  · exact @row_13_6_3
  · exact @row_13_6_4
  · exact @row_13_6_5
  · exact @row_13_6_6
  · exact @row_13_6_7
  · exact @row_13_6_8
  · exact @row_13_6_9
  · exact @row_13_6_10
  · exact @row_13_6_11

private theorem slice_13_7 : Slice 7 13 := by
  intro a ha h
  have hu : a ≤ 11 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 7 13 12 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_7_1
  · exact @row_13_7_2
  · exact @row_13_7_3
  · exact @row_13_7_4
  · exact @row_13_7_5
  · exact @row_13_7_6
  · exact @row_13_7_7
  · exact @row_13_7_8
  · exact @row_13_7_9
  · exact @row_13_7_10
  · exact @row_13_7_11

private theorem slice_13_8 : Slice 8 13 := by
  intro a ha h
  have hu : a ≤ 10 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 8 13 11 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_8_1
  · exact @row_13_8_2
  · exact @row_13_8_3
  · exact @row_13_8_4
  · exact @row_13_8_5
  · exact @row_13_8_6
  · exact @row_13_8_7
  · exact @row_13_8_8
  · exact @row_13_8_9
  · exact @row_13_8_10

private theorem slice_13_9 : Slice 9 13 := by
  intro a ha h
  have hu : a ≤ 10 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 9 13 11 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_9_1
  · exact @row_13_9_2
  · exact @row_13_9_3
  · exact @row_13_9_4
  · exact @row_13_9_5
  · exact @row_13_9_6
  · exact @row_13_9_7
  · exact @row_13_9_8
  · exact @row_13_9_9
  · exact @row_13_9_10

private theorem slice_13_10 : Slice 10 13 := by
  intro a ha h
  have hu : a ≤ 9 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 10 13 10 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_10_1
  · exact @row_13_10_2
  · exact @row_13_10_3
  · exact @row_13_10_4
  · exact @row_13_10_5
  · exact @row_13_10_6
  · exact @row_13_10_7
  · exact @row_13_10_8
  · exact @row_13_10_9

private theorem slice_13_11 : Slice 11 13 := by
  intro a ha h
  have hu : a ≤ 9 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 11 13 10 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_11_1
  · exact @row_13_11_2
  · exact @row_13_11_3
  · exact @row_13_11_4
  · exact @row_13_11_5
  · exact @row_13_11_6
  · exact @row_13_11_7
  · exact @row_13_11_8
  · exact @row_13_11_9

private theorem slice_13_12 : Slice 12 13 := by
  intro a ha h
  have hu : a ≤ 8 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 12 13 9 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_12_1
  · exact @row_13_12_2
  · exact @row_13_12_3
  · exact @row_13_12_4
  · exact @row_13_12_5
  · exact @row_13_12_6
  · exact @row_13_12_7
  · exact @row_13_12_8

private theorem slice_13_13 : Slice 13 13 := by
  intro a ha h
  have hu : a ≤ 8 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 13 13 9 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_13_1
  · exact @row_13_13_2
  · exact @row_13_13_3
  · exact @row_13_13_4
  · exact @row_13_13_5
  · exact @row_13_13_6
  · exact @row_13_13_7
  · exact @row_13_13_8

private theorem slice_13_14 : Slice 14 13 := by
  intro a ha h
  have hu : a ≤ 7 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 14 13 8 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_14_1
  · exact @row_13_14_2
  · exact @row_13_14_3
  · exact @row_13_14_4
  · exact @row_13_14_5
  · exact @row_13_14_6
  · exact @row_13_14_7

private theorem slice_13_15 : Slice 15 13 := by
  intro a ha h
  have hu : a ≤ 7 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 15 13 8 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_15_1
  · exact @row_13_15_2
  · exact @row_13_15_3
  · exact @row_13_15_4
  · exact @row_13_15_5
  · exact @row_13_15_6
  · exact @row_13_15_7

private theorem slice_13_16 : Slice 16 13 := by
  intro a ha h
  have hu : a ≤ 7 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 16 13 8 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_16_1
  · exact @row_13_16_2
  · exact @row_13_16_3
  · exact @row_13_16_4
  · exact @row_13_16_5
  · exact @row_13_16_6
  · exact @row_13_16_7

private theorem slice_13_17 : Slice 17 13 := by
  intro a ha h
  have hu : a ≤ 6 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 17 13 7 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_17_1
  · exact @row_13_17_2
  · exact @row_13_17_3
  · exact @row_13_17_4
  · exact @row_13_17_5
  · exact @row_13_17_6

private theorem slice_13_18 : Slice 18 13 := by
  intro a ha h
  have hu : a ≤ 6 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 18 13 7 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_18_1
  · exact @row_13_18_2
  · exact @row_13_18_3
  · exact @row_13_18_4
  · exact @row_13_18_5
  · exact @row_13_18_6

private theorem slice_13_19 : Slice 19 13 := by
  intro a ha h
  have hu : a ≤ 5 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 19 13 6 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_19_1
  · exact @row_13_19_2
  · exact @row_13_19_3
  · exact @row_13_19_4
  · exact @row_13_19_5

private theorem slice_13_20 : Slice 20 13 := by
  intro a ha h
  have hu : a ≤ 5 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 20 13 6 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_20_1
  · exact @row_13_20_2
  · exact @row_13_20_3
  · exact @row_13_20_4
  · exact @row_13_20_5

private theorem slice_13_21 : Slice 21 13 := by
  intro a ha h
  have hu : a ≤ 4 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 21 13 5 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_21_1
  · exact @row_13_21_2
  · exact @row_13_21_3
  · exact @row_13_21_4

private theorem slice_13_22 : Slice 22 13 := by
  intro a ha h
  have hu : a ≤ 4 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 22 13 5 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_22_1
  · exact @row_13_22_2
  · exact @row_13_22_3
  · exact @row_13_22_4

private theorem slice_13_23 : Slice 23 13 := by
  intro a ha h
  have hu : a ≤ 3 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 23 13 4 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_23_1
  · exact @row_13_23_2
  · exact @row_13_23_3

private theorem slice_13_24 : Slice 24 13 := by
  intro a ha h
  have hu : a ≤ 3 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 24 13 4 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_24_1
  · exact @row_13_24_2
  · exact @row_13_24_3

private theorem slice_13_25 : Slice 25 13 := by
  intro a ha h
  have hu : a ≤ 2 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 25 13 3 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_25_1
  · exact @row_13_25_2

private theorem slice_13_26 : Slice 26 13 := by
  intro a ha h
  have hu : a ≤ 2 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 26 13 3 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_26_1
  · exact @row_13_26_2

private theorem slice_13_27 : Slice 27 13 := by
  intro a ha h
  have hu : a ≤ 1 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 27 13 2 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_27_1

private theorem slice_13_28 : Slice 28 13 := by
  intro a ha h
  have hu : a ≤ 1 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 28 13 2 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_28_1

private theorem slice_13_29 : Slice 29 13 := by
  intro a ha h
  have hu : a ≤ 1 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 29 13 2 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_13_29_1

private theorem slice_17_4 : Slice 4 17 := by
  intro a ha h
  have hu : a ≤ 12 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 4 17 13 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_4_1
  · exact @row_17_4_2
  · exact @row_17_4_3
  · exact @row_17_4_4
  · exact @row_17_4_5
  · exact @row_17_4_6
  · exact @row_17_4_7
  · exact @row_17_4_8
  · exact @row_17_4_9
  · exact @row_17_4_10
  · exact @row_17_4_11
  · exact @row_17_4_12

private theorem slice_17_5 : Slice 5 17 := by
  intro a ha h
  have hu : a ≤ 11 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 5 17 12 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_5_1
  · exact @row_17_5_2
  · exact @row_17_5_3
  · exact @row_17_5_4
  · exact @row_17_5_5
  · exact @row_17_5_6
  · exact @row_17_5_7
  · exact @row_17_5_8
  · exact @row_17_5_9
  · exact @row_17_5_10
  · exact @row_17_5_11

private theorem slice_17_6 : Slice 6 17 := by
  intro a ha h
  have hu : a ≤ 11 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 6 17 12 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_6_1
  · exact @row_17_6_2
  · exact @row_17_6_3
  · exact @row_17_6_4
  · exact @row_17_6_5
  · exact @row_17_6_6
  · exact @row_17_6_7
  · exact @row_17_6_8
  · exact @row_17_6_9
  · exact @row_17_6_10
  · exact @row_17_6_11

private theorem slice_17_7 : Slice 7 17 := by
  intro a ha h
  have hu : a ≤ 10 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 7 17 11 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_7_1
  · exact @row_17_7_2
  · exact @row_17_7_3
  · exact @row_17_7_4
  · exact @row_17_7_5
  · exact @row_17_7_6
  · exact @row_17_7_7
  · exact @row_17_7_8
  · exact @row_17_7_9
  · exact @row_17_7_10

private theorem slice_17_8 : Slice 8 17 := by
  intro a ha h
  have hu : a ≤ 10 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 8 17 11 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_8_1
  · exact @row_17_8_2
  · exact @row_17_8_3
  · exact @row_17_8_4
  · exact @row_17_8_5
  · exact @row_17_8_6
  · exact @row_17_8_7
  · exact @row_17_8_8
  · exact @row_17_8_9
  · exact @row_17_8_10

private theorem slice_17_9 : Slice 9 17 := by
  intro a ha h
  have hu : a ≤ 9 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 9 17 10 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_9_1
  · exact @row_17_9_2
  · exact @row_17_9_3
  · exact @row_17_9_4
  · exact @row_17_9_5
  · exact @row_17_9_6
  · exact @row_17_9_7
  · exact @row_17_9_8
  · exact @row_17_9_9

private theorem slice_17_10 : Slice 10 17 := by
  intro a ha h
  have hu : a ≤ 9 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 10 17 10 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_10_1
  · exact @row_17_10_2
  · exact @row_17_10_3
  · exact @row_17_10_4
  · exact @row_17_10_5
  · exact @row_17_10_6
  · exact @row_17_10_7
  · exact @row_17_10_8
  · exact @row_17_10_9

private theorem slice_17_11 : Slice 11 17 := by
  intro a ha h
  have hu : a ≤ 9 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 11 17 10 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_11_1
  · exact @row_17_11_2
  · exact @row_17_11_3
  · exact @row_17_11_4
  · exact @row_17_11_5
  · exact @row_17_11_6
  · exact @row_17_11_7
  · exact @row_17_11_8
  · exact @row_17_11_9

private theorem slice_17_12 : Slice 12 17 := by
  intro a ha h
  have hu : a ≤ 8 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 12 17 9 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_12_1
  · exact @row_17_12_2
  · exact @row_17_12_3
  · exact @row_17_12_4
  · exact @row_17_12_5
  · exact @row_17_12_6
  · exact @row_17_12_7
  · exact @row_17_12_8

private theorem slice_17_13 : Slice 13 17 := by
  intro a ha h
  have hu : a ≤ 8 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 13 17 9 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_13_1
  · exact @row_17_13_2
  · exact @row_17_13_3
  · exact @row_17_13_4
  · exact @row_17_13_5
  · exact @row_17_13_6
  · exact @row_17_13_7
  · exact @row_17_13_8

private theorem slice_17_14 : Slice 14 17 := by
  intro a ha h
  have hu : a ≤ 7 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 14 17 8 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_14_1
  · exact @row_17_14_2
  · exact @row_17_14_3
  · exact @row_17_14_4
  · exact @row_17_14_5
  · exact @row_17_14_6
  · exact @row_17_14_7

private theorem slice_17_15 : Slice 15 17 := by
  intro a ha h
  have hu : a ≤ 7 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 15 17 8 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_15_1
  · exact @row_17_15_2
  · exact @row_17_15_3
  · exact @row_17_15_4
  · exact @row_17_15_5
  · exact @row_17_15_6
  · exact @row_17_15_7

private theorem slice_17_16 : Slice 16 17 := by
  intro a ha h
  have hu : a ≤ 6 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 16 17 7 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_16_1
  · exact @row_17_16_2
  · exact @row_17_16_3
  · exact @row_17_16_4
  · exact @row_17_16_5
  · exact @row_17_16_6

private theorem slice_17_17 : Slice 17 17 := by
  intro a ha h
  have hu : a ≤ 6 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 17 17 7 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_17_1
  · exact @row_17_17_2
  · exact @row_17_17_3
  · exact @row_17_17_4
  · exact @row_17_17_5
  · exact @row_17_17_6

private theorem slice_17_18 : Slice 18 17 := by
  intro a ha h
  have hu : a ≤ 5 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 18 17 6 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_18_1
  · exact @row_17_18_2
  · exact @row_17_18_3
  · exact @row_17_18_4
  · exact @row_17_18_5

private theorem slice_17_19 : Slice 19 17 := by
  intro a ha h
  have hu : a ≤ 5 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 19 17 6 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_19_1
  · exact @row_17_19_2
  · exact @row_17_19_3
  · exact @row_17_19_4
  · exact @row_17_19_5

private theorem slice_17_20 : Slice 20 17 := by
  intro a ha h
  have hu : a ≤ 4 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 20 17 5 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_20_1
  · exact @row_17_20_2
  · exact @row_17_20_3
  · exact @row_17_20_4

private theorem slice_17_21 : Slice 21 17 := by
  intro a ha h
  have hu : a ≤ 4 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 21 17 5 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_21_1
  · exact @row_17_21_2
  · exact @row_17_21_3
  · exact @row_17_21_4

private theorem slice_17_22 : Slice 22 17 := by
  intro a ha h
  have hu : a ≤ 3 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 22 17 4 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_22_1
  · exact @row_17_22_2
  · exact @row_17_22_3

private theorem slice_17_23 : Slice 23 17 := by
  intro a ha h
  have hu : a ≤ 3 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 23 17 4 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_23_1
  · exact @row_17_23_2
  · exact @row_17_23_3

private theorem slice_17_24 : Slice 24 17 := by
  intro a ha h
  have hu : a ≤ 3 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 24 17 4 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_24_1
  · exact @row_17_24_2
  · exact @row_17_24_3

private theorem slice_17_25 : Slice 25 17 := by
  intro a ha h
  have hu : a ≤ 2 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 25 17 3 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_25_1
  · exact @row_17_25_2

private theorem slice_17_26 : Slice 26 17 := by
  intro a ha h
  have hu : a ≤ 2 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 26 17 3 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_26_1
  · exact @row_17_26_2

private theorem slice_17_27 : Slice 27 17 := by
  intro a ha h
  have hu : a ≤ 1 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 27 17 2 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_27_1

private theorem slice_17_28 : Slice 28 17 := by
  intro a ha h
  have hu : a ≤ 1 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 28 17 2 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_17_28_1

private theorem slice_19_4 : Slice 4 19 := by
  intro a ha h
  have hu : a ≤ 11 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 4 19 12 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_4_1
  · exact @row_19_4_2
  · exact @row_19_4_3
  · exact @row_19_4_4
  · exact @row_19_4_5
  · exact @row_19_4_6
  · exact @row_19_4_7
  · exact @row_19_4_8
  · exact @row_19_4_9
  · exact @row_19_4_10
  · exact @row_19_4_11

private theorem slice_19_5 : Slice 5 19 := by
  intro a ha h
  have hu : a ≤ 11 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 5 19 12 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_5_1
  · exact @row_19_5_2
  · exact @row_19_5_3
  · exact @row_19_5_4
  · exact @row_19_5_5
  · exact @row_19_5_6
  · exact @row_19_5_7
  · exact @row_19_5_8
  · exact @row_19_5_9
  · exact @row_19_5_10
  · exact @row_19_5_11

private theorem slice_19_6 : Slice 6 19 := by
  intro a ha h
  have hu : a ≤ 10 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 6 19 11 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_6_1
  · exact @row_19_6_2
  · exact @row_19_6_3
  · exact @row_19_6_4
  · exact @row_19_6_5
  · exact @row_19_6_6
  · exact @row_19_6_7
  · exact @row_19_6_8
  · exact @row_19_6_9
  · exact @row_19_6_10

private theorem slice_19_7 : Slice 7 19 := by
  intro a ha h
  have hu : a ≤ 10 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 7 19 11 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_7_1
  · exact @row_19_7_2
  · exact @row_19_7_3
  · exact @row_19_7_4
  · exact @row_19_7_5
  · exact @row_19_7_6
  · exact @row_19_7_7
  · exact @row_19_7_8
  · exact @row_19_7_9
  · exact @row_19_7_10

private theorem slice_19_8 : Slice 8 19 := by
  intro a ha h
  have hu : a ≤ 10 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 8 19 11 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_8_1
  · exact @row_19_8_2
  · exact @row_19_8_3
  · exact @row_19_8_4
  · exact @row_19_8_5
  · exact @row_19_8_6
  · exact @row_19_8_7
  · exact @row_19_8_8
  · exact @row_19_8_9
  · exact @row_19_8_10

private theorem slice_19_9 : Slice 9 19 := by
  intro a ha h
  have hu : a ≤ 9 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 9 19 10 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_9_1
  · exact @row_19_9_2
  · exact @row_19_9_3
  · exact @row_19_9_4
  · exact @row_19_9_5
  · exact @row_19_9_6
  · exact @row_19_9_7
  · exact @row_19_9_8
  · exact @row_19_9_9

private theorem slice_19_10 : Slice 10 19 := by
  intro a ha h
  have hu : a ≤ 9 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 10 19 10 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_10_1
  · exact @row_19_10_2
  · exact @row_19_10_3
  · exact @row_19_10_4
  · exact @row_19_10_5
  · exact @row_19_10_6
  · exact @row_19_10_7
  · exact @row_19_10_8
  · exact @row_19_10_9

private theorem slice_19_11 : Slice 11 19 := by
  intro a ha h
  have hu : a ≤ 8 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 11 19 9 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_11_1
  · exact @row_19_11_2
  · exact @row_19_11_3
  · exact @row_19_11_4
  · exact @row_19_11_5
  · exact @row_19_11_6
  · exact @row_19_11_7
  · exact @row_19_11_8

private theorem slice_19_12 : Slice 12 19 := by
  intro a ha h
  have hu : a ≤ 8 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 12 19 9 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_12_1
  · exact @row_19_12_2
  · exact @row_19_12_3
  · exact @row_19_12_4
  · exact @row_19_12_5
  · exact @row_19_12_6
  · exact @row_19_12_7
  · exact @row_19_12_8

private theorem slice_19_13 : Slice 13 19 := by
  intro a ha h
  have hu : a ≤ 7 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 13 19 8 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_13_1
  · exact @row_19_13_2
  · exact @row_19_13_3
  · exact @row_19_13_4
  · exact @row_19_13_5
  · exact @row_19_13_6
  · exact @row_19_13_7

private theorem slice_19_14 : Slice 14 19 := by
  intro a ha h
  have hu : a ≤ 7 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 14 19 8 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_14_1
  · exact @row_19_14_2
  · exact @row_19_14_3
  · exact @row_19_14_4
  · exact @row_19_14_5
  · exact @row_19_14_6
  · exact @row_19_14_7

private theorem slice_19_15 : Slice 15 19 := by
  intro a ha h
  have hu : a ≤ 6 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 15 19 7 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_15_1
  · exact @row_19_15_2
  · exact @row_19_15_3
  · exact @row_19_15_4
  · exact @row_19_15_5
  · exact @row_19_15_6

private theorem slice_19_16 : Slice 16 19 := by
  intro a ha h
  have hu : a ≤ 6 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 16 19 7 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_16_1
  · exact @row_19_16_2
  · exact @row_19_16_3
  · exact @row_19_16_4
  · exact @row_19_16_5
  · exact @row_19_16_6

private theorem slice_19_17 : Slice 17 19 := by
  intro a ha h
  have hu : a ≤ 5 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 17 19 6 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_17_1
  · exact @row_19_17_2
  · exact @row_19_17_3
  · exact @row_19_17_4
  · exact @row_19_17_5

private theorem slice_19_18 : Slice 18 19 := by
  intro a ha h
  have hu : a ≤ 5 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 18 19 6 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_18_1
  · exact @row_19_18_2
  · exact @row_19_18_3
  · exact @row_19_18_4
  · exact @row_19_18_5

private theorem slice_19_19 : Slice 19 19 := by
  intro a ha h
  have hu : a ≤ 5 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 19 19 6 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_19_1
  · exact @row_19_19_2
  · exact @row_19_19_3
  · exact @row_19_19_4
  · exact @row_19_19_5

private theorem slice_19_20 : Slice 20 19 := by
  intro a ha h
  have hu : a ≤ 4 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 20 19 5 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_20_1
  · exact @row_19_20_2
  · exact @row_19_20_3
  · exact @row_19_20_4

private theorem slice_19_21 : Slice 21 19 := by
  intro a ha h
  have hu : a ≤ 4 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 21 19 5 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_21_1
  · exact @row_19_21_2
  · exact @row_19_21_3
  · exact @row_19_21_4

private theorem slice_19_22 : Slice 22 19 := by
  intro a ha h
  have hu : a ≤ 3 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 22 19 4 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_22_1
  · exact @row_19_22_2
  · exact @row_19_22_3

private theorem slice_19_23 : Slice 23 19 := by
  intro a ha h
  have hu : a ≤ 3 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 23 19 4 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_23_1
  · exact @row_19_23_2
  · exact @row_19_23_3

private theorem slice_19_24 : Slice 24 19 := by
  intro a ha h
  have hu : a ≤ 2 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 24 19 3 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_24_1
  · exact @row_19_24_2

private theorem slice_19_25 : Slice 25 19 := by
  intro a ha h
  have hu : a ≤ 2 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 25 19 3 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_25_1
  · exact @row_19_25_2

private theorem slice_19_26 : Slice 26 19 := by
  intro a ha h
  have hu : a ≤ 1 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 26 19 2 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_26_1

private theorem slice_19_27 : Slice 27 19 := by
  intro a ha h
  have hu : a ≤ 1 := by
    by_contra! hh
    exact not_le_of_gt h ((by decide +kernel : NB ≤ size 27 19 2 1).trans (size_mono (by decide) hh le_rfl))
  interval_cases a
  · exact @row_19_27_1

private lemma all_13 {e a b : ℕ} (he : 4 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size e 13 a b < NB) : Seed e 13 a b := by
  have h1 := lt_of_le_of_lt (size_mono (by decide) le_rfl hb) h
  have h2 := lt_of_le_of_lt (size_mono (by decide) ha le_rfl) h1
  have hu : e ≤ 29 := by
    by_contra! hh
    exact not_le_of_gt h2 ((by decide +kernel : NB ≤ size 30 13 1 1).trans (size_le hh))
  have hs : Slice e 13 := by
    interval_cases e
    · exact @slice_13_4
    · exact @slice_13_5
    · exact @slice_13_6
    · exact @slice_13_7
    · exact @slice_13_8
    · exact @slice_13_9
    · exact @slice_13_10
    · exact @slice_13_11
    · exact @slice_13_12
    · exact @slice_13_13
    · exact @slice_13_14
    · exact @slice_13_15
    · exact @slice_13_16
    · exact @slice_13_17
    · exact @slice_13_18
    · exact @slice_13_19
    · exact @slice_13_20
    · exact @slice_13_21
    · exact @slice_13_22
    · exact @slice_13_23
    · exact @slice_13_24
    · exact @slice_13_25
    · exact @slice_13_26
    · exact @slice_13_27
    · exact @slice_13_28
    · exact @slice_13_29
  exact hs ha h1 hb h

private lemma all_17 {e a b : ℕ} (he : 4 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size e 17 a b < NB) : Seed e 17 a b := by
  have h1 := lt_of_le_of_lt (size_mono (by decide) le_rfl hb) h
  have h2 := lt_of_le_of_lt (size_mono (by decide) ha le_rfl) h1
  have hu : e ≤ 28 := by
    by_contra! hh
    exact not_le_of_gt h2 ((by decide +kernel : NB ≤ size 29 17 1 1).trans (size_le hh))
  have hs : Slice e 17 := by
    interval_cases e
    · exact @slice_17_4
    · exact @slice_17_5
    · exact @slice_17_6
    · exact @slice_17_7
    · exact @slice_17_8
    · exact @slice_17_9
    · exact @slice_17_10
    · exact @slice_17_11
    · exact @slice_17_12
    · exact @slice_17_13
    · exact @slice_17_14
    · exact @slice_17_15
    · exact @slice_17_16
    · exact @slice_17_17
    · exact @slice_17_18
    · exact @slice_17_19
    · exact @slice_17_20
    · exact @slice_17_21
    · exact @slice_17_22
    · exact @slice_17_23
    · exact @slice_17_24
    · exact @slice_17_25
    · exact @slice_17_26
    · exact @slice_17_27
    · exact @slice_17_28
  exact hs ha h1 hb h

private lemma all_19 {e a b : ℕ} (he : 4 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : size e 19 a b < NB) : Seed e 19 a b := by
  have h1 := lt_of_le_of_lt (size_mono (by decide) le_rfl hb) h
  have h2 := lt_of_le_of_lt (size_mono (by decide) ha le_rfl) h1
  have hu : e ≤ 27 := by
    by_contra! hh
    exact not_le_of_gt h2 ((by decide +kernel : NB ≤ size 28 19 1 1).trans (size_le hh))
  have hs : Slice e 19 := by
    interval_cases e
    · exact @slice_19_4
    · exact @slice_19_5
    · exact @slice_19_6
    · exact @slice_19_7
    · exact @slice_19_8
    · exact @slice_19_9
    · exact @slice_19_10
    · exact @slice_19_11
    · exact @slice_19_12
    · exact @slice_19_13
    · exact @slice_19_14
    · exact @slice_19_15
    · exact @slice_19_16
    · exact @slice_19_17
    · exact @slice_19_18
    · exact @slice_19_19
    · exact @slice_19_20
    · exact @slice_19_21
    · exact @slice_19_22
    · exact @slice_19_23
    · exact @slice_19_24
    · exact @slice_19_25
    · exact @slice_19_26
    · exact @slice_19_27
  exact hs ha h1 hb h

private theorem all_seeds : AllSeeds := by
  intro e p r a b h he ha hb hn
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact all_13 he ha hb hn
  · exact all_17 he ha hb hn
  · exact all_19 he ha hb hn

end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H3_R1.H1 := by
  exact Eleven.close_all Eleven.all_seeds
