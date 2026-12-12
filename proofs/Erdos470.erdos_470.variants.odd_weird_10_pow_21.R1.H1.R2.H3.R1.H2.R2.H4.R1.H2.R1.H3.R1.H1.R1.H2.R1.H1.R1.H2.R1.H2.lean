import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
Invoke the assumptions at a=1,3. For the remaining exponents of 7, use
7/6 and the bounds from 31,37,41,43,47 to force the first free prime p
below 31. Starting from 3^7·7^2·p, lift an interval with margin 46 first
through p, then through 7 using residues from 1,3,9. The size constraint
leaves 162 pairs (a,b) to check for the four further lifts and the ten
exceptional excesses below 46. All checks are reduced by the kernel.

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
  | u, s, _, [] => s = 2 * (2187 * u) + D ∧ 2187 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (2187 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (2187 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (2187 * (u * T)) + D ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (2187 * (u * q ^ e * T)) + D := hW
        _ = 2 * (2187 * (u * (q ^ e * T))) + D := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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
    2 * (2187 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 2187 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (2187 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (2187 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (2187 * u) * (q - 1) ^ ys.length)
          = 2 * (2187 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 2187 * u * q ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 2187 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (2187 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (2187 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (2187 * (u * T)) := by
    rw [show 2 * (2187 * (u * T)) = 2 * (2187 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (2187 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (2187 * u))) 0) && Nat.blt s (2 * (2187 * u))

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
  let m := 2187 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (2187 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (2187 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (2187 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (2187 * u)) ∣ D)
    (hlt : s < 2 * (2187 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (2187 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 2187 * u * q ^ e < NB := by
      calc 2187 * u * q ^ e = 2187 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s)) = true then
        (s - D + (2 * (2187 * u) - s) - 1) / (2 * (2187 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (2187 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 2187 * (u * q ^ j * T) := by
          have hp : 0 < 2187 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 2187 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 2187 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 2187 * u * q ^ j * q ^ k' ≤ 2187 * (u * q ^ e * T) := by
        calc 2187 * u * q ^ j * q ^ k' ≤ 2187 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 2187 * (u * q ^ e * T) := by ring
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


private lemma sig107163 : ∑ d ∈ Nat.divisors 107163, d = 186960 := by
  rw [show (107163 : ℕ) = 3 ^ 7 * 7 ^ 2 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 107163 % d = 0 ∧ d < 107163) {N : ℕ}
    (hN : 107163 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (107163 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 107163 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sub107163 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 107163) : R ⊆ Nat.divisors 107163 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [607257, 260253, 202419, 107163, 86751, 67473, 37179, 35721, 28917, 22491, 15309, 12393, 11907, 9639, 7497, 5103, 4131, 3969, 3213, 2499, 2187, 1701, 1377, 1323, 1071, 833, 729, 567, 459, 441, 357, 243, 189, 153, 147, 119, 81, 63, 51, 49, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (1821771 % d) 0 && Nat.blt d 1821771) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 1543463 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 1543463 → ∃ T ⊆ (1821771 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (1821771 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (1821771 : ℕ).properDivisors, d = 1543509 := by
  have h := propsum (N := 107163 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig107163,
    show sigmaPE 17 1 = 18 by rfl, show 107163 * 17 ^ 1 = 1821771 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 186960 * 18 = 1543509 + 1821771))

private lemma cov_base17 : Cov 1821771 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 107163, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub107163 (by decide), by decide⟩
  · exact ⟨{1}, sub107163 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub107163 (by decide), by decide⟩
  · exact ⟨{3}, sub107163 (by decide), by decide⟩
  · exact ⟨{21}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub107163 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub107163 (by decide), by decide⟩
  · exact ⟨{7}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub107163 (by decide), by decide⟩
  · exact ⟨{9}, sub107163 (by decide), by decide⟩
  · exact ⟨{27}, sub107163 (by decide), by decide⟩
  · exact ⟨{147}, sub107163 (by decide), by decide⟩
  · exact ⟨{63}, sub107163 (by decide), by decide⟩
  · exact ⟨{81}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub107163 (by decide), by decide⟩
  · exact ⟨{49}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub107163 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (107163 * 17 ^ (k + 1))
  | 0 => by
    rw [show 107163 * 17 ^ (0 + 1) = 1821771 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 1821771) (N := 107163 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig107163]
      omega

private def baseL19 : List ℕ := [678699, 290871, 226233, 107163, 96957, 75411, 41553, 35721, 32319, 25137, 15309, 13851, 11907, 10773, 8379, 5103, 4617, 3969, 3591, 2793, 2187, 1701, 1539, 1323, 1197, 931, 729, 567, 513, 441, 399, 243, 189, 171, 147, 133, 81, 63, 57, 49, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (2036097 % d) 0 && Nat.blt d 2036097) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 1703057 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 1703057 → ∃ T ⊆ (2036097 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (2036097 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (2036097 : ℕ).properDivisors, d = 1703103 := by
  have h := propsum (N := 107163 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig107163,
    show sigmaPE 19 1 = 20 by rfl, show 107163 * 19 ^ 1 = 2036097 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 186960 * 20 = 1703103 + 2036097))

private lemma cov_base19 : Cov 2036097 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 107163, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub107163 (by decide), by decide⟩
  · exact ⟨{1}, sub107163 (by decide), by decide⟩
  · exact ⟨{21}, sub107163 (by decide), by decide⟩
  · exact ⟨{3}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub107163 (by decide), by decide⟩
  · exact ⟨{81}, sub107163 (by decide), by decide⟩
  · exact ⟨{63}, sub107163 (by decide), by decide⟩
  · exact ⟨{7}, sub107163 (by decide), by decide⟩
  · exact ⟨{27}, sub107163 (by decide), by decide⟩
  · exact ⟨{9}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub107163 (by decide), by decide⟩
  · exact ⟨{49}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 49}, sub107163 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub107163 (by decide), by decide⟩
  · exact ⟨{147}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 147}, sub107163 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub107163 (by decide), by decide⟩
  · exact ⟨{3, 147}, sub107163 (by decide), by decide⟩
  · exact ⟨{7, 49}, sub107163 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (107163 * 19 ^ (k + 1))
  | 0 => by
    rw [show 107163 * 19 ^ (0 + 1) = 2036097 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 2036097) (N := 107163 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig107163]
      omega

private def baseL23 : List ℕ := [821583, 352107, 273861, 117369, 107163, 91287, 50301, 39123, 35721, 30429, 16767, 15309, 13041, 11907, 10143, 5589, 5103, 4347, 3969, 3381, 2187, 1863, 1701, 1449, 1323, 1127, 729, 621, 567, 483, 441, 243, 207, 189, 161, 147, 81, 69, 63, 49, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (2464749 % d) 0 && Nat.blt d 2464749) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 2022245 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 2022245 → ∃ T ⊆ (2464749 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (2464749 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (2464749 : ℕ).properDivisors, d = 2022291 := by
  have h := propsum (N := 107163 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig107163,
    show sigmaPE 23 1 = 24 by rfl, show 107163 * 23 ^ 1 = 2464749 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 186960 * 24 = 2022291 + 2464749))

private lemma cov_base23 : Cov 2464749 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 107163, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub107163 (by decide), by decide⟩
  · exact ⟨{1}, sub107163 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub107163 (by decide), by decide⟩
  · exact ⟨{3}, sub107163 (by decide), by decide⟩
  · exact ⟨{27}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub107163 (by decide), by decide⟩
  · exact ⟨{3, 49}, sub107163 (by decide), by decide⟩
  · exact ⟨{7}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub107163 (by decide), by decide⟩
  · exact ⟨{9}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub107163 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub107163 (by decide), by decide⟩
  · exact ⟨{81}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub107163 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub107163 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub107163 (by decide), by decide⟩
  · exact ⟨{63}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub107163 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub107163 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub107163 (by decide), by decide⟩
  · exact ⟨{21}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub107163 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (107163 * 23 ^ (k + 1))
  | 0 => by
    rw [show 107163 * 23 ^ (0 + 1) = 2464749 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 2464749) (N := 107163 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig107163]
      omega

private def baseL29 : List ℕ := [1035909, 443961, 345303, 147987, 115101, 107163, 63423, 49329, 38367, 35721, 21141, 16443, 15309, 12789, 11907, 7047, 5481, 5103, 4263, 3969, 2349, 2187, 1827, 1701, 1421, 1323, 783, 729, 609, 567, 441, 261, 243, 203, 189, 147, 87, 81, 63, 49, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (3107727 % d) 0 && Nat.blt d 3107727) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 2501027 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 2501027 → ∃ T ⊆ (3107727 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (3107727 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (3107727 : ℕ).properDivisors, d = 2501073 := by
  have h := propsum (N := 107163 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig107163,
    show sigmaPE 29 1 = 30 by rfl, show 107163 * 29 ^ 1 = 3107727 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 186960 * 30 = 2501073 + 3107727))

private lemma cov_base29 : Cov 3107727 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 107163, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub107163 (by decide), by decide⟩
  · exact ⟨{1}, sub107163 (by decide), by decide⟩
  · exact ⟨{147}, sub107163 (by decide), by decide⟩
  · exact ⟨{3}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub107163 (by decide), by decide⟩
  · exact ⟨{63}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub107163 (by decide), by decide⟩
  · exact ⟨{7}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub107163 (by decide), by decide⟩
  · exact ⟨{9}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub107163 (by decide), by decide⟩
  · exact ⟨{9, 147}, sub107163 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub107163 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub107163 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub107163 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub107163 (by decide), by decide⟩
  · exact ⟨{27, 49}, sub107163 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub107163 (by decide), by decide⟩
  · exact ⟨{49}, sub107163 (by decide), by decide⟩
  · exact ⟨{21}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub107163 (by decide), by decide⟩
  · exact ⟨{81}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub107163 (by decide), by decide⟩
  · exact ⟨{49, 63}, sub107163 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub107163 (by decide), by decide⟩
  · exact ⟨{27}, sub107163 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub107163 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (107163 * 29 ^ (k + 1))
  | 0 => by
    rw [show 107163 * 29 ^ (0 + 1) = 3107727 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 3107727) (N := 107163 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig107163]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (72171 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 72171 * x * x ≤ 72171 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (2187 * (u * q ^ e)) < s * sigmaPE q e ∧ 2187 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 2187 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (2187 * (u * T)) < s * W ∧ 2187 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (2187 * (u * (q ^ e * T))) = 2 * (2187 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 2187 * (u * (q ^ e * T)) = 2187 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 3849 * u ≤ s) : 3849 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 3849 * (u * q ^ e) = (3849 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 3849 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 72171 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 33 * u ≤ q := by omega
      have h1 : 72171 * u * u ≤ 2187 * (u * T) := by
        calc 72171 * u * u = 2187 * u * (33 * u) := by ring
          _ ≤ 2187 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 2187 * (u * T) := by ring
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
    have e1 : 2 * (2187 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (2187 * u) * (t - 1) ^ ys.length * T
          = 2 * (2187 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 2187 * u * t ^ ys.length ≤ 2187 * u * T := Nat.mul_le_mul_left _ htT
      _ = 2187 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 2187 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    2187 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 2187 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (2187 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 3849 * u ≤ s)
    (hnext : ∀ u' s', 3849 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (2187 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 3849 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  3849 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 3849 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 3849 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 2187 * u)
    (hs : ∑ d ∈ (2187 * u).divisors, d = s) :
    ∑ d ∈ (2187 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 2187 * (u * q ^ e) = 2187 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 2187 * u) : ¬ q ∣ 2187 * (u * p ^ k) := by
  rw [show 2187 * (u * p ^ k) = 2187 * u * p ^ k by ring]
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
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (2187 * u0).divisors, d = S0)
    (hcov0 : Cov (2187 * u0)) (h107163 : 107163 ∣ 2187 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 2187 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 2187 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 2187 * u0 ∣ 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 2187 * u0 ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 2187 * (u0 * q1 ^ e1) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 2187 * u0) (by omega)
  have hP1 := propsum (N := 2187 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h107163 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 2187 * u := fun u => ⟨729 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (2187 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 2187 * u0 * q1 ^ e1 = 2187 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 2187 * (u0 * q1 ^ e1) * q2 ^ e2 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (2187 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs



/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 10096793 44080680960 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 10096793 44080680960 33 1041 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 10096793 44080680960 1041 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 9703018073 42405615083520 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 9703018073 42405615083520 33 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9703018073 42405615083520 1515 NB (by decide +kernel) rfl (by decide)))

private theorem near2 : Good 2 300793560263 1314575445110400 33 NB :=
  (chkN_sound [] sk_nil 2 300793560263 1314575445110400 33 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 14005229 60610936320 45 NB :=
  (chkN_sound [] sk_nil 2 14005229 60610936320 45 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 25895668421 112130232192000 45 NB :=
  (chkN_sound [] sk_nil 2 25895668421 112130232192000 45 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 719477927 3109065528960 49 NB :=
  (chkN_sound [] sk_nil 2 719477927 3109065528960 49 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 1589326740743 6867991874494080 49 NB :=
  (chkN_sound [] sk_nil 2 1589326740743 6867991874494080 49 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 2569953333143 11078330565962880 55 NB :=
  (chkN_sound [] sk_nil 2 2569953333143 11078330565962880 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near8 : Good 3 325703 1377521280 25 NB :=
  (good_split (chkN_sound [(2, 10096793, 44080680960, 33), (2, 9703018073, 42405615083520, 33), (2, 300793560263, 1314575445110400, 33), (2, 14005229, 60610936320, 45), (2, 25895668421, 112130232192000, 45), (2, 719477927, 3109065528960, 49), (2, 1589326740743, 6867991874494080, 49), (2, 2569953333143, 11078330565962880, 55)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 sk_nil)))))))) 3 325703 1377521280 25 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 325703 1377521280 57 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near9 : Good 2 232226239 1015692357120 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 3473 5193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 5193 6913 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 6913 8633 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 8633 10353 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 10353 12073 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 12073 13793 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 13793 15513 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 15513 16489 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 16489 17475 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 17475 18465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 18465 19453 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 19453 20409 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 20409 21397 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 21397 22385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 22385 23379 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 23379 24343 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 24343 25311 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 25311 26295 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 26295 27283 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 27283 28269 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 28269 29223 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 232226239 1015692357120 29223 30223 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 232226239 1015692357120 30223 NB (by decide +kernel) rfl (by decide))))))))))))))))))))))))))

private theorem near10 : Good 2 595600373683 2583667433424000 45 NB :=
  (chkN_sound [] sk_nil 2 595600373683 2583667433424000 45 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 25610816068369 111097731377618160 45 NB :=
  (chkN_sound [] sk_nil 2 25610816068369 111097731377618160 45 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 16547992321 71638051563120 49 NB :=
  (chkN_sound [] sk_nil 2 16547992321 71638051563120 49 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 36554515037089 158249979441467760 49 NB :=
  (chkN_sound [] sk_nil 2 36554515037089 158249979441467760 49 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 59108926662289 255263200124061360 55 NB :=
  (chkN_sound [] sk_nil 2 59108926662289 255263200124061360 55 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 26076759289 112392707392560 61 NB :=
  (chkN_sound [] sk_nil 2 26076759289 112392707392560 61 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 90773199085009 391240918856670960 61 NB :=
  (chkN_sound [] sk_nil 2 90773199085009 391240918856670960 61 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 456961309 1967903941920 63 NB :=
  (chkN_sound [] sk_nil 2 456961309 1967903941920 63 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 1700353030789 7324538471826240 63 NB :=
  (chkN_sound [] sk_nil 2 1700353030789 7324538471826240 63 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 103721534878129 446796878521786800 63 NB :=
  (chkN_sound [] sk_nil 2 103721534878129 446796878521786800 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near20 : Good 3 7491169 31740386160 25 NB :=
  (good_split (chkN_sound [(2, 232226239, 1015692357120, 33), (2, 595600373683, 2583667433424000, 45), (2, 25610816068369, 111097731377618160, 45), (2, 16547992321, 71638051563120, 49), (2, 36554515037089, 158249979441467760, 49), (2, 59108926662289, 255263200124061360, 55), (2, 26076759289, 112392707392560, 61), (2, 90773199085009, 391240918856670960, 61), (2, 456961309, 1967903941920, 63), (2, 1700353030789, 7324538471826240, 63), (2, 103721534878129, 446796878521786800, 63)] (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 sk_nil))))))))))) 3 7491169 31740386160 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7491169 31740386160 63 NB (by decide +kernel) rfl (by decide)))

private theorem near21 : Good 2 599765463647 2585235511814400 61 NB :=
  (chkN_sound [] sk_nil 2 599765463647 2585235511814400 61 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 10510110107 45265349260800 63 NB :=
  (chkN_sound [] sk_nil 2 10510110107 45265349260800 63 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 868548607367 3732931141459200 73 NB :=
  (chkN_sound [] sk_nil 2 868548607367 3732931141459200 73 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 12577672751 54026384601600 75 NB :=
  (chkN_sound [] sk_nil 2 12577672751 54026384601600 75 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 13611454073 58406902272000 81 NB :=
  (chkN_sound [] sk_nil 2 13611454073 58406902272000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 3 172296887 730086278400 25 NB :=
  (good_split (chkN_sound [(2, 599765463647, 2585235511814400, 61), (2, 10510110107, 45265349260800, 63), (2, 868548607367, 3732931141459200, 73), (2, 12577672751, 54026384601600, 75), (2, 13611454073, 58406902272000, 81)] (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 sk_nil))))) 3 172296887 730086278400 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 172296887 730086278400 89 NB (by decide +kernel) rfl (by decide)))

private theorem near27 : Good 2 8753887937809 37899638342419440 49 NB :=
  (chkN_sound [] sk_nil 2 8753887937809 37899638342419440 49 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 11131584978409 48075615673170960 55 NB :=
  (chkN_sound [] sk_nil 2 11131584978409 48075615673170960 55 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 233806875659 1007522507995200 61 NB :=
  (chkN_sound [] sk_nil 2 233806875659 1007522507995200 61 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 13794605663881 59460620013516720 61 NB :=
  (chkN_sound [] sk_nil 2 13794605663881 59460620013516720 61 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 241732532461 1041106591595040 63 NB :=
  (chkN_sound [] sk_nil 2 241732532461 1041106591595040 63 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 14745684480121 63524294129097360 63 NB :=
  (chkN_sound [] sk_nil 2 14745684480121 63524294129097360 63 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 19976617969441 85857709722990960 73 NB :=
  (chkN_sound [] sk_nil 2 19976617969441 85857709722990960 73 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 289286473273 1242611093194080 75 NB :=
  (chkN_sound [] sk_nil 2 289286473273 1242611093194080 75 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 313063443679 1343363343993600 81 NB :=
  (chkN_sound [] sk_nil 2 313063443679 1343363343993600 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 3962828401 16792041799920 25 NB :=
  (good_split (chkN_sound [(2, 8753887937809, 37899638342419440, 49), (2, 11131584978409, 48075615673170960, 55), (2, 233806875659, 1007522507995200, 61), (2, 13794605663881, 59460620013516720, 61), (2, 241732532461, 1041106591595040, 63), (2, 14745684480121, 63524294129097360, 63), (2, 19976617969441, 85857709722990960, 73), (2, 289286473273, 1242611093194080, 75), (2, 313063443679, 1343363343993600, 81)] (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 sk_nil))))))))) 3 3962828401 16792041799920 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3962828401 16792041799920 81 NB (by decide +kernel) rfl (by decide)))

private theorem near37 : Good 2 769659823709 3316763021853600 39 NB :=
  (chkN_sound [] sk_nil 2 769659823709 3316763021853600 39 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 17658767 75763670400 45 NB :=
  (chkN_sound [] sk_nil 2 17658767 75763670400 45 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 32651060183 140162790240000 45 NB :=
  (chkN_sound [] sk_nil 2 32651060183 140162790240000 45 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 1403995587869 6027001702221600 45 NB :=
  (chkN_sound [] sk_nil 2 1403995587869 6027001702221600 45 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 907167821 3886331911200 49 NB :=
  (chkN_sound [] sk_nil 2 907167821 3886331911200 49 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 2003933716589 8584989843117600 49 NB :=
  (chkN_sound [] sk_nil 2 2003933716589 8584989843117600 49 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 1429538789 6097253565600 61 NB :=
  (chkN_sound [] sk_nil 2 1429538789 6097253565600 61 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 4976224524509 21224642975949600 61 NB :=
  (chkN_sound [] sk_nil 2 4976224524509 21224642975949600 61 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 25050809 106757899200 63 NB :=
  (chkN_sound [] sk_nil 2 25050809 106757899200 63 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 93214060289 397352900822400 63 NB :=
  (chkN_sound [] sk_nil 2 93214060289 397352900822400 63 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 5686057677629 24238528672068000 63 NB :=
  (chkN_sound [] sk_nil 2 5686057677629 24238528672068000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near48 : Good 3 410669 1721901600 31 NB :=
  (good_split (chkN_sound [(2, 769659823709, 3316763021853600, 39), (2, 17658767, 75763670400, 45), (2, 32651060183, 140162790240000, 45), (2, 1403995587869, 6027001702221600, 45), (2, 907167821, 3886331911200, 49), (2, 2003933716589, 8584989843117600, 49), (2, 1429538789, 6097253565600, 61), (2, 4976224524509, 21224642975949600, 61), (2, 25050809, 106757899200, 63), (2, 93214060289, 397352900822400, 63), (2, 5686057677629, 24238528672068000, 63)] (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 sk_nil))))))))))) 3 410669 1721901600 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 410669 1721901600 63 NB (by decide +kernel) rfl (by decide)))

private theorem near49 : Good 2 40715872048201 174983949421167120 45 NB :=
  (chkN_sound [] sk_nil 2 40715872048201 174983949421167120 45 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 559741847 2399642069760 49 NB :=
  (chkN_sound [] sk_nil 2 559741847 2399642069760 49 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 26307866809 112833169821840 49 NB :=
  (chkN_sound [] sk_nil 2 26307866809 112833169821840 49 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 33453507409 143128650952560 55 NB :=
  (chkN_sound [] sk_nil 2 33453507409 143128650952560 55 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 93970902311881 402051080123069520 55 NB :=
  (chkN_sound [] sk_nil 2 93970902311881 402051080123069520 55 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 702654659 2999552587200 61 NB :=
  (chkN_sound [] sk_nil 2 702654659 2999552587200 61 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 41456624881 177023595187920 61 NB :=
  (chkN_sound [] sk_nil 2 41456624881 177023595187920 61 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 2445940867979 10444442108630400 61 NB :=
  (chkN_sound [] sk_nil 2 2445940867979 10444442108630400 61 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 726473461 3099537673440 63 NB :=
  (chkN_sound [] sk_nil 2 726473461 3099537673440 63 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 44314881121 189121790622960 63 NB :=
  (chkN_sound [] sk_nil 2 44314881121 189121790622960 63 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 2703207748381 11536479220543680 63 NB :=
  (chkN_sound [] sk_nil 2 2703207748381 11536479220543680 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 3 11909401 49992543120 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 11909401 49992543120 31 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 40715872048201, 174983949421167120, 45), (2, 559741847, 2399642069760, 49), (2, 26307866809, 112833169821840, 49), (2, 33453507409, 143128650952560, 55), (2, 93970902311881, 402051080123069520, 55), (2, 702654659, 2999552587200, 61), (2, 41456624881, 177023595187920, 61), (2, 2445940867979, 10444442108630400, 61), (2, 726473461, 3099537673440, 63), (2, 44314881121, 189121790622960, 63), (2, 2703207748381, 11536479220543680, 63)] (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil))))))))))) 3 11909401 49992543120 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11909401 49992543120 63 NB (by decide +kernel) rfl (by decide))))

private theorem near61 : Good 3 345372629 1449841147200 31 NB :=
  (chkN_sound [] sk_nil 3 345372629 1449841147200 31 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 34865021524921 148882940806606320 61 NB :=
  (chkN_sound [] sk_nil 2 34865021524921 148882940806606320 61 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 610964180701 2606817941262240 63 NB :=
  (chkN_sound [] sk_nil 2 610964180701 2606817941262240 63 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 37268815022761 159057939867662160 63 NB :=
  (chkN_sound [] sk_nil 2 37268815022761 159057939867662160 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near65 : Good 3 10015806241 42045450665520 31 NB :=
  (good_split (chkN_sound [(2, 34865021524921, 148882940806606320, 61), (2, 610964180701, 2606817941262240, 63), (2, 37268815022761, 159057939867662160, 63)] (sk_cons near62 (sk_cons near63 (sk_cons near64 sk_nil))) 3 10015806241 42045450665520 31 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10015806241 42045450665520 71 NB (by decide +kernel) rfl (by decide)))

private theorem near66 : Good 2 64535383401013 276438479911925760 45 NB :=
  (chkN_sound [] sk_nil 2 64535383401013 276438479911925760 45 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 20632577 88161361920 49 NB :=
  (chkN_sound [] sk_nil 2 20632577 88161361920 49 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 969731119 4145420705280 49 NB :=
  (chkN_sound [] sk_nil 2 969731119 4145420705280 49 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 1233125719 5258457899520 55 NB :=
  (chkN_sound [] sk_nil 2 1233125719 5258457899520 55 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 3463850144671 14771107421283840 55 NB :=
  (chkN_sound [] sk_nil 2 3463850144671 14771107421283840 55 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 25900469 110201702400 61 NB :=
  (chkN_sound [] sk_nil 2 25900469 110201702400 61 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 1528127671 6503737136640 61 NB :=
  (chkN_sound [] sk_nil 2 1528127671 6503737136640 61 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 90159532589 383722327756800 61 NB :=
  (chkN_sound [] sk_nil 2 90159532589 383722327756800 61 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 5319412422751 22639619174346240 61 NB :=
  (chkN_sound [] sk_nil 2 5319412422751 22639619174346240 61 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 1633485511 6948217336320 63 NB :=
  (chkN_sound [] sk_nil 2 1633485511 6948217336320 63 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 6078199586431 25854430583539200 63 NB :=
  (chkN_sound [] sk_nil 2 6078199586431 25854430583539200 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near77 : Good 3 438991 1836695040 33 NB :=
  (good_split (chkN_sound [(2, 64535383401013, 276438479911925760, 45), (2, 20632577, 88161361920, 49), (2, 969731119, 4145420705280, 49), (2, 1233125719, 5258457899520, 55), (2, 3463850144671, 14771107421283840, 55), (2, 25900469, 110201702400, 61), (2, 1528127671, 6503737136640, 61), (2, 90159532589, 383722327756800, 61), (2, 5319412422751, 22639619174346240, 61), (2, 1633485511, 6948217336320, 63), (2, 6078199586431, 25854430583539200, 63)] (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 sk_nil))))))))))) 3 438991 1836695040 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 438991 1836695040 63 NB (by decide +kernel) rfl (by decide)))

private theorem near78 : Good 3 13608721 56994942960 33 NB :=
  (chkN_sound [] sk_nil 3 13608721 56994942960 33 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 3 421870351 1766900628480 33 NB :=
  (chkN_sound [] sk_nil 3 421870351 1766900628480 33 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 3 523957 2181075360 39 NB :=
  (chkN_sound [] sk_nil 3 523957 2181075360 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near81 : Good 4 14161 57396720 19 NB :=
  (good_split (chkN_sound [(3, 325703, 1377521280, 25), (3, 7491169, 31740386160, 25), (3, 172296887, 730086278400, 25), (3, 3962828401, 16792041799920, 25), (3, 410669, 1721901600, 31), (3, 11909401, 49992543120, 31), (3, 345372629, 1449841147200, 31), (3, 10015806241, 42045450665520, 31), (3, 438991, 1836695040, 33), (3, 13608721, 56994942960, 33), (3, 421870351, 1766900628480, 33)] (sk_cons near8 (sk_cons near20 (sk_cons near26 (sk_cons near36 (sk_cons near48 (sk_cons near60 (sk_cons near61 (sk_cons near65 (sk_cons near77 (sk_cons near78 (sk_cons near79 sk_nil))))))))))) 4 14161 57396720 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 523957, 2181075360, 39)] (sk_cons near80 sk_nil) 4 14161 57396720 33 NB (by decide +kernel) rfl (by decide)))

private theorem near82 : Good 2 2917973177 12741901332480 33 NB :=
  (chkN_sound [] sk_nil 2 2917973177 12741901332480 33 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 7483848173669 32412211514496000 45 NB :=
  (chkN_sound [] sk_nil 2 7483848173669 32412211514496000 45 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 207929120903 898702228356480 49 NB :=
  (chkN_sound [] sk_nil 2 207929120903 898702228356480 49 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 327660149327 1409971019322240 61 NB :=
  (chkN_sound [] sk_nil 2 327660149327 1409971019322240 61 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 5741818187 24687433831680 63 NB :=
  (chkN_sound [] sk_nil 2 5741818187 24687433831680 63 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 474500089847 2035916922280320 73 NB :=
  (chkN_sound [] sk_nil 2 474500089847 2035916922280320 73 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 6871356191 29465646831360 75 NB :=
  (chkN_sound [] sk_nil 2 6871356191 29465646831360 75 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 36617457141839 157051897611148800 75 NB :=
  (chkN_sound [] sk_nil 2 36617457141839 157051897611148800 75 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 7436125193 31854753331200 81 NB :=
  (chkN_sound [] sk_nil 2 7436125193 31854753331200 81 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 46408857329513 198837370293350400 81 NB :=
  (chkN_sound [] sk_nil 2 46408857329513 198837370293350400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 3 94128167 398184416640 25 NB :=
  (good_split (chkN_sound [(2, 2917973177, 12741901332480, 33), (2, 7483848173669, 32412211514496000, 45), (2, 207929120903, 898702228356480, 49), (2, 327660149327, 1409971019322240, 61), (2, 5741818187, 24687433831680, 63), (2, 474500089847, 2035916922280320, 73), (2, 6871356191, 29465646831360, 75), (2, 36617457141839, 157051897611148800, 75), (2, 7436125193, 31854753331200, 81), (2, 46408857329513, 198837370293350400, 81)] (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 sk_nil)))))))))) 3 94128167 398184416640 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 94128167 398184416640 81 NB (by decide +kernel) rfl (by decide)))

private theorem near93 : Good 3 2164947841 9174832600080 25 NB :=
  (chkN_sound [] sk_nil 3 2164947841 9174832600080 25 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 3 49793800343 211037740819200 25 NB :=
  (chkN_sound [] sk_nil 3 49793800343 211037740819200 25 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 3 118683341 497730520800 31 NB :=
  (chkN_sound [] sk_nil 3 118683341 497730520800 31 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 7602973507801 32615401704103920 49 NB :=
  (chkN_sound [] sk_nil 2 7602973507801 32615401704103920 49 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 9668063641201 41372572033163280 55 NB :=
  (chkN_sound [] sk_nil 2 9668063641201 41372572033163280 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near98 : Good 3 3441816889 14450776120560 31 NB :=
  (good_split (chkN_sound [(2, 7602973507801, 32615401704103920, 49), (2, 9668063641201, 41372572033163280, 55)] (sk_cons near96 (sk_cons near97 sk_nil)) 3 3441816889 14450776120560 31 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3441816889 14450776120560 59 NB (by decide +kernel) rfl (by decide)))

private theorem near99 : Good 3 126868399 530912555520 33 NB :=
  (chkN_sound [] sk_nil 3 126868399 530912555520 33 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 3 121920531439 510737878410240 33 NB :=
  (chkN_sound [] sk_nil 3 121920531439 510737878410240 33 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 3 151423573 630458659680 39 NB :=
  (chkN_sound [] sk_nil 3 151423573 630458659680 39 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 3 207298871437 863728363761600 39 NB :=
  (chkN_sound [] sk_nil 3 207298871437 863728363761600 39 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 3 175978747 730004763840 45 NB :=
  (chkN_sound [] sk_nil 3 175978747 730004763840 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near104 : Good 4 4092529 16591017360 19 NB :=
  (good_split (chkN_sound [(3, 94128167, 398184416640, 25), (3, 2164947841, 9174832600080, 25), (3, 49793800343, 211037740819200, 25), (3, 118683341, 497730520800, 31), (3, 3441816889, 14450776120560, 31), (3, 126868399, 530912555520, 33), (3, 121920531439, 510737878410240, 33), (3, 151423573, 630458659680, 39), (3, 207298871437, 863728363761600, 39), (3, 175978747, 730004763840, 45)] (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 (sk_cons near102 (sk_cons near103 sk_nil)))))))))) 4 4092529 16591017360 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4092529 16591017360 45 NB (by decide +kernel) rfl (by decide)))

private theorem near105 : Good 3 27203040263 115075377175680 25 NB :=
  (chkN_sound [] sk_nil 3 27203040263 115075377175680 25 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 3 36664967311 153433836234240 33 NB :=
  (chkN_sound [] sk_nil 3 36664967311 153433836234240 33 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 3 1136613986641 4761243730643760 33 NB :=
  (chkN_sound [] sk_nil 3 1136613986641 4761243730643760 33 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 3 43761412597 182202680528160 39 NB :=
  (chkN_sound [] sk_nil 3 43761412597 182202680528160 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near109 : Good 4 1182740881 4794807382320 19 NB :=
  (good_split (chkN_sound [(3, 27203040263, 115075377175680, 25), (3, 36664967311, 153433836234240, 33), (3, 1136613986641, 4761243730643760, 33), (3, 43761412597, 182202680528160, 39)] (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 sk_nil)))) 4 1182740881 4794807382320 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1182740881 4794807382320 45 NB (by decide +kernel) rfl (by decide)))

private theorem near110 : Good 4 341812114609 1385699336855760 19 NB :=
  (chkN_sound [] sk_nil 4 341812114609 1385699336855760 19 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 33347489 145526515200 45 NB :=
  (chkN_sound [] sk_nil 2 33347489 145526515200 45 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 61659507161 269224053120000 45 NB :=
  (chkN_sound [] sk_nil 2 61659507161 269224053120000 45 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 6119249496563 26599009013596800 55 NB :=
  (chkN_sound [] sk_nil 2 6119249496563 26599009013596800 55 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 2699595563 11711577052800 61 NB :=
  (chkN_sound [] sk_nil 2 2699595563 11711577052800 61 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 9397292154803 40768198166044800 61 NB :=
  (chkN_sound [] sk_nil 2 9397292154803 40768198166044800 61 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 47306903 205060089600 63 NB :=
  (chkN_sound [] sk_nil 2 47306903 205060089600 63 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 176028986063 763233653491200 63 NB :=
  (chkN_sound [] sk_nil 2 176028986063 763233653491200 63 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 10737768149843 46557256170384000 63 NB :=
  (chkN_sound [] sk_nil 2 10737768149843 46557256170384000 63 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 15627657811283 67658058457372800 69 NB :=
  (chkN_sound [] sk_nil 2 15627657811283 67658058457372800 69 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 3909411443 16910842550400 73 NB :=
  (chkN_sound [] sk_nil 2 3909411443 16910842550400 73 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 19707343084163 85247795430864000 73 NB :=
  (chkN_sound [] sk_nil 2 19707343084163 85247795430864000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near122 : Good 3 775523 3307420800 21 NB :=
  (good_split (chkN_sound [(2, 33347489, 145526515200, 45), (2, 61659507161, 269224053120000, 45), (2, 6119249496563, 26599009013596800, 55), (2, 2699595563, 11711577052800, 61), (2, 9397292154803, 40768198166044800, 61), (2, 47306903, 205060089600, 63), (2, 176028986063, 763233653491200, 63), (2, 10737768149843, 46557256170384000, 63), (2, 15627657811283, 67658058457372800, 69), (2, 3909411443, 16910842550400, 73), (2, 19707343084163, 85247795430864000, 73)] (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 sk_nil))))))))))) 3 775523 3307420800 21 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 775523 3307420800 73 NB (by decide +kernel) rfl (by decide)))

private theorem near123 : Good 2 17077791983 74231752435200 63 NB :=
  (chkN_sound [] sk_nil 2 17077791983 74231752435200 63 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 20437357619 88599188390400 75 NB :=
  (chkN_sound [] sk_nil 2 20437357619 88599188390400 75 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 22117140437 95782906368000 81 NB :=
  (chkN_sound [] sk_nil 2 22117140437 95782906368000 81 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 2217593283563 9591460786425600 91 NB :=
  (chkN_sound [] sk_nil 2 2217593283563 9591460786425600 91 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 2855910754403 12335641053868800 103 NB :=
  (chkN_sound [] sk_nil 2 2855910754403 12335641053868800 103 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 28836271709 124517778278400 105 NB :=
  (chkN_sound [] sk_nil 2 28836271709 124517778278400 105 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 3574857800507 15424639784236800 115 NB :=
  (chkN_sound [] sk_nil 2 3574857800507 15424639784236800 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near130 : Good 3 279963803 1197286329600 21 NB :=
  (good_split (chkN_sound [(2, 17077791983, 74231752435200, 63), (2, 20437357619, 88599188390400, 75), (2, 22117140437, 95782906368000, 81), (2, 2217593283563, 9591460786425600, 91), (2, 2855910754403, 12335641053868800, 103), (2, 28836271709, 124517778278400, 105), (2, 3574857800507, 15424639784236800, 115)] (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 sk_nil))))))) 3 279963803 1197286329600 21 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 279963803 1197286329600 115 NB (by decide +kernel) rfl (by decide)))

private theorem near131 : Good 3 5319312257 22748605633440 21 NB :=
  (chkN_sound [] sk_nil 3 5319312257 22748605633440 21 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 354090373007 1548195738670080 33 NB :=
  (chkN_sound [] sk_nil 2 354090373007 1548195738670080 33 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 3 11422270097 48381116833440 25 NB :=
  (chkN_sound [(2, 354090373007, 1548195738670080, 33)] (sk_cons near132 sk_nil) 3 11422270097 48381116833440 25 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 75828557273 325094162870880 49 NB :=
  (chkN_sound [] sk_nil 2 75828557273 325094162870880 49 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 2093952917 8930366902080 63 NB :=
  (chkN_sound [] sk_nil 2 2093952917 8930366902080 63 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 7791598804157 33238825609541760 63 NB :=
  (chkN_sound [] sk_nil 2 7791598804157 33238825609541760 63 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 173042895977 736467193069920 73 NB :=
  (chkN_sound [] sk_nil 2 173042895977 736467193069920 73 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 3 34327097 144038175840 31 NB :=
  (chkN_sound [(2, 75828557273, 325094162870880, 49), (2, 2093952917, 8930366902080, 63), (2, 7791598804157, 33238825609541760, 63), (2, 173042895977, 736467193069920, 73)] (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 sk_nil)))) 3 34327097 144038175840 31 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 3 1265327 5291873280 33 NB :=
  (chkN_sound [] sk_nil 3 1265327 5291873280 33 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 3 1510229 6284099520 39 NB :=
  (chkN_sound [] sk_nil 3 1510229 6284099520 39 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 4 40817 165371040 19 NB :=
  (chkN_sound [(3, 775523, 3307420800, 21), (3, 279963803, 1197286329600, 21), (3, 5319312257, 22748605633440, 21), (3, 11422270097, 48381116833440, 25), (3, 34327097, 144038175840, 31), (3, 1265327, 5291873280, 33), (3, 1510229, 6284099520, 39)] (sk_cons near122 (sk_cons near130 (sk_cons near131 (sk_cons near133 (sk_cons near138 (sk_cons near139 (sk_cons near140 sk_nil))))))) 4 40817 165371040 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near142 : Good 2 619642877 2707675161600 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 619642877 2707675161600 49 1325 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 619642877 2707675161600 1325 2013 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 619642877 2707675161600 2013 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near143 : Good 2 29123215219 127317142494400 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 29123215219 127317142494400 49 1769 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29123215219 127317142494400 1769 2475 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 29123215219 127317142494400 2475 3141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29123215219 127317142494400 3141 NB (by decide +kernel) rfl (by decide)))))

private theorem near144 : Good 2 37033549819 161501541409600 55 NB :=
  (chkN_sound [] sk_nil 2 37033549819 161501541409600 55 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 777849569 3384593952000 61 NB :=
  (chkN_sound [] sk_nil 2 777849569 3384593952000 61 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 804217351 3497413750400 63 NB :=
  (chkN_sound [] sk_nil 2 804217351 3497413750400 63 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 49057258411 213398648673600 63 NB :=
  (chkN_sound [] sk_nil 2 49057258411 213398648673600 63 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 2992492763071 13017373978988800 63 NB :=
  (chkN_sound [] sk_nil 2 2992492763071 13017373978988800 63 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 936056261 4061512742400 73 NB :=
  (chkN_sound [] sk_nil 2 936056261 4061512742400 73 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 66459994531 288423814609600 73 NB :=
  (chkN_sound [] sk_nil 2 66459994531 288423814609600 73 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 962424043 4174332540800 75 NB :=
  (chkN_sound [] sk_nil 2 962424043 4174332540800 75 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 70256955139 304782685377600 75 NB :=
  (chkN_sound [] sk_nil 2 70256955139 304782685377600 75 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 5128757725147 22249192442464000 75 NB :=
  (chkN_sound [] sk_nil 2 5128757725147 22249192442464000 75 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 104429600611 451899702491200 91 NB :=
  (chkN_sound [] sk_nil 2 104429600611 451899702491200 91 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 124047230419 536288911694400 99 NB :=
  (chkN_sound [] sk_nil 2 124047230419 536288911694400 99 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 134488872091 581191191457600 103 NB :=
  (chkN_sound [] sk_nil 2 134488872091 581191191457600 103 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 1357940773 5866629516800 105 NB :=
  (chkN_sound [] sk_nil 2 1357940773 5866629516800 105 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 139867899619 604319250129600 105 NB :=
  (chkN_sound [] sk_nil 2 139867899619 604319250129600 105 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 14406393660757 62244939173248000 105 NB :=
  (chkN_sound [] sk_nil 2 14406393660757 62244939173248000 105 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 150942368059 651929205054400 109 NB :=
  (chkN_sound [] sk_nil 2 150942368059 651929205054400 109 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 1437044119 6205088912000 111 NB :=
  (chkN_sound [] sk_nil 2 1437044119 6205088912000 111 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 156637808971 676411101307200 111 NB :=
  (chkN_sound [] sk_nil 2 156637808971 676411101307200 111 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 17073521177839 73728866452384000 111 NB :=
  (chkN_sound [] sk_nil 2 17073521177839 73728866452384000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 3 13183891 56409899200 21 NB :=
  (good_split (chkN_sound [(2, 619642877, 2707675161600, 49), (2, 29123215219, 127317142494400, 49), (2, 37033549819, 161501541409600, 55), (2, 777849569, 3384593952000, 61), (2, 804217351, 3497413750400, 63), (2, 49057258411, 213398648673600, 63), (2, 2992492763071, 13017373978988800, 63), (2, 936056261, 4061512742400, 73), (2, 66459994531, 288423814609600, 73), (2, 962424043, 4174332540800, 75), (2, 70256955139, 304782685377600, 75), (2, 5128757725147, 22249192442464000, 75)] (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 sk_nil)))))))))))) 3 13183891 56409899200 21 75 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 104429600611, 451899702491200, 91), (2, 124047230419, 536288911694400, 99), (2, 134488872091, 581191191457600, 103), (2, 1357940773, 5866629516800, 105), (2, 139867899619, 604319250129600, 105), (2, 14406393660757, 62244939173248000, 105), (2, 150942368059, 651929205054400, 109), (2, 1437044119, 6205088912000, 111), (2, 156637808971, 676411101307200, 111), (2, 17073521177839, 73728866452384000, 111)] (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 sk_nil)))))))))) 3 13183891 56409899200 75 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13183891 56409899200 111 NB (by decide +kernel) rfl (by decide))))

private theorem near165 : Good 2 14779141811 64476514785600 61 NB :=
  (chkN_sound [] sk_nil 2 14779141811 64476514785600 61 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 871969366849 3805188980930160 61 NB :=
  (chkN_sound [] sk_nil 2 871969366849 3805188980930160 61 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 15280129669 66625731945120 63 NB :=
  (chkN_sound [] sk_nil 2 15280129669 66625731945120 63 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 932087909809 4065244257232080 63 NB :=
  (chkN_sound [] sk_nil 2 932087909809 4065244257232080 63 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 18286056817 79521034902240 75 NB :=
  (chkN_sound [] sk_nil 2 18286056817 79521034902240 75 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 1334882147641 5806110156443280 75 NB :=
  (chkN_sound [] sk_nil 2 1334882147641 5806110156443280 75 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 19789020391 85968686380800 81 NB :=
  (chkN_sound [] sk_nil 2 19789020391 85968686380800 81 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 1984162411609 8608689332457360 91 NB :=
  (chkN_sound [] sk_nil 2 1984162411609 8608689332457360 91 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 2555288569729 11071692197267280 103 NB :=
  (chkN_sound [] sk_nil 2 2555288569729 11071692197267280 103 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 25800874687 111759292295040 105 NB :=
  (chkN_sound [] sk_nil 2 25800874687 111759292295040 105 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 2657490092761 11512281714968880 105 NB :=
  (chkN_sound [] sk_nil 2 2657490092761 11512281714968880 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 3 250493929 1074608579760 21 NB :=
  (good_split (chkN_sound [(2, 14779141811, 64476514785600, 61), (2, 871969366849, 3805188980930160, 61), (2, 15280129669, 66625731945120, 63), (2, 932087909809, 4065244257232080, 63), (2, 18286056817, 79521034902240, 75), (2, 1334882147641, 5806110156443280, 75), (2, 19789020391, 85968686380800, 81), (2, 1984162411609, 8608689332457360, 91), (2, 2555288569729, 11071692197267280, 103), (2, 25800874687, 111759292295040, 105), (2, 2657490092761, 11512281714968880, 105)] (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 sk_nil))))))))))) 3 250493929 1074608579760 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 250493929 1074608579760 105 NB (by decide +kernel) rfl (by decide)))

private theorem near177 : Good 2 280803694409 1225223010624000 61 NB :=
  (chkN_sound [] sk_nil 2 280803694409 1225223010624000 61 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 290322463711 1266063777644800 63 NB :=
  (chkN_sound [] sk_nil 2 290322463711 1266063777644800 63 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 375991387429 1633630680832000 81 NB :=
  (chkN_sound [] sk_nil 2 375991387429 1633630680832000 81 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 395028926033 1715312214873600 85 NB :=
  (chkN_sound [] sk_nil 2 395028926033 1715312214873600 85 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 423585233939 1837834515936000 91 NB :=
  (chkN_sound [] sk_nil 2 423585233939 1837834515936000 91 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 490216619053 2123719885081600 105 NB :=
  (chkN_sound [] sk_nil 2 490216619053 2123719885081600 105 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 518772926959 2246242186144000 111 NB :=
  (chkN_sound [] sk_nil 2 518772926959 2246242186144000 111 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 604441850677 2613809089331200 129 NB :=
  (chkN_sound [] sk_nil 2 604441850677 2613809089331200 129 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 623479389281 2695490623372800 133 NB :=
  (chkN_sound [] sk_nil 2 623479389281 2695490623372800 133 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 661554466489 2858853691456000 141 NB :=
  (chkN_sound [] sk_nil 2 661554466489 2858853691456000 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near187 : Good 3 4759384651 20420383510400 21 NB :=
  (good_split (chkN_sound [(2, 280803694409, 1225223010624000, 61), (2, 290322463711, 1266063777644800, 63), (2, 375991387429, 1633630680832000, 81), (2, 395028926033, 1715312214873600, 85), (2, 423585233939, 1837834515936000, 91), (2, 490216619053, 2123719885081600, 105), (2, 518772926959, 2246242186144000, 111), (2, 604441850677, 2613809089331200, 129), (2, 623479389281, 2695490623372800, 133), (2, 661554466489, 2858853691456000, 141)] (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 sk_nil)))))))))) 3 4759384651 20420383510400 21 141 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4759384651 20420383510400 141 NB (by decide +kernel) rfl (by decide)))

private theorem near188 : Good 2 7505549594627 32591169004175040 85 NB :=
  (chkN_sound [] sk_nil 2 7505549594627 32591169004175040 85 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 8048119444841 34919109647330400 91 NB :=
  (chkN_sound [] sk_nil 2 8048119444841 34919109647330400 91 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 9314115762007 40350971148026240 105 NB :=
  (chkN_sound [] sk_nil 2 9314115762007 40350971148026240 105 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 9856685612221 42678911791181600 111 NB :=
  (chkN_sound [] sk_nil 2 9856685612221 42678911791181600 111 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 11846108396339 51214694149417920 133 NB :=
  (chkN_sound [] sk_nil 2 11846108396339 51214694149417920 133 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 12388678246553 53542634792573280 139 NB :=
  (chkN_sound [] sk_nil 2 12388678246553 53542634792573280 139 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 12569534863291 54318615006958400 141 NB :=
  (chkN_sound [] sk_nil 2 12569534863291 54318615006958400 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near195 : Good 3 90428308369 387990107192560 21 NB :=
  (good_split (chkN_sound [(2, 7505549594627, 32591169004175040, 85), (2, 8048119444841, 34919109647330400, 91), (2, 9314115762007, 40350971148026240, 105), (2, 9856685612221, 42678911791181600, 111), (2, 11846108396339, 51214694149417920, 133), (2, 12388678246553, 53542634792573280, 139), (2, 12569534863291, 54318615006958400, 141)] (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 sk_nil))))))) 3 90428308369 387990107192560 21 153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 90428308369 387990107192560 153 NB (by decide +kernel) rfl (by decide)))

private theorem near196 : Good 2 590499539 2572291403520 39 NB :=
  (chkN_sound [] sk_nil 2 590499539 2572291403520 39 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 808393868891 3524039222822400 39 NB :=
  (chkN_sound [] sk_nil 2 808393868891 3524039222822400 39 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 750094009 3249210193920 49 NB :=
  (chkN_sound [] sk_nil 2 750094009 3249210193920 49 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 35254418423 152780570993280 49 NB :=
  (chkN_sound [] sk_nil 2 35254418423 152780570993280 49 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 44830086623 193801849691520 55 NB :=
  (chkN_sound [] sk_nil 2 44830086623 193801849691520 55 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 941607373 4061512742400 61 NB :=
  (chkN_sound [] sk_nil 2 941607373 4061512742400 61 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 55554835007 239696943680640 61 NB :=
  (chkN_sound [] sk_nil 2 55554835007 239696943680640 61 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 3277735265413 14142187369036800 61 NB :=
  (chkN_sound [] sk_nil 2 3277735265413 14142187369036800 61 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 973526267 4196896500480 63 NB :=
  (chkN_sound [] sk_nil 2 973526267 4196896500480 63 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 59385102287 256078378408320 63 NB :=
  (chkN_sound [] sk_nil 2 59385102287 256078378408320 63 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 3622491239507 15620848774786560 63 NB :=
  (chkN_sound [] sk_nil 2 3622491239507 15620848774786560 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near207 : Good 3 15959447 67691879040 25 NB :=
  (good_split (chkN_sound [(2, 590499539, 2572291403520, 39), (2, 808393868891, 3524039222822400, 39), (2, 750094009, 3249210193920, 49), (2, 35254418423, 152780570993280, 49), (2, 44830086623, 193801849691520, 55), (2, 941607373, 4061512742400, 61), (2, 55554835007, 239696943680640, 61), (2, 3277735265413, 14142187369036800, 61), (2, 973526267, 4196896500480, 63), (2, 59385102287, 256078378408320, 63), (2, 3622491239507, 15620848774786560, 63)] (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 sk_nil))))))))))) 3 15959447 67691879040 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15959447 67691879040 63 NB (by decide +kernel) rfl (by decide)))

private theorem near208 : Good 2 13581489397 59269881089440 39 NB :=
  (chkN_sound [] sk_nil 2 13581489397 59269881089440 39 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 17252162207 74867218218240 49 NB :=
  (chkN_sound [] sk_nil 2 17252162207 74867218218240 49 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 810851623729 3520318989970160 49 NB :=
  (chkN_sound [] sk_nil 2 810851623729 3520318989970160 49 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 1277761205161 5523017077308080 61 NB :=
  (chkN_sound [] sk_nil 2 1277761205161 5523017077308080 61 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 22391104141 96703490198560 63 NB :=
  (chkN_sound [] sk_nil 2 22391104141 96703490198560 63 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 1365857352601 5900472635825040 63 NB :=
  (chkN_sound [] sk_nil 2 1365857352601 5900472635825040 63 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 1850386163521 7974918473955440 73 NB :=
  (chkN_sound [] sk_nil 2 1850386163521 7974918473955440 73 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 26795911513 115420294753120 75 NB :=
  (chkN_sound [] sk_nil 2 26795911513 115420294753120 75 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 1956101540449 8427241250690640 75 NB :=
  (chkN_sound [] sk_nil 2 1956101540449 8427241250690640 75 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 2528726498809 10876023179912240 85 NB :=
  (chkN_sound [] sk_nil 2 2528726498809 10876023179912240 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 3 367067281 1559733712880 25 NB :=
  (good_split (chkN_sound [(2, 13581489397, 59269881089440, 39), (2, 17252162207, 74867218218240, 49), (2, 810851623729, 3520318989970160, 49), (2, 1277761205161, 5523017077308080, 61), (2, 22391104141, 96703490198560, 63), (2, 1365857352601, 5900472635825040, 63), (2, 1850386163521, 7974918473955440, 73), (2, 26795911513, 115420294753120, 75), (2, 1956101540449, 8427241250690640, 75), (2, 2528726498809, 10876023179912240, 85)] (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 (sk_cons near216 (sk_cons near217 sk_nil)))))))))) 3 367067281 1559733712880 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 367067281 1559733712880 85 NB (by decide +kernel) rfl (by decide)))

private theorem near219 : Good 2 312374256131 1363314443865600 39 NB :=
  (chkN_sound [] sk_nil 2 312374256131 1363314443865600 39 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 31414719109823 135721540556409600 63 NB :=
  (chkN_sound [] sk_nil 2 31414719109823 135721540556409600 63 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 42558881760983 183437546091705600 73 NB :=
  (chkN_sound [] sk_nil 2 42558881760983 183437546091705600 73 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 616305964799 2654875495948800 75 NB :=
  (chkN_sound [] sk_nil 2 616305964799 2654875495948800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near223 : Good 3 8442547463 35876695891200 25 NB :=
  (good_split (chkN_sound [(2, 312374256131, 1363314443865600, 39), (2, 31414719109823, 135721540556409600, 63), (2, 42558881760983, 183437546091705600, 73), (2, 616305964799, 2654875495948800, 75)] (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 sk_nil)))) 3 8442547463 35876695891200 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8442547463 35876695891200 75 NB (by decide +kernel) rfl (by decide)))

private theorem near224 : Good 2 15340108740271 66013346079404800 81 NB :=
  (chkN_sound [] sk_nil 2 15340108740271 66013346079404800 81 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 16116823106867 69314013383375040 85 NB :=
  (chkN_sound [] sk_nil 2 16116823106867 69314013383375040 85 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 17281894656761 74265014339330400 91 NB :=
  (chkN_sound [] sk_nil 2 17281894656761 74265014339330400 91 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 3 194178591649 825166825992560 25 NB :=
  (chkN_sound [(2, 15340108740271, 66013346079404800, 81), (2, 16116823106867, 69314013383375040, 85), (2, 17281894656761, 74265014339330400, 91)] (sk_cons near224 (sk_cons near225 (sk_cons near226 sk_nil))) 3 194178591649 825166825992560 25 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 18583810831901 80748373284084000 33 NB :=
  (chkN_sound [] sk_nil 2 18583810831901 80748373284084000 33 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 744542897 3215364254400 39 NB :=
  (chkN_sound [] sk_nil 2 744542897 3215364254400 39 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 1019279225993 4405049028528000 39 NB :=
  (chkN_sound [] sk_nil 2 1019279225993 4405049028528000 39 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 37713331361741 162986898670384800 39 NB :=
  (chkN_sound [] sk_nil 2 37713331361741 162986898670384800 39 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 865279583 3723053347200 45 NB :=
  (chkN_sound [] sk_nil 2 865279583 3723053347200 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 37207022069 160175908778400 45 NB :=
  (chkN_sound [] sk_nil 2 37207022069 160175908778400 45 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 1599901948967 6887648692320000 45 NB :=
  (chkN_sound [] sk_nil 2 1599901948967 6887648692320000 45 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 68795783805581 296168978384608800 45 NB :=
  (chkN_sound [] sk_nil 2 68795783805581 296168978384608800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near236 : Good 3 20122781 84614848800 31 NB :=
  (good_split (chkN_sound [(2, 18583810831901, 80748373284084000, 33), (2, 744542897, 3215364254400, 39), (2, 1019279225993, 4405049028528000, 39), (2, 37713331361741, 162986898670384800, 39), (2, 865279583, 3723053347200, 45), (2, 37207022069, 160175908778400, 45), (2, 1599901948967, 6887648692320000, 45), (2, 68795783805581, 296168978384608800, 45)] (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 sk_nil)))))))) 3 20122781 84614848800 31 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20122781 84614848800 47 NB (by decide +kernel) rfl (by decide)))

private theorem near237 : Good 2 21591744013 93352742186080 39 NB :=
  (chkN_sound [] sk_nil 2 21591744013 93352742186080 39 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 798894528481 3456508111995120 39 NB :=
  (chkN_sound [] sk_nil 2 798894528481 3456508111995120 39 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 25093107907 108092648847040 45 NB :=
  (chkN_sound [] sk_nil 2 25093107907 108092648847040 45 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 1079003640001 4650440551532880 45 NB :=
  (chkN_sound [] sk_nil 2 1079003640001 4650440551532880 45 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 46397156520043 199971400367024000 45 NB :=
  (chkN_sound [] sk_nil 2 46397156520043 199971400367024000 45 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 27427350503 117919253287680 49 NB :=
  (chkN_sound [] sk_nil 2 27427350503 117919253287680 49 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 1289085473641 5544661555631120 49 NB :=
  (chkN_sound [] sk_nil 2 1289085473641 5544661555631120 49 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 1639221863041 7033392128388080 55 NB :=
  (chkN_sound [] sk_nil 2 1639221863041 7033392128388080 55 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 34430078291 147399066609600 61 NB :=
  (chkN_sound [] sk_nil 2 34430078291 147399066609600 61 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 2031374619169 8699001581076560 61 NB :=
  (chkN_sound [] sk_nil 2 2031374619169 8699001581076560 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near247 : Good 3 583560649 2456651110160 31 NB :=
  (good_split (chkN_sound [(2, 21591744013, 93352742186080, 39), (2, 798894528481, 3456508111995120, 39), (2, 25093107907, 108092648847040, 45), (2, 1079003640001, 4650440551532880, 45), (2, 46397156520043, 199971400367024000, 45), (2, 27427350503, 117919253287680, 49), (2, 1289085473641, 5544661555631120, 49), (2, 1639221863041, 7033392128388080, 55), (2, 34430078291, 147399066609600, 61), (2, 2031374619169, 8699001581076560, 61)] (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 sk_nil)))))))))) 3 583560649 2456651110160 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 583560649 2456651110160 61 NB (by decide +kernel) rfl (by decide)))

private theorem near248 : Good 2 58909863955901 252281033223873600 61 NB :=
  (chkN_sound [] sk_nil 2 58909863955901 252281033223873600 61 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 1032318788081 4417233566755200 63 NB :=
  (chkN_sound [] sk_nil 2 1032318788081 4417233566755200 63 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 62971446072941 269522493274756800 63 NB :=
  (chkN_sound [] sk_nil 2 62971446072941 269522493274756800 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near251 : Good 3 16923258821 71245702689600 31 NB :=
  (good_split (chkN_sound [(2, 58909863955901, 252281033223873600, 61), (2, 1032318788081, 4417233566755200, 63), (2, 62971446072941, 269522493274756800, 63)] (sk_cons near248 (sk_cons near249 (sk_cons near250 sk_nil))) 3 16923258821 71245702689600 31 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 16923258821 71245702689600 73 NB (by decide +kernel) rfl (by decide)))

private theorem near252 : Good 3 490774505809 2066128198493360 31 NB :=
  (chkN_sound [] sk_nil 3 490774505809 2066128198493360 31 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 1710240014413 7346825271808000 45 NB :=
  (chkN_sound [] sk_nil 2 1710240014413 7346825271808000 45 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 1010996273 4332280258560 49 NB :=
  (chkN_sound [] sk_nil 2 1010996273 4332280258560 49 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 47516824831 203707427991040 49 NB :=
  (chkN_sound [] sk_nil 2 47516824831 203707427991040 49 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 60423160231 258402466255360 55 NB :=
  (chkN_sound [] sk_nil 2 60423160231 258402466255360 55 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 1269122981 5415350323200 61 NB :=
  (chkN_sound [] sk_nil 2 1269122981 5415350323200 61 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 74878255879 319595924907520 61 NB :=
  (chkN_sound [] sk_nil 2 74878255879 319595924907520 61 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 4417817096861 18856249825382400 61 NB :=
  (chkN_sound [] sk_nil 2 4417817096861 18856249825382400 61 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 80040790039 341437837877760 63 NB :=
  (chkN_sound [] sk_nil 2 80040790039 341437837877760 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near261 : Good 3 21510559 90255838720 33 NB :=
  (good_split (chkN_sound [(2, 1710240014413, 7346825271808000, 45), (2, 1010996273, 4332280258560, 49), (2, 47516824831, 203707427991040, 49), (2, 60423160231, 258402466255360, 55), (2, 1269122981, 5415350323200, 61), (2, 74878255879, 319595924907520, 61), (2, 4417817096861, 18856249825382400, 61), (2, 80040790039, 341437837877760, 63)] (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 sk_nil)))))))) 3 21510559 90255838720 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21510559 90255838720 63 NB (by decide +kernel) rfl (by decide)))

private theorem near262 : Good 3 666827329 2800751495280 33 NB :=
  (chkN_sound [] sk_nil 3 666827329 2800751495280 33 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 3 20671647199 86826116848640 33 NB :=
  (chkN_sound [] sk_nil 3 20671647199 86826116848640 33 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 3 25673893 107178808480 39 NB :=
  (chkN_sound [] sk_nil 3 25673893 107178808480 39 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 3 1283000761 5339196959280 45 NB :=
  (chkN_sound [] sk_nil 3 1283000761 5339196959280 45 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 3 55169032723 229588289744000 45 NB :=
  (chkN_sound [] sk_nil 3 55169032723 229588289744000 45 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 3 2372268407089 9872299279486960 45 NB :=
  (chkN_sound [] sk_nil 3 2372268407089 9872299279486960 45 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 3 32612783 135383758080 49 NB :=
  (chkN_sound [] sk_nil 3 32612783 135383758080 49 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 3 1532800801 6365857124720 49 NB :=
  (chkN_sound [] sk_nil 3 1532800801 6365857124720 49 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 3 1949134201 8075077070480 55 NB :=
  (chkN_sound [] sk_nil 3 1949134201 8075077070480 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 4 693889 2820494960 19 NB :=
  (good_split (chkN_sound [(3, 13183891, 56409899200, 21), (3, 250493929, 1074608579760, 21), (3, 4759384651, 20420383510400, 21), (3, 90428308369, 387990107192560, 21), (3, 15959447, 67691879040, 25), (3, 367067281, 1559733712880, 25), (3, 8442547463, 35876695891200, 25), (3, 194178591649, 825166825992560, 25), (3, 20122781, 84614848800, 31), (3, 583560649, 2456651110160, 31), (3, 16923258821, 71245702689600, 31), (3, 490774505809, 2066128198493360, 31)] (sk_cons near164 (sk_cons near176 (sk_cons near187 (sk_cons near195 (sk_cons near207 (sk_cons near218 (sk_cons near223 (sk_cons near227 (sk_cons near236 (sk_cons near247 (sk_cons near251 (sk_cons near252 sk_nil)))))))))))) 4 693889 2820494960 19 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 21510559, 90255838720, 33), (3, 666827329, 2800751495280, 33), (3, 20671647199, 86826116848640, 33), (3, 25673893, 107178808480, 39), (3, 1283000761, 5339196959280, 45), (3, 55169032723, 229588289744000, 45), (3, 2372268407089, 9872299279486960, 45), (3, 32612783, 135383758080, 49), (3, 1532800801, 6365857124720, 49), (3, 1949134201, 8075077070480, 55)] (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 sk_nil)))))))))) 4 693889 2820494960 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 693889 2820494960 55 NB (by decide +kernel) rfl (by decide))))

private theorem near272 : Good 2 495094658723 2164806136224000 49 NB :=
  (chkN_sound [] sk_nil 2 495094658723 2164806136224000 49 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 17705965613 76732162560000 81 NB :=
  (chkN_sound [] sk_nil 2 17705965613 76732162560000 81 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 1775303210387 7683766928352000 91 NB :=
  (chkN_sound [] sk_nil 2 1775303210387 7683766928352000 91 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 2286310825547 9882143385696000 103 NB :=
  (chkN_sound [] sk_nil 2 2286310825547 9882143385696000 103 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 23084993141 99751811328000 105 NB :=
  (chkN_sound [] sk_nil 2 23084993141 99751811328000 105 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 24429750023 105506723520000 111 NB :=
  (chkN_sound [] sk_nil 2 24429750023 105506723520000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near278 : Good 3 224126147 959152032000 21 NB :=
  (good_split (chkN_sound [(2, 495094658723, 2164806136224000, 49), (2, 17705965613, 76732162560000, 81), (2, 1775303210387, 7683766928352000, 91), (2, 2286310825547, 9882143385696000, 103), (2, 23084993141, 99751811328000, 105), (2, 24429750023, 105506723520000, 111)] (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 sk_nil)))))) 3 224126147 959152032000 21 113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 224126147 959152032000 113 NB (by decide +kernel) rfl (by decide)))

private theorem near279 : Good 3 80909539067 347213035584000 21 NB :=
  (chkN_sound [] sk_nil 3 80909539067 347213035584000 21 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 3 365679503 1534643251200 33 NB :=
  (chkN_sound [] sk_nil 3 365679503 1534643251200 33 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 4 11796113 47957601600 19 NB :=
  (chkN_sound [(3, 224126147, 959152032000, 21), (3, 80909539067, 347213035584000, 21), (3, 365679503, 1534643251200, 33)] (sk_cons near278 (sk_cons near279 (sk_cons near280 sk_nil))) 4 11796113 47957601600 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 2 179076791453 782676877900800 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 179076791453 782676877900800 49 1481 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 179076791453 782676877900800 1481 NB (by decide +kernel) rfl (by decide)))

private theorem near283 : Good 2 232418814439 1010957633955200 63 NB :=
  (chkN_sound [] sk_nil 2 232418814439 1010957633955200 63 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 278140548427 1206626853430400 75 NB :=
  (chkN_sound [] sk_nil 2 278140548427 1206626853430400 75 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 20304260035171 88100066068708800 75 NB :=
  (chkN_sound [] sk_nil 2 20304260035171 88100066068708800 75 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 301001415421 1304461463168000 81 NB :=
  (chkN_sound [] sk_nil 2 301001415421 1304461463168000 81 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 316241993417 1369684536326400 85 NB :=
  (chkN_sound [] sk_nil 2 316241993417 1369684536326400 85 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 339102860411 1467519146064000 91 NB :=
  (chkN_sound [] sk_nil 2 339102860411 1467519146064000 91 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 30180154576579 130625509767985600 91 NB :=
  (chkN_sound [] sk_nil 2 30180154576579 130625509767985600 91 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 35849649591091 155018939129227200 99 NB :=
  (chkN_sound [] sk_nil 2 35849649591091 155018939129227200 99 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 392444883397 1695799902118400 105 NB :=
  (chkN_sound [] sk_nil 2 392444883397 1695799902118400 105 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 40421822989891 174683695686484800 105 NB :=
  (chkN_sound [] sk_nil 2 40421822989891 174683695686484800 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near293 : Good 3 3810144499 16305768289600 21 NB :=
  (good_split (chkN_sound [(2, 179076791453, 782676877900800, 49), (2, 232418814439, 1010957633955200, 63), (2, 278140548427, 1206626853430400, 75), (2, 20304260035171, 88100066068708800, 75), (2, 301001415421, 1304461463168000, 81), (2, 316241993417, 1369684536326400, 85), (2, 339102860411, 1467519146064000, 91), (2, 30180154576579, 130625509767985600, 91), (2, 35849649591091, 155018939129227200, 99), (2, 392444883397, 1695799902118400, 105), (2, 40421822989891, 174683695686484800, 105)] (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 sk_nil))))))))))) 3 3810144499 16305768289600 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3810144499 16305768289600 105 NB (by decide +kernel) rfl (by decide)))

private theorem near294 : Good 2 7890809257429 34168737450856800 111 NB :=
  (chkN_sound [] sk_nil 2 7890809257429 34168737450856800 111 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 9483449658011 41002484941028160 133 NB :=
  (chkN_sound [] sk_nil 2 9483449658011 41002484941028160 133 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 9917806130897 42866234256529440 139 NB :=
  (chkN_sound [] sk_nil 2 9917806130897 42866234256529440 139 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 10062591621859 43487484028363200 141 NB :=
  (chkN_sound [] sk_nil 2 10062591621859 43487484028363200 141 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 3 72392745481 310624885916880 21 NB :=
  (chkN_sound [(2, 7890809257429, 34168737450856800, 111), (2, 9483449658011, 41002484941028160, 133), (2, 9917806130897, 42866234256529440, 139), (2, 10062591621859, 43487484028363200, 141)] (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil)))) 3 72392745481 310624885916880 21 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 216777168601 939212253480960 49 NB :=
  (chkN_sound [] sk_nil 2 216777168601 939212253480960 49 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 10188526924247 44162542835552640 49 NB :=
  (chkN_sound [] sk_nil 2 10188526924247 44162542835552640 49 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 12955895034047 56020097535749760 55 NB :=
  (chkN_sound [] sk_nil 2 12955895034047 56020097535749760 55 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 272124530797 1174015316851200 61 NB :=
  (chkN_sound [] sk_nil 2 272124530797 1174015316851200 61 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 16055347317023 69286470616168320 61 NB :=
  (chkN_sound [] sk_nil 2 16055347317023 69286470616168320 61 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 281349091163 1213149160746240 63 NB :=
  (chkN_sound [] sk_nil 2 281349091163 1213149160746240 63 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 23250504402503 100045671917669760 73 NB :=
  (chkN_sound [] sk_nil 2 23250504402503 100045671917669760 73 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 336696453359 1447952224116480 75 NB :=
  (chkN_sound [] sk_nil 2 336696453359 1447952224116480 75 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 24578841095207 105720079282450560 75 NB :=
  (chkN_sound [] sk_nil 2 24578841095207 105720079282450560 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near308 : Good 3 4612280183 19566921947520 25 NB :=
  (good_split (chkN_sound [(2, 216777168601, 939212253480960, 49), (2, 10188526924247, 44162542835552640, 49), (2, 12955895034047, 56020097535749760, 55), (2, 272124530797, 1174015316851200, 61), (2, 16055347317023, 69286470616168320, 61), (2, 281349091163, 1213149160746240, 63), (2, 23250504402503, 100045671917669760, 73), (2, 336696453359, 1447952224116480, 75), (2, 24578841095207, 105720079282450560, 75)] (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 sk_nil))))))))) 3 4612280183 19566921947520 25 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4612280183 19566921947520 77 NB (by decide +kernel) rfl (by decide)))

private theorem near309 : Good 3 106082444209 450854493207440 25 NB :=
  (chkN_sound [] sk_nil 3 106082444209 450854493207440 25 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 273327734323 1174015316851200 49 NB :=
  (chkN_sound [] sk_nil 2 273327734323 1174015316851200 49 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 12846403513181 55203178544440800 49 NB :=
  (chkN_sound [] sk_nil 2 12846403513181 55203178544440800 49 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 343113538831 1467519146064000 61 NB :=
  (chkN_sound [] sk_nil 2 343113538831 1467519146064000 61 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 20243698791029 86608088270210400 61 NB :=
  (chkN_sound [] sk_nil 2 20243698791029 86608088270210400 61 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 354744506249 1516436450932800 63 NB :=
  (chkN_sound [] sk_nil 2 354744506249 1516436450932800 63 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 21639414881189 92527082159335200 63 NB :=
  (chkN_sound [] sk_nil 2 21639414881189 92527082159335200 63 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 29315853377069 125057089897087200 73 NB :=
  (chkN_sound [] sk_nil 2 29315853377069 125057089897087200 73 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 3 5815483709 24458652434400 31 NB :=
  (chkN_sound [(2, 273327734323, 1174015316851200, 49), (2, 12846403513181, 55203178544440800, 49), (2, 343113538831, 1467519146064000, 61), (2, 20243698791029, 86608088270210400, 61), (2, 354744506249, 1516436450932800, 63), (2, 21639414881189, 92527082159335200, 63), (2, 29315853377069, 125057089897087200, 73)] (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 sk_nil))))))) 3 5815483709 24458652434400 31 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 3 168649027561 710116209012080 31 NB :=
  (chkN_sound [] sk_nil 3 168649027561 710116209012080 31 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 3 6216551551 26089229263360 33 NB :=
  (chkN_sound [] sk_nil 3 6216551551 26089229263360 33 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 3 9425094287 39133843895040 49 NB :=
  (chkN_sound [] sk_nil 3 9425094287 39133843895040 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near321 : Good 4 200533921 815288414480 19 NB :=
  (good_split (chkN_sound [(3, 3810144499, 16305768289600, 21), (3, 72392745481, 310624885916880, 21), (3, 4612280183, 19566921947520, 25), (3, 106082444209, 450854493207440, 25), (3, 5815483709, 24458652434400, 31), (3, 168649027561, 710116209012080, 31), (3, 6216551551, 26089229263360, 33), (3, 9425094287, 39133843895040, 49)] (sk_cons near293 (sk_cons near298 (sk_cons near308 (sk_cons near309 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 sk_nil)))))))) 4 200533921 815288414480 19 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 200533921 815288414480 55 NB (by decide +kernel) rfl (by decide)))

private theorem near322 : Good 4 57954303169 235618517155760 19 NB :=
  (chkN_sound [] sk_nil 4 57954303169 235618517155760 19 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 4 985223153873 4005514800835200 19 NB :=
  (chkN_sound [] sk_nil 4 985223153873 4005514800835200 19 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 6814683869 29379773859840 63 NB :=
  (chkN_sound [] sk_nil 2 6814683869 29379773859840 63 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 563161006289 2422883608796160 73 NB :=
  (chkN_sound [] sk_nil 2 563161006289 2422883608796160 73 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 8155277417 35066181703680 75 NB :=
  (chkN_sound [] sk_nil 2 8155277417 35066181703680 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near327 : Good 3 111716129 473867320320 25 NB :=
  (good_split (chkN_sound [(2, 6814683869, 29379773859840, 63), (2, 563161006289, 2422883608796160, 73), (2, 8155277417, 35066181703680, 75)] (sk_cons near324 (sk_cons near325 (sk_cons near326 sk_nil))) 3 111716129 473867320320 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 111716129 473867320320 75 NB (by decide +kernel) rfl (by decide)))

private theorem near328 : Good 2 95070425779 414910327883520 39 NB :=
  (chkN_sound [] sk_nil 2 95070425779 414910327883520 39 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 3 2569470967 10918692839040 25 NB :=
  (chkN_sound [(2, 95070425779, 414910327883520, 39)] (sk_cons near328 sk_nil) 3 2569470967 10918692839040 25 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 31972422679127 136689397882905600 63 NB :=
  (chkN_sound [] sk_nil 2 31972422679127 136689397882905600 63 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 710072573147 3028604510995200 73 NB :=
  (chkN_sound [] sk_nil 2 710072573147 3028604510995200 73 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 3 140859467 592334150400 31 NB :=
  (chkN_sound [(2, 31972422679127, 136689397882905600, 63), (2, 710072573147, 3028604510995200, 73)] (sk_cons near330 (sk_cons near331 sk_nil)) 3 140859467 592334150400 31 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 11474553041287 49236255927680640 55 NB :=
  (chkN_sound [] sk_nil 2 11474553041287 49236255927680640 55 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 241010548037 1031846089996800 61 NB :=
  (chkN_sound [] sk_nil 2 241010548037 1031846089996800 61 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 14219622334183 60896116744644480 61 NB :=
  (chkN_sound [] sk_nil 2 14219622334183 60896116744644480 61 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 249180397123 1066240959663360 63 NB :=
  (chkN_sound [] sk_nil 2 249180397123 1066240959663360 63 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 15200004224503 65057895974298240 63 NB :=
  (chkN_sound [] sk_nil 2 15200004224503 65057895974298240 63 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 20592104621263 87930484302560640 73 NB :=
  (chkN_sound [] sk_nil 2 20592104621263 87930484302560640 73 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 21768562889647 92917740404211840 75 NB :=
  (chkN_sound [] sk_nil 2 21768562889647 92917740404211840 75 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 3 4084924543 17197434833280 31 NB :=
  (chkN_sound [(2, 11474553041287, 49236255927680640, 55), (2, 241010548037, 1031846089996800, 61), (2, 14219622334183, 60896116744644480, 61), (2, 249180397123, 1066240959663360, 63), (2, 15200004224503, 65057895974298240, 63), (2, 20592104621263, 87930484302560640, 73), (2, 21768562889647, 92917740404211840, 75)] (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 sk_nil))))))) 3 4084924543 17197434833280 31 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 3 118462811747 498745354636800 31 NB :=
  (chkN_sound [] sk_nil 3 118462811747 498745354636800 31 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 3 150573913 631823093760 33 NB :=
  (chkN_sound [] sk_nil 3 150573913 631823093760 33 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 3 4485747442183 18842248046582400 33 NB :=
  (chkN_sound [] sk_nil 3 4485747442183 18842248046582400 33 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 3 179717251 750289923840 39 NB :=
  (chkN_sound [] sk_nil 3 179717251 750289923840 39 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 3 246032916619 1027897195660800 39 NB :=
  (chkN_sound [] sk_nil 3 246032916619 1027897195660800 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near346 : Good 4 4857223 19744471680 19 NB :=
  (good_split (chkN_sound [(3, 111716129, 473867320320, 25), (3, 2569470967, 10918692839040, 25), (3, 140859467, 592334150400, 31), (3, 4084924543, 17197434833280, 31), (3, 118462811747, 498745354636800, 31), (3, 150573913, 631823093760, 33), (3, 4485747442183, 18842248046582400, 33), (3, 179717251, 750289923840, 39), (3, 246032916619, 1027897195660800, 39)] (sk_cons near327 (sk_cons near329 (sk_cons near332 (sk_cons near340 (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near344 (sk_cons near345 sk_nil))))))))) 4 4857223 19744471680 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4857223 19744471680 39 NB (by decide +kernel) rfl (by decide)))

private theorem near347 : Good 3 32285961281 136975439324160 25 NB :=
  (chkN_sound [] sk_nil 3 32285961281 136975439324160 25 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 3 1348991686567 5667358802037120 33 NB :=
  (chkN_sound [] sk_nil 3 1348991686567 5667358802037120 33 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 3 51938285539 216877778929920 39 NB :=
  (chkN_sound [] sk_nil 3 51938285539 216877778929920 39 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 4 1403737447 5707309971840 19 NB :=
  (chkN_sound [(3, 32285961281, 136975439324160, 25), (3, 1348991686567, 5667358802037120, 33), (3, 51938285539, 216877778929920, 39)] (sk_cons near347 (sk_cons near348 (sk_cons near349 sk_nil))) 4 1403737447 5707309971840 19 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 4 405680122183 1649413739518080 19 NB :=
  (chkN_sound [] sk_nil 4 405680122183 1649413739518080 19 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 1634026961 7131214886400 45 NB :=
  (chkN_sound [] sk_nil 2 1634026961 7131214886400 45 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 8625420317087 37400628910118400 63 NB :=
  (chkN_sound [] sk_nil 2 8625420317087 37400628910118400 63 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 191561160707 828679584412800 73 NB :=
  (chkN_sound [] sk_nil 2 191561160707 828679584412800 73 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 2774045771 11993406854400 75 NB :=
  (chkN_sound [] sk_nil 2 2774045771 11993406854400 75 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 14782889913659 63924858533952000 75 NB :=
  (chkN_sound [] sk_nil 2 14782889913659 63924858533952000 75 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 3002049533 12965845248000 81 NB :=
  (chkN_sound [] sk_nil 2 3002049533 12965845248000 81 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 18735791135453 80932806038016000 81 NB :=
  (chkN_sound [] sk_nil 2 18735791135453 80932806038016000 81 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 301002966467 1298367328521600 91 NB :=
  (chkN_sound [] sk_nil 2 301002966467 1298367328521600 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near360 : Good 3 38000627 162073065600 21 NB :=
  (good_split (chkN_sound [(2, 1634026961, 7131214886400, 45), (2, 8625420317087, 37400628910118400, 63), (2, 191561160707, 828679584412800, 73), (2, 2774045771, 11993406854400, 75), (2, 14782889913659, 63924858533952000, 75), (2, 3002049533, 12965845248000, 81), (2, 18735791135453, 80932806038016000, 81), (2, 301002966467, 1298367328521600, 91)] (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 (sk_cons near359 sk_nil)))))))) 3 38000627 162073065600 21 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38000627 162073065600 97 NB (by decide +kernel) rfl (by decide)))

private theorem near361 : Good 3 13718226347 58670449747200 21 NB :=
  (chkN_sound [] sk_nil 3 13718226347 58670449747200 21 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 3 62001023 259316904960 33 NB :=
  (chkN_sound [] sk_nil 3 62001023 259316904960 33 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 4 2000033 8103653280 19 NB :=
  (chkN_sound [(3, 38000627, 162073065600, 21), (3, 13718226347, 58670449747200, 21), (3, 62001023, 259316904960, 33)] (sk_cons near360 (sk_cons near361 (sk_cons near362 sk_nil))) 4 2000033 8103653280 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near364 : Good 2 30362500973 132683816371200 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 30362500973 132683816371200 49 1371 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 30362500973 132683816371200 1371 2073 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30362500973 132683816371200 2073 NB (by decide +kernel) rfl (by decide))))

private theorem near365 : Good 2 38114628881 165854770464000 61 NB :=
  (chkN_sound [] sk_nil 2 38114628881 165854770464000 61 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 2248763103979 9788195703550400 61 NB :=
  (chkN_sound [] sk_nil 2 2248763103979 9788195703550400 61 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 39406650199 171383262812800 63 NB :=
  (chkN_sound [] sk_nil 2 39406650199 171383262812800 63 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 2403805662139 10457143277755200 63 NB :=
  (chkN_sound [] sk_nil 2 2403805662139 10457143277755200 63 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 2 3256539732019 14133590689707200 73 NB :=
  (chkN_sound [] sk_nil 2 3256539732019 14133590689707200 73 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 2 47158778107 204554216905600 75 NB :=
  (chkN_sound [] sk_nil 2 47158778107 204554216905600 75 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 3442590801811 14935222080283200 75 NB :=
  (chkN_sound [] sk_nil 2 3442590801811 14935222080283200 75 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 51034842061 221139693952000 81 NB :=
  (chkN_sound [] sk_nil 2 51034842061 221139693952000 81 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 53618884697 232196678649600 85 NB :=
  (chkN_sound [] sk_nil 2 53618884697 232196678649600 85 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 8248910104771 35611783464795200 115 NB :=
  (chkN_sound [] sk_nil 2 8248910104771 35611783464795200 115 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 82043353693 353823510323200 129 NB :=
  (chkN_sound [] sk_nil 2 82043353693 353823510323200 129 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 84627396329 364880495020800 133 NB :=
  (chkN_sound [] sk_nil 2 84627396329 364880495020800 133 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 11086188919099 47802109093899200 133 NB :=
  (chkN_sound [] sk_nil 2 11086188919099 47802109093899200 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near378 : Good 3 646010659 2764246174400 21 NB :=
  (good_split (chkN_sound [(2, 30362500973, 132683816371200, 49), (2, 38114628881, 165854770464000, 61), (2, 2248763103979, 9788195703550400, 61), (2, 39406650199, 171383262812800, 63), (2, 2403805662139, 10457143277755200, 63), (2, 3256539732019, 14133590689707200, 73), (2, 47158778107, 204554216905600, 75), (2, 3442590801811, 14935222080283200, 75), (2, 51034842061, 221139693952000, 81), (2, 53618884697, 232196678649600, 85)] (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 sk_nil)))))))))) 3 646010659 2764246174400 21 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 8248910104771, 35611783464795200, 115), (2, 82043353693, 353823510323200, 129), (2, 84627396329, 364880495020800, 133), (2, 11086188919099, 47802109093899200, 133)] (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 sk_nil)))) 3 646010659 2764246174400 85 NB (by decide +kernel) rfl (by decide)))

private theorem near379 : Good 2 724177948739 3159533377339200 61 NB :=
  (chkN_sound [] sk_nil 2 724177948739 3159533377339200 61 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 748726353781 3264851156583840 63 NB :=
  (chkN_sound [] sk_nil 2 748726353781 3264851156583840 63 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 1607920530251 6950973430146240 133 NB :=
  (chkN_sound [] sk_nil 2 1607920530251 6950973430146240 133 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 1681565745377 7266926767880160 139 NB :=
  (chkN_sound [] sk_nil 2 1681565745377 7266926767880160 139 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 1706114150419 7372244547124800 141 NB :=
  (chkN_sound [] sk_nil 2 1706114150419 7372244547124800 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near384 : Good 3 12274202521 52658889622320 21 NB :=
  (good_split (chkN_sound [(2, 724177948739, 3159533377339200, 61), (2, 748726353781, 3264851156583840, 63), (2, 1607920530251, 6950973430146240, 133), (2, 1681565745377, 7266926767880160, 139), (2, 1706114150419, 7372244547124800, 141)] (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 (sk_cons near383 sk_nil))))) 3 12274202521 52658889622320 21 147 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12274202521 52658889622320 147 NB (by decide +kernel) rfl (by decide)))

private theorem near385 : Good 3 233209847899 1000657115132800 21 NB :=
  (chkN_sound [] sk_nil 3 233209847899 1000657115132800 21 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 1445941857647 6279261609767040 45 NB :=
  (chkN_sound [] sk_nil 2 1445941857647 6279261609767040 45 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 36754606441 159220579645440 49 NB :=
  (chkN_sound [] sk_nil 2 36754606441 159220579645440 49 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 1727466502727 7486684338744960 49 NB :=
  (chkN_sound [] sk_nil 2 1727466502727 7486684338744960 49 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 2196674244527 9496844156768640 55 NB :=
  (chkN_sound [] sk_nil 2 2196674244527 9496844156768640 55 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 46138761277 199025724556800 61 NB :=
  (chkN_sound [] sk_nil 2 46138761277 199025724556800 61 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 2722186915343 11745834844260480 61 NB :=
  (chkN_sound [] sk_nil 2 2722186915343 11745834844260480 61 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 47702787083 205659915375360 63 NB :=
  (chkN_sound [] sk_nil 2 47702787083 205659915375360 63 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 3942127044023 16960308827648640 73 NB :=
  (chkN_sound [] sk_nil 2 3942127044023 16960308827648640 73 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 57086941919 245465060286720 75 NB :=
  (chkN_sound [] sk_nil 2 57086941919 245465060286720 75 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 4167346760087 17922266496339840 75 NB :=
  (chkN_sound [] sk_nil 2 4167346760087 17922266496339840 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near396 : Good 3 782012903 3317095409280 25 NB :=
  (good_split (chkN_sound [(2, 1445941857647, 6279261609767040, 45), (2, 36754606441, 159220579645440, 49), (2, 1727466502727, 7486684338744960, 49), (2, 2196674244527, 9496844156768640, 55), (2, 46138761277, 199025724556800, 61), (2, 2722186915343, 11745834844260480, 61), (2, 47702787083, 205659915375360, 63), (2, 3942127044023, 16960308827648640, 73), (2, 57086941919, 245465060286720, 75), (2, 4167346760087, 17922266496339840, 75)] (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 sk_nil)))))))))) 3 782012903 3317095409280 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 782012903 3317095409280 75 NB (by decide +kernel) rfl (by decide)))

private theorem near397 : Good 2 665492980453 2904393455442080 39 NB :=
  (chkN_sound [] sk_nil 2 665492980453 2904393455442080 39 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 3 17986296769 76431406722160 25 NB :=
  (chkN_sound [(2, 665492980453, 2904393455442080, 39)] (sk_cons near397 sk_nil) 3 17986296769 76431406722160 25 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 413684825687 1758060566918400 25 NB :=
  (chkN_sound [] sk_nil 3 413684825687 1758060566918400 25 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 5313301668031 22613745103531520 73 NB :=
  (chkN_sound [] sk_nil 2 5313301668031 22613745103531520 73 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 1054017391 4422793879040 33 NB :=
  (chkN_sound [(2, 5313301668031, 22613745103531520, 73)] (sk_cons near400 sk_nil) 3 1054017391 4422793879040 33 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 3 46546768009 194464718369040 39 NB :=
  (chkN_sound [] sk_nil 3 46546768009 194464718369040 39 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 3 1722230416333 7195332791963200 39 NB :=
  (chkN_sound [] sk_nil 3 1722230416333 7195332791963200 39 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 3 1462024123 6081341583680 45 NB :=
  (chkN_sound [] sk_nil 3 1462024123 6081341583680 45 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 3 2703282603427 11250481929808000 45 NB :=
  (chkN_sound [] sk_nil 3 2703282603427 11250481929808000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near406 : Good 4 34000561 138212308720 19 NB :=
  (good_split (chkN_sound [(3, 646010659, 2764246174400, 21), (3, 12274202521, 52658889622320, 21), (3, 233209847899, 1000657115132800, 21), (3, 782012903, 3317095409280, 25), (3, 17986296769, 76431406722160, 25), (3, 413684825687, 1758060566918400, 25), (3, 1054017391, 4422793879040, 33), (3, 46546768009, 194464718369040, 39), (3, 1722230416333, 7195332791963200, 39), (3, 1462024123, 6081341583680, 45), (3, 2703282603427, 11250481929808000, 45)] (sk_cons near378 (sk_cons near384 (sk_cons near385 (sk_cons near396 (sk_cons near398 (sk_cons near399 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 sk_nil))))))))))) 4 34000561 138212308720 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 34000561 138212308720 45 NB (by decide +kernel) rfl (by decide)))

private theorem near407 : Good 3 10982181203 47001189024000 21 NB :=
  (chkN_sound [] sk_nil 3 10982181203 47001189024000 21 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 4 578009537 2350059451200 19 NB :=
  (chkN_sound [(3, 10982181203, 47001189024000, 21)] (sk_cons near407 sk_nil) 4 578009537 2350059451200 19 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 23710529217277 102275739835801600 129 NB :=
  (chkN_sound [] sk_nil 2 23710529217277 102275739835801600 129 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 3 186697080451 799029217467200 21 NB :=
  (chkN_sound [(2, 23710529217277, 102275739835801600, 129)] (sk_cons near409 sk_nil) 3 186697080451 799029217467200 21 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 3 226001728967 958835060960640 25 NB :=
  (chkN_sound [] sk_nil 3 226001728967 958835060960640 25 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 4 9826162129 39951460873360 19 NB :=
  (chkN_sound [(3, 186697080451, 799029217467200, 21), (3, 226001728967, 958835060960640, 25)] (sk_cons near410 (sk_cons near411 sk_nil)) 4 9826162129 39951460873360 19 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 4 2839760855281 11545980296054320 19 NB :=
  (chkN_sound [] sk_nil 4 2839760855281 11545980296054320 19 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 11438188727 49918556160000 45 NB :=
  (chkN_sound [] sk_nil 2 11438188727 49918556160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 19418320397 83953935360000 75 NB :=
  (chkN_sound [] sk_nil 2 19418320397 83953935360000 75 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 21014346731 90761011200000 81 NB :=
  (chkN_sound [] sk_nil 2 21014346731 90761011200000 81 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 2107020765269 9088580759040000 91 NB :=
  (chkN_sound [] sk_nil 2 2107020765269 9088580759040000 91 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 27398452067 117989314560000 105 NB :=
  (chkN_sound [] sk_nil 2 27398452067 117989314560000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near419 : Good 3 266004389 1134512640000 21 NB :=
  (good_split (chkN_sound [(2, 11438188727, 49918556160000, 45), (2, 19418320397, 83953935360000, 75), (2, 21014346731, 90761011200000, 81), (2, 2107020765269, 9088580759040000, 91), (2, 27398452067, 117989314560000, 105)] (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 (sk_cons near418 sk_nil))))) 3 266004389 1134512640000 21 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266004389 1134512640000 107 NB (by decide +kernel) rfl (by decide)))

private theorem near420 : Good 3 96027584429 410693575680000 21 NB :=
  (chkN_sound [] sk_nil 3 96027584429 410693575680000 21 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 3 11774194271 49408025472000 31 NB :=
  (chkN_sound [] sk_nil 3 11774194271 49408025472000 31 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 4 14000231 56725632000 19 NB :=
  (chkN_sound [(3, 266004389, 1134512640000, 21), (3, 96027584429, 410693575680000, 21), (3, 11774194271, 49408025472000, 31)] (sk_cons near419 (sk_cons near420 (sk_cons near421 sk_nil))) 4 14000231 56725632000 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near423 : Good 2 212537506811 928787681280000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 212537506811 928787681280000 49 1365 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 212537506811 928787681280000 1365 NB (by decide +kernel) rfl (by decide)))

private theorem near424 : Good 2 16826639634973 73200079130880000 63 NB :=
  (chkN_sound [] sk_nil 2 16826639634973 73200079130880000 63 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 321067297523 1393181521920000 73 NB :=
  (chkN_sound [] sk_nil 2 321067297523 1393181521920000 73 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 22795778124133 98935237799680000 73 NB :=
  (chkN_sound [] sk_nil 2 22795778124133 98935237799680000 73 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 330111446749 1431881008640000 75 NB :=
  (chkN_sound [] sk_nil 2 330111446749 1431881008640000 75 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 24098135612677 104546663374080000 75 NB :=
  (chkN_sound [] sk_nil 2 24098135612677 104546663374080000 75 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 357243894427 1547979468800000 81 NB :=
  (chkN_sound [] sk_nil 2 357243894427 1547979468800000 81 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 375332192879 1625378442240000 85 NB :=
  (chkN_sound [] sk_nil 2 375332192879 1625378442240000 85 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 402464640557 1741476902400000 91 NB :=
  (chkN_sound [] sk_nil 2 402464640557 1741476902400000 91 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 42548200033717 183958010123520000 99 NB :=
  (chkN_sound [] sk_nil 2 42548200033717 183958010123520000 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near433 : Good 3 4522074613 19349743360000 21 NB :=
  (good_split (chkN_sound [(2, 212537506811, 928787681280000, 49), (2, 16826639634973, 73200079130880000, 63), (2, 321067297523, 1393181521920000, 73), (2, 22795778124133, 98935237799680000, 73), (2, 330111446749, 1431881008640000, 75), (2, 24098135612677, 104546663374080000, 75), (2, 357243894427, 1547979468800000, 81), (2, 375332192879, 1625378442240000, 85), (2, 402464640557, 1741476902400000, 91), (2, 42548200033717, 183958010123520000, 99)] (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 sk_nil)))))))))) 3 4522074613 19349743360000 21 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4522074613 19349743360000 99 NB (by decide +kernel) rfl (by decide)))

private theorem near434 : Good 2 11255443711757 48656864653056000 133 NB :=
  (chkN_sound [] sk_nil 2 11255443711757 48656864653056000 133 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 11770960217639 50868540319104000 139 NB :=
  (chkN_sound [] sk_nil 2 11770960217639 50868540319104000 139 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 11942799052933 51605765541120000 141 NB :=
  (chkN_sound [] sk_nil 2 11942799052933 51605765541120000 141 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near437 : Good 3 85919417647 368612611008000 21 NB :=
  (good_split (chkN_sound [(2, 11255443711757, 48656864653056000, 133), (2, 11770960217639, 50868540319104000, 139), (2, 11942799052933, 51605765541120000, 141)] (sk_cons near434 (sk_cons near435 (sk_cons near436 sk_nil))) 3 85919417647 368612611008000 21 149 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 85919417647 368612611008000 149 NB (by decide +kernel) rfl (by decide)))

private theorem near438 : Good 2 257282245087 1114545217536000 49 NB :=
  (chkN_sound [] sk_nil 2 257282245087 1114545217536000 49 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 12092265519089 52406844916224000 49 NB :=
  (chkN_sound [] sk_nil 2 12092265519089 52406844916224000 49 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 322971328939 1393181521920000 61 NB :=
  (chkN_sound [] sk_nil 2 322971328939 1393181521920000 61 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 19055308407401 82220929485312000 61 NB :=
  (chkN_sound [] sk_nil 2 19055308407401 82220929485312000 61 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 333919509581 1439620905984000 63 NB :=
  (chkN_sound [] sk_nil 2 333919509581 1439620905984000 63 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 20369090084441 87840094957056000 63 NB :=
  (chkN_sound [] sk_nil 2 20369090084441 87840094957056000 63 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 27594889308161 118722285359616000 73 NB :=
  (chkN_sound [] sk_nil 2 27594889308161 118722285359616000 73 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 399608593433 1718257210368000 75 NB :=
  (chkN_sound [] sk_nil 2 399608593433 1718257210368000 75 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 29171427320609 125455996048896000 75 NB :=
  (chkN_sound [] sk_nil 2 29171427320609 125455996048896000 75 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 432453135359 1857575362560000 81 NB :=
  (chkN_sound [] sk_nil 2 432453135359 1857575362560000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near448 : Good 3 5474090321 23219692032000 25 NB :=
  (good_split (chkN_sound [(2, 257282245087, 1114545217536000, 49), (2, 12092265519089, 52406844916224000, 49), (2, 322971328939, 1393181521920000, 61), (2, 19055308407401, 82220929485312000, 61), (2, 333919509581, 1439620905984000, 63), (2, 20369090084441, 87840094957056000, 63), (2, 27594889308161, 118722285359616000, 73), (2, 399608593433, 1718257210368000, 75), (2, 29171427320609, 125455996048896000, 75), (2, 432453135359, 1857575362560000, 81)] (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 sk_nil)))))))))) 3 5474090321 23219692032000 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5474090321 23219692032000 81 NB (by decide +kernel) rfl (by decide)))

private theorem near449 : Good 3 125904077383 535020403904000 25 NB :=
  (chkN_sound [] sk_nil 3 125904077383 535020403904000 25 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 324399352501 1393181521920000 49 NB :=
  (chkN_sound [] sk_nil 2 324399352501 1393181521920000 49 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 19388037897347 83097472859520000 55 NB :=
  (chkN_sound [] sk_nil 2 19388037897347 83097472859520000 55 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 407224719097 1741476902400000 61 NB :=
  (chkN_sound [] sk_nil 2 407224719097 1741476902400000 61 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 24026258426723 102776161856640000 61 NB :=
  (chkN_sound [] sk_nil 2 24026258426723 102776161856640000 61 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 421028946863 1799526132480000 63 NB :=
  (chkN_sound [] sk_nil 2 421028946863 1799526132480000 63 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 25682765758643 109800118696320000 63 NB :=
  (chkN_sound [] sk_nil 2 25682765758643 109800118696320000 63 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 34793556084203 148402856699520000 73 NB :=
  (chkN_sound [] sk_nil 2 34793556084203 148402856699520000 73 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 3 6902113883 29024615040000 31 NB :=
  (chkN_sound [(2, 324399352501, 1393181521920000, 49), (2, 19388037897347, 83097472859520000, 55), (2, 407224719097, 1741476902400000, 61), (2, 24026258426723, 102776161856640000, 61), (2, 421028946863, 1799526132480000, 63), (2, 25682765758643, 109800118696320000, 63), (2, 34793556084203, 148402856699520000, 73)] (sk_cons near450 (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 sk_nil))))))) 3 6902113883 29024615040000 31 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 3 200161302607 842681323328000 31 NB :=
  (chkN_sound [] sk_nil 3 200161302607 842681323328000 31 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 3 7378121737 30959589376000 33 NB :=
  (chkN_sound [] sk_nil 3 7378121737 30959589376000 33 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 4 238003927 967487168000 19 NB :=
  (chkN_sound [(3, 4522074613, 19349743360000, 21), (3, 85919417647, 368612611008000, 21), (3, 5474090321, 23219692032000, 25), (3, 125904077383, 535020403904000, 25), (3, 6902113883, 29024615040000, 31), (3, 200161302607, 842681323328000, 31), (3, 7378121737, 30959589376000, 33)] (sk_cons near433 (sk_cons near437 (sk_cons near448 (sk_cons near449 (sk_cons near457 (sk_cons near458 (sk_cons near459 sk_nil))))))) 4 238003927 967487168000 19 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 3 76875268421 329008665600000 21 NB :=
  (chkN_sound [] sk_nil 3 76875268421 329008665600000 21 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 4 4046066759 16450433280000 19 NB :=
  (chkN_sound [(3, 76875268421, 329008665600000, 21)] (sk_cons near461 sk_nil) 4 4046066759 16450433280000 19 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 4 68783134903 279660517184000 19 NB :=
  (chkN_sound [] sk_nil 4 68783134903 279660517184000 19 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 4 1666027489 6772411182960 19 NB :=
  (chkN_sound [] sk_nil 4 1666027489 6772411182960 19 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 4 481481944321 1957623911358480 19 NB :=
  (chkN_sound [] sk_nil 4 481481944321 1957623911358480 19 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 560471247623 2446009667481600 45 NB :=
  (chkN_sound [] sk_nil 2 560471247623 2446009667481600 45 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 3 13034215061 55591128806400 21 NB :=
  (chkN_sound [(2, 560471247623, 2446009667481600, 45)] (sk_cons near466 sk_nil) 3 13034215061 55591128806400 21 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 4 686011319 2779556440320 19 NB :=
  (chkN_sound [(3, 13034215061, 55591128806400, 21)] (sk_cons near467 sk_nil) 4 686011319 2779556440320 19 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 3 221581656037 948137585753600 21 NB :=
  (chkN_sound [] sk_nil 3 221581656037 948137585753600 21 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 3 268230425729 1137765102904320 25 NB :=
  (chkN_sound [] sk_nil 3 268230425729 1137765102904320 25 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 3 338203580267 1422206378630400 31 NB :=
  (chkN_sound [] sk_nil 3 338203580267 1422206378630400 31 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 4 11662192423 47406879287680 19 NB :=
  (chkN_sound [(3, 221581656037, 948137585753600, 21), (3, 268230425729, 1137765102904320, 25), (3, 338203580267, 1422206378630400, 31)] (sk_cons near469 (sk_cons near470 (sk_cons near471 sk_nil))) 4 11662192423 47406879287680 19 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 4 198257271191 806071367692800 19 NB :=
  (chkN_sound [] sk_nil 4 198257271191 806071367692800 19 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 4 3370373610247 13703367670579840 19 NB :=
  (chkN_sound [] sk_nil 4 3370373610247 13703367670579840 19 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 3 91239505427 389137902825600 21 NB :=
  (chkN_sound [] sk_nil 3 91239505427 389137902825600 21 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 4 4802079233 19456895141280 19 NB :=
  (chkN_sound [(3, 91239505427, 389137902825600, 21)] (sk_cons near475 sk_nil) 4 4802079233 19456895141280 19 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 4 81635346961 331848156020720 19 NB :=
  (chkN_sound [] sk_nil 4 81635346961 331848156020720 19 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 4 1387800898337 5642499590971200 19 NB :=
  (chkN_sound [] sk_nil 4 1387800898337 5642499590971200 19 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 4 571447428727 2322937093152000 19 NB :=
  (chkN_sound [] sk_nil 4 571447428727 2322937093152000 19 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 4 235301882417 953387862395040 19 NB :=
  (chkN_sound [] sk_nil 4 235301882417 953387862395040 19 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 4 1647113176919 6673715036824320 19 NB :=
  (chkN_sound [] sk_nil 4 1647113176919 6673715036824320 19 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 882408317 3841018022400 31 NB :=
  (chkN_sound [] sk_nil 2 882408317 3841018022400 31 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 742105394597 3230428453670400 31 NB :=
  (chkN_sound [] sk_nil 2 742105394597 3230428453670400 31 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 32526347 141116620800 33 NB :=
  (chkN_sound [] sk_nil 2 32526347 141116620800 33 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 31257819467 135754189209600 33 NB :=
  (chkN_sound [] sk_nil 2 31257819467 135754189209600 33 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 968992403477 4208384275392000 33 NB :=
  (chkN_sound [] sk_nil 2 968992403477 4208384275392000 33 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 1966439065157 8494431201062400 39 NB :=
  (chkN_sound [] sk_nil 2 1966439065157 8494431201062400 39 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 45117191 194035353600 45 NB :=
  (chkN_sound [] sk_nil 2 45117191 194035353600 45 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 1940039213 8347930099200 45 NB :=
  (chkN_sound [] sk_nil 2 1940039213 8347930099200 45 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 83421686159 358965404160000 45 NB :=
  (chkN_sound [] sk_nil 2 83421686159 358965404160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 3587132504837 15435516788774400 45 NB :=
  (chkN_sound [] sk_nil 2 3587132504837 15435516788774400 45 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 215491245823 921315138048000 61 NB :=
  (chkN_sound [] sk_nil 2 215491245823 921315138048000 61 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 12713983503557 54357597554726400 61 NB :=
  (chkN_sound [] sk_nil 2 12713983503557 54357597554726400 61 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 64003457 273413452800 63 NB :=
  (chkN_sound [] sk_nil 2 64003457 273413452800 63 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 3904210877 16682630515200 63 NB :=
  (chkN_sound [] sk_nil 2 3904210877 16682630515200 63 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 238156863497 1017644871321600 63 NB :=
  (chkN_sound [] sk_nil 2 238156863497 1017644871321600 63 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 14527568673317 62076341560512000 63 NB :=
  (chkN_sound [] sk_nil 2 14527568673317 62076341560512000 63 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 70298879 299872819200 69 NB :=
  (chkN_sound [] sk_nil 2 70298879 299872819200 69 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 315571667831 1346428958208000 69 NB :=
  (chkN_sound [] sk_nil 2 315571667831 1346428958208000 69 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 5289203717 22547790067200 73 NB :=
  (chkN_sound [] sk_nil 2 5289203717 22547790067200 73 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 26662875937397 113663727241152000 73 NB :=
  (chkN_sound [] sk_nil 2 26662875937397 113663727241152000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near502 : Good 3 1049237 4409894400 25 NB :=
  (good_split (chkN_sound [(2, 882408317, 3841018022400, 31), (2, 742105394597, 3230428453670400, 31), (2, 32526347, 141116620800, 33), (2, 31257819467, 135754189209600, 33), (2, 968992403477, 4208384275392000, 33), (2, 1966439065157, 8494431201062400, 39), (2, 45117191, 194035353600, 45), (2, 1940039213, 8347930099200, 45), (2, 83421686159, 358965404160000, 45), (2, 3587132504837, 15435516788774400, 45)] (sk_cons near482 (sk_cons near483 (sk_cons near484 (sk_cons near485 (sk_cons near486 (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 sk_nil)))))))))) 3 1049237 4409894400 25 45 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 215491245823, 921315138048000, 61), (2, 12713983503557, 54357597554726400, 61), (2, 64003457, 273413452800, 63), (2, 3904210877, 16682630515200, 63), (2, 238156863497, 1017644871321600, 63), (2, 14527568673317, 62076341560512000, 63), (2, 70298879, 299872819200, 69), (2, 315571667831, 1346428958208000, 69), (2, 5289203717, 22547790067200, 73), (2, 26662875937397, 113663727241152000, 73)] (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 sk_nil)))))))))) 3 1049237 4409894400 45 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1049237 4409894400 73 NB (by decide +kernel) rfl (by decide))))

private theorem near503 : Good 2 20295391291 88503456932800 31 NB :=
  (chkN_sound [] sk_nil 2 20295391291 88503456932800 31 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 588566347439 2566701862368000 31 NB :=
  (chkN_sound [] sk_nil 2 588566347439 2566701862368000 31 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 23191285411 100900037582400 33 NB :=
  (chkN_sound [] sk_nil 2 23191285411 100900037582400 33 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 718929847741 3128002776371200 33 NB :=
  (chkN_sound [] sk_nil 2 718929847741 3128002776371200 33 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 45228098498611 195725852257812800 39 NB :=
  (chkN_sound [] sk_nil 2 45228098498611 195725852257812800 39 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 1037695393 4470897939200 45 NB :=
  (chkN_sound [] sk_nil 2 1037695393 4470897939200 45 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 44620901899 192350222702400 45 NB :=
  (chkN_sound [] sk_nil 2 44620901899 192350222702400 45 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 2 1918698781657 8271161187520000 45 NB :=
  (chkN_sound [] sk_nil 2 1918698781657 8271161187520000 45 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 2 82504047611251 355660032674676800 45 NB :=
  (chkN_sound [] sk_nil 2 82504047611251 355660032674676800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near512 : Good 3 24132451 101611316800 25 NB :=
  (good_split (chkN_sound [(2, 20295391291, 88503456932800, 31), (2, 588566347439, 2566701862368000, 31), (2, 23191285411, 100900037582400, 33), (2, 718929847741, 3128002776371200, 33), (2, 45228098498611, 195725852257812800, 39), (2, 1037695393, 4470897939200, 45), (2, 44620901899, 192350222702400, 45), (2, 1918698781657, 8271161187520000, 45), (2, 82504047611251, 355660032674676800, 45)] (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 sk_nil))))))))) 3 24132451 101611316800 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24132451 101611316800 45 NB (by decide +kernel) rfl (by decide)))

private theorem near513 : Good 2 466793999693 2035739551872000 31 NB :=
  (chkN_sound [] sk_nil 2 466793999693 2035739551872000 31 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 533399564453 2320883323776000 33 NB :=
  (chkN_sound [] sk_nil 2 533399564453 2320883323776000 33 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 16535386498043 71949720281088000 33 NB :=
  (chkN_sound [] sk_nil 2 16535386498043 71949720281088000 33 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 23866994039 102838737408000 45 NB :=
  (chkN_sound [] sk_nil 2 23866994039 102838737408000 45 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 1026280743677 4424402952576000 45 NB :=
  (chkN_sound [] sk_nil 2 1026280743677 4424402952576000 45 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 26087179531 112187713536000 49 NB :=
  (chkN_sound [] sk_nil 2 26087179531 112187713536000 49 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 1226097437957 5275159780224000 49 NB :=
  (chkN_sound [] sk_nil 2 1226097437957 5275159780224000 49 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 57626579583979 247934846914560000 49 NB :=
  (chkN_sound [] sk_nil 2 57626579583979 247934846914560000 49 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 32747736007 140234641920000 61 NB :=
  (chkN_sound [] sk_nil 2 32747736007 140234641920000 61 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 1932116424413 8276181117312000 61 NB :=
  (chkN_sound [] sk_nil 2 1932116424413 8276181117312000 61 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 113994869040367 488297023165440000 61 NB :=
  (chkN_sound [] sk_nil 2 113994869040367 488297023165440000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near524 : Good 3 555046373 2337244032000 25 NB :=
  (good_split (chkN_sound [(2, 466793999693, 2035739551872000, 31), (2, 533399564453, 2320883323776000, 33), (2, 16535386498043, 71949720281088000, 33), (2, 23866994039, 102838737408000, 45), (2, 1026280743677, 4424402952576000, 45), (2, 26087179531, 112187713536000, 49), (2, 1226097437957, 5275159780224000, 49), (2, 57626579583979, 247934846914560000, 49), (2, 32747736007, 140234641920000, 61), (2, 1932116424413, 8276181117312000, 61), (2, 113994869040367, 488297023165440000, 61)] (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 (sk_cons near523 sk_nil))))))))))) 3 555046373 2337244032000 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 555046373 2337244032000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near525 : Good 2 12268189982419 53380498906228800 33 NB :=
  (chkN_sound [] sk_nil 2 12268189982419 53380498906228800 33 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 17476745146651 75635812649611200 39 NB :=
  (chkN_sound [] sk_nil 2 17476745146651 75635812649611200 39 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 548940862897 2365299045190400 45 NB :=
  (chkN_sound [] sk_nil 2 548940862897 2365299045190400 45 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 23604457104571 101761615739668800 45 NB :=
  (chkN_sound [] sk_nil 2 23604457104571 101761615739668800 45 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 600005129213 2580326231116800 49 NB :=
  (chkN_sound [] sk_nil 2 600005129213 2580326231116800 49 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 28200241073011 121329089658971200 49 NB :=
  (chkN_sound [] sk_nil 2 28200241073011 121329089658971200 49 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 35859881020411 153905708326820800 55 NB :=
  (chkN_sound [] sk_nil 2 35859881020411 153905708326820800 55 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 753197928161 3225407788896000 61 NB :=
  (chkN_sound [] sk_nil 2 753197928161 3225407788896000 61 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 44438677761499 190352816341345600 61 NB :=
  (chkN_sound [] sk_nil 2 44438677761499 190352816341345600 61 NB (by decide +kernel) rfl (by decide))

private theorem near534 : Good 2 778730061319 3332921381859200 63 NB :=
  (chkN_sound [] sk_nil 2 778730061319 3332921381859200 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near535 : Good 3 12766066579 53756796481600 25 NB :=
  (good_split (chkN_sound [(2, 12268189982419, 53380498906228800, 33), (2, 17476745146651, 75635812649611200, 39), (2, 548940862897, 2365299045190400, 45), (2, 23604457104571, 101761615739668800, 45), (2, 600005129213, 2580326231116800, 49), (2, 28200241073011, 121329089658971200, 49), (2, 35859881020411, 153905708326820800, 55), (2, 753197928161, 3225407788896000, 61), (2, 44438677761499, 190352816341345600, 61), (2, 778730061319, 3332921381859200, 63)] (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 (sk_cons near533 (sk_cons near534 sk_nil)))))))))) 3 12766066579 53756796481600 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12766066579 53756796481600 63 NB (by decide +kernel) rfl (by decide)))

private theorem near536 : Good 2 2446136399 10434912624000 45 NB :=
  (chkN_sound [] sk_nil 2 2446136399 10434912624000 45 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 105183865157 448706755200000 45 NB :=
  (chkN_sound [] sk_nil 2 105183865157 448706755200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 4522906201751 19294395985968000 45 NB :=
  (chkN_sound [] sk_nil 2 4522906201751 19294395985968000 45 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 62178697 264593664000 49 NB :=
  (chkN_sound [] sk_nil 2 62178697 264593664000 49 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 2922398759 12441414576000 49 NB :=
  (chkN_sound [] sk_nil 2 2922398759 12441414576000 49 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 137352741673 584751997440000 49 NB :=
  (chkN_sound [] sk_nil 2 137352741673 584751997440000 49 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 6455578858631 27483349392048000 49 NB :=
  (chkN_sound [] sk_nil 2 6455578858631 27483349392048000 49 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 3716169359 15781909584000 55 NB :=
  (chkN_sound [] sk_nil 2 3716169359 15781909584000 55 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 78054109 330742080000 61 NB :=
  (chkN_sound [] sk_nil 2 78054109 330742080000 61 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 4605192431 19519295088000 61 NB :=
  (chkN_sound [] sk_nil 2 4605192431 19519295088000 61 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 271706353429 1151643922560000 61 NB :=
  (chkN_sound [] sk_nil 2 271706353429 1151643922560000 61 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 16030674852311 67946996943408000 61 NB :=
  (chkN_sound [] sk_nil 2 16030674852311 67946996943408000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near548 : Good 3 1322951 5512368000 31 NB :=
  (good_split (chkN_sound [(2, 2446136399, 10434912624000, 45), (2, 105183865157, 448706755200000, 45), (2, 4522906201751, 19294395985968000, 45), (2, 62178697, 264593664000, 49), (2, 2922398759, 12441414576000, 49), (2, 137352741673, 584751997440000, 49), (2, 6455578858631, 27483349392048000, 49), (2, 3716169359, 15781909584000, 55), (2, 78054109, 330742080000, 61), (2, 4605192431, 19519295088000, 61), (2, 271706353429, 1151643922560000, 61), (2, 16030674852311, 67946996943408000, 61)] (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 (sk_cons near541 (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 sk_nil)))))))))))) 3 1322951 5512368000 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1322951 5512368000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near549 : Good 2 70937955571 302960296516800 45 NB :=
  (chkN_sound [] sk_nil 2 70937955571 302960296516800 45 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 3050332089553 13027452792640000 45 NB :=
  (chkN_sound [] sk_nil 2 3050332089553 13027452792640000 45 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 131164279850779 560180630125937600 45 NB :=
  (chkN_sound [] sk_nil 2 131164279850779 560180630125937600 45 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 1803182213 7682036044800 49 NB :=
  (chkN_sound [] sk_nil 2 1803182213 7682036044800 49 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 84749564011 361215736523200 49 NB :=
  (chkN_sound [] sk_nil 2 84749564011 361215736523200 49 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 3983229508517 16977299659008000 49 NB :=
  (chkN_sound [] sk_nil 2 3983229508517 16977299659008000 49 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 2 107768911411 458201441588800 55 NB :=
  (chkN_sound [] sk_nil 2 107768911411 458201441588800 55 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 2 2263569161 9602545056000 61 NB :=
  (chkN_sound [] sk_nil 2 2263569161 9602545056000 61 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 133550580499 566710200721600 61 NB :=
  (chkN_sound [] sk_nil 2 133550580499 566710200721600 61 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 2 7879484249441 33436061884992000 61 NB :=
  (chkN_sound [] sk_nil 2 7879484249441 33436061884992000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near559 : Good 3 38365579 160042417600 31 NB :=
  (good_split (chkN_sound [(2, 70937955571, 302960296516800, 45), (2, 3050332089553, 13027452792640000, 45), (2, 131164279850779, 560180630125937600, 45), (2, 1803182213, 7682036044800, 49), (2, 84749564011, 361215736523200, 49), (2, 3983229508517, 16977299659008000, 49), (2, 107768911411, 458201441588800, 55), (2, 2263569161, 9602545056000, 61), (2, 133550580499, 566710200721600, 61), (2, 7879484249441, 33436061884992000, 61)] (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 (sk_cons near553 (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 sk_nil)))))))))) 3 38365579 160042417600 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38365579 160042417600 61 NB (by decide +kernel) rfl (by decide)))

private theorem near560 : Good 3 1112601791 4641413856000 31 NB :=
  (chkN_sound [] sk_nil 3 1112601791 4641413856000 31 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 3 32265451939 134601185569600 31 NB :=
  (chkN_sound [] sk_nil 3 32265451939 134601185569600 31 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 3 1414189 5879859200 33 NB :=
  (chkN_sound [] sk_nil 3 1414189 5879859200 33 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 3 42130104499 175349344808000 33 NB :=
  (chkN_sound [] sk_nil 3 42130104499 175349344808000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near564 : Good 4 45619 183745600 21 NB :=
  (good_split (chkN_sound [(3, 1049237, 4409894400, 25), (3, 24132451, 101611316800, 25), (3, 555046373, 2337244032000, 25), (3, 12766066579, 53756796481600, 25), (3, 1322951, 5512368000, 31), (3, 38365579, 160042417600, 31), (3, 1112601791, 4641413856000, 31), (3, 32265451939, 134601185569600, 31), (3, 1414189, 5879859200, 33), (3, 42130104499, 175349344808000, 33)] (sk_cons near502 (sk_cons near512 (sk_cons near524 (sk_cons near535 (sk_cons near548 (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 (sk_cons near563 sk_nil)))))))))) 4 45619 183745600 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 45619 183745600 33 NB (by decide +kernel) rfl (by decide)))

private theorem near565 : Good 2 16765758023 73171393326720 31 NB :=
  (chkN_sound [] sk_nil 2 16765758023 73171393326720 31 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 857226629 3696373486080 45 NB :=
  (chkN_sound [] sk_nil 2 857226629 3696373486080 45 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 68155517591903 294046594826152320 45 NB :=
  (chkN_sound [] sk_nil 2 68155517591903 294046594826152320 45 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 44037526127 189607158138240 49 NB :=
  (chkN_sound [] sk_nil 2 44037526127 189607158138240 49 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 97278895214543 418846244734811520 49 NB :=
  (chkN_sound [] sk_nil 2 97278895214543 418846244734811520 49 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 69395485943 297474057141120 61 NB :=
  (chkN_sound [] sk_nil 2 69395485943 297474057141120 61 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 1216065683 5208526275840 63 NB :=
  (chkN_sound [] sk_nil 2 1216065683 5208526275840 63 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 4524980406443 19386134798676480 63 NB :=
  (chkN_sound [] sk_nil 2 4524980406443 19386134798676480 63 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 1335678701 5712577205760 69 NB :=
  (chkN_sound [] sk_nil 2 1335678701 5712577205760 69 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 5995861688789 25649471653862400 69 NB :=
  (chkN_sound [] sk_nil 2 5995861688789 25649471653862400 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near575 : Good 3 19935503 84008488320 25 NB :=
  (good_split (chkN_sound [(2, 16765758023, 73171393326720, 31), (2, 857226629, 3696373486080, 45), (2, 68155517591903, 294046594826152320, 45), (2, 44037526127, 189607158138240, 49), (2, 97278895214543, 418846244734811520, 49), (2, 69395485943, 297474057141120, 61), (2, 1216065683, 5208526275840, 63), (2, 4524980406443, 19386134798676480, 63), (2, 1335678701, 5712577205760, 69), (2, 5995861688789, 25649471653862400, 69)] (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 sk_nil)))))))))) 3 19935503 84008488320 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 19935503 84008488320 69 NB (by decide +kernel) rfl (by decide)))

private theorem near576 : Good 2 385612434529 1685990854569840 31 NB :=
  (chkN_sound [] sk_nil 2 385612434529 1685990854569840 31 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 33471709537 143241473292960 75 NB :=
  (chkN_sound [] sk_nil 2 33471709537 143241473292960 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near578 : Good 3 458516569 1935695585040 25 NB :=
  (good_split (chkN_sound [(2, 385612434529, 1685990854569840, 31), (2, 33471709537, 143241473292960, 75)] (sk_cons near576 (sk_cons near577 sk_nil)) 3 458516569 1935695585040 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 458516569 1935695585040 75 NB (by decide +kernel) rfl (by decide)))

private theorem near579 : Good 3 10545881087 44524498809600 25 NB :=
  (chkN_sound [] sk_nil 3 10545881087 44524498809600 25 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 3 242555265001 1024066972974480 25 NB :=
  (chkN_sound [] sk_nil 3 242555265001 1024066972974480 25 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 3 25136069 105010610400 31 NB :=
  (chkN_sound [] sk_nil 3 25136069 105010610400 31 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 3 728946001 3048808055280 31 NB :=
  (chkN_sound [] sk_nil 3 728946001 3048808055280 31 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 3 26869591 112011317760 33 NB :=
  (chkN_sound [] sk_nil 3 26869591 112011317760 33 NB (by decide +kernel) rfl (by decide))

private theorem near584 : Good 3 25821676951 107754887685120 33 NB :=
  (chkN_sound [] sk_nil 3 25821676951 107754887685120 33 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 3 2963283373561 12251941451089680 45 NB :=
  (chkN_sound [] sk_nil 3 2963283373561 12251941451089680 45 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 3 40737767 168016976640 49 NB :=
  (chkN_sound [] sk_nil 3 40737767 168016976640 49 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 3 1914675049 7900298255760 49 NB :=
  (chkN_sound [] sk_nil 3 1914675049 7900298255760 49 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 3 89989727303 371317518374400 49 NB :=
  (chkN_sound [] sk_nil 3 89989727303 371317518374400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near589 : Good 4 866761 3500353680 21 NB :=
  (good_split (chkN_sound [(3, 19935503, 84008488320, 25), (3, 458516569, 1935695585040, 25), (3, 10545881087, 44524498809600, 25), (3, 242555265001, 1024066972974480, 25), (3, 25136069, 105010610400, 31), (3, 728946001, 3048808055280, 31), (3, 26869591, 112011317760, 33), (3, 25821676951, 107754887685120, 33), (3, 2963283373561, 12251941451089680, 45), (3, 40737767, 168016976640, 49), (3, 1914675049, 7900298255760, 49), (3, 89989727303, 371317518374400, 49)] (sk_cons near575 (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 (sk_cons near582 (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 sk_nil)))))))))))) 4 866761 3500353680 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 866761 3500353680 49 NB (by decide +kernel) rfl (by decide)))

private theorem near590 : Good 2 318549402437 1390448524108800 31 NB :=
  (chkN_sound [] sk_nil 2 318549402437 1390448524108800 31 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 11742011267 51084216729600 33 NB :=
  (chkN_sound [] sk_nil 2 11742011267 51084216729600 33 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 11284072827587 49143016493875200 33 NB :=
  (chkN_sound [] sk_nil 2 11284072827587 49143016493875200 33 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 16287305951 70240798003200 45 NB :=
  (chkN_sound [] sk_nil 2 16287305951 70240798003200 45 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 2 700354155893 3021950695910400 45 NB :=
  (chkN_sound [] sk_nil 2 700354155893 3021950695910400 45 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 2 30115228703399 129945476305920000 45 NB :=
  (chkN_sound [] sk_nil 2 30115228703399 129945476305920000 45 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 17802404179 76626325094400 49 NB :=
  (chkN_sound [] sk_nil 2 17802404179 76626325094400 49 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 836712996413 3603033661209600 49 NB :=
  (chkN_sound [] sk_nil 2 836712996413 3603033661209600 49 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 39325510831411 169344178458624000 49 NB :=
  (chkN_sound [] sk_nil 2 39325510831411 169344178458624000 49 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 2 1063977730613 4570441015526400 55 NB :=
  (chkN_sound [] sk_nil 2 1063977730613 4570441015526400 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near600 : Good 3 378774557 1596381772800 25 NB :=
  (good_split (chkN_sound [(2, 318549402437, 1390448524108800, 31), (2, 11742011267, 51084216729600, 33), (2, 11284072827587, 49143016493875200, 33), (2, 16287305951, 70240798003200, 45), (2, 700354155893, 3021950695910400, 45), (2, 30115228703399, 129945476305920000, 45), (2, 17802404179, 76626325094400, 49), (2, 836712996413, 3603033661209600, 49), (2, 39325510831411, 169344178458624000, 49), (2, 1063977730613, 4570441015526400, 55)] (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 (sk_cons near594 (sk_cons near595 (sk_cons near596 (sk_cons near597 (sk_cons near598 (sk_cons near599 sk_nil)))))))))) 3 378774557 1596381772800 25 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 378774557 1596381772800 55 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near601 : Good 2 252642629519 1103498900448000 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 252642629519 1103498900448000 31 1271 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 252642629519 1103498900448000 1271 NB (by decide +kernel) rfl (by decide)))

private theorem near602 : Good 2 270066259141 1177065493811200 33 NB :=
  (chkN_sound [] sk_nil 2 270066259141 1177065493811200 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near603 : Good 3 8711814811 36783296681600 25 NB :=
  (good_split (chkN_sound [(2, 252642629519, 1103498900448000, 31), (2, 270066259141, 1177065493811200, 33)] (sk_cons near601 (sk_cons near602 sk_nil)) 3 8711814811 36783296681600 25 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8711814811 36783296681600 67 NB (by decide +kernel) rfl (by decide)))

private theorem near604 : Good 3 200371740653 846082339584000 25 NB :=
  (chkN_sound [] sk_nil 3 200371740653 846082339584000 25 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 28177533349 119728632960000 61 NB :=
  (chkN_sound [] sk_nil 2 28177533349 119728632960000 61 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 1662474467591 7065984821856000 61 NB :=
  (chkN_sound [] sk_nil 2 1662474467591 7065984821856000 61 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 98085993587869 416895099966720000 61 NB :=
  (chkN_sound [] sk_nil 2 98085993587869 416895099966720000 61 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 29132703971 123719587392000 63 NB :=
  (chkN_sound [] sk_nil 2 29132703971 123719587392000 63 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 2 1777094942231 7548890308128000 63 NB :=
  (chkN_sound [] sk_nil 2 1777094942231 7548890308128000 63 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 3 477585311 1995477216000 31 NB :=
  (chkN_sound [(2, 28177533349, 119728632960000, 61), (2, 1662474467591, 7065984821856000, 61), (2, 98085993587869, 416895099966720000, 61), (2, 29132703971, 123719587392000, 63), (2, 1777094942231, 7548890308128000, 63)] (sk_cons near605 (sk_cons near606 (sk_cons near607 (sk_cons near608 (sk_cons near609 sk_nil))))) 3 477585311 1995477216000 31 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 3 13849974019 57935355171200 31 NB :=
  (chkN_sound [] sk_nil 3 13849974019 57935355171200 31 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 3 510522229 2128509030400 33 NB :=
  (chkN_sound [] sk_nil 3 510522229 2128509030400 33 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 4 16468459 66515907200 21 NB :=
  (chkN_sound [(3, 378774557, 1596381772800, 25), (3, 8711814811, 36783296681600, 25), (3, 200371740653, 846082339584000, 25), (3, 477585311, 1995477216000, 31), (3, 13849974019, 57935355171200, 31), (3, 510522229, 2128509030400, 33)] (sk_cons near600 (sk_cons near603 (sk_cons near604 (sk_cons near610 (sk_cons near611 (sk_cons near612 sk_nil)))))) 4 16468459 66515907200 21 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 2 223098214073 970607173693440 33 NB :=
  (chkN_sound [] sk_nil 2 223098214073 970607173693440 33 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 2 13306728961967 57417480618802560 45 NB :=
  (chkN_sound [] sk_nil 2 13306728961967 57417480618802560 45 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 2 338245679401 1455910760540160 49 NB :=
  (chkN_sound [] sk_nil 2 338245679401 1455910760540160 49 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 2 15897546931847 68458137219565440 49 NB :=
  (chkN_sound [] sk_nil 2 15897546931847 68458137219565440 49 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 2 20215576881647 86839010571384960 55 NB :=
  (chkN_sound [] sk_nil 2 20215576881647 86839010571384960 55 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 424606278397 1819888450675200 61 NB :=
  (chkN_sound [] sk_nil 2 424606278397 1819888450675200 61 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 25051770425423 107403750064014720 61 NB :=
  (chkN_sound [] sk_nil 2 25051770425423 107403750064014720 61 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 438999711563 1880551399031040 63 NB :=
  (chkN_sound [] sk_nil 2 438999711563 1880551399031040 63 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 26778982405343 114743966815071360 63 NB :=
  (chkN_sound [] sk_nil 2 26778982405343 114743966815071360 63 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 482180011061 2062540244098560 69 NB :=
  (chkN_sound [] sk_nil 2 482180011061 2062540244098560 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near624 : Good 3 7196716583 30331474177920 25 NB :=
  (good_split (chkN_sound [(2, 223098214073, 970607173693440, 33), (2, 13306728961967, 57417480618802560, 45), (2, 338245679401, 1455910760540160, 49), (2, 15897546931847, 68458137219565440, 49), (2, 20215576881647, 86839010571384960, 55), (2, 424606278397, 1819888450675200, 61), (2, 25051770425423, 107403750064014720, 61), (2, 438999711563, 1880551399031040, 63), (2, 26778982405343, 114743966815071360, 63), (2, 482180011061, 2062540244098560, 69)] (sk_cons near614 (sk_cons near615 (sk_cons near616 (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 (sk_cons near623 sk_nil)))))))))) 3 7196716583 30331474177920 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7196716583 30331474177920 69 NB (by decide +kernel) rfl (by decide)))

private theorem near625 : Good 3 165524481409 698887717516240 25 NB :=
  (chkN_sound [] sk_nil 3 165524481409 698887717516240 25 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 3 9074120909 37914342722400 31 NB :=
  (chkN_sound [] sk_nil 3 9074120909 37914342722400 31 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 4 312900721 1263811424080 21 NB :=
  (chkN_sound [(3, 7196716583, 30331474177920, 25), (3, 165524481409, 698887717516240, 25), (3, 9074120909, 37914342722400, 31)] (sk_cons near624 (sk_cons near625 (sk_cons near626 sk_nil))) 4 312900721 1263811424080 21 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 4 112957160281 456236107838480 21 NB :=
  (chkN_sound [] sk_nil 4 112957160281 456236107838480 21 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 4 2146186045339 8668486058118400 21 NB :=
  (chkN_sound [] sk_nil 4 2146186045339 8668486058118400 21 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 2 2210742359 9508286515200 45 NB :=
  (chkN_sound [] sk_nil 2 2210742359 9508286515200 45 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 95061921437 409072417574400 45 NB :=
  (chkN_sound [] sk_nil 2 95061921437 409072417574400 45 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 175769492737013 756384408381580800 45 NB :=
  (chkN_sound [] sk_nil 2 175769492737013 756384408381580800 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near633 : Good 3 51412613 216097420800 25 NB :=
  (good_split (chkN_sound [(2, 2210742359, 9508286515200, 45), (2, 95061921437, 409072417574400, 45), (2, 175769492737013, 756384408381580800, 45)] (sk_cons near630 (sk_cons near631 (sk_cons near632 sk_nil))) 3 51412613 216097420800 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51412613 216097420800 45 NB (by decide +kernel) rfl (by decide)))

private theorem near634 : Good 2 55577034653 239003747404800 49 NB :=
  (chkN_sound [] sk_nil 2 55577034653 239003747404800 49 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 2 2612120628691 11238155372763200 49 NB :=
  (chkN_sound [] sk_nil 2 2612120628691 11238155372763200 49 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 2 69766915841 298754684256000 61 NB :=
  (chkN_sound [] sk_nil 2 69766915841 298754684256000 61 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 4116248034619 17631505615841600 61 NB :=
  (chkN_sound [] sk_nil 2 4116248034619 17631505615841600 61 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 2 72131896039 308713173731200 63 NB :=
  (chkN_sound [] sk_nil 2 72131896039 308713173731200 63 NB (by decide +kernel) rfl (by decide))

private theorem near639 : Good 2 4400045658379 18836482842340800 63 NB :=
  (chkN_sound [] sk_nil 2 4400045658379 18836482842340800 63 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 2 79226836633 338588642156800 69 NB :=
  (chkN_sound [] sk_nil 2 79226836633 338588642156800 69 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 2 6301489737571 26902859317252800 75 NB :=
  (chkN_sound [] sk_nil 2 6301489737571 26902859317252800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near642 : Good 3 1182490099 4979244737600 25 NB :=
  (good_split (chkN_sound [(2, 55577034653, 239003747404800, 49), (2, 2612120628691, 11238155372763200, 49), (2, 69766915841, 298754684256000, 61), (2, 4116248034619, 17631505615841600, 61), (2, 72131896039, 308713173731200, 63), (2, 4400045658379, 18836482842340800, 63), (2, 79226836633, 338588642156800, 69), (2, 6301489737571, 26902859317252800, 75)] (sk_cons near634 (sk_cons near635 (sk_cons near636 (sk_cons near637 (sk_cons near638 (sk_cons near639 (sk_cons near640 (sk_cons near641 sk_nil)))))))) 3 1182490099 4979244737600 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1182490099 4979244737600 75 NB (by decide +kernel) rfl (by decide)))

private theorem near643 : Good 3 27197272277 114531633024000 25 NB :=
  (chkN_sound [] sk_nil 3 27197272277 114531633024000 25 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 3 69295261 288129894400 33 NB :=
  (chkN_sound [] sk_nil 3 69295261 288129894400 33 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 3 4189370182291 17343807916283200 39 NB :=
  (chkN_sound [] sk_nil 3 4189370182291 17343807916283200 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near646 : Good 4 2235331 9004059200 21 NB :=
  (good_split (chkN_sound [(3, 51412613, 216097420800, 25), (3, 1182490099, 4979244737600, 25), (3, 27197272277, 114531633024000, 25), (3, 69295261, 288129894400, 33), (3, 4189370182291, 17343807916283200, 39)] (sk_cons near633 (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 sk_nil))))) 4 2235331 9004059200 21 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2235331 9004059200 41 NB (by decide +kernel) rfl (by decide)))

private theorem near647 : Good 3 976839647 4116655866240 25 NB :=
  (chkN_sound [] sk_nil 3 976839647 4116655866240 25 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 3 22467311881 94854612251280 25 NB :=
  (chkN_sound [] sk_nil 3 22467311881 94854612251280 25 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 4 42471289 171527327760 21 NB :=
  (chkN_sound [(3, 976839647, 4116655866240, 25), (3, 22467311881, 94854612251280, 25)] (sk_cons near647 (sk_cons near648 sk_nil)) 4 42471289 171527327760 21 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 1132157150873 4850090512435200 63 NB :=
  (chkN_sound [] sk_nil 2 1132157150873 4850090512435200 63 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 1243516870631 5319454110412800 69 NB :=
  (chkN_sound [] sk_nil 2 1243516870631 5319454110412800 69 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 1354876590389 5788817708390400 75 NB :=
  (chkN_sound [] sk_nil 2 1354876590389 5788817708390400 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near653 : Good 3 18559953293 78227266329600 25 NB :=
  (good_split (chkN_sound [(2, 1132157150873, 4850090512435200, 63), (2, 1243516870631, 5319454110412800, 69), (2, 1354876590389, 5788817708390400, 75)] (sk_cons near650 (sk_cons near651 (sk_cons near652 sk_nil))) 3 18559953293 78227266329600 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 18559953293 78227266329600 75 NB (by decide +kernel) rfl (by decide)))

private theorem near654 : Good 3 1104720698179 4586073488572800 39 NB :=
  (chkN_sound [] sk_nil 3 1104720698179 4586073488572800 39 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 3 34699043113 143416654937600 45 NB :=
  (chkN_sound [] sk_nil 3 34699043113 143416654937600 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near656 : Good 4 806954491 3259469430400 21 NB :=
  (good_split (chkN_sound [(3, 18559953293, 78227266329600, 25), (3, 1104720698179, 4586073488572800, 39), (3, 34699043113, 143416654937600, 45)] (sk_cons near653 (sk_cons near654 (sk_cons near655 sk_nil))) 4 806954491 3259469430400 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 806954491 3259469430400 49 NB (by decide +kernel) rfl (by decide)))

private theorem near657 : Good 4 15332135329 61930369380560 21 NB :=
  (chkN_sound [] sk_nil 4 15332135329 61930369380560 21 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 2 11156537021 48405872640000 33 NB :=
  (chkN_sound [] sk_nil 2 11156537021 48405872640000 33 NB (by decide +kernel) rfl (by decide))

private theorem near659 : Good 2 345852647651 1502094735360000 33 NB :=
  (chkN_sound [] sk_nil 2 345852647651 1502094735360000 33 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 81687804179471 349072899809280000 63 NB :=
  (chkN_sound [] sk_nil 2 81687804179471 349072899809280000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near661 : Good 3 359888291 1512683520000 25 NB :=
  (good_split (chkN_sound [(2, 11156537021, 48405872640000, 33), (2, 345852647651, 1502094735360000, 33)] (sk_cons near658 (sk_cons near659 sk_nil)) 3 359888291 1512683520000 25 35 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 81687804179471, 349072899809280000, 63)] (sk_cons near660 sk_nil) 3 359888291 1512683520000 35 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359888291 1512683520000 67 NB (by decide +kernel) rfl (by decide))))

private theorem near662 : Good 2 355929519799 1533608975360000 45 NB :=
  (chkN_sound [] sk_nil 2 355929519799 1533608975360000 45 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 2 15304969351357 65980040689920000 45 NB :=
  (chkN_sound [] sk_nil 2 15304969351357 65980040689920000 45 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 2 389039242571 1673027973120000 49 NB :=
  (chkN_sound [] sk_nil 2 389039242571 1673027973120000 49 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 2 18284844400837 78667169486080000 49 NB :=
  (chkN_sound [] sk_nil 2 18284844400837 78667169486080000 49 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 2 488368410887 2091284966400000 61 NB :=
  (chkN_sound [] sk_nil 2 488368410887 2091284966400000 61 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 2 28813736242333 123420667767040000 61 NB :=
  (chkN_sound [] sk_nil 2 28813736242333 123420667767040000 61 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 2 504923272273 2160994465280000 63 NB :=
  (chkN_sound [] sk_nil 2 504923272273 2160994465280000 63 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 2 554587856431 2370122961920000 69 NB :=
  (chkN_sound [] sk_nil 2 554587856431 2370122961920000 69 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 41726528123413 178212333886720000 73 NB :=
  (chkN_sound [] sk_nil 2 41726528123413 178212333886720000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near671 : Good 3 8277430693 34854749440000 25 NB :=
  (good_split (chkN_sound [(2, 355929519799, 1533608975360000, 45), (2, 15304969351357, 65980040689920000, 45), (2, 389039242571, 1673027973120000, 49), (2, 18284844400837, 78667169486080000, 49), (2, 488368410887, 2091284966400000, 61), (2, 28813736242333, 123420667767040000, 61), (2, 504923272273, 2160994465280000, 63), (2, 554587856431, 2370122961920000, 69), (2, 41726528123413, 178212333886720000, 73)] (sk_cons near662 (sk_cons near663 (sk_cons near664 (sk_cons near665 (sk_cons near666 (sk_cons near667 (sk_cons near668 (sk_cons near669 (sk_cons near670 sk_nil))))))))) 3 8277430693 34854749440000 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8277430693 34854749440000 73 NB (by decide +kernel) rfl (by decide)))

private theorem near672 : Good 3 190380905939 801722265600000 25 NB :=
  (chkN_sound [] sk_nil 3 190380905939 801722265600000 25 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 3 453772193 1890854400000 31 NB :=
  (chkN_sound [] sk_nil 3 453772193 1890854400000 31 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 3 13159393597 54897806080000 31 NB :=
  (chkN_sound [] sk_nil 3 13159393597 54897806080000 31 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 3 466149220747 1940268728320000 33 NB :=
  (chkN_sound [] sk_nil 3 466149220747 1940268728320000 33 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 3 21421176973 88681071360000 39 NB :=
  (chkN_sound [] sk_nil 3 21421176973 88681071360000 39 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 3 28931889133 119312912640000 45 NB :=
  (chkN_sound [] sk_nil 3 28931889133 119312912640000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near678 : Good 4 15647317 63028480000 21 NB :=
  (good_split (chkN_sound [(3, 359888291, 1512683520000, 25), (3, 8277430693, 34854749440000, 25), (3, 190380905939, 801722265600000, 25), (3, 453772193, 1890854400000, 31), (3, 13159393597, 54897806080000, 31), (3, 466149220747, 1940268728320000, 33), (3, 21421176973, 88681071360000, 39), (3, 28931889133, 119312912640000, 45)] (sk_cons near661 (sk_cons near671 (sk_cons near672 (sk_cons near673 (sk_cons near674 (sk_cons near675 (sk_cons near676 (sk_cons near677 sk_nil)))))))) 4 15647317 63028480000 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 15647317 63028480000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near679 : Good 3 6837877529 28816621056000 25 NB :=
  (chkN_sound [] sk_nil 3 6837877529 28816621056000 25 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 3 250028478343 1045803205824000 31 NB :=
  (chkN_sound [] sk_nil 3 250028478343 1045803205824000 31 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 3 9216269713 38422161408000 33 NB :=
  (chkN_sound [] sk_nil 3 9216269713 38422161408000 33 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 4 297299023 1200692544000 21 NB :=
  (chkN_sound [(3, 6837877529, 28816621056000, 25), (3, 250028478343, 1045803205824000, 31), (3, 9216269713, 38422161408000, 33)] (sk_cons near679 (sk_cons near680 (sk_cons near681 sk_nil))) 4 297299023 1200692544000 21 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 3 129919673051 547591434240000 25 NB :=
  (chkN_sound [] sk_nil 3 129919673051 547591434240000 25 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 4 5648681437 22816309760000 21 NB :=
  (chkN_sound [(3, 129919673051, 547591434240000, 25)] (sk_cons near683 sk_nil) 4 5648681437 22816309760000 21 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 4 107324947303 433513036864000 21 NB :=
  (chkN_sound [] sk_nil 4 107324947303 433513036864000 21 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 2 38954668506131 167292236954726400 49 NB :=
  (chkN_sound [] sk_nil 2 38954668506131 167292236954726400 49 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 2 49535384261531 212209869030297600 55 NB :=
  (chkN_sound [] sk_nil 2 49535384261531 212209869030297600 55 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 2 1040437049281 4447290304512000 61 NB :=
  (chkN_sound [] sk_nil 2 1040437049281 4447290304512000 61 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 2 61385785907579 262464249471283200 61 NB :=
  (chkN_sound [] sk_nil 2 61385785907579 262464249471283200 61 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 2 1075706101799 4595533314662400 63 NB :=
  (chkN_sound [] sk_nil 2 1075706101799 4595533314662400 63 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 2 1181513259353 5040262345113600 69 NB :=
  (chkN_sound [] sk_nil 2 1181513259353 5040262345113600 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near692 : Good 3 17634526259 74121505075200 25 NB :=
  (good_split (chkN_sound [(2, 38954668506131, 167292236954726400, 49), (2, 49535384261531, 212209869030297600, 55), (2, 1040437049281, 4447290304512000, 61), (2, 61385785907579, 262464249471283200, 61), (2, 1075706101799, 4595533314662400, 63), (2, 1181513259353, 5040262345113600, 69)] (sk_cons near686 (sk_cons near687 (sk_cons near688 (sk_cons near689 (sk_cons near690 (sk_cons near691 sk_nil)))))) 3 17634526259 74121505075200 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17634526259 74121505075200 73 NB (by decide +kernel) rfl (by decide)))

private theorem near693 : Good 3 405594103957 1707883012774400 25 NB :=
  (chkN_sound [] sk_nil 3 405594103957 1707883012774400 25 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 3 22234837457 92651881344000 31 NB :=
  (chkN_sound [] sk_nil 3 22234837457 92651881344000 31 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 4 766718533 3088396044800 21 NB :=
  (chkN_sound [(3, 17634526259, 74121505075200, 25), (3, 405594103957, 1707883012774400, 25), (3, 22234837457, 92651881344000, 31)] (sk_cons near692 (sk_cons near693 (sk_cons near694 sk_nil))) 4 766718533 3088396044800 21 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 4 14567652127 58833944653440 21 NB :=
  (chkN_sound [] sk_nil 4 14567652127 58833944653440 21 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 4 276785390413 1117999368217600 21 NB :=
  (chkN_sound [] sk_nil 4 276785390413 1117999368217600 21 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 3 123441683813 518850537100800 25 NB :=
  (chkN_sound [] sk_nil 3 123441683813 518850537100800 25 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 4 5367029731 21618772379200 21 NB :=
  (chkN_sound [(3, 123441683813, 518850537100800, 25)] (sk_cons near698 sk_nil) 4 5367029731 21618772379200 21 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 4 101973564889 411837613823760 21 NB :=
  (chkN_sound [] sk_nil 4 101973564889 411837613823760 21 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 4 1937497732891 7825995601270400 21 NB :=
  (chkN_sound [] sk_nil 4 1937497732891 7825995601270400 21 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 4 262984456819 1059319847105600 21 NB :=
  (chkN_sound [] sk_nil 4 262984456819 1059319847105600 21 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 4 1840891197733 7415238929804800 21 NB :=
  (chkN_sound [] sk_nil 4 1840891197733 7415238929804800 21 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 3 41699 170507520 39 NB :=
  (chkN_sound [] sk_nil 3 41699 170507520 39 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 3 57085931 233595302400 39 NB :=
  (chkN_sound [] sk_nil 3 57085931 233595302400 39 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 3 2112179447 8643030675840 39 NB :=
  (chkN_sound [] sk_nil 3 2112179447 8643030675840 39 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 3 2891573662943 11832309165732480 39 NB :=
  (chkN_sound [] sk_nil 3 2891573662943 11832309165732480 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near708 : Good 4 1127 4487040 25 NB :=
  (good_split (chkN_sound [(3, 41699, 170507520, 39), (3, 57085931, 233595302400, 39), (3, 2112179447, 8643030675840, 39), (3, 2891573662943, 11832309165732480, 39)] (sk_cons near704 (sk_cons near705 (sk_cons near706 (sk_cons near707 sk_nil)))) 4 1127 4487040 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1127 4487040 39 NB (by decide +kernel) rfl (by decide)))

private theorem near709 : Good 4 25921 103388880 25 NB :=
  (chkN_sound [] sk_nil 4 25921 103388880 25 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 4 596183 2378131200 25 NB :=
  (chkN_sound [] sk_nil 4 596183 2378131200 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near711 : Good 4 13712209 54697204560 25 NB :=
  (good_split (chkN_sound [] sk_nil 4 13712209 54697204560 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 13712209 54697204560 39 NB (by decide +kernel) rfl (by decide)))

private theorem near712 : Good 4 7253758561 28934825699280 25 NB :=
  (chkN_sound [] sk_nil 4 7253758561 28934825699280 25 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 4 166836446903 665500991270400 25 NB :=
  (chkN_sound [] sk_nil 4 166836446903 665500991270400 25 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 3 1601467 6614841600 31 NB :=
  (chkN_sound [] sk_nil 3 1601467 6614841600 31 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 3 46442543 192050901120 31 NB :=
  (chkN_sound [] sk_nil 3 46442543 192050901120 31 NB (by decide +kernel) rfl (by decide))

private theorem near716 : Good 3 53069303 218951256960 33 NB :=
  (chkN_sound [] sk_nil 3 53069303 218951256960 33 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 3 1645148393 6787709460480 33 NB :=
  (chkN_sound [] sk_nil 3 1645148393 6787709460480 33 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 3 50999600183 210419213769600 33 NB :=
  (chkN_sound [] sk_nil 3 50999600183 210419213769600 33 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 3 2043251 8378799360 39 NB :=
  (chkN_sound [] sk_nil 3 2043251 8378799360 39 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 3 2797210619 11478955123200 39 NB :=
  (chkN_sound [] sk_nil 3 2797210619 11478955123200 39 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 3 103496792903 424721560053120 39 NB :=
  (chkN_sound [] sk_nil 3 103496792903 424721560053120 39 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 4 55223 220494720 25 NB :=
  (chkN_sound [(3, 1601467, 6614841600, 31), (3, 46442543, 192050901120, 31), (3, 53069303, 218951256960, 33), (3, 1645148393, 6787709460480, 33), (3, 50999600183, 210419213769600, 33), (3, 2043251, 8378799360, 39), (3, 2797210619, 11478955123200, 39), (3, 103496792903, 424721560053120, 39)] (sk_cons near714 (sk_cons near715 (sk_cons near716 (sk_cons near717 (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 sk_nil)))))))) 4 55223 220494720 25 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 3 1068178489 4425172846640 31 NB :=
  (chkN_sound [] sk_nil 3 1068178489 4425172846640 31 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 3 39373999 162578106880 33 NB :=
  (chkN_sound [] sk_nil 3 39373999 162578106880 33 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 3 37838413039 156400138818560 33 NB :=
  (chkN_sound [] sk_nil 3 37838413039 156400138818560 33 NB (by decide +kernel) rfl (by decide))

private theorem near726 : Good 3 1172990804209 4848409383941200 33 NB :=
  (chkN_sound [] sk_nil 3 1172990804209 4848409383941200 33 NB (by decide +kernel) rfl (by decide))

private theorem near727 : Good 3 46994773 193061501920 39 NB :=
  (chkN_sound [] sk_nil 3 46994773 193061501920 39 NB (by decide +kernel) rfl (by decide))

private theorem near728 : Good 3 2380426236769 9786292612890640 39 NB :=
  (chkN_sound [] sk_nil 3 2380426236769 9786292612890640 39 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 3 2348468521 9617511135120 45 NB :=
  (chkN_sound [] sk_nil 3 2348468521 9617511135120 45 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 3 100984146403 413558059376000 45 NB :=
  (chkN_sound [] sk_nil 3 100984146403 413558059376000 45 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 3 4342318295329 17783001633733840 45 NB :=
  (chkN_sound [] sk_nil 3 4342318295329 17783001633733840 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near732 : Good 4 1270129 5080565840 25 NB :=
  (good_split (chkN_sound [(3, 1068178489, 4425172846640, 31), (3, 39373999, 162578106880, 33), (3, 37838413039, 156400138818560, 33), (3, 1172990804209, 4848409383941200, 33), (3, 46994773, 193061501920, 39), (3, 2380426236769, 9786292612890640, 39), (3, 2348468521, 9617511135120, 45), (3, 100984146403, 413558059376000, 45), (3, 4342318295329, 17783001633733840, 45)] (sk_cons near723 (sk_cons near724 (sk_cons near725 (sk_cons near726 (sk_cons near727 (sk_cons near728 (sk_cons near729 (sk_cons near730 (sk_cons near731 sk_nil))))))))) 4 1270129 5080565840 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1270129 5080565840 45 NB (by decide +kernel) rfl (by decide)))

private theorem near733 : Good 3 905601977 3739590451200 33 NB :=
  (chkN_sound [] sk_nil 3 905601977 3739590451200 33 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 4 29212967 116862201600 25 NB :=
  (chkN_sound [(3, 905601977, 3739590451200, 33)] (sk_cons near733 sk_nil) 4 29212967 116862201600 25 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 4 671898241 2687839824080 25 NB :=
  (chkN_sound [] sk_nil 4 671898241 2687839824080 25 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 4 355434169489 1421867487433040 25 NB :=
  (chkN_sound [] sk_nil 4 355434169489 1421867487433040 25 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 4 386561 1543541760 25 NB :=
  (chkN_sound [] sk_nil 4 386561 1543541760 25 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 4 8890903 35565774720 25 NB :=
  (chkN_sound [] sk_nil 4 8890903 35565774720 25 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 4 204490769 818077132800 25 NB :=
  (chkN_sound [] sk_nil 4 204490769 818077132800 25 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 4 4703287687 18815838368640 25 NB :=
  (chkN_sound [] sk_nil 4 4703287687 18815838368640 25 NB (by decide +kernel) rfl (by decide))

private theorem near741 : Good 4 2705927 10804871040 25 NB :=
  (chkN_sound [] sk_nil 4 2705927 10804871040 25 NB (by decide +kernel) rfl (by decide))

private theorem near742 : Good 4 62236321 248962236880 25 NB :=
  (chkN_sound [] sk_nil 4 62236321 248962236880 25 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 4 1431435383 5726581651200 25 NB :=
  (chkN_sound [] sk_nil 4 1431435383 5726581651200 25 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 4 32923013809 131711828180560 25 NB :=
  (chkN_sound [] sk_nil 4 32923013809 131711828180560 25 NB (by decide +kernel) rfl (by decide))

private theorem near745 : Good 3 564285898799 2328322473984000 33 NB :=
  (chkN_sound [] sk_nil 3 564285898799 2328322473984000 33 NB (by decide +kernel) rfl (by decide))

private theorem near746 : Good 3 700835093 2874098688000 39 NB :=
  (chkN_sound [] sk_nil 3 700835093 2874098688000 39 NB (by decide +kernel) rfl (by decide))

private theorem near747 : Good 3 959443242317 3937515202560000 39 NB :=
  (chkN_sound [] sk_nil 3 959443242317 3937515202560000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near748 : Good 4 18941489 75634176000 25 NB :=
  (good_split (chkN_sound [(3, 564285898799, 2328322473984000, 33), (3, 700835093, 2874098688000, 39), (3, 959443242317, 3937515202560000, 39)] (sk_cons near745 (sk_cons near746 (sk_cons near747 sk_nil))) 4 18941489 75634176000 25 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 18941489 75634176000 43 NB (by decide +kernel) rfl (by decide)))

private theorem near749 : Good 4 435654247 1742737472000 25 NB :=
  (chkN_sound [] sk_nil 4 435654247 1742737472000 25 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 4 10020047681 40086113280000 25 NB :=
  (chkN_sound [] sk_nil 4 10020047681 40086113280000 25 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 4 230461096663 921983756864000 25 NB :=
  (chkN_sound [] sk_nil 4 230461096663 921983756864000 25 NB (by decide +kernel) rfl (by decide))

private theorem near752 : Good 4 928132961 3706075253760 25 NB :=
  (chkN_sound [] sk_nil 4 928132961 3706075253760 25 NB (by decide +kernel) rfl (by decide))

private theorem near753 : Good 4 21347058103 85394150638720 25 NB :=
  (chkN_sound [] sk_nil 4 21347058103 85394150638720 25 NB (by decide +kernel) rfl (by decide))

private theorem near754 : Good 4 490982336369 1964219884492800 25 NB :=
  (chkN_sound [] sk_nil 4 490982336369 1964219884492800 25 NB (by decide +kernel) rfl (by decide))

private theorem near755 : Good 4 6496930727 25942526855040 25 NB :=
  (chkN_sound [] sk_nil 4 6496930727 25942526855040 25 NB (by decide +kernel) rfl (by decide))

private theorem near756 : Good 4 149429406721 597759056284880 25 NB :=
  (chkN_sound [] sk_nil 4 149429406721 597759056284880 25 NB (by decide +kernel) rfl (by decide))

private theorem near757 : Good 4 45478515089 181597688064000 25 NB :=
  (chkN_sound [] sk_nil 4 45478515089 181597688064000 25 NB (by decide +kernel) rfl (by decide))

private theorem near758 : Good 4 1046005847047 4184313395808000 25 NB :=
  (chkN_sound [] sk_nil 4 1046005847047 4184313395808000 25 NB (by decide +kernel) rfl (by decide))

private theorem near759 : Good 4 318349605623 1271183816526720 25 NB :=
  (chkN_sound [] sk_nil 4 318349605623 1271183816526720 25 NB (by decide +kernel) rfl (by decide))

private theorem near760 : Good 4 1421 5608800 31 NB :=
  (chkN_sound [] sk_nil 4 1421 5608800 31 NB (by decide +kernel) rfl (by decide))

private theorem near761 : Good 4 41209 162842160 31 NB :=
  (chkN_sound [] sk_nil 4 41209 162842160 31 NB (by decide +kernel) rfl (by decide))

private theorem near762 : Good 4 1195061 4722609600 31 NB :=
  (chkN_sound [] sk_nil 4 1195061 4722609600 31 NB (by decide +kernel) rfl (by decide))

private theorem near763 : Good 4 34656769 136955865360 31 NB :=
  (chkN_sound [] sk_nil 4 34656769 136955865360 31 NB (by decide +kernel) rfl (by decide))

private theorem near764 : Good 4 29146342729 115179888376560 31 NB :=
  (chkN_sound [] sk_nil 4 29146342729 115179888376560 31 NB (by decide +kernel) rfl (by decide))

private theorem near765 : Good 4 69629 275618400 31 NB :=
  (chkN_sound [] sk_nil 4 69629 275618400 31 NB (by decide +kernel) rfl (by decide))

private theorem near766 : Good 4 2019241 8002120880 31 NB :=
  (chkN_sound [] sk_nil 4 2019241 8002120880 31 NB (by decide +kernel) rfl (by decide))

private theorem near767 : Good 4 58557989 232070692800 31 NB :=
  (chkN_sound [] sk_nil 4 58557989 232070692800 31 NB (by decide +kernel) rfl (by decide))

private theorem near768 : Good 4 1698181681 6730059278480 31 NB :=
  (chkN_sound [] sk_nil 4 1698181681 6730059278480 31 NB (by decide +kernel) rfl (by decide))

private theorem near769 : Good 4 49247268749 195171728263200 31 NB :=
  (chkN_sound [] sk_nil 4 49247268749 195171728263200 31 NB (by decide +kernel) rfl (by decide))

private theorem near770 : Good 4 487403 1929427200 31 NB :=
  (chkN_sound [] sk_nil 4 487403 1929427200 31 NB (by decide +kernel) rfl (by decide))

private theorem near771 : Good 4 14134687 56017703040 31 NB :=
  (chkN_sound [] sk_nil 4 14134687 56017703040 31 NB (by decide +kernel) rfl (by decide))

private theorem near772 : Good 4 409905923 1624577702400 31 NB :=
  (chkN_sound [] sk_nil 4 409905923 1624577702400 31 NB (by decide +kernel) rfl (by decide))

private theorem near773 : Good 4 11887271767 47112817683840 31 NB :=
  (chkN_sound [] sk_nil 4 11887271767 47112817683840 31 NB (by decide +kernel) rfl (by decide))

private theorem near774 : Good 4 23882747 94542720000 31 NB :=
  (chkN_sound [] sk_nil 4 23882747 94542720000 31 NB (by decide +kernel) rfl (by decide))

private theorem near775 : Good 4 692599663 2744890304000 31 NB :=
  (chkN_sound [] sk_nil 4 692599663 2744890304000 31 NB (by decide +kernel) rfl (by decide))

private theorem near776 : Good 4 20085390227 79604970240000 31 NB :=
  (chkN_sound [] sk_nil 4 20085390227 79604970240000 31 NB (by decide +kernel) rfl (by decide))

private theorem near777 : Good 4 4848197641 19214234984880 31 NB :=
  (chkN_sound [] sk_nil 4 4848197641 19214234984880 31 NB (by decide +kernel) rfl (by decide))

private theorem near778 : Good 4 1170254603 4632594067200 31 NB :=
  (chkN_sound [] sk_nil 4 1170254603 4632594067200 31 NB (by decide +kernel) rfl (by decide))

private theorem near779 : Good 4 33937383487 134499647751040 31 NB :=
  (chkN_sound [] sk_nil 4 33937383487 134499647751040 31 NB (by decide +kernel) rfl (by decide))

private theorem near780 : Good 4 8191782221 32428158568800 31 NB :=
  (chkN_sound [] sk_nil 4 8191782221 32428158568800 31 NB (by decide +kernel) rfl (by decide))

private theorem near781 : Good 4 237561684409 941497537114160 31 NB :=
  (chkN_sound [] sk_nil 4 237561684409 941497537114160 31 NB (by decide +kernel) rfl (by decide))

private theorem near782 : Good 4 57342475547 226997110080000 31 NB :=
  (chkN_sound [] sk_nil 4 57342475547 226997110080000 31 NB (by decide +kernel) rfl (by decide))

private theorem near783 : Good 4 401397328829 1588979770658400 31 NB :=
  (chkN_sound [] sk_nil 4 401397328829 1588979770658400 31 NB (by decide +kernel) rfl (by decide))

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
    have hlow : 2187 ≤ m * 7 ^ (2 + j) :=
      le_trans (by decide : 2187 ≤ 45 * 49) (Nat.mul_le_mul h45 hund)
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
  let s := 3280 * sigmaPE 7 a * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p a b u s : ℕ} (hu : 7 ^ a * p ^ b = u)
    (hs : 3280 * sigmaPE 7 a * sigmaPE p b = s) (hinv : 3849 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j p : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    2187 * (7 ^ i * p ^ j) * (p+2) ^ 4 ≤ 2187 * (7 ^ a * p ^ b) * (p+2) ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb)))

private lemma seeds17 {a b : ℕ} (ha : 2 ≤ a) (hne : a ≠ 3) (hb : 1 ≤ b)
    (h : 2187 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 14 * 17 ^ 1) * (17+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 17) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 2 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 833) (s := 3365280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14161) (s := 57396720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near81 (by decide +kernel)
    · exact seed_of_checks (u := 240737) (s := 975931200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4092529) (s := 16591017360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near104 (by decide +kernel)
    · exact seed_of_checks (u := 69572993) (s := 282047482080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1182740881) (s := 4794807382320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near109 (by decide +kernel)
    · exact seed_of_checks (u := 20106594977) (s := 81511725686400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 341812114609) (s := 1385699336855760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near110 (by decide +kernel)
  · exact (hne rfl).elim
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 4 * 17 ^ 8) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 40817) (s := 165371040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near141 (by decide +kernel)
    · exact seed_of_checks (u := 693889) (s := 2820494960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near271 (by decide +kernel)
    · exact seed_of_checks (u := 11796113) (s := 47957601600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near281 (by decide +kernel)
    · exact seed_of_checks (u := 200533921) (s := 815288414480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near321 (by decide +kernel)
    · exact seed_of_checks (u := 3409076657) (s := 13859912233440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 57954303169) (s := 235618517155760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near322 (by decide +kernel)
    · exact seed_of_checks (u := 985223153873) (s := 4005514800835200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near323 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 5 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 285719) (s := 1157656320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4857223) (s := 19744471680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near346 (by decide +kernel)
    · exact seed_of_checks (u := 82572791) (s := 335720332800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1403737447) (s := 5707309971840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near350 (by decide +kernel)
    · exact seed_of_checks (u := 23863536599) (s := 97024333835520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 405680122183) (s := 1649413739518080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near351 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 6 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2000033) (s := 8103653280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near363 (by decide +kernel)
    · exact seed_of_checks (u := 34000561) (s := 138212308720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near406 (by decide +kernel)
    · exact seed_of_checks (u := 578009537) (s := 2350059451200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near408 (by decide +kernel)
    · exact seed_of_checks (u := 9826162129) (s := 39951460873360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near412 (by decide +kernel)
    · exact seed_of_checks (u := 167044756193) (s := 679175285050080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2839760855281) (s := 11545980296054320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near413 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 7 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 14000231) (s := 56725632000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near422 (by decide +kernel)
    · exact seed_of_checks (u := 238003927) (s := 967487168000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near460 (by decide +kernel)
    · exact seed_of_checks (u := 4046066759) (s := 16450433280000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near462 (by decide +kernel)
    · exact seed_of_checks (u := 68783134903) (s := 279660517184000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near463 (by decide +kernel)
    · exact seed_of_checks (u := 1169313293351) (s := 4754231943552000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 8 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 98001617) (s := 397079483040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1666027489) (s := 6772411182960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near464 (by decide +kernel)
    · exact seed_of_checks (u := 28322467313) (s := 115153050081600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 481481944321) (s := 1957623911358480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near465 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 9 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 686011319) (s := 2779556440320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near468 (by decide +kernel)
    · exact seed_of_checks (u := 11662192423) (s := 47406879287680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near472 (by decide +kernel)
    · exact seed_of_checks (u := 198257271191) (s := 806071367692800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near473 (by decide +kernel)
    · exact seed_of_checks (u := 3370373610247) (s := 13703367670579840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near474 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 10 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 4802079233) (s := 19456895141280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near476 (by decide +kernel)
    · exact seed_of_checks (u := 81635346961) (s := 331848156020720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near477 (by decide +kernel)
    · exact seed_of_checks (u := 1387800898337) (s := 5642499590971200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near478 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 11 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 33614554631) (s := 136198266048000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 571447428727) (s := 2322937093152000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near479 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 12 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 235301882417) (s := 953387862395040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near480 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 13 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1647113176919) (s := 6673715036824320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near481 (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 2 ≤ a) (hne : a ≠ 3) (hb : 1 ≤ b)
    (h : 2187 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 14 * 19 ^ 1) * (19+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 19) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 2 * 19 ^ 9) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 931) (s := 3739200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 17689) (s := 71231760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 336091) (s := 1353590400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6385729) (s := 25718404560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 121328851) (s := 488649873600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2305248169) (s := 9284347785360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 43799715211) (s := 176402608108800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 832194589009) (s := 3351649554254160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · exact (hne rfl).elim
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 4 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45619) (s := 183745600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near564 (by decide +kernel)
    · exact seed_of_checks (u := 866761) (s := 3500353680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near589 (by decide +kernel)
    · exact seed_of_checks (u := 16468459) (s := 66515907200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near613 (by decide +kernel)
    · exact seed_of_checks (u := 312900721) (s := 1263811424080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near627 (by decide +kernel)
    · exact seed_of_checks (u := 5945113699) (s := 24012426244800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 112957160281) (s := 456236107838480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near628 (by decide +kernel)
    · exact seed_of_checks (u := 2146186045339) (s := 8668486058118400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near629 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 5 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 319333) (s := 1286284800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6067327) (s := 24503725440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 115279213) (s := 465635097600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2190305047) (s := 8847131168640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 41615795893) (s := 168095556518400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 790700121967) (s := 3193815638163840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 6 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2235331) (s := 9004059200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near646 (by decide +kernel)
    · exact seed_of_checks (u := 42471289) (s := 171527327760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near649 (by decide +kernel)
    · exact seed_of_checks (u := 806954491) (s := 3259469430400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near656 (by decide +kernel)
    · exact seed_of_checks (u := 15332135329) (s := 61930369380560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near657 (by decide +kernel)
    · exact seed_of_checks (u := 291310571251) (s := 1176677468433600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 7 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15647317) (s := 63028480000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near678 (by decide +kernel)
    · exact seed_of_checks (u := 297299023) (s := 1200692544000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near682 (by decide +kernel)
    · exact seed_of_checks (u := 5648681437) (s := 22816309760000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near684 (by decide +kernel)
    · exact seed_of_checks (u := 107324947303) (s := 433513036864000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near685 (by decide +kernel)
    · exact seed_of_checks (u := 2039173998757) (s := 8236750851840000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 8 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 109531219) (s := 441199425600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2081093161) (s := 8404849057680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 39540770059) (s := 159714192067200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 751274631121) (s := 3034591709248080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 9 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 766718533) (s := 3088396044800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near695 (by decide +kernel)
    · exact seed_of_checks (u := 14567652127) (s := 58833944653440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near696 (by decide +kernel)
    · exact seed_of_checks (u := 276785390413) (s := 1117999368217600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near697 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 10 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5367029731) (s := 21618772379200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near699 (by decide +kernel)
    · exact seed_of_checks (u := 101973564889) (s := 411837613823760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near700 (by decide +kernel)
    · exact seed_of_checks (u := 1937497732891) (s := 7825995601270400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near701 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 11 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 37569208117) (s := 151331406720000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 713814954223) (s := 2882863298016000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 12 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 262984456819) (s := 1059319847105600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near702 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 13 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1840891197733) (s := 7415238929804800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near703 (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 2 ≤ a) (hne : a ≠ 3) (hb : 1 ≤ b)
    (h : 2187 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 13 * 23 ^ 1) * (23+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 23) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 2 * 23 ^ 8) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1127) (s := 4487040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near708 (by decide +kernel)
    · exact seed_of_checks (u := 25921) (s := 103388880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near709 (by decide +kernel)
    · exact seed_of_checks (u := 596183) (s := 2378131200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near710 (by decide +kernel)
    · exact seed_of_checks (u := 13712209) (s := 54697204560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near711 (by decide +kernel)
    · exact seed_of_checks (u := 315380807) (s := 1258035891840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 7253758561) (s := 28934825699280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near712 (by decide +kernel)
    · exact seed_of_checks (u := 166836446903) (s := 665500991270400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near713 (by decide +kernel)
  · exact (hne rfl).elim
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 4 * 23 ^ 7) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 55223) (s := 220494720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near722 (by decide +kernel)
    · exact seed_of_checks (u := 1270129) (s := 5080565840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near732 (by decide +kernel)
    · exact seed_of_checks (u := 29212967) (s := 116862201600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near734 (by decide +kernel)
    · exact seed_of_checks (u := 671898241) (s := 2687839824080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near735 (by decide +kernel)
    · exact seed_of_checks (u := 15453659543) (s := 61820325141120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 355434169489) (s := 1421867487433040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near736 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 5 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 386561) (s := 1543541760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near737 (by decide +kernel)
    · exact seed_of_checks (u := 8890903) (s := 35565774720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near738 (by decide +kernel)
    · exact seed_of_checks (u := 204490769) (s := 818077132800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near739 (by decide +kernel)
    · exact seed_of_checks (u := 4703287687) (s := 18815838368640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near740 (by decide +kernel)
    · exact seed_of_checks (u := 108175616801) (s := 432764346792960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 6 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2705927) (s := 10804871040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near741 (by decide +kernel)
    · exact seed_of_checks (u := 62236321) (s := 248962236880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near742 (by decide +kernel)
    · exact seed_of_checks (u := 1431435383) (s := 5726581651200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near743 (by decide +kernel)
    · exact seed_of_checks (u := 32923013809) (s := 131711828180560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near744 (by decide +kernel)
    · exact seed_of_checks (u := 757229317607) (s := 3029372498355840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 7 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 18941489) (s := 75634176000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near748 (by decide +kernel)
    · exact seed_of_checks (u := 435654247) (s := 1742737472000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near749 (by decide +kernel)
    · exact seed_of_checks (u := 10020047681) (s := 40086113280000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near750 (by decide +kernel)
    · exact seed_of_checks (u := 230461096663) (s := 921983756864000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near751 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 8 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 132590423) (s := 529439310720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3049579729) (s := 12199164117840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 70140333767) (s := 280602834681600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 9 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 928132961) (s := 3706075253760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near752 (by decide +kernel)
    · exact seed_of_checks (u := 21347058103) (s := 85394150638720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near753 (by decide +kernel)
    · exact seed_of_checks (u := 490982336369) (s := 1964219884492800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near754 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 10 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6496930727) (s := 25942526855040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near755 (by decide +kernel)
    · exact seed_of_checks (u := 149429406721) (s := 597759056284880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near756 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 11 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45478515089) (s := 181597688064000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near757 (by decide +kernel)
    · exact seed_of_checks (u := 1046005847047) (s := 4184313395808000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near758 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 12 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 318349605623) (s := 1271183816526720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near759 (by decide +kernel)

private lemma seeds29 {a b : ℕ} (ha : 2 ≤ a) (hne : a ≠ 3) (hb : 1 ≤ b)
    (h : 2187 * (7 ^ a * 29 ^ b) * (29+2) ^ 4 < NB) : Seed 29 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 13 * 29 ^ 1) * (29+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 29) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 2 * 29 ^ 7) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1421) (s := 5608800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near760 (by decide +kernel)
    · exact seed_of_checks (u := 41209) (s := 162842160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near761 (by decide +kernel)
    · exact seed_of_checks (u := 1195061) (s := 4722609600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near762 (by decide +kernel)
    · exact seed_of_checks (u := 34656769) (s := 136955865360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near763 (by decide +kernel)
    · exact seed_of_checks (u := 1005046301) (s := 3971720282400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 29146342729) (s := 115179888376560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near764 (by decide +kernel)
  · exact (hne rfl).elim
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 4 * 29 ^ 6) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 69629) (s := 275618400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near765 (by decide +kernel)
    · exact seed_of_checks (u := 2019241) (s := 8002120880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near766 (by decide +kernel)
    · exact seed_of_checks (u := 58557989) (s := 232070692800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near767 (by decide +kernel)
    · exact seed_of_checks (u := 1698181681) (s := 6730059278480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near768 (by decide +kernel)
    · exact seed_of_checks (u := 49247268749) (s := 195171728263200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near769 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 5 * 29 ^ 6) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 487403) (s := 1929427200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near770 (by decide +kernel)
    · exact seed_of_checks (u := 14134687) (s := 56017703040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near771 (by decide +kernel)
    · exact seed_of_checks (u := 409905923) (s := 1624577702400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near772 (by decide +kernel)
    · exact seed_of_checks (u := 11887271767) (s := 47112817683840) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near773 (by decide +kernel)
    · exact seed_of_checks (u := 344730881243) (s := 1366271777145600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 6 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 3411821) (s := 13506088800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 98942809) (s := 392126778160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2869341461) (s := 11372126769600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 83210902369) (s := 329792126521360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 7 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 23882747) (s := 94542720000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near774 (by decide +kernel)
    · exact seed_of_checks (u := 692599663) (s := 2744890304000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near775 (by decide +kernel)
    · exact seed_of_checks (u := 20085390227) (s := 79604970240000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near776 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 8 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 167179229) (s := 661799138400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4848197641) (s := 19214234984880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near777 (by decide +kernel)
    · exact seed_of_checks (u := 140597731589) (s := 557234874532800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 9 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1170254603) (s := 4632594067200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near778 (by decide +kernel)
    · exact seed_of_checks (u := 33937383487) (s := 134499647751040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near779 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 10 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 8191782221) (s := 32428158568800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near780 (by decide +kernel)
    · exact seed_of_checks (u := 237561684409) (s := 941497537114160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near781 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 11 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 57342475547) (s := 226997110080000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near782 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 2187 * (7 ^ 12 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 401397328829) (s := 1588979770658400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near783 (by decide +kernel)

private lemma sig37 (a : ℕ) : ∑ d ∈ (2187 * 7 ^ a).divisors, d = 3280 * sigmaPE 7 a := by
  rw [sig_mul_pow (by decide) (by decide), show (2187 : ℕ) = 3 ^ 7 by decide,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd250 {a : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 2187 * 7 ^ a := by
  rw [show 2187 * 7 ^ a = 3 ^ 7 * 7 ^ a by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (107163 * p ^ (k+1)))
    (seeds : ∀ {a b}, 2 ≤ a → a ≠ 3 → 1 ≤ b → 2187 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha : 2 ≤ a) (hne : a ≠ 3)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 2187 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (2187 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (2187 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h49 : 7 ^ 2 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha
    exact le_trans (by decide : 91 ≤ 7 ^ 2 * 17) (Nat.mul_le_mul h49 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 107163 ∣ 2187 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 2187 (dvd_mul_of_dvd_left (pow_dvd_pow 7 ha) _)
  have hcov : Cov (2187 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (2187 * p ^ b * 7 ^ 2) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 2187 * p ^ (j + 1) * 7 ^ 2 = 107163 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 2187 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 2187) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h45 : 45 ≤ 2187 * p ^ b := by
      have : 0 < p ^ b := by positivity
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 2 + j := ⟨a-2, by omega⟩
    rw [show 2187 * (7 ^ (2+j) * p ^ b) = 2187 * p ^ b * 7 ^ (2+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 2187) _) h45 hnd hstart j
  have hsig : ∑ d ∈ (2187 * (7 ^ a * p ^ b)).divisors, d = 3280 * sigmaPE 7 a * sigmaPE p b :=
    sig_step hp (nd250 p hp hp17) (sig37 a)
  have small : 2187 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 2187 * (7 ^ a * p ^ b) * (p+2) ^ 4 =
      2187 * (7 ^ a * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds ha hne hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound31 {a q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h31 : 31 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (2187 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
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
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 3280 b7) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (3280 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 ≤ (2 * (2187 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by
    calc (3280 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 =
          (3280 * (sigmaPE 7 a * (7 - 1))) * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ (3280 * (7 * 7 ^ a)) * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (3280 * 7 * 95041567) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (4374 * 500774400) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (2187 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 2187 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro atThree atOne xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  have he3 : e3 = 7 := (he3_eq rfl).symm
  subst e3
  change 1 ≤ a at ha
  by_cases h1 : a = 1
  · subst a
    exact atOne [(3,7),(7,1)] ys
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ .nil), hys, hlen⟩ hpair
  by_cases h3 : a = 3
  · subst a
    exact atThree [(3,7),(7,3)] ys
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ .nil), hys, hlen⟩ hpair
  have ha2 : 2 ≤ a := by omega
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 2187 * (7 ^ a * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp31 : 31 ≤ p
  · exact FivePrimes.bound31 hp hq1 hq2 hq3 hq4 hp31 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 ha2 h3 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 ha2 h3 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 ha2 h3 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 ha2 h3 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
