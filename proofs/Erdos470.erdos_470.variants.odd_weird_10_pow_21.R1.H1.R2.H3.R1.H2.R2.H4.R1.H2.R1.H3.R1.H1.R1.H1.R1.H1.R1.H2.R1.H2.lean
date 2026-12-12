import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-
Invoke the assumptions at a=3,4. For the remaining exponents of 7, use
7/6 and the bounds from 31,37,41,43,47 to force the first free prime p
below 31. Starting from 3^6·7^2·p, lift an interval with margin 46 first
through p, then through 7 using residues from 1,3,9. The size constraint
leaves 121 pairs (a,b) to check for the four further lifts and the ten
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


private lemma sig35721 : ∑ d ∈ Nat.divisors 35721, d = 62301 := by
  rw [show (35721 : ℕ) = 3 ^ 6 * 7 ^ 2 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 35721 % d = 0 ∧ d < 35721) {N : ℕ}
    (hN : 35721 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (35721 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 35721 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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
    (hcov0 : Cov (729 * u0)) (h35721 : 35721 ∣ 729 * u0)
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
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h35721 hdvd1) (by omega) _ hsm (by omega) hDs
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
private theorem near0 : Good 2 187794812849 272074822698816 43 NB :=
  (chkN_sound [] sk_nil 2 187794812849 272074822698816 43 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 2 388883845049 559150868935872 61 NB :=
  (chkN_sound [] sk_nil 2 388883845049 559150868935872 61 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 6814683869 9790272203904 63 NB :=
  (chkN_sound [] sk_nil 2 6814683869 9790272203904 63 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 25357438676549 36439393142930688 63 NB :=
  (chkN_sound [] sk_nil 2 25357438676549 36439393142930688 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 3 111716129 157907616192 25 NB :=
  (good_split (chkN_sound [(2, 187794812849, 272074822698816, 43), (2, 388883845049, 559150868935872, 61), (2, 6814683869, 9790272203904, 63), (2, 25357438676549, 36439393142930688, 63)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 sk_nil)))) 3 111716129 157907616192 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 111716129 157907616192 63 NB (by decide +kernel) rfl (by decide)))

private theorem near5 : Good 2 95070425779 138261276944112 39 NB :=
  (chkN_sound [] sk_nil 2 95070425779 138261276944112 39 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 3 2569470967 3638454656424 25 NB :=
  (chkN_sound [(2, 95070425779, 138261276944112, 39)] (sk_cons near5 sk_nil) 3 2569470967 3638454656424 25 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 2186619792917 3180259390106880 39 NB :=
  (chkN_sound [] sk_nil 2 2186619792917 3180259390106880 39 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 3 59097832241 83691036581760 25 NB :=
  (chkN_sound [(2, 2186619792917, 3180259390106880, 39)] (sk_cons near7 sk_nil) 3 59097832241 83691036581760 25 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 311158562603 445496862181680 49 NB :=
  (chkN_sound [] sk_nil 2 311158562603 445496862181680 49 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 490331804627 698938586169840 61 NB :=
  (chkN_sound [] sk_nil 2 490331804627 698938586169840 61 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 8592427487 12237840254880 63 NB :=
  (chkN_sound [] sk_nil 2 8592427487 12237840254880 63 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 710072573147 1009227051987120 73 NB :=
  (chkN_sound [] sk_nil 2 710072573147 1009227051987120 73 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 10282741091 14606454497760 75 NB :=
  (chkN_sound [] sk_nil 2 10282741091 14606454497760 75 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 54796727273939 77852402473060800 75 NB :=
  (chkN_sound [] sk_nil 2 54796727273939 77852402473060800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near15 : Good 3 140859467 197384520240 31 NB :=
  (good_split (chkN_sound [(2, 311158562603, 445496862181680, 49), (2, 490331804627, 698938586169840, 61), (2, 8592427487, 12237840254880, 63), (2, 710072573147, 1009227051987120, 73), (2, 10282741091, 14606454497760, 75), (2, 54796727273939, 77852402473060800, 75)] (sk_cons near9 (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 sk_nil)))))) 3 140859467 197384520240 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 140859467 197384520240 75 NB (by decide +kernel) rfl (by decide)))

private theorem near16 : Good 2 6866758156783 9874048773777864 43 NB :=
  (chkN_sound [] sk_nil 2 6866758156783 9874048773777864 43 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 191991453521 275075067406464 49 NB :=
  (chkN_sound [] sk_nil 2 191991453521 275075067406464 49 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 11474553041287 16407081624681384 55 NB :=
  (chkN_sound [] sk_nil 2 11474553041287 16407081624681384 55 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 241010548037 343843834258080 61 NB :=
  (chkN_sound [] sk_nil 2 241010548037 343843834258080 61 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 14219622334183 20292516951797688 61 NB :=
  (chkN_sound [] sk_nil 2 14219622334183 20292516951797688 61 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 249180397123 355305295400016 63 NB :=
  (chkN_sound [] sk_nil 2 249180397123 355305295400016 63 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 15200004224503 21679353749971944 63 NB :=
  (chkN_sound [] sk_nil 2 15200004224503 21679353749971944 63 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 20592104621263 29301225409359384 73 NB :=
  (chkN_sound [] sk_nil 2 20592104621263 29301225409359384 73 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 298199491639 424074062251632 75 NB :=
  (chkN_sound [] sk_nil 2 298199491639 424074062251632 75 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 21768562889647 30963137274940104 75 NB :=
  (chkN_sound [] sk_nil 2 21768562889647 30963137274940104 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near26 : Good 3 4084924543 5730730570968 31 NB :=
  (good_split (chkN_sound [(2, 6866758156783, 9874048773777864, 43), (2, 191991453521, 275075067406464, 49), (2, 11474553041287, 16407081624681384, 55), (2, 241010548037, 343843834258080, 61), (2, 14219622334183, 20292516951797688, 61), (2, 249180397123, 355305295400016, 63), (2, 15200004224503, 21679353749971944, 63), (2, 20592104621263, 29301225409359384, 73), (2, 298199491639, 424074062251632, 75), (2, 21768562889647, 30963137274940104, 75)] (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 sk_nil)))))))))) 3 4084924543 5730730570968 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4084924543 5730730570968 75 NB (by decide +kernel) rfl (by decide)))

private theorem near27 : Good 3 3435421540663 4819741794704328 31 NB :=
  (chkN_sound [] sk_nil 3 3435421540663 4819741794704328 31 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 3 150573913 210543488256 33 NB :=
  (chkN_sound [] sk_nil 3 150573913 210543488256 33 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 3 4667791303 6533427619944 33 NB :=
  (chkN_sound [] sk_nil 3 4667791303 6533427619944 33 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 3 144701530393 202542835702272 33 NB :=
  (chkN_sound [] sk_nil 3 144701530393 202542835702272 33 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 3 179717251 250020392304 39 NB :=
  (chkN_sound [] sk_nil 3 179717251 250020392304 39 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 3 246032916619 342527937456480 39 NB :=
  (chkN_sound [] sk_nil 3 246032916619 342527937456480 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near33 : Good 4 4857223 6579484008 19 NB :=
  (good_split (chkN_sound [(3, 111716129, 157907616192, 25), (3, 2569470967, 3638454656424, 25), (3, 59097832241, 83691036581760, 25), (3, 140859467, 197384520240, 31), (3, 4084924543, 5730730570968, 31), (3, 3435421540663, 4819741794704328, 31), (3, 150573913, 210543488256, 33), (3, 4667791303, 6533427619944, 33), (3, 144701530393, 202542835702272, 33), (3, 179717251, 250020392304, 39), (3, 246032916619, 342527937456480, 39)] (sk_cons near4 (sk_cons near6 (sk_cons near8 (sk_cons near15 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 sk_nil))))))))))) 4 4857223 6579484008 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4857223 6579484008 39 NB (by decide +kernel) rfl (by decide)))

private theorem near34 : Good 3 32285961281 45644559506496 25 NB :=
  (chkN_sound [] sk_nil 3 32285961281 45644559506496 25 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 3 40708385963 57055699383120 31 NB :=
  (chkN_sound [] sk_nil 3 40708385963 57055699383120 31 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 3 43515860857 60859412675328 33 NB :=
  (chkN_sound [] sk_nil 3 43515860857 60859412675328 33 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 3 51938285539 72270552551952 39 NB :=
  (chkN_sound [] sk_nil 3 51938285539 72270552551952 39 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 4 1403737447 1901856646104 19 NB :=
  (chkN_sound [(3, 32285961281, 45644559506496, 25), (3, 40708385963, 57055699383120, 31), (3, 43515860857, 60859412675328, 33), (3, 51938285539, 72270552551952, 39)] (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 sk_nil)))) 4 1403737447 1901856646104 19 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 4 405680122183 549636956491848 19 NB :=
  (chkN_sound [] sk_nil 4 405680122183 549636956491848 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near40 : Good 2 63879053987 93055584752280 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 63879053987 93055584752280 43 1487 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 63879053987 93055584752280 1487 NB (by decide +kernel) rfl (by decide)))

private theorem near41 : Good 2 1634026961 2376346911840 45 NB :=
  (chkN_sound [] sk_nil 2 1634026961 2376346911840 45 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 132280182587 191241918518760 61 NB :=
  (chkN_sound [] sk_nil 2 132280182587 191241918518760 61 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 2318038247 3348488830320 63 NB :=
  (chkN_sound [] sk_nil 2 2318038247 3348488830320 63 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 8625420317087 12463075426451040 63 NB :=
  (chkN_sound [] sk_nil 2 8625420317087 12463075426451040 63 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 191561160707 276142312732680 73 NB :=
  (chkN_sound [] sk_nil 2 191561160707 276142312732680 73 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 2774045771 3996583442640 75 NB :=
  (chkN_sound [] sk_nil 2 2774045771 3996583442640 75 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 2 14782889913659 21301789749271200 75 NB :=
  (chkN_sound [] sk_nil 2 14782889913659 21301789749271200 75 NB (by decide +kernel) rfl (by decide))

private theorem near48 : Good 2 3002049533 4320630748800 81 NB :=
  (chkN_sound [] sk_nil 2 3002049533 4320630748800 81 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 18735791135453 26969377134009600 81 NB :=
  (chkN_sound [] sk_nil 2 18735791135453 26969377134009600 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near50 : Good 3 38000627 54007884360 21 NB :=
  (good_split (chkN_sound [(2, 63879053987, 93055584752280, 43), (2, 1634026961, 2376346911840, 45), (2, 132280182587, 191241918518760, 61), (2, 2318038247, 3348488830320, 63), (2, 8625420317087, 12463075426451040, 63), (2, 191561160707, 276142312732680, 73), (2, 2774045771, 3996583442640, 75), (2, 14782889913659, 21301789749271200, 75), (2, 3002049533, 4320630748800, 81), (2, 18735791135453, 26969377134009600, 81)] (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 (sk_cons near47 (sk_cons near48 (sk_cons near49 sk_nil)))))))))) 3 38000627 54007884360 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38000627 54007884360 81 NB (by decide +kernel) rfl (by decide)))

private theorem near51 : Good 3 13718226347 19550854138320 21 NB :=
  (chkN_sound [] sk_nil 3 13718226347 19550854138320 21 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 3 260646300593 371468929022298 21 NB :=
  (chkN_sound [] sk_nil 3 260646300593 371468929022298 21 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 3 559691234753 790030032812298 25 NB :=
  (chkN_sound [] sk_nil 3 559691234753 790030032812298 25 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 3 62001023 86412614976 33 NB :=
  (chkN_sound [] sk_nil 3 62001023 86412614976 33 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 4 2000033 2700394218 19 NB :=
  (chkN_sound [(3, 38000627, 54007884360, 21), (3, 13718226347, 19550854138320, 21), (3, 260646300593, 371468929022298, 21), (3, 559691234753, 790030032812298, 25), (3, 62001023, 86412614976, 33)] (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 sk_nil))))) 4 2000033 2700394218 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near56 : Good 2 30362500973 44214454662720 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 30362500973 44214454662720 49 1205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30362500973 44214454662720 1205 NB (by decide +kernel) rfl (by decide)))

private theorem near57 : Good 2 1427037545731 2079000503619980 49 NB :=
  (chkN_sound [] sk_nil 2 1427037545731 2079000503619980 49 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 1814643941131 2637207993736820 55 NB :=
  (chkN_sound [] sk_nil 2 1814643941131 2637207993736820 55 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 39406650199 57110337272680 63 NB :=
  (chkN_sound [] sk_nil 2 39406650199 57110337272680 63 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 2403805662139 3484651708105620 63 NB :=
  (chkN_sound [] sk_nil 2 2403805662139 3484651708105620 63 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 45866756789 66321681994080 73 NB :=
  (chkN_sound [] sk_nil 2 45866756789 66321681994080 73 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 3256539732019 4709760556051820 73 NB :=
  (chkN_sound [] sk_nil 2 3256539732019 4709760556051820 73 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 47158778107 68163950938360 75 NB :=
  (chkN_sound [] sk_nil 2 47158778107 68163950938360 75 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 3442590801811 4976889552972420 75 NB :=
  (chkN_sound [] sk_nil 2 3442590801811 4976889552972420 75 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 51034842061 73690757771200 81 NB :=
  (chkN_sound [] sk_nil 2 51034842061 73690757771200 81 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 70415161831 101324791935400 111 NB :=
  (chkN_sound [] sk_nil 2 70415161831 101324791935400 111 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 82043353693 117905212433920 129 NB :=
  (chkN_sound [] sk_nil 2 82043353693 117905212433920 129 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 10419505919011 14974883113579980 129 NB :=
  (chkN_sound [] sk_nil 2 10419505919011 14974883113579980 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near69 : Good 3 646010659 921134472140 21 NB :=
  (good_split (chkN_sound [(2, 30362500973, 44214454662720, 49), (2, 1427037545731, 2079000503619980, 49), (2, 1814643941131, 2637207993736820, 55), (2, 39406650199, 57110337272680, 63), (2, 2403805662139, 3484651708105620, 63), (2, 45866756789, 66321681994080, 73), (2, 3256539732019, 4709760556051820, 73), (2, 47158778107, 68163950938360, 75), (2, 3442590801811, 4976889552972420, 75), (2, 51034842061, 73690757771200, 81)] (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 sk_nil)))))))))) 3 646010659 921134472140 21 81 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 70415161831, 101324791935400, 111), (2, 82043353693, 117905212433920, 129), (2, 10419505919011, 14974883113579980, 129)] (sk_cons near66 (sk_cons near67 (sk_cons near68 sk_nil))) 3 646010659 921134472140 81 131 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 646010659 921134472140 131 NB (by decide +kernel) rfl (by decide))))

private theorem near70 : Good 2 724177948739 1052856701656020 61 NB :=
  (chkN_sound [] sk_nil 2 724177948739 1052856701656020 61 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 748726353781 1087951925044554 63 NB :=
  (chkN_sound [] sk_nil 2 748726353781 1087951925044554 63 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 1264242859663 1824951616203768 105 NB :=
  (chkN_sound [] sk_nil 2 1264242859663 1824951616203768 105 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 1337888074789 1930237286369370 111 NB :=
  (chkN_sound [] sk_nil 2 1337888074789 1930237286369370 111 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 1706114150419 2456665637197380 141 NB :=
  (chkN_sound [] sk_nil 2 1706114150419 2456665637197380 141 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 3 12274202521 17547611694267 21 NB :=
  (chkN_sound [(2, 724177948739, 1052856701656020, 61), (2, 748726353781, 1087951925044554, 63), (2, 1264242859663, 1824951616203768, 105), (2, 1337888074789, 1930237286369370, 111), (2, 1706114150419, 2456665637197380, 141)] (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 sk_nil))))) 3 12274202521 17547611694267 21 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 19356417375617 28009857028833120 85 NB :=
  (chkN_sound [] sk_nil 2 19356417375617 28009857028833120 85 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 20755676463011 30010561102321200 91 NB :=
  (chkN_sound [] sk_nil 2 20755676463011 30010561102321200 91 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 24020614333597 34678870607126720 105 NB :=
  (chkN_sound [] sk_nil 2 24020614333597 34678870607126720 105 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 25419873420991 36679574680614800 111 NB :=
  (chkN_sound [] sk_nil 2 25419873420991 36679574680614800 111 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 29617650683173 42681686901079040 129 NB :=
  (chkN_sound [] sk_nil 2 29617650683173 42681686901079040 129 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 30550490074769 44015489616737760 133 NB :=
  (chkN_sound [] sk_nil 2 30550490074769 44015489616737760 133 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 31949749162163 46016193690225840 139 NB :=
  (chkN_sound [] sk_nil 2 31949749162163 46016193690225840 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near83 : Good 3 233209847899 333450678914680 21 NB :=
  (good_split (chkN_sound [(2, 19356417375617, 28009857028833120, 85), (2, 20755676463011, 30010561102321200, 91), (2, 24020614333597, 34678870607126720, 105), (2, 25419873420991, 36679574680614800, 111), (2, 29617650683173, 42681686901079040, 129), (2, 30550490074769, 44015489616737760, 133), (2, 31949749162163, 46016193690225840, 139)] (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 sk_nil))))))) 3 233209847899 333450678914680 21 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 233209847899 333450678914680 139 NB (by decide +kernel) rfl (by decide)))

private theorem near84 : Good 2 28934477411 42003731929584 39 NB :=
  (chkN_sound [] sk_nil 2 28934477411 42003731929584 39 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 62175499878821 89976415238635200 45 NB :=
  (chkN_sound [] sk_nil 2 62175499878821 89976415238635200 45 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 36754606441 53057345595264 49 NB :=
  (chkN_sound [] sk_nil 2 36754606441 53057345595264 49 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 1727466502727 2494800604343976 49 NB :=
  (chkN_sound [] sk_nil 2 1727466502727 2494800604343976 49 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 2196674244527 3164649592484184 55 NB :=
  (chkN_sound [] sk_nil 2 2196674244527 3164649592484184 55 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 46138761277 66321681994080 61 NB :=
  (chkN_sound [] sk_nil 2 46138761277 66321681994080 61 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 2722186915343 3914084599017288 61 NB :=
  (chkN_sound [] sk_nil 2 2722186915343 3914084599017288 61 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 47702787083 68532404727216 63 NB :=
  (chkN_sound [] sk_nil 2 47702787083 68532404727216 63 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 2909870012063 4181582049726744 63 NB :=
  (chkN_sound [] sk_nil 2 2909870012063 4181582049726744 63 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 177502070735843 255077610394697952 63 NB :=
  (chkN_sound [] sk_nil 2 177502070735843 255077610394697952 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near94 : Good 3 782012903 1105361366568 25 NB :=
  (good_split (chkN_sound [(2, 28934477411, 42003731929584, 39), (2, 62175499878821, 89976415238635200, 45), (2, 36754606441, 53057345595264, 49), (2, 1727466502727, 2494800604343976, 49), (2, 2196674244527, 3164649592484184, 55), (2, 46138761277, 66321681994080, 61), (2, 2722186915343, 3914084599017288, 61), (2, 47702787083, 68532404727216, 63), (2, 2909870012063, 4181582049726744, 63), (2, 177502070735843, 255077610394697952, 63)] (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 sk_nil)))))))))) 3 782012903 1105361366568 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 782012903 1105361366568 63 NB (by decide +kernel) rfl (by decide)))

private theorem near95 : Good 2 665492980453 967835989877498 39 NB :=
  (chkN_sound [] sk_nil 2 665492980453 967835989877498 39 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 62610299052889 90187032635690011 61 NB :=
  (chkN_sound [] sk_nil 2 62610299052889 90187032635690011 61 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 1097164102909 1579100825589602 63 NB :=
  (chkN_sound [] sk_nil 2 1097164102909 1579100825589602 63 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 90668922012529 130224879374832823 73 NB :=
  (chkN_sound [] sk_nil 2 90668922012529 130224879374832823 73 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 1312999664137 1884733243445654 75 NB :=
  (chkN_sound [] sk_nil 2 1312999664137 1884733243445654 75 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 95848975482001 137610996139687413 75 NB :=
  (chkN_sound [] sk_nil 2 95848975482001 137610996139687413 75 NB (by decide +kernel) rfl (by decide))

private theorem near101 : Good 2 123907598441641 177597904142520883 85 NB :=
  (chkN_sound [] sk_nil 2 123907598441641 177597904142520883 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near102 : Good 3 17986296769 25469368154671 25 NB :=
  (good_split (chkN_sound [(2, 665492980453, 967835989877498, 39), (2, 62610299052889, 90187032635690011, 61), (2, 1097164102909, 1579100825589602, 63), (2, 90668922012529, 130224879374832823, 73), (2, 1312999664137, 1884733243445654, 75), (2, 95848975482001, 137610996139687413, 75), (2, 123907598441641, 177597904142520883, 85)] (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 (sk_cons near101 sk_nil))))))) 3 17986296769 25469368154671 25 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17986296769 25469368154671 87 NB (by decide +kernel) rfl (by decide)))

private theorem near103 : Good 3 413684825687 585841524281040 25 NB :=
  (chkN_sound [] sk_nil 3 413684825687 585841524281040 25 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 1948878155959 2789932089217632 45 NB :=
  (chkN_sound [] sk_nil 2 1948878155959 2789932089217632 45 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 83801760706237 119968553651513600 45 NB :=
  (chkN_sound [] sk_nil 2 83801760706237 119968553651513600 45 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 49538817377 70743127460352 49 NB :=
  (chkN_sound [] sk_nil 2 49538817377 70743127460352 49 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 2328324416719 3326400805791968 49 NB :=
  (chkN_sound [] sk_nil 2 2328324416719 3326400805791968 49 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 2960734851319 4219532789978912 55 NB :=
  (chkN_sound [] sk_nil 2 2960734851319 4219532789978912 55 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 62187026069 88428909325440 61 NB :=
  (chkN_sound [] sk_nil 2 62187026069 88428909325440 61 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 3669034538071 5218779465356384 61 NB :=
  (chkN_sound [] sk_nil 2 3669034538071 5218779465356384 61 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 3921998711911 5575442732968992 63 NB :=
  (chkN_sound [] sk_nil 2 3921998711911 5575442732968992 63 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 3 1054017391 1473815155424 33 NB :=
  (chkN_sound [(2, 1948878155959, 2789932089217632, 45), (2, 83801760706237, 119968553651513600, 45), (2, 49538817377, 70743127460352, 49), (2, 2328324416719, 3326400805791968, 49), (2, 2960734851319, 4219532789978912, 55), (2, 62187026069, 88428909325440, 61), (2, 3669034538071, 5218779465356384, 61), (2, 3921998711911, 5575442732968992, 63)] (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 (sk_cons near111 sk_nil)))))))) 3 1054017391 1473815155424 33 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 3 32674539121 45734326541751 33 NB :=
  (chkN_sound [] sk_nil 3 32674539121 45734326541751 33 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 3 1258020757 1750155497066 39 NB :=
  (chkN_sound [] sk_nil 3 1258020757 1750155497066 39 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 3 57154943041 79355734774861 43 NB :=
  (chkN_sound [] sk_nil 3 57154943041 79355734774861 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 4 34000561 46056723607 19 NB :=
  (good_split (chkN_sound [(3, 646010659, 921134472140, 21), (3, 12274202521, 17547611694267, 21), (3, 233209847899, 333450678914680, 21), (3, 782012903, 1105361366568, 25), (3, 17986296769, 25469368154671, 25), (3, 413684825687, 585841524281040, 25), (3, 1054017391, 1473815155424, 33), (3, 32674539121, 45734326541751, 33), (3, 1258020757, 1750155497066, 39), (3, 57154943041, 79355734774861, 43)] (sk_cons near69 (sk_cons near75 (sk_cons near83 (sk_cons near94 (sk_cons near102 (sk_cons near103 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 sk_nil)))))))))) 4 34000561 46056723607 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 34000561 46056723607 43 NB (by decide +kernel) rfl (by decide)))

private theorem near117 : Good 3 10982181203 15662286464400 21 NB :=
  (chkN_sound [] sk_nil 3 10982181203 15662286464400 21 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 4 578009537 783114323220 19 NB :=
  (chkN_sound [(3, 10982181203, 15662286464400, 21)] (sk_cons near117 sk_nil) 4 578009537 783114323220 19 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 13255492712021 19170854663963040 73 NB :=
  (chkN_sound [] sk_nil 2 13255492712021 19170854663963040 73 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 13628886872923 19703378404628680 75 NB :=
  (chkN_sound [] sk_nil 2 13628886872923 19703378404628680 75 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 14749069355629 21300949626625600 81 NB :=
  (chkN_sound [] sk_nil 2 14749069355629 21300949626625600 81 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 15495857677433 22365997107956880 85 NB :=
  (chkN_sound [] sk_nil 2 15495857677433 22365997107956880 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near123 : Good 3 186697080451 266261870332820 21 NB :=
  (good_split (chkN_sound [(2, 13255492712021, 19170854663963040, 73), (2, 13628886872923, 19703378404628680, 75), (2, 14749069355629, 21300949626625600, 81), (2, 15495857677433, 22365997107956880, 85)] (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 sk_nil)))) 3 186697080451 266261870332820 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 186697080451 266261870332820 91 NB (by decide +kernel) rfl (by decide)))

private theorem near124 : Good 2 16498126214591 23644054085554416 75 NB :=
  (chkN_sound [] sk_nil 2 16498126214591 23644054085554416 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near125 : Good 3 226001728967 319514244399384 25 NB :=
  (good_split (chkN_sound [(2, 16498126214591, 23644054085554416, 75)] (sk_cons near124 sk_nil) 3 226001728967 319514244399384 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 226001728967 319514244399384 85 NB (by decide +kernel) rfl (by decide)))

private theorem near126 : Good 4 9826162129 13313093516641 19 NB :=
  (chkN_sound [(3, 186697080451, 266261870332820, 21), (3, 226001728967, 319514244399384, 25)] (sk_cons near123 (sk_cons near125 sk_nil)) 4 9826162129 13313093516641 19 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 4 2839760855281 3847486726703467 19 NB :=
  (chkN_sound [] sk_nil 4 2839760855281 3847486726703467 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near128 : Good 2 447153377909 651389771232000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 447153377909 651389771232000 43 1487 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 447153377909 651389771232000 1487 NB (by decide +kernel) rfl (by decide)))

private theorem near129 : Good 2 11438188727 16634445696000 45 NB :=
  (chkN_sound [] sk_nil 2 11438188727 16634445696000 45 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 19418320397 27976113216000 75 NB :=
  (chkN_sound [] sk_nil 2 19418320397 27976113216000 75 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 103480229395613 149112683441280000 75 NB :=
  (chkN_sound [] sk_nil 2 103480229395613 149112683441280000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near132 : Good 3 266004389 378055584000 21 NB :=
  (good_split (chkN_sound [(2, 447153377909, 651389771232000, 43), (2, 11438188727, 16634445696000, 45), (2, 19418320397, 27976113216000, 75), (2, 103480229395613, 149112683441280000, 75)] (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 sk_nil)))) 3 266004389 378055584000 21 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266004389 378055584000 79 NB (by decide +kernel) rfl (by decide)))

private theorem near133 : Good 3 96027584429 136856121408000 21 NB :=
  (chkN_sound [] sk_nil 3 96027584429 136856121408000 21 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 3 11774194271 16464320683200 31 NB :=
  (chkN_sound [] sk_nil 3 11774194271 16464320683200 31 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 3 709153700843 984078685152000 39 NB :=
  (chkN_sound [] sk_nil 3 709153700843 984078685152000 39 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 3 23534388311 32569488561600 43 NB :=
  (chkN_sound [] sk_nil 3 23534388311 32569488561600 43 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 3 602009933 831722284800 45 NB :=
  (chkN_sound [] sk_nil 3 602009933 831722284800 45 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 4 14000231 18902779200 19 NB :=
  (chkN_sound [(3, 266004389, 378055584000, 21), (3, 96027584429, 136856121408000, 21), (3, 11774194271, 16464320683200, 31), (3, 709153700843, 984078685152000, 39), (3, 23534388311, 32569488561600, 43), (3, 602009933, 831722284800, 45)] (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 sk_nil)))))) 4 14000231 18902779200 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near139 : Good 2 212537506811 309501504768000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 212537506811 309501504768000 49 1195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 212537506811 309501504768000 1195 NB (by decide +kernel) rfl (by decide)))

private theorem near140 : Good 2 275846551393 399772776992000 63 NB :=
  (chkN_sound [] sk_nil 2 275846551393 399772776992000 63 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 16826639634973 24392587344528000 63 NB :=
  (chkN_sound [] sk_nil 2 16826639634973 24392587344528000 63 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 321067297523 464252257152000 73 NB :=
  (chkN_sound [] sk_nil 2 321067297523 464252257152000 73 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 22795778124133 32968358205808000 73 NB :=
  (chkN_sound [] sk_nil 2 22795778124133 32968358205808000 73 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 330111446749 477148153184000 75 NB :=
  (chkN_sound [] sk_nil 2 330111446749 477148153184000 75 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 24098135612677 34838263130448000 75 NB :=
  (chkN_sound [] sk_nil 2 24098135612677 34838263130448000 75 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 357243894427 515835841280000 81 NB :=
  (chkN_sound [] sk_nil 2 357243894427 515835841280000 81 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 375332192879 541627633344000 85 NB :=
  (chkN_sound [] sk_nil 2 375332192879 541627633344000 85 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 402464640557 580315321440000 91 NB :=
  (chkN_sound [] sk_nil 2 402464640557 580315321440000 91 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 35819353009573 51654511556176000 91 NB :=
  (chkN_sound [] sk_nil 2 35819353009573 51654511556176000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near150 : Good 3 4522074613 6447948016000 21 NB :=
  (good_split (chkN_sound [(2, 212537506811, 309501504768000, 49), (2, 275846551393, 399772776992000, 63), (2, 16826639634973, 24392587344528000, 63), (2, 321067297523, 464252257152000, 73), (2, 22795778124133, 32968358205808000, 73), (2, 330111446749, 477148153184000, 75), (2, 24098135612677, 34838263130448000, 75), (2, 357243894427, 515835841280000, 81), (2, 375332192879, 541627633344000, 85), (2, 402464640557, 580315321440000, 91), (2, 35819353009573, 51654511556176000, 91)] (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 sk_nil))))))))))) 3 4522074613 6447948016000 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4522074613 6447948016000 91 NB (by decide +kernel) rfl (by decide)))

private theorem near151 : Good 2 6272117488231 9089672318155200 75 NB :=
  (chkN_sound [] sk_nil 2 6272117488231 9089672318155200 75 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 6787633994113 9826672776384000 81 NB :=
  (chkN_sound [] sk_nil 2 6787633994113 9826672776384000 81 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 9365216523523 13511675067528000 111 NB :=
  (chkN_sound [] sk_nil 2 9365216523523 13511675067528000 111 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 11255443711757 16214010081033600 133 NB :=
  (chkN_sound [] sk_nil 2 11255443711757 16214010081033600 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near155 : Good 3 85919417647 122833409704800 21 NB :=
  (good_split (chkN_sound [(2, 6272117488231, 9089672318155200, 75), (2, 6787633994113, 9826672776384000, 81), (2, 9365216523523, 13511675067528000, 111), (2, 11255443711757, 16214010081033600, 133)] (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 sk_nil)))) 3 85919417647 122833409704800 21 137 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 85919417647 122833409704800 137 NB (by decide +kernel) rfl (by decide)))

private theorem near156 : Good 2 235385883803 340451655244800 45 NB :=
  (chkN_sound [] sk_nil 2 235385883803 340451655244800 45 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 257282245087 371401805721600 49 NB :=
  (chkN_sound [] sk_nil 2 257282245087 371401805721600 49 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 12092265519089 17463622406534400 49 NB :=
  (chkN_sound [] sk_nil 2 12092265519089 17463622406534400 49 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 15376719711689 22152570203769600 55 NB :=
  (chkN_sound [] sk_nil 2 15376719711689 22152570203769600 55 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 322971328939 464252257152000 61 NB :=
  (chkN_sound [] sk_nil 2 322971328939 464252257152000 61 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 19055308407401 27398620709587200 61 NB :=
  (chkN_sound [] sk_nil 2 19055308407401 27398620709587200 61 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 333919509581 479727332390400 63 NB :=
  (chkN_sound [] sk_nil 2 333919509581 479727332390400 63 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 20369090084441 29271104813433600 63 NB :=
  (chkN_sound [] sk_nil 2 20369090084441 29271104813433600 63 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 27594889308161 39562029846969600 73 NB :=
  (chkN_sound [] sk_nil 2 27594889308161 39562029846969600 73 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 399608593433 572577783820800 75 NB :=
  (chkN_sound [] sk_nil 2 399608593433 572577783820800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near166 : Good 3 5474090321 7737537619200 25 NB :=
  (good_split (chkN_sound [(2, 235385883803, 340451655244800, 45), (2, 257282245087, 371401805721600, 49), (2, 12092265519089, 17463622406534400, 49), (2, 15376719711689, 22152570203769600, 55), (2, 322971328939, 464252257152000, 61), (2, 19055308407401, 27398620709587200, 61), (2, 333919509581, 479727332390400, 63), (2, 20369090084441, 29271104813433600, 63), (2, 27594889308161, 39562029846969600, 73), (2, 399608593433, 572577783820800, 75)] (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 sk_nil)))))))))) 3 5474090321 7737537619200 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5474090321 7737537619200 75 NB (by decide +kernel) rfl (by decide)))

private theorem near167 : Good 2 7428340565597 10697145758544000 61 NB :=
  (chkN_sound [] sk_nil 2 7428340565597 10697145758544000 61 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 7680148720363 11053717283828800 63 NB :=
  (chkN_sound [] sk_nil 2 7680148720363 11053717283828800 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near169 : Good 3 125904077383 178285762642400 25 NB :=
  (good_split (chkN_sound [(2, 7428340565597, 10697145758544000, 61), (2, 7680148720363, 11053717283828800, 63)] (sk_cons near167 (sk_cons near168 sk_nil)) 3 125904077383 178285762642400 25 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 125904077383 178285762642400 79 NB (by decide +kernel) rfl (by decide)))

private theorem near170 : Good 2 296790896969 425564569056000 45 NB :=
  (chkN_sound [] sk_nil 2 296790896969 425564569056000 45 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 324399352501 464252257152000 49 NB :=
  (chkN_sound [] sk_nil 2 324399352501 464252257152000 49 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 15246769567547 21829528008168000 49 NB :=
  (chkN_sound [] sk_nil 2 15246769567547 21829528008168000 49 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 19388037897347 27690712754712000 55 NB :=
  (chkN_sound [] sk_nil 2 19388037897347 27690712754712000 55 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 407224719097 580315321440000 61 NB :=
  (chkN_sound [] sk_nil 2 407224719097 580315321440000 61 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 24026258426723 34248275886984000 61 NB :=
  (chkN_sound [] sk_nil 2 24026258426723 34248275886984000 61 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 421028946863 599659165488000 63 NB :=
  (chkN_sound [] sk_nil 2 421028946863 599659165488000 63 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 25682765758643 36588881016792000 63 NB :=
  (chkN_sound [] sk_nil 2 25682765758643 36588881016792000 63 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 34793556084203 49452537308712000 73 NB :=
  (chkN_sound [] sk_nil 2 34793556084203 49452537308712000 73 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 503854313459 715722229776000 75 NB :=
  (chkN_sound [] sk_nil 2 503854313459 715722229776000 75 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 36781364882507 52257394695672000 75 NB :=
  (chkN_sound [] sk_nil 2 36781364882507 52257394695672000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near181 : Good 3 6902113883 9671922024000 31 NB :=
  (good_split (chkN_sound [(2, 296790896969, 425564569056000, 45), (2, 324399352501, 464252257152000, 49), (2, 15246769567547, 21829528008168000, 49), (2, 19388037897347, 27690712754712000, 55), (2, 407224719097, 580315321440000, 61), (2, 24026258426723, 34248275886984000, 61), (2, 421028946863, 599659165488000, 63), (2, 25682765758643, 36588881016792000, 63), (2, 34793556084203, 49452537308712000, 73), (2, 503854313459, 715722229776000, 75), (2, 36781364882507, 52257394695672000, 75)] (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 sk_nil))))))))))) 3 6902113883 9671922024000 31 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 6902113883 9671922024000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near182 : Good 3 200161302607 280808136096800 31 NB :=
  (chkN_sound [] sk_nil 3 200161302607 280808136096800 31 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 435309182483 619003009536000 61 NB :=
  (chkN_sound [] sk_nil 2 435309182483 619003009536000 61 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 25683241766497 36531494279449600 61 NB :=
  (chkN_sound [] sk_nil 2 25683241766497 36531494279449600 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near185 : Good 3 7378121737 10316716825600 33 NB :=
  (good_split (chkN_sound [(2, 435309182483, 619003009536000, 61), (2, 25683241766497, 36531494279449600, 61)] (sk_cons near183 (sk_cons near184 sk_nil)) 3 7378121737 10316716825600 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7378121737 10316716825600 63 NB (by decide +kernel) rfl (by decide)))

private theorem near186 : Good 3 8806145299 12251101230400 39 NB :=
  (chkN_sound [] sk_nil 3 8806145299 12251101230400 39 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 3 9758161007 13540690833600 43 NB :=
  (chkN_sound [] sk_nil 3 9758161007 13540690833600 43 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 3 400084601287 555490721578400 43 NB :=
  (chkN_sound [] sk_nil 3 400084601287 555490721578400 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near189 : Good 4 238003927 322397400800 19 NB :=
  (good_split (chkN_sound [(3, 4522074613, 6447948016000, 21), (3, 85919417647, 122833409704800, 21), (3, 5474090321, 7737537619200, 25), (3, 125904077383, 178285762642400, 25), (3, 6902113883, 9671922024000, 31), (3, 200161302607, 280808136096800, 31), (3, 7378121737, 10316716825600, 33), (3, 8806145299, 12251101230400, 39), (3, 9758161007, 13540690833600, 43), (3, 400084601287, 555490721578400, 43)] (sk_cons near150 (sk_cons near155 (sk_cons near166 (sk_cons near169 (sk_cons near181 (sk_cons near182 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 sk_nil)))))))))) 4 238003927 322397400800 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 238003927 322397400800 43 NB (by decide +kernel) rfl (by decide)))

private theorem near190 : Good 3 76875268421 109636119360000 21 NB :=
  (chkN_sound [] sk_nil 3 76875268421 109636119360000 21 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 4 4046066759 5481805968000 19 NB :=
  (chkN_sound [(3, 76875268421, 109636119360000, 21)] (sk_cons near190 sk_nil) 4 4046066759 5481805968000 19 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 3 1994710912187 2795752548312000 31 NB :=
  (chkN_sound [] sk_nil 3 1994710912187 2795752548312000 31 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 3 2132277181993 2982136051532800 33 NB :=
  (chkN_sound [] sk_nil 3 2132277181993 2982136051532800 33 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 3 2820108531023 3914053567636800 43 NB :=
  (chkN_sound [] sk_nil 3 2820108531023 3914053567636800 43 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 3 3232807340441 4473204077299200 49 NB :=
  (chkN_sound [] sk_nil 3 3232807340441 4473204077299200 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near196 : Good 4 68783134903 93191751610400 19 NB :=
  (good_split (chkN_sound [(3, 1994710912187, 2795752548312000, 31), (3, 2132277181993, 2982136051532800, 33), (3, 2820108531023, 3914053567636800, 43), (3, 3232807340441, 4473204077299200, 49)] (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 sk_nil)))) 4 68783134903 93191751610400 19 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 68783134903 93191751610400 55 NB (by decide +kernel) rfl (by decide)))

private theorem near197 : Good 4 1666027489 2256782141151 19 NB :=
  (chkN_sound [] sk_nil 4 1666027489 2256782141151 19 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 4 481481944321 652342358266713 19 NB :=
  (chkN_sound [] sk_nil 4 481481944321 652342358266713 19 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 560471247623 815087977608960 45 NB :=
  (chkN_sound [] sk_nil 2 560471247623 815087977608960 45 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 3 13034215061 18524726763840 21 NB :=
  (chkN_sound [(2, 560471247623, 815087977608960, 45)] (sk_cons near199 sk_nil) 3 13034215061 18524726763840 21 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 4 686011319 926236338192 19 NB :=
  (chkN_sound [(3, 13034215061, 18524726763840, 21)] (sk_cons near200 sk_nil) 4 686011319 926236338192 19 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 16175460890701 23380263478939840 75 NB :=
  (chkN_sound [] sk_nil 2 16175460890701 23380263478939840 75 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 17504950826923 25275960517772800 81 NB :=
  (chkN_sound [] sk_nil 2 17504950826923 25275960517772800 81 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 18391277451071 26539758543661440 85 NB :=
  (chkN_sound [] sk_nil 2 18391277451071 26539758543661440 85 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 19720767387293 28435455582494400 91 NB :=
  (chkN_sound [] sk_nil 2 19720767387293 28435455582494400 91 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 22822910571811 32858748673104640 105 NB :=
  (chkN_sound [] sk_nil 2 22822910571811 32858748673104640 105 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 24152400508033 34754445711937600 111 NB :=
  (chkN_sound [] sk_nil 2 24152400508033 34754445711937600 111 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 29027196940847 41705334854325120 133 NB :=
  (chkN_sound [] sk_nil 2 29027196940847 41705334854325120 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near209 : Good 3 221581656037 315949506472160 21 NB :=
  (good_split (chkN_sound [(2, 16175460890701, 23380263478939840, 75), (2, 17504950826923, 25275960517772800, 81), (2, 18391277451071, 26539758543661440, 85), (2, 19720767387293, 28435455582494400, 91), (2, 22822910571811, 32858748673104640, 105), (2, 24152400508033, 34754445711937600, 111), (2, 29027196940847, 41705334854325120, 133)] (sk_cons near202 (sk_cons near203 (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 sk_nil))))))) 3 221581656037 315949506472160 21 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 221581656037 315949506472160 133 NB (by decide +kernel) rfl (by decide)))

private theorem near210 : Good 3 268230425729 379139407766592 25 NB :=
  (chkN_sound [] sk_nil 3 268230425729 379139407766592 25 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 3 338203580267 473924259708240 31 NB :=
  (chkN_sound [] sk_nil 3 338203580267 473924259708240 31 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 4 11662192423 15797475323608 19 NB :=
  (chkN_sound [(3, 221581656037, 315949506472160, 21), (3, 268230425729, 379139407766592, 25), (3, 338203580267, 473924259708240, 31)] (sk_cons near209 (sk_cons near210 (sk_cons near211 sk_nil))) 4 11662192423 15797475323608 19 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 4 198257271191 268608538075680 19 NB :=
  (chkN_sound [] sk_nil 4 198257271191 268608538075680 19 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 4 3370373610247 4566396604860904 19 NB :=
  (chkN_sound [] sk_nil 4 3370373610247 4566396604860904 19 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 3 91239505427 129673087740360 21 NB :=
  (chkN_sound [] sk_nil 3 91239505427 129673087740360 21 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 4 4802079233 6483654387018 19 NB :=
  (chkN_sound [(3, 91239505427, 129673087740360, 21)] (sk_cons near215 sk_nil) 4 4802079233 6483654387018 19 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 3 2367425061869 3317469828024210 31 NB :=
  (chkN_sound [] sk_nil 3 2367425061869 3317469828024210 31 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 3 3020507837557 4202128448830666 39 NB :=
  (chkN_sound [] sk_nil 3 3020507837557 4202128448830666 39 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 3 3347049225401 4644457759233894 43 NB :=
  (chkN_sound [] sk_nil 3 3347049225401 4644457759233894 43 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 3 3510319919323 4865622414435508 45 NB :=
  (chkN_sound [] sk_nil 3 3510319919323 4865622414435508 45 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 3 3836861307167 5307951724838736 49 NB :=
  (chkN_sound [] sk_nil 3 3836861307167 5307951724838736 49 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 4 81635346961 110582327600807 19 NB :=
  (chkN_sound [(3, 2367425061869, 3317469828024210, 31), (3, 3020507837557, 4202128448830666, 39), (3, 3347049225401, 4644457759233894, 43), (3, 3510319919323, 4865622414435508, 45), (3, 3836861307167, 5307951724838736, 49)] (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 sk_nil))))) 4 81635346961 110582327600807 19 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 4 1387800898337 1880259772235220 19 NB :=
  (chkN_sound [] sk_nil 4 1387800898337 1880259772235220 19 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 4 571447428727 774076293541200 19 NB :=
  (chkN_sound [] sk_nil 4 571447428727 774076293541200 19 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 4 235301882417 317699065121274 19 NB :=
  (chkN_sound [] sk_nil 4 235301882417 317699065121274 19 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 4 4000132001089 5418534055123951 19 NB :=
  (chkN_sound [] sk_nil 4 4000132001089 5418534055123951 19 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 4 1647113176919 2223893455868592 19 NB :=
  (chkN_sound [] sk_nil 4 1647113176919 2223893455868592 19 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 96355514192693 138708161359738080 39 NB :=
  (chkN_sound [] sk_nil 2 96355514192693 138708161359738080 39 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 86424602453 124074113003040 43 NB :=
  (chkN_sound [] sk_nil 2 86424602453 124074113003040 43 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 145279756723493 208571608399634400 43 NB :=
  (chkN_sound [] sk_nil 2 145279756723493 208571608399634400 43 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 2210742359 3168462549120 45 NB :=
  (chkN_sound [] sk_nil 2 2210742359 3168462549120 45 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 95061921437 136315900124640 45 NB :=
  (chkN_sound [] sk_nil 2 95061921437 136315900124640 45 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 4087662621791 5861655715872000 45 NB :=
  (chkN_sound [] sk_nil 2 4087662621791 5861655715872000 45 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 175769492737013 252051267793008480 45 NB :=
  (chkN_sound [] sk_nil 2 175769492737013 252051267793008480 45 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 2416392811 3456504599040 49 NB :=
  (chkN_sound [] sk_nil 2 2416392811 3456504599040 49 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 113570462117 162527726667360 49 NB :=
  (chkN_sound [] sk_nil 2 113570462117 162527726667360 49 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 5337811719499 7638875163878400 49 NB :=
  (chkN_sound [] sk_nil 2 5337811719499 7638875163878400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near238 : Good 3 51412613 72010512480 25 NB :=
  (good_split (chkN_sound [(2, 96355514192693, 138708161359738080, 39), (2, 86424602453, 124074113003040, 43), (2, 145279756723493, 208571608399634400, 43), (2, 2210742359, 3168462549120, 45), (2, 95061921437, 136315900124640, 45), (2, 4087662621791, 5861655715872000, 45), (2, 175769492737013, 252051267793008480, 45), (2, 2416392811, 3456504599040, 49), (2, 113570462117, 162527726667360, 49), (2, 5337811719499, 7638875163878400, 49)] (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 sk_nil)))))))))) 3 51412613 72010512480 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51412613 72010512480 49 NB (by decide +kernel) rfl (by decide)))

private theorem near239 : Good 2 50847074257 73006657902640 45 NB :=
  (chkN_sound [] sk_nil 2 50847074257 73006657902640 45 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 94016240301193 135062317119884000 45 NB :=
  (chkN_sound [] sk_nil 2 94016240301193 135062317119884000 45 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 55577034653 79643626802880 49 NB :=
  (chkN_sound [] sk_nil 2 55577034653 79643626802880 49 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 2612120628691 3744909701960420 49 NB :=
  (chkN_sound [] sk_nil 2 2612120628691 3744909701960420 49 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 122769669548477 176012415234364800 49 NB :=
  (chkN_sound [] sk_nil 2 122769669548477 176012415234364800 49 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 69766915841 99554533503600 61 NB :=
  (chkN_sound [] sk_nil 2 69766915841 99554533503600 61 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 4116248034619 5875376718937460 61 NB :=
  (chkN_sound [] sk_nil 2 4116248034619 5875376718937460 61 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 72131896039 102873017953720 63 NB :=
  (chkN_sound [] sk_nil 2 72131896039 102873017953720 63 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 4400045658379 6276913337401980 63 NB :=
  (chkN_sound [] sk_nil 2 4400045658379 6276913337401980 63 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 268402785161119 382893372823745840 63 NB :=
  (chkN_sound [] sk_nil 2 268402785161119 382893372823745840 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 3 1182490099 1659242225060 25 NB :=
  (good_split (chkN_sound [(2, 50847074257, 73006657902640, 45), (2, 94016240301193, 135062317119884000, 45), (2, 55577034653, 79643626802880, 49), (2, 2612120628691, 3744909701960420, 49), (2, 122769669548477, 176012415234364800, 49), (2, 69766915841, 99554533503600, 61), (2, 4116248034619, 5875376718937460, 61), (2, 72131896039, 102873017953720, 63), (2, 4400045658379, 6276913337401980, 63), (2, 268402785161119, 382893372823745840, 63)] (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 sk_nil)))))))))) 3 1182490099 1659242225060 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1182490099 1659242225060 63 NB (by decide +kernel) rfl (by decide)))

private theorem near250 : Good 2 1604639064343 2289934296864000 61 NB :=
  (chkN_sound [] sk_nil 2 1604639064343 2289934296864000 61 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 94673704796237 135144289086590400 61 NB :=
  (chkN_sound [] sk_nil 2 94673704796237 135144289086590400 61 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 1659033608897 2366265440092800 63 NB :=
  (chkN_sound [] sk_nil 2 1659033608897 2366265440092800 63 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 101201050142717 144380357417275200 63 NB :=
  (chkN_sound [] sk_nil 2 101201050142717 144380357417275200 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near254 : Good 3 27197272277 38165571614400 25 NB :=
  (good_split (chkN_sound [(2, 1604639064343, 2289934296864000, 61), (2, 94673704796237, 135144289086590400, 61), (2, 1659033608897, 2366265440092800, 63), (2, 101201050142717, 144380357417275200, 63)] (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 sk_nil)))) 3 27197272277 38165571614400 25 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27197272277 38165571614400 67 NB (by decide +kernel) rfl (by decide)))

private theorem near255 : Good 3 625537262371 877811147569220 25 NB :=
  (chkN_sound [] sk_nil 3 625537262371 877811147569220 25 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 3 69295261 96014016640 33 NB :=
  (chkN_sound [] sk_nil 3 69295261 96014016640 33 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 3 3060168139 4221616294140 39 NB :=
  (chkN_sound [] sk_nil 3 3060168139 4221616294140 39 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 3 91648571 126018396840 43 NB :=
  (chkN_sound [] sk_nil 3 91648571 126018396840 43 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 3 3757591411 5169754708460 43 NB :=
  (chkN_sound [] sk_nil 3 3757591411 5169754708460 43 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 3 154061247851 211962943484880 43 NB :=
  (chkN_sound [] sk_nil 3 154061247851 211962943484880 43 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 3 6316511161891 8690483683318100 43 NB :=
  (chkN_sound [] sk_nil 3 6316511161891 8690483683318100 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near262 : Good 4 2235331 3000438020 21 NB :=
  (good_split (chkN_sound [(3, 51412613, 72010512480, 25), (3, 1182490099, 1659242225060, 25), (3, 27197272277, 38165571614400, 25), (3, 625537262371, 877811147569220, 25), (3, 69295261, 96014016640, 33), (3, 3060168139, 4221616294140, 39), (3, 91648571, 126018396840, 43), (3, 3757591411, 5169754708460, 43), (3, 154061247851, 211962943484880, 43), (3, 6316511161891, 8690483683318100, 43)] (sk_cons near238 (sk_cons near249 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 sk_nil)))))))))) 4 2235331 3000438020 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2235331 3000438020 43 NB (by decide +kernel) rfl (by decide)))

private theorem near263 : Good 2 65448256349 93282417866592 69 NB :=
  (chkN_sound [] sk_nil 2 65448256349 93282417866592 69 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 71309294231 101513219443056 75 NB :=
  (chkN_sound [] sk_nil 2 71309294231 101513219443056 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near265 : Good 3 976839647 1371800262744 25 NB :=
  (good_split (chkN_sound [(2, 65448256349, 93282417866592, 69), (2, 71309294231, 101513219443056, 75)] (sk_cons near263 (sk_cons near264 sk_nil)) 3 976839647 1371800262744 25 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 976839647 1371800262744 79 NB (by decide +kernel) rfl (by decide)))

private theorem near266 : Good 3 22467311881 31608564387393 25 NB :=
  (chkN_sound [] sk_nil 3 22467311881 31608564387393 25 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 3 1316609959 1829067016992 33 NB :=
  (chkN_sound [] sk_nil 3 1316609959 1829067016992 33 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 4 42471289 57158344281 21 NB :=
  (chkN_sound [(3, 976839647, 1371800262744, 25), (3, 22467311881, 31608564387393, 25), (3, 1316609959, 1829067016992, 33)] (sk_cons near265 (sk_cons near266 (sk_cons near267 sk_nil))) 4 42471289 57158344281 21 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 872317804771 1251254664852480 49 NB :=
  (chkN_sound [] sk_nil 2 872317804771 1251254664852480 49 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 40998936824237 58835037053584320 49 NB :=
  (chkN_sound [] sk_nil 2 40998936824237 58835037053584320 49 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 52134908800037 74632127197346880 55 NB :=
  (chkN_sound [] sk_nil 2 52134908800037 74632127197346880 55 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 64607197412933 92306099338388160 61 NB :=
  (chkN_sound [] sk_nil 2 64607197412933 92306099338388160 61 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 1132157150873 1616203942101120 63 NB :=
  (chkN_sound [] sk_nil 2 1132157150873 1616203942101120 63 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 69061586203253 98614508273686080 63 NB :=
  (chkN_sound [] sk_nil 2 69061586203253 98614508273686080 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near275 : Good 3 18559953293 26067805517760 25 NB :=
  (good_split (chkN_sound [(2, 872317804771, 1251254664852480, 49), (2, 40998936824237, 58835037053584320, 49), (2, 52134908800037, 74632127197346880, 55), (2, 64607197412933, 92306099338388160, 61), (2, 1132157150873, 1616203942101120, 63), (2, 69061586203253, 98614508273686080, 63)] (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil)))))) 3 18559953293 26067805517760 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 18559953293 26067805517760 63 NB (by decide +kernel) rfl (by decide)))

private theorem near276 : Good 3 426878925739 600645685471720 25 NB :=
  (chkN_sound [] sk_nil 3 426878925739 600645685471720 25 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 3 25015589221 34757074023680 33 NB :=
  (chkN_sound [] sk_nil 3 25015589221 34757074023680 33 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 4 806954491 1086158563240 21 NB :=
  (chkN_sound [(3, 18559953293, 26067805517760, 25), (3, 426878925739, 600645685471720, 25), (3, 25015589221, 34757074023680, 33)] (sk_cons near275 (sk_cons near276 (sk_cons near277 sk_nil))) 4 806954491 1086158563240 21 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 3 352639112567 495291905363064 25 NB :=
  (chkN_sound [] sk_nil 3 352639112567 495291905363064 25 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 4 15332135329 20637162723461 21 NB :=
  (chkN_sound [(3, 352639112567, 495291905363064, 25)] (sk_cons near279 sk_nil) 4 15332135329 20637162723461 21 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 4 5534900853769 7450018743607441 21 NB :=
  (chkN_sound [] sk_nil 4 5534900853769 7450018743607441 21 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 11156537021 16130371584000 33 NB :=
  (chkN_sound [] sk_nil 2 11156537021 16130371584000 33 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 345852647651 500545593216000 33 NB :=
  (chkN_sound [] sk_nil 2 345852647651 500545593216000 33 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 10721432077181 15517417463808000 33 NB :=
  (chkN_sound [] sk_nil 2 10721432077181 15517417463808000 33 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 21233409169 30244446720000 61 NB :=
  (chkN_sound [] sk_nil 2 21233409169 30244446720000 61 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 1252771140971 1784926430592000 61 NB :=
  (chkN_sound [] sk_nil 2 1252771140971 1784926430592000 61 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 73913497317289 105311163479040000 61 NB :=
  (chkN_sound [] sk_nil 2 73913497317289 105311163479040000 61 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 21953185751 31252594944000 63 NB :=
  (chkN_sound [] sk_nil 2 21953185751 31252594944000 63 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 1339144330811 1906912365696000 63 NB :=
  (chkN_sound [] sk_nil 2 1339144330811 1906912365696000 63 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 81687804179471 116322158381568000 63 NB :=
  (chkN_sound [] sk_nil 2 81687804179471 116322158381568000 63 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 24112515497 34277039616000 69 NB :=
  (chkN_sound [] sk_nil 2 24112515497 34277039616000 69 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 108241082066033 153903907875840000 69 NB :=
  (chkN_sound [] sk_nil 2 108241082066033 153903907875840000 69 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 1814196874931 2577330934656000 73 NB :=
  (chkN_sound [] sk_nil 2 1814196874931 2577330934656000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near294 : Good 3 359888291 504074112000 25 NB :=
  (good_split (chkN_sound [(2, 11156537021, 16130371584000, 33), (2, 345852647651, 500545593216000, 33), (2, 10721432077181, 15517417463808000, 33)] (sk_cons near282 (sk_cons near283 (sk_cons near284 sk_nil))) 3 359888291 504074112000 25 35 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 21233409169, 30244446720000, 61), (2, 1252771140971, 1784926430592000, 61), (2, 73913497317289, 105311163479040000, 61), (2, 21953185751, 31252594944000, 63), (2, 1339144330811, 1906912365696000, 63), (2, 81687804179471, 116322158381568000, 63), (2, 24112515497, 34277039616000, 69), (2, 108241082066033, 153903907875840000, 69), (2, 1814196874931, 2577330934656000, 73)] (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 sk_nil))))))))) 3 359888291 504074112000 35 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359888291 504074112000 73 NB (by decide +kernel) rfl (by decide))))

private theorem near295 : Good 2 256600351483 371670645248000 33 NB :=
  (chkN_sound [] sk_nil 2 256600351483 371670645248000 33 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 246592937775163 357547160728576000 33 NB :=
  (chkN_sound [] sk_nil 2 246592937775163 357547160728576000 33 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 13914360994933 20012141305072000 43 NB :=
  (chkN_sound [] sk_nil 2 13914360994933 20012141305072000 43 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 355929519799 511047137216000 45 NB :=
  (chkN_sound [] sk_nil 2 355929519799 511047137216000 45 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 15304969351357 21986641607952000 45 NB :=
  (chkN_sound [] sk_nil 2 15304969351357 21986641607952000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near300 : Good 3 8277430693 11614707664000 25 NB :=
  (good_split (chkN_sound [(2, 256600351483, 371670645248000, 33), (2, 246592937775163, 357547160728576000, 33), (2, 13914360994933, 20012141305072000, 43), (2, 355929519799, 511047137216000, 45), (2, 15304969351357, 21986641607952000, 45)] (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 sk_nil))))) 3 8277430693 11614707664000 25 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8277430693 11614707664000 47 NB (by decide +kernel) rfl (by decide)))

private theorem near301 : Good 2 11613235262279 16563875320320000 63 NB :=
  (chkN_sound [] sk_nil 2 11613235262279 16563875320320000 63 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 12755520697913 18166830996480000 69 NB :=
  (chkN_sound [] sk_nil 2 12755520697913 18166830996480000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near303 : Good 3 190380905939 267159279360000 25 NB :=
  (good_split (chkN_sound [(2, 11613235262279, 16563875320320000, 63), (2, 12755520697913, 18166830996480000, 69)] (sk_cons near301 (sk_cons near302 sk_nil)) 3 190380905939 267159279360000 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 190380905939 267159279360000 69 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near304 : Good 3 453772193 630092640000 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 453772193 630092640000 31 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 453772193 630092640000 59 NB (by decide +kernel) rfl (by decide)))

private theorem near305 : Good 3 13159393597 18293689648000 31 NB :=
  (chkN_sound [] sk_nil 3 13159393597 18293689648000 31 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 3 485066827 672098816000 33 NB :=
  (chkN_sound [] sk_nil 3 485066827 672098816000 33 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 3 466149220747 646559060992000 33 NB :=
  (chkN_sound [] sk_nil 3 466149220747 646559060992000 33 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 3 26303139877 36188320624000 43 NB :=
  (chkN_sound [] sk_nil 3 26303139877 36188320624000 43 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 3 1078428734957 1483742148672000 43 NB :=
  (chkN_sound [] sk_nil 3 1078428734957 1483742148672000 43 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 3 672834631 924135872000 45 NB :=
  (chkN_sound [] sk_nil 3 672834631 924135872000 45 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 3 28931889133 39758845584000 45 NB :=
  (chkN_sound [] sk_nil 3 28931889133 39758845584000 45 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 3 1244071232719 1709651363200000 45 NB :=
  (chkN_sound [] sk_nil 3 1244071232719 1709651363200000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near313 : Good 4 15647317 21003088000 21 NB :=
  (good_split (chkN_sound [(3, 359888291, 504074112000, 25), (3, 8277430693, 11614707664000, 25), (3, 190380905939, 267159279360000, 25), (3, 453772193, 630092640000, 31), (3, 13159393597, 18293689648000, 31), (3, 485066827, 672098816000, 33), (3, 466149220747, 646559060992000, 33), (3, 26303139877, 36188320624000, 43), (3, 1078428734957, 1483742148672000, 43), (3, 672834631, 924135872000, 45), (3, 28931889133, 39758845584000, 45), (3, 1244071232719, 1709651363200000, 45)] (sk_cons near294 (sk_cons near300 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 sk_nil)))))))))))) 4 15647317 21003088000 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 15647317 21003088000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near314 : Good 2 417110529269 595361933683200 63 NB :=
  (chkN_sound [] sk_nil 2 417110529269 595361933683200 63 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 34469740623689 49098154305196800 73 NB :=
  (chkN_sound [] sk_nil 2 34469740623689 49098154305196800 73 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 499165059617 710593275686400 75 NB :=
  (chkN_sound [] sk_nil 2 499165059617 710593275686400 75 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 3 6837877529 9602611833600 25 NB :=
  (chkN_sound [(2, 417110529269, 595361933683200, 63), (2, 34469740623689, 49098154305196800, 73), (2, 499165059617, 710593275686400, 75)] (sk_cons near314 (sk_cons near315 (sk_cons near316 sk_nil))) 3 6837877529 9602611833600 25 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 3 157271183167 221260180999200 25 NB :=
  (chkN_sound [] sk_nil 3 157271183167 221260180999200 25 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 3 9216269713 12803482444800 33 NB :=
  (chkN_sound [] sk_nil 3 9216269713 12803482444800 33 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 3 8856835194193 12316950111897600 33 NB :=
  (chkN_sound [] sk_nil 3 8856835194193 12316950111897600 33 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 3 499759657663 689387507887200 43 NB :=
  (chkN_sound [] sk_nil 3 499759657663 689387507887200 43 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 3 12783857989 17604788361600 45 NB :=
  (chkN_sound [] sk_nil 3 12783857989 17604788361600 45 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 3 13973054081 19205223667200 49 NB :=
  (chkN_sound [] sk_nil 3 13973054081 19205223667200 49 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 3 656733541807 903045621184800 49 NB :=
  (chkN_sound [] sk_nil 3 656733541807 903045621184800 49 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 4 297299023 400108826400 21 NB :=
  (chkN_sound [(3, 6837877529, 9602611833600, 25), (3, 157271183167, 221260180999200, 25), (3, 9216269713, 12803482444800, 33), (3, 8856835194193, 12316950111897600, 33), (3, 499759657663, 689387507887200, 43), (3, 12783857989, 17604788361600, 45), (3, 13973054081, 19205223667200, 49), (3, 656733541807, 903045621184800, 49)] (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 sk_nil)))))))) 4 297299023 400108826400 21 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 5586545941193 8028892455936000 45 NB :=
  (chkN_sound [] sk_nil 2 5586545941193 8028892455936000 45 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 6106224633397 8758791770112000 49 NB :=
  (chkN_sound [] sk_nil 2 6106224633397 8758791770112000 49 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 7665260710009 10948489712640000 61 NB :=
  (chkN_sound [] sk_nil 2 7665260710009 10948489712640000 61 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 7925100056111 11313439369728000 63 NB :=
  (chkN_sound [] sk_nil 2 7925100056111 11313439369728000 63 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 8704618094417 12408288340992000 69 NB :=
  (chkN_sound [] sk_nil 2 8704618094417 12408288340992000 69 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 9484136132723 13503137312256000 75 NB :=
  (chkN_sound [] sk_nil 2 9484136132723 13503137312256000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 3 129919673051 182474828544000 25 NB :=
  (good_split (chkN_sound [(2, 5586545941193, 8028892455936000, 45), (2, 6106224633397, 8758791770112000, 49), (2, 7665260710009, 10948489712640000, 61), (2, 7925100056111, 11313439369728000, 63), (2, 8704618094417, 12408288340992000, 69), (2, 9484136132723, 13503137312256000, 75)] (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 sk_nil)))))) 3 129919673051 182474828544000 25 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 129919673051 182474828544000 79 NB (by decide +kernel) rfl (by decide)))

private theorem near333 : Good 3 175109124547 243299771392000 33 NB :=
  (chkN_sound [] sk_nil 3 175109124547 243299771392000 33 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 3 5428382860957 7549896031008000 33 NB :=
  (chkN_sound [] sk_nil 3 5428382860957 7549896031008000 33 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 3 7733044887253 10697586823392000 39 NB :=
  (chkN_sound [] sk_nil 3 7733044887253 10697586823392000 39 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 3 231595938917 319330949952000 43 NB :=
  (chkN_sound [] sk_nil 3 231595938917 319330949952000 43 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 3 9495433495597 13100172065888000 43 NB :=
  (chkN_sound [] sk_nil 3 9495433495597 13100172065888000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near338 : Good 4 5648681437 7603117856000 21 NB :=
  (good_split (chkN_sound [(3, 129919673051, 182474828544000, 25), (3, 175109124547, 243299771392000, 33), (3, 5428382860957, 7549896031008000, 33), (3, 7733044887253, 10697586823392000, 39), (3, 231595938917, 319330949952000, 43), (3, 9495433495597, 13100172065888000, 43)] (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 sk_nil)))))) 4 5648681437 7603117856000 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 5648681437 7603117856000 43 NB (by decide +kernel) rfl (by decide)))

private theorem near339 : Good 4 107324947303 144460289418400 21 NB :=
  (chkN_sound [] sk_nil 4 107324947303 144460289418400 21 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 29643638641379 42557472285461760 43 NB :=
  (chkN_sound [] sk_nil 2 29643638641379 42557472285461760 43 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 758284629137 1086783970145280 45 NB :=
  (chkN_sound [] sk_nil 2 758284629137 1086783970145280 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near342 : Good 3 17634526259 24699635685120 25 NB :=
  (good_split (chkN_sound [(2, 29643638641379, 42557472285461760, 43), (2, 758284629137, 1086783970145280, 45)] (sk_cons near340 (sk_cons near341 sk_nil)) 3 17634526259 24699635685120 25 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 17634526259 24699635685120 47 NB (by decide +kernel) rfl (by decide)))

private theorem near343 : Good 3 405594103957 569120772244640 25 NB :=
  (chkN_sound [] sk_nil 3 405594103957 569120772244640 25 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 3 22234837457 30874544606400 31 NB :=
  (chkN_sound [] sk_nil 3 22234837457 30874544606400 31 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 4 766718533 1029151486880 21 NB :=
  (chkN_sound [(3, 17634526259, 24699635685120, 25), (3, 405594103957, 569120772244640, 25), (3, 22234837457, 30874544606400, 31)] (sk_cons near342 (sk_cons near343 (sk_cons near344 sk_nil))) 4 766718533 1029151486880 21 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 4 14567652127 19605335825064 21 NB :=
  (chkN_sound [] sk_nil 4 14567652127 19605335825064 21 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 4 276785390413 372552838250560 21 NB :=
  (chkN_sound [] sk_nil 4 276785390413 372552838250560 21 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 4 5258922417847 7078555384334984 21 NB :=
  (chkN_sound [] sk_nil 4 5258922417847 7078555384334984 21 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 3 123441683813 172897450320480 25 NB :=
  (chkN_sound [] sk_nil 3 123441683813 172897450320480 25 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 3 4513672003771 6274736634547420 31 NB :=
  (chkN_sound [] sk_nil 3 4513672003771 6274736634547420 31 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 3 166377921661 230529933760640 33 NB :=
  (chkN_sound [] sk_nil 3 166377921661 230529933760640 33 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 4 5367029731 7204060430020 21 NB :=
  (chkN_sound [(3, 123441683813, 172897450320480, 25), (3, 4513672003771, 6274736634547420, 31), (3, 166377921661, 230529933760640, 33)] (sk_cons near349 (sk_cons near350 (sk_cons near351 sk_nil))) 4 5367029731 7204060430020 21 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 4 101973564889 137237351191881 21 NB :=
  (chkN_sound [] sk_nil 4 101973564889 137237351191881 21 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 4 1937497732891 2607869875667240 21 NB :=
  (chkN_sound [] sk_nil 4 1937497732891 2607869875667240 21 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 4 262984456819 352998961245860 21 NB :=
  (chkN_sound [] sk_nil 4 262984456819 352998961245860 21 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 4 4996704679561 6724630211733633 21 NB :=
  (chkN_sound [] sk_nil 4 4996704679561 6724630211733633 21 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 4 1840891197733 2470992728742880 21 NB :=
  (chkN_sound [] sk_nil 4 1840891197733 2470992728742880 21 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 4 386561 514357056 25 NB :=
  (chkN_sound [] sk_nil 4 386561 514357056 25 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 4 8890903 11851643832 25 NB :=
  (chkN_sound [] sk_nil 4 8890903 11851643832 25 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 4 204490769 272609239680 25 NB :=
  (chkN_sound [] sk_nil 4 204490769 272609239680 25 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 4 4703287687 6270033944184 25 NB :=
  (chkN_sound [] sk_nil 4 4703287687 6270033944184 25 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 4 2488039186423 3316848470830392 25 NB :=
  (chkN_sound [] sk_nil 4 2488039186423 3316848470830392 25 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 4 2705927 3600525624 25 NB :=
  (chkN_sound [] sk_nil 4 2705927 3600525624 25 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 4 62236321 82962111253 25 NB :=
  (chkN_sound [] sk_nil 4 62236321 82962111253 25 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 4 1431435383 1908278580720 25 NB :=
  (chkN_sound [] sk_nil 4 1431435383 1908278580720 25 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 4 32923013809 43890557378461 25 NB :=
  (chkN_sound [] sk_nil 4 32923013809 43890557378461 25 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 3 587186159 806518579200 33 NB :=
  (chkN_sound [] sk_nil 3 587186159 806518579200 33 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 3 18202770929 25027279660800 33 NB :=
  (chkN_sound [] sk_nil 3 18202770929 25027279660800 33 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 3 700835093 957740812800 39 NB :=
  (chkN_sound [] sk_nil 3 700835093 957740812800 39 NB (by decide +kernel) rfl (by decide))

private theorem near370 : Good 3 959443242317 1312104913536000 39 NB :=
  (chkN_sound [] sk_nil 3 959443242317 1312104913536000 39 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 3 31840643009 43425984748800 43 NB :=
  (chkN_sound [] sk_nil 3 31840643009 43425984748800 43 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 4 18941489 25203705600 25 NB :=
  (chkN_sound [(3, 587186159, 806518579200, 33), (3, 18202770929, 25027279660800, 33), (3, 700835093, 957740812800, 39), (3, 959443242317, 1312104913536000, 39), (3, 31840643009, 43425984748800, 43)] (sk_cons near367 (sk_cons near368 (sk_cons near369 (sk_cons near370 (sk_cons near371 sk_nil))))) 4 18941489 25203705600 25 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 4 435654247 580735383200 25 NB :=
  (chkN_sound [] sk_nil 4 435654247 580735383200 25 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 4 10020047681 13357963968000 25 NB :=
  (chkN_sound [] sk_nil 4 10020047681 13357963968000 25 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 4 230461096663 307234221418400 25 NB :=
  (chkN_sound [] sk_nil 4 230461096663 307234221418400 25 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 4 1613227676641 2150639869697973 25 NB :=
  (chkN_sound [] sk_nil 4 1613227676641 2150639869697973 25 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 4 928132961 1234981784256 25 NB :=
  (chkN_sound [] sk_nil 4 928132961 1234981784256 25 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 4 21347058103 28456038612232 25 NB :=
  (chkN_sound [] sk_nil 4 21347058103 28456038612232 25 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 4 490982336369 654540345655680 25 NB :=
  (chkN_sound [] sk_nil 4 490982336369 654540345655680 25 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 4 6496930727 8644872516024 25 NB :=
  (chkN_sound [] sk_nil 4 6496930727 8644872516024 25 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 4 149429406721 199192270890053 25 NB :=
  (chkN_sound [] sk_nil 4 149429406721 199192270890053 25 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 4 3436876354583 4581782433492720 25 NB :=
  (chkN_sound [] sk_nil 4 3436876354583 4581782433492720 25 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 4 45478515089 60514107638400 25 NB :=
  (chkN_sound [] sk_nil 4 45478515089 60514107638400 25 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 4 1046005847047 1394345896834800 25 NB :=
  (chkN_sound [] sk_nil 4 1046005847047 1394345896834800 25 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 4 318349605623 423598753495032 25 NB :=
  (chkN_sound [] sk_nil 4 318349605623 423598753495032 25 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 4 2228447239361 2965191274491456 25 NB :=
  (chkN_sound [] sk_nil 4 2228447239361 2965191274491456 25 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 4 487403 642946320 31 NB :=
  (chkN_sound [] sk_nil 4 487403 642946320 31 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 4 14134687 18666874824 31 NB :=
  (chkN_sound [] sk_nil 4 14134687 18666874824 31 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 4 409905923 541360801440 31 NB :=
  (chkN_sound [] sk_nil 4 409905923 541360801440 31 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 4 11887271767 15699484673304 31 NB :=
  (chkN_sound [] sk_nil 4 11887271767 15699484673304 31 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 4 23882747 31504632000 31 NB :=
  (chkN_sound [] sk_nil 4 23882747 31504632000 31 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 4 692599663 914684482400 31 NB :=
  (chkN_sound [] sk_nil 4 692599663 914684482400 31 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 4 20085390227 26526900144000 31 NB :=
  (chkN_sound [] sk_nil 4 20085390227 26526900144000 31 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 4 582476316583 769281154330400 31 NB :=
  (chkN_sound [] sk_nil 4 582476316583 769281154330400 31 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 4 4848197641 6402792328803 31 NB :=
  (chkN_sound [] sk_nil 4 4848197641 6402792328803 31 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 4 1170254603 1543727230320 31 NB :=
  (chkN_sound [] sk_nil 4 1170254603 1543727230320 31 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 4 33937383487 44819547253624 31 NB :=
  (chkN_sound [] sk_nil 4 33937383487 44819547253624 31 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 4 984184121123 1299818327929440 31 NB :=
  (chkN_sound [] sk_nil 4 984184121123 1299818327929440 31 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 4 8191782221 10806090645030 31 NB :=
  (chkN_sound [] sk_nil 4 8191782221 10806090645030 31 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 4 237561684409 313736831727371 31 NB :=
  (chkN_sound [] sk_nil 4 237561684409 313736831727371 31 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 4 57342475547 75642634548000 31 NB :=
  (chkN_sound [] sk_nil 4 57342475547 75642634548000 31 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 4 401397328829 529498441868790 31 NB :=
  (chkN_sound [] sk_nil 4 401397328829 529498441868790 31 NB (by decide +kernel) rfl (by decide))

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
  let s := 1093 * sigmaPE 7 a * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p a b u s : ℕ} (hu : 7 ^ a * p ^ b = u)
    (hs : 1093 * sigmaPE 7 a * sigmaPE p b = s) (hinv : 1291 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j p : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    729 * (7 ^ i * p ^ j) * (p+2) ^ 4 ≤ 729 * (7 ^ a * p ^ b) * (p+2) ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb)))

private lemma seeds17 {a b : ℕ} (ha : 5 ≤ a) (hb : 1 ≤ b)
    (h : 729 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 14 * 17 ^ 1) * (17+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 17) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 5 * 17 ^ 8) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 285719) (s := 385767792) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4857223) (s := 6579484008) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near33 (by decide +kernel)
    · exact seed_of_checks (u := 82572791) (s := 111872659680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1403737447) (s := 1901856646104) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near38 (by decide +kernel)
    · exact seed_of_checks (u := 23863536599) (s := 32331584415312) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 405680122183) (s := 549636956491848) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near39 (by decide +kernel)
    · exact seed_of_checks (u := 6896562077111) (s := 9343828281792960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 6 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2000033) (s := 2700394218) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near55 (by decide +kernel)
    · exact seed_of_checks (u := 34000561) (s := 46056723607) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near116 (by decide +kernel)
    · exact seed_of_checks (u := 578009537) (s := 783114323220) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near118 (by decide +kernel)
    · exact seed_of_checks (u := 9826162129) (s := 13313093516641) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near126 (by decide +kernel)
    · exact seed_of_checks (u := 167044756193) (s := 226322739804798) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2839760855281) (s := 3847486726703467) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near127 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 7 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 14000231) (s := 18902779200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near138 (by decide +kernel)
    · exact seed_of_checks (u := 238003927) (s := 322397400800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near189 (by decide +kernel)
    · exact seed_of_checks (u := 4046066759) (s := 5481805968000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near191 (by decide +kernel)
    · exact seed_of_checks (u := 68783134903) (s := 93191751610400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near196 (by decide +kernel)
    · exact seed_of_checks (u := 1169313293351) (s := 1584260827531200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 8 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 98001617) (s := 132319474074) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1666027489) (s := 2256782141151) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near197 (by decide +kernel)
    · exact seed_of_checks (u := 28322467313) (s := 38372647481460) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 481481944321) (s := 652342358266713) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near198 (by decide +kernel)
    · exact seed_of_checks (u := 8185193053457) (s := 11089827441616014) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 9 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 686011319) (s := 926236338192) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near201 (by decide +kernel)
    · exact seed_of_checks (u := 11662192423) (s := 15797475323608) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near212 (by decide +kernel)
    · exact seed_of_checks (u := 198257271191) (s := 268608538075680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near213 (by decide +kernel)
    · exact seed_of_checks (u := 3370373610247) (s := 4566396604860904) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near214 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 10 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 4802079233) (s := 6483654387018) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near216 (by decide +kernel)
    · exact seed_of_checks (u := 81635346961) (s := 110582327600807) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near222 (by decide +kernel)
    · exact seed_of_checks (u := 1387800898337) (s := 1880259772235220) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near223 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 11 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 33614554631) (s := 45385580728800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 571447428727) (s := 774076293541200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near224 (by decide +kernel)
    · exact seed_of_checks (u := 9714606288359) (s := 13161818411352000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 12 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 235301882417) (s := 317699065121274) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near225 (by decide +kernel)
    · exact seed_of_checks (u := 4000132001089) (s := 5418534055123951) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near226 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 13 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1647113176919) (s := 2223893455868592) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near227 (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 5 ≤ a) (hb : 1 ≤ b)
    (h : 729 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 14 * 19 ^ 1) * (19+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 19) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 5 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 319333) (s := 428630880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6067327) (s := 8165418264) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 115279213) (s := 155164378560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2190305047) (s := 2948144624184) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 41615795893) (s := 56014769291040) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 790700121967) (s := 1064280637961304) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 6 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2235331) (s := 3000438020) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near262 (by decide +kernel)
    · exact seed_of_checks (u := 42471289) (s := 57158344281) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near268 (by decide +kernel)
    · exact seed_of_checks (u := 806954491) (s := 1086158563240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near278 (by decide +kernel)
    · exact seed_of_checks (u := 15332135329) (s := 20637162723461) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near280 (by decide +kernel)
    · exact seed_of_checks (u := 291310571251) (s := 392106241767660) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 5534900853769) (s := 7450018743607441) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near281 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 7 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15647317) (s := 21003088000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near313 (by decide +kernel)
    · exact seed_of_checks (u := 297299023) (s := 400108826400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near325 (by decide +kernel)
    · exact seed_of_checks (u := 5648681437) (s := 7603117856000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near338 (by decide +kernel)
    · exact seed_of_checks (u := 107324947303) (s := 144460289418400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near339 (by decide +kernel)
    · exact seed_of_checks (u := 2039173998757) (s := 2744746549104000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 8 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 109531219) (s := 147021637860) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2081093161) (s := 2800762201233) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 39540770059) (s := 53221832905320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 751274631121) (s := 1011222176282973) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 9 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 766718533) (s := 1029151486880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near345 (by decide +kernel)
    · exact seed_of_checks (u := 14567652127) (s := 19605335825064) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near346 (by decide +kernel)
    · exact seed_of_checks (u := 276785390413) (s := 372552838250560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near347 (by decide +kernel)
    · exact seed_of_checks (u := 5258922417847) (s := 7078555384334984) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near348 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 10 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5367029731) (s := 7204060430020) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near352 (by decide +kernel)
    · exact seed_of_checks (u := 101973564889) (s := 137237351191881) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near353 (by decide +kernel)
    · exact seed_of_checks (u := 1937497732891) (s := 2607869875667240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near354 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 11 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 37569208117) (s := 50428423032000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 713814954223) (s := 960661458759600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 12 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 262984456819) (s := 352998961245860) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near355 (by decide +kernel)
    · exact seed_of_checks (u := 4996704679561) (s := 6724630211733633) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near356 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 13 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1840891197733) (s := 2470992728742880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near357 (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 5 ≤ a) (hb : 1 ≤ b)
    (h : 729 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 14 * 23 ^ 1) * (23+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 23) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 5 * 23 ^ 7) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 386561) (s := 514357056) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near358 (by decide +kernel)
    · exact seed_of_checks (u := 8890903) (s := 11851643832) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near359 (by decide +kernel)
    · exact seed_of_checks (u := 204490769) (s := 272609239680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near360 (by decide +kernel)
    · exact seed_of_checks (u := 4703287687) (s := 6270033944184) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near361 (by decide +kernel)
    · exact seed_of_checks (u := 108175616801) (s := 144210802147776) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2488039186423) (s := 3316848470830392) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near362 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 6 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2705927) (s := 3600525624) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near363 (by decide +kernel)
    · exact seed_of_checks (u := 62236321) (s := 82962111253) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near364 (by decide +kernel)
    · exact seed_of_checks (u := 1431435383) (s := 1908278580720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near365 (by decide +kernel)
    · exact seed_of_checks (u := 32923013809) (s := 43890557378461) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near366 (by decide +kernel)
    · exact seed_of_checks (u := 757229317607) (s := 1009482969726504) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 7 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 18941489) (s := 25203705600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near372 (by decide +kernel)
    · exact seed_of_checks (u := 435654247) (s := 580735383200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near373 (by decide +kernel)
    · exact seed_of_checks (u := 10020047681) (s := 13357963968000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near374 (by decide +kernel)
    · exact seed_of_checks (u := 230461096663) (s := 307234221418400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near375 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 8 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 132590423) (s := 176425965432) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3049579729) (s := 4065148286829) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 70140333767) (s := 93505761678960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1613227676641) (s := 2150639869697973) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near376 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 9 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 928132961) (s := 1234981784256) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near377 (by decide +kernel)
    · exact seed_of_checks (u := 21347058103) (s := 28456038612232) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near378 (by decide +kernel)
    · exact seed_of_checks (u := 490982336369) (s := 654540345655680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near379 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 10 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6496930727) (s := 8644872516024) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near380 (by decide +kernel)
    · exact seed_of_checks (u := 149429406721) (s := 199192270890053) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near381 (by decide +kernel)
    · exact seed_of_checks (u := 3436876354583) (s := 4581782433492720) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near382 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 11 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45478515089) (s := 60514107638400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near383 (by decide +kernel)
    · exact seed_of_checks (u := 1046005847047) (s := 1394345896834800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near384 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 12 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 318349605623) (s := 423598753495032) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near385 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 13 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2228447239361) (s := 2965191274491456) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near386 (by decide +kernel)

private lemma seeds29 {a b : ℕ} (ha : 5 ≤ a) (hb : 1 ≤ b)
    (h : 729 * (7 ^ a * 29 ^ b) * (29+2) ^ 4 < NB) : Seed 29 a b := by
  have hmax : a ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 13 * 29 ^ 1) * (29+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 29) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 5 * 29 ^ 6) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 487403) (s := 642946320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near387 (by decide +kernel)
    · exact seed_of_checks (u := 14134687) (s := 18666874824) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near388 (by decide +kernel)
    · exact seed_of_checks (u := 409905923) (s := 541360801440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near389 (by decide +kernel)
    · exact seed_of_checks (u := 11887271767) (s := 15699484673304) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near390 (by decide +kernel)
    · exact seed_of_checks (u := 344730881243) (s := 455285076957360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 6 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 3411821) (s := 4500657030) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 98942809) (s := 130669075771) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2869341461) (s := 3789553219260) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 83210902369) (s := 109897193380441) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 7 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 23882747) (s := 31504632000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near391 (by decide +kernel)
    · exact seed_of_checks (u := 692599663) (s := 914684482400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near392 (by decide +kernel)
    · exact seed_of_checks (u := 20085390227) (s := 26526900144000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near393 (by decide +kernel)
    · exact seed_of_checks (u := 582476316583) (s := 769281154330400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near394 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 8 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 167179229) (s := 220532456790) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4848197641) (s := 6402792328803) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near395 (by decide +kernel)
    · exact seed_of_checks (u := 140597731589) (s := 185688328617180) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 9 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1170254603) (s := 1543727230320) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near396 (by decide +kernel)
    · exact seed_of_checks (u := 33937383487) (s := 44819547253624) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near397 (by decide +kernel)
    · exact seed_of_checks (u := 984184121123) (s := 1299818327929440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near398 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 10 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 8191782221) (s := 10806090645030) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near399 (by decide +kernel)
    · exact seed_of_checks (u := 237561684409) (s := 313736831727371) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near400 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 11 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 57342475547) (s := 75642634548000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near401 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 729 * (7 ^ 12 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 401397328829) (s := 529498441868790) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near402 (by decide +kernel)

private lemma sig37 (a : ℕ) : ∑ d ∈ (729 * 7 ^ a).divisors, d = 1093 * sigmaPE 7 a := by
  rw [sig_mul_pow (by decide) (by decide), show (729 : ℕ) = 3 ^ 6 by decide,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd250 {a : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 729 * 7 ^ a := by
  rw [show 729 * 7 ^ a = 3 ^ 6 * 7 ^ a by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (35721 * p ^ (k+1)))
    (seeds : ∀ {a b}, 5 ≤ a → 1 ≤ b → 729 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha : 5 ≤ a)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 729 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (729 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (729 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have ha2 : 2 ≤ a := by omega
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h49 : 7 ^ 2 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) ha2
    exact le_trans (by decide : 91 ≤ 7 ^ 2 * 17) (Nat.mul_le_mul h49 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 35721 ∣ 729 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 729 (dvd_mul_of_dvd_left (pow_dvd_pow 7 ha2) _)
  have hcov : Cov (729 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (729 * p ^ b * 7 ^ 2) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 729 * p ^ (j + 1) * 7 ^ 2 = 35721 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 729 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 729) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h45 : 45 ≤ 729 * p ^ b := by
      have : 0 < p ^ b := by positivity
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 2 + j := ⟨a-2, by omega⟩
    rw [show 729 * (7 ^ (2+j) * p ^ b) = 729 * p ^ b * 7 ^ (2+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 729) _) h45 hnd hstart j
  have hsig : ∑ d ∈ (729 * (7 ^ a * p ^ b)).divisors, d = 1093 * sigmaPE 7 a * sigmaPE p b :=
    sig_step hp (nd250 p hp hp17) (sig37 a)
  have small : 729 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 729 * (7 ^ a * p ^ b) * (p+2) ^ 4 =
      729 * (7 ^ a * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hlo.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  obtain ⟨hg,hl⟩ := seeds ha hb small
  exact core_gen (lo := p + 2) (by omega) hu0 hsig hcov hbase
    (fun q hq h => nd_step hq hp (by omega) (nd250 q hq (by omega))) hg hl
    hq1 hq2 hq3 hq4 hlo h12 h23 h34 he1 he2 he3 he4 hn hW hdef

private lemma bound31 {a q0 e0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp0 : q0.Prime) (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (h31 : 31 ≤ q0) (g1 : q0 + 2 ≤ q1) (g2 : q1 + 2 ≤ q2) (g3 : q2 + 2 ≤ q3) (g4 : q3 + 2 ≤ q4)
    (hW : (729 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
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
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 1093 b7) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (1093 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 ≤ (2 * (729 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by
    calc (1093 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 =
          (1093 * (sigmaPE 7 a * (7 - 1))) * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ (1093 * (7 * 7 ^ a)) * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (1093 * 7 * 95041567) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (1458 * 500774400) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (729 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 729 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro atFour atThree xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  have he3 : e3 = 6 := (he3_eq rfl).symm
  subst e3
  change 3 ≤ a at ha
  by_cases h4 : a = 4
  · subst a
    exact atFour [(3,6),(7,4)] ys
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ .nil), hys, hlen⟩ hpair
  by_cases h3 : a = 3
  · subst a
    exact atThree [(3,6),(7,3)] ys
      ⟨.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩ .nil), hys, hlen⟩ hpair
  have ha5 : 5 ≤ a := by omega
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 729 * (7 ^ a * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp31 : 31 ≤ p
  · exact FivePrimes.bound31 hp hq1 hq2 hq3 hq4 hp31 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 ha5 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 ha5 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 ha5 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 ha5 hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
