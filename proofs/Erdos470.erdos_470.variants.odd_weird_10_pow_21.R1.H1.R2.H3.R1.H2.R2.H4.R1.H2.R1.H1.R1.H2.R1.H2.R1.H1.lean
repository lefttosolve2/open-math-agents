import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-
The prefix 693 = 3²·7·11 covers [60,495] by proper divisor sums. Lift
through 11 and 7 by explicit residues, then through the remaining prime
powers with a 6q + 120 condition. Sums of the small divisors have gaps
of length at most two, so a multiple of q plus a sum in the old interval
covers the low range. Check all 122 possible pairs of exponents. Exclude
excesses 2,5,6,26,59 by partial gcd divisibility and final prime windows.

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

private def Ds : List ℕ := [2, 5, 6, 26, 59]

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
  rcases hD with rfl | rfl | rfl | rfl | rfl <;> decide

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
    !(Nat.beq (q % 11) 0)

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
  ∀ t, 60 ≤ t → t + 60 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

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
    (hX : ∀ t, 60 ≤ t → t + 60 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 60 ≤ t → t < 60 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 120 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 60 ≤ t → t + 60 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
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
  have half : ∀ t, 60 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 60 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 60 ≤ x := by
        have h0 : p * 60 = 60 * p := Nat.mul_comm p 60
        have : p * 60 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 60 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 120) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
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
    (hlow : ∀ t, 60 ≤ t → t < 60 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 120 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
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

private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 693 % d = 0 ∧ d < 693) {N : ℕ}
    (hN : 693 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (693 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 693 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 60)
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
  · exact ⟨{1, 3, 9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 9, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{7, 11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 7, 11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{9, 11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{21, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 21, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 9, 11, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{3, 21, 33}, small_sub (by decide) hN hN0, by decide⟩
  · exact ⟨{1, 3, 21, 33}, small_sub (by decide) hN hN0, by decide⟩

/- ### Lift checker: every coverage lift step has room -/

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
  | u, s, (q, e) :: ys => 9 * u + 6 * q + 120 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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

private lemma invBound {u s q e : ℕ} (h : 16 * u ≤ s) : 16 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 16 * (u * q ^ e) = (16 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 16 * u ≤ s → okL u = false →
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

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 9 * u - 120) / 6 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    9 * u + 6 * q + 120 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 9 * u - 120) / 6 < q := by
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
    (hq : q.Prime) (hinv : 16 * u ≤ s)
    (hnext : ∀ u' s', 16 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (9 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 16 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  16 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 16 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 13 ≤ q → 16 * u' ≤ s' → next u' s' (q + 2) = true →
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

private def smallList : List ℕ := [231, 99, 77, 63, 33, 21, 11, 9, 7, 3, 1]

private def covers (L : List ℕ) (n b : ℕ) : Bool :=
  nodupBool L && L.all (fun d => Nat.beq (n % d) 0 && Nat.blt d n) &&
    (subsetSumIvs L).any (fun iv => Nat.ble iv.1 60 && Nat.ble b iv.2)

private lemma covers_sound (L : List ℕ) (n b : ℕ) (h : covers L n b = true) :
    ∀ t, 60 ≤ t → t ≤ b → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  simp only [covers, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs L (nodup_of_nodupBool h1)
  have hsub : L.toFinset ⊆ n.properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp h2 d hd
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero this.1, this.2⟩
  intro t ht1 ht2
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T,hT,hs⟩ := hV iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, hs⟩

private lemma sig9 : ∑ d ∈ Nat.divisors 9, d = 13 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]
  rfl

private lemma sig63 : ∑ d ∈ Nat.divisors 63, d = 104 := by
  rw [show (63 : ℕ) = 9 * 7 ^ 1 by norm_num, sig_mul_pow (by norm_num) (by norm_num), sig9]
  rfl

private lemma base_sum : ∑ d ∈ (693 : ℕ).properDivisors, d = 555 := by
  have h1 := propsum (N := 63 * 11 ^ 1) (by norm_num)
  rw [sig_mul_pow (by norm_num) (by norm_num), sig63] at h1
  have h2 : sigmaPE 11 1 = 12 := rfl
  rw [h2] at h1
  have e : 63 * 11 ^ 1 = 693 := by norm_num
  rw [e] at h1
  generalize ∑ d ∈ (693 : ℕ).properDivisors, d = S at h1 ⊢
  omega

private lemma sub63 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 63) : R ⊆ Nat.divisors 63 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by norm_num⟩

private lemma res11 : ∀ c, c < 11 → ∃ R ⊆ Nat.divisors 63, ∑ d ∈ R, d ≤ 17 ∧ (∑ d ∈ R, d) % 11 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub63 (by decide), by decide⟩
  · exact ⟨{1}, sub63 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub63 (by decide), by decide⟩
  · exact ⟨{3}, sub63 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub63 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub63 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub63 (by decide), by decide⟩
  · exact ⟨{7}, sub63 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub63 (by decide), by decide⟩
  · exact ⟨{9}, sub63 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub63 (by decide), by decide⟩

private lemma cov_base : Cov 693 := by
  intro t h1 h2
  rw [base_sum] at h2
  exact covers_sound smallList 693 495 (by decide +kernel) t h1 (by omega)

private lemma cov11 : ∀ k, Cov (63 * 11 ^ (k + 1))
  | 0 => by
    rw [show 63 * 11 ^ (0 + 1) = 693 by norm_num]
    exact cov_base
  | k + 1 => by
    have hN : 63 * 11 ^ (k + 1 + 1) ≠ 0 := by positivity
    refine cov_lift (k := k + 1) (by norm_num) (by norm_num) (by norm_num) 17 (cov11 k) res11 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,ht⟩ := covers_sound (363 :: 121 :: smallList) (693*11) 677
        (by decide +kernel) t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨11^k, by ring⟩ hN), ht⟩
    · have := propsum_mono (d := 693) (N := 63 * 11 ^ (k + 1)) ⟨11 ^ k, by ring⟩ (by positivity)
      rw [base_sum] at this
      rw [sig63]
      omega

private lemma covM0 {b : ℕ} (hb : 1 ≤ b) : Cov (9 * (7 * 11 ^ b)) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [show 9 * (7 * 11 ^ (k + 1)) = 63 * 11 ^ (k + 1) by ring]
  exact cov11 k
private lemma base_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 693 ∣ 9 * (7 ^ a * 11 ^ b) := by
  exact Nat.mul_dvd_mul_left 9 (Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 ha) (Nat.pow_dvd_pow 11 hb))

private lemma twice_pow {p : ℕ} (h : 2 ≤ p) (e : ℕ) : sigmaPE p e ≤ 2 * p ^ e := by
  have := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 2) h e
  simpa [Nat.mul_comm] using this.le

private lemma sig_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (i j : ℕ) :
    ∑ d ∈ (p ^ i * q ^ j).divisors, d ≤ 4 * (p ^ i * q ^ j) := by
  rw [sig_mul_pow hq (not_dvd_pow hq hp hne.symm), sum_divisors_prime_pow_eq_sigmaPE hp]
  exact (Nat.mul_le_mul (twice_pow hp.two_le i) (twice_pow hq.two_le j)).trans_eq (by ring)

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

private lemma cov7 {b : ℕ} (hb : 1 ≤ b) : ∀ k, Cov (9 * 11 ^ b * 7 ^ (k + 1))
  | 0 => by simpa [mul_assoc, mul_left_comm, mul_comm] using covM0 hb
  | k + 1 => by
    have hn : ¬ 7 ∣ 9 * 11 ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 9) h
      · exact not_dvd_pow (by decide) (by decide) (by decide) h
    have hd : 693 ∣ 9 * 11 ^ b * 7 ^ (k + 1) := by
      rw [show 9 * 11 ^ b * 7 ^ (k + 1) = 9 * (7 ^ (k + 1) * 11 ^ b) by ring]
      exact base_dvd (Nat.succ_pos k) hb
    refine cov_lift (k := k + 1) (by decide) hn (by positivity) 13 (cov7 hb k)
      (residues7 (by positivity) (dvd_mul_right 9 _)) ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,ht⟩ := covers_sound smallList (693*7) 495 (by decide +kernel)
        t h1 (by omega)
      exact ⟨T,hT.trans (prop_mono (by rw [pow_succ, ← mul_assoc]; exact Nat.mul_dvd_mul hd (dvd_refl _))
        (by positivity)), ht⟩
    · have hp := propsum_mono hd (by positivity)
      rw [base_sum] at hp
      have hl := three_le_prop ((by decide : 3 ∣ 693).trans hd) (by positivity)
      have hbnd : 9 * 11 ^ b * 7 ≤ 9 * 11 ^ b * 7 ^ (k+1) := Nat.mul_le_mul_left (9 * 11 ^ b) (pow_ge_self (q := 7) (by decide) (Nat.succ_pos k))
      have hs := sig_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) (by decide) 2 b
      change ∑ d ∈ (9 * 11 ^ b).divisors, d ≤ 4 * (9 * 11 ^ b) at hs
      omega

private lemma approximate (j : ℕ) (h : j ≤ 80) :
    ∃ U ⊆ (693 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 2 := by
  have cert : ∀ i : Fin 81, (subsetSumIvs smallList).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 2)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 2)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs smallList (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ smallList, 693 % d = 0 ∧ d < 693 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 693 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 6*q + 120 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 60 ≤ t) (ht' : t < 60*q + (60 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 60) / q
  have hj : j ≤ 80 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 60 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 60 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 60) q
    have hm := Nat.mod_lt (t - 60) hp.pos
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

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q) (hnd : ¬ q ∣ M) (hd : 693 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 6 * q + 120 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq13 hnd hd hM hcov hbig k
    refine cov_lift hq hnd hM (60 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 60 < q * (60 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 60 q
        have := Nat.mod_lt 60 hq.pos
        omega
      have hhi := Nat.mul_div_le 60 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (60 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 693).trans hd) hM
      have aux : 6 * q * q + 120 * q + 4 * (∑ d ∈ M.properDivisors, d) ≤
          q * (∑ d ∈ M.properDivisors, d) + 4 * (6 * q + 120) := by
        obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 4 ≤ q by omega)
        nlinarith [Nat.mul_le_mul_left x hbig]
      nlinarith [Nat.mul_le_mul_left q h1]

private lemma core_gen {u0 S0 q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hu0 : 77 ≤ u0) (hS0 : ∑ d ∈ (9 * u0).divisors, d = S0)
    (hcov0 : Cov (9 * u0)) (h693 : 693 ∣ 9 * u0)
    (nd0 : ∀ q, q.Prime → 13 ≤ q → ¬ q ∣ 9 * u0)
    (hroot : Good 4 u0 S0 13 NB) (hlift : LG 4 u0 S0 13)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : 13 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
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
  have hdvd1 : 9 * u0 ∣ 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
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
      2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 60
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h693 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 13 [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have hd : ∀ u, 693 ∣ 9 * (u0 * u) := fun u => by rw [← mul_assoc]; exact h693.trans (dvd_mul_right _ _)
  have L1 : 6 * q1 + 120 ≤ ∑ d ∈ (9 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) h693 (by omega) hcov0 L1 e1
  rw [show 9 * u0 * q1 ^ e1 = 9 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 6 * q2 + 120 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (hd _) (by omega) cov1 L2 e2
  rw [show 9 * (u0 * q1 ^ e1) * q2 ^ e2 = 9 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 6 * q3 + 120 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (by rw [mul_assoc u0]; exact hd _) (by omega) cov2 L3 e3
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 6 * q4 + 120 ≤ ∑ d ∈ (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (by rw [mul_assoc u0, mul_assoc u0]; exact hd _) (by omega) cov3 L4 e4
  rw [show 9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (9 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs




/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 6227301773 112090651296 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 25 1745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 1745 3465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 3465 5185 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 5185 6905 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 6905 8625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 8625 10345 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 10345 12065 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 12065 13785 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 13785 15505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 15505 17225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 17225 18945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 18945 20665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 20665 22385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 22385 24105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 24105 25825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 25825 27545 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 27545 29265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 29265 30985 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 30985 32705 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 32705 34425 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 34425 36145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 36145 37865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 37865 39585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 39585 41305 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 41305 43025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 43025 44745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 44745 46465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 46465 48185 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 48185 49905 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 49905 51625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 51625 53345 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 53345 55065 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 55065 56785 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 56785 58505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 58505 60225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 60225 61945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 61945 63665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 63665 65385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 65385 67105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 67105 68825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 68825 70545 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 70545 72265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 72265 73985 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 73985 75705 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 75705 77425 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 77425 79145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 79145 80865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 80865 82585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 82585 84305 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 84305 86025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 86025 87745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 87745 89465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 89465 91185 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 91185 92905 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 92905 94625 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 94625 96345 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 96345 98065 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 98065 99785 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 99785 101505 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 101505 103225 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 103225 104945 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 104945 106665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 106665 108385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 108385 110105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 110105 111825 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 111825 113545 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 113545 115265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 115265 116985 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 116985 118705 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 118705 120425 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 120425 122145 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 122145 123865 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 123865 125585 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 125585 127305 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 127305 129025 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 129025 130745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 6227301773 112090651296 130745 132465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6227301773 112090651296 132465 NB (by decide +kernel) rfl (by decide)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 3294242637917 59295963730848 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 3294242637917 59295963730848 25 1745 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3294242637917 59295963730848 1745 3465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3294242637917 59295963730848 3465 5185 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3294242637917 59295963730848 5185 NB (by decide +kernel) rfl (by decide)))))

private theorem near2 : Good 2 662939123 11794458624 33 NB :=
  (chkN_sound [] sk_nil 2 662939123 11794458624 33 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 19749619413293 351369097321632 33 NB :=
  (chkN_sound [] sk_nil 2 19749619413293 351369097321632 33 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 823361 14559168 39 NB :=
  (chkN_sound [] sk_nil 2 823361 14559168 39 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 1127181209 19946060160 39 NB :=
  (chkN_sound [] sk_nil 2 1127181209 19946060160 39 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 57095109779477 1010328324356832 39 NB :=
  (chkN_sound [] sk_nil 2 57095109779477 1010328324356832 39 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 2112519061840649 37382148001585920 39 NB :=
  (chkN_sound [] sk_nil 2 2112519061840649 37382148001585920 39 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 37407293 660143328 43 NB :=
  (chkN_sound [] sk_nil 2 37407293 660143328 43 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 62881659533 1109717026080 43 NB :=
  (chkN_sound [] sk_nil 2 62881659533 1109717026080 43 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 105704069674973 1865434336932192 43 NB :=
  (chkN_sound [] sk_nil 2 105704069674973 1865434336932192 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near11 : Good 3 22253 383136 19 NB :=
  (good_split (chkN_sound [(2, 6227301773, 112090651296, 25), (2, 3294242637917, 59295963730848, 25), (2, 662939123, 11794458624, 33), (2, 19749619413293, 351369097321632, 33), (2, 823361, 14559168, 39), (2, 1127181209, 19946060160, 39), (2, 57095109779477, 1010328324356832, 39), (2, 2112519061840649, 37382148001585920, 39), (2, 37407293, 660143328, 43), (2, 62881659533, 1109717026080, 43), (2, 105704069674973, 1865434336932192, 43)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 sk_nil))))))))))) 3 22253 383136 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22253 383136 43 NB (by decide +kernel) rfl (by decide)))

private theorem near12 : Good 2 237951329 4208453184 39 NB :=
  (chkN_sound [] sk_nil 2 237951329 4208453184 39 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 325755369401 5765580862080 39 NB :=
  (chkN_sound [] sk_nil 2 325755369401 5765580862080 39 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 10810707677 190820127264 43 NB :=
  (chkN_sound [] sk_nil 2 10810707677 190820127264 43 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 18172799605037 320773285379040 43 NB :=
  (chkN_sound [] sk_nil 2 18172799605037 320773285379040 43 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 21986709230717 387642948502368 45 NB :=
  (chkN_sound [] sk_nil 2 21986709230717 387642948502368 45 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 14206337453 249959969376 49 NB :=
  (chkN_sound [] sk_nil 2 14206337453 249959969376 49 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 22386718277 392161387488 61 NB :=
  (chkN_sound [] sk_nil 2 22386718277 392161387488 61 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 1459741367777 25556828698752 63 NB :=
  (chkN_sound [] sk_nil 2 1459741367777 25556828698752 63 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 89044223434397 1558966661372640 63 NB :=
  (chkN_sound [] sk_nil 2 89044223434397 1558966661372640 63 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 3 6431117 110748768 19 NB :=
  (chkN_sound [(2, 237951329, 4208453184, 39), (2, 325755369401, 5765580862080, 39), (2, 10810707677, 190820127264, 43), (2, 18172799605037, 320773285379040, 43), (2, 21986709230717, 387642948502368, 45), (2, 14206337453, 249959969376, 49), (2, 22386718277, 392161387488, 61), (2, 1459741367777, 25556828698752, 63), (2, 89044223434397, 1558966661372640, 63)] (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil))))))))) 3 6431117 110748768 19 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 5251939085855693 92703544539384480 43 NB :=
  (chkN_sound [] sk_nil 2 5251939085855693 92703544539384480 43 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 6354158967677213 112028890745699616 45 NB :=
  (chkN_sound [] sk_nil 2 6354158967677213 112028890745699616 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 3 1858592813 32006416416 19 NB :=
  (good_split (chkN_sound [(2, 5251939085855693, 92703544539384480, 43), (2, 6354158967677213, 112028890745699616, 45)] (sk_cons near22 (sk_cons near23 sk_nil)) 3 1858592813 32006416416 19 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1858592813 32006416416 47 NB (by decide +kernel) rfl (by decide)))

private theorem near25 : Good 3 537133322957 9249854366688 19 NB :=
  (chkN_sound [] sk_nil 3 537133322957 9249854366688 19 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 45353 798720 33 NB :=
  (chkN_sound [] sk_nil 2 45353 798720 33 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 43584233 768368640 33 NB :=
  (chkN_sound [] sk_nil 2 43584233 768368640 33 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 1298417885303 22890494939520 33 NB :=
  (chkN_sound [] sk_nil 2 1298417885303 22890494939520 33 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 40250954444393 709605343150080 33 NB :=
  (chkN_sound [] sk_nil 2 40250954444393 709605343150080 33 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 3753657736367 65819434811520 39 NB :=
  (chkN_sound [] sk_nil 2 3753657736367 65819434811520 39 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 2459303 43006080 43 NB :=
  (chkN_sound [] sk_nil 2 2459303 43006080 43 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 4134088343 72294268800 43 NB :=
  (chkN_sound [] sk_nil 2 4134088343 72294268800 43 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 6949402504583 121526666901120 43 NB :=
  (chkN_sound [] sk_nil 2 6949402504583 121526666901120 43 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 11681945610204023 204286327061831040 43 NB :=
  (chkN_sound [] sk_nil 2 11681945610204023 204286327061831040 43 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 5001705863 87365016960 45 NB :=
  (chkN_sound [] sk_nil 2 5001705863 87365016960 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 1463 24960 21 NB :=
  (good_split (chkN_sound [(2, 45353, 798720, 33), (2, 43584233, 768368640, 33), (2, 1298417885303, 22890494939520, 33), (2, 40250954444393, 709605343150080, 33), (2, 3753657736367, 65819434811520, 39), (2, 2459303, 43006080, 43), (2, 4134088343, 72294268800, 43), (2, 6949402504583, 121526666901120, 43), (2, 11681945610204023, 204286327061831040, 43), (2, 5001705863, 87365016960, 45)] (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 sk_nil)))))))))) 3 1463 24960 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1463 24960 45 NB (by decide +kernel) rfl (by decide)))

private theorem near37 : Good 2 16372433 289136640 33 NB :=
  (chkN_sound [] sk_nil 2 16372433 289136640 33 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 15733908113 278149447680 33 NB :=
  (chkN_sound [] sk_nil 2 15733908113 278149447680 33 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 14530594554425873 256877134220328960 33 NB :=
  (chkN_sound [] sk_nil 2 14530594554425873 256877134220328960 33 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 1355070442828487 23826635401770240 39 NB :=
  (chkN_sound [] sk_nil 2 1355070442828487 23826635401770240 39 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 887808383 15568200960 43 NB :=
  (chkN_sound [] sk_nil 2 887808383 15568200960 43 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 1492405891823 26170525305600 43 NB :=
  (chkN_sound [] sk_nil 2 1492405891823 26170525305600 43 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 2508734304154463 43992653418205440 43 NB :=
  (chkN_sound [] sk_nil 2 2508734304154463 43992653418205440 43 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 1805615816543 31626136139520 45 NB :=
  (chkN_sound [] sk_nil 2 1805615816543 31626136139520 45 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 1166667887 20393168640 49 NB :=
  (chkN_sound [] sk_nil 2 1166667887 20393168640 49 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 5692967121504047 99513116030365440 49 NB :=
  (chkN_sound [] sk_nil 2 5692967121504047 99513116030365440 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 3 528143 9035520 21 NB :=
  (good_split (chkN_sound [(2, 16372433, 289136640, 33), (2, 15733908113, 278149447680, 33), (2, 14530594554425873, 256877134220328960, 33), (2, 1355070442828487, 23826635401770240, 39), (2, 887808383, 15568200960, 43), (2, 1492405891823, 26170525305600, 43), (2, 2508734304154463, 43992653418205440, 43), (2, 1805615816543, 31626136139520, 45), (2, 1166667887, 20393168640, 49), (2, 5692967121504047, 99513116030365440, 49)] (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 sk_nil)))))))))) 3 528143 9035520 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 528143 9035520 49 NB (by decide +kernel) rfl (by decide)))

private theorem near48 : Good 2 298944254147 5284877924352 33 NB :=
  (chkN_sound [] sk_nil 2 298944254147 5284877924352 33 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 8905848275293277 157441968718765536 33 NB :=
  (chkN_sound [] sk_nil 2 8905848275293277 157441968718765536 33 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 16868359277 295797968544 43 NB :=
  (chkN_sound [] sk_nil 2 16868359277 295797968544 43 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 28355711944637 497243595519840 43 NB :=
  (chkN_sound [] sk_nil 2 28355711944637 497243595519840 43 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 34306700514317 600900954901728 45 NB :=
  (chkN_sound [] sk_nil 2 34306700514317 600900954901728 45 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 22166689853 387473020896 49 NB :=
  (chkN_sound [] sk_nil 2 22166689853 387473020896 49 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 3 10034717 171676128 21 NB :=
  (chkN_sound [(2, 298944254147, 5284877924352, 33), (2, 8905848275293277, 157441968718765536, 33), (2, 16868359277, 295797968544, 43), (2, 28355711944637, 497243595519840, 43), (2, 34306700514317, 600900954901728, 45), (2, 22166689853, 387473020896, 49)] (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 sk_nil)))))) 3 10034717 171676128 21 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 3 3622532837 61975107168 21 NB :=
  (chkN_sound [] sk_nil 3 3622532837 61975107168 21 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 3 21547757 365116128 25 NB :=
  (chkN_sound [] sk_nil 3 21547757 365116128 25 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 3 64757 1087008 31 NB :=
  (chkN_sound [] sk_nil 3 64757 1087008 31 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 3 54460637 914211168 31 NB :=
  (chkN_sound [] sk_nil 3 54460637 914211168 31 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 3 38518973797997 646604220638688 31 NB :=
  (chkN_sound [] sk_nil 3 38518973797997 646604220638688 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near60 : Good 4 77 1248 13 NB :=
  (good_split (chkN_sound [(3, 22253, 383136, 19), (3, 6431117, 110748768, 19), (3, 1858592813, 32006416416, 19), (3, 537133322957, 9249854366688, 19), (3, 1463, 24960, 21), (3, 528143, 9035520, 21), (3, 10034717, 171676128, 21), (3, 3622532837, 61975107168, 21), (3, 21547757, 365116128, 25), (3, 64757, 1087008, 31), (3, 54460637, 914211168, 31), (3, 38518973797997, 646604220638688, 31)] (sk_cons near11 (sk_cons near21 (sk_cons near24 (sk_cons near25 (sk_cons near36 (sk_cons near47 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 (sk_cons near58 (sk_cons near59 sk_nil)))))))))))) 4 77 1248 13 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 77 1248 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near61 : Good 2 2264487533 40712797632 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 2264487533 40712797632 31 1219 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2264487533 40712797632 1219 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near62 : Good 2 1904434015253 34240865086272 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 1904434015253 34240865086272 31 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1904434015253 34240865086272 1389 NB (by decide +kernel) rfl (by decide)))

private theorem near63 : Good 2 83471003 1495762944 33 NB :=
  (chkN_sound [] sk_nil 2 83471003 1495762944 33 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 80215633883 1438923952128 33 NB :=
  (chkN_sound [] sk_nil 2 80215633883 1438923952128 33 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 7608680803493 135385477181760 43 NB :=
  (chkN_sound [] sk_nil 2 7608680803493 135385477181760 43 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 9205508017013 163608467260992 45 NB :=
  (chkN_sound [] sk_nil 2 9205508017013 163608467260992 45 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 5947982117 105498030144 49 NB :=
  (chkN_sound [] sk_nil 2 5947982117 105498030144 49 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 9372985853 165515518272 61 NB :=
  (chkN_sound [] sk_nil 2 9372985853 165515518272 61 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 13573462133 238994872896 73 NB :=
  (chkN_sound [] sk_nil 2 13573462133 238994872896 73 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 196560749 3458951808 75 NB :=
  (chkN_sound [] sk_nil 2 196560749 3458951808 75 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 1047472231421 18436213136640 75 NB :=
  (chkN_sound [] sk_nil 2 1047472231421 18436213136640 75 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 76465472893733 1345843605717312 75 NB :=
  (chkN_sound [] sk_nil 2 76465472893733 1345843605717312 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near73 : Good 3 2692613 46742592 19 NB :=
  (good_split (chkN_sound [(2, 2264487533, 40712797632, 31), (2, 1904434015253, 34240865086272, 31), (2, 83471003, 1495762944, 33), (2, 80215633883, 1438923952128, 33), (2, 7608680803493, 135385477181760, 43), (2, 9205508017013, 163608467260992, 45), (2, 5947982117, 105498030144, 49), (2, 9372985853, 165515518272, 61), (2, 13573462133, 238994872896, 73), (2, 196560749, 3458951808, 75), (2, 1047472231421, 18436213136640, 75), (2, 76465472893733, 1345843605717312, 75)] (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 sk_nil)))))))))))) 3 2692613 46742592 19 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2692613 46742592 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near74 : Good 2 654436897037 11768385585216 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 654436897037 11768385585216 31 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 654436897037 11768385585216 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near75 : Good 2 23182318192187 415933389041664 33 NB :=
  (chkN_sound [] sk_nil 2 23182318192187 415933389041664 33 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 39416399697521 703400865173760 39 NB :=
  (chkN_sound [] sk_nil 2 39416399697521 703400865173760 39 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 1308095628917 23280055526208 43 NB :=
  (chkN_sound [] sk_nil 2 1308095628917 23280055526208 43 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 2198908752209477 39134340816242880 43 NB :=
  (chkN_sound [] sk_nil 2 2198908752209477 39134340816242880 43 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 2660391816916757 47292439717288896 45 NB :=
  (chkN_sound [] sk_nil 2 2660391816916757 47292439717288896 45 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 1718966831813 30495116263872 49 NB :=
  (chkN_sound [] sk_nil 2 1718966831813 30495116263872 49 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 2708792911517 47843689273536 61 NB :=
  (chkN_sound [] sk_nil 2 2708792911517 47843689273536 61 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 3922730556437 69083530995648 73 NB :=
  (chkN_sound [] sk_nil 2 3922730556437 69083530995648 73 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 56806056461 999839877504 75 NB :=
  (chkN_sound [] sk_nil 2 56806056461 999839877504 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near84 : Good 3 778165157 13511349696 19 NB :=
  (good_split (chkN_sound [(2, 654436897037, 11768385585216, 31), (2, 23182318192187, 415933389041664, 33), (2, 39416399697521, 703400865173760, 39), (2, 1308095628917, 23280055526208, 43), (2, 2198908752209477, 39134340816242880, 43), (2, 2660391816916757, 47292439717288896, 45), (2, 1718966831813, 30495116263872, 49), (2, 2708792911517, 47843689273536, 61), (2, 3922730556437, 69083530995648, 73), (2, 56806056461, 999839877504, 75)] (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 sk_nil)))))))))) 3 778165157 13511349696 19 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 778165157 13511349696 75 NB (by decide +kernel) rfl (by decide)))

private theorem near85 : Good 2 8320920023801 148381746504576 39 NB :=
  (chkN_sound [] sk_nil 2 8320920023801 148381746504576 39 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 378039636757013 6727940769141696 43 NB :=
  (chkN_sound [] sk_nil 2 378039636757013 6727940769141696 43 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 782841151428413 13826835904544832 61 NB :=
  (chkN_sound [] sk_nil 2 782841151428413 13826835904544832 61 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 1133669130810293 19965154470470976 73 NB :=
  (chkN_sound [] sk_nil 2 1133669130810293 19965154470470976 73 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 16416950317229 288953927403648 75 NB :=
  (chkN_sound [] sk_nil 2 16416950317229 288953927403648 75 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 17766288699467 312382624220160 81 NB :=
  (chkN_sound [] sk_nil 2 17766288699467 312382624220160 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near91 : Good 3 224889730373 3904782802752 19 NB :=
  (good_split (chkN_sound [(2, 8320920023801, 148381746504576, 39), (2, 378039636757013, 6727940769141696, 43), (2, 782841151428413, 13826835904544832, 61), (2, 1133669130810293, 19965154470470976, 73), (2, 16416950317229, 288953927403648, 75), (2, 17766288699467, 312382624220160, 81)] (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 sk_nil)))))) 3 224889730373 3904782802752 19 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 224889730373 3904782802752 81 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near92 : Good 2 49538293343 890883352320 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 49538293343 890883352320 25 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 49538293343 890883352320 1389 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near93 : Good 2 26205757178447 471277366460160 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 26205757178447 471277366460160 25 1469 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26205757178447 471277366460160 1469 NB (by decide +kernel) rfl (by decide)))

private theorem near94 : Good 2 4870365487771553 86571851864309760 33 NB :=
  (chkN_sound [] sk_nil 2 4870365487771553 86571851864309760 33 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 454192586100407 8029971047005440 39 NB :=
  (chkN_sound [] sk_nil 2 454192586100407 8029971047005440 39 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 297575663 5246741760 43 NB :=
  (chkN_sound [] sk_nil 2 297575663 5246741760 43 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 500224689503 8819900793600 43 NB :=
  (chkN_sound [] sk_nil 2 500224689503 8819900793600 43 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 605206409423 10658532069120 45 NB :=
  (chkN_sound [] sk_nil 2 605206409423 10658532069120 45 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 391043807 6872835840 49 NB :=
  (chkN_sound [] sk_nil 2 391043807 6872835840 49 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 2 1908169035185567 33537569490896640 49 NB :=
  (chkN_sound [] sk_nil 2 1908169035185567 33537569490896640 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near101 : Good 3 177023 3045120 21 NB :=
  (good_split (chkN_sound [(2, 49538293343, 890883352320, 25), (2, 26205757178447, 471277366460160, 25), (2, 4870365487771553, 86571851864309760, 33), (2, 454192586100407, 8029971047005440, 39), (2, 297575663, 5246741760, 43), (2, 500224689503, 8819900793600, 43), (2, 605206409423, 10658532069120, 45), (2, 391043807, 6872835840, 49), (2, 1908169035185567, 33537569490896640, 49)] (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 (sk_cons near100 sk_nil))))))))) 3 177023 3045120 21 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 177023 3045120 53 NB (by decide +kernel) rfl (by decide)))

private theorem near102 : Good 2 180581112910583 3192804087283200 43 NB :=
  (chkN_sound [] sk_nil 2 180581112910583 3192804087283200 43 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 218479513801703 3858388609021440 45 NB :=
  (chkN_sound [] sk_nil 2 218479513801703 3858388609021440 45 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 141166814327 2487966574080 49 NB :=
  (chkN_sound [] sk_nil 2 141166814327 2487966574080 49 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 4281655301 74958673920 69 NB :=
  (chkN_sound [] sk_nil 2 4281655301 74958673920 69 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 19220350646189 336564445900800 69 NB :=
  (chkN_sound [] sk_nil 2 19220350646189 336564445900800 69 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 1287763493294663 22549818977687040 69 NB :=
  (chkN_sound [] sk_nil 2 1287763493294663 22549818977687040 69 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 3 63905303 1102333440 21 NB :=
  (chkN_sound [(2, 180581112910583, 3192804087283200, 43), (2, 218479513801703, 3858388609021440, 45), (2, 141166814327, 2487966574080, 49), (2, 4281655301, 74958673920, 69), (2, 19220350646189, 336564445900800, 69), (2, 1287763493294663, 22549818977687040, 69)] (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 sk_nil)))))) 3 63905303 1102333440 21 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 2682169472213 47271708549312 49 NB :=
  (chkN_sound [] sk_nil 2 2682169472213 47271708549312 49 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 4226632835117 74164430648256 61 NB :=
  (chkN_sound [] sk_nil 2 4226632835117 74164430648256 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 3 1214200757 20944487616 21 NB :=
  (good_split (chkN_sound [(2, 2682169472213, 47271708549312, 49), (2, 4226632835117, 74164430648256, 61)] (sk_cons near109 (sk_cons near110 sk_nil)) 3 1214200757 20944487616 21 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1214200757 20944487616 67 NB (by decide +kernel) rfl (by decide)))

private theorem near112 : Good 3 438326473277 7560963074496 21 NB :=
  (chkN_sound [] sk_nil 3 438326473277 7560963074496 21 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 3 2607278597 44544167616 25 NB :=
  (chkN_sound [] sk_nil 3 2607278597 44544167616 25 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 3 7835597 132614976 31 NB :=
  (chkN_sound [] sk_nil 3 7835597 132614976 31 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 3 6589737077 111533762496 31 NB :=
  (chkN_sound [] sk_nil 3 6589737077 111533762496 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 4 9317 152256 13 NB :=
  (good_split (chkN_sound [(3, 2692613, 46742592, 19), (3, 778165157, 13511349696, 19), (3, 224889730373, 3904782802752, 19), (3, 177023, 3045120, 21), (3, 63905303, 1102333440, 21), (3, 1214200757, 20944487616, 21), (3, 438326473277, 7560963074496, 21), (3, 2607278597, 44544167616, 25), (3, 7835597, 132614976, 31), (3, 6589737077, 111533762496, 31)] (sk_cons near73 (sk_cons near84 (sk_cons near91 (sk_cons near101 (sk_cons near108 (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 sk_nil)))))))))) 4 9317 152256 13 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 9317 152256 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near117 : Good 2 178555003627 3213069382640 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 178555003627 3213069382640 63 1783 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 178555003627 3213069382640 1783 3503 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 178555003627 3213069382640 3503 4443 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 178555003627 3213069382640 4443 5407 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 178555003627 3213069382640 5407 6323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 178555003627 3213069382640 6323 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near118 : Good 2 196117790869 3524011580960 69 NB :=
  (good_split (chkN_sound [] sk_nil 2 196117790869 3524011580960 69 1153 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 196117790869 3524011580960 1153 NB (by decide +kernel) rfl (by decide)))

private theorem near119 : Good 2 14755668414487 264974576668360 73 NB :=
  (chkN_sound [] sk_nil 2 14755668414487 264974576668360 73 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 213680578111 3834953779280 75 NB :=
  (chkN_sound [] sk_nil 2 213680578111 3834953779280 75 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 1443189843168073 25878682692179200 81 NB :=
  (chkN_sound [] sk_nil 2 1443189843168073 25878682692179200 81 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 20165006885023 361366658147560 85 NB :=
  (chkN_sound [] sk_nil 2 20165006885023 361366658147560 85 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 23185806290647 415159658456920 91 NB :=
  (chkN_sound [] sk_nil 2 23185806290647 415159658456920 91 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 29859665442607 533939578215160 103 NB :=
  (chkN_sound [] sk_nil 2 29859665442607 533939578215160 103 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 371745663289 6633433564160 129 NB :=
  (chkN_sound [] sk_nil 2 371745663289 6633433564160 129 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 50232498643327 896187239257960 133 NB :=
  (chkN_sound [] sk_nil 2 50232498643327 896187239257960 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near127 : Good 3 2927131207 51823699720 15 NB :=
  (good_split (chkN_sound [(2, 178555003627, 3213069382640, 63), (2, 196117790869, 3524011580960, 69), (2, 14755668414487, 264974576668360, 73), (2, 213680578111, 3834953779280, 75), (2, 1443189843168073, 25878682692179200, 81), (2, 20165006885023, 361366658147560, 85), (2, 23185806290647, 415159658456920, 91), (2, 29859665442607, 533939578215160, 103), (2, 371745663289, 6633433564160, 129), (2, 50232498643327, 896187239257960, 133)] (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 sk_nil)))))))))) 3 2927131207 51823699720 15 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2927131207 51823699720 133 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near128 : Good 2 30175795612963 543010179496720 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 30175795612963 543010179496720 63 1783 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30175795612963 543010179496720 1783 NB (by decide +kernel) rfl (by decide)))

private theorem near129 : Good 2 33143906656861 595559551706080 69 NB :=
  (chkN_sound [] sk_nil 2 33143906656861 595559551706080 69 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 36112017700759 648108923915440 75 NB :=
  (chkN_sound [] sk_nil 2 36112017700759 648108923915440 75 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 3 494685173983 8758228701560 15 NB :=
  (chkN_sound [(2, 30175795612963, 543010179496720, 63), (2, 33143906656861, 595559551706080, 69), (2, 36112017700759, 648108923915440, 75)] (sk_cons near128 (sk_cons near129 (sk_cons near130 sk_nil))) 3 494685173983 8758228701560 15 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 858943547 15426013200 31 NB :=
  (chkN_sound [] sk_nil 2 858943547 15426013200 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near133 : Good 2 24909362863 447868583240 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 24909362863 447868583240 31 1111 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24909362863 447868583240 1111 1559 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24909362863 447868583240 1559 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near134 : Good 2 722371523027 12988703114400 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 722371523027 12988703114400 31 1403 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 722371523027 12988703114400 1403 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near135 : Good 2 20948774167783 376672904518040 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 20948774167783 376672904518040 31 1263 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 20948774167783 376672904518040 1263 NB (by decide +kernel) rfl (by decide)))

private theorem near136 : Good 2 918181033 16454414080 33 NB :=
  (chkN_sound [] sk_nil 2 918181033 16454414080 33 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 2 28463612023 510601036920 33 NB :=
  (chkN_sound [] sk_nil 2 28463612023 510601036920 33 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 2 882371972713 15829146344960 33 NB :=
  (chkN_sound [] sk_nil 2 882371972713 15829146344960 33 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 83695488838423 1489332725418200 43 NB :=
  (chkN_sound [] sk_nil 2 83695488838423 1489332725418200 43 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 54765055807 973381432920 45 NB :=
  (chkN_sound [] sk_nil 2 54765055807 973381432920 45 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 101260588187143 1799804894288440 45 NB :=
  (chkN_sound [] sk_nil 2 101260588187143 1799804894288440 45 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 110211342703 1945220264520 63 NB :=
  (chkN_sound [] sk_nil 2 110211342703 1945220264520 63 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 6722891904883 118658950336160 63 NB :=
  (chkN_sound [] sk_nil 2 6722891904883 118658950336160 63 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 596850874060903 10518710963034040 69 NB :=
  (chkN_sound [] sk_nil 2 596850874060903 10518710963034040 69 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 149308083463 2629106849720 73 NB :=
  (chkN_sound [] sk_nil 2 149308083463 2629106849720 73 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 2162168239 38050832560 75 NB :=
  (chkN_sound [] sk_nil 2 2162168239 38050832560 75 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 157838281447 2778224977320 75 NB :=
  (chkN_sound [] sk_nil 2 157838281447 2778224977320 75 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 11522194545631 202810937544800 75 NB :=
  (chkN_sound [] sk_nil 2 11522194545631 202810937544800 75 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 2339880697 41136035200 81 NB :=
  (chkN_sound [] sk_nil 2 2339880697 41136035200 81 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 14603195429977 256771131718400 81 NB :=
  (chkN_sound [] sk_nil 2 14603195429977 256771131718400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near151 : Good 3 29618743 514200440 19 NB :=
  (good_split (chkN_sound [(2, 858943547, 15426013200, 31), (2, 24909362863, 447868583240, 31), (2, 722371523027, 12988703114400, 31), (2, 20948774167783, 376672904518040, 31), (2, 918181033, 16454414080, 33), (2, 28463612023, 510601036920, 33), (2, 882371972713, 15829146344960, 33), (2, 83695488838423, 1489332725418200, 43), (2, 54765055807, 973381432920, 45), (2, 101260588187143, 1799804894288440, 45)] (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 sk_nil)))))))))) 3 29618743 514200440 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 110211342703, 1945220264520, 63), (2, 6722891904883, 118658950336160, 63), (2, 596850874060903, 10518710963034040, 69), (2, 149308083463, 2629106849720, 73), (2, 2162168239, 38050832560, 75), (2, 157838281447, 2778224977320, 75), (2, 11522194545631, 202810937544800, 75), (2, 2339880697, 41136035200, 81), (2, 14603195429977, 256771131718400, 81)] (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 sk_nil))))))))) 3 29618743 514200440 45 NB (by decide +kernel) rfl (by decide)))

private theorem near152 : Good 2 248234685083 4459022271600 31 NB :=
  (chkN_sound [] sk_nil 2 248234685083 4459022271600 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near153 : Good 2 7198805867407 129460279952120 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 7198805867407 129460279952120 31 1379 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 7198805867407 129460279952120 1379 2115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7198805867407 129460279952120 2115 NB (by decide +kernel) rfl (by decide))))

private theorem near154 : Good 2 265354318537 4756290423040 33 NB :=
  (chkN_sound [] sk_nil 2 265354318537 4756290423040 33 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 255005500114057 4575551386964480 33 NB :=
  (chkN_sound [] sk_nil 2 255005500114057 4575551386964480 33 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 316713218899 5648094877360 39 NB :=
  (chkN_sound [] sk_nil 2 316713218899 5648094877360 39 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 433580396672731 7737889981983200 39 NB :=
  (chkN_sound [] sk_nil 2 433580396672731 7737889981983200 39 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 14389051918087 256096512465560 43 NB :=
  (chkN_sound [] sk_nil 2 14389051918087 256096512465560 43 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 15827101128223 281364305337960 45 NB :=
  (chkN_sound [] sk_nil 2 15827101128223 281364305337960 45 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 402311386169 7134435634560 49 NB :=
  (chkN_sound [] sk_nil 2 402311386169 7134435634560 49 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 18908635149943 335467108900040 49 NB :=
  (chkN_sound [] sk_nil 2 18908635149943 335467108900040 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near162 : Good 3 8559816727 148634075720 19 NB :=
  (good_split (chkN_sound [(2, 248234685083, 4459022271600, 31), (2, 7198805867407, 129460279952120, 31), (2, 265354318537, 4756290423040, 33), (2, 255005500114057, 4575551386964480, 33), (2, 316713218899, 5648094877360, 39), (2, 433580396672731, 7737889981983200, 39), (2, 14389051918087, 256096512465560, 43), (2, 15827101128223, 281364305337960, 45), (2, 402311386169, 7134435634560, 49), (2, 18908635149943, 335467108900040, 49)] (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 sk_nil)))))))))) 3 8559816727 148634075720 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8559816727 148634075720 49 NB (by decide +kernel) rfl (by decide)))

private theorem near163 : Good 2 71739823988987 1288658340949200 31 NB :=
  (chkN_sound [] sk_nil 2 71739823988987 1288658340949200 31 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 4158436004327143 74011944048515720 43 NB :=
  (chkN_sound [] sk_nil 2 4158436004327143 74011944048515720 43 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 116267990602841 2061853345518720 49 NB :=
  (chkN_sound [] sk_nil 2 116267990602841 2061853345518720 49 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 5464595558333527 96950062517411480 49 NB :=
  (chkN_sound [] sk_nil 2 5464595558333527 96950062517411480 49 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 145953435012077 2577316681898400 61 NB :=
  (chkN_sound [] sk_nil 2 145953435012077 2577316681898400 61 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 8611252665712543 152104639510037240 61 NB :=
  (chkN_sound [] sk_nil 2 8611252665712543 152104639510037240 61 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 150901009080283 2663227237961680 63 NB :=
  (chkN_sound [] sk_nil 2 150901009080283 2663227237961680 63 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 9204961553897263 162499816793694120 63 NB :=
  (chkN_sound [] sk_nil 2 9204961553897263 162499816793694120 63 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 12470360438913223 219630336575775320 73 NB :=
  (chkN_sound [] sk_nil 2 12470360438913223 219630336575775320 73 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 180586453489519 3178690574341360 75 NB :=
  (chkN_sound [] sk_nil 2 180586453489519 3178690574341360 75 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 13182811104734887 232087367204950920 75 NB :=
  (chkN_sound [] sk_nil 2 13182811104734887 232087367204950920 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near174 : Good 3 2473787034103 42955278031640 19 NB :=
  (good_split (chkN_sound [(2, 71739823988987, 1288658340949200, 31), (2, 4158436004327143, 74011944048515720, 43), (2, 116267990602841, 2061853345518720, 49), (2, 5464595558333527, 96950062517411480, 49), (2, 145953435012077, 2577316681898400, 61), (2, 8611252665712543, 152104639510037240, 61), (2, 150901009080283, 2663227237961680, 63), (2, 9204961553897263, 162499816793694120, 63), (2, 12470360438913223, 219630336575775320, 73), (2, 180586453489519, 3178690574341360, 75), (2, 13182811104734887, 232087367204950920, 75)] (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 sk_nil))))))))))) 3 2473787034103 42955278031640 19 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2473787034103 42955278031640 75 NB (by decide +kernel) rfl (by decide)))

private theorem near175 : Good 2 44786819 803961600 25 NB :=
  (chkN_sound [] sk_nil 2 44786819 803961600 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near176 : Good 2 23692227251 426099648000 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 23692227251 426099648000 25 1421 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23692227251 426099648000 1421 2271 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23692227251 426099648000 2271 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near177 : Good 2 544921226773 9800325402400 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 544921226773 9800325402400 25 1421 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 544921226773 9800325402400 1421 2133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 544921226773 9800325402400 2133 NB (by decide +kernel) rfl (by decide))))

private theorem near178 : Good 2 47491553417 846169584000 31 NB :=
  (chkN_sound [] sk_nil 2 47491553417 846169584000 31 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 1377255049093 24538951434400 31 NB :=
  (chkN_sound [] sk_nil 2 1377255049093 24538951434400 31 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 33589873392329177 598480515710688000 31 NB :=
  (chkN_sound [] sk_nil 2 33589873392329177 598480515710688000 31 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 60364843 1071948800 33 NB :=
  (chkN_sound [] sk_nil 2 60364843 1071948800 33 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 1871310133 33263911200 33 NB :=
  (chkN_sound [] sk_nil 2 1871310133 33263911200 33 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 58010614123 1031214745600 33 NB :=
  (chkN_sound [] sk_nil 2 58010614123 1031214745600 33 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 1728194205338293 30720951750080800 33 NB :=
  (chkN_sound [] sk_nil 2 1728194205338293 30720951750080800 33 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 4301481877 75605888800 49 NB :=
  (chkN_sound [] sk_nil 2 4301481877 75605888800 49 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 20989859387041237 368936172575744800 49 NB :=
  (chkN_sound [] sk_nil 2 20989859387041237 368936172575744800 49 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 114887927 2009904000 61 NB :=
  (chkN_sound [] sk_nil 2 114887927 2009904000 61 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 6778387693 118617834400 61 NB :=
  (chkN_sound [] sk_nil 2 6778387693 118617834400 61 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 399924873887 6998485728000 61 NB :=
  (chkN_sound [] sk_nil 2 399924873887 6998485728000 61 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 118782433 2076900800 63 NB :=
  (chkN_sound [] sk_nil 2 118782433 2076900800 63 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 7245728413 126724447200 63 NB :=
  (chkN_sound [] sk_nil 2 7245728413 126724447200 63 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 441989433193 7730224777600 63 NB :=
  (chkN_sound [] sk_nil 2 441989433193 7730224777600 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near193 : Good 3 1947253 33498400 21 NB :=
  (good_split (chkN_sound [(2, 44786819, 803961600, 25), (2, 23692227251, 426099648000, 25), (2, 544921226773, 9800325402400, 25), (2, 47491553417, 846169584000, 31), (2, 1377255049093, 24538951434400, 31), (2, 33589873392329177, 598480515710688000, 31), (2, 60364843, 1071948800, 33), (2, 1871310133, 33263911200, 33), (2, 58010614123, 1031214745600, 33), (2, 1728194205338293, 30720951750080800, 33)] (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 sk_nil)))))))))) 3 1947253 33498400 21 33 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 4301481877, 75605888800, 49), (2, 20989859387041237, 368936172575744800, 49), (2, 114887927, 2009904000, 61), (2, 6778387693, 118617834400, 61), (2, 399924873887, 6998485728000, 61), (2, 118782433, 2076900800, 63), (2, 7245728413, 126724447200, 63), (2, 441989433193, 7730224777600, 63)] (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 sk_nil)))))))) 3 1947253 33498400 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1947253 33498400 63 NB (by decide +kernel) rfl (by decide))))

private theorem near194 : Good 2 104546960106127 1848324978450600 43 NB :=
  (chkN_sound [] sk_nil 2 104546960106127 1848324978450600 43 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 126488139569407 2233634087048520 45 NB :=
  (chkN_sound [] sk_nil 2 126488139569407 2233634087048520 45 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 81728155663 1440292181640 49 NB :=
  (chkN_sound [] sk_nil 2 81728155663 1440292181640 49 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 128789366167 2259669745320 61 NB :=
  (chkN_sound [] sk_nil 2 128789366167 2259669745320 61 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 2256866227 39564960240 63 NB :=
  (chkN_sound [] sk_nil 2 2256866227 39564960240 63 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 8397799230667 147260782013280 63 NB :=
  (chkN_sound [] sk_nil 2 8397799230667 147260782013280 63 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 2478853069 43393827360 69 NB :=
  (chkN_sound [] sk_nil 2 2478853069 43393827360 69 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 11127571426741 194838284846400 69 NB :=
  (chkN_sound [] sk_nil 2 11127571426741 194838284846400 69 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 745547285591647 13054165722853320 69 NB :=
  (chkN_sound [] sk_nil 2 745547285591647 13054165722853320 69 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 3 36997807 638144520 21 NB :=
  (chkN_sound [(2, 104546960106127, 1848324978450600, 43), (2, 126488139569407, 2233634087048520, 45), (2, 81728155663, 1440292181640, 49), (2, 128789366167, 2259669745320, 61), (2, 2256866227, 39564960240, 63), (2, 8397799230667, 147260782013280, 63), (2, 2478853069, 43393827360, 69), (2, 11127571426741, 194838284846400, 69), (2, 745547285591647, 13054165722853320, 69)] (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 sk_nil))))))))) 3 36997807 638144520 21 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 21791708323 388045465600 33 NB :=
  (chkN_sound [] sk_nil 2 21791708323 388045465600 33 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 2 675542958013 12041535854400 33 NB :=
  (chkN_sound [] sk_nil 2 675542958013 12041535854400 33 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 20941831698403 373299737907200 33 NB :=
  (chkN_sound [] sk_nil 2 20941831698403 373299737907200 33 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 1181672957773 20893823038400 43 NB :=
  (chkN_sound [] sk_nil 2 1181672957773 20893823038400 43 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 1986392242016413 35123025837224000 43 NB :=
  (chkN_sound [] sk_nil 2 1986392242016413 35123025837224000 43 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 1299769957717 22955314574400 45 NB :=
  (chkN_sound [] sk_nil 2 1299769957717 22955314574400 45 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 2403274651818733 42444910210580800 45 NB :=
  (chkN_sound [] sk_nil 2 2403274651818733 42444910210580800 45 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 33039041651 582068198400 49 NB :=
  (chkN_sound [] sk_nil 2 33039041651 582068198400 49 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 1552834957597 27369331745600 49 NB :=
  (chkN_sound [] sk_nil 2 1552834957597 27369331745600 49 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 72983243007059 1286370718464000 49 NB :=
  (chkN_sound [] sk_nil 2 72983243007059 1286370718464000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near214 : Good 3 702958333 12126420800 21 NB :=
  (good_split (chkN_sound [(2, 21791708323, 388045465600, 33), (2, 675542958013, 12041535854400, 33), (2, 20941831698403, 373299737907200, 33), (2, 1181672957773, 20893823038400, 43), (2, 1986392242016413, 35123025837224000, 43), (2, 1299769957717, 22955314574400, 45), (2, 2403274651818733, 42444910210580800, 45), (2, 33039041651, 582068198400, 49), (2, 1552834957597, 27369331745600, 49), (2, 72983243007059, 1286370718464000, 49)] (sk_cons near204 (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 sk_nil)))))))))) 3 702958333 12126420800 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 702958333 12126420800 49 NB (by decide +kernel) rfl (by decide)))

private theorem near215 : Good 2 12835316202247 228790844429160 33 NB :=
  (chkN_sound [] sk_nil 2 12835316202247 228790844429160 33 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 397894802269657 7092746580974080 33 NB :=
  (chkN_sound [] sk_nil 2 397894802269657 7092746580974080 33 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 22451786197687 396985523616760 43 NB :=
  (chkN_sound [] sk_nil 2 22451786197687 396985523616760 43 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 24695629196623 436154147537160 45 NB :=
  (chkN_sound [] sk_nil 2 24695629196623 436154147537160 45 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 627741791369 11059376165760 49 NB :=
  (chkN_sound [] sk_nil 2 627741791369 11059376165760 49 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 29503864194343 520021083460840 49 NB :=
  (chkN_sound [] sk_nil 2 29503864194343 520021083460840 49 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 1386681617134121 24441221326329600 49 NB :=
  (chkN_sound [] sk_nil 2 1386681617134121 24441221326329600 49 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 788016291293 13824220207200 61 NB :=
  (chkN_sound [] sk_nil 2 788016291293 13824220207200 61 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 46492961186287 815859395894920 61 NB :=
  (chkN_sound [] sk_nil 2 46492961186287 815859395894920 61 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 2743084709990933 48135934761470400 61 NB :=
  (chkN_sound [] sk_nil 2 2743084709990933 48135934761470400 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near225 : Good 3 13356208327 230403670120 21 NB :=
  (good_split (chkN_sound [(2, 12835316202247, 228790844429160, 33), (2, 397894802269657, 7092746580974080, 33), (2, 22451786197687, 396985523616760, 43), (2, 24695629196623, 436154147537160, 45), (2, 627741791369, 11059376165760, 49), (2, 29503864194343, 520021083460840, 49), (2, 1386681617134121, 24441221326329600, 49), (2, 788016291293, 13824220207200, 61), (2, 46492961186287, 815859395894920, 61), (2, 2743084709990933, 48135934761470400, 61)] (sk_cons near215 (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 sk_nil)))))))))) 3 13356208327 230403670120 21 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13356208327 230403670120 61 NB (by decide +kernel) rfl (by decide)))

private theorem near226 : Good 3 4821591206047 83175758411720 21 NB :=
  (chkN_sound [] sk_nil 3 4821591206047 83175758411720 21 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 3962454881 69261291840 43 NB :=
  (chkN_sound [] sk_nil 2 3962454881 69261291840 43 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 11196950466989441 195718697044253760 43 NB :=
  (chkN_sound [] sk_nil 2 11196950466989441 195718697044253760 43 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 8058801136001 140701359814080 45 NB :=
  (chkN_sound [] sk_nil 2 8058801136001 140701359814080 45 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 25408777152734129 442723407090893760 49 NB :=
  (chkN_sound [] sk_nil 2 25408777152734129 442723407090893760 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near231 : Good 3 2357201 40198080 25 NB :=
  (good_split (chkN_sound [(2, 3962454881, 69261291840, 43), (2, 11196950466989441, 195718697044253760, 43), (2, 8058801136001, 140701359814080, 45), (2, 25408777152734129, 442723407090893760, 49)] (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 sk_nil)))) 3 2357201 40198080 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2357201 40198080 49 NB (by decide +kernel) rfl (by decide)))

private theorem near232 : Good 3 1246959329 21304982400 25 NB :=
  (chkN_sound [] sk_nil 3 1246959329 21304982400 25 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 48211188537127 844298033416760 43 NB :=
  (chkN_sound [] sk_nil 2 48211188537127 844298033416760 43 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 53029439384383 927600799337160 45 NB :=
  (chkN_sound [] sk_nil 2 53029439384383 927600799337160 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near235 : Good 3 28680064567 490016270120 25 NB :=
  (good_split (chkN_sound [(2, 48211188537127, 844298033416760, 43), (2, 53029439384383, 927600799337160, 45)] (sk_cons near233 (sk_cons near234 sk_nil)) 3 28680064567 490016270120 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 28680064567 490016270120 45 NB (by decide +kernel) rfl (by decide)))

private theorem near236 : Good 3 86191567 1458855320 31 NB :=
  (chkN_sound [] sk_nil 3 86191567 1458855320 31 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 3 2499555443 42308479200 31 NB :=
  (chkN_sound [] sk_nil 3 2499555443 42308479200 31 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 3 72487107847 1226947571720 31 NB :=
  (chkN_sound [] sk_nil 3 72487107847 1226947571720 31 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 3 3177097 53597440 33 NB :=
  (chkN_sound [] sk_nil 3 3177097 53597440 33 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 3 90957589754647 1536047587504040 33 NB :=
  (chkN_sound [] sk_nil 3 90957589754647 1536047587504040 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 4 102487 1674920 13 NB :=
  (good_split (chkN_sound [(3, 2927131207, 51823699720, 15), (3, 494685173983, 8758228701560, 15), (3, 29618743, 514200440, 19), (3, 8559816727, 148634075720, 19), (3, 2473787034103, 42955278031640, 19), (3, 1947253, 33498400, 21), (3, 36997807, 638144520, 21), (3, 702958333, 12126420800, 21), (3, 13356208327, 230403670120, 21), (3, 4821591206047, 83175758411720, 21)] (sk_cons near127 (sk_cons near131 (sk_cons near151 (sk_cons near162 (sk_cons near174 (sk_cons near193 (sk_cons near203 (sk_cons near214 (sk_cons near225 (sk_cons near226 sk_nil)))))))))) 4 102487 1674920 13 21 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 2357201, 40198080, 25), (3, 1246959329, 21304982400, 25), (3, 28680064567, 490016270120, 25), (3, 86191567, 1458855320, 31), (3, 2499555443, 42308479200, 31), (3, 72487107847, 1226947571720, 31), (3, 3177097, 53597440, 33), (3, 90957589754647, 1536047587504040, 33)] (sk_cons near231 (sk_cons near232 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 sk_nil)))))))) 4 102487 1674920 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 102487 1674920 33 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near242 : Good 2 21605155438867 388783789390256 63 NB :=
  (good_split (chkN_sound [] sk_nil 2 21605155438867 388783789390256 63 1783 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 21605155438867 388783789390256 1783 NB (by decide +kernel) rfl (by decide)))

private theorem near243 : Good 2 23730252695149 426408027073184 69 NB :=
  (chkN_sound [] sk_nil 2 23730252695149 426408027073184 69 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 25855349951431 464032264756112 75 NB :=
  (chkN_sound [] sk_nil 2 25855349951431 464032264756112 75 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 55606711539379 990771592317104 159 NB :=
  (chkN_sound [] sk_nil 2 55606711539379 990771592317104 159 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 59856906051943 1066020067682960 171 NB :=
  (chkN_sound [] sk_nil 2 59856906051943 1066020067682960 171 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near247 : Good 3 354182876047 6270706280488 15 NB :=
  (good_split (chkN_sound [(2, 21605155438867, 388783789390256, 63), (2, 23730252695149, 426408027073184, 69), (2, 25855349951431, 464032264756112, 75), (2, 55606711539379, 990771592317104, 159), (2, 59856906051943, 1066020067682960, 171)] (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 sk_nil))))) 3 354182876047 6270706280488 15 177 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 354182876047 6270706280488 177 NB (by decide +kernel) rfl (by decide)))

private theorem near248 : Good 2 103932169187 1866559091280 31 NB :=
  (chkN_sound [] sk_nil 2 103932169187 1866559091280 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near249 : Good 2 3014032906423 54192432283496 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 3014032906423 54192432283496 31 1251 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3014032906423 54192432283496 1251 NB (by decide +kernel) rfl (by decide)))

private theorem near250 : Good 2 87406954286267 1571642754857760 31 NB :=
  (chkN_sound [] sk_nil 2 87406954286267 1571642754857760 31 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 111099904993 1990996364032 33 NB :=
  (chkN_sound [] sk_nil 2 111099904993 1990996364032 33 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 106767008698273 1915338502198784 33 NB :=
  (chkN_sound [] sk_nil 2 106767008698273 1915338502198784 33 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 181533660890659 3239102209734560 39 NB :=
  (chkN_sound [] sk_nil 2 181533660890659 3239102209734560 39 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 6024481944943 107202710475848 43 NB :=
  (chkN_sound [] sk_nil 2 6024481944943 107202710475848 43 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 168441791441 2986494546048 49 NB :=
  (chkN_sound [] sk_nil 2 168441791441 2986494546048 49 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 7916764197727 140427462300632 49 NB :=
  (chkN_sound [] sk_nil 2 7916764197727 140427462300632 49 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 211448206277 3733118182560 61 NB :=
  (chkN_sound [] sk_nil 2 211448206277 3733118182560 61 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 12475444170343 220316191407416 61 NB :=
  (chkN_sound [] sk_nil 2 12475444170343 220316191407416 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near259 : Good 3 3583867903 62218636376 19 NB :=
  (good_split (chkN_sound [(2, 103932169187, 1866559091280, 31), (2, 3014032906423, 54192432283496, 31), (2, 87406954286267, 1571642754857760, 31), (2, 111099904993, 1990996364032, 33), (2, 106767008698273, 1915338502198784, 33), (2, 181533660890659, 3239102209734560, 39), (2, 6024481944943, 107202710475848, 43), (2, 168441791441, 2986494546048, 49), (2, 7916764197727, 140427462300632, 49), (2, 211448206277, 3733118182560, 61), (2, 12475444170343, 220316191407416, 61)] (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 sk_nil))))))))))) 3 3583867903 62218636376 19 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3583867903 62218636376 61 NB (by decide +kernel) rfl (by decide)))

private theorem near260 : Good 2 30036396895043 539545017326640 31 NB :=
  (chkN_sound [] sk_nil 2 30036396895043 539545017326640 31 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 38322299486779 683423688613744 39 NB :=
  (chkN_sound [] sk_nil 2 38322299486779 683423688613744 39 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 1741075282088527 30987868828460024 43 NB :=
  (chkN_sound [] sk_nil 2 1741075282088527 30987868828460024 43 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 2287944853143103 40591770136874216 49 NB :=
  (chkN_sound [] sk_nil 2 2287944853143103 40591770136874216 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near264 : Good 3 1035737823967 17984833910888 19 NB :=
  (good_split (chkN_sound [(2, 30036396895043, 539545017326640, 31), (2, 38322299486779, 683423688613744, 39), (2, 1741075282088527, 30987868828460024, 43), (2, 2287944853143103, 40591770136874216, 49)] (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 sk_nil)))) 3 1035737823967 17984833910888 19 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1035737823967 17984833910888 51 NB (by decide +kernel) rfl (by decide)))

private theorem near265 : Good 2 5419205099 97279952640 25 NB :=
  (chkN_sound [] sk_nil 2 5419205099 97279952640 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near266 : Good 2 2866759497371 51558374899200 25 NB :=
  (good_split (chkN_sound [] sk_nil 2 2866759497371 51558374899200 25 1515 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2866759497371 51558374899200 1515 NB (by decide +kernel) rfl (by decide)))

private theorem near267 : Good 2 65935468439533 1185846676012960 25 NB :=
  (chkN_sound [] sk_nil 2 65935468439533 1185846676012960 25 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 7304146003 129706603520 33 NB :=
  (chkN_sound [] sk_nil 2 7304146003 129706603520 33 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 7019284308883 124777752586240 33 NB :=
  (chkN_sound [] sk_nil 2 7019284308883 124777752586240 33 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 2 396073207453 6983889933280 43 NB :=
  (chkN_sound [] sk_nil 2 396073207453 6983889933280 43 NB (by decide +kernel) rfl (by decide))

private theorem near271 : Good 2 665799061728493 11740089217760800 43 NB :=
  (chkN_sound [] sk_nil 2 665799061728493 11740089217760800 43 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 11074027811 194559905280 49 NB :=
  (chkN_sound [] sk_nil 2 11074027811 194559905280 49 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 520479307117 9148368879520 49 NB :=
  (chkN_sound [] sk_nil 2 520479307117 9148368879520 49 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 24462527434499 429977390668800 49 NB :=
  (chkN_sound [] sk_nil 2 24462527434499 429977390668800 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near275 : Good 3 235617613 4053331360 21 NB :=
  (good_split (chkN_sound [(2, 5419205099, 97279952640, 25), (2, 2866759497371, 51558374899200, 25), (2, 65935468439533, 1185846676012960, 25), (2, 7304146003, 129706603520, 33), (2, 7019284308883, 124777752586240, 33), (2, 396073207453, 6983889933280, 43), (2, 665799061728493, 11740089217760800, 43), (2, 11074027811, 194559905280, 49), (2, 520479307117, 9148368879520, 49), (2, 24462527434499, 429977390668800, 49)] (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 (sk_cons near270 (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 sk_nil)))))))))) 3 235617613 4053331360 21 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 235617613 4053331360 49 NB (by decide +kernel) rfl (by decide)))

private theorem near276 : Good 2 1346436142635661 23575577642410560 69 NB :=
  (chkN_sound [] sk_nil 2 1346436142635661 23575577642410560 69 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 3 4476734647 77215962408 21 NB :=
  (chkN_sound [(2, 1346436142635661, 23575577642410560, 69)] (sk_cons near276 sk_nil) 3 4476734647 77215962408 21 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 2533961635506763 45169546436218880 33 NB :=
  (chkN_sound [] sk_nil 2 2533961635506763 45169546436218880 33 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 142982427890533 2528168155847360 43 NB :=
  (chkN_sound [] sk_nil 2 142982427890533 2528168155847360 43 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 3997724039771 70430685711360 49 NB :=
  (chkN_sound [] sk_nil 2 3997724039771 70430685711360 49 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 187893029869237 3311709534386240 49 NB :=
  (chkN_sound [] sk_nil 2 187893029869237 3311709534386240 49 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 8830972403854139 155651815422105600 49 NB :=
  (chkN_sound [] sk_nil 2 8830972403854139 155651815422105600 49 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 5018419539287 88038357139200 61 NB :=
  (chkN_sound [] sk_nil 2 5018419539287 88038357139200 61 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 296086752817933 5195730377165120 61 NB :=
  (chkN_sound [] sk_nil 2 296086752817933 5195730377165120 61 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 17469118416258047 306549559558694400 61 NB :=
  (chkN_sound [] sk_nil 2 17469118416258047 306549559558694400 61 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 5188535455873 90972969043840 63 NB :=
  (chkN_sound [] sk_nil 2 5188535455873 90972969043840 63 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 19306540431303433 338601390781172480 63 NB :=
  (chkN_sound [] sk_nil 2 19306540431303433 338601390781172480 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near288 : Good 3 85057958293 1467305952320 21 NB :=
  (good_split (chkN_sound [(2, 2533961635506763, 45169546436218880, 33), (2, 142982427890533, 2528168155847360, 43), (2, 3997724039771, 70430685711360, 49), (2, 187893029869237, 3311709534386240, 49), (2, 8830972403854139, 155651815422105600, 49), (2, 5018419539287, 88038357139200, 61), (2, 296086752817933, 5195730377165120, 61), (2, 17469118416258047, 306549559558694400, 61), (2, 5188535455873, 90972969043840, 63), (2, 19306540431303433, 338601390781172480, 63)] (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 sk_nil)))))))))) 3 85057958293 1467305952320 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 85057958293 1467305952320 63 NB (by decide +kernel) rfl (by decide)))

private theorem near289 : Good 2 95349971246453 1672740945638880 61 NB :=
  (chkN_sound [] sk_nil 2 95349971246453 1672740945638880 61 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 5625648303540727 98719594808454568 61 NB :=
  (chkN_sound [] sk_nil 2 5625648303540727 98719594808454568 61 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 98582173661587 1728498977160176 63 NB :=
  (chkN_sound [] sk_nil 2 98582173661587 1728498977160176 63 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 6013512593356807 105466316622531384 63 NB :=
  (chkN_sound [] sk_nil 2 6013512593356807 105466316622531384 63 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 108278780906989 1895773071724064 69 NB :=
  (chkN_sound [] sk_nil 2 108278780906989 1895773071724064 69 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 3 1616101207567 27879015760648 21 NB :=
  (chkN_sound [(2, 95349971246453, 1672740945638880, 61), (2, 5625648303540727, 98719594808454568, 61), (2, 98582173661587, 1728498977160176, 63), (2, 6013512593356807, 105466316622531384, 63), (2, 108278780906989, 1895773071724064, 69)] (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 sk_nil))))) 3 1616101207567 27879015760648 21 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 3 285221321 4863997632 25 NB :=
  (chkN_sound [] sk_nil 3 285221321 4863997632 25 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 3 150882078809 2577918744960 25 NB :=
  (chkN_sound [] sk_nil 3 150882078809 2577918744960 25 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 3 3470287812607 59292333800648 25 NB :=
  (chkN_sound [] sk_nil 3 3470287812607 59292333800648 25 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 3 11917290847 201247902024 33 NB :=
  (chkN_sound [] sk_nil 3 11917290847 201247902024 33 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 3 369436016257 6238887629312 33 NB :=
  (chkN_sound [] sk_nil 3 369436016257 6238887629312 33 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 3 628144155331 10550821530080 39 NB :=
  (chkN_sound [] sk_nil 3 628144155331 10550821530080 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near301 : Good 4 12400927 202666568 13 NB :=
  (good_split (chkN_sound [(3, 354182876047, 6270706280488, 15), (3, 3583867903, 62218636376, 19), (3, 1035737823967, 17984833910888, 19), (3, 235617613, 4053331360, 21), (3, 4476734647, 77215962408, 21), (3, 85057958293, 1467305952320, 21), (3, 1616101207567, 27879015760648, 21), (3, 285221321, 4863997632, 25), (3, 150882078809, 2577918744960, 25), (3, 3470287812607, 59292333800648, 25)] (sk_cons near247 (sk_cons near259 (sk_cons near264 (sk_cons near275 (sk_cons near277 (sk_cons near288 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil)))))))))) 4 12400927 202666568 13 25 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 11917290847, 201247902024, 33), (3, 369436016257, 6238887629312, 33), (3, 628144155331, 10550821530080, 39)] (sk_cons near298 (sk_cons near299 (sk_cons near300 sk_nil))) 4 12400927 202666568 25 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near302 : Good 2 33154361970653 596116782927744 31 NB :=
  (good_split (chkN_sound [] sk_nil 2 33154361970653 596116782927744 31 1389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 33154361970653 596116782927744 1389 NB (by decide +kernel) rfl (by decide)))

private theorem near303 : Good 2 66269301394373 1179229870246272 43 NB :=
  (chkN_sound [] sk_nil 2 66269301394373 1179229870246272 43 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 87084406174997 1544702157368448 49 NB :=
  (chkN_sound [] sk_nil 2 87084406174997 1544702157368448 49 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 137229885873773 2423478218538624 61 NB :=
  (chkN_sound [] sk_nil 2 137229885873773 2423478218538624 61 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 198729059089253 3499362928943232 73 NB :=
  (chkN_sound [] sk_nil 2 198729059089253 3499362928943232 73 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 2877845926109 50645972372736 75 NB :=
  (chkN_sound [] sk_nil 2 2877845926109 50645972372736 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near308 : Good 3 39422546933 684405032064 19 NB :=
  (good_split (chkN_sound [(2, 33154361970653, 596116782927744, 31), (2, 66269301394373, 1179229870246272, 43), (2, 87084406174997, 1544702157368448, 49), (2, 137229885873773, 2423478218538624, 61), (2, 198729059089253, 3499362928943232, 73), (2, 2877845926109, 50645972372736, 75)] (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 sk_nil)))))) 3 39422546933 684405032064 19 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39422546933 684405032064 79 NB (by decide +kernel) rfl (by decide)))

private theorem near309 : Good 3 11393116063637 197833182248832 19 NB :=
  (chkN_sound [] sk_nil 3 11393116063637 197833182248832 19 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 5725272378287 100632062369280 49 NB :=
  (chkN_sound [] sk_nil 2 5725272378287 100632062369280 49 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 3 2591793743 44586647040 21 NB :=
  (chkN_sound [(2, 5725272378287, 100632062369280, 49)] (sk_cons near310 sk_nil) 3 2591793743 44586647040 21 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 3 935637541223 16140366228480 21 NB :=
  (chkN_sound [] sk_nil 3 935637541223 16140366228480 21 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 4 136410197 2229332352 13 NB :=
  (chkN_sound [(3, 39422546933, 684405032064, 19), (3, 11393116063637, 197833182248832, 19), (3, 2591793743, 44586647040, 21), (3, 935637541223, 16140366228480, 21)] (sk_cons near308 (sk_cons near309 (sk_cons near311 (sk_cons near312 sk_nil)))) 4 136410197 2229332352 13 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 3 4770128178893 82813009262880 19 NB :=
  (chkN_sound [] sk_nil 3 4770128178893 82813009262880 19 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 4 16505633837 269749215840 13 NB :=
  (chkN_sound [(3, 4770128178893, 82813009262880, 19)] (sk_cons near314 sk_nil) 4 16505633837 269749215840 13 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 3 52471409967823 910943101923608 19 NB :=
  (chkN_sound [] sk_nil 3 52471409967823 910943101923608 19 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 79342581854459 1424275859685120 25 NB :=
  (chkN_sound [] sk_nil 2 79342581854459 1424275859685120 25 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 3 3449677471933 59344827486880 21 NB :=
  (chkN_sound [(2, 79342581854459, 1424275859685120, 25)] (sk_cons near317 sk_nil) 3 3449677471933 59344827486880 21 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 4 181561972207 2967241374344 13 NB :=
  (chkN_sound [(3, 52471409967823, 910943101923608, 19), (3, 3449677471933, 59344827486880, 21)] (sk_cons near316 (sk_cons near318 sk_nil)) 4 181561972207 2967241374344 13 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 4 21968998637047 359036206296872 13 NB :=
  (chkN_sound [] sk_nil 4 21968998637047 359036206296872 13 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 4 241658985007517 3949398269265696 13 NB :=
  (chkN_sound [] sk_nil 4 241658985007517 3949398269265696 13 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near322 : Good 2 721719910681 12973084276035 61 NB :=
  (good_split (chkN_sound [] sk_nil 2 721719910681 12973084276035 61 1329 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 721719910681 12973084276035 1329 NB (by decide +kernel) rfl (by decide)))

private theorem near323 : Good 2 12647203261 227148044370 63 NB :=
  (chkN_sound [] sk_nil 2 12647203261 227148044370 63 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 47060243334181 845445021145140 63 NB :=
  (chkN_sound [] sk_nil 2 47060243334181 845445021145140 63 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 2 80655361819417 1445027930006700 75 NB :=
  (chkN_sound [] sk_nil 2 80655361819417 1445027930006700 75 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 2 16379164879 293094250800 81 NB :=
  (chkN_sound [] sk_nil 2 16379164879 293094250800 81 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 102222368009839 1829494313493600 81 NB :=
  (chkN_sound [] sk_nil 2 102222368009839 1829494313493600 81 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 8075567072777281 144530054429672535 81 NB :=
  (chkN_sound [] sk_nil 2 8075567072777281 144530054429672535 81 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 1428304643689 25546827635355 85 NB :=
  (chkN_sound [] sk_nil 2 1428304643689 25546827635355 85 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 9839590690373521 175992403328923935 85 NB :=
  (chkN_sound [] sk_nil 2 9839590690373521 175992403328923935 85 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 1642270443121 29349725539485 91 NB :=
  (chkN_sound [] sk_nil 2 1642270443121 29349725539485 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near332 : Good 3 207331201 3663678135 19 NB :=
  (good_split (chkN_sound [(2, 721719910681, 12973084276035, 61), (2, 12647203261, 227148044370, 63), (2, 47060243334181, 845445021145140, 63), (2, 80655361819417, 1445027930006700, 75), (2, 16379164879, 293094250800, 81), (2, 102222368009839, 1829494313493600, 81), (2, 8075567072777281, 144530054429672535, 81), (2, 1428304643689, 25546827635355, 85), (2, 9839590690373521, 175992403328923935, 85), (2, 1642270443121, 29349725539485, 91)] (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 sk_nil)))))))))) 3 207331201 3663678135 19 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 207331201 3663678135 91 NB (by decide +kernel) rfl (by decide)))

private theorem near333 : Good 2 3655041742429 65659102949310 63 NB :=
  (chkN_sound [] sk_nil 2 3655041742429 65659102949310 63 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 4374066347497 78367316423370 75 NB :=
  (chkN_sound [] sk_nil 2 4374066347497 78367316423370 75 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 4733578650031 84721423160400 81 NB :=
  (chkN_sound [] sk_nil 2 4733578650031 84721423160400 81 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 474616158061969 8483791511724555 91 NB :=
  (chkN_sound [] sk_nil 2 474616158061969 8483791511724555 91 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 611230833024889 10911060285270015 103 NB :=
  (chkN_sound [] sk_nil 2 611230833024889 10911060285270015 103 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 6171627860167 110137850108520 105 NB :=
  (chkN_sound [] sk_nil 2 6171627860167 110137850108520 105 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 765102098509441 13643326182192915 115 NB :=
  (chkN_sound [] sk_nil 2 765102098509441 13643326182192915 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near340 : Good 3 59918717089 1059017789505 19 NB :=
  (good_split (chkN_sound [(2, 3655041742429, 65659102949310, 63), (2, 4374066347497, 78367316423370, 75), (2, 4733578650031, 84721423160400, 81), (2, 474616158061969, 8483791511724555, 91), (2, 611230833024889, 10911060285270015, 103), (2, 6171627860167, 110137850108520, 105), (2, 765102098509441, 13643326182192915, 115)] (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 sk_nil))))))) 3 59918717089 1059017789505 19 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 59918717089 1059017789505 117 NB (by decide +kernel) rfl (by decide)))

private theorem near341 : Good 3 17316509238721 306056355975435 19 NB :=
  (chkN_sound [] sk_nil 3 17316509238721 306056355975435 19 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 6223574011039 111723709587360 33 NB :=
  (chkN_sound [] sk_nil 2 6223574011039 111723709587360 33 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 3 200760451969 3491365924605 25 NB :=
  (chkN_sound [(2, 6223574011039, 111723709587360, 33)] (sk_cons near342 sk_nil) 3 200760451969 3491365924605 25 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 36803799109 644449337610 63 NB :=
  (chkN_sound [] sk_nil 2 36803799109 644449337610 63 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 8353763125559929 146317076903993775 63 NB :=
  (chkN_sound [] sk_nil 2 8353763125559929 146317076903993775 63 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 3 603340969 10394344155 31 NB :=
  (chkN_sound [(2, 36803799109, 644449337610, 63), (2, 8353763125559929, 146317076903993775, 63)] (sk_cons near344 (sk_cons near345 sk_nil)) 3 603340969 10394344155 31 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 3 507409754929 8742001448505 31 NB :=
  (chkN_sound [] sk_nil 3 507409754929 8742001448505 31 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 3 22239679 381881760 33 NB :=
  (chkN_sound [] sk_nil 3 22239679 381881760 33 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 4 717409 11933805 13 NB :=
  (chkN_sound [(3, 207331201, 3663678135, 19), (3, 59918717089, 1059017789505, 19), (3, 17316509238721, 306056355975435, 19), (3, 200760451969, 3491365924605, 25), (3, 603340969, 10394344155, 31), (3, 507409754929, 8742001448505, 31), (3, 22239679, 381881760, 33)] (sk_cons near332 (sk_cons near340 (sk_cons near341 (sk_cons near343 (sk_cons near346 (sk_cons near347 (sk_cons near348 sk_nil))))))) 4 717409 11933805 13 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 2 87328109192401 1569752863777839 61 NB :=
  (chkN_sound [] sk_nil 2 87328109192401 1569752863777839 61 NB (by decide +kernel) rfl (by decide))

private theorem near351 : Good 2 1530311594581 27485082619098 63 NB :=
  (chkN_sound [] sk_nil 2 1530311594581 27485082619098 63 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 1981878950359 35464622734320 81 NB :=
  (chkN_sound [] sk_nil 2 1981878950359 35464622734320 81 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 198714723617641 3551338659057969 91 NB :=
  (chkN_sound [] sk_nil 2 198714723617641 3551338659057969 91 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 2 255913255349521 4567400100396237 103 NB :=
  (chkN_sound [] sk_nil 2 255913255349521 4567400100396237 103 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 2 2583968758063 46104009554616 105 NB :=
  (chkN_sound [] sk_nil 2 2583968758063 46104009554616 105 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 320336864773849 5711134183578057 115 NB :=
  (chkN_sound [] sk_nil 2 320336864773849 5711134183578057 115 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 3186058565767 56743396374912 129 NB :=
  (chkN_sound [] sk_nil 2 3186058565767 56743396374912 129 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 430519299583681 7666121511807447 133 NB :=
  (chkN_sound [] sk_nil 2 430519299583681 7666121511807447 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near359 : Good 3 25087075321 443307784179 19 NB :=
  (good_split (chkN_sound [(2, 87328109192401, 1569752863777839, 61), (2, 1530311594581, 27485082619098, 63), (2, 1981878950359, 35464622734320, 81), (2, 198714723617641, 3551338659057969, 91), (2, 255913255349521, 4567400100396237, 103), (2, 2583968758063, 46104009554616, 105), (2, 320336864773849, 5711134183578057, 115), (2, 3186058565767, 56743396374912, 129), (2, 430519299583681, 7666121511807447, 133)] (sk_cons near350 (sk_cons near351 (sk_cons near352 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 sk_nil))))))))) 3 25087075321 443307784179 19 145 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 25087075321 443307784179 145 NB (by decide +kernel) rfl (by decide)))

private theorem near360 : Good 2 920770925506663 16402168526729856 129 NB :=
  (chkN_sound [] sk_nil 2 920770925506663 16402168526729856 129 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 1094774879933119 19477575125491704 153 NB :=
  (chkN_sound [] sk_nil 2 1094774879933119 19477575125491704 153 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 1138275868539733 20246426775182166 159 NB :=
  (chkN_sound [] sk_nil 2 1138275868539733 20246426775182166 159 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 3 7250164767769 128141941615077 19 NB :=
  (chkN_sound [(2, 920770925506663, 16402168526729856, 129), (2, 1094774879933119, 19477575125491704, 153), (2, 1138275868539733, 20246426775182166, 159)] (sk_cons near360 (sk_cons near361 (sk_cons near362 sk_nil))) 3 7250164767769 128141941615077 19 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 3 24292014688249 422457878329617 25 NB :=
  (chkN_sound [] sk_nil 3 24292014688249 422457878329617 25 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 3 73004257249 1257723387687 31 NB :=
  (chkN_sound [] sk_nil 3 73004257249 1257723387687 31 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 4 86806489 1443999297 13 NB :=
  (chkN_sound [(3, 25087075321, 443307784179, 19), (3, 7250164767769, 128141941615077, 19), (3, 24292014688249, 422457878329617, 25), (3, 73004257249, 1257723387687, 31)] (sk_cons near359 (sk_cons near363 (sk_cons near364 (sk_cons near365 sk_nil)))) 4 86806489 1443999297 13 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 4 1270933805449 21141594792201 13 NB :=
  (chkN_sound [] sk_nil 4 1270933805449 21141594792201 13 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 4 153782990459329 2558132969865213 13 NB :=
  (chkN_sound [] sk_nil 4 153782990459329 2558132969865213 13 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near369 : Good 2 3727850353997 67052650516800 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 3727850353997 67052650516800 45 1581 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3727850353997 67052650516800 1581 2557 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3727850353997 67052650516800 2557 NB (by decide +kernel) rfl (by decide))))

private theorem near370 : Good 2 2408686973 43236897600 49 NB :=
  (chkN_sound [] sk_nil 2 2408686973 43236897600 49 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 15097463488877 269662706664000 63 NB :=
  (chkN_sound [] sk_nil 2 15097463488877 269662706664000 63 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 21972721885037 391879948948800 69 NB :=
  (chkN_sound [] sk_nil 2 21972721885037 391879948948800 69 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 5496691277 97948718400 73 NB :=
  (chkN_sound [] sk_nil 2 5496691277 97948718400 73 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 79598981 1417603200 75 NB :=
  (chkN_sound [] sk_nil 2 79598981 1417603200 75 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 2 424182969749 7555825056000 75 NB :=
  (chkN_sound [] sk_nil 2 424182969749 7555825056000 75 NB (by decide +kernel) rfl (by decide))

private theorem near376 : Good 2 30965356791677 551575248244800 75 NB :=
  (chkN_sound [] sk_nil 2 30965356791677 551575248244800 75 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 86141363 1532544000 81 NB :=
  (chkN_sound [] sk_nil 2 86141363 1532544000 81 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 537608246483 9566139648000 81 NB :=
  (chkN_sound [] sk_nil 2 537608246483 9566139648000 81 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 42471051472157 755725051348800 81 NB :=
  (chkN_sound [] sk_nil 2 42471051472157 755725051348800 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near380 : Good 3 1090397 19156800 19 NB :=
  (good_split (chkN_sound [(2, 3727850353997, 67052650516800, 45), (2, 2408686973, 43236897600, 49), (2, 15097463488877, 269662706664000, 63), (2, 21972721885037, 391879948948800, 69), (2, 5496691277, 97948718400, 73), (2, 79598981, 1417603200, 75), (2, 424182969749, 7555825056000, 75), (2, 30965356791677, 551575248244800, 75), (2, 86141363, 1532544000, 81), (2, 537608246483, 9566139648000, 81), (2, 42471051472157, 755725051348800, 81)] (sk_cons near369 (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 sk_nil))))))))))) 3 1090397 19156800 19 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1090397 19156800 81 NB (by decide +kernel) rfl (by decide)))

private theorem near381 : Good 2 696110535197 12497998468800 49 NB :=
  (chkN_sound [] sk_nil 2 696110535197 12497998468800 49 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 1588543779053 28312922539200 73 NB :=
  (chkN_sound [] sk_nil 2 1588543779053 28312922539200 73 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 23004105509 409770441600 75 NB :=
  (chkN_sound [] sk_nil 2 23004105509 409770441600 75 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 122588878257461 2184076453728000 75 NB :=
  (chkN_sound [] sk_nil 2 122588878257461 2184076453728000 75 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 8948988112794653 159437586659582400 75 NB :=
  (chkN_sound [] sk_nil 2 8948988112794653 159437586659582400 75 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 24894853907 442995072000 81 NB :=
  (chkN_sound [] sk_nil 2 24894853907 442995072000 81 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 155368783233587 2765175239424000 81 NB :=
  (chkN_sound [] sk_nil 2 155368783233587 2765175239424000 81 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 12274133875453373 218448849451934400 81 NB :=
  (chkN_sound [] sk_nil 2 12274133875453373 218448849451934400 81 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 2 2170894285637 38612557963200 85 NB :=
  (chkN_sound [] sk_nil 2 2170894285637 38612557963200 85 NB (by decide +kernel) rfl (by decide))

private theorem near390 : Good 2 2496103010093 44360419022400 91 NB :=
  (chkN_sound [] sk_nil 2 2496103010093 44360419022400 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near391 : Good 3 315124733 5537438400 19 NB :=
  (good_split (chkN_sound [(2, 696110535197, 12497998468800, 49), (2, 1588543779053, 28312922539200, 73), (2, 23004105509, 409770441600, 75), (2, 122588878257461, 2184076453728000, 75), (2, 8948988112794653, 159437586659582400, 75), (2, 24894853907, 442995072000, 81), (2, 155368783233587, 2765175239424000, 81), (2, 12274133875453373, 218448849451934400, 81), (2, 2170894285637, 38612557963200, 85), (2, 2496103010093, 44360419022400, 91)] (sk_cons near381 (sk_cons near382 (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 (sk_cons near389 (sk_cons near390 sk_nil)))))))))) 3 315124733 5537438400 19 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 315124733 5537438400 91 NB (by decide +kernel) rfl (by decide)))

private theorem near392 : Good 2 201175944671933 3611924092545600 49 NB :=
  (chkN_sound [] sk_nil 2 201175944671933 3611924092545600 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near393 : Good 3 91071047837 1600320820800 19 NB :=
  (good_split (chkN_sound [(2, 201175944671933, 3611924092545600, 49)] (sk_cons near392 sk_nil) 3 91071047837 1600320820800 19 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 91071047837 1600320820800 99 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near394 : Good 2 2222297 39936000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 2222297 39936000 33 945 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2222297 39936000 945 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near395 : Good 2 2135627417 38418432000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 2135627417 38418432000 33 1711 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2135627417 38418432000 1711 2435 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 2135627417 38418432000 2435 3183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 2135627417 38418432000 3183 NB (by decide +kernel) rfl (by decide)))))

private theorem near396 : Good 2 63622476379847 1144524746976000 33 NB :=
  (chkN_sound [] sk_nil 2 63622476379847 1144524746976000 33 NB (by decide +kernel) rfl (by decide))

private theorem near397 : Good 2 340520722724567 6076333345056000 43 NB :=
  (chkN_sound [] sk_nil 2 340520722724567 6076333345056000 43 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 245083587287 4368250848000 45 NB :=
  (chkN_sound [] sk_nil 2 245083587287 4368250848000 45 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 158356583 2816736000 49 NB :=
  (chkN_sound [] sk_nil 2 158356583 2816736000 49 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 1588896556254623 28193067356064000 55 NB :=
  (chkN_sound [] sk_nil 2 1588896556254623 28193067356064000 55 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 249542447 4419168000 61 NB :=
  (chkN_sound [] sk_nil 2 249542447 4419168000 61 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 3023795915122367 53548914707808000 61 NB :=
  (chkN_sound [] sk_nil 2 3023795915122367 53548914707808000 61 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 4372907 77376000 63 NB :=
  (chkN_sound [] sk_nil 2 4372907 77376000 63 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 16271586947 287993472000 63 NB :=
  (chkN_sound [] sk_nil 2 16271586947 287993472000 63 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 992566803767 17567603040000 63 NB :=
  (chkN_sound [] sk_nil 2 992566803767 17567603040000 63 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 2 3693341076817007 65369050989216000 63 NB :=
  (chkN_sound [] sk_nil 2 3693341076817007 65369050989216000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near407 : Good 3 71687 1248000 21 NB :=
  (good_split (chkN_sound [(2, 2222297, 39936000, 33), (2, 2135627417, 38418432000, 33), (2, 63622476379847, 1144524746976000, 33), (2, 340520722724567, 6076333345056000, 43), (2, 245083587287, 4368250848000, 45), (2, 158356583, 2816736000, 49), (2, 1588896556254623, 28193067356064000, 55), (2, 249542447, 4419168000, 61), (2, 3023795915122367, 53548914707808000, 61), (2, 4372907, 77376000, 63), (2, 16271586947, 287993472000, 63), (2, 992566803767, 17567603040000, 63), (2, 3693341076817007, 65369050989216000, 63)] (sk_cons near394 (sk_cons near395 (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 (sk_cons near406 sk_nil))))))))))))) 3 71687 1248000 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 71687 1248000 63 NB (by decide +kernel) rfl (by decide)))

private theorem near408 : Good 2 90084823367 1599738816000 61 NB :=
  (chkN_sound [] sk_nil 2 90084823367 1599738816000 61 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 1578619427 28010112000 63 NB :=
  (chkN_sound [] sk_nil 2 1578619427 28010112000 63 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 5874042887867 104253636864000 63 NB :=
  (chkN_sound [] sk_nil 2 5874042887867 104253636864000 63 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 358316616159887 6359472300480000 63 NB :=
  (chkN_sound [] sk_nil 2 358316616159887 6359472300480000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near412 : Good 3 25879007 451776000 21 NB :=
  (good_split (chkN_sound [(2, 90084823367, 1599738816000, 61), (2, 1578619427, 28010112000, 63), (2, 5874042887867, 104253636864000, 63), (2, 358316616159887, 6359472300480000, 63)] (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 sk_nil)))) 3 25879007 451776000 21 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 25879007 451776000 65 NB (by decide +kernel) rfl (by decide)))

private theorem near413 : Good 2 29993769113 532195996800 63 NB :=
  (chkN_sound [] sk_nil 2 29993769113 532195996800 63 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 111606814869473 1980833500089600 63 NB :=
  (chkN_sound [] sk_nil 2 111606814869473 1980833500089600 63 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 6808015707037853 120830852089272000 63 NB :=
  (chkN_sound [] sk_nil 2 6808015707037853 120830852089272000 63 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 32943975911 583698835200 69 NB :=
  (chkN_sound [] sk_nil 2 32943975911 583698835200 69 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 147885507864479 2620807770048000 69 NB :=
  (chkN_sound [] sk_nil 2 147885507864479 2620807770048000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near418 : Good 3 491701133 8583806400 21 NB :=
  (good_split (chkN_sound [(2, 29993769113, 532195996800, 63), (2, 111606814869473, 1980833500089600, 63), (2, 6808015707037853, 120830852089272000, 63), (2, 32943975911, 583698835200, 69), (2, 147885507864479, 2620807770048000, 69)] (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 (sk_cons near417 sk_nil))))) 3 491701133 8583806400 21 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 491701133 8583806400 69 NB (by decide +kernel) rfl (by decide)))

private theorem near419 : Good 3 177504109013 3098755358400 21 NB :=
  (chkN_sound [] sk_nil 3 177504109013 3098755358400 21 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 31454532210563 561986744217600 33 NB :=
  (chkN_sound [] sk_nil 2 31454532210563 561986744217600 33 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 39066083441 693720643200 39 NB :=
  (chkN_sound [] sk_nil 2 39066083441 693720643200 39 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 53481468230729 950397281184000 39 NB :=
  (chkN_sound [] sk_nil 2 53481468230729 950397281184000 39 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 1774867196333 31454754427200 43 NB :=
  (chkN_sound [] sk_nil 2 1774867196333 31454754427200 43 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 3609707165788493 63898991817086400 45 NB :=
  (chkN_sound [] sk_nil 2 3609707165788493 63898991817086400 45 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 2332350765437 41203355044800 49 NB :=
  (chkN_sound [] sk_nil 2 2332350765437 41203355044800 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near426 : Good 3 1055840093 18255806400 25 NB :=
  (good_split (chkN_sound [(2, 31454532210563, 561986744217600, 33), (2, 39066083441, 693720643200, 39), (2, 53481468230729, 950397281184000, 39), (2, 1774867196333, 31454754427200, 43), (2, 3609707165788493, 63898991817086400, 45), (2, 2332350765437, 41203355044800, 49)] (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 sk_nil)))))) 3 1055840093 18255806400 25 57 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1055840093 18255806400 57 NB (by decide +kernel) rfl (by decide)))

private theorem near427 : Good 3 558539409197 9657323083200 25 NB :=
  (chkN_sound [] sk_nil 3 558539409197 9657323083200 25 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 3 3173093 54350400 31 NB :=
  (chkN_sound [] sk_nil 3 3173093 54350400 31 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 3 2668571213 45710558400 31 NB :=
  (chkN_sound [] sk_nil 3 2668571213 45710558400 31 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 3 116963 1996800 33 NB :=
  (chkN_sound [] sk_nil 3 116963 1996800 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near431 : Good 4 3773 62400 13 NB :=
  (good_split (chkN_sound [(3, 1090397, 19156800, 19), (3, 315124733, 5537438400, 19), (3, 91071047837, 1600320820800, 19), (3, 71687, 1248000, 21), (3, 25879007, 451776000, 21), (3, 491701133, 8583806400, 21), (3, 177504109013, 3098755358400, 21), (3, 1055840093, 18255806400, 25), (3, 558539409197, 9657323083200, 25), (3, 3173093, 54350400, 31), (3, 2668571213, 45710558400, 31)] (sk_cons near380 (sk_cons near391 (sk_cons near393 (sk_cons near407 (sk_cons near412 (sk_cons near418 (sk_cons near419 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 sk_nil))))))))))) 4 3773 62400 13 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 116963, 1996800, 33)] (sk_cons near430 sk_nil) 4 3773 62400 31 NB (by decide +kernel) rfl (by decide)))

private theorem near432 : Good 2 665099644517 11949743644800 73 NB :=
  (chkN_sound [] sk_nil 2 665099644517 11949743644800 73 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 9631476701 172947590400 75 NB :=
  (chkN_sound [] sk_nil 2 9631476701 172947590400 75 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 51326139339629 921810656832000 75 NB :=
  (chkN_sound [] sk_nil 2 51326139339629 921810656832000 75 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 10423104923 186970368000 81 NB :=
  (chkN_sound [] sk_nil 2 10423104923 186970368000 81 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 908921136893 16296804700800 85 NB :=
  (chkN_sound [] sk_nil 2 908921136893 16296804700800 85 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 1045081191077 18722745225600 91 NB :=
  (chkN_sound [] sk_nil 2 1045081191077 18722745225600 91 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 13589617811 243061478400 105 NB :=
  (chkN_sound [] sk_nil 2 13589617811 243061478400 105 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 2 144172255356899 2578882285824000 105 NB :=
  (chkN_sound [] sk_nil 2 144172255356899 2578882285824000 105 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 2 1684716794453 30109240636800 115 NB :=
  (chkN_sound [] sk_nil 2 1684716794453 30109240636800 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near441 : Good 3 131938037 2337129600 19 NB :=
  (good_split (chkN_sound [(2, 665099644517, 11949743644800, 73), (2, 9631476701, 172947590400, 75), (2, 51326139339629, 921810656832000, 75), (2, 10423104923, 186970368000, 81), (2, 908921136893, 16296804700800, 85), (2, 1045081191077, 18722745225600, 91), (2, 13589617811, 243061478400, 105), (2, 144172255356899, 2578882285824000, 105), (2, 1684716794453, 30109240636800, 115)] (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 (sk_cons near439 (sk_cons near440 sk_nil))))))))) 3 131938037 2337129600 19 123 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 131938037 2337129600 123 NB (by decide +kernel) rfl (by decide)))

private theorem near442 : Good 2 2783496766589 49991993875200 75 NB :=
  (chkN_sound [] sk_nil 2 2783496766589 49991993875200 75 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 3927399547379 70259018419200 105 NB :=
  (chkN_sound [] sk_nil 2 3927399547379 70259018419200 105 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 486883153596917 8703335906678400 115 NB :=
  (chkN_sound [] sk_nil 2 486883153596917 8703335906678400 115 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 4842521772011 86472638054400 129 NB :=
  (chkN_sound [] sk_nil 2 4842521772011 86472638054400 129 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 654350520704573 11682588514646400 133 NB :=
  (chkN_sound [] sk_nil 2 654350520704573 11682588514646400 133 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 5757643996643 102686257689600 153 NB :=
  (chkN_sound [] sk_nil 2 5757643996643 102686257689600 153 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 5986424552801 106739662598400 159 NB :=
  (chkN_sound [] sk_nil 2 5986424552801 106739662598400 159 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 1063410155115077 18954396921033600 169 NB :=
  (chkN_sound [] sk_nil 2 1063410155115077 18954396921033600 169 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 2 1141195544208797 20336607994934400 175 NB :=
  (chkN_sound [] sk_nil 2 1141195544208797 20336607994934400 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near451 : Good 3 38130092693 675567484800 19 NB :=
  (good_split (chkN_sound [(2, 2783496766589, 49991993875200, 75)] (sk_cons near442 sk_nil) 3 38130092693 675567484800 19 81 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 3927399547379, 70259018419200, 105), (2, 486883153596917, 8703335906678400, 115), (2, 4842521772011, 86472638054400, 129), (2, 654350520704573, 11682588514646400, 133), (2, 5757643996643, 102686257689600, 153), (2, 5986424552801, 106739662598400, 159), (2, 1063410155115077, 18954396921033600, 169), (2, 1141195544208797, 20336607994934400, 175)] (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 (sk_cons near450 sk_nil)))))))) 3 38130092693 675567484800 81 183 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38130092693 675567484800 183 NB (by decide +kernel) rfl (by decide))))

private theorem near452 : Good 3 11019596788277 195239140137600 19 NB :=
  (chkN_sound [] sk_nil 3 11019596788277 195239140137600 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near453 : Good 2 14581207487 262337088000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 14581207487 262337088000 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14581207487 262337088000 1763 2895 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14581207487 262337088000 2895 3849 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14581207487 262337088000 3849 NB (by decide +kernel) rfl (by decide)))))

set_option maxHeartbeats 3000000 in
private theorem near454 : Good 2 24511009785647 440995039680000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 24511009785647 440995039680000 43 1763 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24511009785647 440995039680000 1763 NB (by decide +kernel) rfl (by decide)))

private theorem near455 : Good 2 29655114061727 532926603456000 45 NB :=
  (chkN_sound [] sk_nil 2 29655114061727 532926603456000 45 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 19161146543 343641792000 49 NB :=
  (chkN_sound [] sk_nil 2 19161146543 343641792000 49 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 633211271 11266944000 75 NB :=
  (chkN_sound [] sk_nil 2 633211271 11266944000 75 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 3374382863159 60052811520000 75 NB :=
  (chkN_sound [] sk_nil 2 3374382863159 60052811520000 75 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 246329949010607 4383855393216000 75 NB :=
  (chkN_sound [] sk_nil 2 246329949010607 4383855393216000 75 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 685256033 12180480000 81 NB :=
  (chkN_sound [] sk_nil 2 685256033 12180480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 2 4276682901953 76030556160000 81 NB :=
  (chkN_sound [] sk_nil 2 4276682901953 76030556160000 81 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 2 411659503560767 7313933804736000 85 NB :=
  (chkN_sound [] sk_nil 2 411659503560767 7313933804736000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near463 : Good 3 8674127 152256000 21 NB :=
  (good_split (chkN_sound [(2, 14581207487, 262337088000, 43), (2, 24511009785647, 440995039680000, 43), (2, 29655114061727, 532926603456000, 45), (2, 19161146543, 343641792000, 49), (2, 633211271, 11266944000, 75), (2, 3374382863159, 60052811520000, 75), (2, 246329949010607, 4383855393216000, 75), (2, 685256033, 12180480000, 81), (2, 4276682901953, 76030556160000, 81), (2, 411659503560767, 7313933804736000, 85)] (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 sk_nil)))))))))) 3 8674127 152256000 21 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8674127 152256000 85 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near464 : Good 2 6917173902023 124398328704000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 6917173902023 124398328704000 49 1491 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6917173902023 124398328704000 1491 NB (by decide +kernel) rfl (by decide)))

private theorem near465 : Good 2 1218152213600399 21739117770240000 75 NB :=
  (chkN_sound [] sk_nil 2 1218152213600399 21739117770240000 75 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 2 247377427913 4409333760000 81 NB :=
  (chkN_sound [] sk_nil 2 247377427913 4409333760000 81 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 2 1543882527605033 27523061329920000 81 NB :=
  (chkN_sound [] sk_nil 2 1543882527605033 27523061329920000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near468 : Good 3 3131359847 55116672000 21 NB :=
  (good_split (chkN_sound [(2, 6917173902023, 124398328704000, 49), (2, 1218152213600399, 21739117770240000, 75), (2, 247377427913, 4409333760000, 81), (2, 1543882527605033, 27523061329920000, 81)] (sk_cons near464 (sk_cons near465 (sk_cons near466 (sk_cons near467 sk_nil)))) 3 3131359847 55116672000 21 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3131359847 55116672000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near469 : Good 2 131426304138437 2363585427465600 49 NB :=
  (chkN_sound [] sk_nil 2 131426304138437 2363585427465600 49 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 2 471266525613653 8389314514588800 91 NB :=
  (chkN_sound [] sk_nil 2 471266525613653 8389314514588800 91 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 2 606917034185693 10789552795382400 103 NB :=
  (chkN_sound [] sk_nil 2 606917034185693 10789552795382400 103 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 2 6128071220579 108911335603200 105 NB :=
  (chkN_sound [] sk_nil 2 6128071220579 108911335603200 105 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 7555971310811 134044720742400 129 NB :=
  (chkN_sound [] sk_nil 2 7555971310811 134044720742400 129 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 1021008060352973 18109651217174400 133 NB :=
  (chkN_sound [] sk_nil 2 1021008060352973 18109651217174400 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near475 : Good 3 59495837093 1047224380800 21 NB :=
  (good_split (chkN_sound [(2, 131426304138437, 2363585427465600, 49), (2, 471266525613653, 8389314514588800, 91), (2, 606917034185693, 10789552795382400, 103), (2, 6128071220579, 108911335603200, 105), (2, 7555971310811, 134044720742400, 129), (2, 1021008060352973, 18109651217174400, 133)] (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 sk_nil)))))) 3 59495837093 1047224380800 21 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 59495837093 1047224380800 133 NB (by decide +kernel) rfl (by decide)))

private theorem near476 : Good 3 21477997190573 378048153724800 21 NB :=
  (chkN_sound [] sk_nil 3 21477997190573 378048153724800 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near477 : Good 2 3960456188843 71270668185600 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 3960456188843 71270668185600 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3960456188843 71270668185600 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3960456188843 71270668185600 3473 4701 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3960456188843 71270668185600 4701 NB (by decide +kernel) rfl (by decide)))))

private theorem near478 : Good 2 880115570481917 15530324039318400 85 NB :=
  (chkN_sound [] sk_nil 2 880115570481917 15530324039318400 85 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 1011960434575013 17842166338588800 91 NB :=
  (chkN_sound [] sk_nil 2 1011960434575013 17842166338588800 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near480 : Good 3 127756651253 2227208380800 25 NB :=
  (good_split (chkN_sound [(2, 3960456188843, 71270668185600, 33), (2, 880115570481917, 15530324039318400, 85), (2, 1011960434575013, 17842166338588800, 91)] (sk_cons near477 (sk_cons near478 (sk_cons near479 sk_nil))) 3 127756651253 2227208380800 25 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 127756651253 2227208380800 91 NB (by decide +kernel) rfl (by decide)))

private theorem near481 : Good 2 848132854877 14965600041600 49 NB :=
  (chkN_sound [] sk_nil 2 848132854877 14965600041600 49 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 1336509944693 23479481500800 61 NB :=
  (chkN_sound [] sk_nil 2 1336509944693 23479481500800 61 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 3 383944253 6630748800 31 NB :=
  (chkN_sound [(2, 848132854877, 14965600041600, 49), (2, 1336509944693, 23479481500800, 61)] (sk_cons near481 (sk_cons near482 sk_nil)) 3 383944253 6630748800 31 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 3 322897116773 5576688124800 31 NB :=
  (chkN_sound [] sk_nil 3 322897116773 5576688124800 31 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 3 14152523 243609600 33 NB :=
  (chkN_sound [] sk_nil 3 14152523 243609600 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near486 : Good 4 456533 7612800 13 NB :=
  (good_split (chkN_sound [(3, 131938037, 2337129600, 19), (3, 38130092693, 675567484800, 19), (3, 11019596788277, 195239140137600, 19), (3, 8674127, 152256000, 21), (3, 3131359847, 55116672000, 21), (3, 59495837093, 1047224380800, 21), (3, 21477997190573, 378048153724800, 21), (3, 127756651253, 2227208380800, 25), (3, 383944253, 6630748800, 31), (3, 322897116773, 5576688124800, 31)] (sk_cons near441 (sk_cons near451 (sk_cons near452 (sk_cons near463 (sk_cons near468 (sk_cons near475 (sk_cons near476 (sk_cons near480 (sk_cons near483 (sk_cons near484 sk_nil)))))))))) 4 456533 7612800 13 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 14152523, 243609600, 33)] (sk_cons near485 sk_nil) 4 456533 7612800 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near487 : Good 2 7316096089687 131455342486000 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 7316096089687 131455342486000 73 1073 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7316096089687 131455342486000 1073 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near488 : Good 2 105946243711 1902541628000 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 105946243711 1902541628000 75 781 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 105946243711 1902541628000 781 NB (by decide +kernel) rfl (by decide)))

private theorem near489 : Good 2 7734075790903 138911248866000 75 NB :=
  (chkN_sound [] sk_nil 2 7734075790903 138911248866000 75 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 114654154153 2056801760000 81 NB :=
  (chkN_sound [] sk_nil 2 114654154153 2056801760000 81 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 11495893101847 205962986242000 91 NB :=
  (chkN_sound [] sk_nil 2 11495893101847 205962986242000 91 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 13655454891463 244425179154000 99 NB :=
  (chkN_sound [] sk_nil 2 13655454891463 244425179154000 99 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 14804899069807 264890356666000 103 NB :=
  (chkN_sound [] sk_nil 2 14804899069807 264890356666000 103 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 149485795921 2673842288000 105 NB :=
  (chkN_sound [] sk_nil 2 149485795921 2673842288000 105 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 15397036979863 275431465686000 105 NB :=
  (chkN_sound [] sk_nil 2 15397036979863 275431465686000 105 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 1585894808925889 28369466675680000 105 NB :=
  (chkN_sound [] sk_nil 2 1585894808925889 28369466675680000 105 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 2972855952485881 53081939822080000 129 NB :=
  (chkN_sound [] sk_nil 2 2972855952485881 53081939822080000 129 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 24906075182527 444603410446000 133 NB :=
  (chkN_sound [] sk_nil 2 24906075182527 444603410446000 133 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 198830621759 3547983036000 139 NB :=
  (chkN_sound [] sk_nil 2 198830621759 3547983036000 139 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 3731851939794671 66595641585720000 139 NB :=
  (chkN_sound [] sk_nil 2 3731851939794671 66595641585720000 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near501 : Good 3 1451318407 25710022000 19 NB :=
  (good_split (chkN_sound [(2, 7316096089687, 131455342486000, 73), (2, 105946243711, 1902541628000, 75), (2, 7734075790903, 138911248866000, 75), (2, 114654154153, 2056801760000, 81), (2, 11495893101847, 205962986242000, 91), (2, 13655454891463, 244425179154000, 99), (2, 14804899069807, 264890356666000, 103), (2, 149485795921, 2673842288000, 105), (2, 15397036979863, 275431465686000, 105), (2, 1585894808925889, 28369466675680000, 105)] (sk_cons near487 (sk_cons near488 (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 sk_nil)))))))))) 3 1451318407 25710022000 19 105 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 2972855952485881, 53081939822080000, 129), (2, 24906075182527, 444603410446000, 133), (2, 198830621759, 3547983036000, 139), (2, 3731851939794671, 66595641585720000, 139)] (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 sk_nil)))) 3 1451318407 25710022000 105 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1451318407 25710022000 139 NB (by decide +kernel) rfl (by decide))))

private theorem near502 : Good 2 30618464432479 549946080164000 75 NB :=
  (chkN_sound [] sk_nil 2 30618464432479 549946080164000 75 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 33135050550217 594536302880000 81 NB :=
  (chkN_sound [] sk_nil 2 33135050550217 594536302880000 81 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 53267739492121 951258084608000 129 NB :=
  (chkN_sound [] sk_nil 2 53267739492121 951258084608000 129 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 57462049688351 1025575122468000 139 NB :=
  (chkN_sound [] sk_nil 2 57462049688351 1025575122468000 139 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 63334083963073 1129618975472000 153 NB :=
  (chkN_sound [] sk_nil 2 63334083963073 1129618975472000 153 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 65850670080811 1174209198188000 159 NB :=
  (chkN_sound [] sk_nil 2 65850670080811 1174209198188000 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near508 : Good 3 419431019623 7431703786000 19 NB :=
  (good_split (chkN_sound [(2, 30618464432479, 549946080164000, 75), (2, 33135050550217, 594536302880000, 81), (2, 53267739492121, 951258084608000, 129), (2, 57462049688351, 1025575122468000, 139), (2, 63334083963073, 1129618975472000, 153), (2, 65850670080811, 1174209198188000, 159)] (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 sk_nil)))))) 3 419431019623 7431703786000 19 163 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 419431019623 7431703786000 163 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near509 : Good 2 160393282357 2885887160000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 160393282357 2885887160000 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 160393282357 2885887160000 1763 2869 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 160393282357 2885887160000 2869 3591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 160393282357 2885887160000 3591 4315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 160393282357 2885887160000 4315 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near510 : Good 2 176423069053 3170623560000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 176423069053 3170623560000 45 1165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 176423069053 3170623560000 1165 NB (by decide +kernel) rfl (by decide)))

private theorem near511 : Good 2 4484523659 80396160000 49 NB :=
  (chkN_sound [] sk_nil 2 4484523659 80396160000 49 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 2 210772611973 3780294440000 49 NB :=
  (chkN_sound [] sk_nil 2 210772611973 3780294440000 49 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 2 9906312762731 177675513600000 49 NB :=
  (chkN_sound [] sk_nil 2 9906312762731 177675513600000 49 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 332140996957 5930891720000 61 NB :=
  (chkN_sound [] sk_nil 2 332140996957 5930891720000 61 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 19596318820463 349924286400000 61 NB :=
  (chkN_sound [] sk_nil 2 19596318820463 349924286400000 61 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 5820339217 103845040000 63 NB :=
  (chkN_sound [] sk_nil 2 5820339217 103845040000 63 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 355040692237 6336222360000 63 NB :=
  (chkN_sound [] sk_nil 2 355040692237 6336222360000 63 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 21657482226457 386511238880000 63 NB :=
  (chkN_sound [] sk_nil 2 21657482226457 386511238880000 63 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 1321106415813877 23577187246600000 63 NB :=
  (chkN_sound [] sk_nil 2 1321106415813877 23577187246600000 63 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 6965323981 123944080000 75 NB :=
  (chkN_sound [] sk_nil 2 6965323981 123944080000 75 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 508468650613 9049592760000 75 NB :=
  (chkN_sound [] sk_nil 2 508468650613 9049592760000 75 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 37118211494749 660621946400000 75 NB :=
  (chkN_sound [] sk_nil 2 37118211494749 660621946400000 75 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 2709629439116677 48225403762120000 75 NB :=
  (chkN_sound [] sk_nil 2 2709629439116677 48225403762120000 75 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 7537816363 133993600000 81 NB :=
  (chkN_sound [] sk_nil 2 7537816363 133993600000 81 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 47043511921483 836388051200000 81 NB :=
  (chkN_sound [] sk_nil 2 47043511921483 836388051200000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near526 : Good 3 95415397 1674920000 21 NB :=
  (good_split (chkN_sound [(2, 160393282357, 2885887160000, 43), (2, 176423069053, 3170623560000, 45), (2, 4484523659, 80396160000, 49), (2, 210772611973, 3780294440000, 49), (2, 9906312762731, 177675513600000, 49), (2, 332140996957, 5930891720000, 61), (2, 19596318820463, 349924286400000, 61), (2, 5820339217, 103845040000, 63), (2, 355040692237, 6336222360000, 63), (2, 21657482226457, 386511238880000, 63), (2, 1321106415813877, 23577187246600000, 63)] (sk_cons near509 (sk_cons near510 (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 sk_nil))))))))))) 3 95415397 1674920000 21 63 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 6965323981, 123944080000, 75), (2, 508468650613, 9049592760000, 75), (2, 37118211494749, 660621946400000, 75), (2, 2709629439116677, 48225403762120000, 75), (2, 7537816363, 133993600000, 81), (2, 47043511921483, 836388051200000, 81)] (sk_cons near520 (sk_cons near521 (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 sk_nil)))))) 3 95415397 1674920000 63 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 95415397 1674920000 81 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near527 : Good 2 4004679627487 72014609082000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 4004679627487 72014609082000 49 1449 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4004679627487 72014609082000 1449 NB (by decide +kernel) rfl (by decide)))

private theorem near528 : Good 2 121463800381 2169691368000 69 NB :=
  (chkN_sound [] sk_nil 2 121463800381 2169691368000 69 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 9138791309263 163141646538000 73 NB :=
  (chkN_sound [] sk_nil 2 9138791309263 163141646538000 73 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 132341155639 2361134724000 75 NB :=
  (chkN_sound [] sk_nil 2 132341155639 2361134724000 75 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 705246018400231 12584848078920000 75 NB :=
  (chkN_sound [] sk_nil 2 705246018400231 12584848078920000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near532 : Good 3 1812892543 31907226000 21 NB :=
  (good_split (chkN_sound [(2, 4004679627487, 72014609082000, 49), (2, 121463800381, 2169691368000, 69), (2, 9138791309263, 163141646538000, 73), (2, 132341155639, 2361134724000, 75), (2, 705246018400231, 12584848078920000, 75)] (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 sk_nil))))) 3 1812892543 31907226000 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1812892543 31907226000 75 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near533 : Good 2 1618913040899 29103409920000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 1618913040899 29103409920000 49 1323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1618913040899 29103409920000 1323 NB (by decide +kernel) rfl (by decide)))

private theorem near534 : Good 2 76088912922253 1368466587280000 49 NB :=
  (chkN_sound [] sk_nil 2 76088912922253 1368466587280000 49 NB (by decide +kernel) rfl (by decide))

private theorem near535 : Good 2 2101142457337 37591904480000 63 NB :=
  (chkN_sound [] sk_nil 2 2101142457337 37591904480000 63 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 2 128169689897557 2293712494320000 63 NB :=
  (chkN_sound [] sk_nil 2 128169689897557 2293712494320000 63 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 2307812207239 41229830720000 69 NB :=
  (chkN_sound [] sk_nil 2 2307812207239 41229830720000 69 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 173637034875997 3100119477520000 73 NB :=
  (chkN_sound [] sk_nil 2 173637034875997 3100119477520000 73 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 2514481957141 44867756960000 75 NB :=
  (chkN_sound [] sk_nil 2 2514481957141 44867756960000 75 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 2721151707043 48505683200000 81 NB :=
  (chkN_sound [] sk_nil 2 2721151707043 48505683200000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near541 : Good 3 34444958317 606321040000 21 NB :=
  (good_split (chkN_sound [(2, 1618913040899, 29103409920000, 49), (2, 76088912922253, 1368466587280000, 49), (2, 2101142457337, 37591904480000, 63), (2, 128169689897557, 2293712494320000, 63), (2, 2307812207239, 41229830720000, 69), (2, 173637034875997, 3100119477520000, 73), (2, 2514481957141, 44867756960000, 75), (2, 2721151707043, 48505683200000, 81)] (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 sk_nil)))))))) 3 34444958317 606321040000 21 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34444958317 606321040000 87 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near542 : Good 2 30759347777081 552968808288000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 30759347777081 552968808288000 49 1325 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 30759347777081 552968808288000 1325 NB (by decide +kernel) rfl (by decide)))

private theorem near543 : Good 2 43848431937541 783372478408000 69 NB :=
  (chkN_sound [] sk_nil 2 43848431937541 783372478408000 69 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 3299103662643943 58902698266178000 73 NB :=
  (chkN_sound [] sk_nil 2 3299103662643943 58902698266178000 73 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 47775157185679 852493579444000 75 NB :=
  (chkN_sound [] sk_nil 2 47775157185679 852493579444000 75 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 3487586474554567 62243551482918000 75 NB :=
  (chkN_sound [] sk_nil 2 3487586474554567 62243551482918000 75 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 2 51701882433817 921614680480000 81 NB :=
  (chkN_sound [] sk_nil 2 51701882433817 921614680480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 2 5183931781750183 92288190066566000 91 NB :=
  (chkN_sound [] sk_nil 2 5183931781750183 92288190066566000 91 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 2 66099875010323 1175058717612000 103 NB :=
  (chkN_sound [] sk_nil 2 66099875010323 1175058717612000 103 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 6676087376042623 118692450662318000 103 NB :=
  (chkN_sound [] sk_nil 2 6676087376042623 118692450662318000 103 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 67408783426369 1198099084624000 105 NB :=
  (chkN_sound [] sk_nil 2 67408783426369 1198099084624000 105 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 6943104692916007 123415725899778000 105 NB :=
  (chkN_sound [] sk_nil 2 6943104692916007 123415725899778000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near553 : Good 3 654454208023 11520183506000 21 NB :=
  (good_split (chkN_sound [(2, 30759347777081, 552968808288000, 49), (2, 43848431937541, 783372478408000, 69), (2, 3299103662643943, 58902698266178000, 73), (2, 47775157185679, 852493579444000, 75), (2, 3487586474554567, 62243551482918000, 75), (2, 51701882433817, 921614680480000, 81), (2, 5183931781750183, 92288190066566000, 91), (2, 66099875010323, 1175058717612000, 103), (2, 6676087376042623, 118692450662318000, 103), (2, 67408783426369, 1198099084624000, 105), (2, 6943104692916007, 123415725899778000, 105)] (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 sk_nil))))))))))) 3 654454208023 11520183506000 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 654454208023 11520183506000 105 NB (by decide +kernel) rfl (by decide)))

private theorem near554 : Good 2 3580588319 64316928000 33 NB :=
  (chkN_sound [] sk_nil 2 3580588319 64316928000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near555 : Good 2 3440945374559 61872884736000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 3440945374559 61872884736000 33 1413 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3440945374559 61872884736000 1413 NB (by decide +kernel) rfl (by decide)))

private theorem near556 : Good 2 394881255664049 7035067990704000 45 NB :=
  (chkN_sound [] sk_nil 2 394881255664049 7035067990704000 45 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 2 255145793441 4536353328000 49 NB :=
  (chkN_sound [] sk_nil 2 255145793441 4536353328000 49 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 2 402065417369 7117070064000 61 NB :=
  (chkN_sound [] sk_nil 2 402065417369 7117070064000 61 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 2 7045673789 124614048000 63 NB :=
  (chkN_sound [] sk_nil 2 7045673789 124614048000 63 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 26216952168869 463813486656000 63 NB :=
  (chkN_sound [] sk_nil 2 26216952168869 463813486656000 63 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 2 7738690883 136673472000 69 NB :=
  (chkN_sound [] sk_nil 2 7738690883 136673472000 69 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 2 34738983373787 613663889280000 69 NB :=
  (chkN_sound [] sk_nil 2 34738983373787 613663889280000 69 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 2 2327511886043729 41115482591664000 69 NB :=
  (chkN_sound [] sk_nil 2 2327511886043729 41115482591664000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near564 : Good 3 115502849 2009904000 25 NB :=
  (good_split (chkN_sound [(2, 3580588319, 64316928000, 33), (2, 3440945374559, 61872884736000, 33), (2, 394881255664049, 7035067990704000, 45), (2, 255145793441, 4536353328000, 49), (2, 402065417369, 7117070064000, 61), (2, 7045673789, 124614048000, 63), (2, 26216952168869, 463813486656000, 63), (2, 7738690883, 136673472000, 69), (2, 34738983373787, 613663889280000, 69), (2, 2327511886043729, 41115482591664000, 69)] (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 (sk_cons near563 sk_nil)))))))))) 3 115502849 2009904000 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 115502849 2009904000 69 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near565 : Good 2 1894131220751 34087971840000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 1894131220751 34087971840000 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1894131220751 34087971840000 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1894131220751 34087971840000 3473 5193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1894131220751 34087971840000 5193 6213 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1894131220751 34087971840000 6213 7189 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1894131220751 34087971840000 7189 NB (by decide +kernel) rfl (by decide)))))))

private theorem near566 : Good 2 4093767477107 72436940160000 69 NB :=
  (chkN_sound [] sk_nil 2 4093767477107 72436940160000 69 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 18376922204733323 325241861318400000 69 NB :=
  (chkN_sound [] sk_nil 2 18376922204733323 325241861318400000 69 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 308010176896961 5446618750560000 73 NB :=
  (chkN_sound [] sk_nil 2 308010176896961 5446618750560000 73 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 4460373519833 78828434880000 75 NB :=
  (chkN_sound [] sk_nil 2 4460373519833 78828434880000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near570 : Good 3 61101007121 1065249120000 25 NB :=
  (good_split (chkN_sound [(2, 1894131220751, 34087971840000, 33), (2, 4093767477107, 72436940160000, 69), (2, 18376922204733323, 325241861318400000, 69), (2, 308010176896961, 5446618750560000, 73), (2, 4460373519833, 78828434880000, 75)] (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 sk_nil))))) 3 61101007121 1065249120000 25 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 61101007121 1065249120000 79 NB (by decide +kernel) rfl (by decide)))

private theorem near571 : Good 2 43565018077273 784026032192000 33 NB :=
  (chkN_sound [] sk_nil 2 43565018077273 784026032192000 33 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 82914066663197 1470048810360000 61 NB :=
  (chkN_sound [] sk_nil 2 82914066663197 1470048810360000 61 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 4891929933128623 86757380624746000 61 NB :=
  (chkN_sound [] sk_nil 2 4891929933128623 86757380624746000 61 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 85724712990763 1519050437372000 63 NB :=
  (chkN_sound [] sk_nil 2 85724712990763 1519050437372000 63 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 5229207492436543 92686577493198000 63 NB :=
  (chkN_sound [] sk_nil 2 5229207492436543 92686577493198000 63 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 2 94156651973461 1666055318408000 69 NB :=
  (chkN_sound [] sk_nil 2 94156651973461 1666055318408000 69 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 7084234068630103 125272659456178000 73 NB :=
  (chkN_sound [] sk_nil 2 7084234068630103 125272659456178000 73 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 102588590956159 1813060199444000 75 NB :=
  (chkN_sound [] sk_nil 2 102588590956159 1813060199444000 75 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 111020529938857 1960065080480000 81 NB :=
  (chkN_sound [] sk_nil 2 111020529938857 1960065080480000 81 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 9681271275301087 170844172577338000 85 NB :=
  (chkN_sound [] sk_nil 2 9681271275301087 170844172577338000 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near581 : Good 3 1405323163783 24500813506000 25 NB :=
  (good_split (chkN_sound [(2, 43565018077273, 784026032192000, 33), (2, 82914066663197, 1470048810360000, 61), (2, 4891929933128623, 86757380624746000, 61), (2, 85724712990763, 1519050437372000, 63), (2, 5229207492436543, 92686577493198000, 63), (2, 94156651973461, 1666055318408000, 69), (2, 7084234068630103, 125272659456178000, 73), (2, 102588590956159, 1813060199444000, 75), (2, 111020529938857, 1960065080480000, 81), (2, 9681271275301087, 170844172577338000, 85)] (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 (sk_cons near575 (sk_cons near576 (sk_cons near577 (sk_cons near578 (sk_cons near579 (sk_cons near580 sk_nil)))))))))) 3 1405323163783 24500813506000 25 85 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1405323163783 24500813506000 85 NB (by decide +kernel) rfl (by decide)))

private theorem near582 : Good 2 321705565643 5670441660000 49 NB :=
  (chkN_sound [] sk_nil 2 321705565643 5670441660000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near583 : Good 3 145634027 2512380000 31 NB :=
  (good_split (chkN_sound [(2, 321705565643, 5670441660000, 49)] (sk_cons near582 sk_nil) 3 145634027 2512380000 31 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 145634027 2512380000 53 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near584 : Good 3 4223386783 72942766000 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 4223386783 72942766000 31 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4223386783 72942766000 41 NB (by decide +kernel) rfl (by decide)))

private theorem near585 : Good 3 122478216707 2115423960000 31 NB :=
  (chkN_sound [] sk_nil 3 122478216707 2115423960000 31 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 3 3551868284503 61347378586000 31 NB :=
  (chkN_sound [] sk_nil 3 3551868284503 61347378586000 31 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 343892156377 6048471104000 49 NB :=
  (chkN_sound [] sk_nil 2 343892156377 6048471104000 49 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 9184987427 160792320000 61 NB :=
  (chkN_sound [] sk_nil 2 9184987427 160792320000 61 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 541914258193 9489426752000 61 NB :=
  (chkN_sound [] sk_nil 2 541914258193 9489426752000 61 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 579276918913 10137955776000 63 NB :=
  (chkN_sound [] sk_nil 2 579276918913 10137955776000 63 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 2155489415275273 37723499594560000 63 NB :=
  (chkN_sound [] sk_nil 2 2155489415275273 37723499594560000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near592 : Good 3 155677753 2679872000 33 NB :=
  (good_split (chkN_sound [(2, 343892156377, 6048471104000, 49), (2, 9184987427, 160792320000, 61), (2, 541914258193, 9489426752000, 61), (2, 579276918913, 10137955776000, 63), (2, 2155489415275273, 37723499594560000, 63)] (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 sk_nil))))) 3 155677753 2679872000 33 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 155677753 2679872000 67 NB (by decide +kernel) rfl (by decide)))

private theorem near593 : Good 3 4826010343 83159778000 33 NB :=
  (chkN_sound [] sk_nil 3 4826010343 83159778000 33 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 3 254372426539 4359816760000 39 NB :=
  (chkN_sound [] sk_nil 3 254372426539 4359816760000 39 NB (by decide +kernel) rfl (by decide))

private theorem near595 : Good 3 8441751703 144294358000 43 NB :=
  (chkN_sound [] sk_nil 3 8441751703 144294358000 43 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 3 9285424687 158531178000 45 NB :=
  (chkN_sound [] sk_nil 3 9285424687 158531178000 45 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 3 17168750246263 293127832946000 45 NB :=
  (chkN_sound [] sk_nil 3 17168750246263 293127832946000 45 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 3 236027561 4019808000 49 NB :=
  (chkN_sound [] sk_nil 3 236027561 4019808000 49 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 3 11093295367 189014722000 49 NB :=
  (chkN_sound [] sk_nil 3 11093295367 189014722000 49 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 3 521384882249 8883775680000 49 NB :=
  (chkN_sound [] sk_nil 3 521384882249 8883775680000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near601 : Good 4 5021863 83746000 13 NB :=
  (good_split (chkN_sound [(3, 1451318407, 25710022000, 19), (3, 419431019623, 7431703786000, 19), (3, 95415397, 1674920000, 21), (3, 1812892543, 31907226000, 21), (3, 34444958317, 606321040000, 21), (3, 654454208023, 11520183506000, 21), (3, 115502849, 2009904000, 25), (3, 61101007121, 1065249120000, 25), (3, 1405323163783, 24500813506000, 25), (3, 145634027, 2512380000, 31), (3, 4223386783, 72942766000, 31), (3, 122478216707, 2115423960000, 31), (3, 3551868284503, 61347378586000, 31)] (sk_cons near501 (sk_cons near508 (sk_cons near526 (sk_cons near532 (sk_cons near541 (sk_cons near553 (sk_cons near564 (sk_cons near570 (sk_cons near581 (sk_cons near583 (sk_cons near584 (sk_cons near585 (sk_cons near586 sk_nil))))))))))))) 4 5021863 83746000 13 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 155677753, 2679872000, 33), (3, 4826010343, 83159778000, 33), (3, 254372426539, 4359816760000, 39), (3, 8441751703, 144294358000, 43), (3, 9285424687, 158531178000, 45), (3, 17168750246263, 293127832946000, 45), (3, 236027561, 4019808000, 49), (3, 11093295367, 189014722000, 49), (3, 521384882249, 8883775680000, 49)] (sk_cons near592 (sk_cons near593 (sk_cons near594 (sk_cons near595 (sk_cons near596 (sk_cons near597 (sk_cons near598 (sk_cons near599 (sk_cons near600 sk_nil))))))))) 4 5021863 83746000 31 51 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 5021863 83746000 51 NB (by decide +kernel) rfl (by decide))))

private theorem near602 : Good 2 12819495489031 230208954591200 75 NB :=
  (chkN_sound [] sk_nil 2 12819495489031 230208954591200 75 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 2 13873152652513 248874545504000 81 NB :=
  (chkN_sound [] sk_nil 2 13873152652513 248874545504000 81 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 2 18087781306441 323536909155200 105 NB :=
  (chkN_sound [] sk_nil 2 18087781306441 323536909155200 105 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 1863041474563423 33327412574804400 105 NB :=
  (chkN_sound [] sk_nil 2 1863041474563423 33327412574804400 105 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 19843876578911 354646227343200 115 NB :=
  (chkN_sound [] sk_nil 2 19843876578911 354646227343200 115 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 2242358053416943 40078134621600400 115 NB :=
  (chkN_sound [] sk_nil 2 2242358053416943 40078134621600400 115 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 22302409960369 398199272806400 129 NB :=
  (chkN_sound [] sk_nil 2 22302409960369 398199272806400 129 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 2 2832406064966863 50574418578231600 129 NB :=
  (chkN_sound [] sk_nil 2 2832406064966863 50574418578231600 129 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 2 3013635097085767 53797343942508400 133 NB :=
  (chkN_sound [] sk_nil 2 3013635097085767 53797343942508400 133 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 24058505232839 429308590994400 139 NB :=
  (chkN_sound [] sk_nil 2 24058505232839 429308590994400 139 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near612 : Good 3 175609527247 3110931818800 19 NB :=
  (good_split (chkN_sound [(2, 12819495489031, 230208954591200, 75), (2, 13873152652513, 248874545504000, 81), (2, 18087781306441, 323536909155200, 105), (2, 1863041474563423, 33327412574804400, 105), (2, 19843876578911, 354646227343200, 115), (2, 2242358053416943, 40078134621600400, 115), (2, 22302409960369, 398199272806400, 129), (2, 2832406064966863, 50574418578231600, 129), (2, 3013635097085767, 53797343942508400, 133), (2, 24058505232839, 429308590994400, 139)] (sk_cons near602 (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 (sk_cons near608 (sk_cons near609 (sk_cons near610 (sk_cons near611 sk_nil)))))))))) 3 175609527247 3110931818800 19 139 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 175609527247 3110931818800 139 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near613 : Good 2 19407587165197 349194496664000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 19407587165197 349194496664000 43 1763 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 19407587165197 349194496664000 1763 NB (by decide +kernel) rfl (by decide)))

private theorem near614 : Good 2 25503486048733 457418443976000 49 NB :=
  (chkN_sound [] sk_nil 2 25503486048733 457418443976000 49 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 2 40189060631797 717642317288000 61 NB :=
  (chkN_sound [] sk_nil 2 40189060631797 717642317288000 61 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 2 704261045257 12565327216000 63 NB :=
  (chkN_sound [] sk_nil 2 704261045257 12565327216000 63 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 2 42959923760677 766687626744000 63 NB :=
  (chkN_sound [] sk_nil 2 42959923760677 766687626744000 63 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 2 2620555349401297 46768147897952000 63 NB :=
  (chkN_sound [] sk_nil 2 2620555349401297 46768147897952000 63 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 2 773532623479 13781326624000 69 NB :=
  (chkN_sound [] sk_nil 2 773532623479 13781326624000 69 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 3472387946797231 61878156541760000 69 NB :=
  (chkN_sound [] sk_nil 2 3472387946797231 61878156541760000 69 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 58199670969517 1036234162184000 73 NB :=
  (chkN_sound [] sk_nil 2 58199670969517 1036234162184000 73 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 842804201701 14997326032000 75 NB :=
  (chkN_sound [] sk_nil 2 842804201701 14997326032000 75 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 2 61524706724173 1095007466904000 75 NB :=
  (chkN_sound [] sk_nil 2 61524706724173 1095007466904000 75 NB (by decide +kernel) rfl (by decide))

private theorem near624 : Good 2 4491303590864629 79935747750560000 75 NB :=
  (chkN_sound [] sk_nil 2 4491303590864629 79935747750560000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near625 : Good 3 11545263037 202666568000 21 NB :=
  (good_split (chkN_sound [(2, 19407587165197, 349194496664000, 43), (2, 25503486048733, 457418443976000, 49), (2, 40189060631797, 717642317288000, 61), (2, 704261045257, 12565327216000, 63), (2, 42959923760677, 766687626744000, 63), (2, 2620555349401297, 46768147897952000, 63), (2, 773532623479, 13781326624000, 69), (2, 3472387946797231, 61878156541760000, 69), (2, 58199670969517, 1036234162184000, 73), (2, 842804201701, 14997326032000, 75), (2, 61524706724173, 1095007466904000, 75), (2, 4491303590864629, 79935747750560000, 75)] (sk_cons near613 (sk_cons near614 (sk_cons near615 (sk_cons near616 (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 (sk_cons near623 (sk_cons near624 sk_nil)))))))))))) 3 11545263037 202666568000 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 11545263037 202666568000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near626 : Good 2 1105793748420823 19740260789605200 73 NB :=
  (chkN_sound [] sk_nil 2 1105793748420823 19740260789605200 73 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 2 16013279832319 285699060909600 75 NB :=
  (chkN_sound [] sk_nil 2 16013279832319 285699060909600 75 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 2 17329439818537 308863849632000 81 NB :=
  (chkN_sound [] sk_nil 2 17329439818537 308863849632000 81 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 2 1737550541805463 30928853742524400 91 NB :=
  (chkN_sound [] sk_nil 2 1737550541805463 30928853742524400 91 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 2 2237691336568303 39777803034481200 103 NB :=
  (chkN_sound [] sk_nil 2 2237691336568303 39777803034481200 103 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 2 22594079763409 401523004521600 105 NB :=
  (chkN_sound [] sk_nil 2 22594079763409 401523004521600 105 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 2 2801007810669607 49738662185113200 115 NB :=
  (chkN_sound [] sk_nil 2 2801007810669607 49738662185113200 115 NB (by decide +kernel) rfl (by decide))

private theorem near633 : Good 3 219359997703 3860798120400 21 NB :=
  (chkN_sound [(2, 1105793748420823, 19740260789605200, 73), (2, 16013279832319, 285699060909600, 75), (2, 17329439818537, 308863849632000, 81), (2, 1737550541805463, 30928853742524400, 91), (2, 2237691336568303, 39777803034481200, 103), (2, 22594079763409, 401523004521600, 105), (2, 2801007810669607, 49738662185113200, 115)] (sk_cons near626 (sk_cons near627 (sk_cons near628 (sk_cons near629 (sk_cons near630 (sk_cons near631 (sk_cons near632 sk_nil))))))) 3 219359997703 3860798120400 21 NB (by decide +kernel) rfl (by decide))

private theorem near634 : Good 2 254238237337777 4548648452192000 63 NB :=
  (chkN_sound [] sk_nil 2 254238237337777 4548648452192000 63 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 2 304252316814061 5429032023584000 75 NB :=
  (chkN_sound [] sk_nil 2 304252316814061 5429032023584000 75 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 2 329259356552203 5869223809280000 81 NB :=
  (chkN_sound [] sk_nil 2 329259356552203 5869223809280000 81 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 420951835592057 7483260356832000 103 NB :=
  (chkN_sound [] sk_nil 2 420951835592057 7483260356832000 103 NB (by decide +kernel) rfl (by decide))

private theorem near638 : Good 2 429287515504771 7629990952064000 105 NB :=
  (chkN_sound [] sk_nil 2 429287515504771 7629990952064000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near639 : Good 3 4167839956357 73365297616000 21 NB :=
  (good_split (chkN_sound [(2, 254238237337777, 4548648452192000, 63), (2, 304252316814061, 5429032023584000, 75), (2, 329259356552203, 5869223809280000, 81), (2, 420951835592057, 7483260356832000, 103), (2, 429287515504771, 7629990952064000, 105)] (sk_cons near634 (sk_cons near635 (sk_cons near636 (sk_cons near637 (sk_cons near638 sk_nil))))) 3 4167839956357 73365297616000 21 107 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4167839956357 73365297616000 107 NB (by decide +kernel) rfl (by decide)))

private theorem near640 : Good 2 433251186599 7782396211200 33 NB :=
  (chkN_sound [] sk_nil 2 433251186599 7782396211200 33 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 2 30872641006361 548902132771200 49 NB :=
  (chkN_sound [] sk_nil 2 30872641006361 548902132771200 49 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 2 48649915501649 861170780745600 61 NB :=
  (chkN_sound [] sk_nil 2 48649915501649 861170780745600 61 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 2 852526528469 15078392659200 63 NB :=
  (chkN_sound [] sk_nil 2 852526528469 15078392659200 63 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 2 3172251212433149 56121777477542400 63 NB :=
  (chkN_sound [] sk_nil 2 3172251212433149 56121777477542400 63 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 2 936381596843 16537591948800 69 NB :=
  (chkN_sound [] sk_nil 2 936381596843 16537591948800 69 NB (by decide +kernel) rfl (by decide))

private theorem near646 : Good 2 70452233278889 1243480994620800 73 NB :=
  (chkN_sound [] sk_nil 2 70452233278889 1243480994620800 73 NB (by decide +kernel) rfl (by decide))

private theorem near647 : Good 2 1020236665217 17996791238400 75 NB :=
  (chkN_sound [] sk_nil 2 1020236665217 17996791238400 75 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 2 5436841188941393 95922897300672000 75 NB :=
  (chkN_sound [] sk_nil 2 5436841188941393 95922897300672000 75 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 1104091733591 19455990528000 81 NB :=
  (chkN_sound [] sk_nil 2 1104091733591 19455990528000 81 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 6890636509341431 121444292875776000 81 NB :=
  (chkN_sound [] sk_nil 2 6890636509341431 121444292875776000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near651 : Good 3 13975844729 243199881600 25 NB :=
  (good_split (chkN_sound [(2, 433251186599, 7782396211200, 33), (2, 30872641006361, 548902132771200, 49), (2, 48649915501649, 861170780745600, 61), (2, 852526528469, 15078392659200, 63), (2, 3172251212433149, 56121777477542400, 63), (2, 936381596843, 16537591948800, 69), (2, 70452233278889, 1243480994620800, 73), (2, 1020236665217, 17996791238400, 75), (2, 5436841188941393, 95922897300672000, 75), (2, 1104091733591, 19455990528000, 81), (2, 6890636509341431, 121444292875776000, 81)] (sk_cons near640 (sk_cons near641 (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 (sk_cons near646 (sk_cons near647 (sk_cons near648 (sk_cons near649 (sk_cons near650 sk_nil))))))))))) 3 13975844729 243199881600 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13975844729 243199881600 81 NB (by decide +kernel) rfl (by decide)))

private theorem near652 : Good 3 7393221861641 128895937248000 25 NB :=
  (chkN_sound [] sk_nil 3 7393221861641 128895937248000 25 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 3 170044102817743 2964616690032400 25 NB :=
  (chkN_sound [] sk_nil 3 170044102817743 2964616690032400 25 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 3 17621717267 303999852000 31 NB :=
  (chkN_sound [] sk_nil 3 17621717267 303999852000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near655 : Good 3 511029800743 8826129036400 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 511029800743 8826129036400 31 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 511029800743 8826129036400 71 NB (by decide +kernel) rfl (by decide)))

private theorem near656 : Good 3 429776062424863 7423078519464400 31 NB :=
  (chkN_sound [] sk_nil 3 429776062424863 7423078519464400 31 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 3 18837008113 324266508800 33 NB :=
  (chkN_sound [] sk_nil 3 18837008113 324266508800 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near658 : Good 4 607645423 10133328400 13 NB :=
  (good_split (chkN_sound [(3, 175609527247, 3110931818800, 19), (3, 11545263037, 202666568000, 21), (3, 219359997703, 3860798120400, 21), (3, 4167839956357, 73365297616000, 21), (3, 13975844729, 243199881600, 25), (3, 7393221861641, 128895937248000, 25), (3, 170044102817743, 2964616690032400, 25), (3, 17621717267, 303999852000, 31), (3, 511029800743, 8826129036400, 31), (3, 429776062424863, 7423078519464400, 31)] (sk_cons near612 (sk_cons near625 (sk_cons near633 (sk_cons near639 (sk_cons near651 (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 sk_nil)))))))))) 4 607645423 10133328400 13 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 18837008113, 324266508800, 33)] (sk_cons near657 sk_nil) 4 607645423 10133328400 31 NB (by decide +kernel) rfl (by decide)))

private theorem near659 : Good 2 141014450379341 2532298618636800 75 NB :=
  (chkN_sound [] sk_nil 2 141014450379341 2532298618636800 75 NB (by decide +kernel) rfl (by decide))

private theorem near660 : Good 2 314867882353871 5612121262924800 165 NB :=
  (chkN_sound [] sk_nil 2 314867882353871 5612121262924800 165 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 3 1931704799717 34220251603200 19 NB :=
  (chkN_sound [(2, 141014450379341, 2532298618636800, 75), (2, 314867882353871, 5612121262924800, 165)] (sk_cons near659 (sk_cons near660 sk_nil)) 3 1931704799717 34220251603200 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near662 : Good 3 126997893407 2229332352000 21 NB :=
  (good_split (chkN_sound [] sk_nil 3 126997893407 2229332352000 21 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 126997893407 2229332352000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near663 : Good 3 207207089243 3566931763200 33 NB :=
  (chkN_sound [] sk_nil 3 207207089243 3566931763200 33 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 4 6684099653 111466617600 13 NB :=
  (chkN_sound [(3, 1931704799717, 34220251603200, 19), (3, 126997893407, 2229332352000, 21), (3, 207207089243, 3566931763200, 33)] (sk_cons near661 (sk_cons near662 (sk_cons near663 sk_nil))) 4 6684099653 111466617600 13 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 4 808776058013 13487460792000 13 NB :=
  (chkN_sound [] sk_nil 4 808776058013 13487460792000 13 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 4 8896536638143 148362068717200 13 NB :=
  (chkN_sound [] sk_nil 4 8896536638143 148362068717200 13 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 4 1076480933215303 17951810314843600 13 NB :=
  (chkN_sound [] sk_nil 4 1076480933215303 17951810314843600 13 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near668 : Good 2 26094952477979 469536185243892 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 26094952477979 469536185243892 45 1765 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 26094952477979 469536185243892 1765 NB (by decide +kernel) rfl (by decide)))

private theorem near669 : Good 2 16860808811 302766375444 49 NB :=
  (chkN_sound [] sk_nil 2 16860808811 302766375444 49 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 105682244422139 1888313103414660 63 NB :=
  (chkN_sound [] sk_nil 2 105682244422139 1888313103414660 63 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 2 38476838939 685885900596 73 NB :=
  (chkN_sound [] sk_nil 2 38476838939 685885900596 73 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 2 557192867 9926766408 75 NB :=
  (chkN_sound [] sk_nil 2 557192867 9926766408 75 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 2 2969280788243 52909664954640 75 NB :=
  (chkN_sound [] sk_nil 2 2969280788243 52909664954640 75 NB (by decide +kernel) rfl (by decide))

private theorem near674 : Good 2 216757497541739 3862405675834212 75 NB :=
  (chkN_sound [] sk_nil 2 216757497541739 3862405675834212 75 NB (by decide +kernel) rfl (by decide))

private theorem near675 : Good 2 602989541 10731639360 81 NB :=
  (chkN_sound [] sk_nil 2 602989541 10731639360 81 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 2 3763257725381 66986892885120 81 NB :=
  (chkN_sound [] sk_nil 2 3763257725381 66986892885120 81 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 2 297297360305099 5291964672069972 81 NB :=
  (chkN_sound [] sk_nil 2 297297360305099 5291964672069972 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near678 : Good 3 7632779 134145492 19 NB :=
  (good_split (chkN_sound [(2, 26094952477979, 469536185243892, 45), (2, 16860808811, 302766375444, 49), (2, 105682244422139, 1888313103414660, 63), (2, 38476838939, 685885900596, 73), (2, 557192867, 9926766408, 75), (2, 2969280788243, 52909664954640, 75), (2, 216757497541739, 3862405675834212, 75), (2, 602989541, 10731639360, 81), (2, 3763257725381, 66986892885120, 81), (2, 297297360305099, 5291964672069972, 81)] (sk_cons near668 (sk_cons near669 (sk_cons near670 (sk_cons near671 (sk_cons near672 (sk_cons near673 (sk_cons near674 (sk_cons near675 (sk_cons near676 (sk_cons near677 sk_nil)))))))))) 3 7632779 134145492 19 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7632779 134145492 81 NB (by decide +kernel) rfl (by decide)))

private theorem near679 : Good 2 4872773746379 87517234277772 49 NB :=
  (chkN_sound [] sk_nil 2 4872773746379 87517234277772 49 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 2 161028738563 2869417517304 75 NB :=
  (chkN_sound [] sk_nil 2 161028738563 2869417517304 75 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 2 858122147802227 15293995367230320 75 NB :=
  (chkN_sound [] sk_nil 2 858122147802227 15293995367230320 75 NB (by decide +kernel) rfl (by decide))

private theorem near682 : Good 2 174263977349 3102072991680 81 NB :=
  (chkN_sound [] sk_nil 2 174263977349 3102072991680 81 NB (by decide +kernel) rfl (by decide))

private theorem near683 : Good 2 15196259999459 270384437137308 85 NB :=
  (chkN_sound [] sk_nil 2 15196259999459 270384437137308 85 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 2 17472721070651 310633834204356 91 NB :=
  (chkN_sound [] sk_nil 2 17472721070651 310633834204356 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near685 : Good 3 2205873131 38775912396 19 NB :=
  (good_split (chkN_sound [(2, 4872773746379, 87517234277772, 49), (2, 161028738563, 2869417517304, 75), (2, 858122147802227, 15293995367230320, 75), (2, 174263977349, 3102072991680, 81), (2, 15196259999459, 270384437137308, 85), (2, 17472721070651, 310633834204356, 91)] (sk_cons near679 (sk_cons near680 (sk_cons near681 (sk_cons near682 (sk_cons near683 (sk_cons near684 sk_nil)))))) 3 2205873131 38775912396 19 101 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2205873131 38775912396 101 NB (by decide +kernel) rfl (by decide)))

private theorem near686 : Good 2 65662225490477 1165449640955808 105 NB :=
  (chkN_sound [] sk_nil 2 65662225490477 1165449640955808 105 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 3 637497334859 11206246547652 19 NB :=
  (chkN_sound [(2, 65662225490477, 1165449640955808, 105)] (sk_cons near686 sk_nil) 3 637497334859 11206246547652 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near688 : Good 2 15556079 279651840 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 15556079 279651840 33 1089 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 15556079 279651840 1089 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near689 : Good 2 14949391919 269025070080 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 3473 4773 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 4773 5737 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 5737 6681 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 14949391919 269025070080 6681 7681 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 14949391919 269025070080 7681 NB (by decide +kernel) rfl (by decide))))))))

private theorem near690 : Good 2 2383645059071969 42549524248754640 43 NB :=
  (chkN_sound [] sk_nil 2 2383645059071969 42549524248754640 43 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 2 1715585111009 30588676563120 45 NB :=
  (chkN_sound [] sk_nil 2 1715585111009 30588676563120 45 NB (by decide +kernel) rfl (by decide))

private theorem near692 : Good 2 1108496081 19724193840 49 NB :=
  (chkN_sound [] sk_nil 2 1108496081 19724193840 49 NB (by decide +kernel) rfl (by decide))

private theorem near693 : Good 2 5409107265030161 96248700967214640 49 NB :=
  (chkN_sound [] sk_nil 2 5409107265030161 96248700967214640 49 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 2 11122275893782361 197421954160838160 55 NB :=
  (chkN_sound [] sk_nil 2 11122275893782361 197421954160838160 55 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 2 1746797129 30945223920 61 NB :=
  (chkN_sound [] sk_nil 2 1746797129 30945223920 61 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 2 30610349 541825440 63 NB :=
  (chkN_sound [] sk_nil 2 30610349 541825440 63 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 2 113901108629 2016674287680 63 NB :=
  (chkN_sound [] sk_nil 2 113901108629 2016674287680 63 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 2 6947967626369 123017140287600 63 NB :=
  (chkN_sound [] sk_nil 2 6947967626369 123017140287600 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near699 : Good 3 501809 8739120 21 NB :=
  (good_split (chkN_sound [(2, 15556079, 279651840, 33), (2, 14949391919, 269025070080, 33), (2, 2383645059071969, 42549524248754640, 43), (2, 1715585111009, 30588676563120, 45), (2, 1108496081, 19724193840, 49), (2, 5409107265030161, 96248700967214640, 49), (2, 11122275893782361, 197421954160838160, 55), (2, 1746797129, 30945223920, 61), (2, 30610349, 541825440, 63), (2, 113901108629, 2016674287680, 63), (2, 6947967626369, 123017140287600, 63)] (sk_cons near688 (sk_cons near689 (sk_cons near690 (sk_cons near691 (sk_cons near692 (sk_cons near693 (sk_cons near694 (sk_cons near695 (sk_cons near696 (sk_cons near697 (sk_cons near698 sk_nil))))))))))) 3 501809 8739120 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 501809 8739120 63 NB (by decide +kernel) rfl (by decide)))

private theorem near700 : Good 2 630593763569 11202171059040 61 NB :=
  (chkN_sound [] sk_nil 2 630593763569 11202171059040 61 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 2 11050335989 196140809280 63 NB :=
  (chkN_sound [] sk_nil 2 11050335989 196140809280 63 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 2 41118300215069 730036092140160 63 NB :=
  (chkN_sound [] sk_nil 2 41118300215069 730036092140160 63 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 2 2508216313119209 44532204784111200 63 NB :=
  (chkN_sound [] sk_nil 2 2508216313119209 44532204784111200 63 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 2 12137254283 215122177920 69 NB :=
  (chkN_sound [] sk_nil 2 12137254283 215122177920 69 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 2 54484134476387 965898578860800 69 NB :=
  (chkN_sound [] sk_nil 2 54484134476387 965898578860800 69 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 2 3650437009917929 64715207947235040 69 NB :=
  (chkN_sound [] sk_nil 2 3650437009917929 64715207947235040 69 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 2 913192520009 16175289642720 73 NB :=
  (chkN_sound [] sk_nil 2 913192520009 16175289642720 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near708 : Good 3 181153049 3163561440 21 NB :=
  (good_split (chkN_sound [(2, 630593763569, 11202171059040, 61), (2, 11050335989, 196140809280, 63), (2, 41118300215069, 730036092140160, 63), (2, 2508216313119209, 44532204784111200, 63), (2, 12137254283, 215122177920, 69), (2, 54484134476387, 965898578860800, 69), (2, 3650437009917929, 64715207947235040, 69), (2, 913192520009, 16175289642720, 73)] (sk_cons near700 (sk_cons near701 (sk_cons near702 (sk_cons near703 (sk_cons near704 (sk_cons near705 (sk_cons near706 (sk_cons near707 sk_nil)))))))) 3 181153049 3163561440 21 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 181153049 3163561440 73 NB (by decide +kernel) rfl (by decide)))

private theorem near709 : Good 2 1035198555051353 18352206409761120 69 NB :=
  (chkN_sound [] sk_nil 2 1035198555051353 18352206409761120 69 NB (by decide +kernel) rfl (by decide))

private theorem near710 : Good 2 17350657880171 307332737367708 73 NB :=
  (chkN_sound [] sk_nil 2 17350657880171 307332737367708 73 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 2 251259278963 4447999719384 75 NB :=
  (chkN_sound [] sk_nil 2 251259278963 4447999719384 75 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 2 1338960697593827 23707838504316720 75 NB :=
  (chkN_sound [] sk_nil 2 1338960697593827 23707838504316720 75 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 2 271910726549 4808648345280 81 NB :=
  (chkN_sound [] sk_nil 2 271910726549 4808648345280 81 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 2 1696994844392309 30015582971237760 81 NB :=
  (chkN_sound [] sk_nil 2 1696994844392309 30015582971237760 81 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 2 27263352721451 481526023675476 91 NB :=
  (chkN_sound [] sk_nil 2 27263352721451 481526023675476 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near716 : Good 3 3441907931 60108104316 21 NB :=
  (good_split (chkN_sound [(2, 1035198555051353, 18352206409761120, 69), (2, 17350657880171, 307332737367708, 73), (2, 251259278963, 4447999719384, 75), (2, 1338960697593827, 23707838504316720, 75), (2, 271910726549, 4808648345280, 81), (2, 1696994844392309, 30015582971237760, 81), (2, 27263352721451, 481526023675476, 91)] (sk_cons near709 (sk_cons near710 (sk_cons near711 (sk_cons near712 (sk_cons near713 (sk_cons near714 (sk_cons near715 sk_nil))))))) 3 3441907931 60108104316 21 97 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3441907931 60108104316 97 NB (by decide +kernel) rfl (by decide)))

private theorem near717 : Good 3 1242528763091 21699034397196 21 NB :=
  (chkN_sound [] sk_nil 3 1242528763091 21699034397196 21 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 2 374370277615103 6655156961490960 39 NB :=
  (chkN_sound [] sk_nil 2 374370277615103 6655156961490960 39 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 2 12424070374331 220261917876468 43 NB :=
  (chkN_sound [] sk_nil 2 12424070374331 220261917876468 43 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 2 20884862299250411 370265653074283980 43 NB :=
  (chkN_sound [] sk_nil 2 20884862299250411 370265653074283980 43 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 2 25267950160519451 447452690199147516 45 NB :=
  (chkN_sound [] sk_nil 2 25267950160519451 447452690199147516 45 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 2 16326455358059 288526493701212 49 NB :=
  (chkN_sound [] sk_nil 2 16326455358059 288526493701212 49 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 2 25727655546131 452668282762956 61 NB :=
  (chkN_sound [] sk_nil 2 25727655546131 452668282762956 61 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 2 450843719711 7925849627592 63 NB :=
  (chkN_sound [] sk_nil 2 450843719711 7925849627592 63 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 2 1677589481044631 29500012313897424 63 NB :=
  (chkN_sound [] sk_nil 2 1677589481044631 29500012313897424 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near726 : Good 3 7390880651 127836284316 25 NB :=
  (good_split (chkN_sound [(2, 374370277615103, 6655156961490960, 39), (2, 12424070374331, 220261917876468, 43), (2, 20884862299250411, 370265653074283980, 43), (2, 25267950160519451, 447452690199147516, 45), (2, 16326455358059, 288526493701212, 49), (2, 25727655546131, 452668282762956, 61), (2, 450843719711, 7925849627592, 63), (2, 1677589481044631, 29500012313897424, 63)] (sk_cons near718 (sk_cons near719 (sk_cons near720 (sk_cons near721 (sk_cons near722 (sk_cons near723 (sk_cons near724 (sk_cons near725 sk_nil)))))))) 3 7390880651 127836284316 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7390880651 127836284316 63 NB (by decide +kernel) rfl (by decide)))

private theorem near727 : Good 3 3909775864379 67625404890108 25 NB :=
  (chkN_sound [] sk_nil 3 3909775864379 67625404890108 25 NB (by decide +kernel) rfl (by decide))

private theorem near728 : Good 3 22211651 380588676 31 NB :=
  (chkN_sound [] sk_nil 3 22211651 380588676 31 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 3 18679998491 320088185196 31 NB :=
  (chkN_sound [] sk_nil 3 18679998491 320088185196 31 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 3 818741 13982592 33 NB :=
  (chkN_sound [] sk_nil 3 818741 13982592 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near731 : Good 4 26411 436956 13 NB :=
  (good_split (chkN_sound [(3, 7632779, 134145492, 19), (3, 2205873131, 38775912396, 19), (3, 637497334859, 11206246547652, 19), (3, 501809, 8739120, 21), (3, 181153049, 3163561440, 21), (3, 3441907931, 60108104316, 21), (3, 1242528763091, 21699034397196, 21), (3, 7390880651, 127836284316, 25), (3, 3909775864379, 67625404890108, 25), (3, 22211651, 380588676, 31), (3, 18679998491, 320088185196, 31)] (sk_cons near678 (sk_cons near685 (sk_cons near687 (sk_cons near699 (sk_cons near708 (sk_cons near716 (sk_cons near717 (sk_cons near726 (sk_cons near727 (sk_cons near728 (sk_cons near729 sk_nil))))))))))) 4 26411 436956 13 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 818741, 13982592, 33)] (sk_cons near730 sk_nil) 4 26411 436956 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near732 : Good 2 4655697511619 83678079872712 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 4655697511619 83678079872712 73 1305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4655697511619 83678079872712 1305 NB (by decide +kernel) rfl (by decide)))

private theorem near733 : Good 2 67420336907 1211065501776 75 NB :=
  (chkN_sound [] sk_nil 2 67420336907 1211065501776 75 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 2 72961734461 1309260001920 81 NB :=
  (chkN_sound [] sk_nil 2 72961734461 1309260001920 81 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 2 6362447958251 114118374917352 85 NB :=
  (chkN_sound [] sk_nil 2 6362447958251 114118374917352 85 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 2 9421299408059 168616322497272 103 NB :=
  (chkN_sound [] sk_nil 2 9421299408059 168616322497272 103 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 2 95127324677 1702038002496 105 NB :=
  (chkN_sound [] sk_nil 2 95127324677 1702038002496 105 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 2 1009205787498293 18058623206482560 105 NB :=
  (chkN_sound [] sk_nil 2 1009205787498293 18058623206482560 105 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 2 11793017561171 210839957559192 115 NB :=
  (chkN_sound [] sk_nil 2 11793017561171 210839957559192 115 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 2 117292914893 2094816003072 129 NB :=
  (chkN_sound [] sk_nil 2 117292914893 2094816003072 129 NB (by decide +kernel) rfl (by decide))

private theorem near741 : Good 2 1891817424309197 33789382129551360 129 NB :=
  (chkN_sound [] sk_nil 2 1891817424309197 33789382129551360 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near742 : Good 3 923566259 16365750024 19 NB :=
  (good_split (chkN_sound [(2, 4655697511619, 83678079872712, 73), (2, 67420336907, 1211065501776, 75), (2, 72961734461, 1309260001920, 81), (2, 6362447958251, 114118374917352, 85), (2, 9421299408059, 168616322497272, 103), (2, 95127324677, 1702038002496, 105), (2, 1009205787498293, 18058623206482560, 105), (2, 11793017561171, 210839957559192, 115), (2, 117292914893, 2094816003072, 129), (2, 1891817424309197, 33789382129551360, 129)] (sk_cons near732 (sk_cons near733 (sk_cons near734 (sk_cons near735 (sk_cons near736 (sk_cons near737 (sk_cons near738 (sk_cons near739 (sk_cons near740 (sk_cons near741 sk_nil)))))))))) 3 923566259 16365750024 19 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 923566259 16365750024 129 NB (by decide +kernel) rfl (by decide)))

private theorem near743 : Good 2 19484477366123 350068937111088 75 NB :=
  (chkN_sound [] sk_nil 2 19484477366123 350068937111088 75 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 2 21085941259229 378452904984960 81 NB :=
  (chkN_sound [] sk_nil 2 21085941259229 378452904984960 81 NB (by decide +kernel) rfl (by decide))

private theorem near745 : Good 2 41904971869607 747444487345296 159 NB :=
  (chkN_sound [] sk_nil 2 41904971869607 747444487345296 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near746 : Good 3 266910648851 4730661312312 19 NB :=
  (good_split (chkN_sound [(2, 19484477366123, 350068937111088, 75), (2, 21085941259229, 378452904984960, 81), (2, 41904971869607, 747444487345296, 159)] (sk_cons near743 (sk_cons near744 (sk_cons near745 sk_nil))) 3 266910648851 4730661312312 19 171 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 266910648851 4730661312312 171 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near747 : Good 2 102068452409 1837015458720 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 1763 3483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 3483 5203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 5203 6923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 6923 8595 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 8595 9559 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 9559 10511 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 10511 11487 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 11487 12451 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 12451 13403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 13403 14367 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 14367 15321 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 102068452409 1837015458720 15321 16297 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 102068452409 1837015458720 16297 NB (by decide +kernel) rfl (by decide)))))))))))))))

private theorem near748 : Good 2 134128025801 2406351648480 49 NB :=
  (chkN_sound [] sk_nil 2 134128025801 2406351648480 49 NB (by decide +kernel) rfl (by decide))

private theorem near749 : Good 2 211362452609 3775317318240 61 NB :=
  (chkN_sound [] sk_nil 2 211362452609 3775317318240 61 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 2 4068165563 72499739520 69 NB :=
  (chkN_sound [] sk_nil 2 4068165563 72499739520 69 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 2 18261995212307 325523830444800 69 NB :=
  (chkN_sound [] sk_nil 2 18261995212307 325523830444800 69 NB (by decide +kernel) rfl (by decide))

private theorem near752 : Good 2 306083919449 5451340708320 73 NB :=
  (chkN_sound [] sk_nil 2 306083919449 5451340708320 73 NB (by decide +kernel) rfl (by decide))

private theorem near753 : Good 2 4432478897 78896775360 75 NB :=
  (chkN_sound [] sk_nil 2 4432478897 78896775360 75 NB (by decide +kernel) rfl (by decide))

private theorem near754 : Good 2 23620680042113 420519812668800 75 NB :=
  (chkN_sound [] sk_nil 2 23620680042113 420519812668800 75 NB (by decide +kernel) rfl (by decide))

private theorem near755 : Good 2 1724309643074249 30697947390995040 75 NB :=
  (chkN_sound [] sk_nil 2 1724309643074249 30697947390995040 75 NB (by decide +kernel) rfl (by decide))

private theorem near756 : Good 2 4796792231 85293811200 81 NB :=
  (chkN_sound [] sk_nil 2 4796792231 85293811200 81 NB (by decide +kernel) rfl (by decide))

private theorem near757 : Good 2 29936780313671 532403969510400 81 NB :=
  (chkN_sound [] sk_nil 2 29936780313671 532403969510400 81 NB (by decide +kernel) rfl (by decide))

private theorem near758 : Good 2 2365005644780009 42059914657494240 81 NB :=
  (chkN_sound [] sk_nil 2 2365005644780009 42059914657494240 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near759 : Good 3 60718889 1066172640 21 NB :=
  (good_split (chkN_sound [(2, 102068452409, 1837015458720, 43), (2, 134128025801, 2406351648480, 49), (2, 211362452609, 3775317318240, 61), (2, 4068165563, 72499739520, 69), (2, 18261995212307, 325523830444800, 69), (2, 306083919449, 5451340708320, 73), (2, 4432478897, 78896775360, 75), (2, 23620680042113, 420519812668800, 75), (2, 1724309643074249, 30697947390995040, 75), (2, 4796792231, 85293811200, 81), (2, 29936780313671, 532403969510400, 81), (2, 2365005644780009, 42059914657494240, 81)] (sk_cons near747 (sk_cons near748 (sk_cons near749 (sk_cons near750 (sk_cons near751 (sk_cons near752 (sk_cons near753 (sk_cons near754 (sk_cons near755 (sk_cons near756 (sk_cons near757 (sk_cons near758 sk_nil)))))))))))) 3 60718889 1066172640 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 60718889 1066172640 81 NB (by decide +kernel) rfl (by decide)))

private theorem near760 : Good 2 48420217314161 871099296749760 49 NB :=
  (chkN_sound [] sk_nil 2 48420217314161 871099296749760 49 NB (by decide +kernel) rfl (by decide))

private theorem near761 : Good 2 1731641995391 30876359654400 81 NB :=
  (chkN_sound [] sk_nil 2 1731641995391 30876359654400 81 NB (by decide +kernel) rfl (by decide))

private theorem near762 : Good 2 173624509436609 3091881464892480 91 NB :=
  (chkN_sound [] sk_nil 2 173624509436609 3091881464892480 91 NB (by decide +kernel) rfl (by decide))

private theorem near763 : Good 2 223601012594729 3976489168991040 103 NB :=
  (chkN_sound [] sk_nil 2 223601012594729 3976489168991040 103 NB (by decide +kernel) rfl (by decide))

private theorem near764 : Good 2 2257710449687 40139267550720 105 NB :=
  (chkN_sound [] sk_nil 2 2257710449687 40139267550720 105 NB (by decide +kernel) rfl (by decide))

private theorem near765 : Good 2 2783778903983 49402175447040 129 NB :=
  (chkN_sound [] sk_nil 2 2783778903983 49402175447040 129 NB (by decide +kernel) rfl (by decide))

private theorem near766 : Good 3 21919518929 385954495680 21 NB :=
  (chkN_sound [(2, 48420217314161, 871099296749760, 49), (2, 1731641995391, 30876359654400, 81), (2, 173624509436609, 3091881464892480, 91), (2, 223601012594729, 3976489168991040, 103), (2, 2257710449687, 40139267550720, 105), (2, 2783778903983, 49402175447040, 129)] (sk_cons near760 (sk_cons near761 (sk_cons near762 (sk_cons near763 (sk_cons near764 (sk_cons near765 sk_nil)))))) 3 21919518929 385954495680 21 NB (by decide +kernel) rfl (by decide))

private theorem near767 : Good 2 3298865679295571 58746174888408072 91 NB :=
  (chkN_sound [] sk_nil 2 3298865679295571 58746174888408072 91 NB (by decide +kernel) rfl (by decide))

private theorem near768 : Good 2 4248419239299851 75553843449665256 103 NB :=
  (chkN_sound [] sk_nil 2 4248419239299851 75553843449665256 103 NB (by decide +kernel) rfl (by decide))

private theorem near769 : Good 2 42896498544053 762651627561408 105 NB :=
  (chkN_sound [] sk_nil 2 42896498544053 762651627561408 105 NB (by decide +kernel) rfl (by decide))

private theorem near770 : Good 2 52891799175677 938648156998656 129 NB :=
  (chkN_sound [] sk_nil 2 52891799175677 938648156998656 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near771 : Good 3 416470859651 7333188726552 21 NB :=
  (good_split (chkN_sound [(2, 3298865679295571, 58746174888408072, 91), (2, 4248419239299851, 75553843449665256, 103), (2, 42896498544053, 762651627561408, 105), (2, 52891799175677, 938648156998656, 129)] (sk_cons near767 (sk_cons near768 (sk_cons near769 (sk_cons near770 sk_nil)))) 3 416470859651 7333188726552 21 135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 416470859651 7333188726552 135 NB (by decide +kernel) rfl (by decide)))

private theorem near772 : Good 3 894296558771 15596026686552 25 NB :=
  (chkN_sound [] sk_nil 3 894296558771 15596026686552 25 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near773 : Good 3 2687609771 46431818472 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 2687609771 46431818472 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2687609771 46431818472 63 NB (by decide +kernel) rfl (by decide)))

private theorem near774 : Good 3 99067661 1705876224 33 NB :=
  (chkN_sound [] sk_nil 3 99067661 1705876224 33 NB (by decide +kernel) rfl (by decide))

private theorem near775 : Good 3 118242047 2025728016 39 NB :=
  (chkN_sound [] sk_nil 3 118242047 2025728016 39 NB (by decide +kernel) rfl (by decide))

private theorem near776 : Good 3 161873362343 2775247381920 39 NB :=
  (chkN_sound [] sk_nil 3 161873362343 2775247381920 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near777 : Good 4 3195731 53308632 13 NB :=
  (good_split (chkN_sound [(3, 923566259, 16365750024, 19), (3, 266910648851, 4730661312312, 19), (3, 60718889, 1066172640, 21), (3, 21919518929, 385954495680, 21), (3, 416470859651, 7333188726552, 21), (3, 894296558771, 15596026686552, 25), (3, 2687609771, 46431818472, 31), (3, 99067661, 1705876224, 33), (3, 118242047, 2025728016, 39), (3, 161873362343, 2775247381920, 39)] (sk_cons near742 (sk_cons near746 (sk_cons near759 (sk_cons near766 (sk_cons near771 (sk_cons near772 (sk_cons near773 (sk_cons near774 (sk_cons near775 (sk_cons near776 sk_nil)))))))))) 4 3195731 53308632 13 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 3195731 53308632 39 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near778 : Good 2 51212672627809 920516035758215 73 NB :=
  (good_split (chkN_sound [] sk_nil 2 51212672627809 920516035758215 73 1157 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 51212672627809 920516035758215 1157 NB (by decide +kernel) rfl (by decide)))

private theorem near779 : Good 2 741623705977 13322547750070 75 NB :=
  (chkN_sound [] sk_nil 2 741623705977 13322547750070 75 NB (by decide +kernel) rfl (by decide))

private theorem near780 : Good 2 54138530536321 972726020184165 75 NB :=
  (chkN_sound [] sk_nil 2 54138530536321 972726020184165 75 NB (by decide +kernel) rfl (by decide))

private theorem near781 : Good 2 802579079071 14402754324400 81 NB :=
  (chkN_sound [] sk_nil 2 802579079071 14402754324400 81 NB (by decide +kernel) rfl (by decide))

private theorem near782 : Good 2 80471251712929 1442255811159605 91 NB :=
  (chkN_sound [] sk_nil 2 80471251712929 1442255811159605 91 NB (by decide +kernel) rfl (by decide))

private theorem near783 : Good 2 103634293488649 1854894722553665 103 NB :=
  (chkN_sound [] sk_nil 2 103634293488649 1854894722553665 103 NB (by decide +kernel) rfl (by decide))

private theorem near784 : Good 2 1046400571447 18723580621720 105 NB :=
  (chkN_sound [] sk_nil 2 1046400571447 18723580621720 105 NB (by decide +kernel) rfl (by decide))

private theorem near785 : Good 2 107779258859041 1928708838466215 105 NB :=
  (chkN_sound [] sk_nil 2 107779258859041 1928708838466215 105 NB (by decide +kernel) rfl (by decide))

private theorem near786 : Good 2 1147992859937 20523924912270 115 NB :=
  (chkN_sound [] sk_nil 2 1147992859937 20523924912270 115 NB (by decide +kernel) rfl (by decide))

private theorem near787 : Good 2 129723193172881 2319383549515565 115 NB :=
  (chkN_sound [] sk_nil 2 129723193172881 2319383549515565 115 NB (by decide +kernel) rfl (by decide))

private theorem near788 : Good 2 1534043556199 27365233216360 153 NB :=
  (chkN_sound [] sk_nil 2 1534043556199 27365233216360 153 NB (by decide +kernel) rfl (by decide))

private theorem near789 : Good 2 1594998929293 28445439790690 159 NB :=
  (chkN_sound [] sk_nil 2 1594998929293 28445439790690 159 NB (by decide +kernel) rfl (by decide))

private theorem near790 : Good 2 250414831899001 4466114081567385 159 NB :=
  (chkN_sound [] sk_nil 2 250414831899001 4466114081567385 159 NB (by decide +kernel) rfl (by decide))

private theorem near791 : Good 2 1655954302387 29525646365020 165 NB :=
  (chkN_sound [] sk_nil 2 1655954302387 29525646365020 165 NB (by decide +kernel) rfl (by decide))

private theorem near792 : Good 2 283330733369761 5051225975996135 169 NB :=
  (chkN_sound [] sk_nil 2 283330733369761 5051225975996135 169 NB (by decide +kernel) rfl (by decide))

private theorem near793 : Good 2 1757546590877 31325990655570 175 NB :=
  (chkN_sound [] sk_nil 2 1757546590877 31325990655570 175 NB (by decide +kernel) rfl (by decide))

private theorem near794 : Good 2 304055560221721 5419576417842665 175 NB :=
  (chkN_sound [] sk_nil 2 304055560221721 5419576417842665 175 NB (by decide +kernel) rfl (by decide))

private theorem near795 : Good 2 332826496322089 5930874196358865 183 NB :=
  (chkN_sound [] sk_nil 2 332826496322089 5930874196358865 183 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near796 : Good 3 10159228849 180034429055 19 NB :=
  (good_split (chkN_sound [(2, 51212672627809, 920516035758215, 73), (2, 741623705977, 13322547750070, 75), (2, 54138530536321, 972726020184165, 75), (2, 802579079071, 14402754324400, 81), (2, 80471251712929, 1442255811159605, 91), (2, 103634293488649, 1854894722553665, 103), (2, 1046400571447, 18723580621720, 105), (2, 107779258859041, 1928708838466215, 105), (2, 1147992859937, 20523924912270, 115), (2, 129723193172881, 2319383549515565, 115)] (sk_cons near778 (sk_cons near779 (sk_cons near780 (sk_cons near781 (sk_cons near782 (sk_cons near783 (sk_cons near784 (sk_cons near785 (sk_cons near786 (sk_cons near787 sk_nil)))))))))) 3 10159228849 180034429055 19 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 1534043556199, 27365233216360, 153), (2, 1594998929293, 28445439790690, 159), (2, 250414831899001, 4466114081567385, 159), (2, 1655954302387, 29525646365020, 165), (2, 283330733369761, 5051225975996135, 169), (2, 1757546590877, 31325990655570, 175), (2, 304055560221721, 5419576417842665, 175), (2, 332826496322089, 5930874196358865, 183)] (sk_cons near788 (sk_cons near789 (sk_cons near790 (sk_cons near791 (sk_cons near792 (sk_cons near793 (sk_cons near794 (sk_cons near795 sk_nil)))))))) 3 10159228849 180034429055 115 NB (by decide +kernel) rfl (by decide)))

private theorem near797 : Good 2 214329251027353 3850997426348410 75 NB :=
  (chkN_sound [] sk_nil 2 214329251027353 3850997426348410 75 NB (by decide +kernel) rfl (by decide))

private theorem near798 : Good 2 231945353851519 4163240460917200 81 NB :=
  (chkN_sound [] sk_nil 2 231945353851519 4163240460917200 81 NB (by decide +kernel) rfl (by decide))

private theorem near799 : Good 2 443338587741511 7910156875742680 153 NB :=
  (chkN_sound [] sk_nil 2 443338587741511 7910156875742680 153 NB (by decide +kernel) rfl (by decide))

private theorem near800 : Good 2 460954690565677 8222399910311470 159 NB :=
  (chkN_sound [] sk_nil 2 460954690565677 8222399910311470 159 NB (by decide +kernel) rfl (by decide))

private theorem near801 : Good 2 478570793389843 8534642944880260 165 NB :=
  (chkN_sound [] sk_nil 2 478570793389843 8534642944880260 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near802 : Good 3 2936017137361 52040505761465 19 NB :=
  (good_split (chkN_sound [(2, 214329251027353, 3850997426348410, 75), (2, 231945353851519, 4163240460917200, 81), (2, 443338587741511, 7910156875742680, 153), (2, 460954690565677, 8222399910311470, 159), (2, 478570793389843, 8534642944880260, 165)] (sk_cons near797 (sk_cons near798 (sk_cons near799 (sk_cons near800 (sk_cons near801 sk_nil))))) 3 2936017137361 52040505761465 19 195 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2936017137361 52040505761465 195 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near803 : Good 2 1122752976499 20208424837900 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 1763 3483 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 3483 5203 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 5203 6923 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 1122752976499 20208424837900 6923 8643 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1122752976499 20208424837900 8643 NB (by decide +kernel) rfl (by decide)))))))

set_option maxHeartbeats 3000000 in
private theorem near804 : Good 2 1234961483371 22202291478900 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 1234961483371 22202291478900 45 1345 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1234961483371 22202291478900 1345 NB (by decide +kernel) rfl (by decide)))

private theorem near805 : Good 2 31391665613 562974110400 49 NB :=
  (chkN_sound [] sk_nil 2 31391665613 562974110400 49 NB (by decide +kernel) rfl (by decide))

private theorem near806 : Good 2 1475408283811 26471511816100 49 NB :=
  (chkN_sound [] sk_nil 2 1475408283811 26471511816100 49 NB (by decide +kernel) rfl (by decide))

private theorem near807 : Good 2 2324986978699 41531069269300 61 NB :=
  (chkN_sound [] sk_nil 2 2324986978699 41531069269300 61 NB (by decide +kernel) rfl (by decide))

private theorem near808 : Good 2 137174231743241 2450344815516000 61 NB :=
  (chkN_sound [] sk_nil 2 137174231743241 2450344815516000 61 NB (by decide +kernel) rfl (by decide))

private theorem near809 : Good 2 40742374519 727174892600 63 NB :=
  (chkN_sound [] sk_nil 2 40742374519 727174892600 63 NB (by decide +kernel) rfl (by decide))

private theorem near810 : Good 2 2485284845659 44369397075900 63 NB :=
  (chkN_sound [] sk_nil 2 2485284845659 44369397075900 63 NB (by decide +kernel) rfl (by decide))

private theorem near811 : Good 2 151602375585199 2706544950257200 63 NB :=
  (chkN_sound [] sk_nil 2 151602375585199 2706544950257200 63 NB (by decide +kernel) rfl (by decide))

private theorem near812 : Good 2 44749821193 797546656400 69 NB :=
  (chkN_sound [] sk_nil 2 44749821193 797546656400 69 NB (by decide +kernel) rfl (by decide))

private theorem near813 : Good 2 200881947335377 3580984487236000 69 NB :=
  (chkN_sound [] sk_nil 2 200881947335377 3580984487236000 69 NB (by decide +kernel) rfl (by decide))

private theorem near814 : Good 2 13459090471470259 239925972373439300 69 NB :=
  (chkN_sound [] sk_nil 2 13459090471470259 239925972373439300 69 NB (by decide +kernel) rfl (by decide))

private theorem near815 : Good 2 329304583450381 5856807328528000 81 NB :=
  (chkN_sound [] sk_nil 2 329304583450381 5856807328528000 81 NB (by decide +kernel) rfl (by decide))

private theorem near816 : Good 2 5290497517459 93958033300300 91 NB :=
  (chkN_sound [] sk_nil 2 5290497517459 93958033300300 91 NB (by decide +kernel) rfl (by decide))

private theorem near817 : Good 2 67458685679 1196319984600 103 NB :=
  (chkN_sound [] sk_nil 2 67458685679 1196319984600 103 NB (by decide +kernel) rfl (by decide))

private theorem near818 : Good 2 6813327253579 120840047071900 103 NB :=
  (chkN_sound [] sk_nil 2 6813327253579 120840047071900 103 NB (by decide +kernel) rfl (by decide))

private theorem near819 : Good 2 688146052611479 12204856482889200 103 NB :=
  (chkN_sound [] sk_nil 2 688146052611479 12204856482889200 103 NB (by decide +kernel) rfl (by decide))

private theorem near820 : Good 2 68794501237 1219777239200 105 NB :=
  (chkN_sound [] sk_nil 2 68794501237 1219777239200 105 NB (by decide +kernel) rfl (by decide))

private theorem near821 : Good 2 7085833627411 125648784264900 105 NB :=
  (chkN_sound [] sk_nil 2 7085833627411 125648784264900 105 NB (by decide +kernel) rfl (by decide))

private theorem near822 : Good 2 729840863623333 12941836507912000 105 NB :=
  (chkN_sound [] sk_nil 2 729840863623333 12941836507912000 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near823 : Good 3 667907779 11728627300 21 NB :=
  (good_split (chkN_sound [(2, 1122752976499, 20208424837900, 43), (2, 1234961483371, 22202291478900, 45), (2, 31391665613, 562974110400, 49), (2, 1475408283811, 26471511816100, 49), (2, 2324986978699, 41531069269300, 61), (2, 137174231743241, 2450344815516000, 61), (2, 40742374519, 727174892600, 63), (2, 2485284845659, 44369397075900, 63), (2, 151602375585199, 2706544950257200, 63), (2, 44749821193, 797546656400, 69), (2, 200881947335377, 3580984487236000, 69), (2, 13459090471470259, 239925972373439300, 69)] (sk_cons near803 (sk_cons near804 (sk_cons near805 (sk_cons near806 (sk_cons near807 (sk_cons near808 (sk_cons near809 (sk_cons near810 (sk_cons near811 (sk_cons near812 (sk_cons near813 (sk_cons near814 sk_nil)))))))))))) 3 667907779 11728627300 21 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [(2, 329304583450381, 5856807328528000, 81), (2, 5290497517459, 93958033300300, 91), (2, 67458685679, 1196319984600, 103), (2, 6813327253579, 120840047071900, 103), (2, 688146052611479, 12204856482889200, 103), (2, 68794501237, 1219777239200, 105), (2, 7085833627411, 125648784264900, 105), (2, 729840863623333, 12941836507912000, 105)] (sk_cons near815 (sk_cons near816 (sk_cons near817 (sk_cons near818 (sk_cons near819 (sk_cons near820 (sk_cons near821 (sk_cons near822 sk_nil)))))))) 3 667907779 11728627300 69 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near824 : Good 2 28032757392409 504282300096705 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 28032757392409 504282300096705 49 1709 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 28032757392409 504282300096705 1709 NB (by decide +kernel) rfl (by decide)))

private theorem near825 : Good 2 63971539164841 1142399379882345 73 NB :=
  (chkN_sound [] sk_nil 2 63971539164841 1142399379882345 73 NB (by decide +kernel) rfl (by decide))

private theorem near826 : Good 2 926388089473 16533845904810 75 NB :=
  (chkN_sound [] sk_nil 2 926388089473 16533845904810 75 NB (by decide +kernel) rfl (by decide))

private theorem near827 : Good 2 4936722128801617 88125398672637300 75 NB :=
  (chkN_sound [] sk_nil 2 4936722128801617 88125398672637300 75 NB (by decide +kernel) rfl (by decide))

private theorem near828 : Good 2 1002529576279 17874428005200 81 NB :=
  (chkN_sound [] sk_nil 2 1002529576279 17874428005200 81 NB (by decide +kernel) rfl (by decide))

private theorem near829 : Good 2 6256787085557239 111572179608458400 81 NB :=
  (chkN_sound [] sk_nil 2 6256787085557239 111572179608458400 81 NB (by decide +kernel) rfl (by decide))

private theorem near830 : Good 2 100519452831721 1789900534370715 91 NB :=
  (chkN_sound [] sk_nil 2 100519452831721 1789900534370715 91 NB (by decide +kernel) rfl (by decide))

private theorem near831 : Good 2 129453217818001 2302002896719695 103 NB :=
  (chkN_sound [] sk_nil 2 129453217818001 2302002896719695 103 NB (by decide +kernel) rfl (by decide))

private theorem near832 : Good 2 1307095523503 23236756406760 105 NB :=
  (chkN_sound [] sk_nil 2 1307095523503 23236756406760 105 NB (by decide +kernel) rfl (by decide))

private theorem near833 : Good 2 162041774170969 2878453199887395 115 NB :=
  (chkN_sound [] sk_nil 2 162041774170969 2878453199887395 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near834 : Good 3 12690247801 223430350065 21 NB :=
  (good_split (chkN_sound [(2, 28032757392409, 504282300096705, 49), (2, 63971539164841, 1142399379882345, 73), (2, 926388089473, 16533845904810, 75), (2, 4936722128801617, 88125398672637300, 75), (2, 1002529576279, 17874428005200, 81), (2, 6256787085557239, 111572179608458400, 81), (2, 100519452831721, 1789900534370715, 91), (2, 129453217818001, 2302002896719695, 103), (2, 1307095523503, 23236756406760, 105), (2, 162041774170969, 2878453199887395, 115)] (sk_cons near824 (sk_cons near825 (sk_cons near826 (sk_cons near827 (sk_cons near828 (sk_cons near829 (sk_cons near830 (sk_cons near831 (sk_cons near832 (sk_cons near833 sk_nil)))))))))) 3 12690247801 223430350065 21 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12690247801 223430350065 115 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near835 : Good 2 11332391286293 203796627964800 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 11332391286293 203796627964800 49 1469 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 11332391286293 203796627964800 1469 NB (by decide +kernel) rfl (by decide)))

private theorem near836 : Good 2 14707997201359 263237311121200 63 NB :=
  (chkN_sound [] sk_nil 2 14707997201359 263237311121200 63 NB (by decide +kernel) rfl (by decide))

private theorem near837 : Good 2 897187829282899 16061721741475800 63 NB :=
  (chkN_sound [] sk_nil 2 897187829282899 16061721741475800 63 NB (by decide +kernel) rfl (by decide))

private theorem near838 : Good 2 16154685450673 288711889616800 69 NB :=
  (chkN_sound [] sk_nil 2 16154685450673 288711889616800 69 NB (by decide +kernel) rfl (by decide))

private theorem near839 : Good 2 1215459244131979 21708586641333800 73 NB :=
  (chkN_sound [] sk_nil 2 1215459244131979 21708586641333800 73 NB (by decide +kernel) rfl (by decide))

private theorem near840 : Good 2 17601373699987 314186468112400 75 NB :=
  (chkN_sound [] sk_nil 2 17601373699987 314186468112400 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near841 : Good 3 241114708219 4245763082600 21 NB :=
  (good_split (chkN_sound [(2, 11332391286293, 203796627964800, 49), (2, 14707997201359, 263237311121200, 63), (2, 897187829282899, 16061721741475800, 63), (2, 16154685450673, 288711889616800, 69), (2, 1215459244131979, 21708586641333800, 73), (2, 17601373699987, 314186468112400, 75)] (sk_cons near835 (sk_cons near836 (sk_cons near837 (sk_cons near838 (sk_cons near839 (sk_cons near840 sk_nil)))))) 3 241114708219 4245763082600 21 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 241114708219 4245763082600 79 NB (by decide +kernel) rfl (by decide)))

private theorem near842 : Good 2 279451946825821 5001545270047430 63 NB :=
  (chkN_sound [] sk_nil 2 279451946825821 5001545270047430 63 NB (by decide +kernel) rfl (by decide))

private theorem near843 : Good 2 334426100299753 5969586290056610 75 NB :=
  (chkN_sound [] sk_nil 2 334426100299753 5969586290056610 75 NB (by decide +kernel) rfl (by decide))

private theorem near844 : Good 2 361913177036719 6453606800061200 81 NB :=
  (chkN_sound [] sk_nil 2 361913177036719 6453606800061200 81 NB (by decide +kernel) rfl (by decide))

private theorem near845 : Good 2 462699125072261 8228348670078030 103 NB :=
  (chkN_sound [] sk_nil 2 462699125072261 8228348670078030 103 NB (by decide +kernel) rfl (by decide))

private theorem near846 : Good 2 471861483984583 8389688840079560 105 NB :=
  (chkN_sound [] sk_nil 2 471861483984583 8389688840079560 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near847 : Good 3 4581179456161 80670085000765 21 NB :=
  (good_split (chkN_sound [(2, 279451946825821, 5001545270047430, 63), (2, 334426100299753, 5969586290056610, 75), (2, 361913177036719, 6453606800061200, 81), (2, 462699125072261, 8228348670078030, 103), (2, 471861483984583, 8389688840079560, 105)] (sk_cons near842 (sk_cons near843 (sk_cons near844 (sk_cons near845 (sk_cons near846 sk_nil))))) 3 4581179456161 80670085000765 21 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4581179456161 80670085000765 109 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near848 : Good 2 25064118233 450379288320 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 25064118233 450379288320 33 1041 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 25064118233 450379288320 1041 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near849 : Good 2 24086617621913 433264875363840 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 24086617621913 433264875363840 33 1635 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24086617621913 433264875363840 1635 NB (by decide +kernel) rfl (by decide)))

private theorem near850 : Good 2 2764168789648343 49263063604904760 45 NB :=
  (chkN_sound [] sk_nil 2 2764168789648343 49263063604904760 45 NB (by decide +kernel) rfl (by decide))

private theorem near851 : Good 2 1786020554087 31765814179320 49 NB :=
  (chkN_sound [] sk_nil 2 1786020554087 31765814179320 49 NB (by decide +kernel) rfl (by decide))

private theorem near852 : Good 2 2814457921583 49837283123160 61 NB :=
  (chkN_sound [] sk_nil 2 2814457921583 49837283123160 61 NB (by decide +kernel) rfl (by decide))

private theorem near853 : Good 2 49319716523 872609871120 63 NB :=
  (chkN_sound [] sk_nil 2 49319716523 872609871120 63 NB (by decide +kernel) rfl (by decide))

private theorem near854 : Good 2 11194638576107063 198119104433179800 63 NB :=
  (chkN_sound [] sk_nil 2 11194638576107063 198119104433179800 63 NB (by decide +kernel) rfl (by decide))

private theorem near855 : Good 2 54170836181 957055987680 69 NB :=
  (chkN_sound [] sk_nil 2 54170836181 957055987680 69 NB (by decide +kernel) rfl (by decide))

private theorem near856 : Good 2 243172883616509 4297181384683200 69 NB :=
  (chkN_sound [] sk_nil 2 243172883616509 4297181384683200 69 NB (by decide +kernel) rfl (by decide))

private theorem near857 : Good 2 16292583202306103 287911166848127160 69 NB :=
  (chkN_sound [] sk_nil 2 16292583202306103 287911166848127160 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near858 : Good 3 808519943 14074352760 25 NB :=
  (good_split (chkN_sound [(2, 25064118233, 450379288320, 33), (2, 24086617621913, 433264875363840, 33), (2, 2764168789648343, 49263063604904760, 45), (2, 1786020554087, 31765814179320, 49), (2, 2814457921583, 49837283123160, 61), (2, 49319716523, 872609871120, 63), (2, 11194638576107063, 198119104433179800, 63), (2, 54170836181, 957055987680, 69), (2, 243172883616509, 4297181384683200, 69), (2, 16292583202306103, 287911166848127160, 69)] (sk_cons near848 (sk_cons near849 (sk_cons near850 (sk_cons near851 (sk_cons near852 (sk_cons near853 (sk_cons near854 (sk_cons near855 (sk_cons near856 (sk_cons near857 sk_nil)))))))))) 3 808519943 14074352760 25 69 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 808519943 14074352760 69 NB (by decide +kernel) rfl (by decide)))

private theorem near859 : Good 2 31222614638831 551996115247200 75 NB :=
  (chkN_sound [] sk_nil 2 31222614638831 551996115247200 75 NB (by decide +kernel) rfl (by decide))

private theorem near860 : Good 2 33788856937913 596752557024000 81 NB :=
  (chkN_sound [] sk_nil 2 33788856937913 596752557024000 81 NB (by decide +kernel) rfl (by decide))

private theorem near861 : Good 2 2946473866395983 52014444751604400 85 NB :=
  (chkN_sound [] sk_nil 2 2946473866395983 52014444751604400 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near862 : Good 3 427707049847 7459406962800 25 NB :=
  (good_split (chkN_sound [(2, 31222614638831, 551996115247200, 75), (2, 33788856937913, 596752557024000, 81), (2, 2946473866395983, 52014444751604400, 85)] (sk_cons near859 (sk_cons near860 (sk_cons near861 sk_nil))) 3 427707049847 7459406962800 25 87 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 427707049847 7459406962800 87 NB (by decide +kernel) rfl (by decide)))

private theorem near863 : Good 3 9837262146481 171566946575765 25 NB :=
  (chkN_sound [] sk_nil 3 9837262146481 171566946575765 25 NB (by decide +kernel) rfl (by decide))

private theorem near864 : Good 2 2251938959501 39707267724150 49 NB :=
  (chkN_sound [] sk_nil 2 2251938959501 39707267724150 49 NB (by decide +kernel) rfl (by decide))

private theorem near865 : Good 2 3548664335909 62296603903950 61 NB :=
  (chkN_sound [] sk_nil 2 3548664335909 62296603903950 61 NB (by decide +kernel) rfl (by decide))

private theorem near866 : Good 2 62185729529 1090762338900 63 NB :=
  (chkN_sound [] sk_nil 2 62185729529 1090762338900 63 NB (by decide +kernel) rfl (by decide))

private theorem near867 : Good 2 14114979074221949 247648880541474750 63 NB :=
  (chkN_sound [] sk_nil 2 14114979074221949 247648880541474750 63 NB (by decide +kernel) rfl (by decide))

private theorem near868 : Good 2 68302358663 1196319984600 69 NB :=
  (chkN_sound [] sk_nil 2 68302358663 1196319984600 69 NB (by decide +kernel) rfl (by decide))

private theorem near869 : Good 2 306609288038207 5371476730854000 69 NB :=
  (chkN_sound [] sk_nil 2 306609288038207 5371476730854000 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near870 : Good 3 1019438189 17592940950 31 NB :=
  (good_split (chkN_sound [(2, 2251938959501, 39707267724150, 49), (2, 3548664335909, 62296603903950, 61), (2, 62185729529, 1090762338900, 63), (2, 14114979074221949, 247648880541474750, 63), (2, 68302358663, 1196319984600, 69), (2, 306609288038207, 5371476730854000, 69)] (sk_cons near864 (sk_cons near865 (sk_cons near866 (sk_cons near867 (sk_cons near868 (sk_cons near869 sk_nil)))))) 3 1019438189 17592940950 31 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1019438189 17592940950 71 NB (by decide +kernel) rfl (by decide)))

private theorem near871 : Good 2 49696592275561 880076901690545 43 NB :=
  (chkN_sound [] sk_nil 2 49696592275561 880076901690545 43 NB (by decide +kernel) rfl (by decide))

private theorem near872 : Good 2 54663295132369 966909793906095 45 NB :=
  (chkN_sound [] sk_nil 2 54663295132369 966909793906095 45 NB (by decide +kernel) rfl (by decide))

private theorem near873 : Good 2 1389494251607 24517522507920 49 NB :=
  (chkN_sound [] sk_nil 2 1389494251607 24517522507920 49 NB (by decide +kernel) rfl (by decide))

private theorem near874 : Good 2 65306229825529 1152834339591155 49 NB :=
  (chkN_sound [] sk_nil 2 65306229825529 1152834339591155 49 NB (by decide +kernel) rfl (by decide))

private theorem near875 : Good 2 3069392801799863 54183724742503200 49 NB :=
  (chkN_sound [] sk_nil 2 3069392801799863 54183724742503200 49 NB (by decide +kernel) rfl (by decide))

private theorem near876 : Good 2 1744258741379 30646903134900 61 NB :=
  (chkN_sound [] sk_nil 2 1744258741379 30646903134900 61 NB (by decide +kernel) rfl (by decide))

private theorem near877 : Good 2 102911265741361 1808678066678015 61 NB :=
  (chkN_sound [] sk_nil 2 102911265741361 1808678066678015 61 NB (by decide +kernel) rfl (by decide))

private theorem near878 : Good 2 1803386156341 31668466572730 63 NB :=
  (chkN_sound [] sk_nil 2 1803386156341 31668466572730 63 NB (by decide +kernel) rfl (by decide))

private theorem near879 : Good 2 110006555536801 1932287242655445 63 NB :=
  (chkN_sound [] sk_nil 2 110006555536801 1932287242655445 63 NB (by decide +kernel) rfl (by decide))

private theorem near880 : Good 2 6710399887744861 117870032583701060 63 NB :=
  (chkN_sound [] sk_nil 2 6710399887744861 117870032583701060 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near881 : Good 3 29563707481 510781718915 31 NB :=
  (good_split (chkN_sound [(2, 49696592275561, 880076901690545, 43), (2, 54663295132369, 966909793906095, 45), (2, 1389494251607, 24517522507920, 49), (2, 65306229825529, 1152834339591155, 49), (2, 3069392801799863, 54183724742503200, 49), (2, 1744258741379, 30646903134900, 61), (2, 102911265741361, 1808678066678015, 61), (2, 1803386156341, 31668466572730, 63), (2, 110006555536801, 1932287242655445, 63), (2, 6710399887744861, 117870032583701060, 63)] (sk_cons near871 (sk_cons near872 (sk_cons near873 (sk_cons near874 (sk_cons near875 (sk_cons near876 (sk_cons near877 (sk_cons near878 (sk_cons near879 (sk_cons near880 sk_nil)))))))))) 3 29563707481 510781718915 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 29563707481 510781718915 63 NB (by decide +kernel) rfl (by decide)))

private theorem near882 : Good 3 857347516949 14813256279900 31 NB :=
  (chkN_sound [] sk_nil 3 857347516949 14813256279900 31 NB (by decide +kernel) rfl (by decide))

private theorem near883 : Good 2 113140519448033 1990676454374400 49 NB :=
  (chkN_sound [] sk_nil 2 113140519448033 1990676454374400 49 NB (by decide +kernel) rfl (by decide))

private theorem near884 : Good 2 64294911989 1125948220800 61 NB :=
  (chkN_sound [] sk_nil 2 64294911989 1125948220800 61 NB (by decide +kernel) rfl (by decide))

private theorem near885 : Good 2 3793399807351 66449710830880 61 NB :=
  (chkN_sound [] sk_nil 2 3793399807351 66449710830880 61 NB (by decide +kernel) rfl (by decide))

private theorem near886 : Good 2 223810588633709 3920551704825600 61 NB :=
  (chkN_sound [] sk_nil 2 223810588633709 3920551704825600 61 NB (by decide +kernel) rfl (by decide))

private theorem near887 : Good 2 4054938432391 70991035321440 63 NB :=
  (chkN_sound [] sk_nil 2 4054938432391 70991035321440 63 NB (by decide +kernel) rfl (by decide))

private theorem near888 : Good 3 1089744271 18765803680 33 NB :=
  (chkN_sound [(2, 113140519448033, 1990676454374400, 49), (2, 64294911989, 1125948220800, 61), (2, 3793399807351, 66449710830880, 61), (2, 223810588633709, 3920551704825600, 61), (2, 4054938432391, 70991035321440, 63)] (sk_cons near883 (sk_cons near884 (sk_cons near885 (sk_cons near886 (sk_cons near887 sk_nil))))) 3 1089744271 18765803680 33 NB (by decide +kernel) rfl (by decide))

private theorem near889 : Good 3 1300662517 22284391870 39 NB :=
  (chkN_sound [] sk_nil 3 1300662517 22284391870 39 NB (by decide +kernel) rfl (by decide))

private theorem near890 : Good 3 59092261921 1010421241895 43 NB :=
  (chkN_sound [] sk_nil 3 59092261921 1010421241895 43 NB (by decide +kernel) rfl (by decide))

private theorem near891 : Good 3 64997972809 1110114573945 45 NB :=
  (chkN_sound [] sk_nil 3 64997972809 1110114573945 45 NB (by decide +kernel) rfl (by decide))

private theorem near892 : Good 3 120181251723841 2052627650204365 45 NB :=
  (chkN_sound [] sk_nil 3 120181251723841 2052627650204365 45 NB (by decide +kernel) rfl (by decide))

private theorem near893 : Good 3 77653067569 1323575590805 49 NB :=
  (chkN_sound [] sk_nil 3 77653067569 1323575590805 49 NB (by decide +kernel) rfl (by decide))

private theorem near894 : Good 3 3649694175743 62208639199200 49 NB :=
  (chkN_sound [] sk_nil 3 3649694175743 62208639199200 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near895 : Good 4 35153041 586431365 13 NB :=
  (good_split (chkN_sound [(3, 10159228849, 180034429055, 19), (3, 2936017137361, 52040505761465, 19), (3, 667907779, 11728627300, 21), (3, 12690247801, 223430350065, 21), (3, 241114708219, 4245763082600, 21), (3, 4581179456161, 80670085000765, 21), (3, 808519943, 14074352760, 25), (3, 427707049847, 7459406962800, 25), (3, 9837262146481, 171566946575765, 25), (3, 1019438189, 17592940950, 31), (3, 29563707481, 510781718915, 31), (3, 857347516949, 14813256279900, 31)] (sk_cons near796 (sk_cons near802 (sk_cons near823 (sk_cons near834 (sk_cons near841 (sk_cons near847 (sk_cons near858 (sk_cons near862 (sk_cons near863 (sk_cons near870 (sk_cons near881 (sk_cons near882 sk_nil)))))))))))) 4 35153041 586431365 13 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 1089744271, 18765803680, 33), (3, 1300662517, 22284391870, 39), (3, 59092261921, 1010421241895, 43), (3, 64997972809, 1110114573945, 45), (3, 120181251723841, 2052627650204365, 45), (3, 77653067569, 1323575590805, 49), (3, 3649694175743, 62208639199200, 49)] (sk_cons near888 (sk_cons near889 (sk_cons near890 (sk_cons near891 (sk_cons near892 (sk_cons near893 (sk_cons near894 sk_nil))))))) 4 35153041 586431365 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 35153041 586431365 49 NB (by decide +kernel) rfl (by decide))))

private theorem near896 : Good 2 89736468423217 1612038204524878 75 NB :=
  (chkN_sound [] sk_nil 2 89736468423217 1612038204524878 75 NB (by decide +kernel) rfl (by decide))

private theorem near897 : Good 2 97112068567591 1742744004891760 81 NB :=
  (chkN_sound [] sk_nil 2 97112068567591 1742744004891760 81 NB (by decide +kernel) rfl (by decide))

private theorem near898 : Good 2 185619270300079 3311213609294344 153 NB :=
  (chkN_sound [] sk_nil 2 185619270300079 3311213609294344 153 NB (by decide +kernel) rfl (by decide))

private theorem near899 : Good 2 192994870444453 3441919409661226 159 NB :=
  (chkN_sound [] sk_nil 2 192994870444453 3441919409661226 159 NB (by decide +kernel) rfl (by decide))

private theorem near900 : Good 2 200370470588827 3572625210028108 165 NB :=
  (chkN_sound [] sk_nil 2 200370470588827 3572625210028108 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near901 : Good 3 1229266690729 21784300061147 19 NB :=
  (good_split (chkN_sound [(2, 89736468423217, 1612038204524878, 75), (2, 97112068567591, 1742744004891760, 81), (2, 185619270300079, 3311213609294344, 153), (2, 192994870444453, 3441919409661226, 159), (2, 200370470588827, 3572625210028108, 165)] (sk_cons near896 (sk_cons near897 (sk_cons near898 (sk_cons near899 (sk_cons near900 sk_nil))))) 3 1229266690729 21784300061147 19 169 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1229266690729 21784300061147 169 NB (by decide +kernel) rfl (by decide)))

private theorem near902 : Good 2 135853110156379 2445234462889660 43 NB :=
  (chkN_sound [] sk_nil 2 135853110156379 2445234462889660 43 NB (by decide +kernel) rfl (by decide))

private theorem near903 : Good 2 178524402341131 3203072653941940 49 NB :=
  (chkN_sound [] sk_nil 2 178524402341131 3203072653941940 49 NB (by decide +kernel) rfl (by decide))

private theorem near904 : Good 2 4929827316799 87988703830040 63 NB :=
  (chkN_sound [] sk_nil 2 4929827316799 87988703830040 63 NB (by decide +kernel) rfl (by decide))

private theorem near905 : Good 2 300719466324739 5368730106274860 63 NB :=
  (chkN_sound [] sk_nil 2 300719466324739 5368730106274860 63 NB (by decide +kernel) rfl (by decide))

private theorem near906 : Good 2 5414728364353 96503739684560 69 NB :=
  (chkN_sound [] sk_nil 2 5414728364353 96503739684560 69 NB (by decide +kernel) rfl (by decide))

private theorem near907 : Good 2 407397696786619 7256229720693460 73 NB :=
  (chkN_sound [] sk_nil 2 407397696786619 7256229720693460 73 NB (by decide +kernel) rfl (by decide))

private theorem near908 : Good 2 5899629411907 105018775539080 75 NB :=
  (chkN_sound [] sk_nil 2 5899629411907 105018775539080 75 NB (by decide +kernel) rfl (by decide))

private theorem near909 : Good 2 430672947069211 7667789786995260 75 NB :=
  (chkN_sound [] sk_nil 2 430672947069211 7667789786995260 75 NB (by decide +kernel) rfl (by decide))

private theorem near910 : Good 2 6384530459461 113533811393600 81 NB :=
  (chkN_sound [] sk_nil 2 6384530459461 113533811393600 81 NB (by decide +kernel) rfl (by decide))

private theorem near911 : Good 2 640150199612539 11368992038426620 91 NB :=
  (chkN_sound [] sk_nil 2 640150199612539 11368992038426620 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near912 : Good 3 80816841259 1419172642420 21 NB :=
  (good_split (chkN_sound [(2, 135853110156379, 2445234462889660, 43), (2, 178524402341131, 3203072653941940, 49), (2, 4929827316799, 87988703830040, 63), (2, 300719466324739, 5368730106274860, 63), (2, 5414728364353, 96503739684560, 69), (2, 407397696786619, 7256229720693460, 73), (2, 5899629411907, 105018775539080, 75), (2, 430672947069211, 7667789786995260, 75), (2, 6384530459461, 113533811393600, 81), (2, 640150199612539, 11368992038426620, 91)] (sk_cons near902 (sk_cons near903 (sk_cons near904 (sk_cons near905 (sk_cons near906 (sk_cons near907 (sk_cons near908 (sk_cons near909 (sk_cons near910 (sk_cons near911 sk_nil)))))))))) 3 80816841259 1419172642420 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 80816841259 1419172642420 91 NB (by decide +kernel) rfl (by decide)))

private theorem near913 : Good 3 1535519983921 27035238838101 21 NB :=
  (chkN_sound [] sk_nil 3 1535519983921 27035238838101 21 NB (by decide +kernel) rfl (by decide))

private theorem near914 : Good 2 2946662849144399 52401530648716080 103 NB :=
  (chkN_sound [] sk_nil 2 2946662849144399 52401530648716080 103 NB (by decide +kernel) rfl (by decide))

private theorem near915 : Good 2 3005012608533397 53429011641828160 105 NB :=
  (chkN_sound [] sk_nil 2 3005012608533397 53429011641828160 105 NB (by decide +kernel) rfl (by decide))

private theorem near916 : Good 3 29174879694499 513740496556040 21 NB :=
  (chkN_sound [(2, 2946662849144399, 52401530648716080, 103), (2, 3005012608533397, 53429011641828160, 105)] (sk_cons near914 (sk_cons near915 sk_nil)) 3 29174879694499 513740496556040 21 NB (by decide +kernel) rfl (by decide))

private theorem near917 : Good 2 3032758306193 54496229468928 33 NB :=
  (chkN_sound [] sk_nil 2 3032758306193 54496229468928 33 NB (by decide +kernel) rfl (by decide))

private theorem near918 : Good 2 493165632952223 8707475664832152 73 NB :=
  (chkN_sound [] sk_nil 2 493165632952223 8707475664832152 73 NB (by decide +kernel) rfl (by decide))

private theorem near919 : Good 2 7141656656519 126022530646896 75 NB :=
  (chkN_sound [] sk_nil 2 7141656656519 126022530646896 75 NB (by decide +kernel) rfl (by decide))

private theorem near920 : Good 2 7728642135137 136240573672320 81 NB :=
  (chkN_sound [] sk_nil 2 7728642135137 136240573672320 81 NB (by decide +kernel) rfl (by decide))

private theorem near921 : Good 3 97830913103 1703007170904 25 NB :=
  (chkN_sound [(2, 3032758306193, 54496229468928, 33), (2, 493165632952223, 8707475664832152, 73), (2, 7141656656519, 126022530646896, 75), (2, 7728642135137, 136240573672320, 81)] (sk_cons near917 (sk_cons near918 (sk_cons near919 (sk_cons near920 sk_nil)))) 3 97830913103 1703007170904 25 NB (by decide +kernel) rfl (by decide))

private theorem near922 : Good 3 123352020869 2128758963630 31 NB :=
  (chkN_sound [] sk_nil 3 123352020869 2128758963630 31 NB (by decide +kernel) rfl (by decide))

private theorem near923 : Good 3 3577208605201 61804968577391 31 NB :=
  (chkN_sound [] sk_nil 3 3577208605201 61804968577391 31 NB (by decide +kernel) rfl (by decide))

private theorem near924 : Good 3 131859056791 2270676227872 33 NB :=
  (chkN_sound [] sk_nil 3 131859056791 2270676227872 33 NB (by decide +kernel) rfl (by decide))

private theorem near925 : Good 3 126716553576151 2184390531212864 33 NB :=
  (chkN_sound [] sk_nil 3 126716553576151 2184390531212864 33 NB (by decide +kernel) rfl (by decide))

private theorem near926 : Good 3 157380164557 2696428020598 39 NB :=
  (chkN_sound [] sk_nil 3 157380164557 2696428020598 39 NB (by decide +kernel) rfl (by decide))

private theorem near927 : Good 3 215453445278533 3694106388219260 39 NB :=
  (chkN_sound [] sk_nil 3 215453445278533 3694106388219260 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near928 : Good 4 4253517961 70958632121 13 NB :=
  (good_split (chkN_sound [(3, 1229266690729, 21784300061147, 19), (3, 80816841259, 1419172642420, 21), (3, 1535519983921, 27035238838101, 21), (3, 29174879694499, 513740496556040, 21), (3, 97830913103, 1703007170904, 25), (3, 123352020869, 2128758963630, 31), (3, 3577208605201, 61804968577391, 31), (3, 131859056791, 2270676227872, 33), (3, 126716553576151, 2184390531212864, 33), (3, 157380164557, 2696428020598, 39), (3, 215453445278533, 3694106388219260, 39)] (sk_cons near901 (sk_cons near912 (sk_cons near913 (sk_cons near916 (sk_cons near921 (sk_cons near922 (sk_cons near923 (sk_cons near924 (sk_cons near925 (sk_cons near926 (sk_cons near927 sk_nil))))))))))) 4 4253517961 70958632121 13 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4253517961 70958632121 39 NB (by decide +kernel) rfl (by decide)))

private theorem near929 : Good 3 13521933598019 239627311851408 19 NB :=
  (chkN_sound [] sk_nil 3 13521933598019 239627311851408 19 NB (by decide +kernel) rfl (by decide))

private theorem near930 : Good 3 888985253849 15610899794880 21 NB :=
  (chkN_sound [] sk_nil 3 888985253849 15610899794880 21 NB (by decide +kernel) rfl (by decide))

private theorem near931 : Good 4 46788697571 780544989744 13 NB :=
  (chkN_sound [(3, 13521933598019, 239627311851408, 19), (3, 888985253849, 15610899794880, 21)] (sk_cons near929 (sk_cons near930 sk_nil)) 4 46788697571 780544989744 13 NB (by decide +kernel) rfl (by decide))

private theorem near932 : Good 4 5661432406091 94445944195980 13 NB :=
  (chkN_sound [] sk_nil 4 5661432406091 94445944195980 13 NB (by decide +kernel) rfl (by decide))

private theorem near933 : Good 4 62275756467001 1038905386192193 13 NB :=
  (chkN_sound [] sk_nil 4 62275756467001 1038905386192193 13 NB (by decide +kernel) rfl (by decide))

private theorem near934 : Good 2 5191365941839 93262590604560 75 NB :=
  (chkN_sound [] sk_nil 2 5191365941839 93262590604560 75 NB (by decide +kernel) rfl (by decide))

private theorem near935 : Good 2 489908492785327 8788108706562120 85 NB :=
  (chkN_sound [] sk_nil 2 489908492785327 8788108706562120 85 NB (by decide +kernel) rfl (by decide))

private theorem near936 : Good 2 563298761990503 10096305585582840 91 NB :=
  (chkN_sound [] sk_nil 2 563298761990503 10096305585582840 91 NB (by decide +kernel) rfl (by decide))

private theorem near937 : Good 2 725440054420543 12984925283767320 103 NB :=
  (chkN_sound [] sk_nil 2 725440054420543 12984925283767320 103 NB (by decide +kernel) rfl (by decide))

private theorem near938 : Good 2 7324804000129 131071748957760 105 NB :=
  (chkN_sound [] sk_nil 2 7324804000129 131071748957760 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near939 : Good 3 71114601943 1260305278440 19 NB :=
  (good_split (chkN_sound [(2, 5191365941839, 93262590604560, 75), (2, 489908492785327, 8788108706562120, 85), (2, 563298761990503, 10096305585582840, 91), (2, 725440054420543, 12984925283767320, 103), (2, 7324804000129, 131071748957760, 105)] (sk_cons near934 (sk_cons near935 (sk_cons near936 (sk_cons near937 (sk_cons near938 sk_nil))))) 3 71114601943 1260305278440 19 117 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 71114601943 1260305278440 117 NB (by decide +kernel) rfl (by decide)))

private theorem near940 : Good 3 20552119961527 364302119589720 19 NB :=
  (chkN_sound [] sk_nil 3 20552119961527 364302119589720 19 NB (by decide +kernel) rfl (by decide))

private theorem near941 : Good 3 206945952367 3575654389320 31 NB :=
  (chkN_sound [] sk_nil 3 206945952367 3575654389320 31 NB (by decide +kernel) rfl (by decide))

private theorem near942 : Good 3 7330709711017 126375367073280 33 NB :=
  (chkN_sound [] sk_nil 3 7330709711017 126375367073280 33 NB (by decide +kernel) rfl (by decide))

private theorem near943 : Good 3 9104637619 155998698960 39 NB :=
  (chkN_sound [] sk_nil 3 9104637619 155998698960 39 NB (by decide +kernel) rfl (by decide))

private theorem near944 : Good 3 12464248900411 213718217575200 39 NB :=
  (chkN_sound [] sk_nil 3 12464248900411 213718217575200 39 NB (by decide +kernel) rfl (by decide))

private theorem near945 : Good 3 413645833447 7073309429160 43 NB :=
  (chkN_sound [] sk_nil 3 413645833447 7073309429160 43 NB (by decide +kernel) rfl (by decide))

private theorem near946 : Good 3 695338646024407 11890405570032600 43 NB :=
  (chkN_sound [] sk_nil 3 695338646024407 11890405570032600 43 NB (by decide +kernel) rfl (by decide))

private theorem near947 : Good 3 543571472983 9265501672440 49 NB :=
  (chkN_sound [] sk_nil 3 543571472983 9265501672440 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near948 : Good 4 246071287 4105228920 13 NB :=
  (good_split (chkN_sound [(3, 71114601943, 1260305278440, 19), (3, 20552119961527, 364302119589720, 19), (3, 206945952367, 3575654389320, 31), (3, 7330709711017, 126375367073280, 33), (3, 9104637619, 155998698960, 39), (3, 12464248900411, 213718217575200, 39), (3, 413645833447, 7073309429160, 43), (3, 695338646024407, 11890405570032600, 43), (3, 543571472983, 9265501672440, 49)] (sk_cons near939 (sk_cons near940 (sk_cons near941 (sk_cons near942 (sk_cons near943 (sk_cons near944 (sk_cons near945 (sk_cons near946 (sk_cons near947 sk_nil))))))))) 4 246071287 4105228920 13 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 246071287 4105228920 53 NB (by decide +kernel) rfl (by decide)))

private theorem near949 : Good 2 1402593294121789 25009651952242464 165 NB :=
  (chkN_sound [] sk_nil 2 1402593294121789 25009651952242464 165 NB (by decide +kernel) rfl (by decide))

private theorem near950 : Good 3 8604866835103 152497877757576 19 NB :=
  (chkN_sound [(2, 1402593294121789, 25009651952242464, 165)] (sk_cons near949 sk_nil) 3 8604866835103 152497877757576 19 NB (by decide +kernel) rfl (by decide))

private theorem near951 : Good 4 29774625727 496735758168 13 NB :=
  (chkN_sound [(3, 8604866835103, 152497877757576, 19)] (sk_cons near950 sk_nil) 4 29774625727 496735758168 13 NB (by decide +kernel) rfl (by decide))

private theorem near952 : Good 4 435930295269007 7272708608517144 13 NB :=
  (chkN_sound [] sk_nil 4 435930295269007 7272708608517144 13 NB (by decide +kernel) rfl (by decide))

private theorem near953 : Good 2 826179631739 14836417134708 49 NB :=
  (chkN_sound [] sk_nil 2 826179631739 14836417134708 49 NB (by decide +kernel) rfl (by decide))

private theorem near954 : Good 2 1885365108011 33610368103572 73 NB :=
  (chkN_sound [] sk_nil 2 1885365108011 33610368103572 73 NB (by decide +kernel) rfl (by decide))

private theorem near955 : Good 2 27302450483 486439906056 75 NB :=
  (chkN_sound [] sk_nil 2 27302450483 486439906056 75 NB (by decide +kernel) rfl (by decide))

private theorem near956 : Good 2 145494758623907 2592724699278480 75 NB :=
  (chkN_sound [] sk_nil 2 145494758623907 2592724699278480 75 NB (by decide +kernel) rfl (by decide))

private theorem near957 : Good 2 29546487509 525880979520 81 NB :=
  (chkN_sound [] sk_nil 2 29546487509 525880979520 81 NB (by decide +kernel) rfl (by decide))

private theorem near958 : Good 2 184399628543669 3282549074163840 81 NB :=
  (chkN_sound [] sk_nil 2 184399628543669 3282549074163840 81 NB (by decide +kernel) rfl (by decide))

private theorem near959 : Good 2 2576528512019 45837100877412 85 NB :=
  (chkN_sound [] sk_nil 2 2576528512019 45837100877412 85 NB (by decide +kernel) rfl (by decide))

private theorem near960 : Good 2 2962502880491 52660406586684 91 NB :=
  (chkN_sound [] sk_nil 2 2962502880491 52660406586684 91 NB (by decide +kernel) rfl (by decide))

private theorem near961 : Good 2 3815236950371 67726896649932 103 NB :=
  (chkN_sound [] sk_nil 2 3815236950371 67726896649932 103 NB (by decide +kernel) rfl (by decide))

private theorem near962 : Good 2 38522635613 683645273376 105 NB :=
  (chkN_sound [] sk_nil 2 38522635613 683645273376 105 NB (by decide +kernel) rfl (by decide))

private theorem near963 : Good 2 408686641218317 7253476350519360 105 NB :=
  (chkN_sound [] sk_nil 2 408686641218317 7253476350519360 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near964 : Good 3 374006171 6573512244 19 NB :=
  (good_split (chkN_sound [(2, 826179631739, 14836417134708, 49), (2, 1885365108011, 33610368103572, 73), (2, 27302450483, 486439906056, 75), (2, 145494758623907, 2592724699278480, 75), (2, 29546487509, 525880979520, 81), (2, 184399628543669, 3282549074163840, 81), (2, 2576528512019, 45837100877412, 85), (2, 2962502880491, 52660406586684, 91), (2, 3815236950371, 67726896649932, 103), (2, 38522635613, 683645273376, 105), (2, 408686641218317, 7253476350519360, 105)] (sk_cons near953 (sk_cons near954 (sk_cons near955 (sk_cons near956 (sk_cons near957 (sk_cons near958 (sk_cons near959 (sk_cons near960 (sk_cons near961 (sk_cons near962 (sk_cons near963 sk_nil))))))))))) 3 374006171 6573512244 19 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 374006171 6573512244 105 NB (by decide +kernel) rfl (by decide)))

private theorem near965 : Good 2 544870516215179 9715367022407436 73 NB :=
  (chkN_sound [] sk_nil 2 544870516215179 9715367022407436 73 NB (by decide +kernel) rfl (by decide))

private theorem near966 : Good 2 7890408189587 140609653756728 75 NB :=
  (chkN_sound [] sk_nil 2 7890408189587 140609653756728 75 NB (by decide +kernel) rfl (by decide))

private theorem near967 : Good 2 8538934890101 152010436493760 81 NB :=
  (chkN_sound [] sk_nil 2 8538934890101 152010436493760 81 NB (by decide +kernel) rfl (by decide))

private theorem near968 : Good 2 744616739973491 13249609670887356 85 NB :=
  (chkN_sound [] sk_nil 2 744616739973491 13249609670887356 85 NB (by decide +kernel) rfl (by decide))

private theorem near969 : Good 2 1102603478657219 19577044089940116 103 NB :=
  (chkN_sound [] sk_nil 2 1102603478657219 19577044089940116 103 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near970 : Good 3 108087783419 1900130456172 19 NB :=
  (good_split (chkN_sound [(2, 544870516215179, 9715367022407436, 73), (2, 7890408189587, 140609653756728, 75), (2, 8538934890101, 152010436493760, 81), (2, 744616739973491, 13249609670887356, 85), (2, 1102603478657219, 19577044089940116, 103)] (sk_cons near965 (sk_cons near966 (sk_cons near967 (sk_cons near968 (sk_cons near969 sk_nil))))) 3 108087783419 1900130456172 19 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 108087783419 1900130456172 103 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near971 : Good 2 762247871 13703738880 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 762247871 13703738880 33 1213 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 762247871 13703738880 1213 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near972 : Good 2 732520204031 13182996802560 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 732520204031 13182996802560 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 732520204031 13182996802560 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 732520204031 13182996802560 3473 5193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 732520204031 13182996802560 5193 6337 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 732520204031 13182996802560 6337 7341 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 732520204031 13182996802560 7341 8343 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 732520204031 13182996802560 8343 9315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 732520204031 13182996802560 9315 10323 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 732520204031 13182996802560 10323 NB (by decide +kernel) rfl (by decide))))))))))

private theorem near973 : Good 2 1499907101 26550994080 63 NB :=
  (chkN_sound [] sk_nil 2 1499907101 26550994080 63 NB (by decide +kernel) rfl (by decide))

private theorem near974 : Good 2 340450413692081 6028191226153200 63 NB :=
  (chkN_sound [] sk_nil 2 340450413692081 6028191226153200 63 NB (by decide +kernel) rfl (by decide))

private theorem near975 : Good 2 1647438947 29120445120 69 NB :=
  (chkN_sound [] sk_nil 2 1647438947 29120445120 69 NB (by decide +kernel) rfl (by decide))

private theorem near976 : Good 2 7395353433083 130750798588800 69 NB :=
  (chkN_sound [] sk_nil 2 7395353433083 130750798588800 69 NB (by decide +kernel) rfl (by decide))

private theorem near977 : Good 2 495488680016561 8760303933691440 69 NB :=
  (chkN_sound [] sk_nil 2 495488680016561 8760303933691440 69 NB (by decide +kernel) rfl (by decide))

private theorem near978 : Good 2 123951339281 2189600527920 73 NB :=
  (chkN_sound [] sk_nil 2 123951339281 2189600527920 73 NB (by decide +kernel) rfl (by decide))

private theorem near979 : Good 2 1794970793 31689896160 75 NB :=
  (chkN_sound [] sk_nil 2 1794970793 31689896160 75 NB (by decide +kernel) rfl (by decide))

private theorem near980 : Good 2 9565399355897 168907146532800 75 NB :=
  (chkN_sound [] sk_nil 2 9565399355897 168907146532800 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near981 : Good 3 24588641 428241840 21 NB :=
  (good_split (chkN_sound [(2, 762247871, 13703738880, 33), (2, 732520204031, 13182996802560, 33), (2, 1499907101, 26550994080, 63), (2, 340450413692081, 6028191226153200, 63), (2, 1647438947, 29120445120, 69), (2, 7395353433083, 130750798588800, 69), (2, 495488680016561, 8760303933691440, 69), (2, 123951339281, 2189600527920, 73), (2, 1794970793, 31689896160, 75), (2, 9565399355897, 168907146532800, 75)] (sk_cons near971 (sk_cons near972 (sk_cons near973 (sk_cons near974 (sk_cons near975 (sk_cons near976 (sk_cons near977 (sk_cons near978 (sk_cons near979 (sk_cons near980 sk_nil)))))))))) 3 24588641 428241840 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 24588641 428241840 75 NB (by decide +kernel) rfl (by decide)))

private theorem near982 : Good 2 44746433480441 792635391107040 73 NB :=
  (chkN_sound [] sk_nil 2 44746433480441 792635391107040 73 NB (by decide +kernel) rfl (by decide))

private theorem near983 : Good 2 647984456273 11471742409920 75 NB :=
  (chkN_sound [] sk_nil 2 647984456273 11471742409920 75 NB (by decide +kernel) rfl (by decide))

private theorem near984 : Good 2 3453109167478817 61144387044873600 75 NB :=
  (chkN_sound [] sk_nil 2 3453109167478817 61144387044873600 75 NB (by decide +kernel) rfl (by decide))

private theorem near985 : Good 2 701243452679 12401883686400 81 NB :=
  (chkN_sound [] sk_nil 2 701243452679 12401883686400 81 NB (by decide +kernel) rfl (by decide))

private theorem near986 : Good 2 4376460388169639 77412557970508800 81 NB :=
  (chkN_sound [] sk_nil 2 4376460388169639 77412557970508800 81 NB (by decide +kernel) rfl (by decide))

private theorem near987 : Good 2 70310751755321 1241893627646880 91 NB :=
  (chkN_sound [] sk_nil 2 70310751755321 1241893627646880 91 NB (by decide +kernel) rfl (by decide))

private theorem near988 : Good 3 8876499401 155023546080 21 NB :=
  (chkN_sound [(2, 44746433480441, 792635391107040, 73), (2, 647984456273, 11471742409920, 75), (2, 3453109167478817, 61144387044873600, 75), (2, 701243452679, 12401883686400, 81), (2, 4376460388169639, 77412557970508800, 81), (2, 70310751755321, 1241893627646880, 91)] (sk_cons near982 (sk_cons near983 (sk_cons near984 (sk_cons near985 (sk_cons near986 (sk_cons near987 sk_nil)))))) 3 8876499401 155023546080 21 NB (by decide +kernel) rfl (by decide))

private theorem near989 : Good 3 168653488619 2945468787612 21 NB :=
  (chkN_sound [] sk_nil 3 168653488619 2945468787612 21 NB (by decide +kernel) rfl (by decide))

private theorem near990 : Good 3 362153151899 6264343047612 25 NB :=
  (chkN_sound [] sk_nil 3 362153151899 6264343047612 25 NB (by decide +kernel) rfl (by decide))

private theorem near991 : Good 3 40118309 685186944 33 NB :=
  (chkN_sound [] sk_nil 3 40118309 685186944 33 NB (by decide +kernel) rfl (by decide))

private theorem near992 : Good 3 38553694949 659149840128 33 NB :=
  (chkN_sound [] sk_nil 3 38553694949 659149840128 33 NB (by decide +kernel) rfl (by decide))

private theorem near993 : Good 3 47883143 813659496 39 NB :=
  (chkN_sound [] sk_nil 3 47883143 813659496 39 NB (by decide +kernel) rfl (by decide))

private theorem near994 : Good 3 65552022767 1114713509520 39 NB :=
  (chkN_sound [] sk_nil 3 65552022767 1114713509520 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near995 : Good 4 1294139 21412092 13 NB :=
  (good_split (chkN_sound [(3, 374006171, 6573512244, 19), (3, 108087783419, 1900130456172, 19), (3, 24588641, 428241840, 21), (3, 8876499401, 155023546080, 21), (3, 168653488619, 2945468787612, 21), (3, 362153151899, 6264343047612, 25), (3, 40118309, 685186944, 33), (3, 38553694949, 659149840128, 33), (3, 47883143, 813659496, 39), (3, 65552022767, 1114713509520, 39)] (sk_cons near964 (sk_cons near970 (sk_cons near981 (sk_cons near988 (sk_cons near989 (sk_cons near990 (sk_cons near991 (sk_cons near992 (sk_cons near993 (sk_cons near994 sk_nil)))))))))) 4 1294139 21412092 13 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1294139 21412092 39 NB (by decide +kernel) rfl (by decide)))

private theorem near996 : Good 2 3303596508443 59345668538832 75 NB :=
  (chkN_sound [] sk_nil 2 3303596508443 59345668538832 75 NB (by decide +kernel) rfl (by decide))

private theorem near997 : Good 2 311759949954299 5592126307044264 85 NB :=
  (chkN_sound [] sk_nil 2 311759949954299 5592126307044264 85 NB (by decide +kernel) rfl (by decide))

private theorem near998 : Good 2 358462848539411 6424569603575448 91 NB :=
  (chkN_sound [] sk_nil 2 358462848539411 6424569603575448 91 NB (by decide +kernel) rfl (by decide))

private theorem near999 : Good 2 461643670994891 8262681391291704 103 NB :=
  (chkN_sound [] sk_nil 2 461643670994891 8262681391291704 103 NB (by decide +kernel) rfl (by decide))

private theorem near1000 : Good 2 4661238909173 83404723351872 105 NB :=
  (chkN_sound [] sk_nil 2 4661238909173 83404723351872 105 NB (by decide +kernel) rfl (by decide))

private theorem near1001 : Good 2 577857860497379 10331760105213144 115 NB :=
  (chkN_sound [] sk_nil 2 577857860497379 10331760105213144 115 NB (by decide +kernel) rfl (by decide))

private theorem near1002 : Good 2 5747352829757 102651967202304 129 NB :=
  (chkN_sound [] sk_nil 2 5747352829757 102651967202304 129 NB (by decide +kernel) rfl (by decide))

private theorem near1003 : Good 2 776616707964251 13868441162730024 133 NB :=
  (chkN_sound [] sk_nil 2 776616707964251 13868441162730024 133 NB (by decide +kernel) rfl (by decide))

private theorem near1004 : Good 2 6833466750341 121899211052736 153 NB :=
  (chkN_sound [] sk_nil 2 6833466750341 121899211052736 153 NB (by decide +kernel) rfl (by decide))

private theorem near1005 : Good 2 7104995230487 126711022015344 159 NB :=
  (chkN_sound [] sk_nil 2 7104995230487 126711022015344 159 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1006 : Good 3 45254746691 801968493768 19 NB :=
  (good_split (chkN_sound [(2, 3303596508443, 59345668538832, 75), (2, 311759949954299, 5592126307044264, 85), (2, 358462848539411, 6424569603575448, 91), (2, 461643670994891, 8262681391291704, 103), (2, 4661238909173, 83404723351872, 105), (2, 577857860497379, 10331760105213144, 115), (2, 5747352829757, 102651967202304, 129), (2, 776616707964251, 13868441162730024, 133), (2, 6833466750341, 121899211052736, 153), (2, 7104995230487, 126711022015344, 159)] (sk_cons near996 (sk_cons near997 (sk_cons near998 (sk_cons near999 (sk_cons near1000 (sk_cons near1001 (sk_cons near1002 (sk_cons near1003 (sk_cons near1004 (sk_cons near1005 sk_nil)))))))))) 3 45254746691 801968493768 19 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 45254746691 801968493768 159 NB (by decide +kernel) rfl (by decide)))

private theorem near1007 : Good 3 13078621793699 231815915652984 19 NB :=
  (chkN_sound [] sk_nil 3 13078621793699 231815915652984 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1008 : Good 2 5001354168041 90019004219040 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 5001354168041 90019004219040 43 1763 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5001354168041 90019004219040 1763 3483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5001354168041 90019004219040 3483 NB (by decide +kernel) rfl (by decide))))

private theorem near1009 : Good 2 894837765403043 15951597427833600 69 NB :=
  (chkN_sound [] sk_nil 2 894837765403043 15951597427833600 69 NB (by decide +kernel) rfl (by decide))

private theorem near1010 : Good 2 14998112053001 267131264406240 73 NB :=
  (chkN_sound [] sk_nil 2 14998112053001 267131264406240 73 NB (by decide +kernel) rfl (by decide))

private theorem near1011 : Good 2 217191465953 3866167331520 75 NB :=
  (chkN_sound [] sk_nil 2 217191465953 3866167331520 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1012 : Good 3 2975225561 52245504480 21 NB :=
  (good_split (chkN_sound [(2, 5001354168041, 90019004219040, 43), (2, 894837765403043, 15951597427833600, 69), (2, 14998112053001, 267131264406240, 73), (2, 217191465953, 3866167331520, 75)] (sk_cons near1008 (sk_cons near1009 (sk_cons near1010 (sk_cons near1011 sk_nil)))) 3 2975225561 52245504480 21 77 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2975225561 52245504480 77 NB (by decide +kernel) rfl (by decide)))

private theorem near1013 : Good 3 1074056427521 18912872621760 21 NB :=
  (chkN_sound [] sk_nil 3 1074056427521 18912872621760 21 NB (by decide +kernel) rfl (by decide))

private theorem near1014 : Good 3 20407072122899 359347192088664 21 NB :=
  (chkN_sound [] sk_nil 3 20407072122899 359347192088664 21 NB (by decide +kernel) rfl (by decide))

private theorem near1015 : Good 3 5793860303 99266458512 39 NB :=
  (chkN_sound [] sk_nil 3 5793860303 99266458512 39 NB (by decide +kernel) rfl (by decide))

private theorem near1016 : Good 3 7931794754807 135995048161440 39 NB :=
  (chkN_sound [] sk_nil 3 7931794754807 135995048161440 39 NB (by decide +kernel) rfl (by decide))

private theorem near1017 : Good 3 263229166739 4500950210952 43 NB :=
  (chkN_sound [] sk_nil 3 263229166739 4500950210952 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1018 : Good 4 156590819 2612275224 13 NB :=
  (good_split (chkN_sound [(3, 45254746691, 801968493768, 19), (3, 13078621793699, 231815915652984, 19), (3, 2975225561, 52245504480, 21), (3, 1074056427521, 18912872621760, 21), (3, 20407072122899, 359347192088664, 21), (3, 5793860303, 99266458512, 39), (3, 7931794754807, 135995048161440, 39), (3, 263229166739, 4500950210952, 43)] (sk_cons near1006 (sk_cons near1007 (sk_cons near1012 (sk_cons near1013 (sk_cons near1014 (sk_cons near1015 (sk_cons near1016 (sk_cons near1017 sk_nil)))))))) 4 156590819 2612275224 13 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 156590819 2612275224 49 NB (by decide +kernel) rfl (by decide)))

private theorem near1019 : Good 2 36339561592873 652842890585990 75 NB :=
  (chkN_sound [] sk_nil 2 36339561592873 652842890585990 75 NB (by decide +kernel) rfl (by decide))

private theorem near1020 : Good 2 39326374874479 705776097930800 81 NB :=
  (chkN_sound [] sk_nil 2 39326374874479 705776097930800 81 NB (by decide +kernel) rfl (by decide))

private theorem near1021 : Good 2 63220881127327 1129241756689280 129 NB :=
  (chkN_sound [] sk_nil 2 63220881127327 1129241756689280 129 NB (by decide +kernel) rfl (by decide))

private theorem near1022 : Good 2 74172529826549 1323330183620250 151 NB :=
  (chkN_sound [] sk_nil 2 74172529826549 1323330183620250 151 NB (by decide +kernel) rfl (by decide))

private theorem near1023 : Good 2 75168134253751 1340974586068520 153 NB :=
  (chkN_sound [] sk_nil 2 75168134253751 1340974586068520 153 NB (by decide +kernel) rfl (by decide))

private theorem near1024 : Good 2 78154947535357 1393907793413330 159 NB :=
  (chkN_sound [] sk_nil 2 78154947535357 1393907793413330 159 NB (by decide +kernel) rfl (by decide))

private theorem near1025 : Good 2 81141760816963 1446841000758140 165 NB :=
  (chkN_sound [] sk_nil 2 81141760816963 1446841000758140 165 NB (by decide +kernel) rfl (by decide))

private theorem near1026 : Good 2 86119782952973 1535063012999490 175 NB :=
  (chkN_sound [] sk_nil 2 86119782952973 1535063012999490 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1027 : Good 3 497802213601 8822201224135 19 NB :=
  (good_split (chkN_sound [(2, 36339561592873, 652842890585990, 75), (2, 39326374874479, 705776097930800, 81), (2, 63220881127327, 1129241756689280, 129), (2, 74172529826549, 1323330183620250, 151), (2, 75168134253751, 1340974586068520, 153), (2, 78154947535357, 1393907793413330, 159), (2, 81141760816963, 1446841000758140, 165), (2, 86119782952973, 1535063012999490, 175)] (sk_cons near1019 (sk_cons near1020 (sk_cons near1021 (sk_cons near1022 (sk_cons near1023 (sk_cons near1024 (sk_cons near1025 (sk_cons near1026 sk_nil)))))))) 3 497802213601 8822201224135 19 179 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 497802213601 8822201224135 179 NB (by decide +kernel) rfl (by decide)))

private theorem near1028 : Good 2 60513112685179 1087975694937300 45 NB :=
  (chkN_sound [] sk_nil 2 60513112685179 1087975694937300 45 NB (by decide +kernel) rfl (by decide))

private theorem near1029 : Good 2 72295005906739 1297179684877700 49 NB :=
  (chkN_sound [] sk_nil 2 72295005906739 1297179684877700 49 NB (by decide +kernel) rfl (by decide))

private theorem near1030 : Good 2 6721537355418809 120073894446012000 61 NB :=
  (chkN_sound [] sk_nil 2 6721537355418809 120073894446012000 61 NB (by decide +kernel) rfl (by decide))

private theorem near1031 : Good 2 1996376351431 35633646638200 63 NB :=
  (chkN_sound [] sk_nil 2 1996376351431 35633646638200 63 NB (by decide +kernel) rfl (by decide))

private theorem near1032 : Good 2 121778957437291 2174227181166300 63 NB :=
  (chkN_sound [] sk_nil 2 121778957437291 2174227181166300 63 NB (by decide +kernel) rfl (by decide))

private theorem near1033 : Good 2 7428516403674751 132628432787380400 63 NB :=
  (chkN_sound [] sk_nil 2 7428516403674751 132628432787380400 63 NB (by decide +kernel) rfl (by decide))

private theorem near1034 : Good 2 2192741238457 39082064054800 69 NB :=
  (chkN_sound [] sk_nil 2 2192741238457 39082064054800 69 NB (by decide +kernel) rfl (by decide))

private theorem near1035 : Good 2 164979232583011 2938626375179300 73 NB :=
  (chkN_sound [] sk_nil 2 164979232583011 2938626375179300 73 NB (by decide +kernel) rfl (by decide))

private theorem near1036 : Good 2 2389106125483 42530481471400 75 NB :=
  (chkN_sound [] sk_nil 2 2389106125483 42530481471400 75 NB (by decide +kernel) rfl (by decide))

private theorem near1037 : Good 2 174404747160259 3105299883648300 75 NB :=
  (chkN_sound [] sk_nil 2 174404747160259 3105299883648300 75 NB (by decide +kernel) rfl (by decide))

private theorem near1038 : Good 2 12731546542698907 226687466242562000 75 NB :=
  (chkN_sound [] sk_nil 2 12731546542698907 226687466242562000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1039 : Good 3 32727481171 574736236100 21 NB :=
  (good_split (chkN_sound [(2, 60513112685179, 1087975694937300, 45), (2, 72295005906739, 1297179684877700, 49), (2, 6721537355418809, 120073894446012000, 61), (2, 1996376351431, 35633646638200, 63), (2, 121778957437291, 2174227181166300, 63), (2, 7428516403674751, 132628432787380400, 63), (2, 2192741238457, 39082064054800, 69), (2, 164979232583011, 2938626375179300, 73), (2, 2389106125483, 42530481471400, 75), (2, 174404747160259, 3105299883648300, 75), (2, 12731546542698907, 226687466242562000, 75)] (sk_cons near1028 (sk_cons near1029 (sk_cons near1030 (sk_cons near1031 (sk_cons near1032 (sk_cons near1033 (sk_cons near1034 (sk_cons near1035 (sk_cons near1036 (sk_cons near1037 (sk_cons near1038 sk_nil))))))))))) 3 32727481171 574736236100 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32727481171 574736236100 75 NB (by decide +kernel) rfl (by decide)))

private theorem near1040 : Good 2 49123949237671 875898023816400 81 NB :=
  (chkN_sound [] sk_nil 2 49123949237671 875898023816400 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1041 : Good 3 621822142249 10948725297705 21 NB :=
  (good_split (chkN_sound [(2, 49123949237671, 875898023816400, 81)] (sk_cons near1040 sk_nil) 3 621822142249 10948725297705 21 103 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 621822142249 10948725297705 103 NB (by decide +kernel) rfl (by decide)))

private theorem near1042 : Good 2 791579587082977 14147707187837600 69 NB :=
  (chkN_sound [] sk_nil 2 791579587082977 14147707187837600 69 NB (by decide +kernel) rfl (by decide))

private theorem near1043 : Good 2 862467311299363 15396034292646800 75 NB :=
  (chkN_sound [] sk_nil 2 862467311299363 15396034292646800 75 NB (by decide +kernel) rfl (by decide))

private theorem near1044 : Good 2 933355035515749 16644361397456000 81 NB :=
  (chkN_sound [] sk_nil 2 933355035515749 16644361397456000 81 NB (by decide +kernel) rfl (by decide))

private theorem near1045 : Good 2 1216905932381293 21637669816692800 105 NB :=
  (chkN_sound [] sk_nil 2 1216905932381293 21637669816692800 105 NB (by decide +kernel) rfl (by decide))

private theorem near1046 : Good 3 11814620702731 208054517468200 21 NB :=
  (chkN_sound [(2, 791579587082977, 14147707187837600, 69), (2, 862467311299363, 15396034292646800, 75), (2, 933355035515749, 16644361397456000, 81), (2, 1216905932381293, 21637669816692800, 105)] (sk_cons near1042 (sk_cons near1043 (sk_cons near1044 (sk_cons near1045 sk_nil)))) 3 11814620702731 208054517468200 21 NB (by decide +kernel) rfl (by decide))

private theorem near1047 : Good 2 1228141793417 22069871466240 33 NB :=
  (chkN_sound [] sk_nil 2 1228141793417 22069871466240 33 NB (by decide +kernel) rfl (by decide))

private theorem near1048 : Good 2 2416666109627 42760375965840 63 NB :=
  (chkN_sound [] sk_nil 2 2416666109627 42760375965840 63 NB (by decide +kernel) rfl (by decide))

private theorem near1049 : Good 2 8992414593922067 159154119344856480 63 NB :=
  (chkN_sound [] sk_nil 2 8992414593922067 159154119344856480 63 NB (by decide +kernel) rfl (by decide))

private theorem near1050 : Good 2 2654370972869 46898476865760 69 NB :=
  (chkN_sound [] sk_nil 2 2654370972869 46898476865760 69 NB (by decide +kernel) rfl (by decide))

private theorem near1051 : Good 2 199711702600487 3526351650215160 73 NB :=
  (chkN_sound [] sk_nil 2 199711702600487 3526351650215160 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1052 : Good 3 39617477207 689683483320 25 NB :=
  (good_split (chkN_sound [(2, 1228141793417, 22069871466240, 33), (2, 2416666109627, 42760375965840, 63), (2, 8992414593922067, 159154119344856480, 63), (2, 2654370972869, 46898476865760, 69), (2, 199711702600487, 3526351650215160, 73)] (sk_cons near1047 (sk_cons near1048 (sk_cons near1049 (sk_cons near1050 (sk_cons near1051 sk_nil))))) 3 39617477207 689683483320 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 39617477207 689683483320 73 NB (by decide +kernel) rfl (by decide)))

private theorem near1053 : Good 3 53397469279 919577977760 33 NB :=
  (chkN_sound [] sk_nil 3 53397469279 919577977760 33 NB (by decide +kernel) rfl (by decide))

private theorem near1054 : Good 3 1655321547649 28535654122365 33 NB :=
  (chkN_sound [] sk_nil 3 1655321547649 28535654122365 33 NB (by decide +kernel) rfl (by decide))

private theorem near1055 : Good 3 63732463333 1091998848590 39 NB :=
  (chkN_sound [] sk_nil 3 63732463333 1091998848590 39 NB (by decide +kernel) rfl (by decide))

private theorem near1056 : Good 3 3184900667641 54398784746865 45 NB :=
  (chkN_sound [] sk_nil 3 3184900667641 54398784746865 45 NB (by decide +kernel) rfl (by decide))

private theorem near1057 : Good 3 178835014611407 3048400996274400 49 NB :=
  (chkN_sound [] sk_nil 3 178835014611407 3048400996274400 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1058 : Good 4 1722499009 28736811805 13 NB :=
  (good_split (chkN_sound [(3, 497802213601, 8822201224135, 19), (3, 32727481171, 574736236100, 21), (3, 621822142249, 10948725297705, 21), (3, 11814620702731, 208054517468200, 21), (3, 39617477207, 689683483320, 25), (3, 53397469279, 919577977760, 33), (3, 1655321547649, 28535654122365, 33), (3, 63732463333, 1091998848590, 39), (3, 3184900667641, 54398784746865, 45), (3, 178835014611407, 3048400996274400, 49)] (sk_cons near1027 (sk_cons near1039 (sk_cons near1041 (sk_cons near1046 (sk_cons near1052 (sk_cons near1053 (sk_cons near1054 (sk_cons near1055 (sk_cons near1056 (sk_cons near1057 sk_nil)))))))))) 4 1722499009 28736811805 13 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 1722499009 28736811805 49 NB (by decide +kernel) rfl (by decide)))

private theorem near1059 : Good 2 265321689853297 4728958871075920 69 NB :=
  (chkN_sound [] sk_nil 2 265321689853297 4728958871075920 69 NB (by decide +kernel) rfl (by decide))

private theorem near1060 : Good 2 289081841183443 5146219947935560 75 NB :=
  (chkN_sound [] sk_nil 2 289081841183443 5146219947935560 75 NB (by decide +kernel) rfl (by decide))

private theorem near1061 : Good 2 399962547390791 7093438306613880 103 NB :=
  (chkN_sound [] sk_nil 2 399962547390791 7093438306613880 103 NB (by decide +kernel) rfl (by decide))

private theorem near1062 : Good 2 407882597834173 7232525332233760 105 NB :=
  (chkN_sound [] sk_nil 2 407882597834173 7232525332233760 105 NB (by decide +kernel) rfl (by decide))

private theorem near1063 : Good 3 3960025221691 69543512809940 21 NB :=
  (chkN_sound [(2, 265321689853297, 4728958871075920, 69), (2, 289081841183443, 5146219947935560, 75), (2, 399962547390791, 7093438306613880, 103), (2, 407882597834173, 7232525332233760, 105)] (sk_cons near1059 (sk_cons near1060 (sk_cons near1061 (sk_cons near1062 sk_nil)))) 3 3960025221691 69543512809940 21 NB (by decide +kernel) rfl (by decide))

private theorem near1064 : Good 2 148605157003457 2670470891901696 33 NB :=
  (chkN_sound [] sk_nil 2 148605157003457 2670470891901696 33 NB (by decide +kernel) rfl (by decide))

private theorem near1065 : Good 3 4793714742047 83452215371928 25 NB :=
  (chkN_sound [(2, 148605157003457, 2670470891901696, 33)] (sk_cons near1064 sk_nil) 3 4793714742047 83452215371928 25 NB (by decide +kernel) rfl (by decide))

private theorem near1066 : Good 3 7711628063293 132132674338886 39 NB :=
  (chkN_sound [] sk_nil 3 7711628063293 132132674338886 39 NB (by decide +kernel) rfl (by decide))

private theorem near1067 : Good 4 208422380089 3477175640497 13 NB :=
  (chkN_sound [(3, 3960025221691, 69543512809940, 21), (3, 4793714742047, 83452215371928, 25), (3, 7711628063293, 132132674338886, 39)] (sk_cons near1063 (sk_cons near1065 (sk_cons near1066 sk_nil))) 4 208422380089 3477175640497 13 NB (by decide +kernel) rfl (by decide))

private theorem near1068 : Good 4 2292646180979 38248933829808 13 NB :=
  (chkN_sound [] sk_nil 4 2292646180979 38248933829808 13 NB (by decide +kernel) rfl (by decide))

private theorem near1069 : Good 4 277410187898459 4628121014818860 13 NB :=
  (chkN_sound [] sk_nil 4 277410187898459 4628121014818860 13 NB (by decide +kernel) rfl (by decide))

private theorem near1070 : Good 4 3051512066883049 50909331164791801 13 NB :=
  (chkN_sound [] sk_nil 4 3051512066883049 50909331164791801 13 NB (by decide +kernel) rfl (by decide))

private theorem near1071 : Good 2 5783257422173 103855028035200 49 NB :=
  (chkN_sound [] sk_nil 2 5783257422173 103855028035200 49 NB (by decide +kernel) rfl (by decide))

private theorem near1072 : Good 2 191117153381 3405082886400 75 NB :=
  (chkN_sound [] sk_nil 2 191117153381 3405082886400 75 NB (by decide +kernel) rfl (by decide))

private theorem near1073 : Good 2 206825412563 3681170688000 81 NB :=
  (chkN_sound [] sk_nil 2 206825412563 3681170688000 81 NB (by decide +kernel) rfl (by decide))

private theorem near1074 : Good 2 1290797399805683 22977867434496000 81 NB :=
  (chkN_sound [] sk_nil 2 1290797399805683 22977867434496000 81 NB (by decide +kernel) rfl (by decide))

private theorem near1075 : Good 2 18035699584133 320860040092800 85 NB :=
  (chkN_sound [] sk_nil 2 18035699584133 320860040092800 85 NB (by decide +kernel) rfl (by decide))

private theorem near1076 : Good 2 20737520163437 368623229769600 91 NB :=
  (chkN_sound [] sk_nil 2 20737520163437 368623229769600 91 NB (by decide +kernel) rfl (by decide))

private theorem near1077 : Good 2 26706658652597 474088769980800 103 NB :=
  (chkN_sound [] sk_nil 2 26706658652597 474088769980800 103 NB (by decide +kernel) rfl (by decide))

private theorem near1078 : Good 2 269658449291 4785521894400 105 NB :=
  (chkN_sound [] sk_nil 2 269658449291 4785521894400 105 NB (by decide +kernel) rfl (by decide))

private theorem near1079 : Good 2 2860806488528219 50774387299584000 105 NB :=
  (chkN_sound [] sk_nil 2 2860806488528219 50774387299584000 105 NB (by decide +kernel) rfl (by decide))

private theorem near1080 : Good 2 33429793582493 592806524668800 115 NB :=
  (chkN_sound [] sk_nil 2 33429793582493 592806524668800 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1081 : Good 3 2618043197 46014633600 19 NB :=
  (good_split (chkN_sound [(2, 5783257422173, 103855028035200, 49), (2, 191117153381, 3405082886400, 75), (2, 206825412563, 3681170688000, 81), (2, 1290797399805683, 22977867434496000, 81), (2, 18035699584133, 320860040092800, 85), (2, 20737520163437, 368623229769600, 91), (2, 26706658652597, 474088769980800, 103), (2, 269658449291, 4785521894400, 105), (2, 2860806488528219, 50774387299584000, 105), (2, 33429793582493, 592806524668800, 115)] (sk_cons near1071 (sk_cons near1072 (sk_cons near1073 (sk_cons near1074 (sk_cons near1075 (sk_cons near1076 (sk_cons near1077 (sk_cons near1078 (sk_cons near1079 (sk_cons near1080 sk_nil)))))))))) 3 2618043197 46014633600 19 115 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2618043197 46014633600 115 NB (by decide +kernel) rfl (by decide)))

private theorem near1082 : Good 3 756614483933 13300927036800 19 NB :=
  (chkN_sound [] sk_nil 3 756614483933 13300927036800 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1083 : Good 2 5335735097 95926272000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 5335735097 95926272000 33 1209 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5335735097 95926272000 1209 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1084 : Good 2 5127641428217 92281073664000 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 5127641428217 92281073664000 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 5127641428217 92281073664000 1753 3473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5127641428217 92281073664000 3473 NB (by decide +kernel) rfl (by decide))))

private theorem near1085 : Good 2 39068080259747 691760319744000 63 NB :=
  (chkN_sound [] sk_nil 2 39068080259747 691760319744000 63 NB (by decide +kernel) rfl (by decide))

private theorem near1086 : Good 2 2383152895844567 42197382502080000 63 NB :=
  (chkN_sound [] sk_nil 2 2383152895844567 42197382502080000 63 NB (by decide +kernel) rfl (by decide))

private theorem near1087 : Good 2 11532072629 203843328000 69 NB :=
  (chkN_sound [] sk_nil 2 11532072629 203843328000 69 NB (by decide +kernel) rfl (by decide))

private theorem near1088 : Good 2 51767474031581 915256542720000 69 NB :=
  (chkN_sound [] sk_nil 2 51767474031581 915256542720000 69 NB (by decide +kernel) rfl (by decide))

private theorem near1089 : Good 2 3468420760115927 61322191359936000 69 NB :=
  (chkN_sound [] sk_nil 2 3468420760115927 61322191359936000 69 NB (by decide +kernel) rfl (by decide))

private theorem near1090 : Good 2 867659374967 15327219648000 73 NB :=
  (chkN_sound [] sk_nil 2 867659374967 15327219648000 73 NB (by decide +kernel) rfl (by decide))

private theorem near1091 : Good 2 12564795551 221829504000 75 NB :=
  (chkN_sound [] sk_nil 2 12564795551 221829504000 75 NB (by decide +kernel) rfl (by decide))

private theorem near1092 : Good 2 66957795491279 1182351256320000 75 NB :=
  (chkN_sound [] sk_nil 2 66957795491279 1182351256320000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1093 : Good 3 172120487 2997696000 21 NB :=
  (good_split (chkN_sound [(2, 5335735097, 95926272000, 33), (2, 5127641428217, 92281073664000, 33), (2, 39068080259747, 691760319744000, 63), (2, 2383152895844567, 42197382502080000, 63), (2, 11532072629, 203843328000, 69), (2, 51767474031581, 915256542720000, 69), (2, 3468420760115927, 61322191359936000, 69), (2, 867659374967, 15327219648000, 73), (2, 12564795551, 221829504000, 75), (2, 66957795491279, 1182351256320000, 75)] (sk_cons near1083 (sk_cons near1084 (sk_cons near1085 (sk_cons near1086 (sk_cons near1087 (sk_cons near1088 (sk_cons near1089 (sk_cons near1090 (sk_cons near1091 (sk_cons near1092 sk_nil)))))))))) 3 172120487 2997696000 21 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 172120487 2997696000 75 NB (by decide +kernel) rfl (by decide)))

private theorem near1094 : Good 3 62135495807 1085165952000 21 NB :=
  (chkN_sound [] sk_nil 3 62135495807 1085165952000 21 NB (by decide +kernel) rfl (by decide))

private theorem near1095 : Good 3 1180574420333 20618302972800 21 NB :=
  (chkN_sound [] sk_nil 3 1180574420333 20618302972800 21 NB (by decide +kernel) rfl (by decide))

private theorem near1096 : Good 3 2535072063293 43850446972800 25 NB :=
  (chkN_sound [] sk_nil 3 2535072063293 43850446972800 25 NB (by decide +kernel) rfl (by decide))

private theorem near1097 : Good 3 7618596293 130549660800 31 NB :=
  (chkN_sound [] sk_nil 3 7618596293 130549660800 31 NB (by decide +kernel) rfl (by decide))

private theorem near1098 : Good 4 9058973 149884800 13 NB :=
  (chkN_sound [(3, 2618043197, 46014633600, 19), (3, 756614483933, 13300927036800, 19), (3, 172120487, 2997696000, 21), (3, 62135495807, 1085165952000, 21), (3, 1180574420333, 20618302972800, 21), (3, 2535072063293, 43850446972800, 25), (3, 7618596293, 130549660800, 31)] (sk_cons near1081 (sk_cons near1082 (sk_cons near1093 (sk_cons near1094 (sk_cons near1095 (sk_cons near1096 (sk_cons near1097 sk_nil))))))) 4 9058973 149884800 13 NB (by decide +kernel) rfl (by decide))

private theorem near1099 : Good 2 23125175559101 415420112140800 75 NB :=
  (chkN_sound [] sk_nil 2 23125175559101 415420112140800 75 NB (by decide +kernel) rfl (by decide))

private theorem near1100 : Good 2 32628672364211 583833671116800 105 NB :=
  (chkN_sound [] sk_nil 2 32628672364211 583833671116800 105 NB (by decide +kernel) rfl (by decide))

private theorem near1101 : Good 2 40231469808299 718564518297600 129 NB :=
  (chkN_sound [] sk_nil 2 40231469808299 718564518297600 129 NB (by decide +kernel) rfl (by decide))

private theorem near1102 : Good 2 47834267252387 853295365478400 153 NB :=
  (chkN_sound [] sk_nil 2 47834267252387 853295365478400 153 NB (by decide +kernel) rfl (by decide))

private theorem near1103 : Good 2 51635665974431 920660789068800 165 NB :=
  (chkN_sound [] sk_nil 2 51635665974431 920660789068800 165 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1104 : Good 3 316783226837 5613785299200 19 NB :=
  (good_split (chkN_sound [(2, 23125175559101, 415420112140800, 75), (2, 32628672364211, 583833671116800, 105), (2, 40231469808299, 718564518297600, 129), (2, 47834267252387, 853295365478400, 153), (2, 51635665974431, 920660789068800, 165)] (sk_cons near1099 (sk_cons near1100 (sk_cons near1101 (sk_cons near1102 (sk_cons near1103 sk_nil))))) 3 316783226837 5613785299200 19 165 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 316783226837 5613785299200 165 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1105 : Good 2 35009479176287 630133685376000 43 NB :=
  (good_split (chkN_sound [] sk_nil 2 35009479176287 630133685376000 43 1763 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 35009479176287 630133685376000 1763 NB (by decide +kernel) rfl (by decide)))

private theorem near1106 : Good 2 1520340261671 27063199488000 75 NB :=
  (chkN_sound [] sk_nil 2 1520340261671 27063199488000 75 NB (by decide +kernel) rfl (by decide))

private theorem near1107 : Good 2 1645299735233 29257512960000 81 NB :=
  (chkN_sound [] sk_nil 2 1645299735233 29257512960000 81 NB (by decide +kernel) rfl (by decide))

private theorem near1108 : Good 2 10268315647589153 182625395896320000 81 NB :=
  (chkN_sound [] sk_nil 2 10268315647589153 182625395896320000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1109 : Good 3 20826578927 365718912000 21 NB :=
  (good_split (chkN_sound [(2, 35009479176287, 630133685376000, 43), (2, 1520340261671, 27063199488000, 75), (2, 1645299735233, 29257512960000, 81), (2, 10268315647589153, 182625395896320000, 81)] (sk_cons near1105 (sk_cons near1106 (sk_cons near1107 (sk_cons near1108 sk_nil)))) 3 20826578927 365718912000 21 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20826578927 365718912000 89 NB (by decide +kernel) rfl (by decide)))

private theorem near1110 : Good 3 7518394992647 132390246144000 21 NB :=
  (chkN_sound [] sk_nil 3 7518394992647 132390246144000 21 NB (by decide +kernel) rfl (by decide))

private theorem near1111 : Good 3 921850151453 15927058617600 31 NB :=
  (chkN_sound [] sk_nil 3 921850151453 15927058617600 31 NB (by decide +kernel) rfl (by decide))

private theorem near1112 : Good 4 1096135733 18285945600 13 NB :=
  (chkN_sound [(3, 316783226837, 5613785299200, 19), (3, 20826578927, 365718912000, 21), (3, 7518394992647, 132390246144000, 21), (3, 921850151453, 15927058617600, 31)] (sk_cons near1104 (sk_cons near1109 (sk_cons near1110 (sk_cons near1111 sk_nil)))) 4 1096135733 18285945600 13 NB (by decide +kernel) rfl (by decide))

private theorem near1113 : Good 2 275284624121353 4940437827520000 81 NB :=
  (chkN_sound [] sk_nil 2 275284624121353 4940437827520000 81 NB (by decide +kernel) rfl (by decide))

private theorem near1114 : Good 2 442546167891289 7904700524032000 129 NB :=
  (chkN_sound [] sk_nil 2 442546167891289 7904700524032000 129 NB (by decide +kernel) rfl (by decide))

private theorem near1115 : Good 2 477392322843359 8522255252472000 139 NB :=
  (chkN_sound [] sk_nil 2 477392322843359 8522255252472000 139 NB (by decide +kernel) rfl (by decide))

private theorem near1116 : Good 2 519207708785843 9263320926600000 151 NB :=
  (chkN_sound [] sk_nil 2 519207708785843 9263320926600000 151 NB (by decide +kernel) rfl (by decide))

private theorem near1117 : Good 2 526176939776257 9386831872288000 153 NB :=
  (chkN_sound [] sk_nil 2 526176939776257 9386831872288000 153 NB (by decide +kernel) rfl (by decide))

private theorem near1118 : Good 2 547084632747499 9757364709352000 159 NB :=
  (chkN_sound [] sk_nil 2 547084632747499 9757364709352000 159 NB (by decide +kernel) rfl (by decide))

private theorem near1119 : Good 2 567992325718741 10127897546416000 165 NB :=
  (chkN_sound [] sk_nil 2 567992325718741 10127897546416000 165 NB (by decide +kernel) rfl (by decide))

private theorem near1120 : Good 2 602838480670811 10745452274856000 175 NB :=
  (chkN_sound [] sk_nil 2 602838480670811 10745452274856000 175 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1121 : Good 3 3484615495207 61755472844000 19 NB :=
  (good_split (chkN_sound [(2, 275284624121353, 4940437827520000, 81), (2, 442546167891289, 7904700524032000, 129), (2, 477392322843359, 8522255252472000, 139), (2, 519207708785843, 9263320926600000, 151), (2, 526176939776257, 9386831872288000, 153), (2, 547084632747499, 9757364709352000, 159), (2, 567992325718741, 10127897546416000, 165), (2, 602838480670811, 10745452274856000, 175)] (sk_cons near1113 (sk_cons near1114 (sk_cons near1115 (sk_cons near1116 (sk_cons near1117 (sk_cons near1118 (sk_cons near1119 (sk_cons near1120 sk_nil)))))))) 3 3484615495207 61755472844000 19 181 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3484615495207 61755472844000 181 NB (by decide +kernel) rfl (by decide)))

private theorem near1122 : Good 2 506065041347173 9080267244880000 49 NB :=
  (chkN_sound [] sk_nil 2 506065041347173 9080267244880000 49 NB (by decide +kernel) rfl (by decide))

private theorem near1123 : Good 2 797470533693757 14246001911440000 61 NB :=
  (chkN_sound [] sk_nil 2 797470533693757 14246001911440000 61 NB (by decide +kernel) rfl (by decide))

private theorem near1124 : Good 2 13974634460017 249435786080000 63 NB :=
  (chkN_sound [] sk_nil 2 13974634460017 249435786080000 63 NB (by decide +kernel) rfl (by decide))

private theorem near1125 : Good 2 852452702061037 15219606108720000 63 NB :=
  (chkN_sound [] sk_nil 2 852452702061037 15219606108720000 63 NB (by decide +kernel) rfl (by decide))

private theorem near1126 : Good 2 15349188669199 273574733120000 69 NB :=
  (chkN_sound [] sk_nil 2 15349188669199 273574733120000 69 NB (by decide +kernel) rfl (by decide))

private theorem near1127 : Good 2 1154854628081077 20570406035920000 73 NB :=
  (chkN_sound [] sk_nil 2 1154854628081077 20570406035920000 73 NB (by decide +kernel) rfl (by decide))

private theorem near1128 : Good 2 16723742878381 297713680160000 75 NB :=
  (chkN_sound [] sk_nil 2 16723742878381 297713680160000 75 NB (by decide +kernel) rfl (by decide))

private theorem near1129 : Good 2 1220833230121813 21737121809520000 75 NB :=
  (chkN_sound [] sk_nil 2 1220833230121813 21737121809520000 75 NB (by decide +kernel) rfl (by decide))

private theorem near1130 : Good 2 18098297087563 321852627200000 81 NB :=
  (chkN_sound [] sk_nil 2 18098297087563 321852627200000 81 NB (by decide +kernel) rfl (by decide))

private theorem near1131 : Good 2 1814640648488437 32229517456240000 91 NB :=
  (chkN_sound [] sk_nil 2 1814640648488437 32229517456240000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1132 : Good 3 229092368197 4023157840000 21 NB :=
  (good_split (chkN_sound [(2, 506065041347173, 9080267244880000, 49), (2, 797470533693757, 14246001911440000, 61), (2, 13974634460017, 249435786080000, 63), (2, 852452702061037, 15219606108720000, 63), (2, 15349188669199, 273574733120000, 69), (2, 1154854628081077, 20570406035920000, 73), (2, 16723742878381, 297713680160000, 75), (2, 1220833230121813, 21737121809520000, 75), (2, 18098297087563, 321852627200000, 81), (2, 1814640648488437, 32229517456240000, 91)] (sk_cons near1122 (sk_cons near1123 (sk_cons near1124 (sk_cons near1125 (sk_cons near1126 (sk_cons near1127 (sk_cons near1128 (sk_cons near1129 (sk_cons near1130 (sk_cons near1131 sk_nil)))))))))) 3 229092368197 4023157840000 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 229092368197 4023157840000 91 NB (by decide +kernel) rfl (by decide)))

private theorem near1133 : Good 3 4352754995743 76641156852000 21 NB :=
  (chkN_sound [] sk_nil 3 4352754995743 76641156852000 21 NB (by decide +kernel) rfl (by decide))

private theorem near1134 : Good 2 8596992553919 154489261056000 33 NB :=
  (chkN_sound [] sk_nil 2 8596992553919 154489261056000 33 NB (by decide +kernel) rfl (by decide))

private theorem near1135 : Good 3 277322340449 4827789408000 25 NB :=
  (chkN_sound [(2, 8596992553919, 154489261056000, 33)] (sk_cons near1134 sk_nil) 3 277322340449 4827789408000 25 NB (by decide +kernel) rfl (by decide))

private theorem near1136 : Good 3 349667298827 6034736760000 31 NB :=
  (chkN_sound [] sk_nil 3 349667298827 6034736760000 31 NB (by decide +kernel) rfl (by decide))

private theorem near1137 : Good 3 10140351665983 175208523932000 31 NB :=
  (chkN_sound [] sk_nil 3 10140351665983 175208523932000 31 NB (by decide +kernel) rfl (by decide))

private theorem near1138 : Good 3 373782284953 6437052544000 33 NB :=
  (chkN_sound [] sk_nil 3 373782284953 6437052544000 33 NB (by decide +kernel) rfl (by decide))

private theorem near1139 : Good 3 359204775839833 6192444547328000 33 NB :=
  (chkN_sound [] sk_nil 3 359204775839833 6192444547328000 33 NB (by decide +kernel) rfl (by decide))

private theorem near1140 : Good 3 446127243331 7643999896000 39 NB :=
  (chkN_sound [] sk_nil 3 446127243331 7643999896000 39 NB (by decide +kernel) rfl (by decide))

private theorem near1141 : Good 3 20268645838903 346595047916000 43 NB :=
  (chkN_sound [] sk_nil 3 20268645838903 346595047916000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1142 : Good 4 12057493063 201157892000 13 NB :=
  (good_split (chkN_sound [(3, 3484615495207, 61755472844000, 19), (3, 229092368197, 4023157840000, 21), (3, 4352754995743, 76641156852000, 21), (3, 277322340449, 4827789408000, 25), (3, 349667298827, 6034736760000, 31), (3, 10140351665983, 175208523932000, 31), (3, 373782284953, 6437052544000, 33), (3, 359204775839833, 6192444547328000, 33), (3, 446127243331, 7643999896000, 39), (3, 20268645838903, 346595047916000, 43)] (sk_cons near1121 (sk_cons near1132 (sk_cons near1133 (sk_cons near1135 (sk_cons near1136 (sk_cons near1137 (sk_cons near1138 (sk_cons near1139 (sk_cons near1140 (sk_cons near1141 sk_nil)))))))))) 4 12057493063 201157892000 13 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 12057493063 201157892000 43 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near1143 : Good 3 27720176551837 486805096336000 21 NB :=
  (good_split (chkN_sound [] sk_nil 3 27720176551837 486805096336000 21 109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27720176551837 486805096336000 109 NB (by decide +kernel) rfl (by decide)))

private theorem near1144 : Good 3 33556003194329 584166115603200 25 NB :=
  (chkN_sound [] sk_nil 3 33556003194329 584166115603200 25 NB (by decide +kernel) rfl (by decide))

private theorem near1145 : Good 4 1458956660623 24340254816800 13 NB :=
  (chkN_sound [(3, 27720176551837, 486805096336000, 21), (3, 33556003194329, 584166115603200, 25)] (sk_cons near1143 (sk_cons near1144 sk_nil)) 4 1458956660623 24340254816800 13 NB (by decide +kernel) rfl (by decide))

private theorem near1146 : Good 4 16048523266853 267742815475200 13 NB :=
  (chkN_sound [] sk_nil 4 16048523266853 267742815475200 13 NB (by decide +kernel) rfl (by decide))

private theorem near1147 : Good 4 1941871315289213 32396880822384000 13 NB :=
  (chkN_sound [] sk_nil 4 1941871315289213 32396880822384000 13 NB (by decide +kernel) rfl (by decide))

private theorem near1148 : Good 3 897988816571 15783022054644 19 NB :=
  (chkN_sound [] sk_nil 3 897988816571 15783022054644 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near1149 : Good 2 1830157138271 32902716986880 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 1830157138271 32902716986880 33 1335 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1830157138271 32902716986880 1335 NB (by decide +kernel) rfl (by decide)))

private theorem near1150 : Good 3 59037327041 1028209905840 21 NB :=
  (chkN_sound [(2, 1830157138271, 32902716986880, 33)] (sk_cons near1149 sk_nil) 3 59037327041 1028209905840 21 NB (by decide +kernel) rfl (by decide))

private theorem near1151 : Good 4 3107227739 51410495292 13 NB :=
  (chkN_sound [(3, 897988816571, 15783022054644, 19), (3, 59037327041, 1028209905840, 21)] (sk_cons near1148 (sk_cons near1150 sk_nil)) 4 3107227739 51410495292 13 NB (by decide +kernel) rfl (by decide))

private theorem near1152 : Good 4 375974556419 6272080425624 13 NB :=
  (chkN_sound [] sk_nil 4 375974556419 6272080425624 13 NB (by decide +kernel) rfl (by decide))

private theorem near1153 : Good 3 119935883497661 2069915066694150 31 NB :=
  (chkN_sound [] sk_nil 3 119935883497661 2069915066694150 31 NB (by decide +kernel) rfl (by decide))

private theorem near1154 : Good 3 128207323738879 2207909404473760 33 NB :=
  (chkN_sound [] sk_nil 3 128207323738879 2207909404473760 33 NB (by decide +kernel) rfl (by decide))

private theorem near1155 : Good 4 4135720120609 68997168889805 13 NB :=
  (chkN_sound [(3, 119935883497661, 2069915066694150, 31), (3, 128207323738879, 2207909404473760, 33)] (sk_cons near1153 (sk_cons near1154 sk_nil)) 4 4135720120609 68997168889805 13 NB (by decide +kernel) rfl (by decide))

private theorem near1156 : Good 4 500422134593689 8348708846161697 13 NB :=
  (chkN_sound [] sk_nil 4 500422134593689 8348708846161697 13 NB (by decide +kernel) rfl (by decide))

private theorem near1157 : Good 4 28950040844263 482980182438000 13 NB :=
  (chkN_sound [] sk_nil 4 28950040844263 482980182438000 13 NB (by decide +kernel) rfl (by decide))

private theorem near1158 : Good 4 3502954942155823 58440961948465200 13 NB :=
  (chkN_sound [] sk_nil 4 3502954942155823 58440961948465200 13 NB (by decide +kernel) rfl (by decide))

private theorem near1159 : Good 2 89677699775279 1612233133155840 33 NB :=
  (chkN_sound [] sk_nil 2 89677699775279 1612233133155840 33 NB (by decide +kernel) rfl (by decide))

private theorem near1160 : Good 3 2892829025009 50382285411120 21 NB :=
  (chkN_sound [(2, 89677699775279, 1612233133155840, 33)] (sk_cons near1159 sk_nil) 3 2892829025009 50382285411120 21 NB (by decide +kernel) rfl (by decide))

private theorem near1161 : Good 4 152254159211 2519114270556 13 NB :=
  (chkN_sound [(3, 2892829025009, 50382285411120, 21)] (sk_cons near1160 sk_nil) 4 152254159211 2519114270556 13 NB (by decide +kernel) rfl (by decide))

private theorem near1162 : Good 4 18422753264531 307331941007832 13 NB :=
  (chkN_sound [] sk_nil 4 18422753264531 307331941007832 13 NB (by decide +kernel) rfl (by decide))

private theorem near1163 : Good 4 202650285909841 3380861277275365 13 NB :=
  (chkN_sound [] sk_nil 4 202650285909841 3380861277275365 13 NB (by decide +kernel) rfl (by decide))

private theorem near1164 : Good 4 1065779114477 17633799894048 13 NB :=
  (chkN_sound [] sk_nil 4 1065779114477 17633799894048 13 NB (by decide +kernel) rfl (by decide))

private theorem near1165 : Good 4 128959272851717 2151323587073856 13 NB :=
  (chkN_sound [] sk_nil 4 128959272851717 2151323587073856 13 NB (by decide +kernel) rfl (by decide))

private theorem near1166 : Good 4 1418552001368887 23666028941136920 13 NB :=
  (chkN_sound [] sk_nil 4 1418552001368887 23666028941136920 13 NB (by decide +kernel) rfl (by decide))

private theorem near1167 : Good 4 52223176609373 864056194809600 13 NB :=
  (chkN_sound [] sk_nil 4 52223176609373 864056194809600 13 NB (by decide +kernel) rfl (by decide))

private theorem near1168 : Good 4 365562236265611 6048393363667356 13 NB :=
  (chkN_sound [] sk_nil 4 365562236265611 6048393363667356 13 NB (by decide +kernel) rfl (by decide))


private lemma lsk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : LGh x.1 x.2.1 x.2.2.1 x.2.2.2 0) (t : ∀ y ∈ l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0) :
    ∀ y ∈ x :: l, LGh y.1 y.2.1 y.2.2.1 y.2.2.2 0 := List.forall_mem_cons.2 ⟨h, t⟩


private theorem cover0 : LGh 2 533533 9592128 43 0 :=
  lchk_sound [] lsk_nil
    2 533533 9592128 43 0 (by decide +kernel) rfl (by decide)

private theorem cover1 : LGh 2 21874853 393505632 43 0 :=
  lchk_sound [] lsk_nil
    2 21874853 393505632 43 0 (by decide +kernel) rfl (by decide)

private theorem cover2 : LGh 2 24061037 432330912 45 0 :=
  lchk_sound [] lsk_nil
    2 24061037 432330912 45 0 (by decide +kernel) rfl (by decide)

private theorem cover3 : LGh 3 13013 228384 15 0 :=
  lchk_sound [(2, 533533, 9592128, 43), (2, 21874853, 393505632, 43), (2, 24061037, 432330912, 45)] (lsk_cons cover0 (lsk_cons cover1 (lsk_cons cover2 lsk_nil)))
    3 13013 228384 15 0 (by decide +kernel) rfl (by decide)

private theorem cover4 : LGh 3 169169 2970240 15 0 :=
  lchk_sound [] lsk_nil
    3 169169 2970240 15 0 (by decide +kernel) rfl (by decide)

private theorem cover5 : LGh 3 1001 17472 15 0 :=
  lchk_sound [] lsk_nil
    3 1001 17472 15 0 (by decide +kernel) rfl (by decide)

private theorem cover6 : LGh 3 22253 383136 19 0 :=
  lchk_sound [] lsk_nil
    3 22253 383136 19 0 (by decide +kernel) rfl (by decide)

private theorem cover7 : LGh 3 1309 22464 19 0 :=
  lchk_sound [] lsk_nil
    3 1309 22464 19 0 (by decide +kernel) rfl (by decide)

private theorem cover8 : LGh 3 2199197 38614368 15 0 :=
  lchk_sound [] lsk_nil
    3 2199197 38614368 15 0 (by decide +kernel) rfl (by decide)

private theorem cover9 : LGh 3 378301 6514560 19 0 :=
  lchk_sound [] lsk_nil
    3 378301 6514560 19 0 (by decide +kernel) rfl (by decide)

private theorem cover10 : LGh 3 1463 24960 21 0 :=
  lchk_sound [] lsk_nil
    3 1463 24960 21 0 (by decide +kernel) rfl (by decide)

private theorem cover11 : LGh 3 27797 475488 21 0 :=
  lchk_sound [] lsk_nil
    3 27797 475488 21 0 (by decide +kernel) rfl (by decide)

private theorem cover12 : LGh 4 77 1248 13 0 :=
  lchk_sound [(3, 13013, 228384, 15), (3, 169169, 2970240, 15), (3, 1001, 17472, 15), (3, 22253, 383136, 19), (3, 1309, 22464, 19), (3, 2199197, 38614368, 15), (3, 378301, 6514560, 19), (3, 1463, 24960, 21), (3, 27797, 475488, 21)] (lsk_cons cover3 (lsk_cons cover4 (lsk_cons cover5 (lsk_cons cover6 (lsk_cons cover7 (lsk_cons cover8 (lsk_cons cover9 (lsk_cons cover10 (lsk_cons cover11 lsk_nil)))))))))
    4 77 1248 13 0 (by decide +kernel) rfl (by decide)

private theorem cover13 : LGh 2 473473 8520512 45 0 :=
  lchk_sound [] lsk_nil
    2 473473 8520512 45 0 (by decide +kernel) rfl (by decide)

private theorem cover14 : LGh 2 24323299 437063536 49 0 :=
  lchk_sound [] lsk_nil
    2 24323299 437063536 49 0 (by decide +kernel) rfl (by decide)

private theorem cover15 : LGh 2 517517 9295104 49 0 :=
  lchk_sound [] lsk_nil
    2 517517 9295104 49 0 (by decide +kernel) rfl (by decide)

private theorem cover16 : LGh 3 11011 193648 15 0 :=
  lchk_sound [(2, 473473, 8520512, 45), (2, 24323299, 437063536, 49), (2, 517517, 9295104, 49)] (lsk_cons cover13 (lsk_cons cover14 (lsk_cons cover15 lsk_nil)))
    3 11011 193648 15 0 (by decide +kernel) rfl (by decide)

private theorem cover17 : LGh 3 143143 2531256 15 0 :=
  lchk_sound [] lsk_nil
    3 143143 2531256 15 0 (by decide +kernel) rfl (by decide)

private theorem cover18 : LGh 3 305767 5269992 21 0 :=
  lchk_sound [] lsk_nil
    3 305767 5269992 21 0 (by decide +kernel) rfl (by decide)

private theorem cover19 : LGh 3 16093 276640 21 0 :=
  lchk_sound [] lsk_nil
    3 16093 276640 21 0 (by decide +kernel) rfl (by decide)

private theorem cover20 : LGh 3 14399 248976 19 0 :=
  lchk_sound [] lsk_nil
    3 14399 248976 19 0 (by decide +kernel) rfl (by decide)

private theorem cover21 : LGh 3 244783 4246424 19 0 :=
  lchk_sound [] lsk_nil
    3 244783 4246424 19 0 (by decide +kernel) rfl (by decide)

private theorem cover22 : LGh 3 1860859 32920160 15 0 :=
  lchk_sound [] lsk_nil
    3 1860859 32920160 15 0 (by decide +kernel) rfl (by decide)

private theorem cover23 : LGh 4 847 13832 13 0 :=
  lchk_sound [(3, 11011, 193648, 15), (3, 143143, 2531256, 15), (3, 305767, 5269992, 21), (3, 16093, 276640, 21), (3, 14399, 248976, 19), (3, 244783, 4246424, 19), (3, 1860859, 32920160, 15)] (lsk_cons cover16 (lsk_cons cover17 (lsk_cons cover18 (lsk_cons cover19 (lsk_cons cover20 (lsk_cons cover21 (lsk_cons cover22 lsk_nil)))))))
    4 847 13832 13 0 (by decide +kernel) rfl (by decide)

private theorem cover24 : LGh 3 121121 2131584 15 0 :=
  lchk_sound [] lsk_nil
    3 121121 2131584 15 0 (by decide +kernel) rfl (by decide)

private theorem cover25 : LGh 3 1574573 27862848 15 0 :=
  lchk_sound [] lsk_nil
    3 1574573 27862848 15 0 (by decide +kernel) rfl (by decide)

private theorem cover26 : LGh 3 177023 3045120 21 0 :=
  lchk_sound [] lsk_nil
    3 177023 3045120 21 0 (by decide +kernel) rfl (by decide)

private theorem cover27 : LGh 3 158389 2740608 19 0 :=
  lchk_sound [] lsk_nil
    3 158389 2740608 19 0 (by decide +kernel) rfl (by decide)

private theorem cover28 : LGh 4 9317 152256 13 0 :=
  lchk_sound [(3, 121121, 2131584, 15), (3, 1574573, 27862848, 15), (3, 177023, 3045120, 21), (3, 158389, 2740608, 19)] (lsk_cons cover24 (lsk_cons cover25 (lsk_cons cover26 (lsk_cons cover27 lsk_nil))))
    4 9317 152256 13 0 (by decide +kernel) rfl (by decide)

private theorem cover29 : LGh 4 102487 1674920 13 0 :=
  lchk_sound [] lsk_nil
    4 102487 1674920 13 0 (by decide +kernel) rfl (by decide)

private theorem cover30 : LGh 4 1127357 18424224 13 0 :=
  lchk_sound [] lsk_nil
    4 1127357 18424224 13 0 (by decide +kernel) rfl (by decide)

private theorem cover31 : LGh 4 12400927 202666568 13 0 :=
  lchk_sound [] lsk_nil
    4 12400927 202666568 13 0 (by decide +kernel) rfl (by decide)

private theorem cover32 : LGh 4 136410197 2229332352 13 0 :=
  lchk_sound [] lsk_nil
    4 136410197 2229332352 13 0 (by decide +kernel) rfl (by decide)

private theorem cover33 : LGh 4 1500512167 24522655976 13 0 :=
  lchk_sound [] lsk_nil
    4 1500512167 24522655976 13 0 (by decide +kernel) rfl (by decide)

private theorem cover34 : LGh 4 16505633837 269749215840 13 0 :=
  lchk_sound [] lsk_nil
    4 16505633837 269749215840 13 0 (by decide +kernel) rfl (by decide)

private theorem cover35 : LGh 4 181561972207 2967241374344 13 0 :=
  lchk_sound [] lsk_nil
    4 181561972207 2967241374344 13 0 (by decide +kernel) rfl (by decide)

private theorem cover36 : LGh 4 1997181694277 32639655117888 13 0 :=
  lchk_sound [] lsk_nil
    4 1997181694277 32639655117888 13 0 (by decide +kernel) rfl (by decide)

private theorem cover37 : LGh 4 21968998637047 359036206296872 13 0 :=
  lchk_sound [] lsk_nil
    4 21968998637047 359036206296872 13 0 (by decide +kernel) rfl (by decide)

private theorem cover38 : LGh 4 241658985007517 3949398269265696 13 0 :=
  lchk_sound [] lsk_nil
    4 241658985007517 3949398269265696 13 0 (by decide +kernel) rfl (by decide)

private theorem cover39 : LGh 4 2658248835082687 43443380961922760 13 0 :=
  lchk_sound [] lsk_nil
    4 2658248835082687 43443380961922760 13 0 (by decide +kernel) rfl (by decide)

private theorem cover40 : LGh 2 13572559 244085400 151 0 :=
  lchk_sound [] lsk_nil
    2 13572559 244085400 151 0 (by decide +kernel) rfl (by decide)

private theorem cover41 : LGh 2 12661649 227813040 141 0 :=
  lchk_sound [] lsk_nil
    2 12661649 227813040 141 0 (by decide +kernel) rfl (by decide)

private theorem cover42 : LGh 2 12479467 224558568 139 0 :=
  lchk_sound [] lsk_nil
    2 12479467 224558568 139 0 (by decide +kernel) rfl (by decide)

private theorem cover43 : LGh 2 13754741 247339872 153 0 :=
  lchk_sound [] lsk_nil
    2 13754741 247339872 153 0 (by decide +kernel) rfl (by decide)

private theorem cover44 : LGh 2 14301287 257103288 159 0 :=
  lchk_sound [] lsk_nil
    2 14301287 257103288 159 0 (by decide +kernel) rfl (by decide)

private theorem cover45 : LGh 2 14847833 266866704 165 0 :=
  lchk_sound [] lsk_nil
    2 14847833 266866704 165 0 (by decide +kernel) rfl (by decide)

private theorem cover46 : LGh 2 15212197 273375648 169 0 :=
  lchk_sound [] lsk_nil
    2 15212197 273375648 169 0 (by decide +kernel) rfl (by decide)

private theorem cover47 : LGh 2 15394379 276630120 171 0 :=
  lchk_sound [] lsk_nil
    2 15394379 276630120 171 0 (by decide +kernel) rfl (by decide)

private theorem cover48 : LGh 2 15758743 283139064 175 0 :=
  lchk_sound [] lsk_nil
    2 15758743 283139064 175 0 (by decide +kernel) rfl (by decide)

private theorem cover49 : LGh 2 16305289 292902480 181 0 :=
  lchk_sound [] lsk_nil
    2 16305289 292902480 181 0 (by decide +kernel) rfl (by decide)

private theorem cover50 : LGh 2 16487471 296156952 183 0 :=
  lchk_sound [] lsk_nil
    2 16487471 296156952 183 0 (by decide +kernel) rfl (by decide)

private theorem cover51 : LGh 2 17398381 312429312 193 0 :=
  lchk_sound [] lsk_nil
    2 17398381 312429312 193 0 (by decide +kernel) rfl (by decide)

private theorem cover52 : LGh 2 17580563 315683784 195 0 :=
  lchk_sound [] lsk_nil
    2 17580563 315683784 195 0 (by decide +kernel) rfl (by decide)

private theorem cover53 : LGh 2 17944927 322192728 199 0 :=
  lchk_sound [] lsk_nil
    2 17944927 322192728 199 0 (by decide +kernel) rfl (by decide)

private theorem cover54 : LGh 2 18127109 325447200 201 0 :=
  lchk_sound [] lsk_nil
    2 18127109 325447200 201 0 (by decide +kernel) rfl (by decide)

private theorem cover55 : LGh 2 19220201 344974032 213 0 :=
  lchk_sound [] lsk_nil
    2 19220201 344974032 213 0 (by decide +kernel) rfl (by decide)

private theorem cover56 : LGh 2 20131111 361246392 223 0 :=
  lchk_sound [] lsk_nil
    2 20131111 361246392 223 0 (by decide +kernel) rfl (by decide)

private theorem cover57 : LGh 2 20313293 364500864 225 0 :=
  lchk_sound [] lsk_nil
    2 20313293 364500864 225 0 (by decide +kernel) rfl (by decide)

private theorem cover58 : LGh 2 20677657 371009808 229 0 :=
  lchk_sound [] lsk_nil
    2 20677657 371009808 229 0 (by decide +kernel) rfl (by decide)

private theorem cover59 : LGh 2 20859839 374264280 231 0 :=
  lchk_sound [] lsk_nil
    2 20859839 374264280 231 0 (by decide +kernel) rfl (by decide)

private theorem cover60 : LGh 2 21224203 380773224 235 0 :=
  lchk_sound [] lsk_nil
    2 21224203 380773224 235 0 (by decide +kernel) rfl (by decide)

private theorem cover61 : LGh 2 21770749 390536640 241 0 :=
  lchk_sound [] lsk_nil
    2 21770749 390536640 241 0 (by decide +kernel) rfl (by decide)

private theorem cover62 : LGh 2 21952931 393791112 243 0 :=
  lchk_sound [] lsk_nil
    2 21952931 393791112 243 0 (by decide +kernel) rfl (by decide)

private theorem cover63 : LGh 2 22499477 403554528 249 0 :=
  lchk_sound [] lsk_nil
    2 22499477 403554528 249 0 (by decide +kernel) rfl (by decide)

private theorem cover64 : LGh 3 91091 1627236 15 0 :=
  lchk_sound [(2, 13572559, 244085400, 151), (2, 12661649, 227813040, 141), (2, 12479467, 224558568, 139), (2, 13754741, 247339872, 153), (2, 14301287, 257103288, 159), (2, 14847833, 266866704, 165), (2, 15212197, 273375648, 169), (2, 15394379, 276630120, 171), (2, 15758743, 283139064, 175), (2, 16305289, 292902480, 181), (2, 16487471, 296156952, 183), (2, 17398381, 312429312, 193), (2, 17580563, 315683784, 195), (2, 17944927, 322192728, 199), (2, 18127109, 325447200, 201), (2, 19220201, 344974032, 213), (2, 20131111, 361246392, 223), (2, 20313293, 364500864, 225), (2, 20677657, 371009808, 229), (2, 20859839, 374264280, 231), (2, 21224203, 380773224, 235), (2, 21770749, 390536640, 241), (2, 21952931, 393791112, 243), (2, 22499477, 403554528, 249)] (lsk_cons cover40 (lsk_cons cover41 (lsk_cons cover42 (lsk_cons cover43 (lsk_cons cover44 (lsk_cons cover45 (lsk_cons cover46 (lsk_cons cover47 (lsk_cons cover48 (lsk_cons cover49 (lsk_cons cover50 (lsk_cons cover51 (lsk_cons cover52 (lsk_cons cover53 (lsk_cons cover54 (lsk_cons cover55 (lsk_cons cover56 (lsk_cons cover57 (lsk_cons cover58 (lsk_cons cover59 (lsk_cons cover60 (lsk_cons cover61 (lsk_cons cover62 (lsk_cons cover63 lsk_nil))))))))))))))))))))))))
    3 91091 1627236 15 0 (by decide +kernel) rfl (by decide)

private theorem cover65 : LGh 2 553553 9959040 81 0 :=
  lchk_sound [] lsk_nil
    2 553553 9959040 81 0 (by decide +kernel) rfl (by decide)

private theorem cover66 : LGh 2 581581 10456992 85 0 :=
  lchk_sound [] lsk_nil
    2 581581 10456992 85 0 (by decide +kernel) rfl (by decide)

private theorem cover67 : LGh 2 623623 11203920 91 0 :=
  lchk_sound [] lsk_nil
    2 623623 11203920 91 0 (by decide +kernel) rfl (by decide)

private theorem cover68 : LGh 2 679679 12199824 99 0 :=
  lchk_sound [] lsk_nil
    2 679679 12199824 99 0 (by decide +kernel) rfl (by decide)

private theorem cover69 : LGh 2 707707 12697776 103 0 :=
  lchk_sound [] lsk_nil
    2 707707 12697776 103 0 (by decide +kernel) rfl (by decide)

private theorem cover70 : LGh 2 43730687 786888648 81 0 :=
  lchk_sound [] lsk_nil
    2 43730687 786888648 81 0 (by decide +kernel) rfl (by decide)

private theorem cover71 : LGh 2 721721 12946752 105 0 :=
  lchk_sound [] lsk_nil
    2 721721 12946752 105 0 (by decide +kernel) rfl (by decide)

private theorem cover72 : LGh 2 48271223 868054824 85 0 :=
  lchk_sound [] lsk_nil
    2 48271223 868054824 85 0 (by decide +kernel) rfl (by decide)

private theorem cover73 : LGh 2 749749 13444704 109 0 :=
  lchk_sound [] lsk_nil
    2 749749 13444704 109 0 (by decide +kernel) rfl (by decide)

private theorem cover74 : LGh 2 763763 13693680 111 0 :=
  lchk_sound [] lsk_nil
    2 763763 13693680 111 0 (by decide +kernel) rfl (by decide)

private theorem cover75 : LGh 2 55502447 997273368 91 0 :=
  lchk_sound [] lsk_nil
    2 55502447 997273368 91 0 (by decide +kernel) rfl (by decide)

private theorem cover76 : LGh 2 791791 14191632 115 0 :=
  lchk_sound [] lsk_nil
    2 791791 14191632 115 0 (by decide +kernel) rfl (by decide)

private theorem cover77 : LGh 2 65928863 1183507416 99 0 :=
  lchk_sound [] lsk_nil
    2 65928863 1183507416 99 0 (by decide +kernel) rfl (by decide)

private theorem cover78 : LGh 3 7007 124488 15 0 :=
  lchk_sound [(2, 553553, 9959040, 81), (2, 581581, 10456992, 85), (2, 623623, 11203920, 91), (2, 679679, 12199824, 99), (2, 707707, 12697776, 103), (2, 43730687, 786888648, 81), (2, 721721, 12946752, 105), (2, 48271223, 868054824, 85), (2, 749749, 13444704, 109), (2, 763763, 13693680, 111), (2, 55502447, 997273368, 91), (2, 791791, 14191632, 115), (2, 65928863, 1183507416, 99)] (lsk_cons cover65 (lsk_cons cover66 (lsk_cons cover67 (lsk_cons cover68 (lsk_cons cover69 (lsk_cons cover70 (lsk_cons cover71 (lsk_cons cover72 (lsk_cons cover73 (lsk_cons cover74 (lsk_cons cover75 (lsk_cons cover76 (lsk_cons cover77 lsk_nil)))))))))))))
    3 7007 124488 15 0 (by decide +kernel) rfl (by decide)

private theorem cover79 : LGh 3 155771 2729844 19 0 :=
  lchk_sound [] lsk_nil
    3 155771 2729844 19 0 (by decide +kernel) rfl (by decide)

private theorem cover80 : LGh 3 10241 177840 21 0 :=
  lchk_sound [] lsk_nil
    3 10241 177840 21 0 (by decide +kernel) rfl (by decide)

private theorem cover81 : LGh 3 9163 160056 19 0 :=
  lchk_sound [] lsk_nil
    3 9163 160056 19 0 (by decide +kernel) rfl (by decide)

private theorem cover82 : LGh 3 194579 3387852 21 0 :=
  lchk_sound [] lsk_nil
    3 194579 3387852 21 0 (by decide +kernel) rfl (by decide)

private theorem cover83 : LGh 3 2648107 46416240 19 0 :=
  lchk_sound [] lsk_nil
    3 2648107 46416240 19 0 (by decide +kernel) rfl (by decide)

private theorem cover84 : LGh 3 12397 213408 25 0 :=
  lchk_sound [] lsk_nil
    3 12397 213408 25 0 (by decide +kernel) rfl (by decide)

private theorem cover85 : LGh 3 3697001 64378080 21 0 :=
  lchk_sound [] lsk_nil
    3 3697001 64378080 21 0 (by decide +kernel) rfl (by decide)

private theorem cover86 : LGh 4 539 8892 13 0 :=
  lchk_sound [(3, 91091, 1627236, 15), (3, 7007, 124488, 15), (3, 155771, 2729844, 19), (3, 10241, 177840, 21), (3, 9163, 160056, 19), (3, 194579, 3387852, 21), (3, 2648107, 46416240, 19), (3, 12397, 213408, 25), (3, 3697001, 64378080, 21)] (lsk_cons cover64 (lsk_cons cover78 (lsk_cons cover79 (lsk_cons cover80 (lsk_cons cover81 (lsk_cons cover82 (lsk_cons cover83 (lsk_cons cover84 (lsk_cons cover85 lsk_nil)))))))))
    4 539 8892 13 0 (by decide +kernel) rfl (by decide)

private theorem cover87 : LGh 2 13950937 251113044 183 0 :=
  lchk_sound [] lsk_nil
    2 13950937 251113044 183 0 (by decide +kernel) rfl (by decide)

private theorem cover88 : LGh 2 16263247 292505304 213 0 :=
  lchk_sound [] lsk_nil
    2 16263247 292505304 213 0 (by decide +kernel) rfl (by decide)

private theorem cover89 : LGh 2 17034017 306302724 223 0 :=
  lchk_sound [] lsk_nil
    2 17034017 306302724 223 0 (by decide +kernel) rfl (by decide)

private theorem cover90 : LGh 2 17188171 309062208 225 0 :=
  lchk_sound [] lsk_nil
    2 17188171 309062208 225 0 (by decide +kernel) rfl (by decide)

private theorem cover91 : LGh 2 14721707 264910464 193 0 :=
  lchk_sound [] lsk_nil
    2 14721707 264910464 193 0 (by decide +kernel) rfl (by decide)

private theorem cover92 : LGh 2 14875861 267669948 195 0 :=
  lchk_sound [] lsk_nil
    2 14875861 267669948 195 0 (by decide +kernel) rfl (by decide)

private theorem cover93 : LGh 2 17496479 314581176 229 0 :=
  lchk_sound [] lsk_nil
    2 17496479 314581176 229 0 (by decide +kernel) rfl (by decide)

private theorem cover94 : LGh 2 15338323 275948400 201 0 :=
  lchk_sound [] lsk_nil
    2 15338323 275948400 201 0 (by decide +kernel) rfl (by decide)

private theorem cover95 : LGh 2 15184169 273188916 199 0 :=
  lchk_sound [] lsk_nil
    2 15184169 273188916 199 0 (by decide +kernel) rfl (by decide)

private theorem cover96 : LGh 2 17650633 317340660 231 0 :=
  lchk_sound [] lsk_nil
    2 17650633 317340660 231 0 (by decide +kernel) rfl (by decide)

private theorem cover97 : LGh 2 17958941 322859628 235 0 :=
  lchk_sound [] lsk_nil
    2 17958941 322859628 235 0 (by decide +kernel) rfl (by decide)

private theorem cover98 : LGh 2 18421403 331138080 241 0 :=
  lchk_sound [] lsk_nil
    2 18421403 331138080 241 0 (by decide +kernel) rfl (by decide)

private theorem cover99 : LGh 2 18575557 333897564 243 0 :=
  lchk_sound [] lsk_nil
    2 18575557 333897564 243 0 (by decide +kernel) rfl (by decide)

private theorem cover100 : LGh 2 19038019 342176016 249 0 :=
  lchk_sound [] lsk_nil
    2 19038019 342176016 249 0 (by decide +kernel) rfl (by decide)

private theorem cover101 : LGh 2 19346327 347694984 253 0 :=
  lchk_sound [] lsk_nil
    2 19346327 347694984 253 0 (by decide +kernel) rfl (by decide)

private theorem cover102 : LGh 2 19808789 355973436 259 0 :=
  lchk_sound [] lsk_nil
    2 19808789 355973436 259 0 (by decide +kernel) rfl (by decide)

private theorem cover103 : LGh 2 20271251 364251888 265 0 :=
  lchk_sound [] lsk_nil
    2 20271251 364251888 265 0 (by decide +kernel) rfl (by decide)

private theorem cover104 : LGh 2 20733713 372530340 271 0 :=
  lchk_sound [] lsk_nil
    2 20733713 372530340 271 0 (by decide +kernel) rfl (by decide)

private theorem cover105 : LGh 2 20887867 375289824 273 0 :=
  lchk_sound [] lsk_nil
    2 20887867 375289824 273 0 (by decide +kernel) rfl (by decide)

private theorem cover106 : LGh 2 21350329 383568276 279 0 :=
  lchk_sound [] lsk_nil
    2 21350329 383568276 279 0 (by decide +kernel) rfl (by decide)

private theorem cover107 : LGh 2 21658637 389087244 283 0 :=
  lchk_sound [] lsk_nil
    2 21658637 389087244 283 0 (by decide +kernel) rfl (by decide)

private theorem cover108 : LGh 2 21812791 391846728 285 0 :=
  lchk_sound [] lsk_nil
    2 21812791 391846728 285 0 (by decide +kernel) rfl (by decide)

private theorem cover109 : LGh 2 22275253 400125180 291 0 :=
  lchk_sound [] lsk_nil
    2 22275253 400125180 291 0 (by decide +kernel) rfl (by decide)

private theorem cover110 : LGh 2 22583561 405644148 295 0 :=
  lchk_sound [] lsk_nil
    2 22583561 405644148 295 0 (by decide +kernel) rfl (by decide)

private theorem cover111 : LGh 2 23046023 413922600 301 0 :=
  lchk_sound [] lsk_nil
    2 23046023 413922600 301 0 (by decide +kernel) rfl (by decide)

private theorem cover112 : LGh 2 23662639 424960536 309 0 :=
  lchk_sound [] lsk_nil
    2 23662639 424960536 309 0 (by decide +kernel) rfl (by decide)

private theorem cover113 : LGh 2 23970947 430479504 313 0 :=
  lchk_sound [] lsk_nil
    2 23970947 430479504 313 0 (by decide +kernel) rfl (by decide)

private theorem cover114 : LGh 2 24125101 433238988 315 0 :=
  lchk_sound [] lsk_nil
    2 24125101 433238988 315 0 (by decide +kernel) rfl (by decide)

private theorem cover115 : LGh 2 24433409 438757956 319 0 :=
  lchk_sound [] lsk_nil
    2 24433409 438757956 319 0 (by decide +kernel) rfl (by decide)

private theorem cover116 : LGh 2 24895871 447036408 325 0 :=
  lchk_sound [] lsk_nil
    2 24895871 447036408 325 0 (by decide +kernel) rfl (by decide)

private theorem cover117 : LGh 2 25512487 458074344 333 0 :=
  lchk_sound [] lsk_nil
    2 25512487 458074344 333 0 (by decide +kernel) rfl (by decide)

private theorem cover118 : LGh 2 25974949 466352796 339 0 :=
  lchk_sound [] lsk_nil
    2 25974949 466352796 339 0 (by decide +kernel) rfl (by decide)

private theorem cover119 : LGh 2 26745719 480150216 349 0 :=
  lchk_sound [] lsk_nil
    2 26745719 480150216 349 0 (by decide +kernel) rfl (by decide)

private theorem cover120 : LGh 2 26899873 482909700 351 0 :=
  lchk_sound [] lsk_nil
    2 26899873 482909700 351 0 (by decide +kernel) rfl (by decide)

private theorem cover121 : LGh 2 27208181 488428668 355 0 :=
  lchk_sound [] lsk_nil
    2 27208181 488428668 355 0 (by decide +kernel) rfl (by decide)

private theorem cover122 : LGh 2 27670643 496707120 361 0 :=
  lchk_sound [] lsk_nil
    2 27670643 496707120 361 0 (by decide +kernel) rfl (by decide)

private theorem cover123 : LGh 2 27824797 499466604 363 0 :=
  lchk_sound [] lsk_nil
    2 27824797 499466604 363 0 (by decide +kernel) rfl (by decide)

private theorem cover124 : LGh 2 28287259 507745056 369 0 :=
  lchk_sound [] lsk_nil
    2 28287259 507745056 369 0 (by decide +kernel) rfl (by decide)

private theorem cover125 : LGh 2 28749721 516023508 375 0 :=
  lchk_sound [] lsk_nil
    2 28749721 516023508 375 0 (by decide +kernel) rfl (by decide)

private theorem cover126 : LGh 2 29058029 521542476 379 0 :=
  lchk_sound [] lsk_nil
    2 29058029 521542476 379 0 (by decide +kernel) rfl (by decide)

private theorem cover127 : LGh 2 29212183 524301960 381 0 :=
  lchk_sound [] lsk_nil
    2 29212183 524301960 381 0 (by decide +kernel) rfl (by decide)

private theorem cover128 : LGh 2 29520491 529820928 385 0 :=
  lchk_sound [] lsk_nil
    2 29520491 529820928 385 0 (by decide +kernel) rfl (by decide)

private theorem cover129 : LGh 2 29982953 538099380 391 0 :=
  lchk_sound [] lsk_nil
    2 29982953 538099380 391 0 (by decide +kernel) rfl (by decide)

private theorem cover130 : LGh 2 30137107 540858864 393 0 :=
  lchk_sound [] lsk_nil
    2 30137107 540858864 393 0 (by decide +kernel) rfl (by decide)

private theorem cover131 : LGh 3 77077 1379742 15 0 :=
  lchk_sound [(2, 13950937, 251113044, 183), (2, 16263247, 292505304, 213), (2, 17034017, 306302724, 223), (2, 17188171, 309062208, 225), (2, 14721707, 264910464, 193), (2, 14875861, 267669948, 195), (2, 17496479, 314581176, 229), (2, 15338323, 275948400, 201), (2, 15184169, 273188916, 199), (2, 17650633, 317340660, 231), (2, 17958941, 322859628, 235), (2, 18421403, 331138080, 241), (2, 18575557, 333897564, 243), (2, 19038019, 342176016, 249), (2, 19346327, 347694984, 253), (2, 19808789, 355973436, 259), (2, 20271251, 364251888, 265), (2, 20733713, 372530340, 271), (2, 20887867, 375289824, 273), (2, 21350329, 383568276, 279), (2, 21658637, 389087244, 283), (2, 21812791, 391846728, 285), (2, 22275253, 400125180, 291), (2, 22583561, 405644148, 295), (2, 23046023, 413922600, 301), (2, 23662639, 424960536, 309), (2, 23970947, 430479504, 313), (2, 24125101, 433238988, 315), (2, 24433409, 438757956, 319), (2, 24895871, 447036408, 325), (2, 25512487, 458074344, 333), (2, 25974949, 466352796, 339), (2, 26745719, 480150216, 349), (2, 26899873, 482909700, 351), (2, 27208181, 488428668, 355), (2, 27670643, 496707120, 361), (2, 27824797, 499466604, 363), (2, 28287259, 507745056, 369), (2, 28749721, 516023508, 375), (2, 29058029, 521542476, 379), (2, 29212183, 524301960, 381), (2, 29520491, 529820928, 385), (2, 29982953, 538099380, 391), (2, 30137107, 540858864, 393)] (lsk_cons cover87 (lsk_cons cover88 (lsk_cons cover89 (lsk_cons cover90 (lsk_cons cover91 (lsk_cons cover92 (lsk_cons cover93 (lsk_cons cover94 (lsk_cons cover95 (lsk_cons cover96 (lsk_cons cover97 (lsk_cons cover98 (lsk_cons cover99 (lsk_cons cover100 (lsk_cons cover101 (lsk_cons cover102 (lsk_cons cover103 (lsk_cons cover104 (lsk_cons cover105 (lsk_cons cover106 (lsk_cons cover107 (lsk_cons cover108 (lsk_cons cover109 (lsk_cons cover110 (lsk_cons cover111 (lsk_cons cover112 (lsk_cons cover113 (lsk_cons cover114 (lsk_cons cover115 (lsk_cons cover116 (lsk_cons cover117 (lsk_cons cover118 (lsk_cons cover119 (lsk_cons cover120 (lsk_cons cover121 (lsk_cons cover122 (lsk_cons cover123 (lsk_cons cover124 (lsk_cons cover125 (lsk_cons cover126 (lsk_cons cover127 (lsk_cons cover128 (lsk_cons cover129 (lsk_cons cover130 lsk_nil))))))))))))))))))))))))))))))))))))))))))))
    3 77077 1379742 15 0 (by decide +kernel) rfl (by decide)

private theorem cover132 : LGh 3 1002001 18035199 15 0 :=
  lchk_sound [] lsk_nil
    3 1002001 18035199 15 0 (by decide +kernel) rfl (by decide)

private theorem cover133 : LGh 3 100793 1773954 19 0 :=
  lchk_sound [] lsk_nil
    3 100793 1773954 19 0 (by decide +kernel) rfl (by decide)

private theorem cover134 : LGh 3 112651 1971060 21 0 :=
  lchk_sound [] lsk_nil
    3 112651 1971060 21 0 (by decide +kernel) rfl (by decide)

private theorem cover135 : LGh 3 136367 2365272 25 0 :=
  lchk_sound [] lsk_nil
    3 136367 2365272 25 0 (by decide +kernel) rfl (by decide)

private theorem cover136 : LGh 3 1713481 30255771 19 0 :=
  lchk_sound [] lsk_nil
    3 1713481 30255771 19 0 (by decide +kernel) rfl (by decide)

private theorem cover137 : LGh 3 2140369 37548693 21 0 :=
  lchk_sound [] lsk_nil
    3 2140369 37548693 21 0 (by decide +kernel) rfl (by decide)

private theorem cover138 : LGh 4 5929 98553 13 0 :=
  lchk_sound [(3, 77077, 1379742, 15), (3, 1002001, 18035199, 15), (3, 100793, 1773954, 19), (3, 112651, 1971060, 21), (3, 136367, 2365272, 25), (3, 1713481, 30255771, 19), (3, 2140369, 37548693, 21)] (lsk_cons cover131 (lsk_cons cover132 (lsk_cons cover133 (lsk_cons cover134 (lsk_cons cover135 (lsk_cons cover136 (lsk_cons cover137 lsk_nil)))))))
    4 5929 98553 13 0 (by decide +kernel) rfl (by decide)

private theorem cover139 : LGh 3 1108723 19526832 19 0 :=
  lchk_sound [] lsk_nil
    3 1108723 19526832 19 0 (by decide +kernel) rfl (by decide)

private theorem cover140 : LGh 3 1239161 21696480 21 0 :=
  lchk_sound [] lsk_nil
    3 1239161 21696480 21 0 (by decide +kernel) rfl (by decide)

private theorem cover141 : LGh 4 65219 1084824 13 0 :=
  lchk_sound [(3, 1108723, 19526832, 19), (3, 1239161, 21696480, 21)] (lsk_cons cover139 (lsk_cons cover140 lsk_nil))
    4 65219 1084824 13 0 (by decide +kernel) rfl (by decide)

private theorem cover142 : LGh 4 717409 11933805 13 0 :=
  lchk_sound [] lsk_nil
    4 717409 11933805 13 0 (by decide +kernel) rfl (by decide)

private theorem cover143 : LGh 4 7891499 131272596 13 0 :=
  lchk_sound [] lsk_nil
    4 7891499 131272596 13 0 (by decide +kernel) rfl (by decide)

private theorem cover144 : LGh 4 86806489 1443999297 13 0 :=
  lchk_sound [] lsk_nil
    4 86806489 1443999297 13 0 (by decide +kernel) rfl (by decide)

private theorem cover145 : LGh 4 954871379 15883993008 13 0 :=
  lchk_sound [] lsk_nil
    4 954871379 15883993008 13 0 (by decide +kernel) rfl (by decide)

private theorem cover146 : LGh 4 10503585169 174723923829 13 0 :=
  lchk_sound [] lsk_nil
    4 10503585169 174723923829 13 0 (by decide +kernel) rfl (by decide)

private theorem cover147 : LGh 4 115539436859 1921963162860 13 0 :=
  lchk_sound [] lsk_nil
    4 115539436859 1921963162860 13 0 (by decide +kernel) rfl (by decide)

private theorem cover148 : LGh 4 1270933805449 21141594792201 13 0 :=
  lchk_sound [] lsk_nil
    4 1270933805449 21141594792201 13 0 (by decide +kernel) rfl (by decide)

private theorem cover149 : LGh 4 13980271859939 232557542714952 13 0 :=
  lchk_sound [] lsk_nil
    4 13980271859939 232557542714952 13 0 (by decide +kernel) rfl (by decide)

private theorem cover150 : LGh 4 153782990459329 2558132969865213 13 0 :=
  lchk_sound [] lsk_nil
    4 153782990459329 2558132969865213 13 0 (by decide +kernel) rfl (by decide)

private theorem cover151 : LGh 4 1691612895052619 28139462668518084 13 0 :=
  lchk_sound [] lsk_nil
    4 1691612895052619 28139462668518084 13 0 (by decide +kernel) rfl (by decide)

private theorem cover152 : LGh 2 4757753 85612800 99 0 :=
  lchk_sound [] lsk_nil
    2 4757753 85612800 99 0 (by decide +kernel) rfl (by decide)

private theorem cover153 : LGh 2 4953949 89107200 103 0 :=
  lchk_sound [] lsk_nil
    2 4953949 89107200 103 0 (by decide +kernel) rfl (by decide)

private theorem cover154 : LGh 2 5052047 90854400 105 0 :=
  lchk_sound [] lsk_nil
    2 5052047 90854400 105 0 (by decide +kernel) rfl (by decide)

private theorem cover155 : LGh 2 5248243 94348800 109 0 :=
  lchk_sound [] lsk_nil
    2 5248243 94348800 109 0 (by decide +kernel) rfl (by decide)

private theorem cover156 : LGh 2 5346341 96096000 111 0 :=
  lchk_sound [] lsk_nil
    2 5346341 96096000 111 0 (by decide +kernel) rfl (by decide)

private theorem cover157 : LGh 2 5542537 99590400 115 0 :=
  lchk_sound [] lsk_nil
    2 5542537 99590400 115 0 (by decide +kernel) rfl (by decide)

private theorem cover158 : LGh 2 6229223 111820800 129 0 :=
  lchk_sound [] lsk_nil
    2 6229223 111820800 129 0 (by decide +kernel) rfl (by decide)

private theorem cover159 : LGh 2 6425419 115315200 133 0 :=
  lchk_sound [] lsk_nil
    2 6425419 115315200 133 0 (by decide +kernel) rfl (by decide)

private theorem cover160 : LGh 2 6719713 120556800 139 0 :=
  lchk_sound [] lsk_nil
    2 6719713 120556800 139 0 (by decide +kernel) rfl (by decide)

private theorem cover161 : LGh 2 6817811 122304000 141 0 :=
  lchk_sound [] lsk_nil
    2 6817811 122304000 141 0 (by decide +kernel) rfl (by decide)

private theorem cover162 : LGh 3 49049 873600 15 0 :=
  lchk_sound [(2, 4757753, 85612800, 99), (2, 4953949, 89107200, 103), (2, 5052047, 90854400, 105), (2, 5248243, 94348800, 109), (2, 5346341, 96096000, 111), (2, 5542537, 99590400, 115), (2, 6229223, 111820800, 129), (2, 6425419, 115315200, 133), (2, 6719713, 120556800, 139), (2, 6817811, 122304000, 141)] (lsk_cons cover152 (lsk_cons cover153 (lsk_cons cover154 (lsk_cons cover155 (lsk_cons cover156 (lsk_cons cover157 (lsk_cons cover158 (lsk_cons cover159 (lsk_cons cover160 (lsk_cons cover161 lsk_nil))))))))))
    3 49049 873600 15 0 (by decide +kernel) rfl (by decide)

private theorem cover163 : LGh 3 64141 1123200 19 0 :=
  lchk_sound [] lsk_nil
    3 64141 1123200 19 0 (by decide +kernel) rfl (by decide)

private theorem cover164 : LGh 3 71687 1248000 21 0 :=
  lchk_sound [] lsk_nil
    3 71687 1248000 21 0 (by decide +kernel) rfl (by decide)

private theorem cover165 : LGh 3 1090397 19156800 19 0 :=
  lchk_sound [] lsk_nil
    3 1090397 19156800 19 0 (by decide +kernel) rfl (by decide)

private theorem cover166 : LGh 3 86779 1497600 25 0 :=
  lchk_sound [] lsk_nil
    3 86779 1497600 25 0 (by decide +kernel) rfl (by decide)

private theorem cover167 : LGh 3 1362053 23774400 21 0 :=
  lchk_sound [] lsk_nil
    3 1362053 23774400 21 0 (by decide +kernel) rfl (by decide)

private theorem cover168 : LGh 4 3773 62400 13 0 :=
  lchk_sound [(3, 49049, 873600, 15), (3, 64141, 1123200, 19), (3, 71687, 1248000, 21), (3, 1090397, 19156800, 19), (3, 86779, 1497600, 25), (3, 1362053, 23774400, 21)] (lsk_cons cover162 (lsk_cons cover163 (lsk_cons cover164 (lsk_cons cover165 (lsk_cons cover166 (lsk_cons cover167 lsk_nil))))))
    4 3773 62400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover169 : LGh 3 705551 12448800 19 0 :=
  lchk_sound [] lsk_nil
    3 705551 12448800 19 0 (by decide +kernel) rfl (by decide)

private theorem cover170 : LGh 3 788557 13832000 21 0 :=
  lchk_sound [] lsk_nil
    3 788557 13832000 21 0 (by decide +kernel) rfl (by decide)

private theorem cover171 : LGh 3 954569 16598400 25 0 :=
  lchk_sound [] lsk_nil
    3 954569 16598400 25 0 (by decide +kernel) rfl (by decide)

private theorem cover172 : LGh 4 41503 691600 13 0 :=
  lchk_sound [(3, 705551, 12448800, 19), (3, 788557, 13832000, 21), (3, 954569, 16598400, 25)] (lsk_cons cover169 (lsk_cons cover170 (lsk_cons cover171 lsk_nil)))
    4 41503 691600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover173 : LGh 4 456533 7612800 13 0 :=
  lchk_sound [] lsk_nil
    4 456533 7612800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover174 : LGh 4 5021863 83746000 13 0 :=
  lchk_sound [] lsk_nil
    4 5021863 83746000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover175 : LGh 4 55240493 921211200 13 0 :=
  lchk_sound [] lsk_nil
    4 55240493 921211200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover176 : LGh 4 607645423 10133328400 13 0 :=
  lchk_sound [] lsk_nil
    4 607645423 10133328400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover177 : LGh 4 6684099653 111466617600 13 0 :=
  lchk_sound [] lsk_nil
    4 6684099653 111466617600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover178 : LGh 4 73525096183 1226132798800 13 0 :=
  lchk_sound [] lsk_nil
    4 73525096183 1226132798800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover179 : LGh 4 808776058013 13487460792000 13 0 :=
  lchk_sound [] lsk_nil
    4 808776058013 13487460792000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover180 : LGh 4 8896536638143 148362068717200 13 0 :=
  lchk_sound [] lsk_nil
    4 8896536638143 148362068717200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover181 : LGh 4 97861903019573 1631982755894400 13 0 :=
  lchk_sound [] lsk_nil
    4 97861903019573 1631982755894400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover182 : LGh 4 1076480933215303 17951810314843600 13 0 :=
  lchk_sound [] lsk_nil
    4 1076480933215303 17951810314843600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover183 : LGh 2 34677643 623973168 103 0 :=
  lchk_sound [] lsk_nil
    2 34677643 623973168 103 0 (by decide +kernel) rfl (by decide)

private theorem cover184 : LGh 2 35364329 636207936 105 0 :=
  lchk_sound [] lsk_nil
    2 35364329 636207936 105 0 (by decide +kernel) rfl (by decide)

private theorem cover185 : LGh 2 36737701 660677472 109 0 :=
  lchk_sound [] lsk_nil
    2 36737701 660677472 109 0 (by decide +kernel) rfl (by decide)

private theorem cover186 : LGh 2 38797759 697381776 115 0 :=
  lchk_sound [] lsk_nil
    2 38797759 697381776 115 0 (by decide +kernel) rfl (by decide)

private theorem cover187 : LGh 2 37424387 672912240 111 0 :=
  lchk_sound [] lsk_nil
    2 37424387 672912240 111 0 (by decide +kernel) rfl (by decide)

private theorem cover188 : LGh 2 43604561 783025152 129 0 :=
  lchk_sound [] lsk_nil
    2 43604561 783025152 129 0 (by decide +kernel) rfl (by decide)

private theorem cover189 : LGh 2 44977933 807494688 133 0 :=
  lchk_sound [] lsk_nil
    2 44977933 807494688 133 0 (by decide +kernel) rfl (by decide)

private theorem cover190 : LGh 2 47037991 844198992 139 0 :=
  lchk_sound [] lsk_nil
    2 47037991 844198992 139 0 (by decide +kernel) rfl (by decide)

private theorem cover191 : LGh 2 47724677 856433760 141 0 :=
  lchk_sound [] lsk_nil
    2 47724677 856433760 141 0 (by decide +kernel) rfl (by decide)

private theorem cover192 : LGh 2 51158107 917607600 151 0 :=
  lchk_sound [] lsk_nil
    2 51158107 917607600 151 0 (by decide +kernel) rfl (by decide)

private theorem cover193 : LGh 2 51844793 929842368 153 0 :=
  lchk_sound [] lsk_nil
    2 51844793 929842368 153 0 (by decide +kernel) rfl (by decide)

private theorem cover194 : LGh 3 343343 6117384 15 0 :=
  lchk_sound [(2, 34677643, 623973168, 103), (2, 35364329, 636207936, 105), (2, 36737701, 660677472, 109), (2, 38797759, 697381776, 115), (2, 37424387, 672912240, 111), (2, 43604561, 783025152, 129), (2, 44977933, 807494688, 133), (2, 47037991, 844198992, 139), (2, 47724677, 856433760, 141), (2, 51158107, 917607600, 151), (2, 51844793, 929842368, 153)] (lsk_cons cover183 (lsk_cons cover184 (lsk_cons cover185 (lsk_cons cover186 (lsk_cons cover187 (lsk_cons cover188 (lsk_cons cover189 (lsk_cons cover190 (lsk_cons cover191 (lsk_cons cover192 (lsk_cons cover193 lsk_nil)))))))))))
    3 343343 6117384 15 0 (by decide +kernel) rfl (by decide)

private theorem cover195 : LGh 3 448987 7865208 19 0 :=
  lchk_sound [] lsk_nil
    3 448987 7865208 19 0 (by decide +kernel) rfl (by decide)

private theorem cover196 : LGh 3 501809 8739120 21 0 :=
  lchk_sound [] lsk_nil
    3 501809 8739120 21 0 (by decide +kernel) rfl (by decide)

private theorem cover197 : LGh 4 26411 436956 13 0 :=
  lchk_sound [(3, 343343, 6117384, 15), (3, 448987, 7865208, 19), (3, 501809, 8739120, 21)] (lsk_cons cover194 (lsk_cons cover195 (lsk_cons cover196 lsk_nil)))
    4 26411 436956 13 0 (by decide +kernel) rfl (by decide)

private theorem cover198 : LGh 4 290521 4842929 13 0 :=
  lchk_sound [] lsk_nil
    4 290521 4842929 13 0 (by decide +kernel) rfl (by decide)

private theorem cover199 : LGh 4 3195731 53308632 13 0 :=
  lchk_sound [] lsk_nil
    4 3195731 53308632 13 0 (by decide +kernel) rfl (by decide)

private theorem cover200 : LGh 4 35153041 586431365 13 0 :=
  lchk_sound [] lsk_nil
    4 35153041 586431365 13 0 (by decide +kernel) rfl (by decide)

private theorem cover201 : LGh 4 386683451 6450781428 13 0 :=
  lchk_sound [] lsk_nil
    4 386683451 6450781428 13 0 (by decide +kernel) rfl (by decide)

private theorem cover202 : LGh 4 4253517961 70958632121 13 0 :=
  lchk_sound [] lsk_nil
    4 4253517961 70958632121 13 0 (by decide +kernel) rfl (by decide)

private theorem cover203 : LGh 4 46788697571 780544989744 13 0 :=
  lchk_sound [] lsk_nil
    4 46788697571 780544989744 13 0 (by decide +kernel) rfl (by decide)

private theorem cover204 : LGh 4 514675673281 8585994923597 13 0 :=
  lchk_sound [] lsk_nil
    4 514675673281 8585994923597 13 0 (by decide +kernel) rfl (by decide)

private theorem cover205 : LGh 4 5661432406091 94445944195980 13 0 :=
  lchk_sound [] lsk_nil
    4 5661432406091 94445944195980 13 0 (by decide +kernel) rfl (by decide)

private theorem cover206 : LGh 4 62275756467001 1038905386192193 13 0 :=
  lchk_sound [] lsk_nil
    4 62275756467001 1038905386192193 13 0 (by decide +kernel) rfl (by decide)

private theorem cover207 : LGh 4 685033321137011 11427959248150536 13 0 :=
  lchk_sound [] lsk_nil
    4 685033321137011 11427959248150536 13 0 (by decide +kernel) rfl (by decide)

private theorem cover208 : LGh 4 184877 3058848 13 0 :=
  lchk_sound [] lsk_nil
    4 184877 3058848 13 0 (by decide +kernel) rfl (by decide)

private theorem cover209 : LGh 4 2033647 33902232 13 0 :=
  lchk_sound [] lsk_nil
    4 2033647 33902232 13 0 (by decide +kernel) rfl (by decide)

private theorem cover210 : LGh 4 22370117 373179456 13 0 :=
  lchk_sound [] lsk_nil
    4 22370117 373179456 13 0 (by decide +kernel) rfl (by decide)

private theorem cover211 : LGh 4 246071287 4105228920 13 0 :=
  lchk_sound [] lsk_nil
    4 246071287 4105228920 13 0 (by decide +kernel) rfl (by decide)

private theorem cover212 : LGh 4 2706784157 45157773024 13 0 :=
  lchk_sound [] lsk_nil
    4 2706784157 45157773024 13 0 (by decide +kernel) rfl (by decide)

private theorem cover213 : LGh 4 29774625727 496735758168 13 0 :=
  lchk_sound [] lsk_nil
    4 29774625727 496735758168 13 0 (by decide +kernel) rfl (by decide)

private theorem cover214 : LGh 4 327520882997 5464093594752 13 0 :=
  lchk_sound [] lsk_nil
    4 327520882997 5464093594752 13 0 (by decide +kernel) rfl (by decide)

private theorem cover215 : LGh 4 3602729712967 60105029797176 13 0 :=
  lchk_sound [] lsk_nil
    4 3602729712967 60105029797176 13 0 (by decide +kernel) rfl (by decide)

private theorem cover216 : LGh 4 39630026842637 661155328023840 13 0 :=
  lchk_sound [] lsk_nil
    4 39630026842637 661155328023840 13 0 (by decide +kernel) rfl (by decide)

private theorem cover217 : LGh 4 435930295269007 7272708608517144 13 0 :=
  lchk_sound [] lsk_nil
    4 435930295269007 7272708608517144 13 0 (by decide +kernel) rfl (by decide)

private theorem cover218 : LGh 4 1294139 21412092 13 0 :=
  lchk_sound [] lsk_nil
    4 1294139 21412092 13 0 (by decide +kernel) rfl (by decide)

private theorem cover219 : LGh 4 14235529 237317353 13 0 :=
  lchk_sound [] lsk_nil
    4 14235529 237317353 13 0 (by decide +kernel) rfl (by decide)

private theorem cover220 : LGh 4 156590819 2612275224 13 0 :=
  lchk_sound [] lsk_nil
    4 156590819 2612275224 13 0 (by decide +kernel) rfl (by decide)

private theorem cover221 : LGh 4 1722499009 28736811805 13 0 :=
  lchk_sound [] lsk_nil
    4 1722499009 28736811805 13 0 (by decide +kernel) rfl (by decide)

private theorem cover222 : LGh 4 18947489099 316106714196 13 0 :=
  lchk_sound [] lsk_nil
    4 18947489099 316106714196 13 0 (by decide +kernel) rfl (by decide)

private theorem cover223 : LGh 4 208422380089 3477175640497 13 0 :=
  lchk_sound [] lsk_nil
    4 208422380089 3477175640497 13 0 (by decide +kernel) rfl (by decide)

private theorem cover224 : LGh 4 2292646180979 38248933829808 13 0 :=
  lchk_sound [] lsk_nil
    4 2292646180979 38248933829808 13 0 (by decide +kernel) rfl (by decide)

private theorem cover225 : LGh 4 25219107990769 420738273912229 13 0 :=
  lchk_sound [] lsk_nil
    4 25219107990769 420738273912229 13 0 (by decide +kernel) rfl (by decide)

private theorem cover226 : LGh 4 277410187898459 4628121014818860 13 0 :=
  lchk_sound [] lsk_nil
    4 277410187898459 4628121014818860 13 0 (by decide +kernel) rfl (by decide)

private theorem cover227 : LGh 4 3051512066883049 50909331164791801 13 0 :=
  lchk_sound [] lsk_nil
    4 3051512066883049 50909331164791801 13 0 (by decide +kernel) rfl (by decide)

private theorem cover228 : LGh 4 9058973 149884800 13 0 :=
  lchk_sound [] lsk_nil
    4 9058973 149884800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover229 : LGh 4 99648703 1661223200 13 0 :=
  lchk_sound [] lsk_nil
    4 99648703 1661223200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover230 : LGh 4 1096135733 18285945600 13 0 :=
  lchk_sound [] lsk_nil
    4 1096135733 18285945600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover231 : LGh 4 12057493063 201157892000 13 0 :=
  lchk_sound [] lsk_nil
    4 12057493063 201157892000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover232 : LGh 4 132632423693 2212749302400 13 0 :=
  lchk_sound [] lsk_nil
    4 132632423693 2212749302400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover233 : LGh 4 1458956660623 24340254816800 13 0 :=
  lchk_sound [] lsk_nil
    4 1458956660623 24340254816800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover234 : LGh 4 16048523266853 267742815475200 13 0 :=
  lchk_sound [] lsk_nil
    4 16048523266853 267742815475200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover235 : LGh 4 176533755935383 2945170982717600 13 0 :=
  lchk_sound [] lsk_nil
    4 176533755935383 2945170982717600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover236 : LGh 4 1941871315289213 32396880822384000 13 0 :=
  lchk_sound [] lsk_nil
    4 1941871315289213 32396880822384000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover237 : LGh 4 63412811 1049193756 13 0 :=
  lchk_sound [] lsk_nil
    4 63412811 1049193756 13 0 (by decide +kernel) rfl (by decide)

private theorem cover238 : LGh 4 697540921 11628564129 13 0 :=
  lchk_sound [] lsk_nil
    4 697540921 11628564129 13 0 (by decide +kernel) rfl (by decide)

private theorem cover239 : LGh 4 7672950131 128001638232 13 0 :=
  lchk_sound [] lsk_nil
    4 7672950131 128001638232 13 0 (by decide +kernel) rfl (by decide)

private theorem cover240 : LGh 4 84402451441 1408105453365 13 0 :=
  lchk_sound [] lsk_nil
    4 84402451441 1408105453365 13 0 (by decide +kernel) rfl (by decide)

private theorem cover241 : LGh 4 928426965851 15489247419828 13 0 :=
  lchk_sound [] lsk_nil
    4 928426965851 15489247419828 13 0 (by decide +kernel) rfl (by decide)

private theorem cover242 : LGh 4 10212696624361 170381809050921 13 0 :=
  lchk_sound [] lsk_nil
    4 10212696624361 170381809050921 13 0 (by decide +kernel) rfl (by decide)

private theorem cover243 : LGh 4 112339662867971 1874199986992944 13 0 :=
  lchk_sound [] lsk_nil
    4 112339662867971 1874199986992944 13 0 (by decide +kernel) rfl (by decide)

private theorem cover244 : LGh 4 1235736291547681 20616199944355197 13 0 :=
  lchk_sound [] lsk_nil
    4 1235736291547681 20616199944355197 13 0 (by decide +kernel) rfl (by decide)

private theorem cover245 : LGh 4 443889677 7344356448 13 0 :=
  lchk_sound [] lsk_nil
    4 443889677 7344356448 13 0 (by decide +kernel) rfl (by decide)

private theorem cover246 : LGh 4 4882786447 81399950632 13 0 :=
  lchk_sound [] lsk_nil
    4 4882786447 81399950632 13 0 (by decide +kernel) rfl (by decide)

private theorem cover247 : LGh 4 53710650917 896011486656 13 0 :=
  lchk_sound [] lsk_nil
    4 53710650917 896011486656 13 0 (by decide +kernel) rfl (by decide)

private theorem cover248 : LGh 4 590817160087 9856738382920 13 0 :=
  lchk_sound [] lsk_nil
    4 590817160087 9856738382920 13 0 (by decide +kernel) rfl (by decide)

private theorem cover249 : LGh 4 6498988760957 108424734241824 13 0 :=
  lchk_sound [] lsk_nil
    4 6498988760957 108424734241824 13 0 (by decide +kernel) rfl (by decide)

private theorem cover250 : LGh 4 71488876370527 1192672688689768 13 0 :=
  lchk_sound [] lsk_nil
    4 71488876370527 1192672688689768 13 0 (by decide +kernel) rfl (by decide)

private theorem cover251 : LGh 4 786377640075797 13119400187617152 13 0 :=
  lchk_sound [] lsk_nil
    4 786377640075797 13119400187617152 13 0 (by decide +kernel) rfl (by decide)

private theorem cover252 : LGh 4 3107227739 51410495292 13 0 :=
  lchk_sound [] lsk_nil
    4 3107227739 51410495292 13 0 (by decide +kernel) rfl (by decide)

private theorem cover253 : LGh 4 34179505129 569799656153 13 0 :=
  lchk_sound [] lsk_nil
    4 34179505129 569799656153 13 0 (by decide +kernel) rfl (by decide)

private theorem cover254 : LGh 4 375974556419 6272080425624 13 0 :=
  lchk_sound [] lsk_nil
    4 375974556419 6272080425624 13 0 (by decide +kernel) rfl (by decide)

private theorem cover255 : LGh 4 4135720120609 68997168889805 13 0 :=
  lchk_sound [] lsk_nil
    4 4135720120609 68997168889805 13 0 (by decide +kernel) rfl (by decide)

private theorem cover256 : LGh 4 45492921326699 758973141995796 13 0 :=
  lchk_sound [] lsk_nil
    4 45492921326699 758973141995796 13 0 (by decide +kernel) rfl (by decide)

private theorem cover257 : LGh 4 500422134593689 8348708846161697 13 0 :=
  lchk_sound [] lsk_nil
    4 500422134593689 8348708846161697 13 0 (by decide +kernel) rfl (by decide)

private theorem cover258 : LGh 4 21750594173 359873467200 13 0 :=
  lchk_sound [] lsk_nil
    4 21750594173 359873467200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover259 : LGh 4 239256535903 3988597594800 13 0 :=
  lchk_sound [] lsk_nil
    4 239256535903 3988597594800 13 0 (by decide +kernel) rfl (by decide)

private theorem cover260 : LGh 4 2631821894933 43904562998400 13 0 :=
  lchk_sound [] lsk_nil
    4 2631821894933 43904562998400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover261 : LGh 4 28950040844263 482980182438000 13 0 :=
  lchk_sound [] lsk_nil
    4 28950040844263 482980182438000 13 0 (by decide +kernel) rfl (by decide)

private theorem cover262 : LGh 4 318450449286893 5312811996273600 13 0 :=
  lchk_sound [] lsk_nil
    4 318450449286893 5312811996273600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover263 : LGh 4 3502954942155823 58440961948465200 13 0 :=
  lchk_sound [] lsk_nil
    4 3502954942155823 58440961948465200 13 0 (by decide +kernel) rfl (by decide)

private theorem cover264 : LGh 4 152254159211 2519114270556 13 0 :=
  lchk_sound [] lsk_nil
    4 152254159211 2519114270556 13 0 (by decide +kernel) rfl (by decide)

private theorem cover265 : LGh 4 1674795751321 27920183165329 13 0 :=
  lchk_sound [] lsk_nil
    4 1674795751321 27920183165329 13 0 (by decide +kernel) rfl (by decide)

private theorem cover266 : LGh 4 18422753264531 307331941007832 13 0 :=
  lchk_sound [] lsk_nil
    4 18422753264531 307331941007832 13 0 (by decide +kernel) rfl (by decide)

private theorem cover267 : LGh 4 202650285909841 3380861277275365 13 0 :=
  lchk_sound [] lsk_nil
    4 202650285909841 3380861277275365 13 0 (by decide +kernel) rfl (by decide)

private theorem cover268 : LGh 4 2229153145008251 37189683976218228 13 0 :=
  lchk_sound [] lsk_nil
    4 2229153145008251 37189683976218228 13 0 (by decide +kernel) rfl (by decide)

private theorem cover269 : LGh 4 1065779114477 17633799894048 13 0 :=
  lchk_sound [] lsk_nil
    4 1065779114477 17633799894048 13 0 (by decide +kernel) rfl (by decide)

private theorem cover270 : LGh 4 11723570259247 195441282159032 13 0 :=
  lchk_sound [] lsk_nil
    4 11723570259247 195441282159032 13 0 (by decide +kernel) rfl (by decide)

private theorem cover271 : LGh 4 128959272851717 2151323587073856 13 0 :=
  lchk_sound [] lsk_nil
    4 128959272851717 2151323587073856 13 0 (by decide +kernel) rfl (by decide)

private theorem cover272 : LGh 4 1418552001368887 23666028941136920 13 0 :=
  lchk_sound [] lsk_nil
    4 1418552001368887 23666028941136920 13 0 (by decide +kernel) rfl (by decide)

private theorem cover273 : LGh 4 7460453801339 123436599258492 13 0 :=
  lchk_sound [] lsk_nil
    4 7460453801339 123436599258492 13 0 (by decide +kernel) rfl (by decide)

private theorem cover274 : LGh 4 82064991814729 1368088975114953 13 0 :=
  lchk_sound [] lsk_nil
    4 82064991814729 1368088975114953 13 0 (by decide +kernel) rfl (by decide)

private theorem cover275 : LGh 4 902714909962019 15059265109536024 13 0 :=
  lchk_sound [] lsk_nil
    4 902714909962019 15059265109536024 13 0 (by decide +kernel) rfl (by decide)

private theorem cover276 : LGh 4 52223176609373 864056194809600 13 0 :=
  lchk_sound [] lsk_nil
    4 52223176609373 864056194809600 13 0 (by decide +kernel) rfl (by decide)

private theorem cover277 : LGh 4 574454942703103 9576622825806400 13 0 :=
  lchk_sound [] lsk_nil
    4 574454942703103 9576622825806400 13 0 (by decide +kernel) rfl (by decide)

private theorem cover278 : LGh 4 365562236265611 6048393363667356 13 0 :=
  lchk_sound [] lsk_nil
    4 365562236265611 6048393363667356 13 0 (by decide +kernel) rfl (by decide)

private theorem cover279 : LGh 4 2558935653859277 42338753545671648 13 0 :=
  lchk_sound [] lsk_nil
    4 2558935653859277 42338753545671648 13 0 (by decide +kernel) rfl (by decide)


/- A seed records both checks for a given 7-exponent and 11-exponent. -/
private def Seed (a b : ℕ) : Prop :=
  let u := 7 ^ a * 11 ^ b
  let s := 13 * sigmaPE 7 a * sigmaPE 11 b
  Good 4 u s 13 NB ∧ LG 4 u s 13

private lemma seed_of_checks {a b u s : ℕ} (hu : 7 ^ a * 11 ^ b = u)
    (hs : 13 * sigmaPE 7 a * sigmaPE 11 b = s) (hinv : 16 * u ≤ s)
    (hg : Good 4 u s 13 NB) (hl : LGh 4 u s 13 0) : Seed a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact hl hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j : ℕ} (ha : i ≤ a) (hb : j ≤ b) :
    9 * (7 ^ i * 11 ^ j) * 13 ^ 4 ≤ 9 * (7 ^ a * 11 ^ b) * 13 ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))

private theorem seed1 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 1 * 11 ^ b) * 13 ^ 4 < NB) : Seed 1 b := by
  have hmax : b ≤ 14 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 1 * 11 ^ 15) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 77) (s := 1248) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near60 cover12
  · exact seed_of_checks (u := 847) (s := 13832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover23
  · exact seed_of_checks (u := 9317) (s := 152256) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near116 cover28
  · exact seed_of_checks (u := 102487) (s := 1674920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near241 cover29
  · exact seed_of_checks (u := 1127357) (s := 18424224) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover30
  · exact seed_of_checks (u := 12400927) (s := 202666568) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near301 cover31
  · exact seed_of_checks (u := 136410197) (s := 2229332352) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near313 cover32
  · exact seed_of_checks (u := 1500512167) (s := 24522655976) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover33
  · exact seed_of_checks (u := 16505633837) (s := 269749215840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near315 cover34
  · exact seed_of_checks (u := 181561972207) (s := 2967241374344) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near319 cover35
  · exact seed_of_checks (u := 1997181694277) (s := 32639655117888) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover36
  · exact seed_of_checks (u := 21968998637047) (s := 359036206296872) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near320 cover37
  · exact seed_of_checks (u := 241658985007517) (s := 3949398269265696) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near321 cover38
  · exact seed_of_checks (u := 2658248835082687) (s := 43443380961922760) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover39

private theorem seed2 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 2 * 11 ^ b) * 13 ^ 4 < NB) : Seed 2 b := by
  have hmax : b ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 2 * 11 ^ 14) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 539) (s := 8892) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover86
  · exact seed_of_checks (u := 5929) (s := 98553) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover138
  · exact seed_of_checks (u := 65219) (s := 1084824) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover141
  · exact seed_of_checks (u := 717409) (s := 11933805) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near349 cover142
  · exact seed_of_checks (u := 7891499) (s := 131272596) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover143
  · exact seed_of_checks (u := 86806489) (s := 1443999297) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near366 cover144
  · exact seed_of_checks (u := 954871379) (s := 15883993008) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover145
  · exact seed_of_checks (u := 10503585169) (s := 174723923829) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover146
  · exact seed_of_checks (u := 115539436859) (s := 1921963162860) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover147
  · exact seed_of_checks (u := 1270933805449) (s := 21141594792201) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near367 cover148
  · exact seed_of_checks (u := 13980271859939) (s := 232557542714952) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover149
  · exact seed_of_checks (u := 153782990459329) (s := 2558132969865213) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near368 cover150
  · exact seed_of_checks (u := 1691612895052619) (s := 28139462668518084) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover151

private theorem seed3 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 3 * 11 ^ b) * 13 ^ 4 < NB) : Seed 3 b := by
  have hmax : b ≤ 12 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 3 * 11 ^ 13) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3773) (s := 62400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near431 cover168
  · exact seed_of_checks (u := 41503) (s := 691600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover172
  · exact seed_of_checks (u := 456533) (s := 7612800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near486 cover173
  · exact seed_of_checks (u := 5021863) (s := 83746000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near601 cover174
  · exact seed_of_checks (u := 55240493) (s := 921211200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover175
  · exact seed_of_checks (u := 607645423) (s := 10133328400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near658 cover176
  · exact seed_of_checks (u := 6684099653) (s := 111466617600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near664 cover177
  · exact seed_of_checks (u := 73525096183) (s := 1226132798800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover178
  · exact seed_of_checks (u := 808776058013) (s := 13487460792000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near665 cover179
  · exact seed_of_checks (u := 8896536638143) (s := 148362068717200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near666 cover180
  · exact seed_of_checks (u := 97861903019573) (s := 1631982755894400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover181
  · exact seed_of_checks (u := 1076480933215303) (s := 17951810314843600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near667 cover182

private theorem seed4 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 4 * 11 ^ b) * 13 ^ 4 < NB) : Seed 4 b := by
  have hmax : b ≤ 11 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 4 * 11 ^ 12) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 26411) (s := 436956) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near731 cover197
  · exact seed_of_checks (u := 290521) (s := 4842929) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover198
  · exact seed_of_checks (u := 3195731) (s := 53308632) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near777 cover199
  · exact seed_of_checks (u := 35153041) (s := 586431365) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near895 cover200
  · exact seed_of_checks (u := 386683451) (s := 6450781428) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover201
  · exact seed_of_checks (u := 4253517961) (s := 70958632121) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near928 cover202
  · exact seed_of_checks (u := 46788697571) (s := 780544989744) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near931 cover203
  · exact seed_of_checks (u := 514675673281) (s := 8585994923597) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover204
  · exact seed_of_checks (u := 5661432406091) (s := 94445944195980) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near932 cover205
  · exact seed_of_checks (u := 62275756467001) (s := 1038905386192193) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near933 cover206
  · exact seed_of_checks (u := 685033321137011) (s := 11427959248150536) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover207

private theorem seed5 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 5 * 11 ^ b) * 13 ^ 4 < NB) : Seed 5 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 5 * 11 ^ 11) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 184877) (s := 3058848) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover208
  · exact seed_of_checks (u := 2033647) (s := 33902232) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover209
  · exact seed_of_checks (u := 22370117) (s := 373179456) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover210
  · exact seed_of_checks (u := 246071287) (s := 4105228920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near948 cover211
  · exact seed_of_checks (u := 2706784157) (s := 45157773024) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover212
  · exact seed_of_checks (u := 29774625727) (s := 496735758168) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near951 cover213
  · exact seed_of_checks (u := 327520882997) (s := 5464093594752) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover214
  · exact seed_of_checks (u := 3602729712967) (s := 60105029797176) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover215
  · exact seed_of_checks (u := 39630026842637) (s := 661155328023840) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover216
  · exact seed_of_checks (u := 435930295269007) (s := 7272708608517144) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near952 cover217

private theorem seed6 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 6 * 11 ^ b) * 13 ^ 4 < NB) : Seed 6 b := by
  have hmax : b ≤ 10 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 6 * 11 ^ 11) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1294139) (s := 21412092) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near995 cover218
  · exact seed_of_checks (u := 14235529) (s := 237317353) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover219
  · exact seed_of_checks (u := 156590819) (s := 2612275224) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1018 cover220
  · exact seed_of_checks (u := 1722499009) (s := 28736811805) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1058 cover221
  · exact seed_of_checks (u := 18947489099) (s := 316106714196) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover222
  · exact seed_of_checks (u := 208422380089) (s := 3477175640497) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1067 cover223
  · exact seed_of_checks (u := 2292646180979) (s := 38248933829808) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1068 cover224
  · exact seed_of_checks (u := 25219107990769) (s := 420738273912229) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover225
  · exact seed_of_checks (u := 277410187898459) (s := 4628121014818860) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1069 cover226
  · exact seed_of_checks (u := 3051512066883049) (s := 50909331164791801) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1070 cover227

private theorem seed7 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 7 * 11 ^ b) * 13 ^ 4 < NB) : Seed 7 b := by
  have hmax : b ≤ 9 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 7 * 11 ^ 10) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 9058973) (s := 149884800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1098 cover228
  · exact seed_of_checks (u := 99648703) (s := 1661223200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover229
  · exact seed_of_checks (u := 1096135733) (s := 18285945600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1112 cover230
  · exact seed_of_checks (u := 12057493063) (s := 201157892000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1142 cover231
  · exact seed_of_checks (u := 132632423693) (s := 2212749302400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover232
  · exact seed_of_checks (u := 1458956660623) (s := 24340254816800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1145 cover233
  · exact seed_of_checks (u := 16048523266853) (s := 267742815475200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1146 cover234
  · exact seed_of_checks (u := 176533755935383) (s := 2945170982717600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover235
  · exact seed_of_checks (u := 1941871315289213) (s := 32396880822384000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1147 cover236

private theorem seed8 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 8 * 11 ^ b) * 13 ^ 4 < NB) : Seed 8 b := by
  have hmax : b ≤ 8 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 8 * 11 ^ 9) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 63412811) (s := 1049193756) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover237
  · exact seed_of_checks (u := 697540921) (s := 11628564129) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover238
  · exact seed_of_checks (u := 7672950131) (s := 128001638232) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover239
  · exact seed_of_checks (u := 84402451441) (s := 1408105453365) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover240
  · exact seed_of_checks (u := 928426965851) (s := 15489247419828) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover241
  · exact seed_of_checks (u := 10212696624361) (s := 170381809050921) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover242
  · exact seed_of_checks (u := 112339662867971) (s := 1874199986992944) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover243
  · exact seed_of_checks (u := 1235736291547681) (s := 20616199944355197) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover244

private theorem seed9 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 9 * 11 ^ b) * 13 ^ 4 < NB) : Seed 9 b := by
  have hmax : b ≤ 7 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 9 * 11 ^ 8) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 443889677) (s := 7344356448) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover245
  · exact seed_of_checks (u := 4882786447) (s := 81399950632) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover246
  · exact seed_of_checks (u := 53710650917) (s := 896011486656) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover247
  · exact seed_of_checks (u := 590817160087) (s := 9856738382920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover248
  · exact seed_of_checks (u := 6498988760957) (s := 108424734241824) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover249
  · exact seed_of_checks (u := 71488876370527) (s := 1192672688689768) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover250
  · exact seed_of_checks (u := 786377640075797) (s := 13119400187617152) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover251

private theorem seed10 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 10 * 11 ^ b) * 13 ^ 4 < NB) : Seed 10 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 10 * 11 ^ 7) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 3107227739) (s := 51410495292) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1151 cover252
  · exact seed_of_checks (u := 34179505129) (s := 569799656153) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover253
  · exact seed_of_checks (u := 375974556419) (s := 6272080425624) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1152 cover254
  · exact seed_of_checks (u := 4135720120609) (s := 68997168889805) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1155 cover255
  · exact seed_of_checks (u := 45492921326699) (s := 758973141995796) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover256
  · exact seed_of_checks (u := 500422134593689) (s := 8348708846161697) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1156 cover257

private theorem seed11 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 11 * 11 ^ b) * 13 ^ 4 < NB) : Seed 11 b := by
  have hmax : b ≤ 6 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 11 * 11 ^ 7) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 21750594173) (s := 359873467200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover258
  · exact seed_of_checks (u := 239256535903) (s := 3988597594800) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover259
  · exact seed_of_checks (u := 2631821894933) (s := 43904562998400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover260
  · exact seed_of_checks (u := 28950040844263) (s := 482980182438000) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1157 cover261
  · exact seed_of_checks (u := 318450449286893) (s := 5312811996273600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover262
  · exact seed_of_checks (u := 3502954942155823) (s := 58440961948465200) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1158 cover263

private theorem seed12 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 12 * 11 ^ b) * 13 ^ 4 < NB) : Seed 12 b := by
  have hmax : b ≤ 5 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 12 * 11 ^ 6) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 152254159211) (s := 2519114270556) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1161 cover264
  · exact seed_of_checks (u := 1674795751321) (s := 27920183165329) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover265
  · exact seed_of_checks (u := 18422753264531) (s := 307331941007832) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1162 cover266
  · exact seed_of_checks (u := 202650285909841) (s := 3380861277275365) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1163 cover267
  · exact seed_of_checks (u := 2229153145008251) (s := 37189683976218228) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover268

private theorem seed13 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 13 * 11 ^ b) * 13 ^ 4 < NB) : Seed 13 b := by
  have hmax : b ≤ 4 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 13 * 11 ^ 5) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 1065779114477) (s := 17633799894048) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1164 cover269
  · exact seed_of_checks (u := 11723570259247) (s := 195441282159032) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover270
  · exact seed_of_checks (u := 128959272851717) (s := 2151323587073856) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1165 cover271
  · exact seed_of_checks (u := 1418552001368887) (s := 23666028941136920) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1166 cover272

private theorem seed14 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 14 * 11 ^ b) * 13 ^ 4 < NB) : Seed 14 b := by
  have hmax : b ≤ 3 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 14 * 11 ^ 4) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 7460453801339) (s := 123436599258492) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover273
  · exact seed_of_checks (u := 82064991814729) (s := 1368088975114953) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover274
  · exact seed_of_checks (u := 902714909962019) (s := 15059265109536024) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover275

private theorem seed15 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 15 * 11 ^ b) * 13 ^ 4 < NB) : Seed 15 b := by
  have hmax : b ≤ 2 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 15 * 11 ^ 3) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 52223176609373) (s := 864056194809600) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1167 cover276
  · exact seed_of_checks (u := 574454942703103) (s := 9576622825806400) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover277

private theorem seed16 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 16 * 11 ^ b) * 13 ^ 4 < NB) : Seed 16 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 16 * 11 ^ 2) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 365562236265611) (s := 6048393363667356) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) near1168 cover278

private theorem seed17 {b : ℕ} (hb : 1 ≤ b)
    (h : 9 * (7 ^ 17 * 11 ^ b) * 13 ^ 4 < NB) : Seed 17 b := by
  have hmax : b ≤ 1 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 17 * 11 ^ 2) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono le_rfl hbig) h)
  interval_cases b
  · exact seed_of_checks (u := 2558935653859277) (s := 42338753545671648) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (good_of_okB (by decide +kernel)) cover279

private theorem seed_all {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 9 * (7 ^ a * 11 ^ b) * 13 ^ 4 < NB) : Seed a b := by
  have hmax : a ≤ 17 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 9 * (7 ^ 18 * 11 ^ 1) * 13 ^ 4))
      (lt_of_le_of_lt (size_mono hbig hb) h)
  interval_cases a
  · exact seed1 hb h
  · exact seed2 hb h
  · exact seed3 hb h
  · exact seed4 hb h
  · exact seed5 hb h
  · exact seed6 hb h
  · exact seed7 hb h
  · exact seed8 hb h
  · exact seed9 hb h
  · exact seed10 hb h
  · exact seed11 hb h
  · exact seed12 hb h
  · exact seed13 hb h
  · exact seed14 hb h
  · exact seed15 hb h
  · exact seed16 hb h
  · exact seed17 hb h

private lemma nd_zero {q a b : ℕ} (hq : q.Prime) (h13 : 13 ≤ q) :
    ¬ q ∣ 9 * (7 ^ a * 11 ^ b) := by
  rw [show 9 * (7 ^ a * 11 ^ b) = 3 ^ 2 * 7 ^ a * 11 ^ b by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
    · exact not_dvd_pow hq (by norm_num) (by omega) h2
  · exact not_dvd_pow hq (by norm_num) (by omega) h1


private lemma sigma2 (a b : ℕ) :
    ∑ d ∈ (9 * (7 ^ a * 11 ^ b)).divisors, d = 13 * sigmaPE 7 a * sigmaPE 11 b := by
  have hn : ¬ 11 ∣ 9 * 7 ^ a := by
    intro hd
    rcases (by decide : Nat.Prime 11).dvd_mul.mp hd with h | h
    · exact (by decide : ¬ 11 ∣ 9) h
    · exact not_dvd_pow (by decide) (by decide) (by decide) h
  rw [← mul_assoc, sig_mul_pow (by decide) hn, sig_mul_pow (by decide) (by decide),
    show (9 : ℕ) = 3 ^ 2 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma core {a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h13 : 13 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 9 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (9 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (9 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 77 ≤ 7 ^ a * 11 ^ b :=
    Nat.mul_le_mul (pow_ge_self (q := 7) (by decide) ha) (pow_ge_self (q := 11) (by decide) hb)
  have hcov : Cov (9 * (7 ^ a * 11 ^ b)) := by
    obtain ⟨j,rfl⟩ : ∃ j, a = j+1 := ⟨a-1,by omega⟩
    rw [show 9 * (7 ^ (j + 1) * 11 ^ b) = 9 * 11 ^ b * 7 ^ (j + 1) by ring]
    exact cov7 hb j
  have small : 9 * (7 ^ a * 11 ^ b) * 13 ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 9 * (7 ^ a * 11 ^ b) * 13 ^ 4 =
      9 * (7 ^ a * 11 ^ b * 13 * 13 * 13 * 13) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h13.trans (pow_ge_self (by omega) he1)))
      (le_trans (by omega) (pow_ge_self (by omega) he2)))
      (le_trans (by omega) (pow_ge_self (by omega) he3)))
      (le_trans (by omega) (pow_ge_self (by omega) he4)))
  exact core_gen hu0 (sigma2 a b) hcov (base_dvd ha hb) (fun q hq h => nd_zero hq h)
    (seed_all ha hb small).1 (seed_all ha hb small).2
    hq1 hq2 hq3 hq4 h13 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

end Eleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, ha, _⟩
  rcases h11 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 2 := (he3_eq rfl).symm
  subst e3
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h13, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 9 * (7 ^ a * 11 ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  exact Eleven.core ha hb hq1 hq2 hq3 hq4 h13 h12 h23 h34 he1 he2 he3 he4 hn hW hdef

