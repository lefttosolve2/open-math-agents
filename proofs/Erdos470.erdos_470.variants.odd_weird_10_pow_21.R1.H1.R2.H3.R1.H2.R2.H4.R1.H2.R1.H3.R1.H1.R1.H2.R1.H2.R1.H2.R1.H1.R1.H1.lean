import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-
Since 7/6 bounds the abundancy index of any power of 7, the five primes
31,37,41,43,47 give an upper bound proving p < 31 for the first free prime.
At 3^5·7·p lift coverage with margin 46 through p, then 7, using residues
from 1,3,9 for the latter. There are 192 pairs (a,b) with a ≥ 3 that can
meet the size bound and require checking the four remaining lifts and
the ten small exceptional excesses.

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
  | u, s, _, [] => s = 2 * (243 * u) + D ∧ 243 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (243 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (243 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (243 * (u * T)) + D ∧ 243 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
        _ = 2 * (243 * (u * q ^ e * T)) + D := hW
        _ = 2 * (243 * (u * (q ^ e * T))) + D := by ring
    · calc 243 * (u * (q ^ e * T)) = 243 * (u * q ^ e * T) := by ring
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
    2 * (243 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 243 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (243 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (243 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (243 * u) * (q - 1) ^ ys.length)
          = 2 * (243 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 243 * u * q ^ ys.length ≤ 243 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 243 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (243 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (243 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (243 * (u * T)) := by
    rw [show 2 * (243 * (u * T)) = 2 * (243 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (243 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (243 * u))) 0) && Nat.blt s (2 * (243 * u))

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
  let m := 243 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (243 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (243 * u * q ^ k) NB

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (243 * u * pe * q ^ (k - 1)) NB then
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

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (243 * u)) ∣ D)
    (hlt : s < 2 * (243 * u)) : okB u s = true := by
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
    have heq' : s * sigmaPE q e = 2 * (243 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 243 * u * q ^ e < NB := by
      calc 243 * u * q ^ e = 243 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (243 * u) - s) - 1) / (2 * (243 * u) - s)) = true then
        (s - D + (2 * (243 * u) - s) - 1) / (2 * (243 * u) - s) else lo) ≤ q := by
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
        s * sigmaPE q e < 2 * (243 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (243 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 243 * (u * q ^ j * T) := by
          have hp : 0 < 243 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 243 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 243 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 243 * u * q ^ j * q ^ k' ≤ 243 * (u * q ^ e * T) := by
        calc 243 * u * q ^ j * q ^ k' ≤ 243 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 243 * (u * q ^ e * T) := by ring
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


private lemma sig1701 : ∑ d ∈ Nat.divisors 1701, d = 2912 := by
  rw [show (1701 : ℕ) = 3 ^ 5 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl


private lemma small_sub {T : Finset ℕ} (h : ∀ d ∈ T, 1701 % d = 0 ∧ d < 1701) {N : ℕ}
    (hN : 1701 ∣ N) (hN0 : N ≠ 0) : T ⊆ N.properDivisors := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  have : d ∈ (1701 : ℕ).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  exact prop_mono hN hN0 this

private lemma small_cases {N : ℕ} (hN : 1701 ∣ N) (hN0 : N ≠ 0) (t : ℕ) (ht : t < 46)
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

private lemma sub1701 {R : Finset ℕ} (h : ∀ d ∈ R, d ∣ 1701) : R ⊆ Nat.divisors 1701 :=
  fun d hd => Nat.mem_divisors.mpr ⟨h d hd, by decide⟩

private def baseL17 : List ℕ := [9639, 4131, 3213, 1701, 1377, 1071, 567, 459, 357, 243, 189, 153, 119, 81, 63, 51, 27, 21, 17, 9, 7, 3, 1]

private def baseChk17 : Bool :=
  nodupBool baseL17 && baseL17.all (fun d => Nat.beq (28917 % d) 0 && Nat.blt d 28917) &&
    (subsetSumIvs baseL17).any (fun iv => Nat.ble iv.1 46 && Nat.ble 23453 iv.2)

private theorem baseChk_ok17 : baseChk17 = true := by decide +kernel

private lemma base_facts17 :
    ∀ t, 46 ≤ t → t ≤ 23453 → ∃ T ⊆ (28917 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok17
  simp only [baseChk17, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL17 (nodup_of_nodupBool h1)
  have hsub : baseL17.toFinset ⊆ (28917 : ℕ).properDivisors := by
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

private lemma base_sum17 : ∑ d ∈ (28917 : ℕ).properDivisors, d = 23499 := by
  have h := propsum (N := 1701 * 17 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1701,
    show sigmaPE 17 1 = 18 by rfl, show 1701 * 17 ^ 1 = 28917 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2912 * 18 = 23499 + 28917))

private lemma cov_base17 : Cov 28917 := by
  intro t h1 h2
  rw [base_sum17] at h2
  exact base_facts17 t h1 (by omega)

private lemma res17 : ∀ c, c < 17 →
    ∃ R ⊆ Nat.divisors 1701, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 17 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1701 (by decide), by decide⟩
  · exact ⟨{1}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{3}, sub1701 (by decide), by decide⟩
  · exact ⟨{21}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub1701 (by decide), by decide⟩
  · exact ⟨{27, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{7}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub1701 (by decide), by decide⟩
  · exact ⟨{9}, sub1701 (by decide), by decide⟩
  · exact ⟨{27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{63}, sub1701 (by decide), by decide⟩
  · exact ⟨{81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub1701 (by decide), by decide⟩

private lemma cov17 : ∀ k, Cov (1701 * 17 ^ (k + 1))
  | 0 => by
    rw [show 1701 * 17 ^ (0 + 1) = 28917 by decide]
    exact cov_base17
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov17 k) res17 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts17 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨17^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 28917) (N := 1701 * 17 ^ (k+1)) ⟨17 ^ k, by ring⟩ (by positivity)
      rw [base_sum17] at h
      rw [sig1701]
      omega

private def baseL19 : List ℕ := [10773, 4617, 3591, 1701, 1539, 1197, 567, 513, 399, 243, 189, 171, 133, 81, 63, 57, 27, 21, 19, 9, 7, 3, 1]

private def baseChk19 : Bool :=
  nodupBool baseL19 && baseL19.all (fun d => Nat.beq (32319 % d) 0 && Nat.blt d 32319) &&
    (subsetSumIvs baseL19).any (fun iv => Nat.ble iv.1 46 && Nat.ble 25875 iv.2)

private theorem baseChk_ok19 : baseChk19 = true := by decide +kernel

private lemma base_facts19 :
    ∀ t, 46 ≤ t → t ≤ 25875 → ∃ T ⊆ (32319 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok19
  simp only [baseChk19, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL19 (nodup_of_nodupBool h1)
  have hsub : baseL19.toFinset ⊆ (32319 : ℕ).properDivisors := by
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

private lemma base_sum19 : ∑ d ∈ (32319 : ℕ).properDivisors, d = 25921 := by
  have h := propsum (N := 1701 * 19 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1701,
    show sigmaPE 19 1 = 20 by rfl, show 1701 * 19 ^ 1 = 32319 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2912 * 20 = 25921 + 32319))

private lemma cov_base19 : Cov 32319 := by
  intro t h1 h2
  rw [base_sum19] at h2
  exact base_facts19 t h1 (by omega)

private lemma res19 : ∀ c, c < 19 →
    ∃ R ⊆ Nat.divisors 1701, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 19 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1701 (by decide), by decide⟩
  · exact ⟨{1}, sub1701 (by decide), by decide⟩
  · exact ⟨{21}, sub1701 (by decide), by decide⟩
  · exact ⟨{3}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub1701 (by decide), by decide⟩
  · exact ⟨{81}, sub1701 (by decide), by decide⟩
  · exact ⟨{63}, sub1701 (by decide), by decide⟩
  · exact ⟨{7}, sub1701 (by decide), by decide⟩
  · exact ⟨{27}, sub1701 (by decide), by decide⟩
  · exact ⟨{9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{9, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{9, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{189}, sub1701 (by decide), by decide⟩

private lemma cov19 : ∀ k, Cov (1701 * 19 ^ (k + 1))
  | 0 => by
    rw [show 1701 * 19 ^ (0 + 1) = 32319 by decide]
    exact cov_base19
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov19 k) res19 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts19 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨19^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 32319) (N := 1701 * 19 ^ (k+1)) ⟨19 ^ k, by ring⟩ (by positivity)
      rw [base_sum19] at h
      rw [sig1701]
      omega

private def baseL23 : List ℕ := [13041, 5589, 4347, 1863, 1701, 1449, 621, 567, 483, 243, 207, 189, 161, 81, 69, 63, 27, 23, 21, 9, 7, 3, 1]

private def baseChk23 : Bool :=
  nodupBool baseL23 && baseL23.all (fun d => Nat.beq (39123 % d) 0 && Nat.blt d 39123) &&
    (subsetSumIvs baseL23).any (fun iv => Nat.ble iv.1 46 && Nat.ble 30719 iv.2)

private theorem baseChk_ok23 : baseChk23 = true := by decide +kernel

private lemma base_facts23 :
    ∀ t, 46 ≤ t → t ≤ 30719 → ∃ T ⊆ (39123 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok23
  simp only [baseChk23, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL23 (nodup_of_nodupBool h1)
  have hsub : baseL23.toFinset ⊆ (39123 : ℕ).properDivisors := by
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

private lemma base_sum23 : ∑ d ∈ (39123 : ℕ).properDivisors, d = 30765 := by
  have h := propsum (N := 1701 * 23 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1701,
    show sigmaPE 23 1 = 24 by rfl, show 1701 * 23 ^ 1 = 39123 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2912 * 24 = 30765 + 39123))

private lemma cov_base23 : Cov 39123 := by
  intro t h1 h2
  rw [base_sum23] at h2
  exact base_facts23 t h1 (by omega)

private lemma res23 : ∀ c, c < 23 →
    ∃ R ⊆ Nat.divisors 1701, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 23 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1701 (by decide), by decide⟩
  · exact ⟨{1}, sub1701 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{3}, sub1701 (by decide), by decide⟩
  · exact ⟨{27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 189}, sub1701 (by decide), by decide⟩
  · exact ⟨{7}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub1701 (by decide), by decide⟩
  · exact ⟨{9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 9, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{63}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{21}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub1701 (by decide), by decide⟩

private lemma cov23 : ∀ k, Cov (1701 * 23 ^ (k + 1))
  | 0 => by
    rw [show 1701 * 23 ^ (0 + 1) = 39123 by decide]
    exact cov_base23
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov23 k) res23 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts23 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨23^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 39123) (N := 1701 * 23 ^ (k+1)) ⟨23 ^ k, by ring⟩ (by positivity)
      rw [base_sum23] at h
      rw [sig1701]
      omega

private def baseL29 : List ℕ := [16443, 7047, 5481, 2349, 1827, 1701, 783, 609, 567, 261, 243, 203, 189, 87, 81, 63, 29, 27, 21, 9, 7, 3, 1]

private def baseChk29 : Bool :=
  nodupBool baseL29 && baseL29.all (fun d => Nat.beq (49329 % d) 0 && Nat.blt d 49329) &&
    (subsetSumIvs baseL29).any (fun iv => Nat.ble iv.1 46 && Nat.ble 37985 iv.2)

private theorem baseChk_ok29 : baseChk29 = true := by decide +kernel

private lemma base_facts29 :
    ∀ t, 46 ≤ t → t ≤ 37985 → ∃ T ⊆ (49329 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have h := baseChk_ok29
  simp only [baseChk29, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hV := validIvs_subsetSumIvs baseL29 (nodup_of_nodupBool h1)
  have hsub : baseL29.toFinset ⊆ (49329 : ℕ).properDivisors := by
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

private lemma base_sum29 : ∑ d ∈ (49329 : ℕ).properDivisors, d = 38031 := by
  have h := propsum (N := 1701 * 29 ^ 1) (by decide)
  rw [sig_mul_pow (by decide) (by decide), sig1701,
    show sigmaPE 29 1 = 30 by rfl, show 1701 * 29 ^ 1 = 49329 by decide] at h
  exact Nat.add_right_cancel (h.trans (by decide : 2912 * 30 = 38031 + 49329))

private lemma cov_base29 : Cov 49329 := by
  intro t h1 h2
  rw [base_sum29] at h2
  exact base_facts29 t h1 (by omega)

private lemma res29 : ∀ c, c < 29 →
    ∃ R ⊆ Nat.divisors 1701, ∑ d ∈ R, d ≤ 200 ∧ (∑ d ∈ R, d) % 29 = c := by
  intro c hc
  interval_cases c
  · exact ⟨∅, sub1701 (by decide), by decide⟩
  · exact ⟨{1}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{3}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3}, sub1701 (by decide), by decide⟩
  · exact ⟨{63}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{7}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 7}, sub1701 (by decide), by decide⟩
  · exact ⟨{9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3, 7}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{9, 63}, sub1701 (by decide), by decide⟩
  · exact ⟨{21, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{7, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 7, 9}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 189}, sub1701 (by decide), by decide⟩
  · exact ⟨{21, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 21, 27}, sub1701 (by decide), by decide⟩
  · exact ⟨{21}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 21}, sub1701 (by decide), by decide⟩
  · exact ⟨{81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 3, 21}, sub1701 (by decide), by decide⟩
  · exact ⟨{3, 81}, sub1701 (by decide), by decide⟩
  · exact ⟨{27}, sub1701 (by decide), by decide⟩
  · exact ⟨{1, 27}, sub1701 (by decide), by decide⟩

private lemma cov29 : ∀ k, Cov (1701 * 29 ^ (k + 1))
  | 0 => by
    rw [show 1701 * 29 ^ (0 + 1) = 49329 by decide]
    exact cov_base29
  | k + 1 => by
    refine cov_lift (k := k+1) (by decide) (by decide) (by decide) 200 (cov29 k) res29 ?_ ?_
    · intro t h1 h2
      obtain ⟨T,hT,hs⟩ := base_facts29 t h1 (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨29^(k+1), by ring⟩ (by positivity)), hs⟩
    · have h := propsum_mono (d := 49329) (N := 1701 * 29 ^ (k+1)) ⟨29 ^ k, by ring⟩ (by positivity)
      rw [base_sum29] at h
      rw [sig1701]
      omega

/- ### Lift checker: every coverage lift step has room -/

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private def okL (x : ℕ) : Bool := Nat.blt (729 * x * x) NB

private lemma okL_mono {x y : ℕ} (h : x ≤ y) (hy : okL y = true) : okL x = true := by
  simp only [okL, Nat.blt_eq] at hy ⊢
  have : 729 * x * x ≤ 729 * y * y := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
  omega

private lemma okL_false {x y : ℕ} (h : x ≤ y) (hx : okL x = false) : okL y = false := by
  cases hy : okL y
  · rfl
  · rw [okL_mono h hy] at hx
    cases hx

private def CSol : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, _, [] => False
  | u, s, lo, [(q, e)] => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      2 * (243 * (u * q ^ e)) < s * sigmaPE q e ∧ 243 * (u * q ^ e) < NB
  | u, s, lo, (q, e) :: y :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      s * sigmaPE q e < 2 * (243 * (u * q ^ e)) ∧
      CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) (y :: ys)

private def NoFail : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | u, s, (q, e) :: ys => 243 * u + 50 * q + 46 ≤ s ∧ NoFail (u * q ^ e) (s * sigmaPE q e) ys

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
    ∃ W T, 2 * (243 * (u * T)) < s * W ∧ 243 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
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
    · calc 2 * (243 * (u * (q ^ e * T))) = 2 * (243 * (u * q ^ e * T)) := by ring
        _ < s * sigmaPE q e * W := hab
        _ = s * (sigmaPE q e * W) := by ring
    · calc 243 * (u * (q ^ e * T)) = 243 * (u * q ^ e * T) := by ring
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

private lemma invBound {u s q e : ℕ} (h : 405 * u ≤ s) : 405 * (u * q ^ e) ≤ s * sigmaPE q e := by
  calc 405 * (u * q ^ e) = (405 * u) * q ^ e := by ring
    _ ≤ s * sigmaPE q e := Nat.mul_le_mul h (sigmaPE_ge_pow q e)

private lemma deep : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), 405 * u ≤ s → okL u = false →
    CSol u s lo ys → NoFail u s ys
  | [], _, _, _, _, _, _ => trivial
  | (q, e) :: ys, u, s, lo, hinv, hok, hc => by
    obtain ⟨-, hq, he⟩ := csol_head hc
    obtain ⟨W, T, -, hsz, hpow, -, -⟩ := csol_total _ _ _ _ (csol_with hc le_rfl)
    have hqT : q ≤ T := le_trans (Nat.le_self_pow (by simp) q) hpow
    have hNB : NB ≤ 729 * u * u := by
      by_contra hlt
      have : okL u = true := Nat.blt_eq.mpr (by omega)
      rw [this] at hok
      cases hok
    refine ⟨?_, ?_⟩
    · by_contra hf
      have huq : 3 * u ≤ q := by omega
      have h1 : 729 * u * u ≤ 243 * (u * T) := by
        calc 729 * u * u = 243 * u * (3 * u) := by ring
          _ ≤ 243 * u * T := Nat.mul_le_mul_left _ (huq.trans hqT)
          _ = 243 * (u * T) := by ring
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
    have e1 : 2 * (243 * u) * (t - 1) ^ ys.length * T < s * t ^ ys.length * T := by
      calc 2 * (243 * u) * (t - 1) ^ ys.length * T
          = 2 * (243 * (u * T)) * (t - 1) ^ ys.length := by ring
        _ < s * W * (t - 1) ^ ys.length := Nat.mul_lt_mul_of_pos_right hab hpos
        _ = s * (W * (t - 1) ^ ys.length) := by ring
        _ ≤ s * (T * t ^ ys.length) := Nat.mul_le_mul_left _ hr
        _ = s * t ^ ys.length * T := by ring
    exact Nat.lt_of_mul_lt_mul_right e1
  · calc 243 * u * t ^ ys.length ≤ 243 * u * T := Nat.mul_le_mul_left _ htT
      _ = 243 * (u * T) := by ring
      _ < NB := hsz

private def thr (u s lo : ℕ) : ℕ := max lo ((s - 243 * u - 46) / 50 + 1)

private def nodeOK (k u s lo : ℕ) : Bool := !condB k u s (thr u s lo)

private lemma nodeOK_sound {k u s lo q e : ℕ} {ys : List (ℕ × ℕ)} (h : nodeOK k u s lo = true)
    (hlo2 : 2 ≤ lo) (hlen : ((q, e) :: ys).length = k) (hc : CSol u s lo ((q, e) :: ys)) :
    243 * u + 50 * q + 46 ≤ s := by
  by_contra hf
  have hlq := (csol_head hc).1
  have hthr : thr u s lo ≤ q := by
    unfold thr
    refine max_le hlq ?_
    have : (s - 243 * u - 46) / 50 < q := by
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
      (if Nat.blt (s * se) (2 * (243 * (u * pe))) then next (u * pe) (s * se) (q + 2) else true) &&
        leLoop u s next q f (pe * q) (se + pe * q)
    else true

private lemma leLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hq : q.Prime) (hinv : 405 * u ≤ s)
    (hnext : ∀ u' s', 405 * u' ≤ s' → next u' s' (q + 2) = true → LG k' u' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → leLoop u s next q f pe se = true →
      ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (243 * (u * q ^ e)) →
        CSol (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → NoFail (u * q ^ e) (s * sigmaPE q e) ys
  | 0, _, _, _, _, _, h => by simp [leLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro e ys hj hlen hdef hc
    simp only [leLoop] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hinv' : 405 * (u * q ^ e) ≤ s * sigmaPE q e := invBound hinv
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
  405 * u ≤ s → ∀ ys : List (ℕ × ℕ), ys.length = k → (∀ x ∈ ys.head?, hi = 0 ∨ x.1 < hi) →
    CSol u s lo ys → NoFail u s ys

private def lqLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if ((Nat.beq hi 0 || Nat.blt q hi) && condB k u s q && okL (u * q)) = true then
      (if wheelB q then leLoop u s next q 80 q (1 + q) else true) && lqLoop k u s hi next f (q + 2)
    else true

private lemma lqLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hinv : 405 * u ≤ s)
    (hnext : ∀ q u' s', q % 2 = 1 → 17 ≤ q → 405 * u' ≤ s' → next u' s' (q + 2) = true →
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

private lemma sig_step {u s q e : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 243 * u)
    (hs : ∑ d ∈ (243 * u).divisors, d = s) :
    ∑ d ∈ (243 * (u * q ^ e)).divisors, d = s * sigmaPE q e := by
  rw [show 243 * (u * q ^ e) = 243 * u * q ^ e by ring, sig_mul_pow hq hnd, hs]

private lemma nd_step {q u p k : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (h : ¬ q ∣ 243 * u) : ¬ q ∣ 243 * (u * p ^ k) := by
  rw [show 243 * (u * p ^ k) = 243 * u * p ^ k by ring]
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
    (hlo19 : 19 ≤ lo) (hu0 : 91 ≤ u0) (hS0 : ∑ d ∈ (243 * u0).divisors, d = S0)
    (hcov0 : Cov (243 * u0)) (h1701 : 1701 ∣ 243 * u0)
    (nd0 : ∀ q, q.Prime → lo ≤ q → ¬ q ∣ 243 * u0)
    (hroot : Good 4 u0 S0 lo NB) (hlift : LG 4 u0 S0 lo)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : lo ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have g1 := pow_ge_self hq1.one_lt.le he1
  have g2 := pow_ge_self hq2.one_lt.le he2
  have g3 := pow_ge_self hq3.one_lt.le he3
  have g4 := pow_ge_self hq4.one_lt.le he4
  have nd2 : ¬ q2 ∣ 243 * (u0 * q1 ^ e1) := nd_step hq2 hq1 (by omega) (nd0 q2 hq2 (by omega))
  have nd3 : ¬ q3 ∣ 243 * (u0 * q1 ^ e1 * q2 ^ e2) :=
    nd_step hq3 hq2 (by omega) (nd_step hq3 hq1 (by omega) (nd0 q3 hq3 (by omega)))
  have nd4 : ¬ q4 ∣ 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) :=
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
  have hdvd1 : 243 * u0 ∣ 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
    ⟨q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4, by ring⟩
  have m0 : 243 * u0 ∈ (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      243 * u0 * (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) by ring]
    exact mem_prop_mul (by omega) (le_trans hp1 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m1 : 243 * (u0 * q1 ^ e1) ∈
      (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      243 * (u0 * q1 ^ e1) * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) by ring]
    exact mem_prop_mul (by omega) (le_trans hp2 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m2 : 243 * (u0 * q1 ^ e1 * q2 ^ e2) ∈
      (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      243 * (u0 * q1 ^ e1 * q2 ^ e2) * (q3 ^ e3 * q4 ^ e4) by ring]
    exact mem_prop_mul (by omega) (le_trans hp3 (Nat.le_mul_of_pos_right _ (by positivity)))
  have m3 : 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) ∈
      (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors := by
    rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
      243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 by ring]
    exact mem_prop_mul (by omega) hp4
  have hd0 := def_sig (by omega) (hdef _ m0)
  have hd1 := def_sig (by omega) (hdef _ m1)
  have hd2 := def_sig (by omega) (hdef _ m2)
  have hd3 := def_sig (by omega) (hdef _ m3)
  rw [hS0] at hd0
  rw [hS1] at hd1
  rw [hS2] at hd2
  rw [hS3] at hd3
  have hP0 := propsum (N := 243 * u0) (by omega)
  have hP1 := propsum (N := 243 * (u0 * q1 ^ e1)) (by omega)
  have hP2 := propsum (N := 243 * (u0 * q1 ^ e1 * q2 ^ e2)) (by omega)
  have hP3 := propsum (N := 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) (by omega)
  have hP4 := propsum (N := 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by omega)
  rw [hS0] at hP0
  rw [hS1] at hP1
  rw [hS2] at hP2
  rw [hS3] at hP3
  rw [hS4] at hP4
  have hAb0 := hW.1
  unfold Nat.Abundant at hAb0
  have hAb : 2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) <
      S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 := by omega
  have finish : ∀ T ⊆ (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      ∑ d ∈ T, d = S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
        2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) → False := by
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
      2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) ∈ Ds
  · refine hroot (by omega) hd0 _ hDs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] rfl ?_
      ⟨hlo, hq1, he1, fun _ => hd1, by omega, hq2, he2, fun _ => hd2, by omega, hq3, he3,
        fun _ => hd3, by omega, hq4, he4, fun h => absurd rfl h, by omega, hn⟩
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hq1N
  by_cases hsm : S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
      2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) < 46
  · obtain ⟨T, hT, hs⟩ := small_cases (dvd_trans h1701 hdvd1) (by omega) _ hsm (by omega) hDs
    exact finish T hT hs
  have hcs : CSol u0 S0 lo [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] :=
    ⟨hlo, hq1, he1, hd1, by omega, hq2, he2, hd2, by omega, hq3, he3, hd3, by omega, hq4, he4,
      hAb, hn⟩
  obtain ⟨N1, N2, N3, N4, -⟩ := hlift _ rfl hcs
  have h3 : ∀ u, 3 ∣ 243 * u := fun u => ⟨81 * u, by ring⟩
  have L1 : 50 * q1 + 46 ≤ ∑ d ∈ (243 * u0).properDivisors, d := by omega
  have cov1 := cov_qlift hq1 (by omega) (nd0 q1 hq1 hlo) (h3 u0) (by omega) hcov0 L1 e1
  rw [show 243 * u0 * q1 ^ e1 = 243 * (u0 * q1 ^ e1) by ring] at cov1
  have L2 : 50 * q2 + 46 ≤ ∑ d ∈ (243 * (u0 * q1 ^ e1)).properDivisors, d := by omega
  have cov2 := cov_qlift hq2 (by omega) nd2 (h3 _) (by omega) cov1 L2 e2
  rw [show 243 * (u0 * q1 ^ e1) * q2 ^ e2 = 243 * (u0 * q1 ^ e1 * q2 ^ e2) by ring] at cov2
  have L3 : 50 * q3 + 46 ≤ ∑ d ∈ (243 * (u0 * q1 ^ e1 * q2 ^ e2)).properDivisors, d := by omega
  have cov3 := cov_qlift hq3 (by omega) nd3 (h3 _) (by omega) cov2 L3 e3
  rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2) * q3 ^ e3 = 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) by
    ring] at cov3
  have L4 : 50 * q4 + 46 ≤ ∑ d ∈ (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)).properDivisors, d := by
    omega
  have cov4 := cov_qlift hq4 (by omega) nd4 (h3 _) (by omega) cov3 L4 e4
  rw [show 243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3) * q4 ^ e4 =
    243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) by ring] at cov4
  obtain ⟨T, hT, hs⟩ := cov4 (S0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4 -
    2 * (243 * (u0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) (by omega) (by omega)
  exact finish T hT hs




/- Near-perfect certificates, split at disjoint ranges of the next prime. -/
set_option maxHeartbeats 3000000 in
private theorem near0 : Good 2 80986759 39335296000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 80986759 39335296000 45 1665 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 80986759 39335296000 1665 2139 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 80986759 39335296000 2139 2601 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 80986759 39335296000 2601 3073 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 80986759 39335296000 3073 NB (by decide +kernel) rfl (by decide))))))

set_option maxHeartbeats 3000000 in
private theorem near1 : Good 2 3482430637 1692311712000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 3485 5205 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 5205 6925 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 6925 8645 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 8645 10365 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 10365 11737 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 11737 12689 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 12689 13605 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 13605 14565 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 14565 15495 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 15495 16423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 16423 17375 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 17375 18315 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 18315 19275 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 19275 20223 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 20223 21165 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 3482430637 1692311712000 21165 22113 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 3482430637 1692311712000 22113 NB (by decide +kernel) rfl (by decide))))))))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem near2 : Good 2 149744517391 72770297600000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 149744517391 72770297600000 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 149744517391 72770297600000 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 149744517391 72770297600000 3485 5205 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 149744517391 72770297600000 5205 NB (by decide +kernel) rfl (by decide)))))

private theorem near3 : Good 2 88520411 42911232000 49 NB :=
  (chkN_sound [] sk_nil 2 88520411 42911232000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near4 : Good 2 4160459317 2017721888000 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 4160459317 2017721888000 49 831 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4160459317 2017721888000 831 NB (by decide +kernel) rfl (by decide)))

private theorem near5 : Good 2 9190454631253 4457190561824000 49 NB :=
  (chkN_sound [] sk_nil 2 9190454631253 4457190561824000 49 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 111121367 53639040000 61 NB :=
  (chkN_sound [] sk_nil 2 111121367 53639040000 61 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 6556160653 3165597344000 61 NB :=
  (chkN_sound [] sk_nil 2 6556160653 3165597344000 61 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 386813478527 186771137280000 61 NB :=
  (chkN_sound [] sk_nil 2 386813478527 186771137280000 61 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 22821995233093 11019497993504000 61 NB :=
  (chkN_sound [] sk_nil 2 22821995233093 11019497993504000 61 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 26077436935333 12584259644320000 63 NB :=
  (chkN_sound [] sk_nil 2 26077436935333 12584259644320000 63 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 37952883255973 18287730950944000 69 NB :=
  (chkN_sound [] sk_nil 2 37952883255973 18287730950944000 69 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 9494284933 4570940192000 73 NB :=
  (chkN_sound [] sk_nil 2 9494284933 4570940192000 73 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 47860690347253 23042173874720000 73 NB :=
  (chkN_sound [] sk_nil 2 47860690347253 23042173874720000 73 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 137489149 66154816000 75 NB :=
  (chkN_sound [] sk_nil 2 137489149 66154816000 75 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 10036707877 4830195552000 75 NB :=
  (chkN_sound [] sk_nil 2 10036707877 4830195552000 75 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 732679675021 352605169280000 75 NB :=
  (chkN_sound [] sk_nil 2 732679675021 352605169280000 75 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 2 53485616276533 25740178251424000 75 NB :=
  (chkN_sound [] sk_nil 2 53485616276533 25740178251424000 75 NB (by decide +kernel) rfl (by decide))

private theorem near18 : Good 2 148789627 71518720000 81 NB :=
  (chkN_sound [] sk_nil 2 148789627 71518720000 81 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 928596062107 446419850240000 81 NB :=
  (chkN_sound [] sk_nil 2 928596062107 446419850240000 81 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 2 73359088906453 35267169062944000 81 NB :=
  (chkN_sound [] sk_nil 2 73359088906453 35267169062944000 81 NB (by decide +kernel) rfl (by decide))

private theorem near21 : Good 2 211979792436853 101605144504864000 105 NB :=
  (chkN_sound [] sk_nil 2 211979792436853 101605144504864000 105 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 205292017 98338240000 111 NB :=
  (chkN_sound [] sk_nil 2 205292017 98338240000 111 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 2439074453977 1168454967680000 111 NB :=
  (chkN_sound [] sk_nil 2 2439074453977 1168454967680000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near24 : Good 3 1883413 893984000 21 NB :=
  (good_split (chkN_sound [(2, 80986759, 39335296000, 45), (2, 3482430637, 1692311712000, 45), (2, 149744517391, 72770297600000, 45), (2, 88520411, 42911232000, 49), (2, 4160459317, 2017721888000, 49), (2, 9190454631253, 4457190561824000, 49), (2, 111121367, 53639040000, 61), (2, 6556160653, 3165597344000, 61), (2, 386813478527, 186771137280000, 61), (2, 22821995233093, 11019497993504000, 61)] (sk_cons near0 (sk_cons near1 (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 sk_nil)))))))))) 3 1883413 893984000 21 61 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 26077436935333, 12584259644320000, 63), (2, 37952883255973, 18287730950944000, 69), (2, 9494284933, 4570940192000, 73), (2, 47860690347253, 23042173874720000, 73), (2, 137489149, 66154816000, 75), (2, 10036707877, 4830195552000, 75), (2, 732679675021, 352605169280000, 75), (2, 53485616276533, 25740178251424000, 75), (2, 148789627, 71518720000, 81), (2, 928596062107, 446419850240000, 81), (2, 73359088906453, 35267169062944000, 81)] (sk_cons near10 (sk_cons near11 (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 (sk_cons near17 (sk_cons near18 (sk_cons near19 (sk_cons near20 sk_nil))))))))))) 3 1883413 893984000 61 81 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 211979792436853, 101605144504864000, 105), (2, 205292017, 98338240000, 111), (2, 2439074453977, 1168454967680000, 111)] (sk_cons near21 (sk_cons near22 (sk_cons near23 sk_nil))) 3 1883413 893984000 81 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1883413 893984000 111 NB (by decide +kernel) rfl (by decide)))))

private theorem near25 : Good 2 8122480356907 3930002117932800 63 NB :=
  (chkN_sound [] sk_nil 2 8122480356907 3930002117932800 63 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 180391413727 87076410657600 73 NB :=
  (chkN_sound [] sk_nil 2 180391413727 87076410657600 73 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 2612293831 1260249244800 75 NB :=
  (chkN_sound [] sk_nil 2 2612293831 1260249244800 75 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 13920913825399 6717128474784000 75 NB :=
  (chkN_sound [] sk_nil 2 13920913825399 6717128474784000 75 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 2827002913 1362431616000 81 NB :=
  (chkN_sound [] sk_nil 2 2827002913 1362431616000 81 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 17643325180033 8504298147072000 81 NB :=
  (chkN_sound [] sk_nil 2 17643325180033 8504298147072000 81 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 283451773087 136430495947200 91 NB :=
  (chkN_sound [] sk_nil 2 283451773087 136430495947200 91 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 3685839241 1771161100800 105 NB :=
  (chkN_sound [] sk_nil 2 3685839241 1771161100800 105 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 39103068507769 18792019279488000 105 NB :=
  (chkN_sound [] sk_nil 2 39103068507769 18792019279488000 105 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 3900548323 1873343472000 111 NB :=
  (chkN_sound [] sk_nil 2 3900548323 1873343472000 111 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 46342414625563 22259067134304000 111 NB :=
  (chkN_sound [] sk_nil 2 46342414625563 22259067134304000 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near36 : Good 3 35784847 17030395200 21 NB :=
  (good_split (chkN_sound [(2, 8122480356907, 3930002117932800, 63), (2, 180391413727, 87076410657600, 73), (2, 2612293831, 1260249244800, 75), (2, 13920913825399, 6717128474784000, 75), (2, 2827002913, 1362431616000, 81), (2, 17643325180033, 8504298147072000, 81), (2, 283451773087, 136430495947200, 91), (2, 3685839241, 1771161100800, 105), (2, 39103068507769, 18792019279488000, 105), (2, 3900548323, 1873343472000, 111), (2, 46342414625563, 22259067134304000, 111)] (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 sk_nil))))))))))) 3 35784847 17030395200 21 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 35784847 17030395200 111 NB (by decide +kernel) rfl (by decide)))

private theorem near37 : Good 2 139639665748247 67611151695360000 61 NB :=
  (chkN_sound [] sk_nil 2 139639665748247 67611151695360000 61 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 41474637673 20064576896000 63 NB :=
  (chkN_sound [] sk_nil 2 41474637673 20064576896000 63 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 2529952898053 1224262812864000 63 NB :=
  (chkN_sound [] sk_nil 2 2529952898053 1224262812864000 63 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 154327126781233 74680355206912000 63 NB :=
  (chkN_sound [] sk_nil 2 154327126781233 74680355206912000 63 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 3427436860813 1654680349504000 73 NB :=
  (chkN_sound [] sk_nil 2 3427436860813 1654680349504000 73 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 49633582789 23948043392000 75 NB :=
  (chkN_sound [] sk_nil 2 49633582789 23948043392000 75 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 3623251543597 1748530789824000 75 NB :=
  (chkN_sound [] sk_nil 2 3623251543597 1748530789824000 75 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 53713055347 25889776640000 81 NB :=
  (chkN_sound [] sk_nil 2 53713055347 25889776640000 81 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 335223178420627 161603985786880000 81 NB :=
  (chkN_sound [] sk_nil 2 335223178420627 161603985786880000 81 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 5385583688653 2592537508288000 91 NB :=
  (chkN_sound [] sk_nil 2 5385583688653 2592537508288000 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near47 : Good 3 679912093 323622208000 21 NB :=
  (good_split (chkN_sound [(2, 139639665748247, 67611151695360000, 61), (2, 41474637673, 20064576896000, 63), (2, 2529952898053, 1224262812864000, 63), (2, 154327126781233, 74680355206912000, 63), (2, 3427436860813, 1654680349504000, 73), (2, 49633582789, 23948043392000, 75), (2, 3623251543597, 1748530789824000, 75), (2, 53713055347, 25889776640000, 81), (2, 335223178420627, 161603985786880000, 81), (2, 5385583688653, 2592537508288000, 91)] (sk_cons near37 (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 sk_nil)))))))))) 3 679912093 323622208000 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 679912093 323622208000 91 NB (by decide +kernel) rfl (by decide)))

private theorem near48 : Good 2 48069105063007 23261162541489600 63 NB :=
  (chkN_sound [] sk_nil 2 48069105063007 23261162541489600 63 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 65121300355447 31439155187585600 73 NB :=
  (chkN_sound [] sk_nil 2 65121300355447 31439155187585600 73 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 943038072991 455016132188800 75 NB :=
  (chkN_sound [] sk_nil 2 943038072991 455016132188800 75 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 68841779328343 33222326516433600 75 NB :=
  (chkN_sound [] sk_nil 2 68841779328343 33222326516433600 75 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 1020548051593 491909332096000 81 NB :=
  (chkN_sound [] sk_nil 2 1020548051593 491909332096000 81 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 102326090084407 49258570742763200 91 NB :=
  (chkN_sound [] sk_nil 2 102326090084407 49258570742763200 91 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 121548564777703 58457275252958400 99 NB :=
  (chkN_sound [] sk_nil 2 121548564777703 58457275252958400 99 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 131779881953167 63351773107313600 103 NB :=
  (chkN_sound [] sk_nil 2 131779881953167 63351773107313600 103 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 1330587966001 639482131724800 105 NB :=
  (chkN_sound [] sk_nil 2 1330587966001 639482131724800 105 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 137050560498103 65872808434305600 105 NB :=
  (chkN_sound [] sk_nil 2 137050560498103 65872808434305600 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near58 : Good 3 12918329767 6148866651200 21 NB :=
  (good_split (chkN_sound [(2, 48069105063007, 23261162541489600, 63), (2, 65121300355447, 31439155187585600, 73), (2, 943038072991, 455016132188800, 75), (2, 68841779328343, 33222326516433600, 75), (2, 1020548051593, 491909332096000, 81), (2, 102326090084407, 49258570742763200, 91), (2, 121548564777703, 58457275252958400, 99), (2, 131779881953167, 63351773107313600, 103), (2, 1330587966001, 639482131724800, 105), (2, 137050560498103, 65872808434305600, 105)] (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil)))))))))) 3 12918329767 6148866651200 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12918329767 6148866651200 105 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near59 : Good 2 70677551 34328985600 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 70677551 34328985600 33 1717 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 70677551 34328985600 1717 2381 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 70677551 34328985600 2381 3069 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 70677551 34328985600 3069 NB (by decide +kernel) rfl (by decide)))))

private theorem near60 : Good 2 4272939021281 2066412905356800 39 NB :=
  (chkN_sound [] sk_nil 2 4272939021281 2066412905356800 39 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 6442511844881 3107207673024000 43 NB :=
  (chkN_sound [] sk_nil 2 6442511844881 3107207673024000 43 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 98036603 47202355200 45 NB :=
  (chkN_sound [] sk_nil 2 98036603 47202355200 45 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 181269678947 87324357120000 45 NB :=
  (chkN_sound [] sk_nil 2 181269678947 87324357120000 45 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 7794596194721 3754948428940800 45 NB :=
  (chkN_sound [] sk_nil 2 7794596194721 3754948428940800 45 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 5036345489 2421266265600 49 NB :=
  (chkN_sound [] sk_nil 2 5036345489 2421266265600 49 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 11125287185201 5348628674188800 49 NB :=
  (chkN_sound [] sk_nil 2 11125287185201 5348628674188800 49 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 17989673332001 8627540278156800 55 NB :=
  (chkN_sound [] sk_nil 2 17989673332001 8627540278156800 55 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 7936405001 3798716812800 61 NB :=
  (chkN_sound [] sk_nil 2 7936405001 3798716812800 61 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 27626625808481 13223397592204800 61 NB :=
  (chkN_sound [] sk_nil 2 27626625808481 13223397592204800 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near70 : Good 3 2279921 1072780800 25 NB :=
  (good_split (chkN_sound [(2, 70677551, 34328985600, 33), (2, 4272939021281, 2066412905356800, 39), (2, 6442511844881, 3107207673024000, 43), (2, 98036603, 47202355200, 45), (2, 181269678947, 87324357120000, 45), (2, 7794596194721, 3754948428940800, 45), (2, 5036345489, 2421266265600, 49), (2, 11125287185201, 5348628674188800, 49), (2, 17989673332001, 8627540278156800, 55), (2, 7936405001, 3798716812800, 61), (2, 27626625808481, 13223397592204800, 61)] (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 (sk_cons near68 (sk_cons near69 sk_nil))))))))))) 3 2279921 1072780800 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2279921 1072780800 61 NB (by decide +kernel) rfl (by decide)))

private theorem near71 : Good 2 51861362987 25017248256000 45 NB :=
  (chkN_sound [] sk_nil 2 51861362987 25017248256000 45 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 2664226763681 1283271120768000 49 NB :=
  (chkN_sound [] sk_nil 2 2664226763681 1283271120768000 49 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 4198358245529 2013319910784000 61 NB :=
  (chkN_sound [] sk_nil 2 4198358245529 2013319910784000 61 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 2 73570770749 35251577088000 63 NB :=
  (chkN_sound [] sk_nil 2 73570770749 35251577088000 63 NB (by decide +kernel) rfl (by decide))

private theorem near75 : Good 2 273756837957029 131206369921536000 63 NB :=
  (chkN_sound [] sk_nil 2 273756837957029 131206369921536000 63 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 6079840251569 2907117962112000 73 NB :=
  (chkN_sound [] sk_nil 2 6079840251569 2907117962112000 73 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 88043709257 42074462976000 75 NB :=
  (chkN_sound [] sk_nil 2 88043709257 42074462976000 75 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 469184926630553 224256887662080000 75 NB :=
  (chkN_sound [] sk_nil 2 469184926630553 224256887662080000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near79 : Good 3 1206078209 568573824000 25 NB :=
  (good_split (chkN_sound [(2, 51861362987, 25017248256000, 45), (2, 2664226763681, 1283271120768000, 49), (2, 4198358245529, 2013319910784000, 61), (2, 73570770749, 35251577088000, 63), (2, 273756837957029, 131206369921536000, 63), (2, 6079840251569, 2907117962112000, 73), (2, 88043709257, 42074462976000, 75), (2, 469184926630553, 224256887662080000, 75)] (sk_cons near71 (sk_cons near72 (sk_cons near73 (sk_cons near74 (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 sk_nil)))))))) 3 1206078209 568573824000 25 79 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1206078209 568573824000 79 NB (by decide +kernel) rfl (by decide)))

private theorem near80 : Good 2 51290887994143 24755220338721600 45 NB :=
  (chkN_sound [] sk_nil 2 51290887994143 24755220338721600 45 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 1303770543929 627707647257600 49 NB :=
  (chkN_sound [] sk_nil 2 1303770543929 627707647257600 49 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 61277215564663 29515336663758400 49 NB :=
  (chkN_sound [] sk_nil 2 61277215564663 29515336663758400 49 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 1636648129613 784634559072000 61 NB :=
  (chkN_sound [] sk_nil 2 1636648129613 784634559072000 61 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 96562239647167 46306516227899200 61 NB :=
  (chkN_sound [] sk_nil 2 96562239647167 46306516227899200 61 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 1692127727227 810789044374400 63 NB :=
  (chkN_sound [] sk_nil 2 1692127727227 810789044374400 63 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 103219791360847 49471208949489600 63 NB :=
  (chkN_sound [] sk_nil 2 103219791360847 49471208949489600 63 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 139836325786087 66863941675585600 73 NB :=
  (chkN_sound [] sk_nil 2 139836325786087 66863941675585600 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near88 : Good 3 27739798807 13077242651200 25 NB :=
  (good_split (chkN_sound [(2, 51290887994143, 24755220338721600, 45), (2, 1303770543929, 627707647257600, 49), (2, 61277215564663, 29515336663758400, 49), (2, 1636648129613, 784634559072000, 61), (2, 96562239647167, 46306516227899200, 61), (2, 1692127727227, 810789044374400, 63), (2, 103219791360847, 49471208949489600, 63), (2, 139836325786087, 66863941675585600, 73)] (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 (sk_cons near85 (sk_cons near86 (sk_cons near87 sk_nil)))))))) 3 27739798807 13077242651200 25 73 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 27739798807 13077242651200 73 NB (by decide +kernel) rfl (by decide)))

private theorem near89 : Good 2 145611317999 69811210560000 39 NB :=
  (chkN_sound [] sk_nil 2 145611317999 69811210560000 39 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 5387618765963 2583016131696000 39 NB :=
  (chkN_sound [] sk_nil 2 5387618765963 2583016131696000 39 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 4832342123 2310501648000 43 NB :=
  (chkN_sound [] sk_nil 2 4832342123 2310501648000 43 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 8123167108763 3884009591280000 43 NB :=
  (chkN_sound [] sk_nil 2 8123167108763 3884009591280000 43 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 123611369 59002944000 45 NB :=
  (chkN_sound [] sk_nil 2 123611369 59002944000 45 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 228557421281 109155446400000 45 NB :=
  (chkN_sound [] sk_nil 2 228557421281 109155446400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 9827969115083 4693685536176000 45 NB :=
  (chkN_sound [] sk_nil 2 9827969115083 4693685536176000 45 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 6350174747 3026582832000 49 NB :=
  (chkN_sound [] sk_nil 2 6350174747 3026582832000 49 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 14027536016123 6685785842736000 49 NB :=
  (chkN_sound [] sk_nil 2 14027536016123 6685785842736000 49 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 10006771523 4748396016000 61 NB :=
  (chkN_sound [] sk_nil 2 10006771523 4748396016000 61 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 34833571671563 16529246990256000 61 NB :=
  (chkN_sound [] sk_nil 2 34833571671563 16529246990256000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near100 : Good 3 2874683 1340976000 31 NB :=
  (good_split (chkN_sound [(2, 145611317999, 69811210560000, 39), (2, 5387618765963, 2583016131696000, 39), (2, 4832342123, 2310501648000, 43), (2, 8123167108763, 3884009591280000, 43), (2, 123611369, 59002944000, 45), (2, 228557421281, 109155446400000, 45), (2, 9827969115083, 4693685536176000, 45), (2, 6350174747, 3026582832000, 49), (2, 14027536016123, 6685785842736000, 49), (2, 10006771523, 4748396016000, 61), (2, 34833571671563, 16529246990256000, 61)] (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 sk_nil))))))))))) 3 2874683 1340976000 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2874683 1340976000 61 NB (by decide +kernel) rfl (by decide)))

private theorem near101 : Good 2 76990073446447 37153959618776000 33 NB :=
  (chkN_sound [] sk_nil 2 76990073446447 37153959618776000 33 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 3084534859 1479454121600 39 NB :=
  (chkN_sound [] sk_nil 2 3084534859 1479454121600 39 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 4222728221971 2026852146592000 39 NB :=
  (chkN_sound [] sk_nil 2 4222728221971 2026852146592000 39 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 156240944212927 74993568356907200 39 NB :=
  (chkN_sound [] sk_nil 2 156240944212927 74993568356907200 39 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 140137921567 67081564513600 43 NB :=
  (chkN_sound [] sk_nil 2 140137921567 67081564513600 43 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 235571846154127 112765745133496000 43 NB :=
  (chkN_sound [] sk_nil 2 235571846154127 112765745133496000 43 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 3584729701 1713052140800 45 NB :=
  (chkN_sound [] sk_nil 2 3584729701 1713052140800 45 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 154143377143 73700175057600 45 NB :=
  (chkN_sound [] sk_nil 2 154143377143 73700175057600 45 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 6628165217149 3169146460480000 45 NB :=
  (chkN_sound [] sk_nil 2 6628165217149 3169146460480000 45 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 285011104337407 136273336733643200 45 NB :=
  (chkN_sound [] sk_nil 2 285011104337407 136273336733643200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near111 : Good 3 83365807 38933003200 31 NB :=
  (good_split (chkN_sound [(2, 76990073446447, 37153959618776000, 33), (2, 3084534859, 1479454121600, 39), (2, 4222728221971, 2026852146592000, 39), (2, 156240944212927, 74993568356907200, 39), (2, 140137921567, 67081564513600, 43), (2, 235571846154127, 112765745133496000, 43), (2, 3584729701, 1713052140800, 45), (2, 154143377143, 73700175057600, 45), (2, 6628165217149, 3169146460480000, 45), (2, 285011104337407, 136273336733643200, 45)] (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 sk_nil)))))))))) 3 83365807 38933003200 31 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 83365807 38933003200 45 NB (by decide +kernel) rfl (by decide)))

private theorem near112 : Good 2 5340496962227 2548382744544000 49 NB :=
  (chkN_sound [] sk_nil 2 5340496962227 2548382744544000 49 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 8415694850843 3998149445472000 61 NB :=
  (chkN_sound [] sk_nil 2 8415694850843 3998149445472000 61 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 147474112583 70004311104000 63 NB :=
  (chkN_sound [] sk_nil 2 147474112583 70004311104000 63 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 548751172921343 260556045929088000 63 NB :=
  (chkN_sound [] sk_nil 2 548751172921343 260556045929088000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near116 : Good 3 2417608403 1129101792000 31 NB :=
  (good_split (chkN_sound [(2, 5340496962227, 2548382744544000, 49), (2, 8415694850843, 3998149445472000, 61), (2, 147474112583, 70004311104000, 63), (2, 548751172921343, 260556045929088000, 63)] (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 sk_nil)))) 3 2417608403 1129101792000 31 65 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2417608403 1129101792000 65 NB (by decide +kernel) rfl (by decide)))

private theorem near117 : Good 2 3295200253289 1571711840025600 49 NB :=
  (chkN_sound [] sk_nil 2 3295200253289 1571711840025600 49 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 154874411904583 73903200477870400 49 NB :=
  (chkN_sound [] sk_nil 2 154874411904583 73903200477870400 49 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 244055150674447 115946492198555200 61 NB :=
  (chkN_sound [] sk_nil 2 244055150674447 115946492198555200 61 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 4276749264907 2030127793366400 63 NB :=
  (chkN_sound [] sk_nil 2 4276749264907 2030127793366400 63 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 2 260881705159327 123870539392017600 63 NB :=
  (chkN_sound [] sk_nil 2 260881705159327 123870539392017600 63 NB (by decide +kernel) rfl (by decide))

private theorem near122 : Good 2 353427754826167 167420054959393600 73 NB :=
  (chkN_sound [] sk_nil 2 353427754826167 167420054959393600 73 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 373619620208023 176915813992881600 75 NB :=
  (chkN_sound [] sk_nil 2 373619620208023 176915813992881600 75 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 3 70110643687 32743996667200 31 NB :=
  (chkN_sound [(2, 3295200253289, 1571711840025600, 49), (2, 154874411904583, 73903200477870400, 49), (2, 244055150674447, 115946492198555200, 61), (2, 4276749264907, 2030127793366400, 63), (2, 260881705159327, 123870539392017600, 63), (2, 353427754826167, 167420054959393600, 73), (2, 373619620208023, 176915813992881600, 75)] (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 (sk_cons near121 (sk_cons near122 (sk_cons near123 sk_nil))))))) 3 70110643687 32743996667200 31 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 5681860513 2707698739200 45 NB :=
  (chkN_sound [] sk_nil 2 5681860513 2707698739200 45 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 244320002059 116432476160000 45 NB :=
  (chkN_sound [] sk_nil 2 244320002059 116432476160000 45 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 10505760088537 5006597905254400 45 NB :=
  (chkN_sound [] sk_nil 2 10505760088537 5006597905254400 45 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 144428039 68657971200 49 NB :=
  (chkN_sound [] sk_nil 2 144428039 68657971200 49 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 6788117833 3228355020800 49 NB :=
  (chkN_sound [] sk_nil 2 6788117833 3228355020800 49 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 24246951012697 11503387037542400 55 NB :=
  (chkN_sound [] sk_nil 2 24246951012697 11503387037542400 55 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 181303283 85822464000 61 NB :=
  (chkN_sound [] sk_nil 2 181303283 85822464000 61 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 10696893697 5064955750400 61 NB :=
  (chkN_sound [] sk_nil 2 10696893697 5064955750400 61 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 631116728123 298833819648000 61 NB :=
  (chkN_sound [] sk_nil 2 631116728123 298833819648000 61 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 11434398577 5411106355200 63 NB :=
  (chkN_sound [] sk_nil 2 11434398577 5411106355200 63 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 42547397105017 20134815430912000 63 NB :=
  (chkN_sound [] sk_nil 2 42547397105017 20134815430912000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near136 : Good 3 3072937 1430374400 33 NB :=
  (good_split (chkN_sound [(2, 5681860513, 2707698739200, 45), (2, 244320002059, 116432476160000, 45), (2, 10505760088537, 5006597905254400, 45), (2, 144428039, 68657971200, 49), (2, 6788117833, 3228355020800, 49), (2, 24246951012697, 11503387037542400, 55), (2, 181303283, 85822464000, 61), (2, 10696893697, 5064955750400, 61), (2, 631116728123, 298833819648000, 61), (2, 11434398577, 5411106355200, 63), (2, 42547397105017, 20134815430912000, 63)] (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 sk_nil))))))))))) 3 3072937 1430374400 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3072937 1430374400 63 NB (by decide +kernel) rfl (by decide)))

private theorem near137 : Good 3 95261047 44386305600 33 NB :=
  (chkN_sound [] sk_nil 3 95261047 44386305600 33 NB (by decide +kernel) rfl (by decide))

private theorem near138 : Good 3 2953092457 1376020172800 33 NB :=
  (chkN_sound [] sk_nil 3 2953092457 1376020172800 33 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 3 91545866167 42656670056000 33 NB :=
  (chkN_sound [] sk_nil 3 91545866167 42656670056000 33 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 3 3667699 1698569600 39 NB :=
  (chkN_sound [] sk_nil 3 3667699 1698569600 39 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 3 280109210647 129466986376000 43 NB :=
  (chkN_sound [] sk_nil 3 280109210647 129466986376000 43 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 3 4262461 1966764800 45 NB :=
  (chkN_sound [] sk_nil 3 4262461 1966764800 45 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 3 7881290389 3638514880000 45 NB :=
  (chkN_sound [] sk_nil 3 7881290389 3638514880000 45 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 3 338895486727 156456184539200 45 NB :=
  (chkN_sound [] sk_nil 3 338895486727 156456184539200 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near145 : Good 4 99127 44699200 19 NB :=
  (good_split (chkN_sound [(3, 1883413, 893984000, 21), (3, 35784847, 17030395200, 21), (3, 679912093, 323622208000, 21), (3, 12918329767, 6148866651200, 21), (3, 2279921, 1072780800, 25), (3, 1206078209, 568573824000, 25), (3, 27739798807, 13077242651200, 25), (3, 2874683, 1340976000, 31), (3, 83365807, 38933003200, 31), (3, 2417608403, 1129101792000, 31), (3, 70110643687, 32743996667200, 31)] (sk_cons near24 (sk_cons near36 (sk_cons near47 (sk_cons near58 (sk_cons near70 (sk_cons near79 (sk_cons near88 (sk_cons near100 (sk_cons near111 (sk_cons near116 (sk_cons near124 sk_nil))))))))))) 4 99127 44699200 19 31 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 3072937, 1430374400, 33), (3, 95261047, 44386305600, 33), (3, 2953092457, 1376020172800, 33), (3, 91545866167, 42656670056000, 33), (3, 3667699, 1698569600, 39), (3, 280109210647, 129466986376000, 43), (3, 4262461, 1966764800, 45), (3, 7881290389, 3638514880000, 45), (3, 338895486727, 156456184539200, 45)] (sk_cons near136 (sk_cons near137 (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 sk_nil))))))))) 4 99127 44699200 31 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near146 : Good 2 23405173351 11370206848000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 23405173351 11370206848000 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23405173351 11370206848000 1765 2853 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23405173351 11370206848000 2853 3591 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 23405173351 11370206848000 3591 4309 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 23405173351 11370206848000 4309 NB (by decide +kernel) rfl (by decide))))))

private theorem near147 : Good 2 25582398779 12403862016000 49 NB :=
  (chkN_sound [] sk_nil 2 25582398779 12403862016000 49 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 1202372742613 583239928544000 49 NB :=
  (chkN_sound [] sk_nil 2 1202372742613 583239928544000 49 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 2025363954397 977579375136000 63 NB :=
  (chkN_sound [] sk_nil 2 2025363954397 977579375136000 63 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 123547201218217 59632600297088000 63 NB :=
  (chkN_sound [] sk_nil 2 123547201218217 59632600297088000 63 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 2743848345637 1321269718496000 73 NB :=
  (chkN_sound [] sk_nil 2 2743848345637 1321269718496000 73 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 2 39734364061 19122620608000 75 NB :=
  (chkN_sound [] sk_nil 2 39734364061 19122620608000 75 NB (by decide +kernel) rfl (by decide))

private theorem near153 : Good 2 2900608576453 1396209718176000 75 NB :=
  (chkN_sound [] sk_nil 2 2900608576453 1396209718176000 75 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 211744426081069 101923567840640000 75 NB :=
  (chkN_sound [] sk_nil 2 211744426081069 101923567840640000 75 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 43000202203 20673103360000 81 NB :=
  (chkN_sound [] sk_nil 2 43000202203 20673103360000 81 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 268364261948923 129041511173120000 81 NB :=
  (chkN_sound [] sk_nil 2 268364261948923 129041511173120000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near157 : Good 3 544306357 258413792000 21 NB :=
  (good_split (chkN_sound [(2, 23405173351, 11370206848000, 45), (2, 25582398779, 12403862016000, 49), (2, 1202372742613, 583239928544000, 49), (2, 2025363954397, 977579375136000, 63), (2, 123547201218217, 59632600297088000, 63), (2, 2743848345637, 1321269718496000, 73), (2, 39734364061, 19122620608000, 75), (2, 2900608576453, 1396209718176000, 75), (2, 211744426081069, 101923567840640000, 75), (2, 43000202203, 20673103360000, 81), (2, 268364261948923, 129041511173120000, 81)] (sk_cons near146 (sk_cons near147 (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 (sk_cons near152 (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil))))))))))) 3 544306357 258413792000 21 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 544306357 258413792000 81 NB (by decide +kernel) rfl (by decide)))

private theorem near158 : Good 2 817003841857 393822619008000 81 NB :=
  (chkN_sound [] sk_nil 2 817003841857 393822619008000 81 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 81917562422143 39436412510913600 91 NB :=
  (chkN_sound [] sk_nil 2 81917562422143 39436412510913600 91 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 105496913807383 50719430545492800 103 NB :=
  (chkN_sound [] sk_nil 2 105496913807383 50719430545492800 103 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 1065207540649 511969404710400 105 NB :=
  (chkN_sound [] sk_nil 2 1065207540649 511969404710400 105 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 1127258465347 541506101136000 111 NB :=
  (chkN_sound [] sk_nil 2 1127258465347 541506101136000 111 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 177475986457063 85129681881316800 133 NB :=
  (chkN_sound [] sk_nil 2 177475986457063 85129681881316800 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near164 : Good 3 10341820783 4922782737600 21 NB :=
  (good_split (chkN_sound [(2, 817003841857, 393822619008000, 81), (2, 81917562422143, 39436412510913600, 91), (2, 105496913807383, 50719430545492800, 103), (2, 1065207540649, 511969404710400, 105), (2, 1127258465347, 541506101136000, 111), (2, 177475986457063, 85129681881316800, 133)] (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 sk_nil)))))) 3 10341820783 4922782737600 21 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 10341820783 4922782737600 133 NB (by decide +kernel) rfl (by decide)))

private theorem near165 : Good 2 14344105426021 6922388660096000 75 NB :=
  (chkN_sound [] sk_nil 2 14344105426021 6922388660096000 75 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 15523072995283 7483663416320000 81 NB :=
  (chkN_sound [] sk_nil 2 15523072995283 7483663416320000 81 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 21417910841593 10290037197440000 111 NB :=
  (chkN_sound [] sk_nil 2 21417910841593 10290037197440000 111 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 24954813549379 11973861466112000 129 NB :=
  (chkN_sound [] sk_nil 2 24954813549379 11973861466112000 129 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 25740791928887 12348044636928000 133 NB :=
  (chkN_sound [] sk_nil 2 25740791928887 12348044636928000 133 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 26919759498149 12909319393152000 139 NB :=
  (chkN_sound [] sk_nil 2 26919759498149 12909319393152000 139 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 3 196494594877 93545792704000 21 NB :=
  (chkN_sound [(2, 14344105426021, 6922388660096000, 75), (2, 15523072995283, 7483663416320000, 81), (2, 21417910841593, 10290037197440000, 111), (2, 24954813549379, 11973861466112000, 129), (2, 25740791928887, 12348044636928000, 133), (2, 26919759498149, 12909319393152000, 139)] (sk_cons near165 (sk_cons near166 (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 sk_nil)))))) 3 196494594877 93545792704000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near172 : Good 2 20425812239 9923089612800 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 20425812239 9923089612800 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 20425812239 9923089612800 1753 3053 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 20425812239 9923089612800 3053 3993 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 20425812239 9923089612800 3993 4935 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 20425812239 9923089612800 4935 NB (by decide +kernel) rfl (by decide))))))

private theorem near173 : Good 2 52386937215683 25241859202560000 45 NB :=
  (chkN_sound [] sk_nil 2 52386937215683 25241859202560000 45 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 1455503846321 699887914252800 49 NB :=
  (chkN_sound [] sk_nil 2 1455503846321 699887914252800 49 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 2293621045289 1098051884966400 61 NB :=
  (chkN_sound [] sk_nil 2 2293621045289 1098051884966400 61 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 40192727309 19225986124800 63 NB :=
  (chkN_sound [] sk_nil 2 40192727309 19225986124800 63 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 2 149557138316789 71559120356505600 63 NB :=
  (chkN_sound [] sk_nil 2 149557138316789 71559120356505600 63 NB (by decide +kernel) rfl (by decide))

private theorem near178 : Good 2 3321500628929 1585523662195200 73 NB :=
  (chkN_sound [] sk_nil 2 3321500628929 1585523662195200 73 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 48099493337 22947144729600 75 NB :=
  (chkN_sound [] sk_nil 2 48099493337 22947144729600 75 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 256322199992873 122308281408768000 75 NB :=
  (chkN_sound [] sk_nil 2 256322199992873 122308281408768000 75 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 52052876351 24807724032000 81 NB :=
  (chkN_sound [] sk_nil 2 52052876351 24807724032000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near182 : Good 3 658897169 310096550400 25 NB :=
  (good_split (chkN_sound [(2, 20425812239, 9923089612800, 33), (2, 52386937215683, 25241859202560000, 45), (2, 1455503846321, 699887914252800, 49), (2, 2293621045289, 1098051884966400, 61), (2, 40192727309, 19225986124800, 63), (2, 149557138316789, 71559120356505600, 63), (2, 3321500628929, 1585523662195200, 73), (2, 48099493337, 22947144729600, 75), (2, 256322199992873, 122308281408768000, 75), (2, 52052876351, 24807724032000, 81)] (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 (sk_cons near177 (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 sk_nil)))))))))) 3 658897169 310096550400 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 658897169 310096550400 81 NB (by decide +kernel) rfl (by decide)))

private theorem near183 : Good 3 348556602401 164351171712000 25 NB :=
  (chkN_sound [] sk_nil 3 348556602401 164351171712000 25 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 1835200501883 874859892816000 49 NB :=
  (chkN_sound [] sk_nil 2 1835200501883 874859892816000 49 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 2891956970147 1372564856208000 61 NB :=
  (chkN_sound [] sk_nil 2 2891956970147 1372564856208000 61 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 50677786607 24032482656000 63 NB :=
  (chkN_sound [] sk_nil 2 50677786607 24032482656000 63 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 188572043964647 89448900445632000 63 NB :=
  (chkN_sound [] sk_nil 2 188572043964647 89448900445632000 63 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 4187979053867 1981904577744000 73 NB :=
  (chkN_sound [] sk_nil 2 4187979053867 1981904577744000 73 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 3 830783387 387620688000 31 NB :=
  (chkN_sound [(2, 1835200501883, 874859892816000, 49), (2, 2891956970147, 1372564856208000, 61), (2, 50677786607, 24032482656000, 63), (2, 188572043964647, 89448900445632000, 63), (2, 4187979053867, 1981904577744000, 73)] (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 (sk_cons near188 sk_nil))))) 3 830783387 387620688000 31 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 44547435994327 21303671774548800 45 NB :=
  (chkN_sound [] sk_nil 2 44547435994327 21303671774548800 45 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 1132357756481 540188190796800 49 NB :=
  (chkN_sound [] sk_nil 2 1132357756481 540188190796800 49 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 53220814554607 25400098888091200 49 NB :=
  (chkN_sound [] sk_nil 2 53220814554607 25400098888091200 49 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 1421470375157 675235238496000 61 NB :=
  (chkN_sound [] sk_nil 2 1421470375157 675235238496000 61 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 83866752134263 39850132991905600 61 NB :=
  (chkN_sound [] sk_nil 2 83866752134263 39850132991905600 61 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 1469655811603 697743079779200 63 NB :=
  (chkN_sound [] sk_nil 2 1469655811603 697743079779200 63 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 89649004507783 42573581787172800 63 NB :=
  (chkN_sound [] sk_nil 2 89649004507783 42573581787172800 63 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 121451392562143 57541296240500800 73 NB :=
  (chkN_sound [] sk_nil 2 121451392562143 57541296240500800 73 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 128390095410367 60804933226564800 75 NB :=
  (chkN_sound [] sk_nil 2 128390095410367 60804933226564800 75 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 3 24092718223 11253920641600 31 NB :=
  (chkN_sound [(2, 44547435994327, 21303671774548800, 45), (2, 1132357756481, 540188190796800, 49), (2, 53220814554607, 25400098888091200, 49), (2, 1421470375157, 675235238496000, 61), (2, 83866752134263, 39850132991905600, 61), (2, 1469655811603, 697743079779200, 63), (2, 89649004507783, 42573581787172800, 63), (2, 121451392562143, 57541296240500800, 73), (2, 128390095410367, 60804933226564800, 75)] (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 sk_nil))))))))) 3 24092718223 11253920641600 31 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 3 888078793 413462067200 33 NB :=
  (chkN_sound [] sk_nil 3 888078793 413462067200 33 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 3 27530442583 12830244772800 33 NB :=
  (chkN_sound [] sk_nil 3 27530442583 12830244772800 33 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 3 853443720073 397750508646400 33 NB :=
  (chkN_sound [] sk_nil 3 853443720073 397750508646400 33 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 3 26456755322263 12330278688728000 33 NB :=
  (chkN_sound [] sk_nil 3 26456755322263 12330278688728000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near204 : Good 4 28647703 12920689600 19 NB :=
  (good_split (chkN_sound [(3, 544306357, 258413792000, 21), (3, 10341820783, 4922782737600, 21), (3, 196494594877, 93545792704000, 21), (3, 658897169, 310096550400, 25), (3, 348556602401, 164351171712000, 25), (3, 830783387, 387620688000, 31), (3, 24092718223, 11253920641600, 31), (3, 888078793, 413462067200, 33), (3, 27530442583, 12830244772800, 33), (3, 853443720073, 397750508646400, 33), (3, 26456755322263, 12330278688728000, 33)] (sk_cons near157 (sk_cons near164 (sk_cons near171 (sk_cons near182 (sk_cons near183 (sk_cons near189 (sk_cons near199 (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 sk_nil))))))))))) 4 28647703 12920689600 19 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 28647703 12920689600 33 NB (by decide +kernel) rfl (by decide)))

private theorem near205 : Good 2 7393313247131 3584718638592000 49 NB :=
  (chkN_sound [] sk_nil 2 7393313247131 3584718638592000 49 NB (by decide +kernel) rfl (by decide))

private theorem near206 : Good 2 11483231213629 5526441234496000 75 NB :=
  (chkN_sound [] sk_nil 2 11483231213629 5526441234496000 75 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 12427058436667 5974531064320000 81 NB :=
  (chkN_sound [] sk_nil 2 12427058436667 5974531064320000 81 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 16202367328819 7766890383616000 105 NB :=
  (chkN_sound [] sk_nil 2 16202367328819 7766890383616000 105 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 17146194551857 8214980213440000 111 NB :=
  (chkN_sound [] sk_nil 2 17146194551857 8214980213440000 111 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 3 157304537173 74681638304000 21 NB :=
  (chkN_sound [(2, 7393313247131, 3584718638592000, 49), (2, 11483231213629, 5526441234496000, 75), (2, 12427058436667, 5974531064320000, 81), (2, 16202367328819, 7766890383616000, 105), (2, 17146194551857, 8214980213440000, 111)] (sk_cons near205 (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 sk_nil))))) 3 157304537173 74681638304000 21 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 11615698192301 5556313889817600 63 NB :=
  (chkN_sound [] sk_nil 2 11615698192301 5556313889817600 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near212 : Good 3 190421281841 89617965964800 25 NB :=
  (good_split (chkN_sound [(2, 11615698192301, 5556313889817600, 63)] (sk_cons near211 sk_nil) 3 190421281841 89617965964800 25 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 190421281841 89617965964800 71 NB (by decide +kernel) rfl (by decide)))

private theorem near213 : Good 3 6962795566447 3252385348139200 31 NB :=
  (chkN_sound [] sk_nil 3 6962795566447 3252385348139200 31 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 3 256654771177 119490621286400 33 NB :=
  (chkN_sound [] sk_nil 3 256654771177 119490621286400 33 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 3 306329888179 141895112777600 39 NB :=
  (chkN_sound [] sk_nil 3 306329888179 141895112777600 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near216 : Good 4 8279186167 3734081915200 19 NB :=
  (good_split (chkN_sound [(3, 157304537173, 74681638304000, 21), (3, 190421281841, 89617965964800, 25), (3, 6962795566447, 3252385348139200, 31), (3, 256654771177, 119490621286400, 33), (3, 306329888179, 141895112777600, 39)] (sk_cons near210 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 sk_nil))))) 4 8279186167 3734081915200 19 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 8279186167 3734081915200 49 NB (by decide +kernel) rfl (by decide)))

private theorem near217 : Good 4 2392684802263 1079149676113600 19 NB :=
  (chkN_sound [] sk_nil 4 2392684802263 1079149676113600 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near218 : Good 2 566907313 275445410240 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 566907313 275445410240 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 566907313 275445410240 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 566907313 275445410240 3485 4401 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 566907313 275445410240 4401 5149 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 566907313 275445410240 5149 5861 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 566907313 275445410240 5861 6579 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 566907313 275445410240 6579 7305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 566907313 275445410240 7305 NB (by decide +kernel) rfl (by decide)))))))))

private theorem near219 : Good 2 619642877 300485902080 49 NB :=
  (chkN_sound [] sk_nil 2 619642877 300485902080 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near220 : Good 2 29123215219 14129097520720 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 29123215219 14129097520720 49 1085 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 29123215219 14129097520720 1085 NB (by decide +kernel) rfl (by decide)))

private theorem near221 : Good 2 2707694349689 1307864888803200 61 NB :=
  (chkN_sound [] sk_nil 2 2707694349689 1307864888803200 61 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 159753966631651 77164034699511760 61 NB :=
  (chkN_sound [] sk_nil 2 159753966631651 77164034699511760 61 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 804217351 388127623520 63 NB :=
  (chkN_sound [] sk_nil 2 804217351 388127623520 63 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 49057258411 23682045157680 63 NB :=
  (chkN_sound [] sk_nil 2 49057258411 23682045157680 63 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 2992492763071 1444611014741440 63 NB :=
  (chkN_sound [] sk_nil 2 2992492763071 1444611014741440 63 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 182542058547331 88121278159350800 63 NB :=
  (chkN_sound [] sk_nil 2 182542058547331 88121278159350800 63 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 66459994531 32008008694480 73 NB :=
  (chkN_sound [] sk_nil 2 66459994531 32008008694480 73 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 335024832430771 161352822557726800 73 NB :=
  (chkN_sound [] sk_nil 2 335024832430771 161352822557726800 73 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 104429600611 50149845032560 91 NB :=
  (chkN_sound [] sk_nil 2 104429600611 50149845032560 91 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 124047230419 59514988980720 99 NB :=
  (chkN_sound [] sk_nil 2 124047230419 59514988980720 99 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 134488872091 64498046856880 103 NB :=
  (chkN_sound [] sk_nil 2 134488872091 64498046856880 103 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 1357940773 651052787840 105 NB :=
  (chkN_sound [] sk_nil 2 1357940773 651052787840 105 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 139867899619 67064697270480 105 NB :=
  (chkN_sound [] sk_nil 2 139867899619 67064697270480 105 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 14406393660757 6907670078982400 105 NB :=
  (chkN_sound [] sk_nil 2 14406393660757 6907670078982400 105 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 1437044119 688613525600 111 NB :=
  (chkN_sound [] sk_nil 2 1437044119 688613525600 111 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 17073521177839 8182105911179200 111 NB :=
  (chkN_sound [] sk_nil 2 17073521177839 8182105911179200 111 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 2 168345104179 80649164093680 115 NB :=
  (chkN_sound [] sk_nil 2 168345104179 80649164093680 115 NB (by decide +kernel) rfl (by decide))

private theorem near238 : Good 2 1674354157 801295738880 129 NB :=
  (chkN_sound [] sk_nil 2 1674354157 801295738880 129 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 212642977939 101770818960720 129 NB :=
  (chkN_sound [] sk_nil 2 212642977939 101770818960720 129 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 27005658198253 12924900268134400 129 NB :=
  (chkN_sound [] sk_nil 2 27005658198253 12924900268134400 129 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near241 : Good 3 13183891 6260122960 21 NB :=
  (good_split (chkN_sound [(2, 566907313, 275445410240, 45), (2, 619642877, 300485902080, 49), (2, 29123215219, 14129097520720, 49), (2, 2707694349689, 1307864888803200, 61), (2, 159753966631651, 77164034699511760, 61), (2, 804217351, 388127623520, 63), (2, 49057258411, 23682045157680, 63), (2, 2992492763071, 1444611014741440, 63), (2, 182542058547331, 88121278159350800, 63), (2, 66459994531, 32008008694480, 73), (2, 335024832430771, 161352822557726800, 73)] (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 (sk_cons near227 (sk_cons near228 sk_nil))))))))))) 3 13183891 6260122960 21 73 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 104429600611, 50149845032560, 91), (2, 124047230419, 59514988980720, 99), (2, 134488872091, 64498046856880, 103), (2, 1357940773, 651052787840, 105), (2, 139867899619, 67064697270480, 105), (2, 14406393660757, 6907670078982400, 105), (2, 1437044119, 688613525600, 111), (2, 17073521177839, 8182105911179200, 111), (2, 168345104179, 80649164093680, 115), (2, 1674354157, 801295738880, 129), (2, 212642977939, 101770818960720, 129), (2, 27005658198253, 12924900268134400, 129)] (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 (sk_cons near237 (sk_cons near238 (sk_cons near239 (sk_cons near240 sk_nil)))))))))))) 3 13183891 6260122960 73 129 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 13183891 6260122960 129 NB (by decide +kernel) rfl (by decide))))

private theorem near242 : Good 2 1262739896089 609752565629844 73 NB :=
  (chkN_sound [] sk_nil 2 1262739896089 609752565629844 73 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 18286056817 8824895336712 75 NB :=
  (chkN_sound [] sk_nil 2 18286056817 8824895336712 75 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 97446396777793 47036692144674960 75 NB :=
  (chkN_sound [] sk_nil 2 97446396777793 47036692144674960 75 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 19789020391 9540427391040 81 NB :=
  (chkN_sound [] sk_nil 2 19789020391 9540427391040 81 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 123503276260231 59551347774871680 81 NB :=
  (chkN_sound [] sk_nil 2 123503276260231 59551347774871680 81 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 1984162411609 955354547870268 91 NB :=
  (chkN_sound [] sk_nil 2 1984162411609 955354547870268 91 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 2 2555288569729 1228687792623564 103 NB :=
  (chkN_sound [] sk_nil 2 2555288569729 1228687792623564 103 NB (by decide +kernel) rfl (by decide))

private theorem near249 : Good 2 25800874687 12402555608352 105 NB :=
  (chkN_sound [] sk_nil 2 25800874687 12402555608352 105 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 273721479554383 131591115004614720 105 NB :=
  (chkN_sound [] sk_nil 2 273721479554383 131591115004614720 105 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 27303838261 13118087662680 111 NB :=
  (chkN_sound [] sk_nil 2 27303838261 13118087662680 111 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near252 : Good 3 250493929 119255342388 21 NB :=
  (good_split (chkN_sound [(2, 1262739896089, 609752565629844, 73), (2, 18286056817, 8824895336712, 75), (2, 97446396777793, 47036692144674960, 75), (2, 19789020391, 9540427391040, 81), (2, 123503276260231, 59551347774871680, 81), (2, 1984162411609, 955354547870268, 91), (2, 2555288569729, 1228687792623564, 103), (2, 25800874687, 12402555608352, 105), (2, 273721479554383, 131591115004614720, 105), (2, 27303838261, 13118087662680, 111)] (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 (sk_cons near248 (sk_cons near249 (sk_cons near250 (sk_cons near251 sk_nil)))))))))) 3 250493929 119255342388 21 111 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 250493929 119255342388 111 NB (by decide +kernel) rfl (by decide)))

private theorem near253 : Good 2 290322463711 140502199714240 63 NB :=
  (chkN_sound [] sk_nil 2 290322463711 140502199714240 63 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 17709670286371 8572900347080160 63 NB :=
  (chkN_sound [] sk_nil 2 17709670286371 8572900347080160 63 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 23992058025691 11586899147401760 73 NB :=
  (chkN_sound [] sk_nil 2 23992058025691 11586899147401760 73 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 347435079523 167696173852480 75 NB :=
  (chkN_sound [] sk_nil 2 347435079523 167696173852480 75 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 25362760805179 12244086855742560 75 NB :=
  (chkN_sound [] sk_nil 2 25362760805179 12244086855742560 75 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 375991387429 181293160921600 81 NB :=
  (chkN_sound [] sk_nil 2 375991387429 181293160921600 81 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 2 37699085820571 18154243901786720 91 NB :=
  (chkN_sound [] sk_nil 2 37699085820571 18154243901786720 91 NB (by decide +kernel) rfl (by decide))

private theorem near260 : Good 2 48550482824851 23348292962190560 103 NB :=
  (chkN_sound [] sk_nil 2 48550482824851 23348292962190560 103 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 490216619053 235681109198080 105 NB :=
  (chkN_sound [] sk_nil 2 490216619053 235681109198080 105 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 50492311762459 24277420411913760 105 NB :=
  (chkN_sound [] sk_nil 2 50492311762459 24277420411913760 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near263 : Good 3 4759384651 2266164511520 21 NB :=
  (good_split (chkN_sound [(2, 290322463711, 140502199714240, 63), (2, 17709670286371, 8572900347080160, 63), (2, 23992058025691, 11586899147401760, 73), (2, 347435079523, 167696173852480, 75), (2, 25362760805179, 12244086855742560, 75), (2, 375991387429, 181293160921600, 81), (2, 37699085820571, 18154243901786720, 91), (2, 48550482824851, 23348292962190560, 103), (2, 490216619053, 235681109198080, 105), (2, 50492311762459, 24277420411913760, 105)] (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 (sk_cons near259 (sk_cons near260 (sk_cons near261 (sk_cons near262 sk_nil)))))))))) 3 4759384651 2266164511520 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4759384651 2266164511520 105 NB (by decide +kernel) rfl (by decide)))

private theorem near264 : Good 2 6601266510937 3186250465652072 75 NB :=
  (chkN_sound [] sk_nil 2 6601266510937 3186250465652072 75 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 7143836361151 3444595098002240 81 NB :=
  (chkN_sound [] sk_nil 2 7143836361151 3444595098002240 81 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 9314115762007 4477973627402912 105 NB :=
  (chkN_sound [] sk_nil 2 9314115762007 4477973627402912 105 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 9856685612221 4736318259753080 111 NB :=
  (chkN_sound [] sk_nil 2 9856685612221 4736318259753080 111 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 11484395162863 5511352156803584 129 NB :=
  (chkN_sound [] sk_nil 2 11484395162863 5511352156803584 129 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 11846108396339 5683581911703696 133 NB :=
  (chkN_sound [] sk_nil 2 11846108396339 5683581911703696 133 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near270 : Good 3 90428308369 43057438725028 21 NB :=
  (good_split (chkN_sound [(2, 6601266510937, 3186250465652072, 75), (2, 7143836361151, 3444595098002240, 81), (2, 9314115762007, 4477973627402912, 105), (2, 9856685612221, 4736318259753080, 111), (2, 11484395162863, 5511352156803584, 129), (2, 11846108396339, 5683581911703696, 133)] (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 sk_nil)))))) 3 90428308369 43057438725028 21 135 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 90428308369 43057438725028 135 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near271 : Good 2 494742857 240388721664 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 494742857 240388721664 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 494742857 240388721664 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 494742857 240388721664 3473 4779 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 494742857 240388721664 4779 5707 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 494742857 240388721664 5707 6663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 494742857 240388721664 6663 7603 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 494742857 240388721664 7603 NB (by decide +kernel) rfl (by decide))))))))

private theorem near272 : Good 2 26827830407 12943430232096 43 NB :=
  (chkN_sound [] sk_nil 2 26827830407 12943430232096 43 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 45097582914167 21758221730350560 43 NB :=
  (chkN_sound [] sk_nil 2 45097582914167 21758221730350560 43 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 686256221 330534492288 45 NB :=
  (chkN_sound [] sk_nil 2 686256221 330534492288 45 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 1268887752629 611488810732800 45 NB :=
  (chkN_sound [] sk_nil 2 1268887752629 611488810732800 45 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 54562173363047 26294026373657952 45 NB :=
  (chkN_sound [] sk_nil 2 54562173363047 26294026373657952 45 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 35254418423 16954917024864 49 NB :=
  (chkN_sound [] sk_nil 2 35254418423 16954917024864 49 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 77877010296407 37453772291007072 49 NB :=
  (chkN_sound [] sk_nil 2 77877010296407 37453772291007072 49 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 125927713324007 60414350797792992 55 NB :=
  (chkN_sound [] sk_nil 2 125927713324007 60414350797792992 55 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 55554835007 26600514481632 61 NB :=
  (chkN_sound [] sk_nil 2 55554835007 26600514481632 61 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 193386380659367 92596841639414112 61 NB :=
  (chkN_sound [] sk_nil 2 193386380659367 92596841639414112 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near282 : Good 3 15959447 7512147552 25 NB :=
  (good_split (chkN_sound [(2, 494742857, 240388721664, 33), (2, 26827830407, 12943430232096, 43), (2, 45097582914167, 21758221730350560, 43), (2, 686256221, 330534492288, 45), (2, 1268887752629, 611488810732800, 45), (2, 54562173363047, 26294026373657952, 45), (2, 35254418423, 16954917024864, 49), (2, 77877010296407, 37453772291007072, 49), (2, 125927713324007, 60414350797792992, 55), (2, 55554835007, 26600514481632, 61), (2, 193386380659367, 92596841639414112, 61)] (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 (sk_cons near281 sk_nil))))))))))) 3 15959447 7512147552 25 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 15959447 7512147552 61 NB (by decide +kernel) rfl (by decide)))

private theorem near283 : Good 2 18649587345767 8986106023177920 49 NB :=
  (chkN_sound [] sk_nil 2 18649587345767 8986106023177920 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near284 : Good 3 8442547463 3981438202560 25 NB :=
  (good_split (chkN_sound [(2, 18649587345767, 8986106023177920, 49)] (sk_cons near283 sk_nil) 3 8442547463 3981438202560 25 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 8442547463 3981438202560 59 NB (by decide +kernel) rfl (by decide)))

private theorem near285 : Good 2 7184607891013 3479788883271064 39 NB :=
  (chkN_sound [] sk_nil 2 7184607891013 3479788883271064 39 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 3 194178591649 91573391665028 25 NB :=
  (chkN_sound [(2, 7184607891013, 3479788883271064, 39)] (sk_cons near285 sk_nil) 3 194178591649 91573391665028 25 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 37713331361741 18087570462201240 39 NB :=
  (chkN_sound [] sk_nil 2 37713331361741 18087570462201240 39 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 33826394861 16179287790120 43 NB :=
  (chkN_sound [] sk_nil 2 33826394861 16179287790120 43 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 56862169761341 27197777162938200 43 NB :=
  (chkN_sound [] sk_nil 2 56862169761341 27197777162938200 43 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 865279583 413168115360 45 NB :=
  (chkN_sound [] sk_nil 2 865279583 413168115360 45 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 1599901948967 764361013416000 45 NB :=
  (chkN_sound [] sk_nil 2 1599901948967 764361013416000 45 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 2 68795783805581 32867532967072440 45 NB :=
  (chkN_sound [] sk_nil 2 68795783805581 32867532967072440 45 NB (by decide +kernel) rfl (by decide))

private theorem near293 : Good 2 44451223229 21193646281080 49 NB :=
  (chkN_sound [] sk_nil 2 44451223229 21193646281080 49 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 98192752112861 46817215363758840 49 NB :=
  (chkN_sound [] sk_nil 2 98192752112861 46817215363758840 49 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 158778421147661 75517938497241240 55 NB :=
  (chkN_sound [] sk_nil 2 158778421147661 75517938497241240 55 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 70047400661 33250643102040 61 NB :=
  (chkN_sound [] sk_nil 2 70047400661 33250643102040 61 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 243835001700941 115746052049267640 61 NB :=
  (chkN_sound [] sk_nil 2 243835001700941 115746052049267640 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near298 : Good 3 20122781 9390184440 31 NB :=
  (good_split (chkN_sound [(2, 37713331361741, 18087570462201240, 39), (2, 33826394861, 16179287790120, 43), (2, 56862169761341, 27197777162938200, 43), (2, 865279583, 413168115360, 45), (2, 1599901948967, 764361013416000, 45), (2, 68795783805581, 32867532967072440, 45), (2, 44451223229, 21193646281080, 49), (2, 98192752112861, 46817215363758840, 49), (2, 158778421147661, 75517938497241240, 55), (2, 70047400661, 33250643102040, 61), (2, 243835001700941, 115746052049267640, 61)] (sk_cons near287 (sk_cons near288 (sk_cons near289 (sk_cons near290 (sk_cons near291 (sk_cons near292 (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 sk_nil))))))))))) 3 20122781 9390184440 31 61 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 20122781 9390184440 61 NB (by decide +kernel) rfl (by decide)))

private theorem near299 : Good 2 21591744013 10359877486504 39 NB :=
  (chkN_sound [] sk_nil 2 21591744013 10359877486504 39 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 29559097553797 14193032156510480 39 NB :=
  (chkN_sound [] sk_nil 2 29559097553797 14193032156510480 39 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 2 980965450969 469738655506484 43 NB :=
  (chkN_sound [] sk_nil 2 980965450969 469738655506484 43 NB (by decide +kernel) rfl (by decide))

private theorem near302 : Good 2 25093107907 11995647615952 45 NB :=
  (chkN_sound [] sk_nil 2 25093107907 11995647615952 45 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 1079003640001 516085475840844 45 NB :=
  (chkN_sound [] sk_nil 2 1079003640001 516085475840844 45 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 27427350503 13086161035584 49 NB :=
  (chkN_sound [] sk_nil 2 27427350503 13086161035584 49 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 1289085473641 615322197027356 49 NB :=
  (chkN_sound [] sk_nil 2 1289085473641 615322197027356 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near306 : Good 3 583560649 272628354908 31 NB :=
  (good_split (chkN_sound [(2, 21591744013, 10359877486504, 39), (2, 29559097553797, 14193032156510480, 39), (2, 980965450969, 469738655506484, 43), (2, 25093107907, 11995647615952, 45), (2, 1079003640001, 516085475840844, 45), (2, 27427350503, 13086161035584, 49), (2, 1289085473641, 615322197027356, 49)] (sk_cons near299 (sk_cons near300 (sk_cons near301 (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 sk_nil))))))) 3 583560649 272628354908 31 53 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 583560649 272628354908 53 NB (by decide +kernel) rfl (by decide)))

private theorem near307 : Good 3 16923258821 7906535298480 31 NB :=
  (chkN_sound [] sk_nil 3 16923258821 7906535298480 31 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 3 490774505809 229289836662068 31 NB :=
  (chkN_sound [] sk_nil 3 490774505809 229289836662068 31 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 1710240014413 815318414310400 45 NB :=
  (chkN_sound [] sk_nil 2 1710240014413 815318414310400 45 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 73540320619759 35058701831543936 45 NB :=
  (chkN_sound [] sk_nil 2 73540320619759 35058701831543936 45 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 1010996273 480777443328 49 NB :=
  (chkN_sound [] sk_nil 2 1010996273 480777443328 49 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 47516824831 22606556033152 49 NB :=
  (chkN_sound [] sk_nil 2 47516824831 22606556033152 49 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 169728657088879 80552467730390656 55 NB :=
  (chkN_sound [] sk_nil 2 169728657088879 80552467730390656 55 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 1269122981 600971804160 61 NB :=
  (chkN_sound [] sk_nil 2 1269122981 600971804160 61 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 74878255879 35467352642176 61 NB :=
  (chkN_sound [] sk_nil 2 74878255879 35467352642176 61 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 4417817096861 2092583822085120 61 NB :=
  (chkN_sound [] sk_nil 2 4417817096861 2092583822085120 61 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 80040790039 37891272252288 63 NB :=
  (chkN_sound [] sk_nil 2 80040790039 37891272252288 63 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 297831779735119 140994045054961280 63 NB :=
  (chkN_sound [] sk_nil 2 297831779735119 140994045054961280 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near319 : Good 3 21510559 10016196736 33 NB :=
  (good_split (chkN_sound [(2, 1710240014413, 815318414310400, 45), (2, 73540320619759, 35058701831543936, 45), (2, 1010996273, 480777443328, 49), (2, 47516824831, 22606556033152, 49), (2, 169728657088879, 80552467730390656, 55), (2, 1269122981, 600971804160, 61), (2, 74878255879, 35467352642176, 61), (2, 4417817096861, 2092583822085120, 61), (2, 80040790039, 37891272252288, 63), (2, 297831779735119, 140994045054961280, 63)] (sk_cons near309 (sk_cons near310 (sk_cons near311 (sk_cons near312 (sk_cons near313 (sk_cons near314 (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 sk_nil)))))))))) 3 21510559 10016196736 33 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 21510559 10016196736 63 NB (by decide +kernel) rfl (by decide)))

private theorem near320 : Good 3 666827329 310815104964 33 NB :=
  (chkN_sound [] sk_nil 3 666827329 310815104964 33 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 3 20671647199 9635581260032 33 NB :=
  (chkN_sound [] sk_nil 3 20671647199 9635581260032 33 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 3 25673893 11894233624 39 NB :=
  (chkN_sound [] sk_nil 3 25673893 11894233624 39 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 3 1960764474529 906592572097940 43 NB :=
  (chkN_sound [] sk_nil 3 1960764474529 906592572097940 43 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 3 29837227 13772270512 45 NB :=
  (chkN_sound [] sk_nil 3 29837227 13772270512 45 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 3 55169032723 25478700447200 45 NB :=
  (chkN_sound [] sk_nil 3 55169032723 25478700447200 45 NB (by decide +kernel) rfl (by decide))

private theorem near326 : Good 3 2372268407089 1095584432235748 45 NB :=
  (chkN_sound [] sk_nil 3 2372268407089 1095584432235748 45 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 3 32612783 15024295104 49 NB :=
  (chkN_sound [] sk_nil 3 32612783 15024295104 49 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 3 1532800801 706454876036 49 NB :=
  (chkN_sound [] sk_nil 3 1532800801 706454876036 49 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 3 3385956969409 1560573845458628 49 NB :=
  (chkN_sound [] sk_nil 3 3385956969409 1560573845458628 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near330 : Good 4 693889 313006148 19 NB :=
  (good_split (chkN_sound [(3, 13183891, 6260122960, 21), (3, 250493929, 119255342388, 21), (3, 4759384651, 2266164511520, 21), (3, 90428308369, 43057438725028, 21), (3, 15959447, 7512147552, 25), (3, 8442547463, 3981438202560, 25), (3, 194178591649, 91573391665028, 25), (3, 20122781, 9390184440, 31), (3, 583560649, 272628354908, 31), (3, 16923258821, 7906535298480, 31), (3, 490774505809, 229289836662068, 31)] (sk_cons near241 (sk_cons near252 (sk_cons near263 (sk_cons near270 (sk_cons near282 (sk_cons near284 (sk_cons near286 (sk_cons near298 (sk_cons near306 (sk_cons near307 (sk_cons near308 sk_nil))))))))))) 4 693889 313006148 19 31 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 21510559, 10016196736, 33), (3, 666827329, 310815104964, 33), (3, 20671647199, 9635581260032, 33), (3, 25673893, 11894233624, 39), (3, 1960764474529, 906592572097940, 43), (3, 29837227, 13772270512, 45), (3, 55169032723, 25478700447200, 45), (3, 2372268407089, 1095584432235748, 45), (3, 32612783, 15024295104, 49), (3, 1532800801, 706454876036, 49), (3, 3385956969409, 1560573845458628, 49)] (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 (sk_cons near325 (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 sk_nil))))))))))) 4 693889 313006148 31 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 693889 313006148 49 NB (by decide +kernel) rfl (by decide))))

set_option maxHeartbeats 3000000 in
private theorem near331 : Good 2 163836213457 79619873453120 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 163836213457 79619873453120 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 163836213457 79619873453120 1765 3485 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 163836213457 79619873453120 3485 NB (by decide +kernel) rfl (by decide))))

private theorem near332 : Good 2 179076791453 86858043767040 49 NB :=
  (chkN_sound [] sk_nil 2 179076791453 86858043767040 49 NB (by decide +kernel) rfl (by decide))

private theorem near333 : Good 2 13263113001019 6407590270397680 61 NB :=
  (chkN_sound [] sk_nil 2 13263113001019 6407590270397680 61 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 232418814439 112191639865760 63 NB :=
  (chkN_sound [] sk_nil 2 232418814439 112191639865760 63 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 19206938419459 9252191203768240 73 NB :=
  (chkN_sound [] sk_nil 2 19206938419459 9252191203768240 73 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 278140548427 133906150807520 75 NB :=
  (chkN_sound [] sk_nil 2 278140548427 133906150807520 75 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 20304260035171 9776958551527440 75 NB :=
  (chkN_sound [] sk_nil 2 20304260035171 9776958551527440 75 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 301001415421 144763406278400 81 NB :=
  (chkN_sound [] sk_nil 2 301001415421 144763406278400 81 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 30180154576579 14496245596203280 91 NB :=
  (chkN_sound [] sk_nil 2 30180154576579 14496245596203280 91 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 35849649591091 17203321293609360 99 NB :=
  (chkN_sound [] sk_nil 2 35849649591091 17203321293609360 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near341 : Good 3 3810144499 1809542578480 21 NB :=
  (good_split (chkN_sound [(2, 163836213457, 79619873453120, 45), (2, 179076791453, 86858043767040, 49), (2, 13263113001019, 6407590270397680, 61), (2, 232418814439, 112191639865760, 63), (2, 19206938419459, 9252191203768240, 73), (2, 278140548427, 133906150807520, 75), (2, 20304260035171, 9776958551527440, 75), (2, 301001415421, 144763406278400, 81), (2, 30180154576579, 14496245596203280, 91), (2, 35849649591091, 17203321293609360, 99)] (sk_cons near331 (sk_cons near332 (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 sk_nil)))))))))) 3 3810144499 1809542578480 21 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 3810144499 1809542578480 99 NB (by decide +kernel) rfl (by decide)))

private theorem near342 : Good 3 72392745481 34471786120044 21 NB :=
  (chkN_sound [] sk_nil 3 72392745481 34471786120044 21 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 3 1375462164139 655054413409760 21 NB :=
  (chkN_sound [] sk_nil 3 1375462164139 655054413409760 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near344 : Good 2 142980685673 69486435013632 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 142980685673 69486435013632 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 142980685673 69486435013632 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 142980685673 69486435013632 3473 5193 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 142980685673 69486435013632 5193 NB (by decide +kernel) rfl (by decide)))))

private theorem near345 : Good 2 16055347317023 7689108324477216 61 NB :=
  (chkN_sound [] sk_nil 2 16055347317023 7689108324477216 61 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 281349091163 134629967838912 63 NB :=
  (chkN_sound [] sk_nil 2 281349091163 134629967838912 63 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 23250504402503 11102629444521888 73 NB :=
  (chkN_sound [] sk_nil 2 23250504402503 11102629444521888 73 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 336696453359 160687380969024 75 NB :=
  (chkN_sound [] sk_nil 2 336696453359 160687380969024 75 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 31773998180687 15141528479689248 85 NB :=
  (chkN_sound [] sk_nil 2 31773998180687 15141528479689248 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near350 : Good 3 4612280183 2171451094176 25 NB :=
  (good_split (chkN_sound [(2, 142980685673, 69486435013632, 33), (2, 16055347317023, 7689108324477216, 61), (2, 281349091163, 134629967838912, 63), (2, 23250504402503, 11102629444521888, 73), (2, 336696453359, 160687380969024, 75), (2, 31773998180687, 15141528479689248, 85)] (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 sk_nil)))))) 3 4612280183 2171451094176 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4612280183 2171451094176 89 NB (by decide +kernel) rfl (by decide)))

private theorem near351 : Good 3 5815483709 2714313867720 31 NB :=
  (chkN_sound [] sk_nil 3 5815483709 2714313867720 31 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 10287590681221 4885945916153848 63 NB :=
  (chkN_sound [] sk_nil 2 10287590681221 4885945916153848 63 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 3 168649027561 78805579292804 31 NB :=
  (chkN_sound [(2, 10287590681221, 4885945916153848, 63)] (sk_cons near352 sk_nil) 3 168649027561 78805579292804 31 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 3 6216551551 2895268125568 33 NB :=
  (chkN_sound [] sk_nil 3 6216551551 2895268125568 33 NB (by decide +kernel) rfl (by decide))

private theorem near355 : Good 3 192713098081 89843789021532 33 NB :=
  (chkN_sound [] sk_nil 3 192713098081 89843789021532 33 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 3 7419755077 3438130899112 39 NB :=
  (chkN_sound [] sk_nil 3 7419755077 3438130899112 39 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 3 10157644700413 4710239331783440 39 NB :=
  (chkN_sound [] sk_nil 3 10157644700413 4710239331783440 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near358 : Good 4 200533921 90477128924 19 NB :=
  (good_split (chkN_sound [(3, 3810144499, 1809542578480, 21), (3, 72392745481, 34471786120044, 21), (3, 1375462164139, 655054413409760, 21), (3, 4612280183, 2171451094176, 25), (3, 5815483709, 2714313867720, 31), (3, 168649027561, 78805579292804, 31), (3, 6216551551, 2895268125568, 33), (3, 192713098081, 89843789021532, 33), (3, 7419755077, 3438130899112, 39), (3, 10157644700413, 4710239331783440, 39)] (sk_cons near341 (sk_cons near342 (sk_cons near343 (sk_cons near350 (sk_cons near351 (sk_cons near353 (sk_cons near354 (sk_cons near355 (sk_cons near356 (sk_cons near357 sk_nil)))))))))) 4 200533921 90477128924 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 200533921 90477128924 39 NB (by decide +kernel) rfl (by decide)))

private theorem near359 : Good 2 113416571301733 54387649911271040 105 NB :=
  (chkN_sound [] sk_nil 2 113416571301733 54387649911271040 105 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 120023361862999 57525398944613600 111 NB :=
  (chkN_sound [] sk_nil 2 120023361862999 57525398944613600 111 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 3 1101131760211 522958172223760 21 NB :=
  (chkN_sound [(2, 113416571301733, 54387649911271040, 105), (2, 120023361862999, 57525398944613600, 111)] (sk_cons near359 (sk_cons near360 sk_nil)) 3 1101131760211 522958172223760 21 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 3 1332948972887 627549806668512 25 NB :=
  (chkN_sound [] sk_nil 3 1332948972887 627549806668512 25 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 4 57954303169 26147908611188 19 NB :=
  (chkN_sound [(3, 1101131760211, 522958172223760, 21), (3, 1332948972887, 627549806668512, 25)] (sk_cons near361 (sk_cons near362 sk_nil)) 4 57954303169 26147908611188 19 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 4 16748793615841 7556745606985484 19 NB :=
  (chkN_sound [] sk_nil 4 16748793615841 7556745606985484 19 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 3 4084924543 1908495816864 31 NB :=
  (chkN_sound [] sk_nil 3 4084924543 1908495816864 31 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 3 150573913 70116953088 33 NB :=
  (chkN_sound [] sk_nil 3 150573913 70116953088 33 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 3 179717251 83263881792 39 NB :=
  (chkN_sound [] sk_nil 3 179717251 83263881792 39 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 3 246032916619 114071518055040 39 NB :=
  (chkN_sound [] sk_nil 3 246032916619 114071518055040 39 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 3 13725351321703 6346471672151520 43 NB :=
  (chkN_sound [] sk_nil 3 13725351321703 6346471672151520 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near370 : Good 4 4857223 2191154784 19 NB :=
  (good_split (chkN_sound [(3, 4084924543, 1908495816864, 31), (3, 150573913, 70116953088, 33), (3, 179717251, 83263881792, 39), (3, 246032916619, 114071518055040, 39), (3, 13725351321703, 6346471672151520, 43)] (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 (sk_cons near369 sk_nil))))) 4 4857223 2191154784 19 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 4857223 2191154784 43 NB (by decide +kernel) rfl (by decide)))

private theorem near371 : Good 4 1403737447 633372204192 19 NB :=
  (chkN_sound [] sk_nil 4 1403737447 633372204192 19 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 4 405680122183 183044695483104 19 NB :=
  (chkN_sound [] sk_nil 4 405680122183 183044695483104 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near373 : Good 2 27778458337 13497611807680 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 27778458337 13497611807680 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27778458337 13497611807680 1765 3485 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27778458337 13497611807680 3485 5071 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27778458337 13497611807680 5071 5807 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27778458337 13497611807680 5807 6531 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27778458337 13497611807680 6531 7279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27778458337 13497611807680 7279 8013 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27778458337 13497611807680 8013 8761 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 27778458337 13497611807680 8761 9483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 27778458337 13497611807680 9483 NB (by decide +kernel) rfl (by decide)))))))))))

private theorem near374 : Good 2 30362500973 14724667426560 49 NB :=
  (chkN_sound [] sk_nil 2 30362500973 14724667426560 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near375 : Good 2 1427037545731 692366132953040 49 NB :=
  (good_split (chkN_sound [] sk_nil 2 1427037545731 692366132953040 49 1109 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 1427037545731 692366132953040 1109 NB (by decide +kernel) rfl (by decide)))

private theorem near376 : Good 2 39406650199 19019362092640 63 NB :=
  (chkN_sound [] sk_nil 2 39406650199 19019362092640 63 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 3256539732019 1568483844833360 73 NB :=
  (chkN_sound [] sk_nil 2 3256539732019 1568483844833360 73 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 47158778107 22700528949280 75 NB :=
  (chkN_sound [] sk_nil 2 47158778107 22700528949280 75 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 3442590801811 1657445377202160 75 NB :=
  (chkN_sound [] sk_nil 2 3442590801811 1657445377202160 75 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 51034842061 24541112377600 81 NB :=
  (chkN_sound [] sk_nil 2 51034842061 24541112377600 81 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 2 318508449302701 153185623460979200 81 NB :=
  (chkN_sound [] sk_nil 2 318508449302701 153185623460979200 81 NB (by decide +kernel) rfl (by decide))

private theorem near382 : Good 2 5117050429939 2457485640711920 91 NB :=
  (chkN_sound [] sk_nil 2 5117050429939 2457485640711920 91 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near383 : Good 3 646010659 306763904720 21 NB :=
  (good_split (chkN_sound [(2, 27778458337, 13497611807680, 45), (2, 30362500973, 14724667426560, 49), (2, 1427037545731, 692366132953040, 49), (2, 39406650199, 19019362092640, 63), (2, 3256539732019, 1568483844833360, 73), (2, 47158778107, 22700528949280, 75), (2, 3442590801811, 1657445377202160, 75), (2, 51034842061, 24541112377600, 81), (2, 318508449302701, 153185623460979200, 81), (2, 5117050429939, 2457485640711920, 91)] (sk_cons near373 (sk_cons near374 (sk_cons near375 (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 (sk_cons near381 (sk_cons near382 sk_nil)))))))))) 3 646010659 306763904720 21 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 646010659 306763904720 91 NB (by decide +kernel) rfl (by decide)))

private theorem near384 : Good 2 969661999159 467508190793280 81 NB :=
  (chkN_sound [] sk_nil 2 969661999159 467508190793280 81 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 125209139916721 60209211121789548 103 NB :=
  (chkN_sound [] sk_nil 2 125209139916721 60209211121789548 103 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 1264242859663 607760648031264 105 NB :=
  (chkN_sound [] sk_nil 2 1264242859663 607760648031264 105 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 1337888074789 642823762340760 111 NB :=
  (chkN_sound [] sk_nil 2 1337888074789 642823762340760 111 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 156729291990649 75286350274872828 115 NB :=
  (chkN_sound [] sk_nil 2 156729291990649 75286350274872828 115 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near389 : Good 3 12274202521 5843852384916 21 NB :=
  (good_split (chkN_sound [(2, 969661999159, 467508190793280, 81), (2, 125209139916721, 60209211121789548, 103), (2, 1264242859663, 607760648031264, 105), (2, 1337888074789, 642823762340760, 111), (2, 156729291990649, 75286350274872828, 115)] (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 sk_nil))))) 3 12274202521 5843852384916 21 127 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12274202521 5843852384916 127 NB (by decide +kernel) rfl (by decide)))

private theorem near390 : Good 2 17024318896627 8217591479639360 75 NB :=
  (chkN_sound [] sk_nil 2 17024318896627 8217591479639360 75 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 18423577984021 8883882680691200 81 NB :=
  (chkN_sound [] sk_nil 2 18423577984021 8883882680691200 81 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 24020614333597 11549047484898560 105 NB :=
  (chkN_sound [] sk_nil 2 24020614333597 11549047484898560 105 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 25419873420991 12215338685950400 111 NB :=
  (chkN_sound [] sk_nil 2 25419873420991 12215338685950400 111 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 31949749162163 15324697624192320 139 NB :=
  (chkN_sound [] sk_nil 2 31949749162163 15324697624192320 139 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 3 233209847899 111048533508640 21 NB :=
  (chkN_sound [(2, 17024318896627, 8217591479639360, 75), (2, 18423577984021, 8883882680691200, 81), (2, 24020614333597, 11549047484898560, 105), (2, 25419873420991, 12215338685950400, 111), (2, 31949749162163, 15324697624192320, 139)] (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 sk_nil))))) 3 233209847899 111048533508640 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near396 : Good 2 24242399993 11779733941248 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 24242399993 11779733941248 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24242399993 11779733941248 1753 3473 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24242399993 11779733941248 3473 5193 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24242399993 11779733941248 5193 6373 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24242399993 11779733941248 6373 7329 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24242399993 11779733941248 7329 8301 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24242399993 11779733941248 8301 9261 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24242399993 11779733941248 9261 10191 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 24242399993 11779733941248 10191 11163 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 24242399993 11779733941248 11163 NB (by decide +kernel) rfl (by decide)))))))))))

private theorem near397 : Good 2 62175499878821 29964698213049600 45 NB :=
  (chkN_sound [] sk_nil 2 62175499878821 29964698213049600 45 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 2 1727466502727 830839359543648 49 NB :=
  (chkN_sound [] sk_nil 2 1727466502727 830839359543648 49 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 2 2722186915343 1303501183936224 61 NB :=
  (chkN_sound [] sk_nil 2 2722186915343 1303501183936224 61 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 2 47702787083 22823234511168 63 NB :=
  (chkN_sound [] sk_nil 2 47702787083 22823234511168 63 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 2 177502070735843 84948078850567296 63 NB :=
  (chkN_sound [] sk_nil 2 177502070735843 84948078850567296 63 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 2 3942127044023 1882180613800032 73 NB :=
  (chkN_sound [] sk_nil 2 3942127044023 1882180613800032 73 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 2 57086941919 27240634739136 75 NB :=
  (chkN_sound [] sk_nil 2 57086941919 27240634739136 75 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 2 61779019337 29449334853120 81 NB :=
  (chkN_sound [] sk_nil 2 61779019337 29449334853120 81 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 2 385562859682217 183822748153175040 81 NB :=
  (chkN_sound [] sk_nil 2 385562859682217 183822748153175040 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near406 : Good 3 782012903 368116685664 25 NB :=
  (good_split (chkN_sound [(2, 24242399993, 11779733941248, 33), (2, 62175499878821, 29964698213049600, 45), (2, 1727466502727, 830839359543648, 49), (2, 2722186915343, 1303501183936224, 61), (2, 47702787083, 22823234511168, 63), (2, 177502070735843, 84948078850567296, 63), (2, 3942127044023, 1882180613800032, 73), (2, 57086941919, 27240634739136, 75), (2, 61779019337, 29449334853120, 81), (2, 385562859682217, 183822748153175040, 81)] (sk_cons near396 (sk_cons near397 (sk_cons near398 (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 sk_nil)))))))))) 3 782012903 368116685664 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 782012903 368116685664 81 NB (by decide +kernel) rfl (by decide)))

private theorem near407 : Good 3 413684825687 195101843401920 25 NB :=
  (chkN_sound [] sk_nil 3 413684825687 195101843401920 25 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 3 1054017391 490822247552 33 NB :=
  (chkN_sound [] sk_nil 3 1054017391 490822247552 33 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 3 1258020757 582851418968 39 NB :=
  (chkN_sound [] sk_nil 3 1258020757 582851418968 39 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 3 1722230416333 798506443986160 39 NB :=
  (chkN_sound [] sk_nil 3 1722230416333 798506443986160 39 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 3 57154943041 26427710391628 43 NB :=
  (chkN_sound [] sk_nil 3 57154943041 26427710391628 43 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 3 1462024123 674880590384 45 NB :=
  (chkN_sound [] sk_nil 3 1462024123 674880590384 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near413 : Good 4 34000561 15338195236 19 NB :=
  (good_split (chkN_sound [(3, 646010659, 306763904720, 21), (3, 12274202521, 5843852384916, 21), (3, 233209847899, 111048533508640, 21), (3, 782012903, 368116685664, 25), (3, 413684825687, 195101843401920, 25), (3, 1054017391, 490822247552, 33), (3, 1258020757, 582851418968, 39), (3, 1722230416333, 798506443986160, 39), (3, 57154943041, 26427710391628, 43), (3, 1462024123, 674880590384, 45)] (sk_cons near383 (sk_cons near389 (sk_cons near395 (sk_cons near406 (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 sk_nil)))))))))) 4 34000561 15338195236 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 34000561 15338195236 45 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near414 : Good 3 186697080451 88672754621360 21 NB :=
  (good_split (chkN_sound [] sk_nil 3 186697080451 88672754621360 21 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 186697080451 88672754621360 63 NB (by decide +kernel) rfl (by decide)))

private theorem near415 : Good 3 226001728967 106407305545632 25 NB :=
  (chkN_sound [] sk_nil 3 226001728967 106407305545632 25 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 3 422524971547 195080060166992 45 NB :=
  (chkN_sound [] sk_nil 3 422524971547 195080060166992 45 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 4 9826162129 4433637731068 19 NB :=
  (chkN_sound [(3, 186697080451, 88672754621360, 21), (3, 226001728967, 106407305545632, 25), (3, 422524971547, 195080060166992, 45)] (sk_cons near414 (sk_cons near415 (sk_cons near416 sk_nil))) 4 9826162129 4433637731068 19 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 4 2839760855281 1281322203586516 19 NB :=
  (chkN_sound [] sk_nil 4 2839760855281 1281322203586516 19 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near419 : Good 2 194449208359 94483380992000 45 NB :=
  (good_split (chkN_sound [] sk_nil 2 194449208359 94483380992000 45 1765 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 194449208359 94483380992000 1765 3485 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 194449208359 94483380992000 3485 NB (by decide +kernel) rfl (by decide))))

private theorem near420 : Good 2 212537506811 103072779264000 49 NB :=
  (chkN_sound [] sk_nil 2 212537506811 103072779264000 49 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 275846551393 133135673216000 63 NB :=
  (chkN_sound [] sk_nil 2 275846551393 133135673216000 63 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 2 16826639634973 8123423415744000 63 NB :=
  (chkN_sound [] sk_nil 2 16826639634973 8123423415744000 63 NB (by decide +kernel) rfl (by decide))

private theorem near423 : Good 2 22795778124133 10979398341184000 73 NB :=
  (chkN_sound [] sk_nil 2 22795778124133 10979398341184000 73 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 330111446749 158903868032000 75 NB :=
  (chkN_sound [] sk_nil 2 330111446749 158903868032000 75 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 24098135612677 11602129715904000 75 NB :=
  (chkN_sound [] sk_nil 2 24098135612677 11602129715904000 75 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 357243894427 171787965440000 81 NB :=
  (chkN_sound [] sk_nil 2 357243894427 171787965440000 81 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 35819353009573 17202417389248000 91 NB :=
  (chkN_sound [] sk_nil 2 35819353009573 17202417389248000 91 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 42548200033717 20414852342976000 99 NB :=
  (chkN_sound [] sk_nil 2 42548200033717 20414852342976000 99 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near429 : Good 3 4522074613 2147349568000 21 NB :=
  (good_split (chkN_sound [(2, 194449208359, 94483380992000, 45), (2, 212537506811, 103072779264000, 49), (2, 275846551393, 133135673216000, 63), (2, 16826639634973, 8123423415744000, 63), (2, 22795778124133, 10979398341184000, 73), (2, 330111446749, 158903868032000, 75), (2, 24098135612677, 11602129715904000, 75), (2, 357243894427, 171787965440000, 81), (2, 35819353009573, 17202417389248000, 91), (2, 42548200033717, 20414852342976000, 99)] (sk_cons near419 (sk_cons near420 (sk_cons near421 (sk_cons near422 (sk_cons near423 (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 sk_nil)))))))))) 3 4522074613 2147349568000 21 99 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 4522074613 2147349568000 99 NB (by decide +kernel) rfl (by decide)))

private theorem near430 : Good 3 85919417647 40907009270400 21 NB :=
  (chkN_sound [] sk_nil 3 85919417647 40907009270400 21 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 3 1632468935293 777340543616000 21 NB :=
  (chkN_sound [] sk_nil 3 1632468935293 777340543616000 21 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near432 : Good 2 169696799951 82458223411200 33 NB :=
  (good_split (chkN_sound [] sk_nil 2 169696799951 82458223411200 33 1753 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 169696799951 82458223411200 1753 3473 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 169696799951 82458223411200 3473 NB (by decide +kernel) rfl (by decide))))

private theorem near433 : Good 2 333919509581 159762807859200 63 NB :=
  (chkN_sound [] sk_nil 2 333919509581 159762807859200 63 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 27594889308161 13175278009420800 73 NB :=
  (chkN_sound [] sk_nil 2 27594889308161 13175278009420800 73 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 399608593433 190684641638400 75 NB :=
  (chkN_sound [] sk_nil 2 399608593433 190684641638400 75 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 432453135359 206145558528000 81 NB :=
  (chkN_sound [] sk_nil 2 432453135359 206145558528000 81 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 37711008221369 17968162245196800 85 NB :=
  (chkN_sound [] sk_nil 2 37711008221369 17968162245196800 85 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near438 : Good 3 5474090321 2576819481600 25 NB :=
  (good_split (chkN_sound [(2, 169696799951, 82458223411200, 33), (2, 333919509581, 159762807859200, 63), (2, 27594889308161, 13175278009420800, 73), (2, 399608593433, 190684641638400, 75), (2, 432453135359, 206145558528000, 81), (2, 37711008221369, 17968162245196800, 85)] (sk_cons near432 (sk_cons near433 (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 sk_nil)))))) 3 5474090321 2576819481600 25 89 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5474090321 2576819481600 89 NB (by decide +kernel) rfl (by decide)))

private theorem near439 : Good 3 6902113883 3221024352000 31 NB :=
  (chkN_sound [] sk_nil 3 6902113883 3221024352000 31 NB (by decide +kernel) rfl (by decide))

private theorem near440 : Good 3 200161302607 93517073686400 31 NB :=
  (chkN_sound [] sk_nil 3 200161302607 93517073686400 31 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 3 7378121737 3435759308800 33 NB :=
  (chkN_sound [] sk_nil 3 7378121737 3435759308800 33 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 3 228721773847 106615906051200 33 NB :=
  (chkN_sound [] sk_nil 3 228721773847 106615906051200 33 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 3 8806145299 4079964179200 39 NB :=
  (chkN_sound [] sk_nil 3 8806145299 4079964179200 39 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 3 12055612914331 5589550925504000 39 NB :=
  (chkN_sound [] sk_nil 3 12055612914331 5589550925504000 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near445 : Good 4 238003927 107367478400 19 NB :=
  (good_split (chkN_sound [(3, 4522074613, 2147349568000, 21), (3, 85919417647, 40907009270400, 21), (3, 1632468935293, 777340543616000, 21), (3, 5474090321, 2576819481600, 25), (3, 6902113883, 3221024352000, 31), (3, 200161302607, 93517073686400, 31), (3, 7378121737, 3435759308800, 33), (3, 228721773847, 106615906051200, 33), (3, 8806145299, 4079964179200, 39), (3, 12055612914331, 5589550925504000, 39)] (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near438 (sk_cons near439 (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 sk_nil)))))))))) 4 238003927 107367478400 19 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 238003927 107367478400 39 NB (by decide +kernel) rfl (by decide)))

private theorem near446 : Good 3 1306879563157 620709928384000 21 NB :=
  (chkN_sound [] sk_nil 3 1306879563157 620709928384000 21 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 3 2132277181993 993135885414400 33 NB :=
  (chkN_sound [] sk_nil 3 2132277181993 993135885414400 33 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 3 2544975991411 1179348863929600 39 NB :=
  (chkN_sound [] sk_nil 3 2544975991411 1179348863929600 39 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 4 68783134903 31035496419200 19 NB :=
  (chkN_sound [(3, 1306879563157, 620709928384000, 21), (3, 2132277181993, 993135885414400, 33), (3, 2544975991411, 1179348863929600, 39)] (sk_cons near446 (sk_cons near447 (sk_cons near448 sk_nil))) 4 68783134903 31035496419200 19 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 4 19878325986967 8969264760310400 19 NB :=
  (chkN_sound [] sk_nil 4 19878325986967 8969264760310400 19 NB (by decide +kernel) rfl (by decide))

private theorem near451 : Good 2 13073317706183 6313208802700800 61 NB :=
  (chkN_sound [] sk_nil 2 13073317706183 6313208802700800 61 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 13516481018257 6523649096124160 63 NB :=
  (chkN_sound [] sk_nil 2 13516481018257 6523649096124160 63 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 17504950826923 8417611736934400 81 NB :=
  (chkN_sound [] sk_nil 2 17504950826923 8417611736934400 81 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 22822910571811 10942895258014720 105 NB :=
  (chkN_sound [] sk_nil 2 22822910571811 10942895258014720 105 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near455 : Good 3 221581656037 105220146711680 21 NB :=
  (good_split (chkN_sound [(2, 13073317706183, 6313208802700800, 61), (2, 13516481018257, 6523649096124160, 63), (2, 17504950826923, 8417611736934400, 81), (2, 22822910571811, 10942895258014720, 105)] (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 sk_nil)))) 3 221581656037 105220146711680 21 105 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 221581656037 105220146711680 105 NB (by decide +kernel) rfl (by decide)))

private theorem near456 : Good 2 19580821078217 9343549027997184 75 NB :=
  (chkN_sound [] sk_nil 2 19580821078217 9343549027997184 75 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 21190203632591 10101134084321280 81 NB :=
  (chkN_sound [] sk_nil 2 21190203632591 10101134084321280 81 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 3 268230425729 126264176054016 25 NB :=
  (chkN_sound [(2, 19580821078217, 9343549027997184, 75), (2, 21190203632591, 10101134084321280, 81)] (sk_cons near456 (sk_cons near457 sk_nil)) 3 268230425729 126264176054016 25 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 3 361527965113 168352234738688 33 NB :=
  (chkN_sound [] sk_nil 3 361527965113 168352234738688 33 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 3 431501119651 199918278752192 39 NB :=
  (chkN_sound [] sk_nil 3 431501119651 199918278752192 39 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 3 19604145463063 9064715639211232 43 NB :=
  (chkN_sound [] sk_nil 3 19604145463063 9064715639211232 43 NB (by decide +kernel) rfl (by decide))

private theorem near462 : Good 3 501474274189 231484322765696 45 NB :=
  (chkN_sound [] sk_nil 3 501474274189 231484322765696 45 NB (by decide +kernel) rfl (by decide))

private theorem near463 : Good 3 21563393790127 9959086886260512 45 NB :=
  (chkN_sound [] sk_nil 3 21563393790127 9959086886260512 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near464 : Good 4 11662192423 5261007335584 19 NB :=
  (good_split (chkN_sound [(3, 221581656037, 105220146711680, 21), (3, 268230425729, 126264176054016, 25), (3, 361527965113, 168352234738688, 33), (3, 431501119651, 199918278752192, 39), (3, 19604145463063, 9064715639211232, 43), (3, 501474274189, 231484322765696, 45), (3, 21563393790127, 9959086886260512, 45)] (sk_cons near455 (sk_cons near458 (sk_cons near459 (sk_cons near460 (sk_cons near461 (sk_cons near462 (sk_cons near463 sk_nil))))))) 4 11662192423 5261007335584 19 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 11662192423 5261007335584 45 NB (by decide +kernel) rfl (by decide)))

private theorem near465 : Good 4 3370373610247 1520739582954592 19 NB :=
  (chkN_sound [] sk_nil 4 3370373610247 1520739582954592 19 NB (by decide +kernel) rfl (by decide))

private theorem near466 : Good 3 1551071592259 736541029216720 21 NB :=
  (chkN_sound [] sk_nil 3 1551071592259 736541029216720 21 NB (by decide +kernel) rfl (by decide))

private theorem near467 : Good 3 1877612980103 883849235060064 25 NB :=
  (chkN_sound [] sk_nil 3 1877612980103 883849235060064 25 NB (by decide +kernel) rfl (by decide))

private theorem near468 : Good 4 81635346961 36827051460836 19 NB :=
  (chkN_sound [(3, 1551071592259, 736541029216720, 21), (3, 1877612980103, 883849235060064, 25)] (sk_cons near466 (sk_cons near467 sk_nil)) 4 81635346961 36827051460836 19 NB (by decide +kernel) rfl (by decide))

private theorem near469 : Good 4 23592615271729 10645177112983868 19 NB :=
  (chkN_sound [] sk_nil 4 23592615271729 10645177112983868 19 NB (by decide +kernel) rfl (by decide))

private theorem near470 : Good 4 571447428727 257789360337600 19 NB :=
  (chkN_sound [] sk_nil 4 571447428727 257789360337600 19 NB (by decide +kernel) rfl (by decide))

private theorem near471 : Good 4 4000132001089 1804525522474948 19 NB :=
  (chkN_sound [] sk_nil 4 4000132001089 1804525522474948 19 NB (by decide +kernel) rfl (by decide))

private theorem near472 : Good 4 28000924007623 12631678657436384 19 NB :=
  (chkN_sound [] sk_nil 4 28000924007623 12631678657436384 19 NB (by decide +kernel) rfl (by decide))

private theorem near473 : Good 2 4465402781 2151432192000 33 NB :=
  (chkN_sound [] sk_nil 2 4465402781 2151432192000 33 NB (by decide +kernel) rfl (by decide))

private theorem near474 : Good 2 138427486211 66694467840000 33 NB :=
  (chkN_sound [] sk_nil 2 138427486211 66694467840000 33 NB (by decide +kernel) rfl (by decide))

private theorem near475 : Good 2 133028814248771 64093385830656000 33 NB :=
  (chkN_sound [] sk_nil 2 133028814248771 64093385830656000 33 NB (by decide +kernel) rfl (by decide))

private theorem near476 : Good 2 280919866451 134619733248000 39 NB :=
  (chkN_sound [] sk_nil 2 280919866451 134619733248000 39 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 384579297171419 184294417472256000 39 NB :=
  (chkN_sound [] sk_nil 2 384579297171419 184294417472256000 39 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 251966771 120417024000 43 NB :=
  (chkN_sound [] sk_nil 2 251966771 120417024000 43 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 423556142051 202423952640000 43 NB :=
  (chkN_sound [] sk_nil 2 423556142051 202423952640000 43 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 711997874787731 340274667323136000 43 NB :=
  (chkN_sound [] sk_nil 2 711997874787731 340274667323136000 43 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 6445313 3075072000 45 NB :=
  (chkN_sound [] sk_nil 2 6445313 3075072000 45 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 11917383737 5688883200000 45 NB :=
  (chkN_sound [] sk_nil 2 11917383737 5688883200000 45 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 512447500691 244622047488000 45 NB :=
  (chkN_sound [] sk_nil 2 512447500691 244622047488000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near484 : Good 3 149891 69888000 25 NB :=
  (good_split (chkN_sound [(2, 4465402781, 2151432192000, 33), (2, 138427486211, 66694467840000, 33), (2, 133028814248771, 64093385830656000, 33), (2, 280919866451, 134619733248000, 39), (2, 384579297171419, 184294417472256000, 39), (2, 251966771, 120417024000, 43), (2, 423556142051, 202423952640000, 43), (2, 711997874787731, 340274667323136000, 43), (2, 6445313, 3075072000, 45), (2, 11917383737, 5688883200000, 45), (2, 512447500691, 244622047488000, 45)] (sk_cons near473 (sk_cons near474 (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 (sk_cons near483 sk_nil))))))))))) 3 149891 69888000 25 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 149891 69888000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near485 : Good 2 73228140205619 35348067955200000 33 NB :=
  (chkN_sound [] sk_nil 2 73228140205619 35348067955200000 33 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 148606609352579 71348458621440000 39 NB :=
  (chkN_sound [] sk_nil 2 148606609352579 71348458621440000 39 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 399712680899 189388792320000 73 NB :=
  (chkN_sound [] sk_nil 2 399712680899 189388792320000 73 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near488 : Good 3 79292339 37040640000 25 NB :=
  (good_split (chkN_sound [(2, 73228140205619, 35348067955200000, 33), (2, 148606609352579, 71348458621440000, 39)] (sk_cons near485 (sk_cons near486 sk_nil)) 3 79292339 37040640000 25 41 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 399712680899, 189388792320000, 73)] (sk_cons near487 sk_nil) 3 79292339 37040640000 41 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 79292339 37040640000 75 NB (by decide +kernel) rfl (by decide))))

private theorem near489 : Good 2 56535437707 27262004224000 33 NB :=
  (chkN_sound [] sk_nil 2 56535437707 27262004224000 33 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 1752598568917 845974068576000 33 NB :=
  (chkN_sound [] sk_nil 2 1752598568917 845974068576000 33 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 2 54330555636427 26226048063488000 33 NB :=
  (chkN_sound [] sk_nil 2 54330555636427 26226048063488000 33 NB (by decide +kernel) rfl (by decide))

private theorem near492 : Good 2 3065679702757 1467888539936000 43 NB :=
  (chkN_sound [] sk_nil 2 3065679702757 1467888539936000 43 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 78420123271 37485255808000 45 NB :=
  (chkN_sound [] sk_nil 2 78420123271 37485255808000 45 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 3372065300653 1612717937376000 45 NB :=
  (chkN_sound [] sk_nil 2 3372065300653 1612717937376000 45 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 144998807928079 69347723244800000 45 NB :=
  (chkN_sound [] sk_nil 2 144998807928079 69347723244800000 45 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 85715018459 40893006336000 49 NB :=
  (chkN_sound [] sk_nil 2 85715018459 40893006336000 49 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 4028605867573 1922823235424000 49 NB :=
  (chkN_sound [] sk_nil 2 4028605867573 1922823235424000 49 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 189344475775931 90373544002560000 49 NB :=
  (chkN_sound [] sk_nil 2 189344475775931 90373544002560000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near499 : Good 3 1823723797 851937632000 25 NB :=
  (good_split (chkN_sound [(2, 56535437707, 27262004224000, 33), (2, 1752598568917, 845974068576000, 33), (2, 54330555636427, 26226048063488000, 33), (2, 3065679702757, 1467888539936000, 43), (2, 78420123271, 37485255808000, 45), (2, 3372065300653, 1612717937376000, 45), (2, 144998807928079, 69347723244800000, 45), (2, 85715018459, 40893006336000, 49), (2, 4028605867573, 1922823235424000, 49), (2, 189344475775931, 90373544002560000, 49)] (sk_cons near489 (sk_cons near490 (sk_cons near491 (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 sk_nil)))))))))) 3 1823723797 851937632000 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1823723797 851937632000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near500 : Good 3 964749888613 450675077216000 25 NB :=
  (chkN_sound [] sk_nil 3 964749888613 450675077216000 25 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 8126699 3843840000 45 NB :=
  (chkN_sound [] sk_nil 2 8126699 3843840000 45 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 15026266451 7111104000000 45 NB :=
  (chkN_sound [] sk_nil 2 15026266451 7111104000000 45 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 646129457393 305777559360000 45 NB :=
  (chkN_sound [] sk_nil 2 646129457393 305777559360000 45 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 417485537 197171520000 49 NB :=
  (chkN_sound [] sk_nil 2 417485537 197171520000 49 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 922225551233 435556080960000 49 NB :=
  (chkN_sound [] sk_nil 2 922225551233 435556080960000 49 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 1491245675633 702568426560000 55 NB :=
  (chkN_sound [] sk_nil 2 1491245675633 702568426560000 55 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 657884633 309341760000 61 NB :=
  (chkN_sound [] sk_nil 2 657884633 309341760000 61 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 3 188993 87360000 31 NB :=
  (chkN_sound [(2, 8126699, 3843840000, 45), (2, 15026266451, 7111104000000, 45), (2, 646129457393, 305777559360000, 45), (2, 417485537, 197171520000, 49), (2, 922225551233, 435556080960000, 49), (2, 1491245675633, 702568426560000, 55), (2, 657884633, 309341760000, 61)] (sk_cons near501 (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 sk_nil))))))) 3 188993 87360000 31 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near509 : Good 3 5480797 2536352000 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 5480797 2536352000 31 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 5480797 2536352000 43 NB (by decide +kernel) rfl (by decide)))

private theorem near510 : Good 3 158943113 73557120000 31 NB :=
  (chkN_sound [] sk_nil 3 158943113 73557120000 31 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 3 4609350277 2133159392000 31 NB :=
  (chkN_sound [] sk_nil 3 4609350277 2133159392000 31 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 3 202027 93184000 33 NB :=
  (chkN_sound [] sk_nil 3 202027 93184000 33 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 3 6018586357 2778936160000 33 NB :=
  (chkN_sound [] sk_nil 3 6018586357 2778936160000 33 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 3 5783861489077 2670557742944000 33 NB :=
  (chkN_sound [] sk_nil 3 5783861489077 2670557742944000 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near515 : Good 4 6517 2912000 21 NB :=
  (good_split (chkN_sound [(3, 149891, 69888000, 25), (3, 79292339, 37040640000, 25), (3, 1823723797, 851937632000, 25), (3, 964749888613, 450675077216000, 25), (3, 188993, 87360000, 31), (3, 5480797, 2536352000, 31), (3, 158943113, 73557120000, 31), (3, 4609350277, 2133159392000, 31), (3, 202027, 93184000, 33), (3, 6018586357, 2778936160000, 33), (3, 5783861489077, 2670557742944000, 33)] (sk_cons near484 (sk_cons near488 (sk_cons near499 (sk_cons near500 (sk_cons near508 (sk_cons near509 (sk_cons near510 (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 sk_nil))))))))))) 4 6517 2912000 21 33 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 6517 2912000 33 NB (by decide +kernel) rfl (by decide)))

private theorem near516 : Good 2 174674441552863 82980982991524800 73 NB :=
  (chkN_sound [] sk_nil 2 174674441552863 82980982991524800 73 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 2737409419297 1298352951168000 81 NB :=
  (chkN_sound [] sk_nil 2 2737409419297 1298352951168000 81 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near518 : Good 3 34650752143 16229411889600 25 NB :=
  (good_split (chkN_sound [(2, 174674441552863, 82980982991524800, 73), (2, 2737409419297, 1298352951168000, 81)] (sk_cons near516 (sk_cons near517 sk_nil)) 3 34650752143 16229411889600 25 81 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 34650752143 16229411889600 81 NB (by decide +kernel) rfl (by decide)))

private theorem near519 : Good 3 104135143 48317505600 31 NB :=
  (chkN_sound [] sk_nil 3 104135143 48317505600 31 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 3 3838513 1775155200 33 NB :=
  (chkN_sound [] sk_nil 3 3838513 1775155200 33 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 3 9844795261 4515551040000 45 NB :=
  (chkN_sound [] sk_nil 3 9844795261 4515551040000 45 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 3 423326196223 194168750193600 45 NB :=
  (chkN_sound [] sk_nil 3 423326196223 194168750193600 45 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 4 123823 55473600 21 NB :=
  (chkN_sound [(3, 34650752143, 16229411889600, 25), (3, 104135143, 48317505600, 31), (3, 3838513, 1775155200, 33), (3, 9844795261, 4515551040000, 45), (3, 423326196223, 194168750193600, 45)] (sk_cons near518 (sk_cons near519 (sk_cons near520 (sk_cons near521 (sk_cons near522 sk_nil))))) 4 123823 55473600 21 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 1612010403941 778818453504000 33 NB :=
  (chkN_sound [] sk_nil 2 1612010403941 778818453504000 33 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 49972322522171 24143397358080000 33 NB :=
  (chkN_sound [] sk_nil 2 49972322522171 24143397358080000 33 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 101412071788811 48732343435776000 39 NB :=
  (chkN_sound [] sk_nil 2 101412071788811 48732343435776000 39 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 90960004331 43590962688000 43 NB :=
  (chkN_sound [] sk_nil 2 90960004331 43590962688000 43 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 152903767280411 73277470855680000 43 NB :=
  (chkN_sound [] sk_nil 2 152903767280411 73277470855680000 43 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 2326757993 1113176064000 45 NB :=
  (chkN_sound [] sk_nil 2 2326757993 1113176064000 45 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 4302175529057 2059375718400000 45 NB :=
  (chkN_sound [] sk_nil 2 4302175529057 2059375718400000 45 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 2 184993547749451 88553181190656000 45 NB :=
  (chkN_sound [] sk_nil 2 184993547749451 88553181190656000 45 NB (by decide +kernel) rfl (by decide))

private theorem near532 : Good 2 119530428059 57100872192000 49 NB :=
  (chkN_sound [] sk_nil 2 119530428059 57100872192000 49 NB (by decide +kernel) rfl (by decide))

private theorem near533 : Good 2 264042715582331 126137041046016000 49 NB :=
  (chkN_sound [] sk_nil 2 264042715582331 126137041046016000 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near534 : Good 3 54110651 25299456000 25 NB :=
  (good_split (chkN_sound [(2, 1612010403941, 778818453504000, 33), (2, 49972322522171, 24143397358080000, 33), (2, 101412071788811, 48732343435776000, 39), (2, 90960004331, 43590962688000, 43), (2, 152903767280411, 73277470855680000, 43), (2, 2326757993, 1113176064000, 45), (2, 4302175529057, 2059375718400000, 45), (2, 184993547749451, 88553181190656000, 45), (2, 119530428059, 57100872192000, 49), (2, 264042715582331, 126137041046016000, 49)] (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 (sk_cons near531 (sk_cons near532 (sk_cons near533 sk_nil)))))))))) 3 54110651 25299456000 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 54110651 25299456000 49 NB (by decide +kernel) rfl (by decide)))

private theorem near535 : Good 2 1917843803393 911792394240000 69 NB :=
  (chkN_sound [] sk_nil 2 1917843803393 911792394240000 69 NB (by decide +kernel) rfl (by decide))

private theorem near536 : Good 2 144296277804539 68558742819840000 73 NB :=
  (chkN_sound [] sk_nil 2 144296277804539 68558742819840000 73 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 2089591009667 992244664320000 75 NB :=
  (chkN_sound [] sk_nil 2 2089591009667 992244664320000 75 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 3 28624534379 13408711680000 25 NB :=
  (chkN_sound [(2, 1917843803393, 911792394240000, 69), (2, 144296277804539, 68558742819840000, 73), (2, 2089591009667, 992244664320000, 75)] (sk_cons near535 (sk_cons near536 (sk_cons near537 sk_nil))) 3 28624534379 13408711680000 25 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 38843493152303 18504085367040000 61 NB :=
  (chkN_sound [] sk_nil 2 38843493152303 18504085367040000 61 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 40160221733737 19120888212608000 63 NB :=
  (chkN_sound [] sk_nil 2 40160221733737 19120888212608000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near541 : Good 3 658364290717 308401422784000 25 NB :=
  (good_split (chkN_sound [(2, 38843493152303, 18504085367040000, 61), (2, 40160221733737, 19120888212608000, 63)] (sk_cons near539 (sk_cons near540 sk_nil)) 3 658364290717 308401422784000 25 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 658364290717 308401422784000 71 NB (by decide +kernel) rfl (by decide)))

private theorem near542 : Good 2 237496352513 111981717120000 61 NB :=
  (chkN_sound [] sk_nil 2 237496352513 111981717120000 61 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 826724803097753 389810254753920000 61 NB :=
  (chkN_sound [] sk_nil 2 826724803097753 389810254753920000 61 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near544 : Good 3 68226473 31624320000 31 NB :=
  (good_split (chkN_sound [(2, 237496352513, 111981717120000, 61), (2, 826724803097753, 389810254753920000, 61)] (sk_cons near542 (sk_cons near543 sk_nil)) 3 68226473 31624320000 31 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 68226473 31624320000 63 NB (by decide +kernel) rfl (by decide)))

set_option maxHeartbeats 3000000 in
private theorem near545 : Good 3 1978567717 918159424000 31 NB :=
  (good_split (chkN_sound [] sk_nil 3 1978567717 918159424000 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1978567717 918159424000 55 NB (by decide +kernel) rfl (by decide)))

private theorem near546 : Good 3 72931747 33732608000 33 NB :=
  (chkN_sound [] sk_nil 3 72931747 33732608000 33 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 3 70087408867 32450768896000 33 NB :=
  (chkN_sound [] sk_nil 3 70087408867 32450768896000 33 NB (by decide +kernel) rfl (by decide))

private theorem near548 : Good 3 2172709674877 1005974889920000 33 NB :=
  (chkN_sound [] sk_nil 3 2172709674877 1005974889920000 33 NB (by decide +kernel) rfl (by decide))

private theorem near549 : Good 3 3954782797 1816290112000 43 NB :=
  (chkN_sound [] sk_nil 3 3954782797 1816290112000 43 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 3 6647989881757 3053227952320000 43 NB :=
  (chkN_sound [] sk_nil 3 6647989881757 3053227952320000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near551 : Good 4 2352637 1054144000 21 NB :=
  (good_split (chkN_sound [(3, 54110651, 25299456000, 25), (3, 28624534379, 13408711680000, 25), (3, 658364290717, 308401422784000, 25), (3, 68226473, 31624320000, 31), (3, 1978567717, 918159424000, 31), (3, 72931747, 33732608000, 33), (3, 70087408867, 32450768896000, 33), (3, 2172709674877, 1005974889920000, 33), (3, 3954782797, 1816290112000, 43), (3, 6647989881757, 3053227952320000, 43)] (sk_cons near534 (sk_cons near538 (sk_cons near541 (sk_cons near544 (sk_cons near545 (sk_cons near546 (sk_cons near547 (sk_cons near548 (sk_cons near549 (sk_cons near550 sk_nil)))))))))) 4 2352637 1054144000 21 43 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 2352637 1054144000 43 NB (by decide +kernel) rfl (by decide)))

private theorem near552 : Good 2 1926829363987409 925921256266406400 39 NB :=
  (chkN_sound [] sk_nil 2 1926829363987409 925921256266406400 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near553 : Good 3 1028102369 480693158400 25 NB :=
  (good_split (chkN_sound [(2, 1926829363987409, 925921256266406400, 39)] (sk_cons near552 sk_nil) 3 1028102369 480693158400 25 41 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1028102369 480693158400 41 NB (by decide +kernel) rfl (by decide)))

private theorem near554 : Good 3 543866153201 254767373952000 25 NB :=
  (chkN_sound [] sk_nil 3 543866153201 254767373952000 25 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 3 1296302987 600866448000 31 NB :=
  (chkN_sound [] sk_nil 3 1296302987 600866448000 31 NB (by decide +kernel) rfl (by decide))

private theorem near556 : Good 3 37592786623 17445155873600 31 NB :=
  (chkN_sound [] sk_nil 3 37592786623 17445155873600 31 NB (by decide +kernel) rfl (by decide))

private theorem near557 : Good 3 42956798983 19888679428800 33 NB :=
  (chkN_sound [] sk_nil 3 42956798983 19888679428800 33 NB (by decide +kernel) rfl (by decide))

private theorem near558 : Good 3 1331660768473 616569091174400 33 NB :=
  (chkN_sound [] sk_nil 3 1331660768473 616569091174400 33 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 3 75140873143 34509762996800 43 NB :=
  (chkN_sound [] sk_nil 3 75140873143 34509762996800 43 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 4 44700103 20028881600 21 NB :=
  (chkN_sound [(3, 1028102369, 480693158400, 25), (3, 543866153201, 254767373952000, 25), (3, 1296302987, 600866448000, 31), (3, 37592786623, 17445155873600, 31), (3, 42956798983, 19888679428800, 33), (3, 1331660768473, 616569091174400, 33), (3, 75140873143, 34509762996800, 43)] (sk_cons near553 (sk_cons near554 (sk_cons near555 (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 sk_nil))))))) 4 44700103 20028881600 21 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 3 371144955209 173530300070400 25 NB :=
  (chkN_sound [] sk_nil 3 371144955209 173530300070400 25 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 4 16136737183 7230429169600 21 NB :=
  (chkN_sound [(3, 371144955209, 173530300070400, 25)] (sk_cons near561 sk_nil) 4 16136737183 7230429169600 21 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 4 306598006477 137378154368000 21 NB :=
  (chkN_sound [] sk_nil 4 306598006477 137378154368000 21 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 2 31257819467 15065403924480 33 NB :=
  (chkN_sound [] sk_nil 2 31257819467 15065403924480 33 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 2 968992403477 467028011049600 33 NB :=
  (chkN_sound [] sk_nil 2 968992403477 467028011049600 33 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 1763767397 843220210560 43 NB :=
  (chkN_sound [] sk_nil 2 1763767397 843220210560 43 NB (by decide +kernel) rfl (by decide))

private theorem near567 : Good 2 2964892994357 1417473728361600 43 NB :=
  (chkN_sound [] sk_nil 2 2964892994357 1417473728361600 43 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 45117191 21533191680 45 NB :=
  (chkN_sound [] sk_nil 2 45117191 21533191680 45 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 83421686159 39836404608000 45 NB :=
  (chkN_sound [] sk_nil 2 83421686159 39836404608000 45 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 3587132504837 1712965887534720 45 NB :=
  (chkN_sound [] sk_nil 2 3587132504837 1712965887534720 45 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 2317764533 1104554855040 49 NB :=
  (chkN_sound [] sk_nil 2 2317764533 1104554855040 49 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 5119941853397 2439985165537920 49 NB :=
  (chkN_sound [] sk_nil 2 5119941853397 2439985165537920 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near573 : Good 3 1049237 489390720 25 NB :=
  (good_split (chkN_sound [(2, 31257819467, 15065403924480, 33), (2, 968992403477, 467028011049600, 33), (2, 1763767397, 843220210560, 43), (2, 2964892994357, 1417473728361600, 43), (2, 45117191, 21533191680, 45), (2, 83421686159, 39836404608000, 45), (2, 3587132504837, 1712965887534720, 45), (2, 2317764533, 1104554855040, 49), (2, 5119941853397, 2439985165537920, 49)] (sk_cons near564 (sk_cons near565 (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 sk_nil))))))))) 3 1049237 489390720 25 49 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1049237 489390720 49 NB (by decide +kernel) rfl (by decide)))

private theorem near574 : Good 2 933032953013 446906711596800 43 NB :=
  (chkN_sound [] sk_nil 2 933032953013 446906711596800 43 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 23866994039 11412591590400 45 NB :=
  (chkN_sound [] sk_nil 2 23866994039 11412591590400 45 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 2 44130071978111 21113294442240000 45 NB :=
  (chkN_sound [] sk_nil 2 44130071978111 21113294442240000 45 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 2 1226097437957 585414073171200 49 NB :=
  (chkN_sound [] sk_nil 2 1226097437957 585414073171200 49 NB (by decide +kernel) rfl (by decide))

private theorem near578 : Good 2 33857828753 16081379059200 63 NB :=
  (chkN_sound [] sk_nil 2 33857828753 16081379059200 63 NB (by decide +kernel) rfl (by decide))

private theorem near579 : Good 2 125984980789913 59854892858342400 63 NB :=
  (chkN_sound [] sk_nil 2 125984980789913 59854892858342400 63 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 37188106991 17637641548800 69 NB :=
  (chkN_sound [] sk_nil 2 37188106991 17637641548800 69 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 166937412282599 79193010554112000 69 NB :=
  (chkN_sound [] sk_nil 2 166937412282599 79193010554112000 69 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 2797988766293 1326195018220800 73 NB :=
  (chkN_sound [] sk_nil 2 2797988766293 1326195018220800 73 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 2 215922474885341 102303508524672000 75 NB :=
  (chkN_sound [] sk_nil 2 215922474885341 102303508524672000 75 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near584 : Good 3 555046373 259377081600 25 NB :=
  (good_split (chkN_sound [(2, 933032953013, 446906711596800, 43), (2, 23866994039, 11412591590400, 45), (2, 44130071978111, 21113294442240000, 45), (2, 1226097437957, 585414073171200, 49), (2, 33857828753, 16081379059200, 63), (2, 125984980789913, 59854892858342400, 63), (2, 37188106991, 17637641548800, 69), (2, 166937412282599, 79193010554112000, 69), (2, 2797988766293, 1326195018220800, 73), (2, 215922474885341, 102303508524672000, 75)] (sk_cons near574 (sk_cons near575 (sk_cons near576 (sk_cons near577 (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 (sk_cons near582 (sk_cons near583 sk_nil)))))))))) 3 555046373 259377081600 25 75 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 555046373 259377081600 75 NB (by decide +kernel) rfl (by decide)))

private theorem near585 : Good 2 395748063949 190902184578560 33 NB :=
  (chkN_sound [] sk_nil 2 395748063949 190902184578560 33 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 12268189982419 5923933415203440 33 NB :=
  (chkN_sound [] sk_nil 2 12268189982419 5923933415203440 33 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 548940862897 262490503795520 45 NB :=
  (chkN_sound [] sk_nil 2 548940862897 262490503795520 45 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 23604457104571 11293057356475440 45 NB :=
  (chkN_sound [] sk_nil 2 23604457104571 11293057356475440 45 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 600005129213 286353276867840 49 NB :=
  (chkN_sound [] sk_nil 2 600005129213 286353276867840 49 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 28200241073011 13464569706056560 49 NB :=
  (chkN_sound [] sk_nil 2 28200241073011 13464569706056560 49 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 753197928161 357941596084800 61 NB :=
  (chkN_sound [] sk_nil 2 753197928161 357941596084800 61 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 44438677761499 21124519862271280 61 NB :=
  (chkN_sound [] sk_nil 2 44438677761499 21124519862271280 61 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 778730061319 369872982620960 63 NB :=
  (chkN_sound [] sk_nil 2 778730061319 369872982620960 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near594 : Good 3 12766066579 5965693268080 25 NB :=
  (good_split (chkN_sound [(2, 395748063949, 190902184578560, 33), (2, 12268189982419, 5923933415203440, 33), (2, 548940862897, 262490503795520, 45), (2, 23604457104571, 11293057356475440, 45), (2, 600005129213, 286353276867840, 49), (2, 28200241073011, 13464569706056560, 49), (2, 753197928161, 357941596084800, 61), (2, 44438677761499, 21124519862271280, 61), (2, 778730061319, 369872982620960, 63)] (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 sk_nil))))))))) 3 12766066579 5965693268080 25 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 12766066579 5965693268080 67 NB (by decide +kernel) rfl (by decide)))

private theorem near595 : Good 2 4522906201751 2141207359418400 45 NB :=
  (chkN_sound [] sk_nil 2 4522906201751 2141207359418400 45 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 2 2922398759 1380693568800 49 NB :=
  (chkN_sound [] sk_nil 2 2922398759 1380693568800 49 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 6455578858631 3049981456922400 49 NB :=
  (chkN_sound [] sk_nil 2 6455578858631 3049981456922400 49 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 10438719729431 4919735406986400 55 NB :=
  (chkN_sound [] sk_nil 2 10438719729431 4919735406986400 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near599 : Good 3 1322951 611738400 31 NB :=
  (good_split (chkN_sound [(2, 4522906201751, 2141207359418400, 45), (2, 2922398759, 1380693568800, 49), (2, 6455578858631, 3049981456922400, 49), (2, 10438719729431, 4919735406986400, 55)] (sk_cons near595 (sk_cons near596 (sk_cons near597 (sk_cons near598 sk_nil)))) 3 1322951 611738400 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1322951 611738400 55 NB (by decide +kernel) rfl (by decide)))

private theorem near600 : Good 2 70937955571 33621203637840 45 NB :=
  (chkN_sound [] sk_nil 2 70937955571 33621203637840 45 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 2 3050332089553 1445729517232000 45 NB :=
  (chkN_sound [] sk_nil 2 3050332089553 1445729517232000 45 NB (by decide +kernel) rfl (by decide))

private theorem near602 : Good 2 131164279850779 62166387001780880 45 NB :=
  (chkN_sound [] sk_nil 2 131164279850779 62166387001780880 45 NB (by decide +kernel) rfl (by decide))

private theorem near603 : Good 2 1803182213 852518634240 49 NB :=
  (chkN_sound [] sk_nil 2 1803182213 852518634240 49 NB (by decide +kernel) rfl (by decide))

private theorem near604 : Good 2 84749564011 40086136614160 49 NB :=
  (chkN_sound [] sk_nil 2 84749564011 40086136614160 49 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 3983229508517 1884066181670400 49 NB :=
  (chkN_sound [] sk_nil 2 3983229508517 1884066181670400 49 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 2 187211786900299 88551128299313680 49 NB :=
  (chkN_sound [] sk_nil 2 187211786900299 88551128299313680 49 NB (by decide +kernel) rfl (by decide))

private theorem near607 : Good 2 302722872153499 142836317982838480 55 NB :=
  (chkN_sound [] sk_nil 2 302722872153499 142836317982838480 55 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near608 : Good 3 38365579 17760804880 31 NB :=
  (good_split (chkN_sound [(2, 70937955571, 33621203637840, 45), (2, 3050332089553, 1445729517232000, 45), (2, 131164279850779, 62166387001780880, 45), (2, 1803182213, 852518634240, 49), (2, 84749564011, 40086136614160, 49), (2, 3983229508517, 1884066181670400, 49), (2, 187211786900299, 88551128299313680, 49), (2, 302722872153499, 142836317982838480, 55)] (sk_cons near600 (sk_cons near601 (sk_cons near602 (sk_cons near603 (sk_cons near604 (sk_cons near605 (sk_cons near606 (sk_cons near607 sk_nil)))))))) 3 38365579 17760804880 31 55 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 38365579 17760804880 55 NB (by decide +kernel) rfl (by decide)))

private theorem near609 : Good 3 1112601791 515083732800 31 NB :=
  (chkN_sound [] sk_nil 3 1112601791 515083732800 31 NB (by decide +kernel) rfl (by decide))

private theorem near610 : Good 3 32265451939 14937448642480 31 NB :=
  (chkN_sound [] sk_nil 3 32265451939 14937448642480 31 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 3 1414189 652520960 33 NB :=
  (chkN_sound [] sk_nil 3 1414189 652520960 33 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 3 1359035629 627725163520 33 NB :=
  (chkN_sound [] sk_nil 3 1359035629 627725163520 33 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near613 : Good 4 45619 20391280 21 NB :=
  (good_split (chkN_sound [(3, 1049237, 489390720, 25), (3, 555046373, 259377081600, 25), (3, 12766066579, 5965693268080, 25), (3, 1322951, 611738400, 31), (3, 38365579, 17760804880, 31), (3, 1112601791, 515083732800, 31), (3, 32265451939, 14937448642480, 31), (3, 1414189, 652520960, 33), (3, 1359035629, 627725163520, 33)] (sk_cons near573 (sk_cons near584 (sk_cons near594 (sk_cons near599 (sk_cons near608 (sk_cons near609 (sk_cons near610 (sk_cons near611 (sk_cons near612 sk_nil))))))))) 4 45619 20391280 21 35 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 45619 20391280 35 NB (by decide +kernel) rfl (by decide)))

private theorem near614 : Good 3 242555265001 113646456756924 25 NB :=
  (chkN_sound [] sk_nil 3 242555265001 113646456756924 25 NB (by decide +kernel) rfl (by decide))

private theorem near615 : Good 3 728946001 338343332964 31 NB :=
  (chkN_sound [] sk_nil 3 728946001 338343332964 31 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 3 1457025241 669306042132 43 NB :=
  (chkN_sound [] sk_nil 3 1457025241 669306042132 43 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 3 2963283373561 1359666673230684 45 NB :=
  (chkN_sound [] sk_nil 3 2963283373561 1359666673230684 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near618 : Good 4 866761 388453884 21 NB :=
  (good_split (chkN_sound [(3, 242555265001, 113646456756924, 25), (3, 728946001, 338343332964, 31), (3, 1457025241, 669306042132, 43), (3, 2963283373561, 1359666673230684, 45)] (sk_cons near614 (sk_cons near615 (sk_cons near616 (sk_cons near617 sk_nil)))) 4 866761 388453884 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 866761 388453884 45 NB (by decide +kernel) rfl (by decide)))

private theorem near619 : Good 2 11284072827587 5453676220661760 33 NB :=
  (chkN_sound [] sk_nil 2 11284072827587 5453676220661760 33 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 2 636720030317 305245716222720 43 NB :=
  (chkN_sound [] sk_nil 2 636720030317 305245716222720 43 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 2 16287305951 7795015388160 45 NB :=
  (chkN_sound [] sk_nil 2 16287305951 7795015388160 45 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 2 836712996413 399848857524480 49 NB :=
  (chkN_sound [] sk_nil 2 836712996413 399848857524480 49 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near623 : Good 3 378774557 177159440640 25 NB :=
  (good_split (chkN_sound [(2, 11284072827587, 5453676220661760, 33), (2, 636720030317, 305245716222720, 43), (2, 16287305951, 7795015388160, 45), (2, 836712996413, 399848857524480, 49)] (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 sk_nil)))) 3 378774557 177159440640 25 59 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 378774557 177159440640 59 NB (by decide +kernel) rfl (by decide)))

private theorem near624 : Good 3 200371740653 93894503539200 25 NB :=
  (chkN_sound [] sk_nil 3 200371740653 93894503539200 25 NB (by decide +kernel) rfl (by decide))

private theorem near625 : Good 3 4608550035019 2159580963044960 25 NB :=
  (chkN_sound [] sk_nil 3 4608550035019 2159580963044960 25 NB (by decide +kernel) rfl (by decide))

private theorem near626 : Good 3 477585311 221449300800 31 NB :=
  (chkN_sound [] sk_nil 3 477585311 221449300800 31 NB (by decide +kernel) rfl (by decide))

private theorem near627 : Good 3 13849974019 6429411366560 31 NB :=
  (chkN_sound [] sk_nil 3 13849974019 6429411366560 31 NB (by decide +kernel) rfl (by decide))

private theorem near628 : Good 3 510522229 236212587520 33 NB :=
  (chkN_sound [] sk_nil 3 510522229 236212587520 33 NB (by decide +kernel) rfl (by decide))

private theorem near629 : Good 3 30864543587899 14218676454542560 39 NB :=
  (chkN_sound [] sk_nil 3 30864543587899 14218676454542560 39 NB (by decide +kernel) rfl (by decide))

private theorem near630 : Good 3 27683479579 12718571509280 43 NB :=
  (chkN_sound [] sk_nil 3 27683479579 12718571509280 43 NB (by decide +kernel) rfl (by decide))

private theorem near631 : Good 3 708143737 324792307840 45 NB :=
  (chkN_sound [] sk_nil 3 708143737 324792307840 45 NB (by decide +kernel) rfl (by decide))

private theorem near632 : Good 3 1309357769713 600865769504000 45 NB :=
  (chkN_sound [] sk_nil 3 1309357769713 600865769504000 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near633 : Good 4 16468459 7381643360 21 NB :=
  (good_split (chkN_sound [(3, 378774557, 177159440640, 25), (3, 200371740653, 93894503539200, 25), (3, 4608550035019, 2159580963044960, 25), (3, 477585311, 221449300800, 31), (3, 13849974019, 6429411366560, 31), (3, 510522229, 236212587520, 33), (3, 30864543587899, 14218676454542560, 39), (3, 27683479579, 12718571509280, 43), (3, 708143737, 324792307840, 45), (3, 1309357769713, 600865769504000, 45)] (sk_cons near623 (sk_cons near624 (sk_cons near625 (sk_cons near626 (sk_cons near627 (sk_cons near628 (sk_cons near629 (sk_cons near630 (sk_cons near631 (sk_cons near632 sk_nil)))))))))) 4 16468459 7381643360 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 16468459 7381643360 45 NB (by decide +kernel) rfl (by decide)))

private theorem near634 : Good 2 309458813069 148106369034624 45 NB :=
  (chkN_sound [] sk_nil 2 309458813069 148106369034624 45 NB (by decide +kernel) rfl (by decide))

private theorem near635 : Good 2 15897546931847 7597183520707872 49 NB :=
  (chkN_sound [] sk_nil 2 15897546931847 7597183520707872 49 NB (by decide +kernel) rfl (by decide))

private theorem near636 : Good 2 438999711563 208695338185152 63 NB :=
  (chkN_sound [] sk_nil 2 438999711563 208695338185152 63 NB (by decide +kernel) rfl (by decide))

private theorem near637 : Good 2 482180011061 228891661235328 69 NB :=
  (chkN_sound [] sk_nil 2 482180011061 228891661235328 69 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near638 : Good 3 7196716583 3366053841696 25 NB :=
  (good_split (chkN_sound [(2, 309458813069, 148106369034624, 45), (2, 15897546931847, 7597183520707872, 49), (2, 438999711563, 208695338185152, 63), (2, 482180011061, 228891661235328, 69)] (sk_cons near634 (sk_cons near635 (sk_cons near636 (sk_cons near637 sk_nil)))) 3 7196716583 3366053841696 25 71 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 7196716583 3366053841696 71 NB (by decide +kernel) rfl (by decide)))

private theorem near639 : Good 3 263149506361 122159704004884 31 NB :=
  (chkN_sound [] sk_nil 3 263149506361 122159704004884 31 NB (by decide +kernel) rfl (by decide))

private theorem near640 : Good 3 9699922351 4488071788928 33 NB :=
  (chkN_sound [] sk_nil 3 9699922351 4488071788928 33 NB (by decide +kernel) rfl (by decide))

private theorem near641 : Good 3 300697592881 139270477700172 33 NB :=
  (chkN_sound [] sk_nil 3 300697592881 139270477700172 33 NB (by decide +kernel) rfl (by decide))

private theorem near642 : Good 3 9321625379311 4317525060948736 33 NB :=
  (chkN_sound [] sk_nil 3 9321625379311 4317525060948736 33 NB (by decide +kernel) rfl (by decide))

private theorem near643 : Good 3 525986112001 241654615385092 43 NB :=
  (chkN_sound [] sk_nil 3 525986112001 241654615385092 43 NB (by decide +kernel) rfl (by decide))

private theorem near644 : Good 3 578553433129 265497496763772 45 NB :=
  (chkN_sound [] sk_nil 3 578553433129 265497496763772 45 NB (by decide +kernel) rfl (by decide))

private theorem near645 : Good 3 24877797624547 11416532613085600 45 NB :=
  (chkN_sound [] sk_nil 3 24877797624547 11416532613085600 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near646 : Good 4 312900721 140252243404 21 NB :=
  (good_split (chkN_sound [(3, 7196716583, 3366053841696, 25), (3, 263149506361, 122159704004884, 31), (3, 9699922351, 4488071788928, 33), (3, 300697592881, 139270477700172, 33), (3, 9321625379311, 4317525060948736, 33), (3, 525986112001, 241654615385092, 43), (3, 578553433129, 265497496763772, 45), (3, 24877797624547, 11416532613085600, 45)] (sk_cons near638 (sk_cons near639 (sk_cons near640 (sk_cons near641 (sk_cons near642 (sk_cons near643 (sk_cons near644 (sk_cons near645 sk_nil)))))))) 4 312900721 140252243404 21 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 312900721 140252243404 47 NB (by decide +kernel) rfl (by decide)))

private theorem near647 : Good 4 112957160281 50631080260124 21 NB :=
  (chkN_sound [] sk_nil 4 112957160281 50631080260124 21 NB (by decide +kernel) rfl (by decide))

private theorem near648 : Good 4 2146186045339 961990525961920 21 NB :=
  (chkN_sound [] sk_nil 4 2146186045339 961990525961920 21 NB (by decide +kernel) rfl (by decide))

private theorem near649 : Good 2 2210742359 1055187893760 45 NB :=
  (chkN_sound [] sk_nil 2 2210742359 1055187893760 45 NB (by decide +kernel) rfl (by decide))

private theorem near650 : Good 2 4087662621791 1952097603456000 45 NB :=
  (chkN_sound [] sk_nil 2 4087662621791 1952097603456000 45 NB (by decide +kernel) rfl (by decide))

private theorem near651 : Good 2 113570462117 54126342641280 49 NB :=
  (chkN_sound [] sk_nil 2 113570462117 54126342641280 49 NB (by decide +kernel) rfl (by decide))

private theorem near652 : Good 2 250877150816453 119566242008653440 49 NB :=
  (chkN_sound [] sk_nil 2 250877150816453 119566242008653440 49 NB (by decide +kernel) rfl (by decide))

private theorem near653 : Good 2 405670246036853 192864869048691840 55 NB :=
  (chkN_sound [] sk_nil 2 405670246036853 192864869048691840 55 NB (by decide +kernel) rfl (by decide))

private theorem near654 : Good 2 178967305853 84918643904640 61 NB :=
  (chkN_sound [] sk_nil 2 178967305853 84918643904640 61 NB (by decide +kernel) rfl (by decide))

private theorem near655 : Good 2 622985191674293 295603238324634240 61 NB :=
  (chkN_sound [] sk_nil 2 622985191674293 295603238324634240 61 NB (by decide +kernel) rfl (by decide))

private theorem near656 : Good 2 3136169393 1486855668480 63 NB :=
  (chkN_sound [] sk_nil 2 3136169393 1486855668480 63 NB (by decide +kernel) rfl (by decide))

private theorem near657 : Good 2 11669686311353 5534076798082560 63 NB :=
  (chkN_sound [] sk_nil 2 11669686311353 5534076798082560 63 NB (by decide +kernel) rfl (by decide))

private theorem near658 : Good 2 711850864992533 337578708664579200 63 NB :=
  (chkN_sound [] sk_nil 2 711850864992533 337578708664579200 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near659 : Good 3 51412613 23981543040 25 NB :=
  (good_split (chkN_sound [(2, 2210742359, 1055187893760, 45), (2, 4087662621791, 1952097603456000, 45), (2, 113570462117, 54126342641280, 49), (2, 250877150816453, 119566242008653440, 49), (2, 405670246036853, 192864869048691840, 55), (2, 178967305853, 84918643904640, 61), (2, 622985191674293, 295603238324634240, 61), (2, 3136169393, 1486855668480, 63), (2, 11669686311353, 5534076798082560, 63), (2, 711850864992533, 337578708664579200, 63)] (sk_cons near649 (sk_cons near650 (sk_cons near651 (sk_cons near652 (sk_cons near653 (sk_cons near654 (sk_cons near655 (sk_cons near656 (sk_cons near657 (sk_cons near658 sk_nil)))))))))) 3 51412613 23981543040 25 63 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 51412613 23981543040 63 NB (by decide +kernel) rfl (by decide)))

private theorem near660 : Good 3 27197272277 12710217811200 25 NB :=
  (chkN_sound [] sk_nil 3 27197272277 12710217811200 25 NB (by decide +kernel) rfl (by decide))

private theorem near661 : Good 3 625537262371 292336008888560 25 NB :=
  (chkN_sound [] sk_nil 3 625537262371 292336008888560 25 NB (by decide +kernel) rfl (by decide))

private theorem near662 : Good 3 69295261 31975390720 33 NB :=
  (chkN_sound [] sk_nil 3 69295261 31975390720 33 NB (by decide +kernel) rfl (by decide))

private theorem near663 : Good 4 2235331 999230960 21 NB :=
  (chkN_sound [(3, 51412613, 23981543040, 25), (3, 27197272277, 12710217811200, 25), (3, 625537262371, 292336008888560, 25), (3, 69295261, 31975390720, 33)] (sk_cons near659 (sk_cons near660 (sk_cons near661 (sk_cons near662 sk_nil)))) 4 2235331 999230960 21 NB (by decide +kernel) rfl (by decide))

private theorem near664 : Good 4 42471289 19035349788 21 NB :=
  (chkN_sound [] sk_nil 4 42471289 19035349788 21 NB (by decide +kernel) rfl (by decide))

private theorem near665 : Good 3 18559953293 8681318580480 25 NB :=
  (chkN_sound [] sk_nil 3 18559953293 8681318580480 25 NB (by decide +kernel) rfl (by decide))

private theorem near666 : Good 4 806954491 361721607520 21 NB :=
  (chkN_sound [(3, 18559953293, 8681318580480, 25)] (sk_cons near665 sk_nil) 4 806954491 361721607520 21 NB (by decide +kernel) rfl (by decide))

private theorem near667 : Good 4 15332135329 6872760504428 21 NB :=
  (chkN_sound [] sk_nil 4 15332135329 6872760504428 21 NB (by decide +kernel) rfl (by decide))

private theorem near668 : Good 4 5534900853769 2481067541329468 21 NB :=
  (chkN_sound [] sk_nil 4 5534900853769 2481067541329468 21 NB (by decide +kernel) rfl (by decide))

private theorem near669 : Good 2 15475196513 7386322944000 45 NB :=
  (chkN_sound [] sk_nil 2 15475196513 7386322944000 45 NB (by decide +kernel) rfl (by decide))

private theorem near670 : Good 2 794993234819 378884792832000 49 NB :=
  (chkN_sound [] sk_nil 2 794993234819 378884792832000 49 NB (by decide +kernel) rfl (by decide))

private theorem near671 : Good 2 1252771140971 594431126016000 61 NB :=
  (chkN_sound [] sk_nil 2 1252771140971 594431126016000 61 NB (by decide +kernel) rfl (by decide))

private theorem near672 : Good 2 21953185751 10408000512000 63 NB :=
  (chkN_sound [] sk_nil 2 21953185751 10408000512000 63 NB (by decide +kernel) rfl (by decide))

private theorem near673 : Good 2 81687804179471 38738577905664000 63 NB :=
  (chkN_sound [] sk_nil 2 81687804179471 38738577905664000 63 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near674 : Good 3 359888291 167870976000 25 NB :=
  (good_split (chkN_sound [(2, 15475196513, 7386322944000, 45), (2, 794993234819, 378884792832000, 49), (2, 1252771140971, 594431126016000, 61), (2, 21953185751, 10408000512000, 63), (2, 81687804179471, 38738577905664000, 63)] (sk_cons near669 (sk_cons near670 (sk_cons near671 (sk_cons near672 (sk_cons near673 sk_nil))))) 3 359888291 167870976000 25 67 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 359888291 167870976000 67 NB (by decide +kernel) rfl (by decide)))

private theorem near675 : Good 3 190380905939 88971617280000 25 NB :=
  (chkN_sound [] sk_nil 3 190380905939 88971617280000 25 NB (by decide +kernel) rfl (by decide))

private theorem near676 : Good 3 4378760836597 2046354192064000 25 NB :=
  (chkN_sound [] sk_nil 3 4378760836597 2046354192064000 25 NB (by decide +kernel) rfl (by decide))

private theorem near677 : Good 3 453772193 209838720000 31 NB :=
  (chkN_sound [] sk_nil 3 453772193 209838720000 31 NB (by decide +kernel) rfl (by decide))

private theorem near678 : Good 3 13159393597 6092317504000 31 NB :=
  (chkN_sound [] sk_nil 3 13159393597 6092317504000 31 NB (by decide +kernel) rfl (by decide))

private theorem near679 : Good 3 15037071637 6945661632000 33 NB :=
  (chkN_sound [] sk_nil 3 15037071637 6945661632000 33 NB (by decide +kernel) rfl (by decide))

private theorem near680 : Good 3 466149220747 215322505216000 33 NB :=
  (chkN_sound [] sk_nil 3 466149220747 215322505216000 33 NB (by decide +kernel) rfl (by decide))

private theorem near681 : Good 3 26303139877 12051737152000 43 NB :=
  (chkN_sound [] sk_nil 3 26303139877 12051737152000 43 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near682 : Good 4 15647317 6994624000 21 NB :=
  (good_split (chkN_sound [(3, 359888291, 167870976000, 25), (3, 190380905939, 88971617280000, 25), (3, 4378760836597, 2046354192064000, 25), (3, 453772193, 209838720000, 31), (3, 13159393597, 6092317504000, 31), (3, 15037071637, 6945661632000, 33), (3, 466149220747, 215322505216000, 33), (3, 26303139877, 12051737152000, 43)] (sk_cons near674 (sk_cons near675 (sk_cons near676 (sk_cons near677 (sk_cons near678 (sk_cons near679 (sk_cons near680 (sk_cons near681 sk_nil)))))))) 4 15647317 6994624000 21 45 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 15647317 6994624000 45 NB (by decide +kernel) rfl (by decide)))

private theorem near683 : Good 4 297299023 133247587200 21 NB :=
  (chkN_sound [] sk_nil 4 297299023 133247587200 21 NB (by decide +kernel) rfl (by decide))

private theorem near684 : Good 3 129919673051 60769293312000 25 NB :=
  (chkN_sound [] sk_nil 3 129919673051 60769293312000 25 NB (by decide +kernel) rfl (by decide))

private theorem near685 : Good 4 5648681437 2532053888000 21 NB :=
  (chkN_sound [(3, 129919673051, 60769293312000, 25)] (sk_cons near684 sk_nil) 4 5648681437 2532053888000 21 NB (by decide +kernel) rfl (by decide))

private theorem near686 : Good 4 107324947303 48109373603200 21 NB :=
  (chkN_sound [] sk_nil 4 107324947303 48109373603200 21 NB (by decide +kernel) rfl (by decide))

private theorem near687 : Good 3 17634526259 8225679221760 25 NB :=
  (chkN_sound [] sk_nil 3 17634526259 8225679221760 25 NB (by decide +kernel) rfl (by decide))

private theorem near688 : Good 3 23768274523 10967572295680 33 NB :=
  (chkN_sound [] sk_nil 3 23768274523 10967572295680 33 NB (by decide +kernel) rfl (by decide))

private theorem near689 : Good 3 22841311816603 10550804548444160 33 NB :=
  (chkN_sound [] sk_nil 3 22841311816603 10550804548444160 33 NB (by decide +kernel) rfl (by decide))

private theorem near690 : Good 3 1288853853973 590535220795520 43 NB :=
  (chkN_sound [] sk_nil 3 1288853853973 590535220795520 43 NB (by decide +kernel) rfl (by decide))

private theorem near691 : Good 3 32968896919 15080411906560 45 NB :=
  (chkN_sound [] sk_nil 3 32968896919 15080411906560 45 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near692 : Good 4 766718533 342736634240 21 NB :=
  (good_split (chkN_sound [(3, 17634526259, 8225679221760, 25), (3, 23768274523, 10967572295680, 33), (3, 22841311816603, 10550804548444160, 33), (3, 1288853853973, 590535220795520, 43), (3, 32968896919, 15080411906560, 45)] (sk_cons near687 (sk_cons near688 (sk_cons near689 (sk_cons near690 (sk_cons near691 sk_nil))))) 4 766718533 342736634240 21 47 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 766718533 342736634240 47 NB (by decide +kernel) rfl (by decide)))

private theorem near693 : Good 4 14567652127 6529132882272 21 NB :=
  (chkN_sound [] sk_nil 4 14567652127 6529132882272 21 NB (by decide +kernel) rfl (by decide))

private theorem near694 : Good 4 276785390413 124070661594880 21 NB :=
  (chkN_sound [] sk_nil 4 276785390413 124070661594880 21 NB (by decide +kernel) rfl (by decide))

private theorem near695 : Good 4 5258922417847 2357359707134432 21 NB :=
  (chkN_sound [] sk_nil 4 5258922417847 2357359707134432 21 NB (by decide +kernel) rfl (by decide))

private theorem near696 : Good 3 123441683813 57579754727040 25 NB :=
  (chkN_sound [] sk_nil 3 123441683813 57579754727040 25 NB (by decide +kernel) rfl (by decide))

private theorem near697 : Good 4 5367029731 2399156446960 21 NB :=
  (chkN_sound [(3, 123441683813, 57579754727040, 25)] (sk_cons near696 sk_nil) 4 5367029731 2399156446960 21 NB (by decide +kernel) rfl (by decide))

private theorem near698 : Good 4 101973564889 45703930314588 21 NB :=
  (chkN_sound [] sk_nil 4 101973564889 45703930314588 21 NB (by decide +kernel) rfl (by decide))

private theorem near699 : Good 4 1937497732891 868494633799520 21 NB :=
  (chkN_sound [] sk_nil 4 1937497732891 868494633799520 21 NB (by decide +kernel) rfl (by decide))

private theorem near700 : Good 4 262984456819 117558665959280 21 NB :=
  (chkN_sound [] sk_nil 4 262984456819 117558665959280 21 NB (by decide +kernel) rfl (by decide))

private theorem near701 : Good 4 4996704679561 2239492586524284 21 NB :=
  (chkN_sound [] sk_nil 4 4996704679561 2239492586524284 21 NB (by decide +kernel) rfl (by decide))

private theorem near702 : Good 4 1840891197733 822910661722240 21 NB :=
  (chkN_sound [] sk_nil 4 1840891197733 822910661722240 21 NB (by decide +kernel) rfl (by decide))

private theorem near703 : Good 3 6634649 3043622400 31 NB :=
  (chkN_sound [] sk_nil 3 6634649 3043622400 31 NB (by decide +kernel) rfl (by decide))

private theorem near704 : Good 4 7889 3494400 25 NB :=
  (chkN_sound [(3, 6634649, 3043622400, 31)] (sk_cons near703 sk_nil) 4 7889 3494400 25 NB (by decide +kernel) rfl (by decide))

private theorem near705 : Good 4 4173281 1852032000 25 NB :=
  (chkN_sound [] sk_nil 4 4173281 1852032000 25 NB (by decide +kernel) rfl (by decide))

private theorem near706 : Good 3 2975549353 1363100211200 33 NB :=
  (chkN_sound [] sk_nil 3 2975549353 1363100211200 33 NB (by decide +kernel) rfl (by decide))

private theorem near707 : Good 3 2859502928233 1311302403174400 33 NB :=
  (chkN_sound [] sk_nil 3 2859502928233 1311302403174400 33 NB (by decide +kernel) rfl (by decide))

private theorem near708 : Good 3 3551462131 1618681500800 39 NB :=
  (chkN_sound [] sk_nil 3 3551462131 1618681500800 39 NB (by decide +kernel) rfl (by decide))

set_option maxHeartbeats 3000000 in
private theorem near709 : Good 4 95985463 42596881600 25 NB :=
  (good_split (chkN_sound [(3, 2975549353, 1363100211200, 33), (3, 2859502928233, 1311302403174400, 33), (3, 3551462131, 1618681500800, 39)] (sk_cons near706 (sk_cons near707 (sk_cons near708 sk_nil))) 4 95985463 42596881600 25 39 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 95985463 42596881600 39 NB (by decide +kernel) rfl (by decide)))

private theorem near710 : Good 4 50776309927 22533753860800 25 NB :=
  (chkN_sound [] sk_nil 4 50776309927 22533753860800 25 NB (by decide +kernel) rfl (by decide))

private theorem near711 : Good 4 1167855128321 518276338944000 25 NB :=
  (chkN_sound [] sk_nil 4 1167855128321 518276338944000 25 NB (by decide +kernel) rfl (by decide))

private theorem near712 : Good 3 46442543 21312965856 31 NB :=
  (chkN_sound [] sk_nil 3 46442543 21312965856 31 NB (by decide +kernel) rfl (by decide))

private theorem near713 : Good 4 55223 24469536 25 NB :=
  (chkN_sound [(3, 46442543, 21312965856, 31)] (sk_cons near712 sk_nil) 4 55223 24469536 25 NB (by decide +kernel) rfl (by decide))

private theorem near714 : Good 4 29212967 12968854080 25 NB :=
  (chkN_sound [] sk_nil 4 29212967 12968854080 25 NB (by decide +kernel) rfl (by decide))

private theorem near715 : Good 3 645694209601 296196670760172 33 NB :=
  (chkN_sound [] sk_nil 3 645694209601 296196670760172 33 NB (by decide +kernel) rfl (by decide))

private theorem near716 : Good 3 20016520497631 9182395078228736 33 NB :=
  (chkN_sound [] sk_nil 3 20016520497631 9182395078228736 33 NB (by decide +kernel) rfl (by decide))

private theorem near717 : Good 3 24860234917 11334817209352 39 NB :=
  (chkN_sound [] sk_nil 3 24860234917 11334817209352 39 NB (by decide +kernel) rfl (by decide))

private theorem near718 : Good 3 34033661601373 15528699576812240 39 NB :=
  (chkN_sound [] sk_nil 3 34033661601373 15528699576812240 39 NB (by decide +kernel) rfl (by decide))

private theorem near719 : Good 3 1129460943121 513944475045092 43 NB :=
  (chkN_sound [] sk_nil 3 1129460943121 513944475045092 43 NB (by decide +kernel) rfl (by decide))

private theorem near720 : Good 4 671898241 298284663404 25 NB :=
  (chkN_sound [(3, 645694209601, 296196670760172, 33), (3, 20016520497631, 9182395078228736, 33), (3, 24860234917, 11334817209352, 39), (3, 34033661601373, 15528699576812240, 39), (3, 1129460943121, 513944475045092, 43)] (sk_cons near715 (sk_cons near716 (sk_cons near717 (sk_cons near718 (sk_cons near719 sk_nil))))) 4 671898241 298284663404 25 NB (by decide +kernel) rfl (by decide))

private theorem near721 : Good 4 355434169489 157792611410252 25 NB :=
  (chkN_sound [] sk_nil 4 355434169489 157792611410252 25 NB (by decide +kernel) rfl (by decide))

private theorem near722 : Good 4 8174985898247 3629230063455360 25 NB :=
  (chkN_sound [] sk_nil 4 8174985898247 3629230063455360 25 NB (by decide +kernel) rfl (by decide))

private theorem near723 : Good 4 4703287687 2088099136032 25 NB :=
  (chkN_sound [] sk_nil 4 4703287687 2088099136032 25 NB (by decide +kernel) rfl (by decide))

private theorem near724 : Good 4 2488039186423 1104604614256416 25 NB :=
  (chkN_sound [] sk_nil 4 2488039186423 1104604614256416 25 NB (by decide +kernel) rfl (by decide))

private theorem near725 : Good 4 2705927 1199077152 25 NB :=
  (chkN_sound [] sk_nil 4 2705927 1199077152 25 NB (by decide +kernel) rfl (by decide))

private theorem near726 : Good 4 1431435383 635510890560 25 NB :=
  (chkN_sound [] sk_nil 4 1431435383 635510890560 25 NB (by decide +kernel) rfl (by decide))

private theorem near727 : Good 4 32923013809 14616800444428 25 NB :=
  (chkN_sound [] sk_nil 4 32923013809 14616800444428 25 NB (by decide +kernel) rfl (by decide))

private theorem near728 : Good 4 18941489 8393548800 25 NB :=
  (chkN_sound [] sk_nil 4 18941489 8393548800 25 NB (by decide +kernel) rfl (by decide))

private theorem near729 : Good 4 10020047681 4448580864000 25 NB :=
  (chkN_sound [] sk_nil 4 10020047681 4448580864000 25 NB (by decide +kernel) rfl (by decide))

private theorem near730 : Good 4 230461096663 102317709603200 25 NB :=
  (chkN_sound [] sk_nil 4 230461096663 102317709603200 25 NB (by decide +kernel) rfl (by decide))

private theorem near731 : Good 4 928132961 411283961088 25 NB :=
  (chkN_sound [] sk_nil 4 928132961 411283961088 25 NB (by decide +kernel) rfl (by decide))

private theorem near732 : Good 4 490982336369 217980499376640 25 NB :=
  (chkN_sound [] sk_nil 4 490982336369 217980499376640 25 NB (by decide +kernel) rfl (by decide))

private theorem near733 : Good 4 6496930727 2878987736352 25 NB :=
  (chkN_sound [] sk_nil 4 6496930727 2878987736352 25 NB (by decide +kernel) rfl (by decide))

private theorem near734 : Good 4 3436876354583 1525863500266560 25 NB :=
  (chkN_sound [] sk_nil 4 3436876354583 1525863500266560 25 NB (by decide +kernel) rfl (by decide))

private theorem near735 : Good 4 318349605623 141070399151136 25 NB :=
  (chkN_sound [] sk_nil 4 318349605623 141070399151136 25 NB (by decide +kernel) rfl (by decide))

private theorem near736 : Good 4 2228447239361 987492794066688 25 NB :=
  (chkN_sound [] sk_nil 4 2228447239361 987492794066688 25 NB (by decide +kernel) rfl (by decide))

private theorem near737 : Good 4 9947 4368000 31 NB :=
  (chkN_sound [] sk_nil 4 9947 4368000 31 NB (by decide +kernel) rfl (by decide))

private theorem near738 : Good 4 288463 126817600 31 NB :=
  (chkN_sound [] sk_nil 4 288463 126817600 31 NB (by decide +kernel) rfl (by decide))

private theorem near739 : Good 4 8365427 3677856000 31 NB :=
  (chkN_sound [] sk_nil 4 8365427 3677856000 31 NB (by decide +kernel) rfl (by decide))

private theorem near740 : Good 4 242597383 106657969600 31 NB :=
  (chkN_sound [] sk_nil 4 242597383 106657969600 31 NB (by decide +kernel) rfl (by decide))

private theorem near741 : Good 4 69629 30586920 31 NB :=
  (chkN_sound [] sk_nil 4 69629 30586920 31 NB (by decide +kernel) rfl (by decide))

private theorem near742 : Good 4 2019241 888040244 31 NB :=
  (chkN_sound [] sk_nil 4 2019241 888040244 31 NB (by decide +kernel) rfl (by decide))

private theorem near743 : Good 4 58557989 25754186640 31 NB :=
  (chkN_sound [] sk_nil 4 58557989 25754186640 31 NB (by decide +kernel) rfl (by decide))

private theorem near744 : Good 4 1698181681 746872432124 31 NB :=
  (chkN_sound [] sk_nil 4 1698181681 746872432124 31 NB (by decide +kernel) rfl (by decide))

private theorem near745 : Good 4 14134687 6216598752 31 NB :=
  (chkN_sound [] sk_nil 4 14134687 6216598752 31 NB (by decide +kernel) rfl (by decide))

private theorem near746 : Good 4 11887271767 5228373669792 31 NB :=
  (chkN_sound [] sk_nil 4 11887271767 5228373669792 31 NB (by decide +kernel) rfl (by decide))

private theorem near747 : Good 4 23882747 10491936000 31 NB :=
  (chkN_sound [] sk_nil 4 23882747 10491936000 31 NB (by decide +kernel) rfl (by decide))

private theorem near748 : Good 4 692599663 304615875200 31 NB :=
  (chkN_sound [] sk_nil 4 692599663 304615875200 31 NB (by decide +kernel) rfl (by decide))

private theorem near749 : Good 4 20085390227 8834210112000 31 NB :=
  (chkN_sound [] sk_nil 4 20085390227 8834210112000 31 NB (by decide +kernel) rfl (by decide))

private theorem near750 : Good 4 582476316583 256192442979200 31 NB :=
  (chkN_sound [] sk_nil 4 582476316583 256192442979200 31 NB (by decide +kernel) rfl (by decide))

private theorem near751 : Good 4 1170254603 514104951360 31 NB :=
  (chkN_sound [] sk_nil 4 1170254603 514104951360 31 NB (by decide +kernel) rfl (by decide))

private theorem near752 : Good 4 33937383487 14926180421152 31 NB :=
  (chkN_sound [] sk_nil 4 33937383487 14926180421152 31 NB (by decide +kernel) rfl (by decide))

private theorem near753 : Good 4 984184121123 432876369045120 31 NB :=
  (chkN_sound [] sk_nil 4 984184121123 432876369045120 31 NB (by decide +kernel) rfl (by decide))

private theorem near754 : Good 4 8191782221 3598734670440 31 NB :=
  (chkN_sound [] sk_nil 4 8191782221 3598734670440 31 NB (by decide +kernel) rfl (by decide))

private theorem near755 : Good 4 237561684409 104483263265108 31 NB :=
  (chkN_sound [] sk_nil 4 237561684409 104483263265108 31 NB (by decide +kernel) rfl (by decide))

private theorem near756 : Good 4 1662931790863 731382843172800 31 NB :=
  (chkN_sound [] sk_nil 4 1662931790863 731382843172800 31 NB (by decide +kernel) rfl (by decide))

private theorem near757 : Good 4 401397328829 176337998938920 31 NB :=
  (chkN_sound [] sk_nil 4 401397328829 176337998938920 31 NB (by decide +kernel) rfl (by decide))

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

private lemma covSeven {m : ℕ} (hm : 0 < m) (h9 : 9 ∣ m) (h200 : 200 ≤ m) (hnd : ¬ 7 ∣ m)
    (hcov : Cov (m * 7 ^ 1)) : ∀ j, Cov (m * 7 ^ (1 + j))
  | 0 => hcov
  | j + 1 => by
    have ih := covSeven hm h9 h200 hnd hcov j
    have hd : m ∣ m * 7 ^ (1 + j) := dvd_mul_right _ _
    have h3 : 3 ∣ m * 7 ^ (1 + j) := (dvd_trans (by decide : 3 ∣ 9) h9).trans hd
    have hund : 7 ^ 1 ≤ 7 ^ (1 + j) := Nat.pow_le_pow_right (by decide : 0 < 7) (by omega)
    have hlow : 200 * 7 ≤ m * 7 ^ (1 + j) := Nat.mul_le_mul h200 hund
    have hbig := three_le_prop h3 (by positivity)
    refine cov_lift (k := 1+j) (by decide) hnd hm 13 ih (residues7 hm h9) ?_ ?_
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
  let s := 364 * sigmaPE 7 a * sigmaPE p b
  Good 4 u s (p+2) NB ∧ LG 4 u s (p+2)

private lemma seed_of_checks {p a b u s : ℕ} (hu : 7 ^ a * p ^ b = u)
    (hs : 364 * sigmaPE 7 a * sigmaPE p b = s) (hinv : 405 * u ≤ s) (hodd : (p+2) % 2 = 1) (hmin : 17 ≤ p+2)
    (hg : Good 4 u s (p+2) NB) (hl : lchk [] 4 u s (p+2) 0 = true) : Seed p a b := by
  unfold Seed
  dsimp only
  rw [hu, hs]
  refine ⟨hg, fun ys hlen hc => ?_⟩
  exact lchk_sound [] lsk_nil 4 u s (p+2) 0 hl hodd hmin hinv ys hlen (fun _ _ => Or.inl rfl) hc

private lemma size_mono {a b i j p : ℕ} (hp : 0 < p) (ha : i ≤ a) (hb : j ≤ b) :
    243 * (7 ^ i * p ^ j) * (p+2) ^ 4 ≤ 243 * (7 ^ a * p ^ b) * (p+2) ^ 4 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right hp hb)))

private lemma seeds17 {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b)
    (h : 243 * (7 ^ a * 17 ^ b) * (17+2) ^ 4 < NB) : Seed 17 a b := by
  have hmax : a ≤ 14 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 15 * 17 ^ 1) * (17+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 17) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 3 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5831) (s := 2620800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 99127) (s := 44699200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near145 (by decide +kernel)
    · exact seed_of_checks (u := 1685159) (s := 760032000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 28647703) (s := 12920689600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near204 (by decide +kernel)
    · exact seed_of_checks (u := 487010951) (s := 219651868800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 8279186167) (s := 3734081915200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near216 (by decide +kernel)
    · exact seed_of_checks (u := 140746164839) (s := 63479392704000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2392684802263) (s := 1079149676113600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near217 (by decide +kernel)
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 4 * 17 ^ 9) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 40817) (s := 18352152) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 693889) (s := 313006148) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near330 (by decide +kernel)
    · exact seed_of_checks (u := 11796113) (s := 5322124080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 200533921) (s := 90477128924) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near358 (by decide +kernel)
    · exact seed_of_checks (u := 3409076657) (s := 1538112211272) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 57954303169) (s := 26147908611188) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near363 (by decide +kernel)
    · exact seed_of_checks (u := 985223153873) (s := 444514447409760) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 16748793615841) (s := 7556745606985484) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near364 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 5 * 17 ^ 8) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 285719) (s := 128471616) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4857223) (s := 2191154784) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near370 (by decide +kernel)
    · exact seed_of_checks (u := 82572791) (s := 37256768640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1403737447) (s := 633372204192) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near371 (by decide +kernel)
    · exact seed_of_checks (u := 23863536599) (s := 10767334608576) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 405680122183) (s := 183044695483104) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near372 (by decide +kernel)
    · exact seed_of_checks (u := 6896562077111) (s := 3111759830350080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 6 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2000033) (s := 899307864) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 34000561) (s := 15338195236) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near413 (by decide +kernel)
    · exact seed_of_checks (u := 578009537) (s := 260799280560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 9826162129) (s := 4433637731068) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near417 (by decide +kernel)
    · exact seed_of_checks (u := 167044756193) (s := 75371891389704) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2839760855281) (s := 1281322203586516) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near418 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 7 * 17 ^ 7) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 14000231) (s := 6295161600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 238003927) (s := 107367478400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near445 (by decide +kernel)
    · exact seed_of_checks (u := 4046066759) (s := 1825596864000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 68783134903) (s := 31035496419200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near449 (by decide +kernel)
    · exact seed_of_checks (u := 1169313293351) (s := 527603788857600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 19878325986967) (s := 8969264760310400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near450 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 8 * 17 ^ 6) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 98001617) (s := 44066137752) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1666027489) (s := 751572460548) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 28322467313) (s := 12779179948080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 481481944321) (s := 217248507236124) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 8185193053457) (s := 3693227071132872) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 9 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 686011319) (s := 308462970816) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 11662192423) (s := 5261007335584) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near464 (by decide +kernel)
    · exact seed_of_checks (u := 198257271191) (s := 89454261536640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3370373610247) (s := 1520739582954592) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near465 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 10 * 17 ^ 5) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 4802079233) (s := 2159240802264) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 81635346961) (s := 36827051460836) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near468 (by decide +kernel)
    · exact seed_of_checks (u := 1387800898337) (s := 626179832656560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 23592615271729) (s := 10645177112983868) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near469 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 11 * 17 ^ 4) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 33614554631) (s := 15114685622400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 571447428727) (s := 257789360337600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near470 (by decide +kernel)
    · exact seed_of_checks (u := 9714606288359) (s := 4383258830496000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 12 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 235301882417) (s := 105802799363352) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4000132001089) (s := 1804525522474948) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near471 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 13 * 17 ^ 3) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1647113176919) (s := 740619595550016) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 28000924007623) (s := 12631678657436384) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near472 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 14 * 17 ^ 2) * (17+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 17) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 11529792238433) (s := 5184337168856664) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds19 {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b)
    (h : 243 * (7 ^ a * 19 ^ b) * (19+2) ^ 4 < NB) : Seed 19 a b := by
  have hmax : a ≤ 14 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 15 * 19 ^ 1) * (19+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 19) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 8 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 3 * 19 ^ 9) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6517) (s := 2912000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near515 (by decide +kernel)
    · exact seed_of_checks (u := 123823) (s := 55473600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near523 (by decide +kernel)
    · exact seed_of_checks (u := 2352637) (s := 1054144000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near551 (by decide +kernel)
    · exact seed_of_checks (u := 44700103) (s := 20028881600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near560 (by decide +kernel)
    · exact seed_of_checks (u := 849301957) (s := 380548896000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 16136737183) (s := 7230429169600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near562 (by decide +kernel)
    · exact seed_of_checks (u := 306598006477) (s := 137378154368000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near563 (by decide +kernel)
    · exact seed_of_checks (u := 5825362123063) (s := 2610184933137600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 4 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45619) (s := 20391280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near613 (by decide +kernel)
    · exact seed_of_checks (u := 866761) (s := 388453884) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near618 (by decide +kernel)
    · exact seed_of_checks (u := 16468459) (s := 7381643360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near633 (by decide +kernel)
    · exact seed_of_checks (u := 312900721) (s := 140252243404) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near646 (by decide +kernel)
    · exact seed_of_checks (u := 5945113699) (s := 2664793644240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 112957160281) (s := 50631080260124) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near647 (by decide +kernel)
    · exact seed_of_checks (u := 2146186045339) (s := 961990525961920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near648 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 5 * 19 ^ 8) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 319333) (s := 142746240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 6067327) (s := 2719315872) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 115279213) (s := 51674138880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2190305047) (s := 981815776032) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 41615795893) (s := 18654506881920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 790700121967) (s := 354435637893792) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 15023302317373) (s := 6734277127119360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 6 * 19 ^ 7) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2235331) (s := 999230960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near663 (by decide +kernel)
    · exact seed_of_checks (u := 42471289) (s := 19035349788) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near664 (by decide +kernel)
    · exact seed_of_checks (u := 806954491) (s := 361721607520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near666 (by decide +kernel)
    · exact seed_of_checks (u := 15332135329) (s := 6872760504428) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near667 (by decide +kernel)
    · exact seed_of_checks (u := 291310571251) (s := 130582499545680) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 5534900853769) (s := 2481067541329468) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near668 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 7 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 15647317) (s := 6994624000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near682 (by decide +kernel)
    · exact seed_of_checks (u := 297299023) (s := 133247587200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near683 (by decide +kernel)
    · exact seed_of_checks (u := 5648681437) (s := 2532053888000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near685 (by decide +kernel)
    · exact seed_of_checks (u := 107324947303) (s := 48109373603200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near686 (by decide +kernel)
    · exact seed_of_checks (u := 2039173998757) (s := 914078448192000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 8 * 19 ^ 6) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 109531219) (s := 48962375280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2081093161) (s := 932733249084) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 39540770059) (s := 17724379851360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 751274631121) (s := 336765665294604) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14274217991299) (s := 6398550088716240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 9 * 19 ^ 5) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 766718533) (s := 342736634240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near692 (by decide +kernel)
    · exact seed_of_checks (u := 14567652127) (s := 6529132882272) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near693 (by decide +kernel)
    · exact seed_of_checks (u := 276785390413) (s := 124070661594880) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near694 (by decide +kernel)
    · exact seed_of_checks (u := 5258922417847) (s := 2357359707134432) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near695 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 10 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 5367029731) (s := 2399156446960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near697 (by decide +kernel)
    · exact seed_of_checks (u := 101973564889) (s := 45703930314588) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near698 (by decide +kernel)
    · exact seed_of_checks (u := 1937497732891) (s := 868494633799520) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near699 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 11 * 19 ^ 4) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 37569208117) (s := 16794095136000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 713814954223) (s := 319927512340800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 13562484130237) (s := 6079462439232000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 12 * 19 ^ 3) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 262984456819) (s := 117558665959280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near700 (by decide +kernel)
    · exact seed_of_checks (u := 4996704679561) (s := 2239492586524284) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near701 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 13 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1840891197733) (s := 822910661722240) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near702 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 14 * 19 ^ 2) * (19+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 19) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 12886238384131) (s := 5760374632062960) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma seeds23 {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b)
    (h : 243 * (7 ^ a * 23 ^ b) * (23+2) ^ 4 < NB) : Seed 23 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 14 * 23 ^ 1) * (23+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 23) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 3 * 23 ^ 8) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 7889) (s := 3494400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near704 (by decide +kernel)
    · exact seed_of_checks (u := 181447) (s := 80516800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4173281) (s := 1852032000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near705 (by decide +kernel)
    · exact seed_of_checks (u := 95985463) (s := 42596881600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near709 (by decide +kernel)
    · exact seed_of_checks (u := 2207665649) (s := 979728422400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 50776309927) (s := 22533753860800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near710 (by decide +kernel)
    · exact seed_of_checks (u := 1167855128321) (s := 518276338944000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near711 (by decide +kernel)
  · have hmaxb : b ≤ 7 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 4 * 23 ^ 8) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 55223) (s := 24469536) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near713 (by decide +kernel)
    · exact seed_of_checks (u := 1270129) (s := 563818892) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 29212967) (s := 12968854080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near714 (by decide +kernel)
    · exact seed_of_checks (u := 671898241) (s := 298284663404) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near720 (by decide +kernel)
    · exact seed_of_checks (u := 15453659543) (s := 6860548277856) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 355434169489) (s := 157792611410252) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near721 (by decide +kernel)
    · exact seed_of_checks (u := 8174985898247) (s := 3629230063455360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near722 (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 5 * 23 ^ 7) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 386561) (s := 171295488) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 8890903) (s := 3946933536) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 204490769) (s := 90786608640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4703287687) (s := 2088099136032) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near723 (by decide +kernel)
    · exact seed_of_checks (u := 108175616801) (s := 48026287266048) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2488039186423) (s := 1104604614256416) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near724 (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 6 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2705927) (s := 1199077152) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near725 (by decide +kernel)
    · exact seed_of_checks (u := 62236321) (s := 27628736044) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1431435383) (s := 635510890560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near726 (by decide +kernel)
    · exact seed_of_checks (u := 32923013809) (s := 14616800444428) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near727 (by decide +kernel)
    · exact seed_of_checks (u := 757229317607) (s := 336186460183392) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 7 * 23 ^ 6) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 18941489) (s := 8393548800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near728 (by decide +kernel)
    · exact seed_of_checks (u := 435654247) (s := 193401353600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 10020047681) (s := 4448580864000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near729 (by decide +kernel)
    · exact seed_of_checks (u := 230461096663) (s := 102317709603200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near730 (by decide +kernel)
    · exact seed_of_checks (u := 5300605223249) (s := 2353307670604800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 8 * 23 ^ 5) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 132590423) (s := 58754850336) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3049579729) (s := 1353809676492) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 70140333767) (s := 31140070678080) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1613227676641) (s := 716224073714604) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 9 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 928132961) (s := 411283961088) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near731 (by decide +kernel)
    · exact seed_of_checks (u := 21347058103) (s := 9476667936736) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 490982336369) (s := 217980499376640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near732 (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 10 * 23 ^ 4) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 6496930727) (s := 2878987736352) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near733 (by decide +kernel)
    · exact seed_of_checks (u := 149429406721) (s := 66336675758444) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 3436876354583) (s := 1525863500266560) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near734 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 11 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 45478515089) (s := 20152914163200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1046005847047) (s := 464356730510400) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 12 * 23 ^ 3) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 318349605623) (s := 141070399151136) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near735 (by decide +kernel)
    · exact seed_of_checks (u := 7322040929329) (s := 3250497113774092) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 13 * 23 ^ 2) * (23+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 23) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2228447239361) (s := 987492794066688) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near736 (by decide +kernel)

private lemma seeds29 {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b)
    (h : 243 * (7 ^ a * 29 ^ b) * (29+2) ^ 4 < NB) : Seed 29 a b := by
  have hmax : a ≤ 13 := by
    by_contra! hbig
    exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 14 * 29 ^ 1) * (29+2) ^ 4))
      (lt_of_le_of_lt (size_mono (by decide : 0 < 29) hbig hb) h)
  interval_cases a
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 3 * 29 ^ 7) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 9947) (s := 4368000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near737 (by decide +kernel)
    · exact seed_of_checks (u := 288463) (s := 126817600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near738 (by decide +kernel)
    · exact seed_of_checks (u := 8365427) (s := 3677856000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near739 (by decide +kernel)
    · exact seed_of_checks (u := 242597383) (s := 106657969600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near740 (by decide +kernel)
    · exact seed_of_checks (u := 7035324107) (s := 3093081264000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 204024399103) (s := 89699356801600) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 6 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 4 * 29 ^ 7) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 69629) (s := 30586920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near741 (by decide +kernel)
    · exact seed_of_checks (u := 2019241) (s := 888040244) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near742 (by decide +kernel)
    · exact seed_of_checks (u := 58557989) (s := 25754186640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near743 (by decide +kernel)
    · exact seed_of_checks (u := 1698181681) (s := 746872432124) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near744 (by decide +kernel)
    · exact seed_of_checks (u := 49247268749) (s := 21659301551160) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1428170793721) (s := 628119746003204) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 5 * 29 ^ 6) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 487403) (s := 214119360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 14134687) (s := 6216598752) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near745 (by decide +kernel)
    · exact seed_of_checks (u := 409905923) (s := 180288501120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 11887271767) (s := 5228373669792) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near746 (by decide +kernel)
    · exact seed_of_checks (u := 344730881243) (s := 151622843561280) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 5 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 6 * 29 ^ 6) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 3411821) (s := 1498846440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 98942809) (s := 43516508308) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2869341461) (s := 1262028702480) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 83210902369) (s := 36598882333468) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 2413116168701) (s := 1061367637632120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 7 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 23882747) (s := 10491936000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near747 (by decide +kernel)
    · exact seed_of_checks (u := 692599663) (s := 304615875200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near748 (by decide +kernel)
    · exact seed_of_checks (u := 20085390227) (s := 8834210112000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near749 (by decide +kernel)
    · exact seed_of_checks (u := 582476316583) (s := 256192442979200) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near750 (by decide +kernel)
  · have hmaxb : b ≤ 4 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 8 * 29 ^ 5) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 167179229) (s := 73443562920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4848197641) (s := 2132311443444) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 140597731589) (s := 61839479978640) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 4077334216081) (s := 1793347367499324) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
  · have hmaxb : b ≤ 3 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 9 * 29 ^ 4) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 1170254603) (s := 514104951360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near751 (by decide +kernel)
    · exact seed_of_checks (u := 33937383487) (s := 14926180421152) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near752 (by decide +kernel)
    · exact seed_of_checks (u := 984184121123) (s := 432876369045120) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near753 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 10 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 8191782221) (s := 3598734670440) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near754 (by decide +kernel)
    · exact seed_of_checks (u := 237561684409) (s := 104483263265108) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near755 (by decide +kernel)
  · have hmaxb : b ≤ 2 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 11 * 29 ^ 3) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 57342475547) (s := 25191142704000) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)
    · exact seed_of_checks (u := 1662931790863) (s := 731382843172800) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near756 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 12 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 401397328829) (s := 176337998938920) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) near757 (by decide +kernel)
  · have hmaxb : b ≤ 1 := by
      by_contra! hbig
      exact (not_lt_of_ge (by decide +kernel : NB ≤ 243 * (7 ^ 13 * 29 ^ 2) * (29+2) ^ 4))
        (lt_of_le_of_lt (size_mono (by decide : 0 < 29) le_rfl hbig) h)
    interval_cases b
    · exact seed_of_checks (u := 2809781301803) (s := 1234365992583360) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide) (by decide) (good_of_okB (by decide +kernel)) (by decide +kernel)

private lemma sig37 (a : ℕ) : ∑ d ∈ (243 * 7 ^ a).divisors, d = 364 * sigmaPE 7 a := by
  rw [sig_mul_pow (by decide) (by decide), show (243 : ℕ) = 3 ^ 5 by decide,
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma nd250 {a : ℕ} (q : ℕ) (hq : q.Prime) (hlo : 17 ≤ q) : ¬ q ∣ 243 * 7 ^ a := by
  rw [show 243 * 7 ^ a = 3 ^ 5 * 7 ^ a by ring]
  intro hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact not_dvd_pow hq (by decide) (by omega) h
  · exact not_dvd_pow hq (by decide) (by omega) h

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma core {p a b q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hcov_p : ∀ k, Cov (1701 * p ^ (k+1)))
    (seeds : ∀ {a b}, 3 ≤ a → 1 ≤ b → 243 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB → Seed p a b)
    (ha : 3 ≤ a)
    (hb : 1 ≤ b)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hlo : (p+2) ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (h34 : q3 + 2 ≤ q4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn : 243 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) < NB)
    (hW : (243 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird)
    (hdef : ∀ d ∈ (243 * ((7 ^ a * p ^ b) * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).properDivisors,
      d.Deficient) : False := by
  have hu0 : 91 ≤ 7 ^ a * p ^ b := by
    have h7 : 7 ^ 1 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (by decide : 91 ≤ 7 ^ 1 * 17) (Nat.mul_le_mul h7 (hp17.trans (pow_ge_self hp.pos hb)))
  have hbase : 1701 ∣ 243 * (7 ^ a * p ^ b) :=
    Nat.mul_dvd_mul_left 243 (dvd_mul_of_dvd_left (pow_dvd_pow 7 (by omega : 1 ≤ a)) (p ^ b))
  have hcov : Cov (243 * (7 ^ a * p ^ b)) := by
    have hstart : Cov (243 * p ^ b * 7 ^ 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b-1, by omega⟩
      rw [show 243 * p ^ (j + 1) * 7 ^ 1 = 1701 * p ^ (j + 1) by ring]
      exact hcov_p j
    have hnd : ¬ 7 ∣ 243 * p ^ b := by
      intro h
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h | h
      · exact (by decide : ¬ 7 ∣ 243) h
      · exact not_dvd_pow (by decide) hp (by omega) h
    have hp0 := hp.pos
    have h200 : 200 ≤ 243 * p ^ b := by
      have : 0 < p ^ b := by positivity
      omega
    obtain ⟨j, rfl⟩ : ∃ j, a = 1 + j := ⟨a-1, by omega⟩
    rw [show 243 * (7 ^ (1+j) * p ^ b) = 243 * p ^ b * 7 ^ (1+j) by ring]
    exact covSeven (by positivity) (dvd_mul_of_dvd_left (by decide : 9 ∣ 243) _) h200 hnd hstart j
  have hsig : ∑ d ∈ (243 * (7 ^ a * p ^ b)).divisors, d = 364 * sigmaPE 7 a * sigmaPE p b :=
    sig_step hp (nd250 p hp hp17) (sig37 a)
  have small : 243 * (7 ^ a * p ^ b) * (p+2) ^ 4 < NB := by
    refine lt_of_le_of_lt ?_ hn
    rw [show 243 * (7 ^ a * p ^ b) * (p+2) ^ 4 =
      243 * (7 ^ a * p ^ b * (p+2) * (p+2) * (p+2) * (p+2)) by ring]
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
    (hW : (243 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)).Weird) : False := by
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
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 364 b7) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 b1) b2) b3) b4)
  have hbound : (364 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 ≤ (2 * (243 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by
    calc (364 * sigmaPE 7 a * sigmaPE q0 e0 * sigmaPE q1 e1 * sigmaPE q2 e2 * sigmaPE q3 e3 * sigmaPE q4 e4) * 500774400 =
          (364 * (sigmaPE 7 a * (7 - 1))) * ((sigmaPE q0 e0 * (31 - 1)) * (sigmaPE q1 e1 * (37 - 1)) * (sigmaPE q2 e2 * (41 - 1)) * (sigmaPE q3 e3 * (43 - 1)) * (sigmaPE q4 e4 * (47 - 1))) := by norm_num; ring
      _ ≤ (364 * (7 * 7 ^ a)) * ((q0 ^ e0 * 31) * (q1 ^ e1 * 37) * (q2 ^ e2 * 41) * (q3 ^ e3 * 43) * (q4 ^ e4 * 47)) := hprod
      _ = (364 * 7 * 95041567) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by ring
      _ ≤ (486 * 500774400) * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (243 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4))) * 500774400 := by ring
  have hle := Nat.le_of_mul_le_mul_right hbound (by decide)
  have ha := hW.1
  unfold Nat.Abundant at ha
  have hs := propsum (N := 243 * (7 ^ a * q0 ^ e0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4)) (by have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity)
  rw [s5] at hs
  omega

end FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ hpair
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨hp7, rfl, ha, _⟩
  have he3 : e3 = 5 := (he3_eq rfl).symm
  subst e3
  change 3 ≤ a at ha
  intro n hn hW hdef
  rcases ys with _ | ⟨⟨p, b⟩, _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp17, _, hp, _, hb, rest⟩
  rcases rest with ⟨h01, _, hq1, _, he1, h12, _, hq2, _, he2, h23, _, hq3, _, he3, h34, _, hq4, _, he4, _⟩
  have hn_eq : n = 243 * (7 ^ a * p ^ b * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  rw [hn_eq] at hn hW hdef
  by_cases hp31 : 31 ≤ p
  · exact FivePrimes.bound31 hp hq1 hq2 hq3 hq4 hp31 h01 h12 h23 h34 hW
  have hcases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases hcases with rfl | rfl | rfl | rfl
  · exact FivePrimes.core hp hp17 FivePrimes.cov17 FivePrimes.seeds17 ha hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov19 FivePrimes.seeds19 ha hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov23 FivePrimes.seeds23 ha hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
  · exact FivePrimes.core hp hp17 FivePrimes.cov29 FivePrimes.seeds29 ha hb
      hq1 hq2 hq3 hq4 h01 h12 h23 h34 he1 he2 he3 he4 hn hW hdef
